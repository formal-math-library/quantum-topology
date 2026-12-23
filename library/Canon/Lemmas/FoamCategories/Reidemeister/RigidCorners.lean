/-
Maps between corners of a third move whose colourings are known from outside.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.RigidComponents
import Canon.Lemmas.FoamCategories.Reidemeister.ThinPairs
import Canon.Lemmas.FoamCategories.Reidemeister.TurnedPieces
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedCopies
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedMaps
import Canon.Lemmas.FurtherProofs.LasagnaBraid.OutsideColours

/-!
# Rigid corners of a third move

Where the first of three crossings is smoothed or the last, a colouring is known from its pigments
outside the disc.  A map made of pieces in the disc has a dual of the same kind and degree.  So one
of negative degree between such corners is zero: there and back it is diagonal.

* `FurtherProofs.LasagnaBraid.AgreeAway.eq_of_smooth`: the colourings.
* `FoamCat.IsDual.mapEntries_eq_zero`: **there and back.**
* `FloerLinks.ThirdMove.HasTerms.exists_isDual`: **maps with terms have duals with terms.**
* `KhovanovStudies.LasagnaBraid.eq_zero_of_neg`: **maps of negative degree.**

This file contains lemmas and a helper definition only.
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid.AgreeAway

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D : DrawnDiagram} {l : Bool} {c : Fin 3 → Fin D.numCrossings} {x y : Coloured N D}

/-- **The first crossing smoothed or the last.** -/
theorem eq_of_smooth (h : D.IsBraidTriangle l c) (hD : D.IsUncoloured) (ha : AgreeAway D l c x y)
    (h₀ : (x.1 (c 0) : ℕ) = 0 ∨ (x.1 (c 2) : ℕ) = 0) : x = y := by
  have smooth : ∀ {i}, (x.1 (c i) : ℕ) = 0 → (y.1 (c i) : ℕ) = 0 := fun h => by rwa [← ha.state]
  obtain ⟨x₁, x₂, x₃⟩ := arcs h x
  obtain ⟨y₁, y₂, y₃⟩ := arcs h y
  have first : (x.1 (c 0) : ℕ) = 0 → ∀ b, pigments x (D.exitPiece (c 0, !b)) =
      pigments y (D.exitPiece (c 0, !b)) := fun h b =>
    (ends_of_smooth hD x _ b h).symm.trans
      ((ha.entry_first b).trans (ends_of_smooth hD y _ b (smooth h)))
  rcases h₀ with h₀ | h₂
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (choice_le_one hD x.1 (c 1)) with h₁ | h₁
    · have e := first h₀ (!l)
      rw [Bool.not_not] at e
      exact ha.eq_of_exits h hD e (first h₀ l) ((ends_of_smooth hD x _ l h₁).symm.trans
        ((x₁.trans (e.trans y₁.symm)).trans (ends_of_smooth hD y _ l (smooth h₁))))
    · exact ha.eq_of_smooth_first h hD h₀ h₁
  · have last : ∀ b, pigments x (D.entryPiece (c 2, b)) = pigments y (D.entryPiece (c 2, b)) :=
      fun b => (ends_of_smooth hD x _ b h₂).trans
        ((ha.exit_last _).trans (ends_of_smooth hD y _ b (smooth h₂)).symm)
    have e := x₃.symm.trans ((last l).trans y₃)
    refine ha.eq_of_exits h hD ?_ e (x₂.symm.trans ((last _).trans y₂))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (choice_le_one hD x.1 (c 0)) with h₀ | h₀
    · simpa using first h₀ (!l)
    · obtain ⟨u, -, d⟩ := ends_of_thick hD x (c 0) l h₀
      obtain ⟨u', -, d'⟩ := ends_of_thick hD y (c 0) l (by rw [← ha.state]; exact h₀)
      rw [← Finset.union_sdiff_cancel_right d, ← Finset.union_sdiff_cancel_right d', ← u, ← u', e,
        ha.entry_first, ha.entry_first]

end FurtherProofs.LasagnaBraid.AgreeAway

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {r : D.State} {r' : D'.State}
  {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r')}
  {ψ : StateSpace N ℤ (D'.resolution r') →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r)}

/-- The entries of a map are its matrix on the colourings. -/
theorem mapEntries_eq_of_hasColourBlock {B} (h : HasColourBlock φ B) : mapEntries φ = B :=
  mapEntries_eq fun v γ' => by
    obtain ⟨x, rfl⟩ := classOfVector_surjective v
    obtain ⟨y, hy, e⟩ := h x
    rw [hy, FloerLinks.RootValue.stateVector_classOfVector]
    exact (congrFun e γ').trans (by
      simp only [FloerLinks.RootValue.stateVector_classOfVector]
      rfl)

/-- The entries of dual maps. -/
theorem IsDual.mapEntries_mul (h : IsDual φ ψ) (γ γ') :
    mapEntries ψ γ' γ * dualFactor N _ γ'.1 = mapEntries φ γ γ' * dualFactor N _ γ.1 := by
  obtain ⟨B, B', hB, hB', e⟩ := h
  rw [mapEntries_eq_of_hasColourBlock hB, mapEntries_eq_of_hasColourBlock hB', e]

/-- **There and back.**  If a colouring has at most one partner, and the way there and back has no
entry there, it has none. -/
theorem IsDual.mapEntries_eq_zero (h : IsDual φ ψ) {γ}
    (hone : ∀ δ δ', mapEntries φ γ δ ≠ 0 → mapEntries φ γ δ' ≠ 0 → δ = δ')
    (h₀ : mapEntries (ψ.comp φ) γ γ = 0) (δ) : mapEntries φ γ δ = 0 := by
  by_contra hne
  rw [mapEntries_comp, Matrix.mul_apply, Finset.sum_eq_single δ (fun δ' _ hδ => by
    rw [by_contra fun h => hδ (hone _ _ h hne), zero_mul]) (by simp)] at h₀
  have e := h.mapEntries_mul γ δ
  rw [(mul_eq_zero.1 h₀).resolve_left hne, zero_mul] at e
  exact mul_ne_zero hne (dualFactor_ne_zero γ.1) e.symm

end FoamCat

namespace FloerLinks.ThirdMove

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Γ' : ∀ P : Placed, (Fin P.m → Fin 2) → PlaneWeb}

/-- Webs of the model are dual webs. -/
theorem IsPlacedWeb.isDualWeb (h : IsPlacedWeb Γ) (P : Placed) (o : Fin P.m → Fin 2) :
    IsDualWeb N (Γ P o) := by
  obtain ⟨g, hg, e⟩ := h
  rw [← e]
  exact P.word.isDualWeb_modelWeb P.uncoloured _ hg N

/-- **Maps with terms have duals with terms.** -/
theorem HasTerms.exists_isDual
    {φ : ∀ P o, StateSpace N ℤ (Γ P o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Γ' P o)}
    (h : HasTerms φ) : ∃ ψ : ∀ P o, StateSpace N ℤ (Γ' P o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Γ P o),
      HasTerms ψ ∧ ∀ P o, IsDual (φ P o) (ψ P o) := by
  obtain ⟨hΓ, hΓ', L, hL⟩ := h
  choose ψ hψ hL' using fun P o => exists_isDual_of_isPieceSum (hL P o) (hΓ.isDualWeb P o)
    (hΓ'.isDualWeb P o) (hΓ'.sdiff_eq hΓ P o)
  exact ⟨ψ, ⟨hΓ', hΓ, _, hL'⟩, hψ⟩

end FloerLinks.ThirdMove

namespace KhovanovStudies.LasagnaBraid

open FoamCat FloerLinks.ThirdMove FurtherProofs.LasagnaBraid GlFoam.BraidCorner

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {l l' l'' : Bool} {x y z : BraidCorner}

/-- The first crossing or the last one is smoothed, so the colourings are known from outside. -/
def IsRigid (x : BraidCorner) : Prop :=
  x.mask 0 = 0 ∨ x.mask 2 = 0

/-- **The colourings of a rigid corner are known from outside the disc.** -/
theorem IsRigid.eq_of_outside (hx : IsRigid x) {P : Placed} {o : Fin P.m → Fin 2}
    {γ γ' : {γ // γ ∈ (P.E.resolution (placedState P l o x)).colourings N}}
    (h : ∀ p, IsOuterPiece P.E p → pigments (⟨_, γ⟩ : Coloured N P.E) p =
      pigments (⟨_, γ'⟩ : Coloured N P.E) p) : γ = γ' := by
  have hs := (val_placedState P l o x).2
  have e := (agreeAway_of_outside P l (x := ⟨_, γ⟩) (y := ⟨_, γ'⟩) rfl
    (fun a ha => by rw [hs, x.choice_of_forall_ne _ ha]; rfl) h).eq_of_smooth (P.word.triangle l)
      P.uncoloured (hx.imp (fun h => by rw [hs, x.choice_apply, h]; rfl)
        fun h => by rw [hs, x.choice_apply, h]; rfl)
  exact eq_of_heq (Sigma.mk.inj e).2

variable {φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}

/-- Maps made of pieces in the disc keep the pigments outside. -/
theorem keepsOutside (h : HasTerms φ) (P : Placed) (o : Fin P.m → Fin 2) :
    KeepsOutside (φ P o) := by
  obtain ⟨-, -, L, hL⟩ := h
  exact .of_isPieceSum (hL P o) fun p hp => pieceThickness_eq_of_outer P o _ _ hp

/-- **Maps of negative degree** made of pieces in the disc between rigid corners are zero. -/
theorem eq_zero_of_neg (h : HasTerms φ) (hx : IsRigid x) (hy : IsRigid y) {P : Placed}
    {o : Fin P.m → Fin 2} {d : ℤ} (hd : d < 0)
    (hdeg : ∀ j, ∀ v ∈ StateSpace.part N ℤ (P.E.resolution (placedState P l o x)) j,
      φ P o v ∈ StateSpace.part N ℤ (P.E.resolution (placedState P l' o y)) (j + d)) :
    φ P o = 0 := by
  obtain ⟨ψ, hψ, hdual⟩ := h.exists_isDual
  have hφ := keepsOutside h P o
  have h₀ : (ψ P o).comp (φ P o) = 0 := eq_zero_of_diagonal (d := d + d)
    (fun γ γ' hne => hx.eq_of_outside ((keepsOutside hψ P o).comp hφ γ γ' hne)) (by omega)
    fun j v hv => by
      rw [← add_assoc]
      exact (hdual P o).mem_part (P.E.isDualWeb_resolution N _) (P.E.isDualWeb_resolution N _)
        hdeg (hdeg j v hv)
  refine mapEntries_injective fun γ δ => ?_
  rw [(hdual P o).mapEntries_eq_zero (fun δ δ' e e' => hy.eq_of_outside fun p hp =>
    (hφ γ δ e p hp).symm.trans (hφ γ δ' e' p hp)) (by rw [h₀, mapEntries_zero]; rfl) δ,
    mapEntries_zero]
  rfl

end KhovanovStudies.LasagnaBraid
