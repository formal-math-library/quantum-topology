/-
The foam of a move of a web that respects levels.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamMoveTurns
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamMapPoints
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamRelabelling
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamSubdivision

/-!
# The foam of a move

The straight foam of a web as its own subdivision, with its vertices moved along a move that
respects levels, lies in space and leads from the web to the moved one.  It carries each colouring
to the same colouring of the moved segments; with `GlFoam.IsLevelMove.symm` there is one back.

* `GlFoam.IsLevelMove.moveFoam`: the foam.
* `GlFoam.IsLevelMove.carriesColourings`: it carries the colourings.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} {f : ℝ × ℝ → ℝ × ℝ} {ε : ℝ}

namespace IsLevelMove

variable (h : IsLevelMove Γ Γ' σ f ε)
include h

/-- The straight foam with its vertices moved. -/
noncomputable def movedFoam : Foam ((ℝ × ℝ) × ℝ) :=
  ((IsSubdivision.refl Γ).straightFoam false).mapPoints h.movePerm.injective

/-- The permutation keeps the heights of the vertices. -/
theorem movePerm_snd (t : Fin (subdivisionSize Γ Γ)) (k : Fin 3) :
    (h.movePerm (subdivisionVertex Γ Γ id false t k)).2 =
      (subdivisionVertex Γ Γ id false t k).2 := by
  rw [h.movePerm_apply (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩), movePoint_snd]

/-- The moved foam lies in space. -/
theorem movedFoam_isEmbedded : h.movedFoam.IsEmbedded id := by
  refine ⟨Function.injective_id.injOn, fun t => ?_, fun t t' => ?_, fun s hs => ?_⟩
  · show AffineIndependent ℝ (id ∘ (h.movePerm ∘ subdivisionVertex Γ Γ id false t))
    obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ).surjective t
    rw [Function.id_comp, h.movePerm_vertex]
    obtain ⟨Γ₁, σ₁, h₁⟩ := h.exists_layerMove (moveCell Γ i).1.castSucc
    obtain ⟨Γ₂, σ₂, h₂⟩ := h.exists_layerMove (moveCell Γ i).1.succ
    exact h₁.stripOver_affineIndependent h₂ (moveLevel_lt _) _ _
  · show convexHull ℝ (Set.range (id ∘ (h.movePerm ∘ subdivisionVertex Γ Γ id false t))) ∩
        convexHull ℝ (Set.range (id ∘ (h.movePerm ∘ subdivisionVertex Γ Γ id false t'))) ⊆
      convexHull ℝ (id '' (Set.range (h.movePerm ∘ subdivisionVertex Γ Γ id false t) ∩
        Set.range (h.movePerm ∘ subdivisionVertex Γ Γ id false t')))
    obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ).surjective t
    obtain ⟨i', rfl⟩ := (subdivisionCell Γ Γ).surjective t'
    simp only [Function.id_comp, Set.image_id, h.movePerm_vertex]
    generalize moveCell Γ i = c, moveCell Γ i' = c'
    obtain ⟨l, e, q⟩ := c
    obtain ⟨l', e', q'⟩ := c'
    obtain ⟨Γ₁, σ₁, h₁⟩ := h.exists_layerMove l.castSucc
    obtain ⟨Γ₂, σ₂, h₂⟩ := h.exists_layerMove l.succ
    rcases eq_or_ne l l' with rfl | hne
    · exact h₁.strip_inter h₂ (moveLevel_lt l) e e' q q'
    rcases eq_or_ne l.succ l'.castSucc with hnext | hfar
    · simp only [← hnext]
      exact h₂.strip_inter_next (moveLevel_lt l) (hnext ▸ moveLevel_lt l') e e' q q'
    rcases eq_or_ne l'.succ l.castSucc with hprev | hfar'
    · rw [Set.inter_comm, Set.inter_comm (Set.range _)]
      simp only [← hprev]
      obtain ⟨Γ₃, σ₃, h₃⟩ := h.exists_layerMove l'.succ
      exact h₃.strip_inter_next (moveLevel_lt l') (hprev ▸ moveLevel_lt l) e' e q' q
    rintro x ⟨hx, hx'⟩
    have hh := strip_height (moveLevel_lt l).le hx
    have hh' := strip_height (moveLevel_lt l').le hx'
    have h₁ : (l.val : ℝ) ≤ (l'.val : ℝ) + 1 := by
      have := hh.1.trans hh'.2
      simp only [moveLevel, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at this
      linarith
    have h₂ : (l'.val : ℝ) ≤ (l.val : ℝ) + 1 := by
      have := hh'.1.trans hh.2
      simp only [moveLevel, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at this
      linarith
    norm_cast at h₁ h₂
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hne hfar hfar'
    omega
  · have hs' : IsThick (subdivisionVertex Γ Γ id false)
        (rightHandNext (subdivisionVertex Γ Γ id false)) s :=
      (isThick_comp h.movePerm.injective (rightHandNext (subdivisionVertex Γ Γ id false)) s).1 hs
    simpa only [LeftHandOrder, movedFoam, Foam.mapPoints, IsSubdivision.straightFoam, id_eq, tail,
      head, Function.comp_apply] using h.rightHandOrder_movePerm s hs'

/-- The foam of a move, with decorations one. -/
noncomputable def moveFoam : FoamBetween Γ Γ' where
  toFoam := h.movedFoam
  decoration _ := 1
  embedded := h.movedFoam_isEmbedded
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact Set.mem_of_eq_of_mem (h.movePerm_snd t k)
      (subdivision_mem_slab (Γ := Γ) (Γ' := Γ) (parent := id) (rev := false) _
        (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩))
  lower_collar := ⟨1 / 3, by norm_num, subdivisionLowerFan Γ Γ, fun e j => ⟨by
      show subdivisionLabel Γ Γ (subdivisionCell Γ Γ _) = _
      simp [subdivisionLabel], 0, fun k => by
      show (h.movePerm ∘ subdivisionVertex Γ Γ id false (subdivisionCell Γ Γ (.inl (e, j)))) (k + 0)
        = _
      rw [h.movePerm_vertex, add_zero, ← stripFan_wall]
      norm_num [moveCell, moveLevel, layerMove, PlaneWeb.stripOver]⟩,
    fun t k hk => (exists_fan_of_level (rev := false) (l := 0) (k := k)
      (((h.movePerm_snd t k).symm.trans hk).trans (by norm_num [subdivisionLevel]))).1 rfl⟩
  upper_collar := ⟨1 / 3, by norm_num,
    fun x => subdivisionUpperFan Γ Γ (σ.symm x.1, x.2), fun e j => ⟨by
      show subdivisionLabel Γ Γ (subdivisionCell Γ Γ _) = _
      have := h.thickness_eq (σ.symm e)
      rw [σ.apply_symm_apply] at this
      simp [subdivisionLabel, this], 0, fun k => by
      show (h.movePerm ∘ subdivisionVertex Γ Γ id false
        (subdivisionCell Γ Γ (.inr (.inl (σ.symm e, j))))) (k + 0) = _
      obtain ⟨a, rfl⟩ := σ.surjective e
      rw [h.movePerm_vertex, add_zero, h.tail_eq, h.head_eq, σ.symm_apply_apply]
      rw [show collarFan (f (Γ.tail a)) (f (Γ.head a)) 1 (1 - 1 / 3) j =
        collarFan (f (Γ.head a)) (f (Γ.tail a)) (1 - 1 / 3) 1 (j + 2) from
          (collarFan_reverse _ _ _ _ _).symm, ← stripFan_wall]
      have z₂ : moveLevel (2 : Fin 3).castSucc = 1 - 1 / 3 := by norm_num [moveLevel]
      have z₃ : moveLevel (2 : Fin 3).succ = 1 := by norm_num [moveLevel]
      show stripFan (f (Γ.head a)) (f (Γ.tail a)) (f (Γ.head a)) (f (Γ.tail a))
        (moveLevel (2 : Fin 3).castSucc) (moveLevel (2 : Fin 3).succ) (j + 2) k = _
      rw [z₂, z₃]⟩,
    fun t k hk => by
      obtain ⟨⟨e, j⟩, rfl⟩ := (exists_fan_of_level (rev := false) (l := 3) (k := k)
        (((h.movePerm_snd t k).symm.trans hk).trans (by norm_num [subdivisionLevel]))).2 rfl
      exact ⟨(σ e, j), congrArg (fun a => subdivisionUpperFan Γ Γ (a, j)) (σ.symm_apply_apply e)⟩⟩
  boundary_mem_planes s hs := by
    obtain ⟨t, k⟩ := s
    simp only [tail, head]
    have hb : IsBoundary (subdivisionVertex Γ Γ id false) (t, k) := by
      unfold IsBoundary at hs ⊢
      rw [← sidesAlong_comp h.movePerm.injective]
      exact hs
    have := boundary_of_edgeShape (IsSubdivision.refl Γ).edgeShape (t, k) hb
    rcases this with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨(h.movePerm_snd t k).trans a, (h.movePerm_snd t (k + 1)).trans b⟩
    · exact Or.inr ⟨(h.movePerm_snd t k).trans a, (h.movePerm_snd t (k + 1)).trans b⟩

/-- **The foam of a move carries the colourings.** -/
theorem carriesColourings {N : ℕ} :
    CarriesColourings (N := N) h.moveFoam fun γ e' => γ (σ.symm e') := by
  -- the permutation on the two outer levels
  have hmove : ∀ (i : SubdivisionCell Γ Γ) (k : Fin 3) (p : ℝ × ℝ) (m : Fin 4),
      subdivisionVertex Γ Γ id false (subdivisionCell Γ Γ i) k = (p, moveLevel m) →
      h.movePerm (p, moveLevel m) = (layerMove f m p, moveLevel m) := fun i k p m hp => by
    rw [h.movePerm_apply (hp ▸ Finset.mem_image.2 ⟨(_, k), Finset.mem_univ _, rfl⟩),
      movePoint_level]
  have hends : ∀ p ∈ Γ.points, ∃ e, p = Γ.head e ∨ p = Γ.tail e := fun p hp => by
    simp only [PlaneWeb.points, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
    exacts [⟨e, Or.inr rfl⟩, ⟨e, Or.inl rfl⟩]
  refine CarriesColourings.of_relabelling (W := h.moveFoam)
    (IsSubdivision.refl Γ).carriesColourings_down
    (Foam.mapPointsRelabelling _ h.movePerm.injective) (fun p hp => ?_) (fun p hp => ?_)
    h.tail_eq h.head_eq fun _ => rfl
  · show h.movePerm (p, 0) = (p, 0)
    rw [show (0 : ℝ) = moveLevel 0 by norm_num [moveLevel]]
    obtain ⟨e, rfl | rfl⟩ := hends p hp
    · exact hmove (.inl (e, 0)) 0 _ 0 (by rw [straightVertex_eq]; rfl)
    · exact hmove (.inl (e, 0)) 1 _ 0 (by rw [straightVertex_eq]; rfl)
  · show h.movePerm (p, 1) = (f p, 1)
    rw [show (1 : ℝ) = moveLevel 3 by norm_num [moveLevel]]
    obtain ⟨e, rfl | rfl⟩ := hends p hp
    · exact hmove (.inr (.inl (e, 0))) 1 _ 3 (by rw [straightVertex_eq]; rfl)
    · exact hmove (.inr (.inl (e, 0))) 0 _ 3 (by rw [straightVertex_eq]; rfl)

end IsLevelMove

end GlFoam
