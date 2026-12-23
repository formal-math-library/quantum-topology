/-
Tetrahedra around an edge of a system.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Faces
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.UnitFace

/-!
# Tetrahedra around an edge

The tetrahedra around an inner edge of a system follow each other in a closed walk. Exchanges along
the walk leave three of them, and then a face whose lowest edge is the given one can get the colour
`𝟙`. The exchanges are undone afterwards, so that only the colours at the edge change.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.CanEmpty`: a face can get the colour `𝟙`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.canEmpty_of_ring`: a closed walk empties a face.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Walks

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}

/-- A face lies in two tetrahedra only. -/
theorem eq_of_cellFace_eq {c c' c'' : C(stdSimplex ℝ (Fin 4), W)} (hc : c ∈ range T.cell)
    (hc' : c' ∈ range T.cell) (hc'' : c'' ∈ range T.cell) (hne : c ≠ c') (hne' : c ≠ c'')
    {i j l : Fin 4} (h : cellFace c i = cellFace c' j) (h' : cellFace c i = cellFace c'' l) :
    c' = c'' := by
  obtain ⟨t, rfl⟩ := hc
  obtain ⟨t', rfl⟩ := hc'
  obtain ⟨t'', rfl⟩ := hc''
  obtain ⟨w, hw, -⟩ := exists_card_zero_le_one i
  have e := T.mate_eq_some_of_cell_eq (a := (t, i)) (b := (t', j)) hw
    (fun e => hne (congrArg (fun a => T.cell a.1) e)) (congrFun h w)
  have e' := T.mate_eq_some_of_cell_eq (a := (t, i)) (b := (t'', l)) hw
    (fun e => hne' (congrArg (fun a => T.cell a.1) e)) (congrFun h' w)
  exact congrArg (fun a => T.cell a.1) (Option.some.inj (e.symm.trans e'))

end Walks

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} (n : ℤ)

/-- **The face `g` can get the colour `𝟙`**, with the same pair and the same colours at the faces
whose maps are in `G`. -/
def CanEmpty (g : stdSimplex ℝ (Fin 3) → V.carrier) (G : Set (stdSimplex ℝ (Fin 3) → V.carrier))
    (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) : Prop :=
  ∀ p (d : T.DualData D.CrossingObject), IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d p →
    ∃ d' : T.DualData D.CrossingObject, IsStrandPair (S := S) (S' := S') (V := V) Z Z' n d' p ∧
      (∀ a, faceMapping T a = g → d'.obj a = 𝟙_ _) ∧ AgreeOn G d d'

variable {Z Z' n}

omit [IsAlgClosed k] in
/-- A face can get the colour `𝟙` before an exchange if it can after it. -/
theorem HasSamePairs.canEmpty {g : stdSimplex ℝ (Fin 3) → V.carrier}
    {G : Set (stdSimplex ℝ (Fin 3) → V.carrier)}
    {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (h : HasSamePairs (S := S) (S' := S') (V := V) Z Z' n (insert g G) T T')
    (h' : CanEmpty (S := S) (S' := S') (V := V) Z Z' n g G T') :
    CanEmpty (S := S) (S' := S') (V := V) Z Z' n g G T := by
  intro p d hd
  obtain ⟨d₁, hd₁, h₁⟩ := (h p).1 d hd
  obtain ⟨d₂, hd₂, hempty, h₂⟩ := h' p d₁ hd₁
  obtain ⟨d', hd', h₃⟩ := (h p).2 d₂ hd₂
  refine ⟨d', hd', fun a ha => ?_, fun a ha => ⟨a, rfl, ?_⟩⟩
  · obtain ⟨a', ha', e⟩ := h₃ a (Or.inl ha)
    rw [← e, hempty a' (ha'.trans ha)]
  · obtain ⟨a₁, ha₁, e₁⟩ := h₁ a (Or.inr ha)
    obtain ⟨a₂, ha₂, e₂⟩ := h₂ a₁ (by rwa [ha₁])
    obtain ⟨a₃, ha₃, e₃⟩ := h₃ a (Or.inr ha)
    rw [← e₃, obj_eq_of_faceMapping_eq d₂ (ha₃.trans (ha₂.trans ha₁).symm), e₂, e₁]

include hθ hr hD hθ' hr' in
/-- **Three tetrahedra around an edge and a walk** through the others empty a face. -/
theorem canEmpty_of_ring (L : List C(stdSimplex ℝ (Fin 4), V.carrier)) :
    ∀ {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}, T.IsOriented V.orientation →
      T.IsGlued → ∀ {c₁ c₂ c₃ : C(stdSimplex ℝ (Fin 4), V.carrier)} {j : Fin 3},
        (c₁ :: c₂ :: c₃ :: L).Nodup → (∀ c ∈ c₁ :: c₂ :: c₃ :: L, c ∈ range T.cell) →
        cellFace c₁ 2 = cellFace c₂ 2 → cellFace c₂ 3 = cellFace c₃ j.castSucc →
        IsWalk (cellFace c₁ 3) L (cellFace c₃ 3) j →
          CanEmpty (S := S) (S' := S') (V := V) Z Z' n (cellFace c₁ 3)
            {g | cellFace c₁ 3 (cellCentre {2}ᶜ) ∉ range g} T := by
  have h₃₂ : ∀ c : C(stdSimplex ℝ (Fin 4), V.carrier),
      cellFace c 3 (cellCentre {2}ᶜ) = cellFace c 2 (cellCentre {2}ᶜ) := fun c =>
    (cellFace_middle c (m := 2) (by decide)).trans
      ((cellFace_middle c (m := 3) (by decide)).trans (by rw [Finset.pair_comm])).symm
  induction L with
  | nil =>
    rintro T hor hglue c₁ c₂ c₃ k hnd hmem h₁₂ h₂₃ ⟨h₃₁, rfl⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [List.forall_mem_cons] at hmem
    obtain ⟨⟨h12, h13, -⟩, ⟨h23, -⟩, -⟩ := hnd
    obtain ⟨⟨t₁, rfl⟩, ⟨t₂, rfl⟩, ⟨t₃, rfl⟩, -⟩ := hmem
    have hmate : ∀ {t t' : Fin T.card} {j j' : Fin 4}, T.cell t ≠ T.cell t' →
        cellFace (T.cell t) j = cellFace (T.cell t') j' → T.mate (t, j) = some (t', j') :=
      fun {t t' j j'} hne e => by
        obtain ⟨w, hw, -⟩ := exists_card_zero_le_one j
        exact T.mate_eq_some_of_cell_eq (a := (t, j)) (b := (t', j')) hw
          (fun h => hne (congrArg (fun a => T.cell a.1) h)) (congrFun e w)
    have hP : ∀ j : Fin 4, j = 2 ∨ j = 3 → ∀ t, t = t₁ ∨ t = t₂ ∨ t = t₃ →
        cellFace (T.cell t) j (cellCentre {2}ᶜ) = cellFace (T.cell t₁) 3 (cellCentre {2}ᶜ) := by
      rintro j hj t ht
      have key : cellFace (T.cell t) j (cellCentre {2}ᶜ) =
          cellFace (T.cell t) 3 (cellCentre {2}ᶜ) := by
        rcases hj with rfl | rfl
        exacts [(h₃₂ _).symm, rfl]
      rw [key]
      rcases ht with rfl | rfl | rfl
      · rfl
      · rw [h₃₂, ← h₁₂, h₃₂]
      · rw [h₃₁]
    have hm₁₂ := hmate h12 h₁₂
    have hm₂₃ : T.mate (t₂, 3) = some (t₃, 2) := hmate h23 h₂₃
    have hm₁₃ := hmate h13 h₃₁.symm
    have hpat : T.IsPattern {2, 3, 4} ![t₂, t₂, t₂, t₁, t₃] := by
      refine ⟨fun p hp q hq e => ?_, fun p hp q hq hne => ?_⟩
      · rw [Finset.mem_coe] at hp hq
        fin_cases p <;> fin_cases q <;> first
          | rfl
          | exact absurd hp (by decide)
          | exact absurd hq (by decide)
          | exact absurd (congrArg T.cell e) h12
          | exact absurd (congrArg T.cell e) h13
          | exact absurd (congrArg T.cell e) h23
          | exact absurd (congrArg T.cell e).symm h12
          | exact absurd (congrArg T.cell e).symm h13
          | exact absurd (congrArg T.cell e).symm h23
      · fin_cases p <;> fin_cases q <;> first
          | exact absurd rfl hne
          | exact absurd hp (by decide)
          | exact absurd hq (by decide)
          | exact hm₁₂
          | exact hm₂₃
          | exact hm₁₃
          | exact T.mate_symm _ _ hm₁₂
          | exact T.mate_symm _ _ hm₂₃
          | exact T.mate_symm _ _ hm₁₃
    intro p d hd
    obtain ⟨d', hd', hunit, hkeep⟩ :=
      exists_isStrandPair_unitFace hθ hr hθ' hr' Z Z' n hD hor hglue hpat hd
    refine ⟨d', hd', fun a ha => ?_, fun a ha => ⟨a, rfl, hkeep a fun l hl m hm hlm e => ha ?_⟩⟩
    · rw [obj_eq_of_faceMapping_eq d' (b := (t₁, 3)) ha]
      exact hunit
    · subst e
      refine ⟨cellCentre {2}ᶜ, hP _ ?_ _ ?_⟩
      · clear ha
        show place l m = 2 ∨ place l m = 3
        revert l m
        decide
      · clear ha hl hlm
        fin_cases l
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inl rfl,
          Or.inr (Or.inr rfl)]
  | cons c L ih =>
    rintro T hor hglue c₁ c₂ c₃ k hnd hmem h₁₂ h₂₃ hwalk
    have hP := hwalk.middle_eq
    obtain ⟨l, m, k', hm, hl, hcl, hw⟩ := hwalk
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [List.forall_mem_cons] at hmem
    obtain ⟨⟨h12, h13, h1c, h1L⟩, ⟨h23, h2c, h2L⟩, ⟨h3c, h3L⟩, hcL, hL⟩ := hnd
    obtain ⟨m₁, m₂, m₃, mc, mL⟩ := hmem
    obtain ⟨T₁, s, hor₁, hglue₁, hs, hsT, hs3, hss, hstay₁, hsame₁⟩ :=
      exists_star_hasSamePairs hθ hr hD hθ' hr' Z Z' n hor hglue mc
    obtain ⟨m₂', n₂⟩ := hstay₁ c₂ m₂ h2c
    obtain ⟨m₃', n₃⟩ := hstay₁ c₃ m₃ h3c
    obtain ⟨T₂, u, hor₂, hglue₂, huT, hu, hstay₂, hsame₂⟩ :=
      exists_threeFour_hasSamePairs hθ hr hD hθ' hr' Z Z' n hor₁ hglue₁ m₃' (hsT ⟨l, rfl⟩)
        (fun e => n₃ ⟨l, e.symm⟩) (hcl.symm.trans (hs3 l).symm)
    obtain ⟨m₂'', n₂'⟩ := hstay₂ c₂ m₂' h23 fun e => n₂ ⟨l, e.symm⟩
    have hu23 : cellFace (u k) 3 = cellFace c₂ 3 := (hu k).1.trans h₂₃.symm
    obtain ⟨T₃, v, hor₃, hglue₃, hvT, hv, hstay₃, hsame₃⟩ :=
      exists_threeFour_hasSamePairs hθ hr hD hθ' hr' Z Z' n hor₂ hglue₂ (huT ⟨k, rfl⟩) m₂''
        (fun e => n₂' ⟨k, e⟩) hu23
    have hstay : ∀ σ ∈ range T.cell, σ ≠ c → σ ≠ c₂ → σ ≠ c₃ →
        σ ∈ range T₃.cell ∧ σ ∉ range v ∧ σ ∉ range s := fun σ hσ hσc hσ₂ hσ₃ => by
      obtain ⟨a₁, b₁⟩ := hstay₁ σ hσ hσc
      obtain ⟨a₂, b₂⟩ := hstay₂ σ a₁ hσ₃ fun e => b₁ ⟨l, e.symm⟩
      obtain ⟨a₃, b₃⟩ := hstay₃ σ a₂ (fun e => b₂ ⟨k, e.symm⟩) hσ₂
      exact ⟨a₃, b₃, b₁⟩
    have hsm : s m ∈ range T₃.cell ∧ s m ∉ range v := by
      obtain ⟨a₂, b₂⟩ := hstay₂ (s m) (hsT ⟨m, rfl⟩) (fun e => n₃ ⟨m, e⟩)
        fun e => Fin.succAbove_ne l k (hm.trans (hs e))
      exact hstay₃ (s m) a₂ (fun e => b₂ ⟨k, e.symm⟩) fun e => n₂ ⟨m, e⟩
    refine (hsame₁ _).canEmpty ((hsame₂ _ ?_).canEmpty ((hsame₃ _ ?_).canEmpty
      (ih hor₃ hglue₃ (c₂ := v 2) (c₃ := s m) (j := k') ?_ ?_ ?_ ?_ ?_)))
    · rintro (e | e)
      · exact h1c (eq_of_cellFace_eq m₃ m₁ mc (Ne.symm h13) h3c e hcl.symm)
      · exact e ⟨_, hP⟩
    · rintro (e | e)
      · exact h13 (eq_of_cellFace_eq m₂ m₁ m₃ (Ne.symm h12) h23 (hu23.symm.trans e) h₂₃)
      · exact e ⟨cellCentre {2}ᶜ, by rw [hu23, h₃₂, ← h₁₂, h₃₂]⟩
    · have h₁ := hstay c₁ m₁ h1c h12 h13
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨fun e => h₁.2.1 ⟨2, e.symm⟩, fun e => h₁.2.2 ⟨m, e.symm⟩, h1L⟩,
        ⟨fun e => hsm.2 ⟨2, e⟩, fun h => (hstay _ (mL _ h) (fun e => hcL (e ▸ h))
          (fun e => h2L (e ▸ h)) fun e => h3L (e ▸ h)).2.1 ⟨2, rfl⟩⟩,
        fun h => (hstay _ (mL _ h) (fun e => hcL (e ▸ h)) (fun e => h2L (e ▸ h))
          fun e => h3L (e ▸ h)).2.2 ⟨m, rfl⟩, hL⟩
    · simp only [List.forall_mem_cons]
      exact ⟨(hstay c₁ m₁ h1c h12 h13).1, hvT ⟨2, rfl⟩, hsm.1, fun σ h => (hstay σ (mL σ h)
        (fun e => hcL (e ▸ h)) (fun e => h2L (e ▸ h)) fun e => h3L (e ▸ h)).1⟩
    · exact h₁₂.trans (hv 2).2.symm
    · exact (hv 2).1.trans ((hu k).2.trans (hss l m k k' hm hl))
    · rw [hs3 m]
      exact hw

end FurtherTheorems.GeneralisedOrbifolds

end
