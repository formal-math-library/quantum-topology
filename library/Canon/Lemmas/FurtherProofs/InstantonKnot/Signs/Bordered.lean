/-
Glueing operators with further unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Exhausting

/-!
# Glueing operators with further unknowns and equations

An operator `S` from `E' × U` to `F' × W` consists of an operator from `E'` to `F'`, its corner, of
further unknowns in `U` and of further equations with values in `W`.  If an operator `T` almost
splits and has the corner of `S` on the pieces, then `T` with the same unknowns and equations almost
splits as well.  So it is invertible in the end, as the places where the elements are cut move away,
and relative signs are those on the pieces.

## Main definitions

* `FurtherProofs.InstantonKnot.corner S`: the operator from `E'` to `F'`.
* `FurtherProofs.InstantonKnot.Pieces.glued`: the operator `T` with the unknowns and equations
  of `S`.
* `FurtherProofs.InstantonKnot.IsExhausting`: the places of the cuts move away.

## Main results

* `FurtherProofs.InstantonKnot.IsExhausting.eventually_relSign_glued`: in the end the glued
  operators are invertible, and their relative sign is that of the pieces.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E' F' U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The corner of an operator with further unknowns and equations. -/
noncomputable def corner (S : E × U →L[ℝ] F × W) : E →L[ℝ] F := .fst ℝ F W ∘L S ∘L .inl ℝ E U

@[simp]
theorem corner_apply (S : E × U →L[ℝ] F × W) (x : E) : corner S x = (S (x, 0)).1 := rfl

namespace Pieces

variable (P : Pieces E F E' F')

variable (U W) in
/-- Cutting and glueing leave the further unknowns and equations alone. -/
noncomputable def extend : Pieces (E × U) (F × W) (E' × U) (F' × W) where
  cut := P.cut.prodMap (.id ℝ U)
  cutF := P.cutF.prodMap (.id ℝ W)
  glue := P.glue.prodMap (.id ℝ U)
  glueF := P.glueF.prodMap (.id ℝ W)
  glue_cut u := Prod.ext (P.glue_cut u.1) rfl
  glueF_cutF w := Prod.ext (P.glueF_cutF w.1) rfl

/-- The operator `T` with the further unknowns and equations of an operator on the pieces. -/
noncomputable def glued (T : E →L[ℝ] F) (S : E' × U →L[ℝ] F' × W) : E × U →L[ℝ] F × W :=
  (T.coprod (P.glueF ∘L .fst ℝ F' W ∘L S ∘L .inr ℝ E' U)).prod
    (.snd ℝ F' W ∘L S ∘L P.cut.prodMap (.id ℝ U))

theorem glued_apply (T : E →L[ℝ] F) (S : E' × U →L[ℝ] F' × W) (x : E × U) :
    P.glued T S x = (T x.1 + P.glueF (S (0, x.2)).1, (S (P.cut x.1, x.2)).2) := rfl

variable {P} {T : E →L[ℝ] F} {S : E' × U →L[ℝ] F' × W} {c ε δ : ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ U] in
private theorem norm_mk_le {f : E → F} (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hc : 1 ≤ c) (x : E × U) :
    ‖(f x.1, x.2)‖ ≤ c * ‖x‖ :=
  max_le ((hf _).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (zero_le_one.trans hc)))
    ((norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg x) hc))

theorem IsBoundedBy.extend (hP : P.IsBoundedBy c) (hc : 1 ≤ c) :
    (P.extend U W).IsBoundedBy c where
  norm_cut := norm_mk_le hP.norm_cut hc
  norm_cutF := norm_mk_le hP.norm_cutF hc
  norm_glue := norm_mk_le hP.norm_glue hc
  norm_glueF := norm_mk_le hP.norm_glueF hc

/-- The operator with further unknowns and equations almost splits. -/
theorem IsSplit.glued (h : P.IsSplit T (corner S) ε)
    (hB : ∀ u, ‖P.cutF (P.glueF (S (0, u)).1) - (S (0, u)).1‖ ≤ δ * ‖u‖)
    (hC : ∀ v, ‖(S (P.cut (P.glue v), 0)).2 - (S (v, 0)).2‖ ≤ δ * ‖v‖) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (P.extend U W).IsSplit (P.glued T S) S (ε + δ) := by
  have hS : ∀ v u, S (v, u) = S (v, 0) + S (0, u) := fun v u => by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨fun x => ?_, fun v => ?_⟩
  · have h1 : S ((P.extend U W).cut x) - (P.extend U W).cutF (P.glued T S x) =
        ((corner S (P.cut x.1) - P.cutF (T x.1)) -
          (P.cutF (P.glueF (S (0, x.2)).1) - (S (0, x.2)).1), 0) := by
      change S (P.cut x.1, x.2) - (P.cutF (T x.1 + P.glueF (S (0, x.2)).1),
        (S (P.cut x.1, x.2)).2) = _
      refine Prod.ext ?_ (sub_self _)
      change (S (P.cut x.1, x.2)).1 - P.cutF (T x.1 + P.glueF (S (0, x.2)).1) =
        (S (P.cut x.1, 0)).1 - P.cutF (T x.1) - (P.cutF (P.glueF (S (0, x.2)).1) - (S (0, x.2)).1)
      rw [hS, Prod.fst_add, map_add]
      abel
    rw [h1]
    refine max_le ((norm_sub_le _ _).trans ((add_le_add (h.comm_cut x.1) (hB x.2)).trans ?_)) ?_
    · rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le x) hε)
        (mul_le_mul_of_nonneg_left (norm_snd_le x) hδ)
    · rw [norm_zero]
      positivity
  · have h1 : P.glued T S ((P.extend U W).glue v) - (P.extend U W).glueF (S v) =
        (T (P.glue v.1) - P.glueF (corner S v.1),
          (S (P.cut (P.glue v.1), 0)).2 - (S (v.1, 0)).2) := by
      change (T (P.glue v.1) + P.glueF (S (0, v.2)).1, (S (P.cut (P.glue v.1), v.2)).2) -
        (P.glueF (S (v.1, v.2)).1, (S (v.1, v.2)).2) = _
      rw [hS v.1, hS (P.cut _), Prod.fst_add, map_add, Prod.snd_add, Prod.snd_add, corner_apply]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> abel
    rw [h1]
    refine max_le ((h.comm_glue v.1).trans ?_) ((hC v.1).trans ?_)
    · exact mul_le_mul (by linarith) (norm_fst_le v) (norm_nonneg _) (by positivity)
    · exact mul_le_mul (by linarith) (norm_fst_le v) (norm_nonneg _) (by positivity)

end Pieces

section Limit

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {P : ∀ i, Pieces (E i) (F i) E' F'} {T T' : ∀ i, E i →L[ℝ] F i} {S S' : E' × U →L[ℝ] F' × W}

/-- The places of the cuts also move away with further unknowns and equations. -/
theorem IsExhausting.extend (hP : IsExhausting l P) :
    IsExhausting l fun i => (P i).extend U W where
  exists_isBoundedBy := by
    obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 1
    exact ⟨c, hc.mono fun i hi => hi.extend hc1⟩
  tendsto_glueF w := (hP.tendsto_glueF w.1).prodMk_nhds tendsto_const_nhds
  tendsto_comp φ := by
    have h1 : Continuous fun ψ : E' →L[ℝ] ℝ => ψ ∘L .fst ℝ E' U + φ ∘L .inr ℝ E' U ∘L .snd ℝ E' U :=
      by fun_prop
    have h2 : ∀ ψ : E' →L[ℝ] E',
        (φ ∘L .inl ℝ E' U ∘L ψ) ∘L .fst ℝ E' U + φ ∘L .inr ℝ E' U ∘L .snd ℝ E' U =
          φ ∘L ψ.prodMap (.id ℝ U) := fun ψ => ContinuousLinearMap.ext fun x => by
      simp [← map_add, Prod.map]
    have h3 := (h1.tendsto _).comp (hP.tendsto_comp (φ ∘L .inl ℝ E' U))
    have h4 : (φ ∘L .inl ℝ E' U) ∘L .fst ℝ E' U + φ ∘L .inr ℝ E' U ∘L .snd ℝ E' U = φ :=
      ContinuousLinearMap.ext fun x => by simp [← map_add]
    rw [h4] at h3
    exact h3.congr fun i => h2 ((P i).cut ∘L (P i).glue)

/-- The unknowns and equations of an operator are limits of operators of finite rank. -/
def HasCompactBorder (S : E' × U →L[ℝ] F' × W) : Prop :=
  .fst ℝ F' W ∘L S ∘L .inr ℝ E' U ∈ approximable U F' ∧
    .snd ℝ F' W ∘L S ∘L .inl ℝ E' U ∈ approximable E' W

/-- Operators with further unknowns and equations split in the limit. -/
theorem IsExhausting.isSplitting_glued (hP : IsExhausting l P) (hT : IsSplitting l P T (corner S))
    (hS : HasCompactBorder S) :
    IsSplitting l (fun i => (P i).extend U W) (fun i => (P i).glued (T i) S) S := by
  intro ε hε
  filter_upwards [hT (ε / 2) (by positivity), hP.eventually_norm_cutF_le hS.1 (half_pos hε),
    hP.eventually_norm_cut_le hS.2 (half_pos hε)] with i h1 h2 h3
  have h4 := h1.glued h2 h3 (half_pos hε).le (half_pos hε).le
  rwa [add_halves] at h4

theorem HasCompactBorder.of_sub_mem (hS : HasCompactBorder S)
    (h : S' - S ∈ approximable (E' × U) (F' × W)) : HasCompactBorder S' := by
  have h1 := add_mem hS.1 (comp_mem_approximable (.fst ℝ F' W)
    (mem_approximable_comp h (.inr ℝ E' U)))
  have h2 := add_mem hS.2 (comp_mem_approximable (.snd ℝ F' W)
    (mem_approximable_comp h (.inl ℝ E' U)))
  refine ⟨?_, ?_⟩
  · convert h1 using 1
    ext x
    simp
  · convert h2 using 1
    ext x
    simp

/-- Glued operators differ by a limit of operators of finite rank if the corners and the operators
on the pieces do. -/
theorem Pieces.glued_sub_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : Pieces E F E' F') {T T' : E →L[ℝ] F}
    (hT : T' - T ∈ approximable E F) (h : S' - S ∈ approximable (E' × U) (F' × W)) :
    P.glued T' S' - P.glued T S ∈ approximable (E × U) (F × W) := by
  refine mem_approximable_prod ?_ ?_
  · have h1 := add_mem (mem_approximable_comp hT (.fst ℝ E U)) (comp_mem_approximable P.glueF
      (comp_mem_approximable (.fst ℝ F' W) (mem_approximable_comp h
        (.inr ℝ E' U ∘L .snd ℝ E U))))
    convert h1 using 1
    refine ContinuousLinearMap.ext fun x => ?_
    change T' x.1 + P.glueF (S' (0, x.2)).1 - (T x.1 + P.glueF (S (0, x.2)).1) =
      T' x.1 - T x.1 + P.glueF ((S' (0, x.2)).1 - (S (0, x.2)).1)
    rw [map_sub]
    abel
  · exact comp_mem_approximable (.snd ℝ F' W) (mem_approximable_comp h (P.cut.prodMap (.id ℝ U)))

/-- **Glued operators with further unknowns and equations** are invertible in the end, and their
relative signs are those on the pieces. -/
theorem IsExhausting.eventually_relSign_glued [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    [CompleteSpace E'] [CompleteSpace U] [CompleteSpace W] (hP : IsExhausting l P)
    (hT : IsSplitting l P T (corner S)) (hT' : IsSplitting l P T' (corner S'))
    (hS : S.IsInvertible) (hS' : S'.IsInvertible) (hc : HasCompactBorder S)
    (hSS' : S' - S ∈ approximable (E' × U) (F' × W))
    (hTT' : ∀ᶠ i in l, T' i - T i ∈ approximable (E i) (F i)) :
    ∀ᶠ i in l, ((P i).glued (T i) S).IsInvertible ∧ ((P i).glued (T' i) S').IsInvertible ∧
      relSign ((P i).glued (T i) S) ((P i).glued (T' i) S') = relSign S S' := by
  have h := hP.isSplitting_glued hT hc
  have h' := hP.isSplitting_glued hT' (hc.of_sub_mem hSS')
  exact (hP.extend.eventually_isInvertible h hS).and
    ((hP.extend.eventually_isInvertible h' hS').and (hP.extend.eventually_relSign_eq h h' hS hS'
      hSS' (hTT'.mono fun i hi => (P i).glued_sub_mem hi hSS')))

end Limit

end FurtherProofs.InstantonKnot
