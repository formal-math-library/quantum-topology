/-
Operators which gain regularity between the completions in stronger sizes.
-/
import Canon.Lemmas.Analysis.Normed.DenseIntertwine
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.SingularSigns.OntoLimits
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Operators between completions in stronger sizes

A Fredholm operator which gains regularity, also after a perturbation which loses no regularity,
extends to an operator between the completions of the good elements in the sizes of order `k + 1`
and `k`.  If these sizes are closable, then the extension is a Fredholm operator with the same
index, and it is onto exactly if the given operator is.

## Main definition

* `FurtherProofs.Orbifold.IsClosable`: closable sizes.

## Main result

* `FurtherProofs.Orbifold.IsGaining.exists_isFredholm`: **the extension.**
-/

open Filter Set Topology
open ContinuousLinearMap (IsFredholm)
open scoped NNReal

noncomputable section

universe u v

namespace FurtherProofs.Orbifold

/-- A completion in the size `p`. -/
private theorem exists_completion {U : Type u} [AddCommGroup U] [Module ℝ U] (p : Seminorm ℝ U) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (J : U →ₗ[ℝ] X), DenseRange J ∧ ∀ u, ‖J u‖ = p u := by
  let _ : SeminormedAddCommGroup U := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ U := ⟨fun c u => (map_smul_eq_mul p c u).le⟩
  exact ⟨UniformSpace.Completion U, inferInstance, inferInstance, inferInstance,
    (UniformSpace.Completion.toComplₗᵢ : U →ₗᵢ[ℝ] _).toLinearMap,
    UniformSpace.Completion.denseRange_coe, fun u => UniformSpace.Completion.norm_coe u⟩

/-- **Fredholm operators and dense injections.** -/
private theorem isFredholm_of_comp {X Y W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : X →L[ℝ] Y} {L : W →L[ℝ] E} (hL : L.IsFredholm) {f : X →L[ℝ] W} {g : Y →L[ℝ] E}
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : DenseRange g)
    (h : ∀ x, L (f x) = g (D x)) (hr : ∀ w y, L w = g y → w ∈ range f) :
    D.IsFredholm ∧ D.toLinearMap.index = L.toLinearMap.index ∧
      (Function.Surjective D ↔ Function.Surjective L) := by
  have hr' {w : W} {y : Y} (hw : L w = g y) : ∃ x, f x = w ∧ D x = y := by
    obtain ⟨x, rfl⟩ := hr w y hw
    exact ⟨x, rfl, hg ((h x).symm.trans hw)⟩
  have := hL.finite_ker
  have := hL.finite_coker
  have h1 : D.IsFredholm := by
    refine FloerAnalysis.isFredholm_of_semiFredholm ?_ ?_ ?_
    · refine Module.Finite.of_injective ((f.toLinearMap.comp D.toLinearMap.ker.subtype).codRestrict
        L.toLinearMap.ker fun x => ?_) fun x y hxy => Subtype.ext (hf (congrArg Subtype.val hxy))
      exact (h x).trans ((congrArg g x.2).trans (map_zero g))
    · convert hL.isClosed_range.preimage g.continuous using 1
      ext y
      exact ⟨fun ⟨x, hx⟩ => ⟨f x, (h x).trans (congrArg g hx)⟩, fun ⟨w, hw⟩ =>
        (hr' hw).imp fun x hx => hx.2⟩
    · refine Module.Finite.of_injective (Submodule.mapQ D.range L.range g.toLinearMap ?_) ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨f x, h x⟩
      · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
        obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
        exact (Submodule.Quotient.mk_eq_zero _).2 ((hr' hw).imp fun x hx => hx.2)
  refine ⟨h1, (FredholmComparison.index_eq_of_denseIntertwine h1 hL f g hf hg
    (ContinuousLinearMap.ext h) hd ⊤ dense_univ fun y _ w hw => hr w y hw).symm, fun hD => ?_,
      fun hs y => ?_⟩
  · refine range_eq_univ.1 (hL.isClosed_range.closure_eq.symm.trans (Dense.closure_eq
      (hd.mono ?_)))
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hD y
    exact ⟨f x, h x⟩
  · obtain ⟨w, hw⟩ := hs (g y)
    exact (hr' hw).imp fun x hx => hx.2

variable {U : Type u} {V : Type v} {W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
  [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : U →ₗ[ℝ] W} {j : V →ₗ[ℝ] E}

/-- The size `ν` is closable: good elements which tend to zero and are a Cauchy sequence in the size
tend to zero in the size. -/
def IsClosable (i : U →ₗ[ℝ] W) (ν : Seminorm ℝ U) : Prop :=
  ∀ u, TendsToBy i ν u 0 → Tendsto (fun n => ν (u n)) atTop (𝓝 0)

/-- The completion in a stronger size which is closable. -/
private theorem exists_embedding [CompleteSpace W] {ν : Seminorm ℝ U} (hν : IsClosable i ν)
    (hi : ∃ C, ∀ u, ‖i u‖ ≤ C * ν u) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {J : U →ₗ[ℝ] X} (hJ : DenseRange J) (hJν : ∀ u, ‖J u‖ = ν u) :
    ∃ f : X →L[ℝ] W, (∀ u, f (J u) = i u) ∧ Function.Injective f ∧
      ∀ x, x ∈ range f ↔ x ∈ limitSpace i ν := by
  have h1 (u : U) : i.extendOfNorm J (J u) = i u :=
    LinearMap.extendOfNorm_eq hJ (by simpa only [hJν] using hi) u
  have h2 (u : ℕ → U) (x : X) (h : Tendsto (fun n => J (u n)) atTop (𝓝 x)) :
      TendsToBy i ν u (i.extendOfNorm J x) := by
    refine ⟨by simpa only [Function.comp_def, h1] using
      ((i.extendOfNorm J).continuous.tendsto x).comp h, ?_⟩
    simp only [← hJν, map_sub]
    rw [← prod_atTop_atTop_eq]
    simpa using ((h.comp tendsto_fst).sub (h.comp tendsto_snd)).norm
  refine ⟨i.extendOfNorm J, h1, (injective_iff_map_eq_zero _).2 fun x hx => ?_, fun w => ?_⟩
  · obtain ⟨z, hz, hzx⟩ := mem_closure_iff_seq_limit.1 (hJ x)
    choose u hu using hz
    obtain rfl : (fun n => J (u n)) = z := funext hu
    have h3 := hν u (hx ▸ h2 u x hzx)
    simp only [← hJν] at h3
    exact tendsto_nhds_unique hzx (tendsto_zero_iff_norm_tendsto_zero.2 h3)
  · constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz, hzx⟩ := mem_closure_iff_seq_limit.1 (hJ x)
      choose u hu using hz
      obtain rfl : (fun n => J (u n)) = z := funext hu
      exact ⟨u, h2 u x hzx⟩
    · rintro ⟨u, hu⟩
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (u := fun n => J (u n))
        (cauchySeq_iff_tendsto_dist_atTop_0.2 (by
          simpa only [dist_eq_norm, ← map_sub, hJν] using hu.tendsto_sub))
      exact ⟨x, tendsto_nhds_unique (h2 u x hx).tendsto hu.tendsto⟩

variable [CompleteSpace W] [CompleteSpace E] {ν : ℕ → Seminorm ℝ U} {μ : ℕ → Seminorm ℝ V}
  {L : W →L[ℝ] E}

/-- **The extension to completions** in the sizes of order `k + 1` and `k` is a Fredholm operator.
It has the same index, and is onto exactly if the given operator is. -/
theorem IsGaining.exists_isFredholm (h : IsGaining i j ν μ L) {k : ℕ} {K : ℝ≥0} {B : W →L[ℝ] E}
    (hB : IsTame i j ν μ k K B) (hL : (L + B).IsFredholm) (hν : IsClosable i (ν (k + 1)))
    (hμ : IsClosable j (μ k)) (hi : ∃ C, ∀ u, ‖i u‖ ≤ C * ν (k + 1) u)
    (hj : ∃ C, ∀ v, ‖j v‖ ≤ C * μ k v)
    (hb : ∃ C, ∀ u, ∃ v, L (i u) = j v ∧ μ k v ≤ C * ν (k + 1) u) :
    ∃ (X : Type u) (Y : Type v) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (J : U →ₗ[ℝ] X) (J' : V →ₗ[ℝ] Y) (D : X →L[ℝ] Y), (DenseRange J ∧ ∀ u, ‖J u‖ = ν (k + 1) u) ∧
        (DenseRange J' ∧ ∀ v, ‖J' v‖ = μ k v) ∧ (∀ u v, (L + B) (i u) = j v → D (J u) = J' v) ∧
        D.IsFredholm ∧ D.toLinearMap.index = (L + B).toLinearMap.index ∧
          (Function.Surjective D ↔ Function.Surjective (L + B)) := by
  obtain ⟨X, _, _, _, J, hJ, hJν⟩ := exists_completion (ν (k + 1))
  obtain ⟨Y, _, _, _, J', hJ', hJμ⟩ := exists_completion (μ k)
  obtain ⟨f, hf, hf1, hf2⟩ := exists_embedding hν hi hJ hJν
  obtain ⟨g, hg, hg1, hg2⟩ := exists_embedding hμ hj hJ' hJμ
  obtain ⟨C, hC⟩ := hb
  have key (u : U) : ∃ v, (L + B) (i u) = j v ∧ μ k v ≤ (C + K) * ν (k + 1) u := by
    obtain ⟨v, hv, hv1⟩ := hC u
    obtain ⟨v', hv', hv1'⟩ := hB u
    refine ⟨v + v', by rw [add_apply, hv, hv', map_add], (map_add_le_add _ _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add hv1 ((hv1' k le_rfl).trans (mul_le_mul_of_nonneg_left
      (h.monotone_left k.le_succ u) K.coe_nonneg))
  choose S hS hSC using key
  have hS' {u : U} {v : V} (hv : (L + B) (i u) = j v) : S u = v :=
    h.injective ((hS u).symm.trans hv)
  let D₀ : U →ₗ[ℝ] Y := J' ∘ₗ
    { toFun := S
      map_add' := fun u u' => hS' (by rw [map_add, map_add, hS, hS, map_add])
      map_smul' := fun c u => hS' (by rw [map_smul, map_smul, hS, map_smul]; rfl) }
  have hD (u : U) (v : V) (hv : (L + B) (i u) = j v) : D₀.extendOfNorm J (J u) = J' v :=
    (LinearMap.extendOfNorm_eq hJ ⟨C + K, fun u => by rw [hJν]; exact (hJμ _).trans_le (hSC u)⟩
      u).trans (congrArg J' (hS' hv))
  refine ⟨X, Y, _, _, ‹_›, _, _, ‹_›, J, J', D₀.extendOfNorm J, ⟨hJ, hJν⟩, ⟨hJ', hJμ⟩, hD,
    isFredholm_of_comp hL hf1 hg1 (h.denseRange_right.mono ?_) (fun x => ?_) fun w y hw => ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨J' v, hg v⟩
  · refine hJ.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    rw [hf, hS, hD u _ (hS u), hg]
  · obtain ⟨C, hC⟩ := h.exists_limitSize_le k K
    exact (hf2 w).2 (hC B hB w (hw ▸ (hg2 _).1 ⟨y, rfl⟩)).1

end FurtherProofs.Orbifold
