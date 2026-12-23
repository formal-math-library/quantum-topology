/-
Families of forms on the open stars of a triangulation and their alternating sums.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Gauge.TorusCohomology
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Comparison
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value

/-!
# The Čech complex of forms on the open stars of a triangulation

Families of differential forms, one on the open star of each set of `n` vertices of a
triangulation, with the alternating sum of the restrictions as differential.  A partition of
unity subordinate to the open stars of the vertices gives a contracting homotopy: the complex of
these families is exact, also at the families on the empty set of vertices, which are the forms
on the whole manifold.

## Main definitions

* `Gauge.IsReidemeisterTorsion.cechSum θ s`: the alternating sum of the `θ (s \ {v})`.
* `Gauge.IsReidemeisterTorsion.IsLieForm G U θ`: the form `θ` is smooth at the points of `U` and
  has values in the Lie algebra of `G` there.
* `Gauge.IsReidemeisterTorsion.IsStarFamily G T n θ`: every `θ s`, for `s` a set of `n` vertices,
  is such a form on the open star of `s`.

## Main results

* `Gauge.IsReidemeisterTorsion.IsStarFamily.exists_cechSum_eq`: exactness.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set

set_option maxSynthPendingDepth 3

namespace IsReidemeisterTorsion

section Algebra

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The alternating sum of the values of a family at a set of vertices with one of them left out:
the sum over `v` in `s` of `(-1) ^ k • θ (s \ {v})`, where `k` is the number of the vertices of
`s` below `v`. -/
def cechSum (θ : Finset (Fin N) → W) (s : Finset (Fin N)) : W :=
  ∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card • θ (s.erase v)

/-- The contracting homotopy with the weights `a`: the sum over the vertices `w` outside `s` of
`(-1) ^ k * a w • θ (s ∪ {w})`, where `k` is the number of the vertices of `s` below `w`. -/
def cechHomotopy (a : Fin N → ℝ) (θ : Finset (Fin N) → W) (s : Finset (Fin N)) : W :=
  ∑ w ∈ sᶜ, ((-1 : ℝ) ^ (s.filter (· < w)).card * a w) • θ (insert w s)

/-- The alternating sum is additive for differences. -/
theorem cechSum_sub (θ θ' : Finset (Fin N) → W) (s : Finset (Fin N)) :
    cechSum (fun t => θ t - θ' t) s = cechSum θ s - cechSum θ' s := by
  simp [cechSum, smul_sub, Finset.sum_sub_distrib]

/-- The alternating sum of a constant family vanishes at a set of two vertices. -/
theorem cechSum_const_eq_zero (c : W) {s : Finset (Fin N)} (hs : s.card = 2) :
    cechSum (fun _ => c) s = 0 := by
  simp only [cechSum, ← Finset.sum_smul, sum_sign_of_card_eq_two (R := ℝ) s hs, zero_smul]

/-- The alternating sum depends on the family only at the sets with one vertex left out. -/
theorem cechSum_congr {θ θ' : Finset (Fin N) → W} {s : Finset (Fin N)}
    (h : ∀ v ∈ s, θ (s.erase v) = θ' (s.erase v)) : cechSum θ s = cechSum θ' s :=
  Finset.sum_congr rfl fun v hv => by rw [h v hv]

/-- **The alternating sums compose to zero.** -/
theorem cechSum_cechSum (θ : Finset (Fin N) → W) (s : Finset (Fin N)) :
    cechSum (cechSum θ) s = 0 := by
  classical
  let Φ : Fin N → Fin N → W := fun v u =>
    ((-1 : ℝ) ^ (s.filter (· < v)).card * (-1) ^ ((s.erase v).filter (· < u)).card) •
      θ ((s.erase v).erase u)
  have h1 : cechSum (cechSum θ) s = ∑ v ∈ s, ∑ u ∈ s.erase v, Φ v u := by
    simp only [cechSum, Finset.smul_sum, smul_smul, Φ]
  have h2 : ∑ v ∈ s, ∑ u ∈ s.erase v, Φ v u =
      ∑ p ∈ s ×ˢ s, if p.2 ≠ p.1 then Φ p.1 p.2 else 0 := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.filter_ne', Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨v, u⟩ hp
    obtain ⟨hv, hu⟩ := Finset.mem_product.1 hp
    by_cases hvu : u = v
    · simp [hvu]
    · have hvu' : v ≠ u := fun h => hvu h.symm
      simp only [if_pos hvu, if_pos hvu', ne_eq, Φ]
      rw [Finset.erase_right_comm (a := u) (b := v), ← add_smul,
        neg_one_pow_card_filter_erase_add s hv hu hvu', zero_smul]
  · rintro ⟨v, u⟩ hp hne h
    have : u = v := (Prod.mk.inj h).1
    simp [this] at hne
  · rintro ⟨v, u⟩ hp
    obtain ⟨hv, hu⟩ := Finset.mem_product.1 hp
    exact Finset.mem_product.2 ⟨hu, hv⟩
  · rintro ⟨v, u⟩ hp
    rfl

/-- **The homotopy identity.**  If the weights add up to one and the alternating sum of `θ`
vanishes at the sets `t ∪ {w}` for the vertices `w` with non-zero weight, the alternating sum
of the homotopy of `θ` is `θ` at `t`. -/
theorem cechSum_cechHomotopy {a : Fin N → ℝ} (ha : ∑ w, a w = 1) {θ : Finset (Fin N) → W}
    {t : Finset (Fin N)}
    (h : ∀ w ∈ tᶜ, a w ≠ 0 → cechSum θ (insert w t) = 0) :
    cechSum (cechHomotopy a θ) t = θ t := by
  classical
  have hsplit : ∀ v ∈ t, (-1 : ℝ) ^ (t.filter (· < v)).card • cechHomotopy a θ (t.erase v) =
      a v • θ t + ∑ w ∈ tᶜ, ((-1 : ℝ) ^ (t.filter (· < v)).card *
        (-1) ^ ((t.erase v).filter (· < w)).card * a w) • θ ((insert w t).erase v) := by
    intro v hv
    have hc : (t.erase v)ᶜ = insert v tᶜ := Finset.compl_erase
    have hself : (t.erase v).filter (· < v) = t.filter (· < v) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem fun hm => lt_irrefl v (Finset.mem_filter.1 hm).2
    rw [cechHomotopy, hc, Finset.sum_insert (by simpa using hv), smul_add, Finset.smul_sum,
      hself, Finset.insert_erase hv, smul_smul, ← mul_assoc, ← mul_pow]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hwv : w ≠ v := fun h => Finset.mem_compl.1 hw (h ▸ hv)
      rw [smul_smul, ← mul_assoc, Finset.erase_insert_of_ne hwv]
  rw [cechSum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_comm]
  have hw : ∀ w ∈ tᶜ, ∑ v ∈ t, ((-1 : ℝ) ^ (t.filter (· < v)).card *
      (-1) ^ ((t.erase v).filter (· < w)).card * a w) • θ ((insert w t).erase v) =
      a w • θ t := by
    intro w hwt
    by_cases haw : a w = 0
    · simp [haw]
    · have hwn : w ∉ t := Finset.mem_compl.1 hwt
      set t' := insert w t with ht'
      set ε : ℝ := (-1 : ℝ) ^ (t'.filter (· < w)).card with hε
      have h0 := h w hwt haw
      rw [cechSum, Finset.sum_insert hwn, Finset.erase_insert hwn] at h0
      have hterm : ∀ v ∈ t, (-1 : ℝ) ^ (t.filter (· < v)).card *
          (-1) ^ ((t.erase v).filter (· < w)).card =
            -(ε * (-1 : ℝ) ^ (t'.filter (· < v)).card) := by
        intro v hv
        have hwv : w ≠ v := fun h => hwn (h ▸ hv)
        have hs := neg_one_pow_card_filter_erase_add (R := ℝ) t' (Finset.mem_insert_self w t)
          (Finset.mem_insert_of_mem hv) hwv
        rw [show t'.erase w = t from Finset.erase_insert hwn] at hs
        have he : (t'.erase v).filter (· < w) = (t.erase v).filter (· < w) := by
          rw [ht', Finset.erase_insert_of_ne hwv, Finset.filter_insert, if_neg (lt_irrefl w)]
        rw [he] at hs
        have hsq' : ε ^ 2 = 1 := by rw [hε, ← pow_mul, mul_comm, pow_mul]; norm_num
        have hsqD : ((-1 : ℝ) ^ ((t.erase v).filter (· < w)).card) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linear_combination ε * (-1 : ℝ) ^ ((t.erase v).filter (· < w)).card * hs -
          (-1 : ℝ) ^ (t.filter (· < v)).card * (-1) ^ ((t.erase v).filter (· < w)).card * hsq' -
          ε * (-1 : ℝ) ^ (t'.filter (· < v)).card * hsqD
      have hsum : ∑ v ∈ t, ((-1 : ℝ) ^ (t.filter (· < v)).card *
          (-1) ^ ((t.erase v).filter (· < w)).card * a w) • θ (t'.erase v) =
          (-(ε * a w)) • ∑ v ∈ t, (-1 : ℝ) ^ (t'.filter (· < v)).card • θ (t'.erase v) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hterm v hv, smul_smul]
        congr 1
        ring
      have h1 : ∑ v ∈ t, (-1 : ℝ) ^ (t'.filter (· < v)).card • θ (t'.erase v) = -(ε • θ t) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact h0
      rw [hsum, h1, smul_neg, neg_smul, neg_neg, smul_smul, mul_right_comm, hε, ← mul_pow]
      norm_num
  rw [Finset.sum_congr rfl hw, ← Finset.sum_smul, ← Finset.sum_smul, ← add_smul,
    Finset.sum_add_sum_compl, ha, one_smul]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

section LieForm

variable {p : ℕ}

variable (G) in
/-- The form `θ` is a smooth form with values in the Lie algebra at the points of `U`: read in
the chart at a point of `U` it is smooth at that point, and its values there lie in the span of
the Lie algebra. -/
def IsLieForm (U : Set M) (θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) : Prop :=
  ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x θ) (Set.range I) (extChartAt I x x) ∧
    ∀ v, θ x v ∈ Submodule.span ℝ (lieAlgebra G)

variable {U V : Set M} {θ θ' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} {x : M}

/-- A smooth form with values in the Lie algebra is one on every set. -/
theorem isLieForm_of_mem (h : θ ∈ lieAlgebraForms I M G p) (U : Set M) : IsLieForm G U θ :=
  fun x _ => ⟨h.1.contDiffWithinAt x, h.2 x⟩

/-- A form that is a smooth form with values in the Lie algebra at every point is one. -/
theorem IsLieForm.mem (h : IsLieForm G univ θ) : θ ∈ lieAlgebraForms I M G p :=
  ⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => (h x (mem_univ x)).1,
    fun x => (h x (mem_univ x)).2⟩

/-- Restriction to a smaller set. -/
theorem IsLieForm.mono (h : IsLieForm G U θ) (hVU : V ⊆ U) : IsLieForm G V θ :=
  fun x hx => h x (hVU hx)

/-- The zero form. -/
theorem isLieForm_zero : IsLieForm (I := I) (p := p) G U 0 := fun x _ =>
  ⟨by rw [Manifold.formInChart_zero]; exact contDiffWithinAt_const, fun _ => Submodule.zero_mem _⟩

/-- Sums. -/
theorem IsLieForm.add (h : IsLieForm G U θ) (h' : IsLieForm G U θ') :
    IsLieForm G U (θ + θ') := fun x hx =>
  ⟨by rw [Manifold.formInChart_add]; exact (h x hx).1.add (h' x hx).1,
    fun v => Submodule.add_mem _ ((h x hx).2 v) ((h' x hx).2 v)⟩

/-- Differences. -/
theorem IsLieForm.sub (h : IsLieForm G U θ) (h' : IsLieForm G U θ') :
    IsLieForm G U (θ - θ') := fun x hx =>
  ⟨by rw [Manifold.formInChart_sub]; exact (h x hx).1.sub (h' x hx).1,
    fun v => Submodule.sub_mem _ ((h x hx).2 v) ((h' x hx).2 v)⟩

/-- Multiples by numbers. -/
theorem IsLieForm.smul (c : ℝ) (h : IsLieForm G U θ) : IsLieForm G U (c • θ) := fun x hx =>
  ⟨by rw [Manifold.formInChart_smul]; exact (h x hx).1.const_smul c,
    fun v => Submodule.smul_mem _ c ((h x hx).2 v)⟩

/-- Finite sums. -/
theorem isLieForm_sum {ι : Type*} (t : Finset ι)
    {f : ι → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : ∀ i ∈ t, IsLieForm G U (f i)) : IsLieForm G U (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isLieForm_zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The exterior derivative at a point of a finite linear combination. -/
theorem extDeriv_sum_smul_apply {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    {f : ι → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : ∀ i ∈ t, IsLieForm G U (f i)) (hx : x ∈ U) :
    Manifold.extDeriv I (∑ i ∈ t, c i • f i) x = ∑ i ∈ t, c i • Manifold.extDeriv I (f i) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [← zero_smul ℝ (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸),
      Manifold.extDeriv_smul, zero_smul]
    rfl
  | insert i t hi ih =>
    have h1 : IsLieForm G U (c i • f i) := (h i (Finset.mem_insert_self i t)).smul _
    have h2 : IsLieForm G U (∑ j ∈ t, c j • f j) :=
      isLieForm_sum t fun j hj => (h j (Finset.mem_insert_of_mem hj)).smul _
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Manifold.extDeriv_add_apply ((h1 x hx).1.differentiableWithinAt (by simp))
        ((h2 x hx).1.differentiableWithinAt (by simp)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj), Manifold.extDeriv_smul]
    rfl

/-- The exterior derivative at a point of a difference. -/
theorem IsLieForm.extDeriv_sub (h : IsLieForm G U θ) (h' : IsLieForm G U θ') (hx : x ∈ U) :
    Manifold.extDeriv I (θ - θ') x = Manifold.extDeriv I θ x - Manifold.extDeriv I θ' x := by
  rw [sub_eq_add_neg θ, ← neg_one_smul ℝ θ',
    Manifold.extDeriv_add_apply ((h x hx).1.differentiableWithinAt (by simp))
      (((h'.smul (-1)) x hx).1.differentiableWithinAt (by simp)), Manifold.extDeriv_smul,
    Pi.smul_apply, neg_one_smul, sub_eq_add_neg]

/-- The exterior derivative commutes with composing the values of a form with a continuous
linear map, at a point where the form read in the chart is differentiable. -/
theorem extDeriv_clm_comp_form_apply {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    (L : 𝔸 →L[ℝ] V₁) {θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} {x : M}
    (hd : DifferentiableWithinAt ℝ (Manifold.formInChartB I x θ) (range I) (extChartAt I x x)) :
    Manifold.extDeriv I (fun y => L.compContinuousAlternatingMap (θ y)) x =
      L.compContinuousAlternatingMap (Manifold.extDeriv I θ x) := by
  have hs : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have h1 : Manifold.formInChartB I x (fun y => L.compContinuousAlternatingMap (θ y)) =
      fun z => ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E 𝔸 V₁ (Fin p) L
        (Manifold.formInChartB I x θ z) := by
    funext z
    ext v
    rfl
  have h2 := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E 𝔸 V₁ (Fin p)
    L).hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt).fderivWithin hs
  change extDerivWithin
      (Manifold.formInChartB I x (fun y => L.compContinuousAlternatingMap (θ y)))
      (range I) (extChartAt I x x) =
    L.compContinuousAlternatingMap (extDerivWithin (Manifold.formInChartB I x θ) (range I)
      (extChartAt I x x))
  rw [h1]
  ext v
  simp only [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, map_sum,
    map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact congrArg (fun T : E →L[ℝ] E [⋀^Fin p]→L[ℝ] V₁ => T (v i) (Fin.removeNth i v)) h2

/-- On an open set the exterior derivative of a smooth form with values in the Lie algebra is
one, when the Lie algebra lies in a finite-dimensional algebra. -/
theorem IsLieForm.extDeriv [FiniteDimensional ℝ 𝔸] (hU : IsOpen U) (h : IsLieForm G U θ) :
    IsLieForm G U (Manifold.extDeriv I θ) := by
  intro x hx
  refine ⟨Manifold.contDiffWithinAt_formInChart_extDeriv hU (fun y hy => (h y hy).1) hx,
    fun v => ?_⟩
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨P₀, hP₀⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (Submodule.span ℝ (lieAlgebra G))
  set P : 𝔸 →L[ℝ] 𝔸 := (Submodule.span ℝ (lieAlgebra G)).subtypeL.comp P₀ with hP
  have hd : DifferentiableWithinAt ℝ (Manifold.formInChartB I x θ) (range I)
      (extChartAt I x x) := (h x hx).1.differentiableWithinAt (by simp)
  have h1 := Manifold.extDeriv_congr_of_eqOn (η := fun y => P.compContinuousAlternatingMap (θ y))
    (η' := θ) hU (fun y hy => ContinuousAlternatingMap.ext fun w =>
      congrArg Subtype.val (hP₀ ⟨θ y w, (h y hy).2 w⟩)) hx
  have h2 : Manifold.extDeriv I (fun y => P.compContinuousAlternatingMap (θ y)) x v =
      P (Manifold.extDeriv I θ x v) :=
    congrArg (fun T : TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] 𝔸 => T v)
      (extDeriv_clm_comp_form_apply P hd)
  rw [← h1, h2]
  exact (P₀ _).2

variable {ρ : M → ℝ}

/-- A smooth function times a form that is smooth on `U`, the function vanishing near the points
outside `U`, is smooth on any set. -/
theorem IsLieForm.funSMul (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (h : IsLieForm G U θ)
    (hsupp : ∀ y ∈ V, y ∈ U ∨ y ∉ tsupport ρ) : IsLieForm G V (fun y => ρ y • θ y) := by
  intro y hy
  have hev : ∀ z : E, Manifold.formInChartB I y (fun y => ρ y • θ y) z =
      ρ ((extChartAt I y).symm z) • Manifold.formInChartB I y θ z := fun z => by
    ext v; rfl
  rcases hsupp y hy with hyU | hyU
  · refine ⟨?_, fun v => Submodule.smul_mem _ _ ((h y hyU).2 v)⟩
    have h1 : ContDiffWithinAt ℝ ∞ (fun z => ρ ((extChartAt I y).symm z)) (range I)
        (extChartAt I y y) := by
      have h2 := (contMDiffAt_iff.1 (hρ y)).2
      simpa only [Function.comp_def, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
        using h2
    exact (h1.smul (h y hyU).1).congr_of_eventuallyEq (Filter.Eventually.of_forall hev)
      (hev _)
  · have h0 : ρ y = 0 := image_eq_zero_of_notMem_tsupport hyU
    refine ⟨?_, fun v => by simp [h0]⟩
    have hz : ∀ᶠ y' in 𝓝 ((extChartAt I y).symm (extChartAt I y y)),
        (fun y => ρ y • θ y) y' = (0 : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) y' := by
      rw [extChartAt_to_inv]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hyU] with y' hy'
      simp [hy']
    refine (contDiffWithinAt_const (c := (0 : E [⋀^Fin p]→L[ℝ] 𝔸))).congr_of_eventuallyEq ?_ ?_
    · have := Manifold.formInChart_eventuallyEq_of_eventuallyEq y (mem_extChartAt_target y) hz
      rwa [Manifold.formInChart_zero] at this
    · rw [hev, extChartAt_to_inv, h0, zero_smul]

end LieForm

/-! ### Families on the open stars -/

variable {T : TriangulationB M} {p n : ℕ}

/-- The open star of the union of two sets of vertices is the intersection of the open stars. -/
theorem openStarB_insert (T : TriangulationB M) (w : Fin T.numVertices)
    (s : Finset (Fin T.numVertices)) :
    openStarB T (insert w s) = openStarB T {w} ∩ openStarB T s := by
  unfold openStarB
  rw [← Set.image_inter T.toHomeomorph.injective]
  congr 1
  ext x
  simp

/-- The open star of the empty set of vertices is the whole space. -/
theorem openStarB_empty (T : TriangulationB M) : openStarB T ∅ = univ := by
  simp [openStarB]

/-- A non-empty set of vertices whose open star has a point is a face. -/
theorem mem_faces_of_mem_openStarB {s : Finset (Fin T.numVertices)} (hs : s.Nonempty) {x : M}
    (hx : x ∈ openStarB T s) : s ∈ faces T := by
  obtain ⟨y, hy, -⟩ := hx
  obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 y.2
  have hst : s ⊆ t := fun v hv => by_contra fun hvt => hy v hv (hyt.2 v hvt)
  exact mem_faces.2 (T.down_closed t ht s hst hs)

variable (G T) in
/-- A family of forms of degree `p`, smooth with values in the Lie algebra on the open star of
each set of `n` vertices. -/
def IsStarFamily (n : ℕ)
    (θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) : Prop :=
  ∀ s, s.card = n → IsLieForm G (openStarB T s) (θ s)

omit [IsManifold I ∞ M] in
/-- The values of the alternating sum of a family of forms. -/
theorem cechSum_apply
    (θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸)
    (s : Finset (Fin T.numVertices)) (x : M) :
    cechSum θ s x = cechSum (fun t => θ t x) s := by
  simp [cechSum, Finset.sum_apply]

/-- The alternating sum of a family is a family on sets with one vertex more. -/
theorem IsStarFamily.cechSum
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : IsStarFamily G T n θ) : IsStarFamily G T (n + 1) (cechSum θ) := fun s hs =>
  isLieForm_sum _ fun v hv => ((h _ (by rw [Finset.card_erase_of_mem hv, hs]; rfl)).mono
    (openStar_anti T (Finset.erase_subset v s))).smul _

/-- The exterior derivative commutes with the alternating sum, on the open star. -/
theorem IsStarFamily.extDeriv_cechSum
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : IsStarFamily G T n θ) {s : Finset (Fin T.numVertices)} (hs : s.card = n + 1) {x : M}
    (hx : x ∈ openStarB T s) :
    Manifold.extDeriv I (IsReidemeisterTorsion.cechSum θ s) x =
      IsReidemeisterTorsion.cechSum (fun t => Manifold.extDeriv I (θ t) x) s :=
  extDeriv_sum_smul_apply _ _ (fun v hv => (h _ (by rw [Finset.card_erase_of_mem hv, hs]; rfl)).mono
    (openStar_anti T (Finset.erase_subset v s))) hx

/-- The exterior derivative of a family is a family. -/
theorem IsStarFamily.extDeriv [FiniteDimensional ℝ 𝔸]
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : IsStarFamily G T n θ) : IsStarFamily G T n (fun s => Manifold.extDeriv I (θ s)) :=
  fun s hs => (h s hs).extDeriv (isOpen_openStar T s)

/-- **Exactness.**  A family on the sets of `n + 1` vertices whose alternating sums vanish is
the alternating sum of a family on the sets of `n` vertices; for `n = 0` this is a form on the
whole manifold. -/
theorem IsStarFamily.exists_cechSum_eq [FiniteDimensional ℝ E] [T2Space M]
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : IsStarFamily G T (n + 1) θ)
    (h0 : ∀ s, s.card = n + 2 → ∀ x ∈ openStarB T s, IsReidemeisterTorsion.cechSum θ s x = 0) :
    ∃ κ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
      IsStarFamily G T n κ ∧
        ∀ s, s.card = n + 1 → ∀ x ∈ openStarB T s,
          IsReidemeisterTorsion.cechSum κ s x = θ s x := by
  have : CompactSpace T.complex.stdRealization :=
    AbstractSimplicialComplex.compactSpace_realization (K := T.complex)
  have : CompactSpace M := T.toHomeomorph.compactSpace
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ
    (fun v : Fin T.numVertices => openStarB T {v}) (fun v => isOpen_openStar T _)
    (fun x _ => Set.mem_iUnion.2 (exists_mem_openStar_singleton T x))
  refine ⟨fun s x => cechHomotopy (fun w => ρ w x) (fun t => θ t x) s, fun s hs => ?_,
    fun t ht x hx => ?_⟩
  · beta_reduce
    have heq : (fun x => cechHomotopy (fun w => ρ w x) (fun t => θ t x) s) =
        ∑ w ∈ sᶜ, (-1 : ℝ) ^ (s.filter (· < w)).card •
          (fun x => ρ w x • θ (insert w s) x) := by
      funext x
      simp [cechHomotopy, Finset.sum_apply, smul_smul]
    rw [heq]
    refine isLieForm_sum _ fun w hw => IsLieForm.smul _ ?_
    refine (h _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hw), hs])).funSMul
      (ρ w).contMDiff fun y hy => ?_
    by_cases hyw : y ∈ tsupport (ρ w)
    · exact Or.inl (openStarB_insert T w s ▸ ⟨hρ w hyw, hy⟩)
    · exact Or.inr hyw
  · rw [cechSum_apply]
    refine cechSum_cechHomotopy ?_ fun w hw hw0 => ?_
    · rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_univ x)
    · have h1 := h0 (insert w t)
        (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hw), ht]) x
        (openStarB_insert T w t ▸ ⟨hρ w (subset_tsupport _ hw0), hx⟩)
      rwa [cechSum_apply] at h1

end IsReidemeisterTorsion

end Gauge
