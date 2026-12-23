/-
Families of almost complex structures over the triangle that follow a change of paths.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.SmoothLimit
import Canon.Lemmas.FloerAnalysis.CONT.Deformation
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Families that follow a change of paths

Let `K₀` be a family of almost complex structures over the triangle, and let paths `A i m` tend to
paths `A₀ m`.  Add to `K₀` the differences of these paths with smooth weights.  The result `M i` is
close to `K₀`, and with `N = M i + K₀` the family `N K₀ N⁻¹` consists of almost complex structures,
tends to `K₀`, and is `M i` wherever that squares to `-1`.

## Main definitions

* `addPaths`: the sum `M i`.
* `followPaths`: the family `N K₀ N⁻¹`.

## Main results

* `isSmoothLimit_family`, `isSmoothLimit_path`, `tendsto_of_isSmoothLimit`: convergence in charts.
* `eventually_isUnit_add`: `N` is invertible, uniformly on compact sets of parameters.
* `isSmoothLimit_followPaths`: the family tends to `K₀`.
* `followPaths_eq`: where it is `M i`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.FamilySpace (Family familyCoefficients familyDomain triangleCore)

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {ι : Type*} {l : Filter ι}

omit [FiniteDimensional ℝ E] in
/-- The coefficient domain has unique derivatives. -/
theorem uniqueDiffOn_familyDomain (x₀ : X) : UniqueDiffOn ℝ (familyDomain E x₀) :=
  FamilySpace.uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x₀).uniqueDiffOn

/-- The coefficients of smooth families that converge have a smooth limit. -/
theorem isSmoothLimit_family {F : ι → Family E X} {J : Family E X}
    (hF : ∀ i x₀, ContDiffOn ℝ ∞ (familyCoefficients (F i) x₀) (familyDomain E x₀))
    (hJ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients J x₀) (familyDomain E x₀))
    (h : Tendsto F l (𝓝 J)) (x₀ : X) :
    IsSmoothLimit l (familyDomain E x₀) (fun i => familyCoefficients (F i) x₀)
      (familyCoefficients J x₀) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine .of_tendstoUniformlyOn (uniqueDiffOn_familyDomain x₀) (fun i => hF i x₀) (hJ x₀)
    fun q hq => ?_
  obtain ⟨ρ, hρ, hρT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target x₀).mem_nhds hq.2)
  obtain ⟨n, hn⟩ := FamilySpace.exists_triangleCore_mem_nhdsWithin hq.1
  refine ⟨triangleCore n ×ˢ Metric.closedBall q.2 ρ, ?_, fun j => FamilySpace.tendsto_nhds_iff.1 h
    x₀ j _ ((FamilySpace.isCompact_triangleCore n).prod (isCompact_closedBall _ _))
      (prod_mono (FamilySpace.triangleCore_subset n) hρT)⟩
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod hn (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds q.2 hρ))

omit [FiniteDimensional ℝ E] in
/-- Smooth families whose coefficients have a smooth limit converge. -/
theorem tendsto_of_isSmoothLimit {F : ι → Family E X} {J : Family E X}
    (h : ∀ x₀, IsSmoothLimit l (familyDomain E x₀) (fun i => familyCoefficients (F i) x₀)
      (familyCoefficients J x₀)) : Tendsto F l (𝓝 J) :=
  FamilySpace.tendsto_nhds_iff.2 fun x₀ j _ hK hKs =>
    (h x₀).tendstoUniformlyOn (uniqueDiffOn_familyDomain x₀) hK hKs j

/-- The coefficients of smooth paths that converge have a smooth limit. -/
theorem isSmoothLimit_path {A : ι → PathSpace.Family E X} {A₀ : PathSpace.Family E X}
    (hA : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (A i) x₀) (PathSpace.chartDomain E x₀))
    (hA₀ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients A₀ x₀) (PathSpace.chartDomain E x₀))
    (h : Tendsto A l (𝓝 A₀)) (x₀ : X) :
    IsSmoothLimit l (PathSpace.chartDomain E x₀) (fun i => coefficients (A i) x₀)
      (coefficients A₀ x₀) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine .of_tendstoUniformlyOn
    ((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn)
    (fun i => hA i x₀) (hA₀ x₀) fun q hq => ?_
  obtain ⟨ρ, hρ, hρT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target x₀).mem_nhds hq.2)
  refine ⟨Icc (0 : ℝ) 1 ×ˢ Metric.closedBall q.2 ρ, ?_, fun j => PathSpace.tendsto_nhds_iff.1 h
    x₀ j _ (isCompact_Icc.prod (isCompact_closedBall _ _)) (prod_mono Subset.rfl hρT)⟩
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds q.2 hρ))

variable [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ E] in
/-- Twice an almost complex structure is invertible. -/
theorem isUnit_add_self {J : E →L[ℝ] E} (hJ : J * J = -1) : IsUnit (J + J) := by
  have h : (J + J) * (J + J) = -(4 : ℝ) • (1 : E →L[ℝ] E) := by
    rw [add_mul, mul_add, hJ]
    module
  refine ⟨⟨J + J, -(4⁻¹ : ℝ) • (J + J), ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, h, smul_smul]
    norm_num
  · rw [smul_mul_assoc, h, smul_smul]
    norm_num

/-- **Invertibility is open.**  Let structures that depend on a parameter tend in charts to almost
complex structures.  Their sums with the limit are eventually invertible, uniformly on compact sets
of parameters. -/
theorem eventually_isUnit_add [CompactSpace X] {W : Type*} [TopologicalSpace W] {Z L : Set W}
    (hL : IsCompact L) (hLZ : L ⊆ Z)
    {F : ι → W → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {F₀ : W → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hF : ∀ x₀ : X, ∀ q ∈ Z ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target,
      Tendsto (fun p : ι × (W × E) => coefficients (fun _ => F p.1 p.2.1) x₀ (0, p.2.2))
        (l ×ˢ 𝓝[Z ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target] q)
        (𝓝 (coefficients (fun _ => F₀ q.1) x₀ (0, q.2))))
    (hF₀ : ∀ x₀ : X, ContinuousOn (fun q : W × E => coefficients (fun _ => F₀ q.1) x₀ (0, q.2))
      (Z ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hsq : ∀ c ∈ Z, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), F₀ c x (F₀ c x v) = -v) :
    ∀ᶠ i in l, ∀ c ∈ L, ∀ x, IsUnit (endAt (fun _ => F i c) 0 x + endAt (fun _ => F₀ c) 0 x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have key : ∀ᶠ i in l, ∀ q ∈ L ×ˢ (univ : Set X),
      IsUnit (endAt (fun _ => F i q.1) 0 q.2 + endAt (fun _ => F₀ q.1) 0 q.2) := by
    refine (hL.prod isCompact_univ).induction_on
      (p := fun A => ∀ᶠ i in l, ∀ q ∈ A,
        IsUnit (endAt (fun _ => F i q.1) 0 q.2 + endAt (fun _ => F₀ q.1) 0 q.2))
      (Eventually.of_forall fun i q hq => hq.elim)
      (fun A B hAB hB => hB.mono fun i hi q hq => hi q (hAB hq))
      (fun A B hA hB => (hA.and hB).mono fun i hi q hq => hq.elim (hi.1 q) (hi.2 q))
      fun q₀ hq₀ => ?_
    set x₀ := q₀.2
    set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
    have hy₀ : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
    have hleft : φ.symm (φ x₀) = x₀ := φ.left_inv (mem_extChartAt_source x₀)
    have hmem : (q₀.1, φ x₀) ∈ Z ×ˢ φ.target := ⟨hLZ hq₀.1, hy₀⟩
    -- a sum of structures is invertible when that of the coefficients is
    have hunit : ∀ y ∈ φ.target, ∀ A B : ∀ x : X,
        TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        (IsUnit (coefficients (fun _ => A) x₀ (0, y) + coefficients (fun _ => B) x₀ (0, y)) ↔
          IsUnit (endAt (fun _ => A) 0 (φ.symm y) + endAt (fun _ => B) 0 (φ.symm y))) :=
      fun y hy A B => by
        obtain ⟨u, hu⟩ := exists_units_coefficients_eq x₀ hy
        rw [hu, hu, ← add_mul, ← mul_add, Units.isUnit_mul_units, Units.isUnit_units_mul]
    have hlim := (hF x₀ _ hmem).add (((hF₀ x₀ _ hmem).tendsto).comp tendsto_snd)
    have h2 : IsUnit (coefficients (fun _ => F₀ q₀.1) x₀ (0, φ x₀) +
        coefficients (fun _ => F₀ q₀.1) x₀ (0, φ x₀)) := by
      rw [hunit _ hy₀, hleft]
      exact isUnit_add_self (ContinuousLinearMap.ext (hsq _ (hLZ hq₀.1) x₀))
    have hev : ∀ᶠ p : ι × (W × E) in l ×ˢ 𝓝[Z ×ˢ φ.target] (q₀.1, φ x₀),
        IsUnit (coefficients (fun _ => F p.1 p.2.1) x₀ (0, p.2.2) +
          coefficients (fun _ => F₀ p.2.1) x₀ (0, p.2.2)) :=
      hlim.eventually (Units.isOpen.mem_nhds h2)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hev
    rw [nhdsWithin_prod_eq, (isOpen_extChartAt_target x₀).nhdsWithin_eq hy₀, mem_prod_iff] at hB
    obtain ⟨C, hC, D, hD, hCD⟩ := hB
    refine ⟨C ×ˢ (φ.source ∩ φ ⁻¹' D), ?_, ?_⟩
    · rw [show q₀ = (q₀.1, x₀) from rfl, nhdsWithin_prod_eq, nhdsWithin_univ]
      exact prod_mem_prod (nhdsWithin_mono _ hLZ hC)
        (inter_mem (extChartAt_source_mem_nhds x₀)
          ((continuousAt_extChartAt x₀).preimage_mem_nhds hD))
    · filter_upwards [hA] with i hi q hq
      obtain ⟨hqC, hqs, hqD⟩ := hq
      have hu := (hunit _ (φ.map_source hqs) (F i q.1) (F₀ q.1)).1
        (@hAB (i, (q.1, φ q.2)) ⟨hi, hCD ⟨hqC, hqD⟩⟩)
      rwa [φ.left_inv hqs] at hu
  exact key.mono fun i hi c hc x => hi (c, x) ⟨hc, mem_univ x⟩

variable {κ : Type*} [Fintype κ] (w σ : κ → ℂ → ℝ) (K₀ : Family E X)
  (A₀ A : κ → PathSpace.Family E X)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The family `K₀` and, with the weights `w`, the differences of the paths `A` and `A₀` along the
coordinates `σ`. -/
def addPaths : Family E X := fun z x => (endAt (fun _ => K₀ z) 0 x +
  ∑ m, w m z • (endAt (A m) (σ m z) x - endAt (A₀ m) (σ m z) x) : E →L[ℝ] E)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- With `N = addPaths + K₀`, the almost complex structures `N K₀ N⁻¹`. -/
def followPaths : Family E X := fun z x =>
  (deformStructure (endAt (fun _ => addPaths w σ K₀ A₀ A z) 0 x) (endAt (fun _ => K₀ z) 0 x)
    (endAt (fun _ => K₀ z) 0 x) : E →L[ℝ] E)

variable {w σ K₀ A₀ A}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Where only one path has a weight, equal to one, and `K₀` is its old value, the sum is its new
value. -/
theorem addPaths_of_weight {z : ℂ} {m : κ} (h1 : w m z = 1) (h0 : ∀ j, j ≠ m → w j z = 0) {x : X}
    (hK₀ : endAt (fun _ => K₀ z) 0 x = endAt (A₀ m) (σ m z) x) :
    endAt (fun _ => addPaths w σ K₀ A₀ A z) 0 x = endAt (A m) (σ m z) x := by
  show endAt (fun _ => K₀ z) 0 x + ∑ m, w m z • (endAt (A m) (σ m z) x -
    endAt (A₀ m) (σ m z) x) = _
  rw [Finset.sum_eq_single m (fun j _ hj => by rw [h0 j hj, zero_smul])
    fun h => absurd (Finset.mem_univ m) h, h1, one_smul, hK₀, add_sub_cancel]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Where the weights sum to one, `K₀` is the old value of all paths and these have one new value,
the sum is this value. -/
theorem addPaths_of_sum {z : ℂ} (hw : ∑ m, w m z = 1) {x : X} {B : E →L[ℝ] E}
    (hA₀ : ∀ m, endAt (A₀ m) (σ m z) x = endAt (fun _ => K₀ z) 0 x)
    (hA : ∀ m, endAt (A m) (σ m z) x = B) :
    endAt (fun _ => addPaths w σ K₀ A₀ A z) 0 x = B := by
  show endAt (fun _ => K₀ z) 0 x + ∑ m, w m z • (endAt (A m) (σ m z) x -
    endAt (A₀ m) (σ m z) x) = _
  simp only [hA, hA₀, ← Finset.sum_smul, hw, one_smul, add_sub_cancel]

omit [FiniteDimensional ℝ E] in
/-- The coefficients of the sum. -/
theorem coefficients_addPaths (x₀ : X) {q : ℂ × E}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    familyCoefficients (addPaths w σ K₀ A₀ A) x₀ q = familyCoefficients K₀ x₀ q +
      ∑ m, w m q.1 • (coefficients (A m) x₀ (σ m q.1, q.2) -
        coefficients (A₀ m) x₀ (σ m q.1, q.2)) := by
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ hq
  have h := fun F : Family E X => hu (fun _ => F q.1) 0
  refine (h _).trans ((congrArg (fun a : E →L[ℝ] E => ↑u * a * ↑u⁻¹)
    (show _ = endAt (fun _ => K₀ q.1) 0 _ + ∑ m, w m q.1 • (endAt (A m) (σ m q.1) _ -
      endAt (A₀ m) (σ m q.1) _) from rfl)).trans ?_)
  rw [show familyCoefficients K₀ x₀ q = _ from h K₀]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => by
    rw [hu (A m) (σ m q.1), hu (A₀ m) (σ m q.1)])

omit [FiniteDimensional ℝ E] in
/-- The coefficients of the almost complex structures. -/
theorem coefficients_followPaths (x₀ : X) {q : ℂ × E}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    familyCoefficients (followPaths w σ K₀ A₀ A) x₀ q =
      deformStructure (familyCoefficients (addPaths w σ K₀ A₀ A) x₀ q)
        (familyCoefficients K₀ x₀ q) (familyCoefficients K₀ x₀ q) := by
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ hq
  have h := fun F : Family E X => hu (fun _ => F q.1) 0
  rw [show familyCoefficients (addPaths w σ K₀ A₀ A) x₀ q = _ from h _,
    show familyCoefficients K₀ x₀ q = _ from h _, deformStructure_conj]
  exact h _

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The family consists of almost complex structures. -/
theorem followPaths_sq {z : ℂ} {x : X}
    (hsq : ∀ v : TangentSpace 𝓘(ℝ, E) x, K₀ z x (K₀ z x v) = -v)
    (hunit : IsUnit (endAt (fun _ => addPaths w σ K₀ A₀ A z) 0 x + endAt (fun _ => K₀ z) 0 x))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    followPaths w σ K₀ A₀ A z x (followPaths w σ K₀ A₀ A z x v) = -v :=
  ContinuousLinearMap.ext_iff.1 (deformStructure_mul_self (I := endAt (fun _ => K₀ z) 0 x)
    (ContinuousLinearMap.ext hsq) (by rwa [sub_add_add_cancel])) v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Where the sum is a given almost complex structure, so is the family. -/
theorem followPaths_eq {z : ℂ} {x : X} {B : E →L[ℝ] E} (hB : B * B = -1)
    (hsq : ∀ v : TangentSpace 𝓘(ℝ, E) x, K₀ z x (K₀ z x v) = -v)
    (hunit : IsUnit (endAt (fun _ => addPaths w σ K₀ A₀ A z) 0 x + endAt (fun _ => K₀ z) 0 x))
    (h : endAt (fun _ => addPaths w σ K₀ A₀ A z) 0 x = B) :
    endAt (fun _ => followPaths w σ K₀ A₀ A z) 0 x = B := by
  subst h
  exact deformStructure_self hB (ContinuousLinearMap.ext hsq) hunit

/-- **The sums converge**, with their coefficients, when the paths do. -/
theorem isSmoothLimit_addPaths (hw : ∀ m, ContDiffOn ℝ ∞ (w m) puncturedTriangle)
    (hσ : ∀ m, ContDiffOn ℝ ∞ (σ m) puncturedTriangle)
    (hσ01 : ∀ m, MapsTo (σ m) puncturedTriangle (Icc 0 1))
    (hK₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients K₀ x₀) (familyDomain E x₀))
    {A : ι → κ → PathSpace.Family E X}
    (hA : ∀ i m x₀, ContDiffOn ℝ ∞ (coefficients (A i m) x₀) (PathSpace.chartDomain E x₀))
    (hA₀ : ∀ m x₀, ContDiffOn ℝ ∞ (coefficients (A₀ m) x₀) (PathSpace.chartDomain E x₀))
    (hlim : ∀ m, Tendsto (fun i => A i m) l (𝓝 (A₀ m))) (x₀ : X) :
    IsSmoothLimit l (familyDomain E x₀)
      (fun i => familyCoefficients (addPaths w σ K₀ A₀ (A i)) x₀) (familyCoefficients K₀ x₀) := by
  have hs := uniqueDiffOn_familyDomain (E := E) x₀
  have ht : UniqueDiffOn ℝ (PathSpace.chartDomain E x₀) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hφ : ∀ m, ContDiffOn ℝ ∞ (fun q : ℂ × E => (σ m q.1, q.2)) (familyDomain E x₀) := fun m =>
    ((hσ m).comp contDiff_fst.contDiffOn fun q hq => hq.1).prodMk contDiff_snd.contDiffOn
  have hφm : ∀ m, MapsTo (fun q : ℂ × E => (σ m q.1, q.2)) (familyDomain E x₀)
      (PathSpace.chartDomain E x₀) := fun m q hq => ⟨hσ01 m hq.1, hq.2⟩
  have hpath := fun m => (isSmoothLimit_path (fun i => hA i m) (hA₀ m) (hlim m) x₀).comp hs ht
    (.const hs (hφ m)) (fun _ => hφm m) (hφm m)
  have hsub := fun m => IsSmoothLimit.comp_left hs isOpen_univ
    (g := fun p : (ℝ × (E →L[ℝ] E)) × (E →L[ℝ] E) => p.1.1 • (p.1.2 - p.2))
    (contDiff_fst.fst.smul (contDiff_fst.snd.sub contDiff_snd)).contDiffOn
    (((IsSmoothLimit.const hs ((hw m).comp (g := w m) contDiff_fst.contDiffOn
      fun q (hq : q ∈ familyDomain E x₀) => hq.1)).prodMk hs (hpath m)).prodMk hs
        (.const hs ((hA₀ m x₀).comp (hφ m) (hφm m))))
    (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
  refine (IsSmoothLimit.comp_left hs isOpen_univ
    (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1 + p.2)
    (contDiff_fst.add contDiff_snd).contDiffOn ((IsSmoothLimit.const hs (hK₀ x₀)).prodMk hs
      (.sum hs Finset.univ hsub)) (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)).congr
    (fun i q hq => coefficients_addPaths x₀ hq.2) fun q _ => ?_
  simp

/-- **The almost complex structures converge**, with their coefficients, when the paths do. -/
theorem isSmoothLimit_followPaths (hw : ∀ m, ContDiffOn ℝ ∞ (w m) puncturedTriangle)
    (hσ : ∀ m, ContDiffOn ℝ ∞ (σ m) puncturedTriangle)
    (hσ01 : ∀ m, MapsTo (σ m) puncturedTriangle (Icc 0 1))
    (hK₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients K₀ x₀) (familyDomain E x₀))
    (hsq : ∀ z ∈ puncturedTriangle, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), K₀ z x (K₀ z x v) = -v)
    {A : ι → κ → PathSpace.Family E X}
    (hA : ∀ i m x₀, ContDiffOn ℝ ∞ (coefficients (A i m) x₀) (PathSpace.chartDomain E x₀))
    (hA₀ : ∀ m x₀, ContDiffOn ℝ ∞ (coefficients (A₀ m) x₀) (PathSpace.chartDomain E x₀))
    (hlim : ∀ m, Tendsto (fun i => A i m) l (𝓝 (A₀ m)))
    (hunit : ∀ i, ∀ z ∈ puncturedTriangle, ∀ x : X,
      IsUnit (endAt (fun _ => addPaths w σ K₀ A₀ (A i) z) 0 x + endAt (fun _ => K₀ z) 0 x))
    (x₀ : X) :
    IsSmoothLimit l (familyDomain E x₀)
      (fun i => familyCoefficients (followPaths w σ K₀ A₀ (A i)) x₀)
      (familyCoefficients K₀ x₀) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs := uniqueDiffOn_familyDomain (E := E) x₀
  set t : Set ((E →L[ℝ] E) × (E →L[ℝ] E)) := {p | IsUnit (p.1 - p.2 + (p.2 + p.2))}
  have ht : IsOpen t := Units.isOpen.preimage (by fun_prop)
  have hg : ContDiffOn ℝ ∞
      (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => deformStructure p.1 p.2 p.2) t := by
    intro p hp
    obtain ⟨u, hu⟩ := hp
    have hr := u.contDiffAt_ringInverse (n := (∞ : ℕ∞ω))
    rw [hu] at hr
    have hN : ContDiff ℝ ∞ fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1 - p.2 + (p.2 + p.2) :=
      (contDiff_fst.sub contDiff_snd).add (contDiff_snd.add contDiff_snd)
    exact ((hN.contDiffAt.clm_comp contDiffAt_snd).clm_comp
      (hr.comp (f := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1 - p.2 + (p.2 + p.2)) p
        hN.contDiffAt)).contDiffWithinAt
  -- invertibility in the chart
  have hconj : ∀ q ∈ familyDomain E x₀, ∀ F : Family E X,
      IsUnit (endAt (fun _ => F q.1) 0 ((extChartAt 𝓘(ℝ, E) x₀).symm q.2) +
        endAt (fun _ => K₀ q.1) 0 ((extChartAt 𝓘(ℝ, E) x₀).symm q.2)) →
      (familyCoefficients F x₀ q, familyCoefficients K₀ x₀ q) ∈ t := fun q hq F hF => by
    obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ hq.2
    have h := fun F : Family E X => hu (fun _ => F q.1) 0
    show IsUnit (_ - _ + (_ + _))
    rw [sub_add_add_cancel, show familyCoefficients F x₀ q = _ from h F,
      show familyCoefficients K₀ x₀ q = _ from h K₀, ← add_mul, ← mul_add, Units.isUnit_mul_units,
      Units.isUnit_units_mul]
    exact hF
  have hself : ∀ q ∈ familyDomain E x₀,
      (familyCoefficients K₀ x₀ q, familyCoefficients K₀ x₀ q) ∈ t := fun q hq =>
    hconj q hq K₀ (isUnit_add_self (ContinuousLinearMap.ext (hsq q.1 hq.1 _)))
  refine (IsSmoothLimit.comp_left hs ht hg
    ((isSmoothLimit_addPaths hw hσ hσ01 hK₀ hA hA₀ hlim x₀).prodMk hs (.const hs (hK₀ x₀)))
    (fun i q hq => hconj q hq _ (hunit i q.1 hq.1 _)) hself).congr
    (fun i q hq => coefficients_followPaths x₀ hq.2) fun q hq => ?_
  exact (deformStructure_of_eq rfl (hself q hq)).symm

end FurtherTheory.FloerNaturality
