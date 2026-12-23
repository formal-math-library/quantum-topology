/-
First properties of the Vassiliev filtration of the free module on the isotopy classes of links.
-/
import Canon.Knot.VassilievFiltration
import Canon.Lemmas.Knot.HomCountLimit
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Vassiliev.KnotDegreeTwo
import Canon.Lemmas.Vassiliev.WavyLink

/-!
# The Vassiliev filtration

Let `F_d = Knot.vassilievFiltration R I M n d` be the terms of the Vassiliev filtration of the
free `R`-module on the isotopy classes of links with `n` components in `M`.

## Main statements

* `Knot.vassilievFiltration_zero`, `Knot.vassilievFiltration_succ_le`,
  `Knot.vassilievFiltration_antitone`: `F_0` is the whole module and the terms decrease.
* `Knot.vassilievFiltration_succ_le_ker_iff`: a linear map vanishes on `F_{d + 1}` exactly when
  its values on the basis form a Vassiliev invariant of order at most `d`;
  `Knot.Link.IsVassilievOfOrderLE.exists_linearMap`: every Vassiliev invariant of order at most
  `d` extends to a linear map that vanishes on `F_{d + 1}`.
* `Knot.single_notMem_vassilievFiltration_succ`: no basis element lies in `F_{d + 1}`.
* `Knot.vassilievFiltration_strictAnti`: for links with two components in `ℝ³` and real
  coefficients the terms decrease strictly.
* `Knot.vassilievFiltration_one_eq_ker`, `Knot.vassilievFiltration_two_eq_one`: for knots in
  `ℝ³` the term `F_1` consists of the elements whose coefficients add up to zero, and
  `F_2 = F_1`.
* `Knot.vassilievFiltration_sphere_eq_map`, `Knot.exists_linearEquiv_vassilievFiltration_sphere`:
  the terms of the 3-sphere are the images of the terms of `ℝ³` under the inverse stereographic
  projection, which identifies the two free modules.
-/

open scoped Manifold

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {R : Type*} [CommRing R] {n : ℕ}

/-- The alternating sum over the sequences of `k + 1` truth values is the alternating sum over
those with first entry true minus the alternating sum over those with first entry false. -/
theorem sum_neg_one_pow_card_filter_false_smul_cons {A : Type*} [AddCommGroup A] {k : ℕ}
    (f : (Fin (k + 1) → Bool) → A) :
    ∑ ε : Fin (k + 1) → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f ε =
      ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (Fin.cons true ε) -
        ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (Fin.cons false ε) := by
  have hs : ∀ (m : ℕ) (ε : Fin m → Bool),
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card =
        ∏ j, if ε j = false then (-1 : ℤ) else 1 := fun m ε => by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  refine ((Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun ε _ => ?_
    show _ • f (Fin.cons true ε) = _
    rw [hs, hs, Fin.prod_univ_succ]
    simp
  · refine Finset.sum_congr rfl fun ε _ => ?_
    show _ • f (Fin.cons false ε) = _
    rw [hs, hs, Fin.prod_univ_succ]
    simp

/-- The alternating sum over the two resolutions of a single double point is the difference of
the two values. -/
theorem sum_neg_one_pow_card_filter_false_smul_fin_one {A : Type*} [AddCommGroup A]
    (f : (Fin 1 → Bool) → A) :
    ∑ ε : Fin 1 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f ε =
      f (fun _ => true) - f (fun _ => false) := by
  have h1 : (fun _ : Fin 1 => true) ≠ fun _ => false := fun h => by simpa using congrFun h 0
  have e : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
    ext ε
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hε : ε 0 with _ | _
    · right
      funext j
      rw [Subsingleton.elim j 0, hε]
    · left
      funext j
      rw [Subsingleton.elim j 0, hε]
  rw [e, Finset.sum_pair h1]
  simp [sub_eq_add_neg]

/-- The element of a singular link with `d` double points and a complete resolution of it lies
in the `d`-th term of the Vassiliev filtration. -/
theorem sum_single_mem_vassilievFiltration {d : ℕ} (K : MarkedSingularLink I M n d)
    {T : (Fin d → Bool) → Link I M n} (hT : K.IsUnsignedResolution T) :
    ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      Finsupp.single (Quot.mk (Link.IsotopicB (I := I) (M := M) (n := n)) (T ε)) (1 : R) ∈
        vassilievFiltration R I M n d :=
  Submodule.subset_span ⟨K, T, hT, rfl⟩

/-- A singular link with one double point gives the difference of its two resolutions: for a
complete resolution `T` of it, the basis element of the link named true minus the one of the
link named false lies in the term `F_1` of the Vassiliev filtration. -/
theorem single_sub_single_mem_vassilievFiltration_one (K : MarkedSingularLink I M n 1)
    {T : (Fin 1 → Bool) → Link I M n} (hT : K.IsUnsignedResolution T) :
    Finsupp.single (Quot.mk (Link.IsotopicB (I := I) (M := M) (n := n)) (T fun _ => true)) (1 : R) -
      Finsupp.single (Quot.mk _ (T fun _ => false)) 1 ∈ vassilievFiltration R I M n 1 := by
  have h := sum_single_mem_vassilievFiltration (R := R) K hT
  rwa [sum_neg_one_pow_card_filter_false_smul_fin_one] at h

/-- In a manifold without boundary the term `F_0` of the Vassiliev filtration is the whole free
module: a link is a singular link without double points. -/
theorem vassilievFiltration_zero [BoundarylessManifold I M] : vassilievFiltration R I M n 0 = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single q r =>
    obtain ⟨L, rfl⟩ := Quot.exists_rep q
    have h1 : Finsupp.single (Quot.mk (Link.IsotopicB (I := I) (M := M) (n := n)) L) (1 : R) ∈
        vassilievFiltration R I M n 0 := by
      have h := sum_single_mem_vassilievFiltration (R := R) (MarkedSingularLink.ofLink L)
        (T := fun _ => L) ((MarkedSingularLink.isUnsignedResolution_iff_of_zero _ _).2 fun _ => rfl)
      simpa using h
    have e : Finsupp.single (Quot.mk (Link.IsotopicB (I := I) (M := M) (n := n)) L) r =
        r • Finsupp.single (Quot.mk _ L) (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ h1

/-- The terms of the Vassiliev filtration decrease: `F_{d + 1} ⊆ F_d`.  A singular link with
`d + 1` double points is the difference of the two singular links with `d` double points in
which its first double point is resolved. -/
theorem vassilievFiltration_succ_le [BoundarylessManifold I M] (d : ℕ) :
    vassilievFiltration R I M n (d + 1) ≤ vassilievFiltration R I M n d := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨K, T, hT, rfl⟩
  have e : ∀ (b : Bool) (ε : Fin d → Bool),
      Function.extend Fin.succ ε (fun _ => b) = Fin.cons b ε := by
    intro b ε
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨l, hl⟩; exact Fin.succ_ne_zero l hl),
        Fin.cons_zero]
    · rw [(Fin.succ_injective d).extend_apply, Fin.cons_succ]
  obtain ⟨K₁, -, hT₁⟩ := hT.exists_face (Fin.succ_injective d) fun _ => true
  obtain ⟨K₂, -, hT₂⟩ := hT.exists_face (Fin.succ_injective d) fun _ => false
  simp only [e] at hT₁ hT₂
  rw [SetLike.mem_coe, sum_neg_one_pow_card_filter_false_smul_cons]
  exact Submodule.sub_mem _ (sum_single_mem_vassilievFiltration K₁ hT₁)
    (sum_single_mem_vassilievFiltration K₂ hT₂)

/-- The terms of the Vassiliev filtration form a decreasing chain of submodules. -/
theorem vassilievFiltration_antitone [BoundarylessManifold I M] : Antitone (vassilievFiltration R I M n) :=
  antitone_nat_of_succ_le vassilievFiltration_succ_le

/-- A linear map whose values on the basis of the free module on the isotopy classes of links form
a Vassiliev invariant of order at most `d` vanishes on the term `F_{d + 1}` of the Vassiliev
filtration. -/
theorem vassilievFiltration_succ_le_ker {A : Type*} [AddCommGroup A] [Module R A] (d : ℕ)
    (φ : (Quot (Link.IsotopicB (I := I) (M := M) (n := n)) →₀ R) →ₗ[R] A)
    (h : Link.IsVassilievOfOrderLE d fun L => φ (Finsupp.single (Quot.mk _ L) 1)) :
    vassilievFiltration R I M n (d + 1) ≤ LinearMap.ker φ := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨K, T, hT, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
  simp only [map_zsmul]
  exact h.2 (d + 1) K T (Nat.lt_succ_self d) hT

/-- A linear map out of the free module on the isotopy classes of links vanishes on the term
`F_{d + 1}` of the Vassiliev filtration exactly when its values on the basis form a Vassiliev
invariant of order at most `d`. -/
theorem vassilievFiltration_succ_le_ker_iff [BoundarylessManifold I M] {A : Type*} [AddCommGroup A] [Module R A] (d : ℕ)
    (φ : (Quot (Link.IsotopicB (I := I) (M := M) (n := n)) →₀ R) →ₗ[R] A) :
    vassilievFiltration R I M n (d + 1) ≤ LinearMap.ker φ ↔
      Link.IsVassilievOfOrderLE d fun L => φ (Finsupp.single (Quot.mk _ L) 1) := by
  constructor
  · intro h
    refine ⟨fun L L' hL => congrArg (fun q => φ (Finsupp.single q 1)) (Quot.sound hL),
      fun k K T hk hT => ?_⟩
    have h1 := h (vassilievFiltration_antitone (R := R) (Nat.succ_le_of_lt hk)
      (sum_single_mem_vassilievFiltration K hT))
    rw [LinearMap.mem_ker, map_sum] at h1
    simpa only [map_zsmul] using h1
  · exact vassilievFiltration_succ_le_ker d φ

/-- A Vassiliev invariant of order at most `d` with values in an `R`-module extends to a linear
map on the free `R`-module on the isotopy classes of links, which vanishes on the term
`F_{d + 1}` of the Vassiliev filtration. -/
theorem Link.IsVassilievOfOrderLE.exists_linearMap (R : Type*) [CommRing R] {A : Type*}
    [AddCommGroup A] [Module R A] {d : ℕ} {v : Link I M n → A}
    (hv : Link.IsVassilievOfOrderLE d v) :
    ∃ φ : (Quot (Link.IsotopicB (I := I) (M := M) (n := n)) →₀ R) →ₗ[R] A,
      (∀ L, φ (Finsupp.single (Quot.mk _ L) 1) = v L) ∧
        vassilievFiltration R I M n (d + 1) ≤ LinearMap.ker φ := by
  have hφ : ∀ L : Link I M n, Finsupp.lift A R _ (Quot.lift v hv.1)
      (Finsupp.single (Quot.mk _ L) 1) = v L := fun L => by
    simp [Finsupp.lift_apply]
  refine ⟨Finsupp.lift A R _ (Quot.lift v hv.1), hφ, vassilievFiltration_succ_le_ker d _ ?_⟩
  simpa only [hφ] using hv

/-- For a ring with `0 ≠ 1` no basis element of the free module on the isotopy classes of links
lies in a term `F_{d + 1}` of the Vassiliev filtration: the linear map with the value `1` on
every basis element, the sum of the coefficients, vanishes on `F_1`. -/
theorem single_notMem_vassilievFiltration_succ [Nontrivial R] (L : Link I M n) (d : ℕ) :
    Finsupp.single (Quot.mk (Link.IsotopicB (I := I) (M := M) (n := n)) L) (1 : R) ∉
      vassilievFiltration R I M n (d + 1) := by
  obtain ⟨φ, hφ, hker⟩ := (Link.isVassilievOfOrderLE_const (I := I) (M := M) (n := n) d
    (1 : R)).exists_linearMap R
  intro h
  have h1 := hker h
  rw [LinearMap.mem_ker, hφ] at h1
  exact one_ne_zero h1

/-! ### Links with two components in `ℝ³` -/

/-- For links with two components in `ℝ³` and real coefficients the Vassiliev filtration
decreases strictly: a polynomial of degree `d` in the linking number vanishes on `F_{d + 1}` and
not on `F_d`. -/
theorem vassilievFiltration_strictAnti :
    StrictAnti (vassilievFiltration ℝ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) := by
  refine strictAnti_nat_of_succ_lt fun d => lt_of_le_of_ne (vassilievFiltration_succ_le d) ?_
  intro h
  cases d with
  | zero =>
    refine single_notMem_vassilievFiltration_succ (R := ℝ) (unlink 2) 0 ?_
    rw [h, vassilievFiltration_zero]
    exact Submodule.mem_top
  | succ d =>
    obtain ⟨v, hv, hv'⟩ := Vassiliev.exists_isVassilievOfOrderLE_succ_and_not d
    obtain ⟨φ, hφ, hker⟩ := hv.exists_linearMap ℝ
    rw [h] at hker
    have h2 := (vassilievFiltration_succ_le_ker_iff d φ).1 hker
    simp only [hφ] at h2
    exact hv' h2

/-- The difference of the Hopf link and the trivial link with two components does not lie in
the term `F_2` of the Vassiliev filtration: the linking number, a Vassiliev invariant of order
at most `1`, separates them. -/
theorem single_hopfLink_sub_single_unlink_notMem_vassilievFiltration_two :
    Finsupp.single (Quot.mk _ hopfLink) (1 : ℤ) - Finsupp.single (Quot.mk _ (unlink 2)) 1 ∉
      vassilievFiltration ℤ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 2 := by
  obtain ⟨φ, hφ, hker⟩ :=
    (Link.isVassilievOfOrderLE_one_linkingNumber (n := 2) 0 1).exists_linearMap ℤ
  intro h
  have h1 := hker h
  rw [LinearMap.mem_ker, map_sub, hφ, hφ, Link.linkingNumber_hopfLink (by decide),
    Link.linkingNumber_unlink] at h1
  omega

/-! ### Knots in `ℝ³` -/

/-- For knots in `ℝ³` every basis element differs from the one of the trivial knot by an element
of the term `F_1` of the Vassiliev filtration: every knot is unknotted by crossing changes. -/
theorem single_sub_single_unknot_mem_vassilievFiltration_one
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Finsupp.single (Quot.mk _ K) (1 : R) - Finsupp.single (Quot.mk _ unknot) 1 ∈
      vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 1 := by
  have h := (vassilievFiltration_succ_le_ker_iff 0
    (vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 1).mkQ).1 (by simp)
  have h1 := h.apply_eq_unlink_of_zero K
  rw [unlink_one_eq_unknot] at h1
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
  exact h1

/-- For knots in `ℝ³` the term `F_1` of the Vassiliev filtration consists of the elements whose
coefficients add up to zero. -/
theorem vassilievFiltration_one_eq_ker :
    vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 1 =
      LinearMap.ker (Finsupp.linearCombination R fun _ : Quot (Link.IsotopicB
        (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) => (1 : R)) := by
  apply le_antisymm
  · refine (vassilievFiltration_succ_le_ker_iff 0 _).2 ?_
    simpa using Link.isVassilievOfOrderLE_const (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      (n := 1) 0 (1 : R)
  · intro x hx
    have e : (vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 1).mkQ =
        (Finsupp.linearCombination R fun _ => (1 : R)).smulRight
          ((vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 1).mkQ
            (Finsupp.single (Quot.mk _ unknot) 1)) := by
      refine Finsupp.lhom_ext fun q r => ?_
      obtain ⟨K, rfl⟩ := Quot.exists_rep q
      have h1 := single_sub_single_unknot_mem_vassilievFiltration_one (R := R) K
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero] at h1
      have e2 : Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓡 3)
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) K) r =
          r • Finsupp.single (Quot.mk _ K) (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [LinearMap.smulRight_apply, Finsupp.linearCombination_single, smul_eq_mul, mul_one, e2,
        map_smul, Submodule.mkQ_apply, h1, Submodule.mkQ_apply]
    have h2 := LinearMap.congr_fun e x
    rw [LinearMap.smulRight_apply, LinearMap.mem_ker.1 hx, zero_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h2
    exact h2

/-- For knots in `ℝ³` the terms `F_1` and `F_2` of the Vassiliev filtration coincide: a Vassiliev
invariant of knots of order at most one has order zero. -/
theorem vassilievFiltration_two_eq_one :
    vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 2 =
      vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 1 := by
  refine le_antisymm (vassilievFiltration_succ_le 1) ?_
  have h := (vassilievFiltration_succ_le_ker_iff 1
    (vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 2).mkQ).1 (by simp)
  have h0 := (vassilievFiltration_succ_le_ker_iff 0 _).2
    (Vassiliev.isVassilievOfOrderLE_zero_of_one h)
  simpa using h0

/-! ### The 3-sphere -/

/-- The terms of the Vassiliev filtration of the 3-sphere, the unit sphere of `ℝ⁴`, are the
images of the terms of `ℝ³` under the linear map that takes the class of a link of `ℝ³` to the
class of its image under the inverse stereographic projection. -/
theorem vassilievFiltration_sphere_eq_map (R : Type*) [CommRing R] (n d : ℕ) :
    vassilievFiltration R (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n d =
      (vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n d).map
        (Finsupp.lmapDomain R R (Quot.map Link.toSphere fun _ _ h => h.toSphere)) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro x ⟨K, T, hT, rfl⟩
    obtain ⟨K', T', hT', hiso⟩ := Vassiliev.exists_resolution_toSphere K T hT
    refine ⟨_, sum_single_mem_vassilievFiltration K' hT', ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [map_zsmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 2
    exact (Quot.sound (hiso ε)).symm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 ?_
    rintro x ⟨K, T, hT, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sum]
    have h := sum_single_mem_vassilievFiltration (R := R)
      (K.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective)
      (hT.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective)
    convert h using 2
    rw [map_zsmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

/-- The inverse stereographic projection gives a bijection from the isotopy classes of links of
`ℝ³` to the isotopy classes of links of the 3-sphere. -/
theorem bijective_quotMap_toSphere (n : ℕ) :
    Function.Bijective (Quot.map Link.toSphere (fun _ _ h => Link.IsotopicB.toSphere h) :
      Quot (Link.IsotopicB (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (n := n)) →
        Quot (Link.IsotopicB (I := 𝓡 3) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (n := n))) := by
  constructor
  · rintro ⟨L⟩ ⟨L'⟩ h
    exact Quot.sound (Link.isotopic_toSphere_iff.1
      ((Link.isotopic_equivalence.eqvGen_iff).1 (Quot.eqvGen_exact h)))
  · rintro ⟨L⟩
    obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere L
    exact ⟨Quot.mk _ k, (Quot.sound hk).symm⟩

/-- The free modules on the isotopy classes of links of `ℝ³` and of the 3-sphere, the unit
sphere of `ℝ⁴`, are identified by the linear isomorphism that takes the class of a link of `ℝ³`
to the class of its image under the inverse stereographic projection, and this isomorphism
takes every term of the Vassiliev filtration of `ℝ³` onto the term of the 3-sphere. -/
theorem exists_linearEquiv_vassilievFiltration_sphere (R : Type*) [CommRing R] (n : ℕ) :
    ∃ e : (Quot (Link.IsotopicB (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (n := n)) →₀ R) ≃ₗ[R]
        (Quot (Link.IsotopicB (I := 𝓡 3) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (n := n)) →₀ R),
      (∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
        e (Finsupp.single (Quot.mk _ L) 1) = Finsupp.single (Quot.mk _ L.toSphere) 1) ∧
      ∀ d, (vassilievFiltration R (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n d).map
          (e : (Quot (Link.IsotopicB (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (n := n)) →₀ R)
            →ₗ[R] _) =
        vassilievFiltration R (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n d := by
  refine ⟨Finsupp.domLCongr (Equiv.ofBijective _ (bijective_quotMap_toSphere n)), fun L => ?_,
    fun d => ?_⟩
  · rw [Finsupp.domLCongr_single]
    rfl
  · rw [vassilievFiltration_sphere_eq_map]
    congr 1
    refine Finsupp.lhom_ext fun q r => ?_
    rw [LinearEquiv.coe_coe, Finsupp.domLCongr_single, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rfl

end Knot
