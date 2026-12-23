/-
The discriminant of the vacua at a general divisor is not zero.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.Velocity
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Discriminant.Vacuum
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Immersion
import Canon.Lemmas.FurtherProofs.LaszloVacuum.PolarVelocity
import Canon.Lemmas.FurtherProofs.LaszloVacuum.WordFamilies

/-!
# The discriminant is not zero

Let the vacua of one level have no common zero and separate the classes of representations.  Their
values then separate tangent vectors at some class near any given one.  So do the loops with simple
poles at the points of a divisor, if the bundle has no endomorphisms with such poles, and hence the
determinant of the values of the vacua at these loops is not zero.

## Main results

* `LaszloVacuum.exists_forall_mfderiv_eq_zero_of_vacua`: the values separate tangent vectors.
* `LaszloVacuum.exists_det_pointOperator_ne_zero`: the determinant is not zero.
-/

noncomputable section

open Set Filter
open scoped Manifold TensorProduct ContDiff MatrixGroups Topology Matrix.Norms.L2Operator
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
open FurtherTheory.Faithful FlatConnection LaszloHitchin LaszloLoops LaszloRoute QuantumRep.SUn
open UpperHalfPlane

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

/-- If all determinants of the values of forms of `V` at the vectors `u` vanish, the vectors are
dependent on `V`. -/
theorem exists_sum_apply_eq_zero {J E : Type*} [Fintype J] [DecidableEq J] [AddCommGroup E]
    [Module ℂ E] {V : Submodule ℂ (Module.Dual ℂ E)} {u : J → E}
    (h : ∀ φ : J → Module.Dual ℂ E, (∀ i, φ i ∈ V) →
      (Matrix.of fun i j => φ i (u j)).det = 0) :
    ∃ x : J → ℂ, x ≠ 0 ∧ ∀ φ ∈ V, ∑ j, x j * φ (u j) = 0 := by
  let T : V →ₗ[ℂ] J → ℂ := LinearMap.pi fun j => (Module.Dual.eval ℂ E (u j)).comp V.subtype
  have hT : LinearMap.range T < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    choose φ hφ using fun i => LinearMap.range_eq_top.1 htop (Pi.single i 1)
    have h1 := h (fun i => φ i) fun i => (φ i).2
    rw [show (Matrix.of fun i j => (φ i).1 (u j)) = 1 from Matrix.ext fun i j =>
      (congrFun (hφ i) j).trans (by
        simp only [Matrix.one_apply, Pi.single_apply, eq_comm])] at h1
    exact one_ne_zero (Matrix.det_one.symm.trans h1)
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hT
  have hx : ∀ v, f v = ∑ j, f (Pi.single j 1) * v j := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum, mul_comm]
  refine ⟨fun j => f (Pi.single j 1), fun h0 => hf (LinearMap.ext fun v => ?_), fun φ hφ => ?_⟩
  · rw [hx, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [congrFun h0 j, Pi.zero_apply, zero_mul]
  · exact (hx _).symm.trans (hle ⟨⟨φ, hφ⟩, rfl⟩)

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {κ : Q.Total → List (RootFactor N) → ℂ} {m : ℕ+}
  (hκ : IsComparison Q hN h hh κ) (hA1 : ∀ ρ : Rep g N, ∃ w, Glues h ρ w)
  [FiniteDimensional ℂ (vacuaFibre hN m (mirrorMarking h))]
  (hbase : ∀ (ρ : Rep g N) (w : List (RootFactor N)), Glues h ρ w →
    ∃ φ ∈ vacuaFibre hN m (mirrorMarking h), φ (loopOrbitVector hN m w) ≠ 0)
  (hsep : ∀ (ρ ρ' : Rep g N) (w w' : List (RootFactor N)), Glues h ρ w → Glues h ρ' w' →
    ρ.toModuli ≠ ρ'.toModuli → ∃ φ ∈ vacuaFibre hN m (mirrorMarking h),
      φ (loopOrbitVector hN m w) = 0 ∧ φ (loopOrbitVector hN m w') ≠ 0)

include hκ hA1 hbase hsep

/-- **The values of the vacua separate tangent vectors** at some class of every non-empty open
set. -/
theorem exists_forall_mfderiv_eq_zero_of_vacua {O : Set (irreducibleModuli g N 0)} (hO : IsOpen O)
    (hOne : O.Nonempty) : letI := Q.charted
    ∃ m₁ ∈ O, ∀ γ : ℝ → IrreducibleRep g N 0, IsSmoothFamilyAt 𝓘(ℝ) γ 0 → (γ 0).toModuli = m₁ →
      ∀ w : ℝ → List (RootFactor N), (∀ᶠ t in 𝓝 0, Glues h (γ t).1 (w t)) →
      ∀ a : ℂ, (∀ φ ∈ vacuaFibre hN m (mirrorMarking h), HasDerivAt
        (fun t => φ (loopOrbitVector hN m (w t))) (a * φ (loopOrbitVector hN m (w 0))) 0) →
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g N)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin (moduliDim g N))) = 0 := by
  let e := Module.finBasis ℂ (vacuaFibre hN m (mirrorMarking h))
  choose F hF hFφ using fun i => hκ.exists_section m (e i).1 (e i).2
  have hext : ∀ T : Module.Dual ℂ (vacuumModule hN m) →ₗ[ℂ] ℂ, (∀ i, T (e i).1 = 0) →
      ∀ φ ∈ vacuaFibre hN m (mirrorMarking h), T φ = 0 := fun T hT φ hφ =>
    LinearMap.congr_fun (e.ext (f₁ := T ∘ₗ Submodule.subtype _) (f₂ := 0) hT) ⟨φ, hφ⟩
  have hsurj := (isOpenQuotientMap_toModuli (g := g) (n := N) (d := 0)).surjective
  have hne : ∀ (p : IrrTotal Q) {ρ : IrreducibleRep g N 0} {w}, Glues h ρ.1 w →
      ρ.toModuli = Q.projIrr p → κ p.1 w ^ (m : ℕ) ≠ 0 := fun p ρ w hw hp =>
    pow_ne_zero _ (hκ.ne_zero ρ.1 w p.1 hw (congrArg Subtype.val hp).symm)
  have hval : ∀ (p : IrrTotal Q) {ρ : IrreducibleRep g N 0} {w}, Glues h ρ.1 w →
      ρ.toModuli = Q.projIrr p → ∀ i, F i p.1 = κ p.1 w ^ (m : ℕ) *
        (e i).1 (loopOrbitVector hN m w) := fun p ρ w hw hp i =>
    hFφ i ρ.1 w p.1 hw (congrArg Subtype.val hp).symm
  have h0 : ∀ p : IrrTotal Q, ∃ i, F i p.1 ≠ 0 := fun p => by
    obtain ⟨ρ, hρ⟩ := hsurj (Q.projIrr p)
    obtain ⟨w, hw⟩ := hA1 ρ.1
    obtain ⟨φ, hφ, hφ0⟩ := hbase ρ.1 w hw
    by_contra! hall
    refine hφ0 (hext (Module.Dual.eval ℂ _ (loopOrbitVector hN m w)) (fun i => ?_) φ hφ)
    exact (mul_eq_zero.1 ((hval p hw hρ i).symm.trans (hall i))).resolve_left (hne p hw hρ)
  have hsep' : ∀ p q : IrrTotal Q, (∀ i j, F i p.1 * F j q.1 = F j p.1 * F i q.1) →
      Q.projIrr p = Q.projIrr q := fun p q hpq => by
    obtain ⟨ρ, hρ⟩ := hsurj (Q.projIrr p)
    obtain ⟨w, hw⟩ := hA1 ρ.1
    obtain ⟨ρ', hρ'⟩ := hsurj (Q.projIrr q)
    obtain ⟨w', hw'⟩ := hA1 ρ'.1
    by_contra hpq'
    obtain ⟨φ, hφ, hφ0, hφ1⟩ := hsep ρ.1 ρ'.1 w w' hw hw' fun h1 => hpq' (by
      rw [← hρ, ← hρ']
      exact Subtype.ext h1)
    obtain ⟨j, hj⟩ := h0 p
    -- the combination of the sections that vanishes at `p` vanishes at `q`
    have h1 := hext ((F j p.1 * κ q.1 w' ^ (m : ℕ)) • Module.Dual.eval ℂ _
      (loopOrbitVector hN m w') - (F j q.1 * κ p.1 w ^ (m : ℕ)) •
        Module.Dual.eval ℂ _ (loopOrbitVector hN m w)) (fun i => by
        have h2 := hpq i j
        rw [hval p hw hρ i, hval q hw' hρ' i] at h2
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.Dual.eval_apply, smul_eq_mul]
        linear_combination -h2) φ hφ
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.Dual.eval_apply, smul_eq_mul, hφ0,
      mul_zero, sub_zero] at h1
    exact mul_ne_zero (mul_ne_zero hj (hne q hw' hρ')) hφ1 h1
  obtain ⟨m₁, hm₁, h1⟩ := exists_forall_mfderiv_eq_zero Q (s := fun i p => F i p.1)
    (fun i => (hF i).2.1) h0 hsep' hO hOne
  refine ⟨m₁, hm₁, fun γ hγ hγm w hw a ha => h1 γ hγ hγm
    (fun i t => (e i).1 (loopOrbitVector hN m (w t))) a ?_ fun i => ha _ (e i).2⟩
  filter_upwards [hw] with t ht p hp
  exact ⟨_, hval p ht hp.symm⟩

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

/-- **The discriminant of the vacua is not zero** at some bundle, if a bundle and its deformations
have no endomorphisms with simple poles at the points of the divisor. -/
theorem exists_det_pointOperator_ne_zero (b : Module.Basis B ℂ (sl (Fin N) ℂ)) {q : L → ℍ}
    {f : L → ℂ → ℂ} {c : L → LaurentSeries ℂ}
    (hf : ∀ l, IsPolarFunction (mirrorMarking h) (q l) (f l))
    (hfc : ∀ l, (c l).IsExpansionAtZero fun s => f l (Complex.I + s))
    (hq : ∀ l, (q l : ℂ) ∉ markedOrbit (mirrorMarking h))
    (hqq : ∀ l l' y, mirrorMarking h y • q l = q l' → l = l') {ρ₀ : IrreducibleRep g N 0}
    (hρ₀ : ∀ᶠ ρ : Rep g N in 𝓝 ρ₀.1, HasNoPolarEndomorphism (mirrorMarking h) ρ.value q) :
    ∃ φ : Option (L × B) → Module.Dual ℂ (vacuumModule hN m),
      (∀ i, φ i ∈ vacuaFibre hN m (mirrorMarking h)) ∧
      ∃ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)), Glues h ρ.1 w ∧
        (Matrix.of fun i j => φ i (pointOperator hN m b c j (loopOrbitVector hN m w))).det ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  obtain ⟨W, hW, hWo, hρW⟩ := mem_nhds_iff.1 (continuous_subtype_val.continuousAt.eventually hρ₀)
  obtain ⟨_, ⟨ρ₁, hρ₁, rfl⟩, h1⟩ := exists_forall_mfderiv_eq_zero_of_vacua hκ hA1 hbase hsep
    (isOpenQuotientMap_toModuli.isOpenMap W hWo) ⟨_, ρ₀, hρW, rfl⟩
  obtain ⟨w, hw⟩ := hA1 ρ₁.1
  by_contra! hcon
  obtain ⟨x, hx, hxφ⟩ := exists_sum_apply_eq_zero (V := vacuaFibre hN m (mirrorMarking h))
    (u := fun j => pointOperator hN m b c j (loopOrbitVector hN m w)) fun φ hφ => hcon φ hφ ρ₁ w hw
  let y : L → sl (Fin N) ℂ := fun l => ∑ a, x (some (l, a)) • b a
  have hyφ : ∀ φ ∈ vacuaFibre hN m (mirrorMarking h), φ (matrixAction (vacuumRep hN m)
      (polarSeries c y) (loopOrbitVector hN m w)) = -x none * φ (loopOrbitVector hN m w) :=
    fun φ hφ => by
      have h2 := hxφ φ hφ
      rw [Fintype.sum_option, Fintype.sum_prod_type] at h2
      rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm, ← h2, matrixAction_polarSeries]
      refine congrArg₂ (· + ·) rfl ?_
      rw [LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [y, op, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rfl
  obtain ⟨L', hL'⟩ := exists_isWordCurve (hN := hN) w (trace_polarSeries (c := c) (y := y))
  have hw' : Glues h ρ₁.1 (wordAt L' 0) := by
    obtain ⟨A, B, h2, h3, h4, h5, h6, h7⟩ := hw
    refine ⟨A, B, h2, h3, h4, h5, h6, ?_⟩
    filter_upwards [h7, self_mem_nhdsWithin] with s hs hs0
    rw [hs, hL'.loopMatrix_zero s hs0]
  obtain ⟨γ, r, A, B', rfl, hF, hγ, hγL⟩ :=
    exists_isWordFamilyAt_of_affine hg hN hh hL'.exists_affine hw'
  have hval : ∀ t x, Rep.value (γ t).1 x = (γ t).holonomy (FreeGroup.of x) := fun t =>
    values_tuple (γ t)
  obtain ⟨a, ha⟩ := hL'.exists_hasDerivAt m
  have h2 := h1 γ hγ rfl (wordAt L') hγL (a - x none) fun φ hφ => (ha φ).congr_deriv (by
    rw [hyφ φ hφ, hL'.loopOrbitVector_zero]
    ring)
  obtain ⟨T, hT⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (by omega) (γ 0)
  obtain ⟨k, hk, hkT⟩ := exists_velocityCocycle Q.smooth_iff (by omega) hγ hT (1 : ℝ)
  obtain ⟨C, -, hC0, hC⟩ := (hT.eq_zero_iff k).1 (hkT.symm.trans h2)
  have hy := eq_zero_of_isWordFamilyAt hg hh hF hC0 (fun x => by
    simpa only [zero_add, smul_eq_mul, mul_one, hC, hval] using hk x) hL' hf hfc hq hqq (hW hρ₁)
  have hx' : ∀ l a, x (some (l, a)) = 0 := fun l =>
    Fintype.linearIndependent_iff.1 b.linearIndependent _ (congrFun hy l)
  obtain ⟨φ, hφ, hφ0⟩ := hbase (γ 0).1 w hw
  have h3 := hxφ φ hφ
  rw [Fintype.sum_option, Finset.sum_eq_zero fun p _ => by rw [hx' p.1 p.2, zero_mul],
    add_zero] at h3
  exact hx (funext fun j => j.rec ((mul_eq_zero.1 h3).resolve_right hφ0) fun p => hx' p.1 p.2)

end LaszloVacuum
