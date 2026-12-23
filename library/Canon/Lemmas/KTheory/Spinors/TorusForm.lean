/-
Spinors of the Lie algebra restricted to the maximal torus.
-/
import Canon.Lemmas.KTheory.Spinors.Planes
import Canon.Lemmas.KTheory.Spinors.SpinOrientation
import Canon.Lemmas.Lie.CompactStrata.RootPlanes
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Spinors of the Lie algebra on the maximal torus

Spinors of `𝔤 × ℝ^d` of a simply connected compact form are, on the maximal torus, the spinors of
the fixed space `𝔱 × ℝ^d` tensor a space with one vector for each set of positive roots, of
weight `ρ` less the roots of the set and of parity the number of these roots.  So their graded
character is the Weyl denominator `e^ρ ∏ (1 - e^(-α))` times the spinors of the fixed space, up
to the sign of the grading.

## Main results

* `KTheory.Spinors.exists_torus_form`: the restriction to the torus.
* `KTheory.Spinors.sum_planeSign_single`: the alternating sum of the weights is the product over
  the positive roots.
-/

noncomputable section

open Matrix NormedSpace Module LieStrata
open scoped Matrix.Norms.L2Operator Kronecker

namespace KTheory.Spinors

variable {ι : Type*} [Fintype ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- The weight `ρ` less the roots of a set of planes. -/
def planeWeight {P : ℕ} (b : LieAlgebra.Basis ι H) (ρ : ι → ℤ) (β : Fin P → ι → ℤ)
    (s : Fin P → Bool) : ι → ℤ :=
  ρ - ∑ j, if s j then rootWeight b (β j) else 0

omit [LieRing L] [LieAlgebra ℂ L] [Fintype ι] in
/-- **The alternating sum over sets is the product** `e^ρ ∏ (1 - e^(-a j))`. -/
theorem sum_planeSign_single {P : ℕ} (ρ : ι → ℤ) (a : Fin P → ι → ℤ) :
    ∑ s : Fin P → Bool, AddMonoidAlgebra.single (ρ - ∑ j, if s j then a j else 0) (planeSign s) =
      AddMonoidAlgebra.single ρ 1 * ∏ j, (1 - AddMonoidAlgebra.single (-a j) (1 : ℤ)) := by
  classical
  have h : ∀ j, (1 - AddMonoidAlgebra.single (-a j) (1 : ℤ)) =
      ∑ s : Bool, AddMonoidAlgebra.single (if s then -a j else 0) (if s then (-1 : ℤ) else 1) :=
    fun j => by
      simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_neg]
      abel
  simp only [h, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum,
    AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single, one_mul, planeSign]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- The squared length of a skew-Hermitian matrix is minus the trace of its square. -/
theorem form_eq_neg_trace {A : MatrixConj G} (hA : A.outᴴ = -A.out) :
    (MatrixConj.form A : ℂ) = -Matrix.trace (A.out * A.out) := by
  rw [← Matrix.trace_neg, ← neg_mul, ← hA]
  simp only [MatrixConj.form, Complex.ofReal_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  exact Finset.sum_comm

/-- Weights of half sums of roots give the eigenvalues of the turns by `π` times the roots. -/
theorem turnPhase_eq_weightCharacter {P : ℕ} {β : Fin P → ι → ℤ} {ρ : ι → ℤ}
    (hρ : 2 • ρ = ∑ j, rootWeight b (β j)) (s : Fin P → Bool) (y : ι → ℝ) :
    turnPhase (fun j => Real.pi * rootForm b (β j) y) s =
      weightCharacter (planeWeight b ρ β s) y := by
  have h2 : (2 : ℝ) * weightForm ρ y = ∑ j, rootForm b (β j) y := by
    simp only [← weightForm_rootWeight, weightForm_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := congrFun hρ l
    simp only [Pi.smul_apply, Finset.sum_apply] at h
    rw [← Finset.mul_sum, ← Int.cast_sum, ← h, two_nsmul]
    push_cast
    ring
  have h3 : weightForm (planeWeight b ρ β s) y =
      weightForm ρ y - ∑ j, if s j then rootForm b (β j) y else 0 := by
    simp only [planeWeight, ← weightForm_rootWeight, weightForm_apply, Pi.sub_apply,
      Finset.sum_apply, Int.cast_sub, Int.cast_sum, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h4 : (∑ j, if s j then -((Real.pi * rootForm b (β j) y : ℝ) : ℂ)
      else ((Real.pi * rootForm b (β j) y : ℝ) : ℂ)) =
        ((2 * Real.pi * (weightForm ρ y - ∑ j, if s j then rootForm b (β j) y else 0) : ℝ) :
          ℂ) := by
    rw [mul_sub, show 2 * Real.pi * weightForm ρ y = Real.pi * (2 * weightForm ρ y) by ring, h2,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> push_cast <;> ring
  rw [turnPhase, weightCharacter, h3, h4]
  congr 1
  push_cast
  ring

/-- If the turns by `π` times the roots are trivial at the unit vectors, the sum of the roots is
even. -/
theorem exists_half_sum [DecidableEq ι] {P : ℕ} {β : Fin P → ι → ℤ}
    (h : ∀ i, turnPhase (fun j => Real.pi * rootForm b (β j) (Pi.single i 1))
      (fun _ => false) = 1) :
    ∃ ρ : ι → ℤ, 2 • ρ = ∑ j, rootWeight b (β j) := by
  have heven : ∀ i, Even (∑ j, rootWeight b (β j) i) := fun i => by
    have h4 := h i
    have h6 : ∀ j, rootForm b (β j) (Pi.single i 1) = (rootWeight b (β j) i : ℝ) := fun j => by
      rw [← weightForm_rootWeight, weightForm_single]
    simp only [turnPhase, Bool.false_eq_true, if_false, h6, Complex.ofReal_mul,
      Complex.ofReal_intCast, ← Finset.mul_sum, ← Int.cast_sum] at h4
    obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 h4
    refine ⟨N, ?_⟩
    have h7 : ((∑ j, rootWeight b (β j) i : ℤ) : ℂ) = ((N + N : ℤ) : ℂ) := by
      refine mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
        Complex.I_ne_zero) ?_
      push_cast at hN ⊢
      linear_combination hN
    exact_mod_cast h7
  choose ρ hρ using heven
  exact ⟨ρ, funext fun i => by rw [Pi.smul_apply, Finset.sum_apply, hρ i, two_nsmul]⟩

/-- **Turns on a module of spinors.**  For coordinates `Φ` of a representation with spinors `S`
in which a connected family of group elements of determinant one on `S` turns planes, `S` is in a
unitary basis the spinors of `ℝ^(2k)` tensor the sign vectors. -/
theorem exists_unitary_spinorModule {K V : Type*} [Group K] [TopologicalSpace K] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [MulAction K V] {q : V → ℝ} (S : SpinorModule K V q)
    {k P : ℕ} (hk : S.m = k + P) (Φ : ((Fin (2 * k) → ℝ) × (Fin P → ℂ)) →ₗ[ℝ] V)
    (hq : ∀ u z, q (Φ (u, z)) = u ⬝ᵥ u + ∑ j, Complex.normSq (z j))
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {γ : Y → K} (hγ : Continuous γ)
    {θ : Y → Fin P → ℝ} (hθ : Continuous θ) {y₀ : Y} (hγ₀ : γ y₀ = 1) (hθ₀ : θ y₀ = 0)
    (hdet : ∀ y, (S.rep (γ y)).det = 1)
    (hrot : ∀ y u z, γ y • Φ (u, z) =
      Φ (u, fun j => Complex.exp (2 * θ y j * Complex.I) * z j)) :
    ∃ (U : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ k) × (Fin P → Bool)) ℂ) (σ : ℤˣ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ u, S.clifford (Φ (u, 0)) * U = U * (complexGamma k u ⊗ₖ 1)) ∧
      (S.evenProj - S.oddProj) * U =
        ((σ : ℤ) : ℂ) • (U * (spinorGrading k ⊗ₖ diagonal fun s => (planeSign s : ℂ))) ∧
      ∀ y, S.rep (γ y) * U = U * diagonal fun i => turnPhase (θ y) i.2 := by
  refine exists_unitary_turns hk (S.clifford ∘ₗ Φ) ?_ (fun w => S.clifford_conjTranspose (Φ w))
    ?_ (fun w => ?_) (S.continuous_rep.comp hγ) hθ (by simp [hγ₀]) hθ₀ hdet fun y u z => ?_
  · rintro ⟨u, z⟩
    rw [LinearMap.comp_apply, S.clifford_mul_self, hq, Complex.coe_smul]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := S.oddProj_mul_self
    rw [mul_sub, sub_mul, sub_mul, h1, h2, h3, h4, sub_zero, zero_sub, sub_neg_eq_add, h5]
  · obtain ⟨h1, h2⟩ := S.evenProj_clifford (Φ w)
    rw [LinearMap.comp_apply, sub_mul, mul_sub, h1, h2, neg_sub]
  · simp only [LinearMap.comp_apply, Function.comp_apply]
    rw [S.rep_clifford, hrot]

variable [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {d : ℕ}

omit [DecidableEq ι] in
/-- **Coordinates of the Lie algebra times `ℝ^d` for a maximal torus.**  The space is
`(𝔱 × ℝ^d) × ℂ^P`, orthogonally, the torus turning the `j`-th line by the positive root `β j`. -/
theorem exists_torus_coordinates (hF : IsCompactFrame (matrixSubmonoid G) φ b τ) (d : ℕ) :
    ∃ (P : ℕ) (β : Fin P → ι → ℤ)
      (Ψ : (((ι → ℝ) × EuclideanSpace ℝ (Fin d)) × (Fin P → ℂ)) ≃ₗ[ℝ] ThomSpace G d),
      Function.Injective β ∧ Set.range β = positiveRootSet b ∧
      (∀ w z, thomForm (Ψ (w, z)) = thomForm (Ψ (w, 0)) + ∑ j, Complex.normSq (z j)) ∧
      (∀ (v : ThomSpace G d) x, v.1.out.out = torusDir b φ x → Ψ ((x, v.2.out), 0) = v) ∧
      ∀ (g : G) y, toMatrix G g = torusPoint b φ y → ∀ w z, g • Ψ (w, z) =
        Ψ (w, fun j => Complex.exp (2 * Real.pi * Complex.I * rootForm b (β j) y) * z j) := by
  have hG := hF.isCompactForm
  have hcl : IsClosed (matrixSubmonoid G : Set (Matrix n n ℂ)) := hG.isCompact.isClosed
  obtain ⟨P, β, ev, hβinj, hβ, hev, hnorm⟩ :=
    hF.exists_rootVectors fun X hX => conjTranspose_eq_neg hX
  have hev0 : ∀ j, ev j ≠ 0 := fun j h => by
    have h1 := hnorm j
    rw [h] at h1
    simp at h1
  set A := planeVector b τ ev with hAdef
  have hmem : ∀ w, φ (A w) ∈ Gauge.lieAlgebra (matrixSubmonoid G) := fun w =>
    (hF.mem_lieAlgebra _).2 ⟨_, hF.conj_planeVector ev w.1 w.2, rfl⟩
  let Φ : (((ι → ℝ) × EuclideanSpace ℝ (Fin d)) × (Fin P → ℂ)) →ₗ[ℝ] ThomSpace G d :=
    { toFun := fun w => (⟨MatrixConj.mk (φ (A (w.1.1, w.2))),
        (mem_adjointSubspace_iff hcl).2 (hmem _)⟩, WithTrivialAction.mk w.1.2)
      map_add' := fun v w => Prod.ext (Subtype.ext (by
        show φ (A _) = φ (A _) + φ (A _)
        rw [← map_add, ← map_add]
        rfl)) rfl
      map_smul' := fun r w => Prod.ext (Subtype.ext (by
        show φ (A _) = r • φ (A _)
        rw [← LinearMap.map_smul_of_tower, ← map_smul]
        rfl)) rfl }
  have hΦ : ∀ w, (Φ w).1.out.out = φ (A (w.1.1, w.2)) := fun _ => rfl
  have hA0 : ∀ x, φ (A (x, 0)) = torusDir b φ x := fun x => by
    simp [hAdef, planeVector_apply, torusDir]
  have hskA : ∀ w, (φ (A w))ᴴ = -φ (A w) := fun w => conjTranspose_eq_neg (hmem w)
  have hform : ∀ w, thomForm (Φ w) = thomForm (Φ (w.1, 0)) + ∑ j, Complex.normSq (w.2 j) := by
    rintro ⟨⟨x, t⟩, z⟩
    refine Complex.ofReal_injective ?_
    simp only [thomForm, Complex.ofReal_add, Complex.ofReal_sum]
    rw [form_eq_neg_trace (A := (Φ ((x, t), z)).1.out) (hskA _),
      form_eq_neg_trace (A := (Φ ((x, t), 0)).1.out) (hskA _), hΦ, hΦ, hAdef,
      hF.trace_planeVector_mul_self hβ hev hβinj hnorm,
      hF.trace_planeVector_mul_self hβ hev hβinj hnorm]
    simp only [Pi.zero_apply, map_zero, Complex.ofReal_zero, Finset.sum_const_zero, sub_zero,
      neg_sub, show (Φ ((x, t), 0)).2 = (Φ ((x, t), z)).2 from rfl]
    ring
  have hnonneg : ∀ v : ThomSpace G d, 0 ≤ thomForm v := fun v => by
    refine add_nonneg ?_ (sq_nonneg _)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hΦinj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h0 := hform w
    rw [hw, show thomForm (0 : ThomSpace G d) = 0 by
      rw [thomForm, ← norm_toEuclidean_sq,
        show ((0 : ThomSpace G d).1.out : MatrixConj G) = 0 from rfl, map_zero, norm_zero,
        show WithTrivialAction.out (0 : ThomSpace G d).2 = 0 from rfl, norm_zero]
      simp] at h0
    have hz : 0 ≤ ∑ j, Complex.normSq (w.2 j) :=
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have hz0 : ∀ j, w.2 j = 0 := fun j => Complex.normSq_eq_zero.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1
        (show ∑ j, Complex.normSq (w.2 j) = 0 by linarith [hnonneg (Φ (w.1, 0))]) j
        (Finset.mem_univ j)
    refine Prod.ext (Prod.ext ?_ ?_) (funext hz0)
    · have h : torusDir b φ w.1.1 = 0 := by
        have h' : φ (A (w.1.1, w.2)) = 0 := congrArg (fun v : ThomSpace G d => v.1.out.out) hw
        rwa [funext hz0, show (fun _ : Fin P => (0 : ℂ)) = 0 from rfl, hA0] at h'
      have h1 : cartanVec b w.1.1 = 0 := by
        have h2 := hG.injective (h.trans (map_zero φ).symm)
        exact (smul_eq_zero.1 h2).resolve_left Complex.two_pi_I_ne_zero
      exact IsCompactFrame.cartanVec_injective (h1.trans (map_zero _).symm)
    · exact congrArg (fun v : ThomSpace G d => v.2.out) hw
  have hΦsurj : Function.Surjective Φ := fun v => by
    obtain ⟨u, hu, huv⟩ := (hF.mem_lieAlgebra _).1 ((mem_adjointSubspace_iff hcl).1 v.1.2)
    obtain ⟨⟨x, z⟩, hxz⟩ := hF.exists_planeVector_eq hβ hev hev0 hu
    refine ⟨((x, v.2.out), z), Prod.ext (Subtype.ext ?_) rfl⟩
    show φ (A (x, z)) = v.1.out.out
    rw [hAdef, hxz, huv]
    rfl
  refine ⟨P, β, LinearEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩, hβinj, hβ, fun w z => hform (w, z),
    fun v x hv => Prod.ext (Subtype.ext ((hA0 x).trans hv.symm)) rfl,
    fun g y hg w z => Prod.ext (Subtype.ext ?_) rfl⟩
  show toMatrix G g * φ (A _) * star (toMatrix G g) = φ (A _)
  rw [hg, hAdef, hF.torusPoint_mul_planeVector hev, mul_assoc,
    show torusPoint b φ y * star (torusPoint b φ y) = 1 by
      rw [← hg]; exact mem_unitaryGroup_iff.1 (g : Matrix.unitaryGroup n ℂ).2, mul_one]

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus as a continuous family in the group, on whose spinors it has determinant one. -/
theorem exists_torusHom (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)
    (S : SpinorModule G (ThomSpace G d) thomForm) :
    ∃ gT : (ι → ℝ) → G, (∀ y, toMatrix G (gT y) = torusPoint b φ y) ∧ Continuous gT ∧
      ∀ y, (S.rep (gT y)).det = 1 := by
  let εG : G ≃* matrixSubmonoid G :=
    G.toSubmonoid.equivMapOfInjective _ Subtype.val_injective
  let gT : (ι → ℝ) → G := fun y => εG.symm ⟨torusPoint b φ y, hF.torusPoint_mem y⟩
  have hgT : ∀ y, toMatrix G (gT y) = torusPoint b φ y := fun y =>
    congrArg Subtype.val (εG.apply_symm_apply ⟨torusPoint b φ y, hF.torusPoint_mem y⟩)
  exact ⟨gT, hgT, Topology.IsInducing.subtypeVal.continuous_iff.2
    (Topology.IsInducing.subtypeVal.continuous_iff.2
      (IsCompactFrame.continuous_torusPoint.congr fun y => (hgT y).symm)),
    hF.map_torusPoint_eq_one ((Matrix.detMonoidHom.comp S.rep).comp εG.symm.toMonoidHom)⟩

/-- **Spinors of the Lie algebra on the torus.**  For spinors of `𝔤 × ℝ^d` and a frame of `G`
there are an enumeration `β` of the positive roots, half their sum `ρ`, coordinates `e` of
`𝔱 × ℝ^d` and a unitary `U` such that the torus acts on the basis vector `(a, s)` by the weight
`planeWeight ρ β s`, the vectors of `𝔱 × ℝ^d` act by the spinors of `ℝ^(2k)` on `a`, and the
grading is, up to a sign, the product of the parities of `a` and `s`. -/
theorem exists_torus_form (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)
    (S : SpinorModule G (ThomSpace G d) thomForm) :
    ∃ (k P : ℕ) (β : Fin P → ι → ℤ) (ρ : ι → ℤ)
      (e : ((ι → ℝ) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (Fin (2 * k) → ℝ))
      (U : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ k) × (Fin P → Bool)) ℂ) (σ : ℤˣ),
      S.m = k + P ∧ Function.Injective β ∧ Set.range β = positiveRootSet b ∧
      2 • ρ = ∑ j, rootWeight b (β j) ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ (v : ThomSpace G d) x, v.1.out.out = torusDir b φ x →
        thomForm v = e (x, v.2.out) ⬝ᵥ e (x, v.2.out) ∧
          S.clifford v * U = U * (complexGamma k (e (x, v.2.out)) ⊗ₖ 1)) ∧
      (S.evenProj - S.oddProj) * U =
        ((σ : ℤ) : ℂ) • (U * (spinorGrading k ⊗ₖ diagonal fun s => (planeSign s : ℂ))) ∧
      ∀ (g : G) y, toMatrix G g = torusPoint b φ y →
        S.rep g * U = U * diagonal fun i => weightCharacter (planeWeight b ρ β i.2) y := by
  obtain ⟨P, β, Ψ, hβinj, hβ, hform, hfix, hact⟩ := exists_torus_coordinates hF d
  -- orthonormal coordinates of the fixed space
  set D : ℕ := finrank ℝ ((ι → ℝ) × EuclideanSpace ℝ (Fin d)) with hD
  have hdim : 2 * S.m = D + 2 * P := by
    rw [← S.finrank_eq, ← Ψ.finrank_eq, Module.finrank_prod, ← hD, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.finrank_real_complex,
      smul_eq_mul, mul_comm P]
  have hPm : S.m = (S.m - P) + P := by omega
  let emb : ThomSpace G d →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℂ (n × n) × EuclideanSpace ℝ (Fin d)) :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
      ((toEuclidean (G := G) ∘ₗ (adjointSubspace G).subtype).prodMap
        (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
  have hemb : ∀ v, ‖emb v‖ ^ 2 = thomForm v := fun v => by
    rw [WithLp.prod_norm_sq_eq_of_L2, thomForm, ← norm_toEuclidean_sq]
    rfl
  have hembinj : Function.Injective emb := fun v w h => by
    have h1 := congrArg WithLp.ofLp h
    refine Prod.ext (Subtype.ext (toEuclidean_injective ?_)) ?_
    · exact congrArg (fun p : EuclideanSpace ℂ (n × n) × EuclideanSpace ℝ (Fin d) => p.1) h1
    · exact congrArg (fun p : EuclideanSpace ℂ (n × n) × EuclideanSpace ℝ (Fin d) => p.2) h1
  obtain ⟨e, he⟩ := exists_coordinates
    (emb ∘ₗ Ψ.toLinearMap ∘ₗ LinearMap.inl ℝ ((ι → ℝ) × EuclideanSpace ℝ (Fin d)) (Fin P → ℂ))
    (hembinj.comp (Ψ.injective.comp fun a a' h => congrArg Prod.fst h))
    (p := 2 * (S.m - P)) (by omega)
  have he' : ∀ w, thomForm (Ψ (w, 0)) = e w ⬝ᵥ e w := fun w => by rw [he, ← hemb]; rfl
  -- the family on the torus
  obtain ⟨gT, hgT, hgTc, hdet⟩ := exists_torusHom hF S
  have htoMatrix : Function.Injective (toMatrix G) :=
    Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨U, σ, hUU, hUU', hUc, hUE, hUR⟩ := exists_unitary_spinorModule S hPm
    (Ψ.toLinearMap ∘ₗ (e.symm.toLinearMap.prodMap LinearMap.id))
    (fun u z => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply,
        LinearMap.id_apply]
      rw [hform, he', LinearEquiv.apply_symm_apply])
    hgTc (θ := fun y j => Real.pi * rootForm b (β j) y)
    (continuous_pi fun j => continuous_const.mul
      (rootForm b (β j)).continuous_of_finiteDimensional)
    (y₀ := 0) (htoMatrix ((hgT 0).trans IsCompactFrame.torusPoint_zero))
    (funext fun j => by simp) hdet (fun y u z => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply,
        LinearMap.id_apply]
      rw [hact _ y (hgT y)]
      congr 2
      funext j
      congr 2
      push_cast
      ring)
  -- half the sum of the roots
  obtain ⟨ρ, hρ⟩ := exists_half_sum (b := b) (β := β) fun i => by
    have h1 : gT (Pi.single i 1) = 1 :=
      htoMatrix ((hgT _).trans ((hF.torusPoint_eq_one_iff _).2 fun l => by
        by_cases hl : l = i
        · exact ⟨1, by simp [hl]⟩
        · exact ⟨0, by simp [hl]⟩))
    have h2 := hUR (Pi.single i 1)
    rw [h1, map_one, Matrix.one_mul] at h2
    have h3 := (congrArg (Uᴴ * ·) h2).trans (Matrix.mul_assoc Uᴴ U _).symm
    simp only [hUU, Matrix.one_mul] at h3
    have h5 := congrFun (congrFun h3 (⟨0, Nat.two_pow_pos _⟩, fun _ => false))
      (⟨0, Nat.two_pow_pos _⟩, fun _ => false)
    simpa using h5.symm
  refine ⟨S.m - P, P, β, ρ, e, U, σ, hPm, hβinj, hβ, hρ, hUU, hUU', fun v x hv => ?_, hUE,
    fun g y hg => ?_⟩
  · have hv' := hfix v x hv
    refine ⟨by rw [← he', hv'], ?_⟩
    rw [← hUc]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply,
      LinearMap.id_apply, LinearEquiv.symm_apply_apply, hv']
  · rw [show g = gT y from htoMatrix (hg.trans (hgT y).symm), hUR]
    simp only [turnPhase_eq_weightCharacter hρ]

end KTheory.Spinors

end
