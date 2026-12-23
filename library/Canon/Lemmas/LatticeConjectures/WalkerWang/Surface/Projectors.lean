/-
The plaquette operators of a pointed model are commuting orthogonal projections.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Representation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The plaquette operators of a pointed model as projections

The operators of families of classes form a representation by monomial operators of modulus one,
so the operator of the opposite family is the adjoint one. The averages over the classes of one
plaquette are then symmetric idempotents that commute with each other, and on admissible vectors
they are the plaquette operators.

## Main results

* `LatticeConjectures.PointedLift.gaugeOp_neg`: the adjoint of an operator of the representation.
* `LatticeConjectures.PointedLift.plaquetteOp_projections`: symmetry, idempotence and commutation
  on admissible vectors.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P]
  [DecidableEq P] (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})
  (bd : (P → A) →+ (E → A)) (φ : (P → A) → (E → A) → Circle)
  (hφ : ∀ σ τ lam, φ (σ + τ) lam = φ σ (lam + bd τ) * φ τ lam)
  (hcol : ∀ p (s : A) c lam, K.LiftsTo b.1 c lam →
    ∃ c', K.LiftsTo b.1 c' (lam + bd (Pi.single p s)) ∧
      L.loopOp T B b p (K.proj s) (EuclideanSpace.single c 1) =
        (φ (Pi.single p s) lam : ℂ) • EuclideanSpace.single c' 1)

include hφ hcol

/-- An operator of the representation moves an admissible configuration to one, with a factor of
modulus one. -/
theorem exists_gaugeOp_single (k : P → A ⧸ K.kernel) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v) :
    ∃ c', (∀ v, T.IsAdmissibleAt Γ b.1 c' v) ∧ ∃ z : Circle,
      K.gaugeOp L b k (EuclideanSpace.single c 1) =
        (z : ℂ) • EuclideanSpace.single c' 1 := by
  obtain ⟨lam, hlam⟩ := K.exists_liftsTo b L.trivalent hc
  choose σ hσ using fun p => QuotientAddGroup.mk_surjective (k p)
  obtain rfl : (fun p => (σ p : A ⧸ K.kernel)) = k := funext hσ
  obtain ⟨c', h', e'⟩ := K.gaugeOp_single L b bd φ hφ hcol σ hlam
  exact ⟨c', K.isAdmissibleAt_of_liftsTo b L.trivalent h', _, e'⟩

/-- The operator of the opposite family is the adjoint operator. -/
theorem gaugeOp_neg (k : P → A ⧸ K.kernel) :
    K.gaugeOp L b (-k) = (K.gaugeOp L b k).adjoint := by
  classical
  have hinv : ∀ (j : P → A ⧸ K.kernel) {c : (x : E ⊕ V) → T.SiteBasis Γ x},
      (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ∀ {c'} {z : Circle},
      K.gaugeOp L b j (EuclideanSpace.single c 1) = (z : ℂ) • EuclideanSpace.single c' 1 →
      K.gaugeOp L b (-j) (EuclideanSpace.single c' 1) =
        ((z : ℂ))⁻¹ • EuclideanSpace.single c 1 := by
    intro j c hc c' z e
    have h := LinearMap.congr_fun (K.gaugeOp_comp L b bd φ hφ hcol (-j) j)
      (EuclideanSpace.single c 1)
    rw [LinearMap.comp_apply, e, map_smul, neg_add_cancel, K.gaugeOp_zero L b bd φ hφ hcol,
      ContinuousLinearMap.coe_coe, toEuclideanCLM_diagonal_single, if_pos hc, one_smul] at h
    rw [← h, inv_smul_smul₀ (Circle.coe_ne_zero z)]
  have horth : ∀ i j : (x : E ⊕ V) → T.SiteBasis Γ x,
      inner ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ)) =
        if i = j then 1 else 0 := fun i j => by
    simpa using orthonormal_iff_ite.1 (EuclideanSpace.basisFun _ ℂ).orthonormal i j
  refine (LinearMap.eq_adjoint_iff_basis (EuclideanSpace.basisFun _ ℂ).toBasis
    (EuclideanSpace.basisFun _ ℂ).toBasis _ _).2 fun d c => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  by_cases hd : ∀ v, T.IsAdmissibleAt Γ b.1 d v
  · obtain ⟨d', hd', w, ed⟩ := K.exists_gaugeOp_single L b bd φ hφ hcol (-k) hd
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · obtain ⟨c', -, z, ec⟩ := K.exists_gaugeOp_single L b bd φ hφ hcol k hc
      by_cases h : c = d'
      · subst h
        have h2 := hinv (-k) hd ed
        rw [neg_neg] at h2
        rw [ed, h2, inner_smul_left, inner_smul_right, horth, horth, if_pos rfl, if_pos rfl,
          ← Circle.coe_inv_eq_conj, Circle.coe_inv]
      · have hne : d ≠ c' := by
          rintro rfl
          have h2 := hinv k hc ec
          rw [ed] at h2
          have := congrArg (fun x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) => x d') h2
          simp [Circle.coe_ne_zero, Ne.symm h] at this
        rw [ed, ec, inner_smul_left, inner_smul_right]
        simp [horth, hne, Ne.symm h]
    · have hne : c ≠ d' := fun h => hc (h ▸ hd')
      rw [ed, K.gaugeOp_single_of_not L b k hc, inner_smul_left]
      simp [horth, Ne.symm hne]
  · rw [K.gaugeOp_single_of_not L b _ hd, inner_zero_left]
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · obtain ⟨c', hc', z, ec⟩ := K.exists_gaugeOp_single L b bd φ hφ hcol k hc
      have hne : d ≠ c' := fun h => hd (h ▸ hc')
      rw [ec, inner_smul_right]
      simp [horth, hne]
    · rw [K.gaugeOp_single_of_not L b k hc, inner_zero_right]

/-- **The plaquette operators on admissible vectors** are symmetric, idempotent and commute. -/
theorem plaquetteOp_projections
    {x y : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hx : ∀ v, T.vertexProj Γ b v x = x) (hy : ∀ v, T.vertexProj Γ b v y = y) (p : P) :
    inner ℂ (L.plaquetteOp T B b p x) y = inner ℂ x (L.plaquetteOp T B b p y) ∧
      L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x ∧
      ∀ q, L.plaquetteOp T B b p (L.plaquetteOp T B b q x) =
        L.plaquetteOp T B b q (L.plaquetteOp T B b p x) := by
  classical
  let := Fintype.ofEquiv M (Equiv.ofBijective _ K.labelOf_bijective).symm
  let U := fun p (g : A ⧸ K.kernel) => K.gaugeOp L b (Pi.single p g)
  have hfix : ∀ {w} (k : P → A ⧸ K.kernel), ∀ v,
      T.vertexProj Γ b v (K.gaugeOp L b k w) = K.gaugeOp L b k w := fun {w} k => by
    rw [← K.gaugeOp_zero_eq_self_iff L b bd φ hφ hcol, ← LinearMap.comp_apply,
      K.gaugeOp_comp L b bd φ hφ hcol, zero_add]
  have havg : ∀ p {w}, (∀ v, T.vertexProj Γ b v w = w) → L.plaquetteOp T B b p w =
      (Fintype.card (A ⧸ K.kernel) : ℂ)⁻¹ • ∑ g, U p g w :=
    fun p {_} hw => K.plaquetteOp_apply_eq_average L b bd φ hφ hcol p hw
  have hfixAvg : ∀ p {w}, (∀ v, T.vertexProj Γ b v w = w) → ∀ v,
      T.vertexProj Γ b v (L.plaquetteOp T B b p w) = L.plaquetteOp T B b p w := fun p {w} hw v => by
    simp only [havg p hw, map_smul, map_sum, U, hfix]
  have htwice : ∀ p q {w}, (∀ v, T.vertexProj Γ b v w = w) →
      L.plaquetteOp T B b p (L.plaquetteOp T B b q w) =
        ((Fintype.card (A ⧸ K.kernel) : ℂ)⁻¹ * (Fintype.card (A ⧸ K.kernel) : ℂ)⁻¹) •
          ∑ g, ∑ h, K.gaugeOp L b (Pi.single p g + Pi.single q h) w := fun p q {w} hw => by
    rw [havg p (hfixAvg q hw), havg q hw]
    simp only [U, map_smul, map_sum, Finset.smul_sum, smul_smul, ← LinearMap.comp_apply,
      K.gaugeOp_comp L b bd φ hφ hcol]
  refine ⟨?_, ?_, fun q => ?_⟩
  · rw [havg p hx, havg p hy, inner_smul_left, inner_smul_right, sum_inner, inner_sum, map_inv₀,
      Complex.conj_natCast]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun g => ?_
    simp only [U, Equiv.neg_apply, Pi.single_neg, K.gaugeOp_neg L b bd φ hφ hcol,
      LinearMap.adjoint_inner_right]
  · rw [htwice p p hx, havg p hx]
    simp only [← Pi.single_add]
    have hre : ∀ g, (∑ h, K.gaugeOp L b (Pi.single p (g + h)) x) = ∑ h, U p h x := fun g =>
      Fintype.sum_equiv (Equiv.addLeft g) _ _ fun _ => rfl
    simp only [hre, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_one]
  · rw [htwice p q hx, htwice q p hx, Finset.sum_comm]
    simp only [add_comm (Pi.single p _) (Pi.single q _)]

end LatticeConjectures.PointedLift
