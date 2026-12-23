import Canon.Lemmas.LanglandsStatement.Semipurity.LatticeTopHomology
import Canon.Lemmas.LanglandsStatement.Semipurity.HyperbolicSupport
import Canon.Lemmas.LanglandsStatement.Semipurity.ChartBound

/-!
# Lattices for the dual on a chart

On a chart isomorphic to affine space let `N` be the left module of the dual of `M`: its right
module over the Weyl algebra is resolved by the dual of a resolution of `M`. If `M` has lattices
stable under operators of order one, so has `N`, as the transpose of such an operator is its
negative plus a function: the hypothesis under which `ChartBound` gives the bound for `N` that
hyperbolic vanishing asks.

## Main results

* `Semipurity.transpose_op_add_mem_range`: transposes of operators of order one.
* `Semipurity.isLatticeModule_dual`: the lattices.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Monodromic

open scoped ModuleCat

noncomputable section

namespace Semipurity

section

variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] {e n : ℕ} {ψ : R →+* A}

/-- An antiautomorphism fixing the functions and negating the lifts of a frame sends an operator of
order one to its negative plus a function. -/
theorem transpose_op_add_mem_range (Φ : DifferentialFrame R A n) (τ : Aᵐᵒᵖ →+* A)
    (hψ : ∀ f, τ (MulOpposite.op (Φ.coeff f)) = Φ.coeff f) (hop : ∀ i, τ (MulOpposite.op (Φ.op i)) = -Φ.op i)
    {V : A} (hV : V ∈ Φ.orderLT 2) : τ (MulOpposite.op V) + V ∈ Φ.coeff.range := by
  obtain ⟨s, hs, rfl⟩ := hV
  refine DifferentialFrame.polyLT_induction
    (P := fun s => τ (MulOpposite.op (Φ.nf s)) + Φ.nf s ∈ Φ.coeff.range)
    (by simp) (fun p q hp hq => ?_) (fun α r hα => ?_) hs
  · simp only [map_add, MulOpposite.op_add] at hp hq ⊢
    rw [add_add_add_comm]
    exact add_mem hp hq
  rw [Φ.nf_monomial]
  rcases eq_or_ne α 0 with rfl | h
  · rw [Φ.opMonomial_zero, mul_one, hψ, ← map_add]
    exact ⟨_, rfl⟩
  obtain ⟨β, i, rfl⟩ := DifferentialFrame.exists_eq_add_single h
  rw [map_add, Finsupp.degree_single] at hα
  obtain rfl : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by omega)
  rw [zero_add, Φ.opMonomial_single, MulOpposite.op_mul, map_mul, hop, hψ, neg_mul, Φ.op_coeff]
  exact ⟨-Φ.der i r, by rw [map_neg]; abel⟩

variable {N : Type*} [AddCommGroup N] [Module A N] {v : Fin e → A}

/-- Right lattices stable under operators whose transposes are their negatives plus functions are
left lattices stable under these operators. -/
theorem HasStableLattices.of_transpose (τ : Aᵐᵒᵖ →+* A) (hτψ : ∀ f, τ (MulOpposite.op (ψ f)) = ψ f)
    (hτv : ∀ j, τ (MulOpposite.op (v j)) + v j ∈ ψ.range)
    (h : letI := Module.compHom N τ
      HasStableLattices (rightScalars ψ) fun j (x : N) => MulOpposite.op (v j) • x) :
    HasStableLattices ψ fun j (x : N) => v j • x := by
  let := Module.compHom N τ
  intro s
  obtain ⟨r, m, hs, hm⟩ := h s
  have hcomb : ∀ y, y ∈ (combination (rightScalars ψ) m).range →
      y ∈ (combination ψ m).range := by
    rintro _ ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [combination_apply, combination_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ψ (c a) • m a = τ (MulOpposite.op (ψ (c a))) • m a
    rw [hτψ]
  refine ⟨r, m, fun x hx => hcomb x (hs x hx), fun j a => ?_⟩
  obtain ⟨g, hg⟩ := hτv j
  change v j • m a ∈ _
  rw [show v j = ψ g - τ (MulOpposite.op (v j)) by rw [hg, add_sub_cancel_left], sub_smul]
  exact sub_mem (smul_mem_range_combination ψ g (self_mem_range_combination ψ m a))
    (hcomb _ (hm j a))

/-- The antiautomorphism of the Weyl algebra fixes the polynomials in the coordinates. -/
theorem principalAntiautomorphism_xPoly {k : Type u} [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) :
    WeylAlgebra.principalAntiautomorphism k (Fin n) (MulOpposite.op (Weyl.xPoly p)) =
      Weyl.xPoly p := by
  change (WeylAlgebra.transposeHom k (Fin n) (Weyl.xPoly p)).unop = _
  induction p using MvPolynomial.induction_on with
  | C a => simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MulOpposite.algebraMap_apply,
      MulOpposite.unop_op]
  | add p q hp hq => simp only [map_add, MulOpposite.unop_add, hp, hq]
  | mul_X p i hp =>
    have hi : (WeylAlgebra.transposeHom k (Fin n) (Weyl.xPoly (MvPolynomial.X i))).unop =
        Weyl.xPoly (MvPolynomial.X i) := by
      rw [show (Weyl.xPoly (MvPolynomial.X i) : WeylAlgebra k (Fin n)) = WeylAlgebra.X i from
        WeylAction.commutingEval_X _ _ _]
      simp [WeylAlgebra.transposeHom, WeylAlgebra.X]
    rw [map_mul, map_mul, MulOpposite.unop_mul, hp, hi, ← map_mul, ← map_mul, mul_comm]

/-- A lattice module stays one after restriction along a bijective map of rings. -/
theorem IsLatticeModule.restrictScalars {φ : B →+* A} (hφ : Function.Bijective φ)
    {ψ' : R →+* B} (hψ' : ∀ f, φ (ψ' f) = ψ f) {v' : Fin e → B} (hv' : ∀ j, φ (v' j) = v j)
    {M : ModuleCat.{u} A} (hM : IsLatticeModule ψ v M) :
    IsLatticeModule ψ' v' ((ModuleCat.restrictScalars φ).obj M) := by
  let : Module B M := Module.compHom M φ
  change IsLatticeModule ψ' v' (M : Type u)
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨S, hS⟩ := hM.1
    have key : ∀ y : M, y ∈ Submodule.span A (S : Set M) → y ∈ Submodule.span B (S : Set M) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact zero_mem _
      | add x x' _ _ hx hx' => exact add_mem hx hx'
      | smul a x _ hx =>
        obtain ⟨b, rfl⟩ := hφ.2 a
        exact Submodule.smul_mem _ b hx
    exact ⟨⟨S, eq_top_iff.2 fun y _ => key y (hS ▸ Submodule.mem_top)⟩⟩
  · obtain ⟨r, m, hs, hm⟩ := hM.2 s
    have hcomb : ∀ y : M, y ∈ (combination ψ m).range → y ∈ (combination ψ' m).range := by
      rintro _ ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      rw [combination_apply, combination_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      change φ (ψ' (c a)) • m a = ψ (c a) • m a
      rw [hψ']
    refine ⟨r, m, fun x hx => hcomb x (hs x hx), fun j a => hcomb _ ?_⟩
    change φ (v' j) • m a ∈ _
    rw [hv']
    exact hm j a

/-- Over a frame whose ring is the Weyl algebra of its coordinates, the left module of a dual of a
module with lattices stable under operators of order one has such lattices. -/
theorem isLatticeModule_dual_of_weylEquiv {k : Type u} [Field k] [IsNoetherianRing R]
    [IsNoetherianRing A] (Φ : DifferentialFrame R A n) {φ : WeylAlgebra k (Fin n) →+* A}
    (hφ : Function.Bijective φ) (hD : ∀ i, φ (WeylAlgebra.D i) = Φ.op i)
    (hX : ∀ f, ∃ p, φ (Weyl.xPoly p) = Φ.coeff f) {δ : Fin e → R → R}
    (hv : ∀ j f, v j * Φ.coeff f = Φ.coeff f * v j + Φ.coeff (δ j f))
    (hord : ∀ j, v j ∈ Φ.orderLT 2) {M N : ModuleCat.{u} A} (hM : IsLatticeModule Φ.coeff v M)
    (hN : Module.Finite A N) (S : ProjectiveResolution ((ModuleCat.restrictScalars φ).obj M))
    (S' : ProjectiveResolution (Weyl.leftToRight.obj ((ModuleCat.restrictScalars φ).obj N)))
    {l : ℕ} (θ : ∀ p q : ℕ, p + q = l → (S'.complex.X q ≃ₗ[(WeylAlgebra k (Fin n))ᵐᵒᵖ]
      (S.complex.X p →ₗ[WeylAlgebra k (Fin n)] WeylAlgebra k (Fin n))))
    (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = l) (h' : p + 1 + q = l) (x : S'.complex.X (q + 1)),
      θ (p + 1) q h' ((S'.complex.d (q + 1) q).hom x) =
        dualPrecomp (S.complex.d (p + 1) p).hom (θ p (q + 1) h x))
    (hS : IsZero (S.complex.X (l + 1))) (hl : 0 < l) :
    IsLatticeModule Φ.coeff v N := by
  let e' := RingEquiv.ofBijective φ hφ
  let Φ' : DifferentialFrame R (WeylAlgebra k (Fin n)) n := Φ.mapEquiv e'.symm
  let v' : Fin e → WeylAlgebra k (Fin n) := fun a => e'.symm (v a)
  have hψ : ∀ f, φ (Φ'.coeff f) = Φ.coeff f := fun f => e'.apply_symm_apply _
  have hφv : ∀ a, φ (v' a) = v a := fun a => e'.apply_symm_apply _
  have hv' : ∀ a f, v' a * Φ'.coeff f = Φ'.coeff f * v' a + Φ'.coeff (δ a f) := fun a f =>
    hφ.1 (by rw [map_mul, map_add, map_mul, hψ, hψ, hφv, hv])
  have hord' : ∀ a, v' a ∈ Φ'.orderLT 2 := fun a => by
    obtain ⟨s, hs, hsv⟩ := hord a
    exact ⟨s, hs, (Φ.mapEquiv_nf e'.symm s).trans (congrArg e'.symm hsv)⟩
  have : IsNoetherianRing (WeylAlgebra k (Fin n)) := isNoetherianRing_of_ringEquiv _ e'.symm
  have hlat : HasStableLattices (rightScalars Φ'.coeff)
      fun j (x : Weyl.leftToRight.obj ((ModuleCat.restrictScalars φ).obj N)) =>
        MulOpposite.op (v' j) • x :=
    IsLatticeModule.hasStableLattices_topHomology hv' (exists_stable_orderLT Φ' hord')
      (exists_rightStable_orderLT Φ' hord') S S' θ hθ hS (hM.restrictScalars hφ hψ hφv) hl
  let τ := (WeylAlgebra.principalAntiautomorphism k (Fin n)).toRingEquiv.toRingHom
  have hop : ∀ i, τ (MulOpposite.op (Φ'.op i)) = -Φ'.op i := fun i => by
    rw [show Φ'.op i = WeylAlgebra.D i from hφ.1 ((e'.apply_symm_apply _).trans (hD i).symm)]
    change (WeylAlgebra.transposeHom k (Fin n) (WeylAlgebra.D i)).unop = _
    simp [WeylAlgebra.transposeHom, WeylAlgebra.D]
  have hτψ : ∀ f, τ (MulOpposite.op (Φ'.coeff f)) = Φ'.coeff f := fun f => by
    obtain ⟨p, hp⟩ := hX f
    rw [show Φ'.coeff f = Weyl.xPoly p from hφ.1 ((hψ f).trans hp.symm)]
    exact principalAntiautomorphism_xPoly p
  have hN' : HasStableLattices Φ'.coeff
      fun j (x : (ModuleCat.restrictScalars φ).obj N) => v' j • x :=
    HasStableLattices.of_transpose τ hτψ
      (fun j => transpose_op_add_mem_range Φ' τ hτψ hop (hord' j)) hlat
  refine ⟨hN, fun s => ?_⟩
  obtain ⟨r, m, hs, hm⟩ := hN' s
  have hcomb : ∀ y, y ∈ (combination Φ'.coeff m).range →
      y ∈ (combination Φ.coeff (N := N) m).range := by
    rintro _ ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    change ∑ a, Φ.coeff (c a) • (m a : N) = ∑ a, φ (Φ'.coeff (c a)) • (m a : N)
    simp only [hψ]
  refine ⟨r, m, fun x hx => hcomb x (hs x hx), fun j a => ?_⟩
  rw [← hφv j]
  exact hcomb _ (hm j a)

end

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
  [IsNoetherianRing Γ(X.left, U)]
  {d : ℕ} {v : Fin d → (differentialOperatorSheaf X).obj.obj (op U)}
  {δ : Fin d → Γ(X.left, U) → Γ(X.left, U)}
  (hv : ∀ a f, v a * functionOperators X U f =
    functionOperators X U f * v a + functionOperators X U (δ a f))
  (hord : ∀ a, v a ∈ (differentialFrameOn X hU c).orderLT 2)
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hM : IsLatticeModule (functionOperators X U) v ((sectionsAt U).obj M))
  (hN : IsChartModule U N)
  (S : ProjectiveResolution ((weylRestrict hU c).obj ((sectionsAt U).obj M)))
  (S' : ProjectiveResolution
    (Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N))))
  {l : ℕ} (θ : ∀ p q : ℕ, p + q = l → (S'.complex.X q ≃ₗ[(WeylAlgebra k (Fin n))ᵐᵒᵖ]
    (S.complex.X p →ₗ[WeylAlgebra k (Fin n)] WeylAlgebra k (Fin n))))
  (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = l) (h' : p + 1 + q = l) (x : S'.complex.X (q + 1)),
    θ (p + 1) q h' ((S'.complex.d (q + 1) q).hom x) =
      dualPrecomp (S.complex.d (p + 1) p).hom (θ p (q + 1) h x))
  (hS : IsZero (S.complex.X (l + 1)))

omit [Smooth X.hom] in
include hpoly hv hord hM hN hθ hS in
/-- The dual of a module with lattices stable under operators of order one has such lattices. -/
theorem isLatticeModule_dual (hl : 0 < l) :
    IsLatticeModule (functionOperators X U) v ((sectionsAt U).obj N) := by
  have hψ : (differentialFrameOn X hU c).coeff = functionOperators X U :=
    RingHom.ext fun a => coe_differentialFrameOn_coeff X hU c a
  have : IsNoetherianRing (differentialOperatorsOn X U) :=
    isNoetherianRing_differentialOperatorsOn U hU c
  rw [← hψ] at hM hv ⊢
  exact isLatticeModule_dual_of_weylEquiv (differentialFrameOn X hU c)
    (chartWeylHom_bijective X hU c hpoly) (chartWeylHom_D X hU c)
    (fun f => by
      obtain ⟨p, rfl⟩ := hpoly.2 f
      exact ⟨p, (differentialFrameOn X hU c).weylHom_xPoly
        (fun a => (coe_differentialFrameOn_coeff X hU c _).trans (functionOperators_algebraMap a))
        c.coord (differentialFrameOn_der_coord X hU c) p⟩)
    hv hord hM hN.2 S S' θ hθ hS hl

end Semipurity
