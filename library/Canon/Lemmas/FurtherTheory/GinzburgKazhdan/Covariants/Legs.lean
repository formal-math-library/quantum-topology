/-
Regular functions on a power of a group times a slice that are constant along one factor.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.BalancedFunctions
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.OrbitMap

/-!
# Functions on `G^α × S` killed by the centralisers along one factor

Let `S` be the image under the Killing form of a section of the invariants of a connected
semisimple group `G`.  A regular function on `G^α × S` whose derivatives along one factor by the
centralisers of the members of `S` vanish is a polynomial in the functions on the other factors and
the functions `(g, s) ↦ s (Ad (g a)⁻¹ ξ)`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.otherLegs S a`: the functions on the factors other than `a`.
* `FurtherTheory.GinzburgKazhdan.legMoment S a ξ`: the function `(g, s) ↦ s (Ad (g a)⁻¹ ξ)`.

## Main results

* `FurtherTheory.GinzburgKazhdan.mem_sup_of_legDerivative_eq_zero`: the statement above.
-/

noncomputable section

open HopfAlgebra WithConv MvPolynomial TensorProduct

namespace FurtherTheory.GinzburgKazhdan

section Killing

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The Killing form is invariant under the adjoint action. -/
theorem killingForm_adjoint_apply (g : WithConv (H →ₐ[k] k)) (x y : PointDerivation k H) :
    killingForm k (PointDerivation k H) (lieAdjointRepresentation k H g x) y =
      killingForm k (PointDerivation k H) x (lieAdjointRepresentation k H g⁻¹ y) := by
  let e : PointDerivation k H ≃ₗ⁅k⁆ PointDerivation k H :=
    { toFun := lieAdjointRepresentation k H g
      map_add' := map_add _
      map_smul' := map_smul _
      map_lie' := fun {x y} ↦ PointDerivation.adjoint_bracket g.ofConv x y
      invFun := lieAdjointRepresentation k H g⁻¹
      left_inv := Representation.inv_self_apply (lieAdjointRepresentation k H) g
      right_inv := Representation.self_inv_apply (lieAdjointRepresentation k H) g }
  have h := LieAlgebra.killingForm_of_equiv_apply e x (lieAdjointRepresentation k H g⁻¹ y)
  rw [show e (lieAdjointRepresentation k H g⁻¹ y) = y from e.right_inv y] at h
  exact h

end Killing

variable {G : ComplexAlgebraicGroup} {κ : Type} {x : (κ → ℂ) → G.LieAlg} {α : Type}
  {S : Set (Module.Dual ℂ G.LieAlg)}

variable (S) in
/-- The functions on the factors other than `a`. -/
def otherLegs (a : α) : Subalgebra ℂ ((α → PointGroup G) → S → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun p : {b // b ≠ a} × G.functions ↦ fun g _ ↦ (g p.1).ofConv p.2)

/-- A function on the other factors does not depend on the factor `a` and on the slice. -/
theorem apply_eq_of_mem_otherLegs {a : α} {u : (α → PointGroup G) → S → ℂ}
    (hu : u ∈ otherLegs S a) {g g' : α → PointGroup G} (h : ∀ b, b ≠ a → g b = g' b) (s s' : S) :
    u g s = u g' s' := by
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨⟨b, f⟩, rfl⟩ := hu
    exact congrArg (fun z ↦ z.ofConv f) (h b b.2)
  | algebraMap r => rfl
  | add u v _ _ hu hv => exact congrArg₂ (· + ·) hu hv
  | mul u v _ _ hu hv => exact congrArg₂ (· * ·) hu hv

variable (S) in
/-- A function on `G` times the affine space as a function on `G^α × S`, through the factor `a`
and coordinates on `S`. -/
def legHom (a : α) (c : S → κ → ℂ) :
    MvPolynomial κ G.functions →ₐ[ℂ] ((α → PointGroup G) → S → ℂ) where
  toFun Q g s := (g a).ofConv (fibreEval (c s) Q)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' r := by ext; simp

variable (S) in
/-- The sums of products of functions on the other factors and functions on the factor `a` times
the affine space. -/
def legSplitting (a : α) (c : S → κ → ℂ) :
    otherLegs S a ⊗[ℂ] MvPolynomial κ G.functions →ₐ[ℂ] ((α → PointGroup G) → S → ℂ) :=
  Algebra.TensorProduct.lift (otherLegs S a).val (legHom S a c) fun _ _ ↦ Commute.all _ _

/-- Every regular function is such a sum. -/
theorem exists_legSplitting_eq
    (hx : ∀ l : Module.Dual ℂ G.LieAlg, ∃ p : MvPolynomial κ ℂ, ∀ c, l (x c) = eval c p) (a : α)
    {c : S → κ → ℂ} (hc : ∀ s : S, killingForm ℂ G.LieAlg (x (c s)) = s.1)
    {F : (α → PointGroup G) → S → ℂ} (hF : F ∈ regularFunctions S α) :
    ∃ t, legSplitting S a c t = F := by
  change F ∈ (legSplitting S a c).range
  refine (Algebra.adjoin_le ?_ : regularFunctions S α ≤ _) hF
  rintro _ (⟨⟨b, f⟩, rfl⟩ | ⟨ξ, rfl⟩)
  · by_cases hb : b = a
    · subst hb
      refine ⟨1 ⊗ₜ C f, funext₂ fun g s ↦ ?_⟩
      simp [legSplitting, legHom]
    · refine ⟨⟨_, Algebra.subset_adjoin ⟨(⟨b, hb⟩, f), rfl⟩⟩ ⊗ₜ 1, funext₂ fun g s ↦ ?_⟩
      simp [legSplitting]
  · obtain ⟨p, hp⟩ := hx ((killingForm ℂ G.LieAlg).flip ξ)
    refine ⟨1 ⊗ₜ map (algebraMap ℂ G.functions) p, funext₂ fun g s ↦ ?_⟩
    simp [legSplitting, legHom, ← hp, hc]

variable (S) in
/-- The moment function of an element `ξ` of the Lie algebra along the factor `a`. -/
def legMoment (a : α) (ξ : G.LieAlg) (g : α → PointGroup G) (s : S) : ℂ :=
  s.1 (lieAdjointRepresentation ℂ G.functions (g a)⁻¹ ξ)

variable [Algebra.Smooth ℂ G.functions] [DecidableEq α]

/-- The derivative of a sum of products along the factor `a`. -/
theorem legDerivative_sum_mul_legHom {a : α} {c : S → κ → ℂ} {ι : Type*} (I : Finset ι)
    (u : ι → otherLegs S a) (Q : ι → MvPolynomial κ G.functions) (y : G.LieAlg)
    (g : α → PointGroup G) (s : S) :
    legDerivative y a (∑ i ∈ I, (u i).1 * legHom S a c (Q i)) g s =
      ∑ i ∈ I, (u i).1 g s * (g a).ofConv (invariantDerivation ℂ G.functions y
        (fibreEval (c s) (Q i))) := by
  rw [legDerivative_eq (f := ∑ i ∈ I, (u i).1 g s •
    leftShift (g a).ofConv (fibreEval (c s) (Q i))) fun h ↦ ?_, map_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    exact (apply_leftShift_linear (g a).ofConv (toConv (PointDerivation.toForm ℂ _ y)) _).trans
      (apply_formTranslate (toConv (g a).ofConv.toLinearMap) _ _).symm
  · rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, apply_leftShift, Pi.mul_apply, Pi.mul_apply]
    refine congrArg₂ (· * ·) (apply_eq_of_mem_otherLegs (u i).2 (fun b hb ↦ ?_) s s) ?_
    · simp [Pi.mulSingle_eq_of_ne hb]
    · simp [legHom]

variable [ConnectedSpace (PrimeSpectrum G.functions)] [LieAlgebra.IsSemisimple ℂ G.LieAlg]
  [Finite κ]

/-- **Functions constant along one factor.**  A regular function on `G^α × S` whose derivatives
along the factor `a` by the centralisers of the members of `S` vanish is a polynomial in functions
on the other factors and moment functions along `a`. -/
theorem mem_sup_of_legDerivative_eq_zero (hx : IsInvariantSection x)
    (hS : S = Set.range fun c ↦ killingForm ℂ G.LieAlg (x c)) (a : α)
    {F : (α → PointGroup G) → S → ℂ} (hF : F ∈ regularFunctions S α)
    (h0 : ∀ (s : S) (y : G.LieAlg), (∀ z, s.1 ⁅y, z⁆ = 0) → ∀ g, legDerivative y a F g s = 0) :
    F ∈ otherLegs S a ⊔ Algebra.adjoin ℂ (Set.range (legMoment S a)) := by
  have hc : ∀ s : S, ∃ c, killingForm ℂ G.LieAlg (x c) = s.1 := fun s ↦
    (Set.ext_iff.1 hS s.1).1 s.2
  choose c hc using hc
  obtain ⟨t, ht⟩ := exists_legSplitting_eq hx.exists_polynomial a hc hF
  let B := Module.Basis.ofVectorSpace ℂ (otherLegs S a)
  obtain ⟨Q, rfl⟩ := TensorProduct.eq_repr_basis_left B t
  have hsum : F = ∑ i ∈ Q.support, (B i).1 * legHom S a c (Q i) := by
    rw [← ht, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [legSplitting]
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ G.LieAlg
  -- each factor is killed by the centralisers
  have hQ : ∀ i ∈ Q.support, ∀ c' ξ, ⁅ξ, x c'⁆ = 0 →
      invariantDerivation ℂ G.functions ξ (fibreEval c' (Q i)) = 0 := by
    intro i hi c' ξ hξ
    let s : S := ⟨killingForm ℂ G.LieAlg (x c'), (Set.ext_iff.1 hS _).2 ⟨c', rfl⟩⟩
    have hcs : c s = c' := by
      refine hx.eq_of_conj 1 ?_
      rw [map_one, Module.End.one_apply, ← sub_eq_zero]
      refine hnd.1 _ fun z ↦ ?_
      rw [map_sub, hc, sub_self, LinearMap.zero_apply]
    have hs : ∀ z, s.1 ⁅ξ, z⁆ = 0 := fun z ↦ by
      refine (LieModule.traceForm_apply_lie_apply ℂ G.LieAlg G.LieAlg (x c') ξ z).symm.trans ?_
      rw [← lie_skew, hξ, neg_zero, map_zero, LinearMap.zero_apply]
    refine ext_of_forall_point fun h ↦ ?_
    have hlin : ∑ i ∈ Q.support, h.ofConv (invariantDerivation ℂ G.functions ξ
        (fibreEval c' (Q i))) • B i = 0 := by
      refine Subtype.ext (funext₂ fun g' s' ↦ ?_)
      have h1 := h0 s ξ hs (Function.update g' a h)
      rw [hsum, legDerivative_sum_mul_legHom, hcs, Function.update_self] at h1
      refine Eq.trans ?_ h1
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ (mul_comm _ _).trans (congrArg (· * _) ?_)
      exact apply_eq_of_mem_otherLegs (B j).2 (fun b hb ↦ (Function.update_of_ne hb _ _).symm) s' s
    rw [linearIndependent_iff'.1 B.linearIndependent _ _ hlin i hi, map_zero]
  rw [hsum]
  refine sum_mem fun i hi ↦ mul_mem ((le_sup_left : otherLegs S a ≤ _) (B i).2)
    ((le_sup_right : Algebra.adjoin ℂ (Set.range (legMoment S a)) ≤ _) ?_)
  obtain ⟨p, hp, hpQ⟩ := hx.exists_polynomialFunction_eq (hQ i hi)
  have hleg : legHom S a c (Q i) =
      fun g s ↦ p (lieAdjointRepresentation ℂ G.functions (g a) (x (c s))) :=
    funext₂ fun g s ↦ hpQ (g a) (c s)
  rw [hleg]
  clear hpQ hleg
  induction hp using Algebra.adjoin_induction with
  | mem l hl =>
    obtain ⟨l, rfl⟩ := hl
    obtain ⟨ξ, rfl⟩ := (LinearMap.BilinForm.toDual _ hnd).surjective l
    refine Algebra.subset_adjoin ⟨ξ, funext₂ fun g s ↦ ?_⟩
    beta_reduce
    rw [LinearMap.BilinForm.toDual_def, killingForm, LieModule.traceForm_comm, ← killingForm,
      killingForm_adjoint_apply, hc]
    rfl
  | algebraMap r => exact algebraMap_mem _ r
  | add p q _ _ hp hq => exact add_mem hp hq
  | mul p q _ _ hp hq => exact mul_mem hp hq

end FurtherTheory.GinzburgKazhdan

end
