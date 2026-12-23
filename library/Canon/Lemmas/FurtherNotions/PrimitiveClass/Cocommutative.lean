import Canon.Lemmas.FurtherNotions.PrimitiveClass.Centralising
import Canon.Lemmas.SatakeTheory.LoopCoproduct.StructureIndependence

/-!
# Graded Hopf algebras of functionals commuting with the principal nilpotent

Let a Hopf algebra consist of functionals on a commutative Hopf algebra, with the coproduct dual to
its product. The coproduct is cocommutative. If the algebra is graded and its elements are
functionals of their degree whose slices commute with the principal nilpotent, then it is
commutative, as the centraliser of the principal nilpotent is abelian, and the coproduct respects
the degrees.

## Main results

* `FurtherNotions.PrimitiveClass.IsFiniteDual.isCocomm`
* `FurtherNotions.PrimitiveClass.mul_comm_of_isCentralising`
* `FurtherNotions.PrimitiveClass.IsFiniteDual.comul_lof_mem`
-/

noncomputable section

universe u v w

open CategoryTheory HopfAlgebra RootPairing SatakeTheory WithConv
open scoped DirectSum TensorProduct

namespace FurtherNotions.PrimitiveClass

/-- **The coproduct is cocommutative**, as it is dual to a commutative product. -/
theorem IsFiniteDual.isCocomm {k A O : Type*} [Field k] [Ring A] [Algebra k A] [CommRing O]
    [HopfAlgebra k O] {φ : A →ₐ[k] WithConv (O →ₗ[k] k)} (h : IsFiniteDual φ) :
    @Coalgebra.IsCocomm k A _ _ _ h.hopfAlgebra.toCoalgebra :=
  @Coalgebra.IsCocomm.mk k A _ _ _ h.coalgebra (LinearMap.ext fun a =>
    h.eq_of_map_valueAt_eq fun c c' => by
      have e (t : A ⊗[k] A) : LinearMap.mul' k k (TensorProduct.map (valueAt φ c) (valueAt φ c')
          (TensorProduct.comm k A A t)) =
          LinearMap.mul' k k (TensorProduct.map (valueAt φ c') (valueAt φ c) t) := by
        induction t <;> simp_all [mul_comm]
      refine (e _).trans ((h.map_valueAt_comul_apply a c' c).trans ?_)
      rw [mul_comm]
      exact (h.map_valueAt_comul_apply a c c').symm)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {O : Type u} [CommRing O]
  [HopfAlgebra k O] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ι : Type u} [Fintype ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
  {P : Pinning k O X} {b : R.Base}

/-- **Functionals whose slices commute with the principal nilpotent commute** with each other. -/
theorem IsCentralising.mul_comm [ConnectedSpace (PrimeSpectrum O)] [Algebra.FiniteType k O]
    (hO : IsReductive k O) (hR : P.HasBasedRootDatum R b) {a a' : ℕ} {f g : WithConv (O →ₗ[k] k)}
    (hf : IsCentralising P b a f) (hg : IsCentralising P b a' g) : f * g = g * f := by
  have hc := Algebra.isMulCommutative_adjoin k
    (s := PointDerivation.toConvLieHom k O '' principalCentralizer P) (by
      rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩
      refine sub_eq_zero.1 ?_
      rw [← Ring.lie_def, ← LieHom.map_lie, lie_eq_zero_of_mem_principalCentralizer hO hR hξ hη,
        map_zero])
  refine ofConv_injective (FDComod.act_injective fun V => ?_)
  refine eq_of_forall_simple hO (T := fun V => FDComod.act (f * g).ofConv V)
    (T' := fun V => FDComod.act (g * f).ofConv V) (FDComod.act_comm _) (FDComod.act_comm _)
    (fun V _ => ?_) V
  by_cases h : ∀ χ, FDComod.weightSpace P.torus V χ = ⊥
  · have htop := FDComod.iSup_weightSpace P.torus V
    simp only [h, iSup_bot] at htop
    have := (Submodule.subsingleton_iff k).1 (subsingleton_of_bot_eq_top htop)
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  push Not at h
  obtain ⟨χ, hχ⟩ := h
  have hχ0 : χ - χ ∈ AddSubgroup.closure (R.root '' b.support) := by
    rw [sub_self]
    exact zero_mem _
  obtain ⟨u, hu, -, hfu⟩ := hf.exists_act_eq hO hR χ
  obtain ⟨u', hu', -, hgu⟩ := hg.exists_act_eq hO hR χ
  replace hfu : V.toRightComodule.convAction f = V.toRightComodule.convAction u := hfu V χ hχ hχ0
  replace hgu : V.toRightComodule.convAction g = V.toRightComodule.convAction u' := hgu V χ hχ hχ0
  change V.toRightComodule.convAction (f * g) = V.toRightComodule.convAction (g * f)
  rw [map_mul, map_mul, hfu, hgu, ← map_mul, ← map_mul, setLike_mul_comm hu hu']

variable {A : ℕ → Type w} [∀ a, AddCommGroup (A a)] [∀ a, Module k (A a)] [DirectSum.GRing A]
  [DirectSum.GAlgebra k A] {φ : (⨁ a, A a) →ₐ[k] WithConv (O →ₗ[k] k)}

/-- **A graded algebra of such functionals is commutative.** -/
theorem mul_comm_of_isCentralising [ConnectedSpace (PrimeSpectrum O)] [Algebra.FiniteType k O]
    (hO : IsReductive k O) (hR : P.HasBasedRootDatum R b) (hinj : Function.Injective φ)
    (hφ : ∀ a x, IsCentralising P b (a : ℕ) (φ (DirectSum.lof k ℕ A a x))) (x y : ⨁ a, A a) :
    x * y = y * x := by
  refine hinj ((map_mul φ x y).trans (Eq.trans ?_ (map_mul φ y x).symm))
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [map_add, add_mul, mul_add, hx, hx']
  | of a x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [map_add, add_mul, mul_add, hy, hy']
    | of a' y => exact (hφ a x).mul_comm hO hR (hφ a' y)

/-- The projection of a graded module to its part of degree `p`. -/
private def part (k : Type*) [CommRing k] (A : ℕ → Type*) [∀ a, AddCommGroup (A a)]
    [∀ a, Module k (A a)] (p : ℕ) : (⨁ a, A a) →ₗ[k] ⨁ a, A a :=
  DirectSum.lof k ℕ A p ∘ₗ DirectSum.component k ℕ A p

/-- The values of a part at a homogeneous function. -/
private theorem valueAt_part (hφ : ∀ a x, IsCentralising P b (a : ℕ) (φ (DirectSum.lof k ℕ A a x)))
    {c : O} {q : ℤ} (hc : c ∈ degreeSpace P.torus (twoRhoCheckInt b) q) (p : ℕ) :
    valueAt φ c ∘ₗ part k A p = if q = p then valueAt φ c else 0 := by
  refine DirectSum.linearMap_ext k fun a => LinearMap.ext fun x => ?_
  have h (hq : q ≠ a) : valueAt φ c (DirectSum.lof k ℕ A a x) = 0 := (hφ a x).apply_eq_zero hc hq
  by_cases hpa : p = a
  · subst hpa
    split_ifs with hq
    · simp [part, DirectSum.component.lof_self]
    · simpa [part, DirectSum.component.lof_self] using h hq
  · have h0 : part k A p (DirectSum.lof k ℕ A a x) = 0 := by
      simp [part, DirectSum.component.of, Ne.symm hpa]
    split_ifs with hq
    · simpa [h0] using (h (by omega)).symm
    · simp [h0]

/-- **The coproduct respects degrees.** -/
theorem IsFiniteDual.comul_lof_mem (h : IsFiniteDual φ)
    (hφ : ∀ a x, IsCentralising P b (a : ℕ) (φ (DirectSum.lof k ℕ A a x))) {a : ℕ} (y : A a) :
    h.hopfAlgebra.toCoalgebra.comul (DirectSum.lof k ℕ A a y) ∈
      ⨆ (p : ℕ) (q : ℕ) (_ : p + q = a),
        LinearMap.range (TensorProduct.map (DirectSum.lof k ℕ A p) (DirectSum.lof k ℕ A q)) := by
  set t := h.comul (DirectSum.lof k ℕ A a y)
  let G (c c' : O) : (⨁ a, A a) ⊗[k] (⨁ a, A a) →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map (valueAt φ c) (valueAt φ c')
  have hneg {c : O} {q : ℤ} (hc : c ∈ degreeSpace P.torus (twoRhoCheckInt b) q) (hq : q < 0) :
      valueAt φ c = 0 := DirectSum.linearMap_ext k fun a => LinearMap.ext fun x =>
    (hφ a x).apply_eq_zero hc (by omega)
  have hG {c c' : O} {q q' : ℤ} (hc : c ∈ degreeSpace P.torus (twoRhoCheckInt b) q)
      (hc' : c' ∈ degreeSpace P.torus (twoRhoCheckInt b) q') (hq : q + q' ≠ a) : G c c' t = 0 :=
    (h.map_valueAt_comul_apply _ c c').trans
      (((hφ a y).slice hc').apply_eq_zero hc fun h => hq (by omega))
  let s := Finset.HasAntidiagonal.antidiagonal a
  have hsum {c c' : O} {q q' : ℤ} (hc : c ∈ degreeSpace P.torus (twoRhoCheckInt b) q)
      (hc' : c' ∈ degreeSpace P.torus (twoRhoCheckInt b) q') : G c c' t =
        ∑ p ∈ s, G c c' (TensorProduct.map (part k A p.1) (part k A p.2) t) := by
    have h1 (p : ℕ × ℕ) : G c c' (TensorProduct.map (part k A p.1) (part k A p.2) t) =
        if q = p.1 ∧ q' = p.2 then G c c' t else 0 := by
      rw [← LinearMap.comp_apply, LinearMap.comp_assoc, ← TensorProduct.map_comp,
        valueAt_part hφ hc, valueAt_part hφ hc']
      split_ifs with h1 h2 h3 h4 <;> first | rfl | simp_all
    simp only [h1]
    rcases lt_or_ge q 0 with hq | hq
    · rw [show G c c' t = 0 by simp [G, hneg hc hq]]
      simp
    rcases lt_or_ge q' 0 with hq' | hq'
    · rw [show G c c' t = 0 by simp [G, hneg hc' hq']]
      simp
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq'
    by_cases hmn : m + n = a
    · rw [Finset.sum_eq_single (m, n) (fun p _ hp => if_neg fun h => hp ?_)
        fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 hmn) h]
      · simp
      · exact Prod.ext (by omega) (by omega)
    · rw [hG hc hc' (by omega)]
      simp
  have key : t = ∑ p ∈ s, TensorProduct.map (part k A p.1) (part k A p.2) t := by
    set t' := ∑ p ∈ s, TensorProduct.map (part k A p.1) (part k A p.2) t with ht'
    let Φ : O →ₗ[k] O →ₗ[k] k :=
      ((TensorProduct.mapBilinear (.id k) (⨁ a, A a) (⨁ a, A a) k k).compl₁₂ (valueMap φ)
        (valueMap φ)).compr₂ (LinearMap.mul' k k ∘ₗ LinearMap.applyₗ (t - t'))
    have htop := iSup_degreeSpace (k := k) P.torus (twoRhoCheckInt b)
    have hΦ : Φ = 0 := LinearMap.ker_eq_top.1 (top_le_iff.1 (htop.ge.trans
      (iSup_le fun q c hc => LinearMap.mem_ker.2 (LinearMap.ker_eq_top.1 (top_le_iff.1
        (htop.ge.trans (iSup_le fun q' c' hc' => LinearMap.mem_ker.2
          ((map_sub (G c c') t t').trans (sub_eq_zero.2 ((hsum hc hc').trans ?_))))))))))
    · exact h.eq_of_map_valueAt_eq fun c c' => sub_eq_zero.1
        ((map_sub (G c c') t t').symm.trans (LinearMap.congr_fun (LinearMap.congr_fun hΦ c) c'))
    · rw [ht', map_sum]
  change t ∈ _
  rw [key]
  refine sum_mem fun p hp => Submodule.mem_iSup_of_mem p.1 (Submodule.mem_iSup_of_mem p.2
    (Submodule.mem_iSup_of_mem (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) ?_))
  rw [part, part, TensorProduct.map_comp]
  exact ⟨_, rfl⟩

end FurtherNotions.PrimitiveClass

end
