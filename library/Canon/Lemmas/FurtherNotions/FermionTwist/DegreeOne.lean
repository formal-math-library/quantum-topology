import Canon.Lemmas.Supergeometry.Line.CliffordAlgebra
import Canon.Lemmas.Supergeometry.Line.ConstantPowers
import Canon.Lemmas.Supergeometry.Line.FermionVacuum
import Canon.Lemmas.Supergeometry.Line.PowerParity
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The twist of degree one is not fermionic

The fermionic twist, which has degree `-1`, gives a point a Clifford algebra with one generator.  If
the twist of degree one were fermionic too, then the Clifford algebra with two generators of the
same sign would consist of all linear maps of a graded vector space.  But the product of the two
generators and the grading is an even element that commutes with all even elements, and its square
is `-1`.

## Main results

* `FurtherNotions.isEmpty_fermion_one`: the twist of degree one is not fermionic.
* `FurtherNotions.odd_of_fermion`: nor are those of even degree.
-/

open TopologicalSpace
open scoped Manifold

noncomputable section

universe u

namespace FurtherNotions

open Supermanifold ModuleSheaf LineBordism.Over

variable {S : Supermanifold.{u}} {V V' W W' : ModuleSheaf S}

/-- Every section is the sum of an even and an odd one. -/
theorem exists_hasDegree {U : Opens S.space} (x : V.sections U) :
    ∃ x₀ x₁, V.HasDegree x₀ 0 ∧ V.HasDegree x₁ 1 ∧ x = x₀ + x₁ := by
  refine ⟨(2 : ℝ)⁻¹ • (x + V.parity U x), (2 : ℝ)⁻¹ • (x - V.parity U x), ?_, ?_, by module⟩ <;>
    simp only [HasDegree, map_smul, map_add, map_sub, V.parity_parity] <;> module

section Point

variable (hS : S.IsPoint)

include hS

theorem subsingleton_sections {U : Opens S.space} (hU : U ≠ ⊤) : Subsingleton (V.sections U) := by
  obtain ⟨-, -, ⟨_⟩⟩ := hS
  have hU' : ∀ y, y ∉ U := fun y hy => hU (top_le_iff.1 fun z _ => Subsingleton.elim y z ▸ hy)
  exact ⟨fun x y => (V.existsUnique_glue (ι := PEmpty) (O := PEmpty.elim) (fun i => i.elim)
    (fun y hy => (hU' y hy).elim) (fun i => i.elim) fun i => i.elim).unique (fun i => i.elim)
      fun i => i.elim⟩

/-- Over a point a continuous linear map of the global sections that preserves the grading is an
operator. -/
theorem exists_operator (L : V.sections ⊤ →ₗ[ℝ] W.sections ⊤) (hL : Continuous L)
    (hp : ∀ x, L (V.parity ⊤ x) = W.parity ⊤ (L x)) : ∃ K : Operator V W, K.app ⊤ = L := by
  classical
  obtain ⟨-, h₁, ⟨_⟩⟩ := id hS
  have hW {U : Opens S.space} (hU : U ≠ ⊤) : Subsingleton (W.sections U) :=
    subsingleton_sections hS hU
  let K (U : Opens S.space) : V.sections U →ₗ[ℝ] W.sections U :=
    if h : U = ⊤ then W.restrict le_top ∘ₗ L ∘ₗ V.restrict h.ge else 0
  have hK : K ⊤ = L := (dif_pos rfl).trans (LinearMap.ext fun x =>
    (W.restrict_refl ⊤ _).trans (congrArg L (V.restrict_refl ⊤ x)))
  refine ⟨⟨K, fun U => ?_, fun {U U'} h x => ?_, fun U a x => ?_, fun U x => ?_⟩, hK⟩ <;>
    obtain rfl | hU := eq_or_ne U ⊤
  · rwa [hK]
  · have := hW hU
    exact continuous_of_const fun _ _ => Subsingleton.elim _ _
  · obtain rfl := top_le_iff.1 h
    rw [V.restrict_refl, W.restrict_refl]
  · exact (hW hU).elim _ _
  · obtain ⟨r, rfl⟩ := exists_eq_algebraMap h₁ a
    rw [algebraMap_smul, algebraMap_smul, map_smul]
  · exact (hW hU).elim _ _
  · rw [hK, hp]
  · exact (hW hU).elim _ _

variable {m : Bilinear V V' W} (hm : m.IsTensor)

include hm

/-- Over a point continuous linear maps on a tensor product that preserve the grading are determined
by their values at products. -/
theorem tensor_ext {L L' : W.sections ⊤ →ₗ[ℝ] W'.sections ⊤} (hL : Continuous L)
    (hL' : Continuous L') (hp : ∀ x, L (W.parity ⊤ x) = W'.parity ⊤ (L x))
    (hp' : ∀ x, L' (W.parity ⊤ x) = W'.parity ⊤ (L' x))
    (h : ∀ x y, L (m.app ⊤ x y) = L' (m.app ⊤ x y)) : L = L' := by
  obtain ⟨K, rfl⟩ := exists_operator hS L hL hp
  obtain ⟨K', rfl⟩ := exists_operator hS L' hL' hp'
  refine congrArg (fun K : Operator W W' => K.app ⊤) ((hm _ (m.postcomp K)).unique
    (fun _ _ _ => rfl) (fun U x y => ?_))
  obtain rfl | hU := eq_or_ne U ⊤
  exacts [(h x y).symm, (subsingleton_sections hS hU).elim _ _]

/-- Over a point the product of two even vectors that are not zero is not zero. -/
theorem tensor_ne_zero {v v'} (hv : V.parity ⊤ v = v) (hv₀ : v ≠ 0) (hv' : v' ≠ 0) :
    m.app ⊤ v v' ≠ 0 := fun h => by
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv₀
  let o : (functionsSheaf S).sections ⊤ := (1 : S.functions ⊤)
  have ho : (functionsSheaf S).parity ⊤ o = o := map_one (S.functions ⊤).parity
  let L : V.sections ⊤ →ₗ[ℝ] (functionsSheaf S).sections ⊤ :=
    (f.toLinearMap + f.toLinearMap ∘ₗ V.parity ⊤).smulRight o
  have hL (e) : L e = (f e + f (V.parity ⊤ e)) • o := rfl
  obtain ⟨K, hKL⟩ := exists_operator hS L
    ((f.continuous.add (f.continuous.comp (V.continuous_parity ⊤))).smul continuous_const)
    fun e => by rw [hL, hL, map_smul, ho, V.parity_parity, add_comm]
  obtain ⟨M, hM, -⟩ := hm _ ((smulBilinear V').precomp K (.id V'))
  have e : M.app ⊤ (m.app ⊤ v v') = (f v + f v) • v' := by
    refine (hM ⊤ v v').trans ((congrArg (fun a : S.functions ⊤ => a • v')
      ((LinearMap.congr_fun hKL v).trans ((hL v).trans (by rw [hv])))).trans ?_)
    exact (smul_assoc (f v + f v) (1 : S.functions ⊤) v').trans
      (congrArg (_ • ·) (one_smul (S.functions ⊤) v'))
  rw [h, map_zero] at e
  exact (smul_eq_zero.1 e.symm).elim (by simpa [← two_mul] using hf) hv'

end Point

section Algebra

variable {T T' Q : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}} {A : LineObject.OverPoint S}

/-- The multiplication of the algebra of an object. -/
abbrev mul (T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) (A : LineObject.OverPoint S) :
    (T.obj (refl A)).sections ⊤ →ₗ[ℝ] (T.obj (refl A)).sections ⊤ →ₗ[ℝ]
      (T.obj (refl A)).sections ⊤ :=
  (T.glue (.reflRight (refl A))).app ⊤

/-- In a product of twists with commutative algebras the product `w` of two odd elements with the
square `-1` has the square `-1` and commutes with homogeneous elements up to the sign of their
degree. -/
theorem exists_mul_eq (hS : S.IsPoint) (hQ : FermionicPowers.IsProduct T T' Q)
    (hc : ∀ x y, mul T A x y = mul T A y x) (hc' : ∀ x y, mul T' A x y = mul T' A y x) {e e'}
    (he : (T.obj (refl A)).HasDegree e 1) (he' : (T'.obj (refl A)).HasDegree e' 1)
    (h : mul T A e e = -T.one A) (h' : mul T' A e' e' = -T'.one A) :
    ∃ w, (Q.obj (refl A)).parity ⊤ w = w ∧ mul Q A w w = -Q.one A ∧
      ∀ u, mul Q A w u = mul Q A ((Q.obj (refl A)).parity ⊤ u) w := by
  obtain ⟨m, hm, -, hg, ho, -⟩ := hQ
  have hw : (Q.obj (refl A)).parity ⊤ ((m (refl A)).app ⊤ e e') = (m (refl A)).app ⊤ e e' := by
    rw [(m (refl A)).app_parity, he, he']
    simp
  refine ⟨(m (refl A)).app ⊤ e e', hw, ?_, fun u => ?_⟩
  · refine (hg (.reflRight (refl A)) ⊤ e e' e e' 1 1 he' he).trans ?_
    rw [h, h', map_neg, map_neg, LinearMap.neg_apply, ho]
    simp
  · have key {x y p q} (hx : (T.obj (refl A)).HasDegree x p)
        (hy : (T'.obj (refl A)).HasDegree y q) :
        mul Q A ((m (refl A)).app ⊤ e e') ((m (refl A)).app ⊤ x y) =
          mul Q A ((Q.obj (refl A)).parity ⊤ ((m (refl A)).app ⊤ x y))
            ((m (refl A)).app ⊤ e e') := by
      have hxy : (Q.obj (refl A)).parity ⊤ ((m (refl A)).app ⊤ x y) =
          (-1 : ℤ) ^ (p + q) • (m (refl A)).app ⊤ x y := by
        rw [(m (refl A)).app_parity, hx, hy, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul,
          pow_add, mul_comm]
      rw [hxy, map_zsmul, LinearMap.smul_apply]
      refine (hg (.reflRight (refl A)) ⊤ e e' x y 1 p he' hx).trans (Eq.trans ?_ (congrArg (_ • ·)
        (hg (.reflRight (refl A)) ⊤ x y e e' q 1 hy he)).symm)
      rw [smul_smul, ← pow_add, hc x e, hc' y e', mul_one, one_mul, add_assoc, pow_add,
        Even.neg_one_pow ⟨q, rfl⟩, mul_one]
    refine LinearMap.congr_fun (tensor_ext hS (hm (refl A)) (W' := Q.obj (refl A))
      (L := mul Q A _) (L' := (mul Q A).flip _ ∘ₗ (Q.obj (refl A)).parity ⊤) ?_ ?_ ?_ ?_ ?_) u
    · exact ((Q.glue _).continuous ⊤).comp (continuous_const.prodMk continuous_id)
    · exact ((Q.glue _).continuous ⊤).comp
        (((Q.obj (refl A)).continuous_parity ⊤).prodMk continuous_const)
    · exact fun x => (congrArg (mul Q A · _) hw.symm).trans ((Q.glue _).app_parity ⊤ _ x).symm
    · exact fun x => (congrArg (mul Q A _) hw.symm).trans ((Q.glue _).app_parity ⊤ _ _).symm
    · intro x y
      obtain ⟨x₀, x₁, hx₀, hx₁, rfl⟩ := exists_hasDegree x
      obtain ⟨y₀, y₁, hy₀, hy₁, rfl⟩ := exists_hasDegree y
      simp only [map_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (key hx₀ hy₀) (key hx₁ hy₀))
        (congrArg₂ (· + ·) (key hx₀ hy₁) (key hx₁ hy₁))

/-- A product of two twists has an odd element with the square `-1` if one factor has. -/
theorem exists_odd (hQ : FermionicPowers.IsProduct T T' Q) {e}
    (he : (T.obj (refl A)).HasDegree e 1) (h : mul T A e e = -T.one A) :
    ∃ w, (Q.obj (refl A)).parity ⊤ w = -w ∧ mul Q A w w = -Q.one A := by
  obtain ⟨m, -, -, hg, ho, -⟩ := hQ
  have h₁ : (T'.obj (refl A)).HasDegree (T'.one A) 0 := (T'.parity_one A).trans (one_smul ℤ _).symm
  refine ⟨(m (refl A)).app ⊤ e (T'.one A), ?_, ?_⟩
  · rw [(m (refl A)).app_parity, he, T'.parity_one]
    simp
  · refine (hg (.reflRight (refl A)) ⊤ e _ e _ 0 1 h₁ he).trans ?_
    rw [h, T'.mul_one_refl, map_neg, LinearMap.neg_apply, ho]
    simp

variable {Φ : LineFieldTheory Q 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}}

theorem act_mul (x y : (Q.obj (refl A)).sections ⊤) (v : (Φ.obj A).sections ⊤) :
    (Φ.act (refl A)).app ⊤ (mul Q A x y) v =
      (Φ.act (refl A)).app ⊤ x ((Φ.act (refl A)).app ⊤ y v) :=
  Φ.glue_act (.reflRight (refl A)) ⊤ x y v

theorem act_one (v : (Φ.obj A).sections ⊤) : (Φ.act (refl A)).app ⊤ (Q.one A) v = v :=
  (congrArg (fun x => (Φ.act (refl A)).app ⊤ x v)
    ((Q.obj (refl A)).restrict_refl ⊤ _).symm).trans (Φ.one_act A ⊤ v)

theorem act_neg_one (v : (Φ.obj A).sections ⊤) : (Φ.act (refl A)).app ⊤ (-Q.one A) v = -v :=
  (LinearMap.congr_fun (map_neg ((Φ.act (refl A)).app ⊤) _) v).trans (congrArg Neg.neg (act_one v))

variable (hΦ : FermionicPowers.IsEquivalence Φ) (hS : S.IsPoint)

include hΦ hS

/-- Under an equivalence all continuous linear maps that preserve the grading come from even
elements of the algebra. -/
theorem exists_act_eq (L : (Φ.obj A).sections ⊤ →ₗ[ℝ] (Φ.obj A).sections ⊤) (hL : Continuous L)
    (hp : ∀ v, L ((Φ.obj A).parity ⊤ v) = (Φ.obj A).parity ⊤ (L v)) :
    ∃ x : (Q.obj (refl A)).sections ⊤, (Q.obj (refl A)).parity ⊤ x = x ∧
      (Φ.act (refl A)).app ⊤ x = L := by
  obtain ⟨K, rfl⟩ := exists_operator hS L hL hp
  obtain ⟨x, hx⟩ := (hΦ (refl A) ⊤).2 K.smulBilinear (1 : S.functions ⊤)
  have hx : (Φ.act (refl A)).app ⊤ x = K.app ⊤ :=
    hx.trans (LinearMap.ext fun v => one_smul (S.functions ⊤) (K.app ⊤ v))
  refine ⟨x, (hΦ (refl A) ⊤).1 (LinearMap.ext fun v => ?_), hx⟩
  have h := (Φ.act (refl A)).app_parity ⊤ x ((Φ.obj A).parity ⊤ v)
  rw [hx, hp, (Φ.obj A).parity_parity, (Φ.obj A).parity_parity] at h
  exact h.symm.trans (LinearMap.congr_fun hx v).symm

/-- Under an equivalence, if an even element of the algebra commutes with all even elements and has
the square `-1`, then there are no even vectors. -/
theorem eq_zero_of_commute {j : (Q.obj (refl A)).sections ⊤} (hj : mul Q A j j = -Q.one A)
    (hc : ∀ x, (Q.obj (refl A)).parity ⊤ x = x → mul Q A j x = mul Q A x j)
    {v : (Φ.obj A).sections ⊤} (hv : (Φ.obj A).parity ⊤ v = v) : v = 0 := by
  by_contra hv₀
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv₀
  let L : (Φ.obj A).sections ⊤ →ₗ[ℝ] (Φ.obj A).sections ⊤ :=
    (f.toLinearMap + f.toLinearMap ∘ₗ (Φ.obj A).parity ⊤).smulRight v
  have hL (u) : L u = (f u + f ((Φ.obj A).parity ⊤ u)) • v := rfl
  obtain ⟨x, hx', hx⟩ := exists_act_eq hΦ hS L
    ((f.continuous.add (f.continuous.comp ((Φ.obj A).continuous_parity ⊤))).smul continuous_const)
    fun u => by rw [hL, hL, map_smul, hv, (Φ.obj A).parity_parity, add_comm]
  let J := (Φ.act (refl A)).app ⊤ j
  have hJ : J (J v) = -v := (act_mul j j v).symm.trans <|
    (congrArg (fun x => (Φ.act (refl A)).app ⊤ x v) hj).trans (act_neg_one v)
  have hJL : J (L v) = L (J v) := by
    rw [← hx, ← act_mul, hc x hx', act_mul]
  rw [hL, hL, hv, map_smul] at hJL
  obtain ⟨d, hd⟩ : ∃ d : ℝ, J v = d • v := ⟨(f v + f v)⁻¹ * _, by
    rw [mul_smul, ← hJL, smul_smul, inv_mul_cancel₀ (by simpa [← two_mul] using hf), one_smul]⟩
  have h : (d * d + 1) • v = 0 := by
    rw [add_smul, one_smul, ← eq_neg_iff_add_eq_zero, ← hJ, hd, map_smul, hd, smul_smul]
  exact hv₀ ((smul_eq_zero.1 h).resolve_left
    (add_pos_of_nonneg_of_pos (mul_self_nonneg d) one_pos).ne')

/-- The product of two twists with commutative algebras that have odd elements with the square `-1`
is not equivalent to the constant twist. -/
theorem not_isProduct (hc : ∀ x y, mul T A x y = mul T A y x)
    (hc' : ∀ x y, mul T' A x y = mul T' A y x) {e e'} (he : (T.obj (refl A)).HasDegree e 1)
    (he' : (T'.obj (refl A)).HasDegree e' 1) (h : mul T A e e = -T.one A)
    (h' : mul T' A e' e' = -T'.one A) (h₁ : T.one A ≠ 0) (h₁' : T'.one A ≠ 0) :
    ¬ FermionicPowers.IsProduct T T' Q := fun hQ => by
  obtain ⟨w, hw, hww, hwu⟩ := exists_mul_eq hS hQ hc hc' he he' h h'
  obtain ⟨z, hz, hzv⟩ := exists_act_eq hΦ hS ((Φ.obj A).parity ⊤) ((Φ.obj A).continuous_parity ⊤)
    fun _ => rfl
  have hzz : mul Q A z z = Q.one A := (hΦ (refl A) ⊤).1 <| LinearMap.ext fun v => by
    rw [act_mul, hzv, (Φ.obj A).parity_parity, act_one]
  have hzu u : mul Q A z u = mul Q A ((Q.obj (refl A)).parity ⊤ u) z :=
    (hΦ (refl A) ⊤).1 <| LinearMap.ext fun v => by
      rw [act_mul, act_mul, hzv]
      exact (Φ.act (refl A)).app_parity ⊤ u v
  have hwz : mul Q A w z = mul Q A z w := (hwu z).trans (congrArg (mul Q A · w) hz)
  have heven {v : (Φ.obj A).sections ⊤} (hv : (Φ.obj A).parity ⊤ v = v) : v = 0 := by
    refine eq_zero_of_commute hΦ hS (j := mul Q A z w) ?_ (fun x hx => ?_) hv
    · exact (Q.mul_assoc_refl A z w _).trans <| (congrArg (mul Q A z)
        ((Q.mul_assoc_refl A w z w).symm.trans ((congrArg (mul Q A · w) hwz).trans
          (Q.mul_assoc_refl A z w w)))).trans <| (Q.mul_assoc_refl A z z _).symm.trans <|
            (congrArg₂ (mul Q A · ·) hzz hww).trans (Q.one_mul_refl A _)
    · exact (Q.mul_assoc_refl A z w x).trans <| (congrArg (mul Q A z) ((hwu x).trans
        (congrArg (mul Q A · w) hx))).trans <| (Q.mul_assoc_refl A z x w).symm.trans <|
          (congrArg (mul Q A · w) ((hzu x).trans (congrArg (mul Q A · z) hx))).trans
            (Q.mul_assoc_refl A x z w)
  have hodd (v : (Φ.obj A).sections ⊤) : (Φ.obj A).parity ⊤ v = -v := eq_neg_of_add_eq_zero_right <|
    heven (by rw [map_add, (Φ.obj A).parity_parity, add_comm])
  obtain ⟨E, hE, hEE⟩ := exists_odd hQ he h
  have hv (v : (Φ.obj A).sections ⊤) : v = 0 := by
    have hEv : (Φ.act (refl A)).app ⊤ E v = 0 :=
      heven <| ((Φ.act (refl A)).app_parity ⊤ E v).trans <|
        (congrArg₂ (fun x u => (Φ.act (refl A)).app ⊤ x u) hE (hodd v)).trans <|
          (map_neg ((Φ.act (refl A)).app ⊤ _) v).trans <| (congrArg Neg.neg
            (LinearMap.congr_fun (map_neg ((Φ.act (refl A)).app ⊤) E) v)).trans (neg_neg _)
    refine neg_eq_zero.1 ((act_neg_one v).symm.trans ?_)
    rw [← hEE, act_mul, hEv, map_zero]
  obtain ⟨m, hm, -, -, ho, -⟩ := hQ
  exact tensor_ne_zero hS (hm (refl A)) (T.parity_one A) h₁ h₁'
    ((ho A).trans ((hΦ (refl A) ⊤).1 (LinearMap.ext fun v => (hv _).trans (hv _).symm)))

end Algebra

/-- The algebra that a fermionic twist gives to the point with reversed sides is commutative, with
an odd element that has the square `-1`. -/
theorem exists_complex {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : Fermion T) :
    let A := pointObject.reverse.overPoint
    (∀ x y, mul T A x y = mul T A y x) ∧ T.one A ≠ 0 ∧
      ∃ e, (T.obj (refl A)).HasDegree e 1 ∧ mul T A e e = -T.one A := by
  intro A
  obtain ⟨φ, ⟨h₁, hm, hφ⟩, -⟩ := isCliffordAlgebra_complex.existsUnique_linearEquiv
    (F.isCliffordAlgebra isPoint_superDomain (A := A) (.reflRight _) rfl)
  refine ⟨fun x y => ?_, fun h => one_ne_zero (φ.injective (h₁.trans (h.trans (map_zero φ).symm))),
    _, F.hasDegree_spinor isPoint_superDomain A (pointSpinor 1), ?_⟩
  · obtain ⟨z, rfl⟩ := φ.surjective x
    obtain ⟨w, rfl⟩ := φ.surjective y
    exact (hm z w).symm.trans ((congrArg φ (mul_comm z w)).trans (hm w z))
  · exact (F.spinor_mul_spinor isPoint_superDomain A (isGreenForm_pointObject_iff.2 rfl).reverse
      (pointSpinor 1)).trans ((congrArg (· • T.one A) ((congrArg Neg.neg
        (pointGreenForm_pointSpinor 1)).trans (congrArg Neg.neg (one_pow 2)))).trans
          (neg_one_smul ℝ _))

/-- The twist of degree one is not fermionic. -/
theorem isEmpty_fermion_one (P : FermionicPowers.{0}) : IsEmpty (Fermion (P.twist 1)) :=
  ⟨fun F => by
    obtain ⟨F'⟩ := P.isFermionic
    obtain ⟨Q, hQ, Φ, hΦ⟩ := P.exists_isEquivalence
    obtain ⟨hc, h₁, e, he, h⟩ := exists_complex F
    obtain ⟨hc', h₁', e', he', h'⟩ := exists_complex F'
    exact not_isProduct hΦ isPoint_superDomain hc hc' he he' h h' h₁ h₁' hQ⟩

/-- No twist of even degree is fermionic: it gives an even line to a circle on which the odd
coordinate can be chosen globally. -/
theorem odd_of_fermion (P : FermionicPowers.{0}) {n : ℤ} (F : Fermion (P.twist n)) : Odd n := by
  by_contra hn
  let c := LineFamily.productCoords (p := 0) 0 ⊤
  let V := (P.twist n).obj (c.spinCircleBordism one_pos 1).overPoint
  obtain ⟨h, h₁⟩ := F.isLine_spinCircle isPoint_superDomain c one_pos 1
  have h₀ (x : V.sections ⊤) : V.parity ⊤ x = (-1 : ℤ) ^ n.natAbs • x :=
    P.isHomogeneous_spinCircle isPoint_superDomain c one_pos n ⊤ x
  have : Nontrivial (V.sections ⊤) := Module.nontrivial_of_finrank_pos (h ▸ one_pos)
  obtain ⟨x, hx⟩ := exists_ne (0 : V.sections ⊤)
  have : IsAddTorsionFree (V.sections ⊤) := .of_isTorsionFree ℝ _
  refine hx (self_eq_neg.1 ?_)
  have h₂ : V.parity ⊤ x = (-1 : ℤ) ^ 1 • x := h₁ x
  rw [h₀, (Int.natAbs_even.2 (Int.not_odd_iff_even.1 hn)).neg_one_pow, one_smul, pow_one,
    neg_one_smul] at h₂
  exact h₂

end FurtherNotions

end
