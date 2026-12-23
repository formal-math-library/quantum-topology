/-
The representations of the Heisenberg group of order 27 and their central characters.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.GradedSpherical
import Canon.Lemmas.GroupTheory.HeisenbergThree
import Canon.Lemmas.Hopf.FDRepGroupAlgebra
import Canon.Lemmas.Hopf.FDRepPivotal
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A graded spherical category with multiplicities

The central element `z` of the Heisenberg group of order `27` acts on a simple representation by a
third root of unity, its degree in `ℤ/3`.

* `FurtherTheory.HeisenbergRep`: the complex representations, a finite semisimple spherical category
  of dimension `27`.
* `FurtherTheory.HeisenbergRep.degree`: the representations of a degree.
* `FurtherTheory.HeisenbergRep.indicator_eq_one`: the simple representations isomorphic to their
  duals have the second Frobenius–Schur indicator `1`.
-/

open CategoryTheory MonoidalCategory Hopf RelativeModular
open ModifiedTrace (IsSimple)

noncomputable section

namespace FurtherTheory

/-- The complex representations of the Heisenberg group of order `27`. -/
def HeisenbergRep : Type 1 :=
  FDRep ℂ (MonoidAlgebra ℂ HeisenbergThree)

namespace HeisenbergRep

instance : Category.{0} HeisenbergRep :=
  inferInstanceAs (Category.{0} (FDRep ℂ (MonoidAlgebra ℂ HeisenbergThree)))

instance : MonoidalCategory HeisenbergRep :=
  inferInstanceAs (MonoidalCategory (FDRep ℂ (MonoidAlgebra ℂ HeisenbergThree)))

instance : RightRigidCategory HeisenbergRep :=
  inferInstanceAs (RightRigidCategory (FDRep ℂ (MonoidAlgebra ℂ HeisenbergThree)))

instance : PivotalCategoryB HeisenbergRep :=
  FDRep.pivotalCategory (isPivotalElem_one_iff.2 (isInvolutory_monoidAlgebra ℂ HeisenbergThree))

instance : Preadditive HeisenbergRep :=
  inferInstanceAs (Preadditive (FDRep ℂ (MonoidAlgebra ℂ HeisenbergThree)))

instance : Linear ℂ HeisenbergRep :=
  inferInstanceAs (Linear ℂ (FDRep ℂ (MonoidAlgebra ℂ HeisenbergThree)))

instance : MonoidalPreadditive HeisenbergRep :=
  inferInstanceAs (MonoidalPreadditive (FDRep ℂ (MonoidAlgebra ℂ HeisenbergThree)))

instance : MonoidalLinear ℂ HeisenbergRep :=
  inferInstanceAs (MonoidalLinear ℂ (FDRep ℂ (MonoidAlgebra ℂ HeisenbergThree)))

instance : IsAdditiveSpherical ℂ HeisenbergRep :=
  FDRep.isAdditiveSpherical (isInvolutory_monoidAlgebra ℂ HeisenbergThree)

theorem natCard_heisenbergThree : Nat.card HeisenbergThree = 27 := by
  rw [Nat.card_eq_fintype_card]
  rfl

theorem isFiniteSemisimpleSpherical : IsFiniteSemisimpleSpherical ℂ HeisenbergRep :=
  FDRep.isFiniteSemisimpleSpherical_monoidAlgebra ℂ HeisenbergThree
    (by rw [natCard_heisenbergThree]; norm_num)

/-- The dimension of the category is the order of the group. -/
theorem categoryDim_eq : IsAdditiveSpherical.categoryDim ℂ HeisenbergRep = 27 := by
  refine (@FDRep.categoryDim_monoidAlgebra ℂ _ HeisenbergThree _ _ _
    (by rw [natCard_heisenbergThree]; norm_num)
    (inferInstanceAs (IsAdditiveSpherical ℂ HeisenbergRep))).trans ?_
  rw [natCard_heisenbergThree]
  norm_num

/-- The representations, with their underlying spaces. -/
abbrev Rep : Type 1 :=
  FDRep ℂ (MonoidAlgebra ℂ HeisenbergThree)

/-- The action of the group. -/
def act (V : Rep) : HeisenbergThree →* Module.End ℂ V.V :=
  (V.ρ : _ →* Module.End ℂ V.V).comp (MonoidAlgebra.of ℂ _)

theorem act_tensor (V W : Rep) (g : HeisenbergThree) :
    act (V ⊗ W) g = TensorProduct.map (act V g) (act W g) := by
  change tensorRep V.ρ W.ρ (MonoidAlgebra.of ℂ _ g) = _
  exact tensorRep_of_isGroupLikeElem _ _ (MonoidAlgebra.isGroupLikeElem_of g)

theorem act_rightDual (V : Rep) (g : HeisenbergThree) :
    act (Vᘁ : Rep) g = Module.Dual.transpose (act V g⁻¹) := by
  change Module.Dual.transpose (V.ρ (HopfAlgebra.antipode ℂ (MonoidAlgebra.single g 1))) = _
  rw [MonoidAlgebra.antipode_single]
  rfl

theorem comp_act {V W : Rep} (f : V ⟶ W) (g : HeisenbergThree) : f.1 ∘ₗ act V g = act W g ∘ₗ f.1 :=
  f.2 _

/-- The representations on which `z` acts by the `g`th third root of unity. -/
def degree (g : ZMod 3) : ObjectProperty HeisenbergRep := fun V : Rep =>
  act V .z = (ZMod.stdAddChar g : ℂ) • 1

theorem isGrading : IsGrading degree where
  tensor_mem {g h} (V W : Rep) hV hW := by
    change act (V ⊗ W) .z = _
    rw [act_tensor, show act V .z = _ from hV, show act W .z = _ from hW,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, AddChar.map_add_eq_mul]
    congr 1
    exact TensorProduct.map_id
  rightDual_mem {g} (V : Rep) hV := by
    have h : act V HeisenbergThree.z⁻¹ = (ZMod.stdAddChar g : ℂ)⁻¹ • 1 := by
      have h1 : act V HeisenbergThree.z⁻¹ * act V .z = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      rw [show act V .z = _ from hV, mul_smul_comm, mul_one] at h1
      have h0 : (ZMod.stdAddChar g : ℂ) ≠ 0 := Circle.coe_ne_zero _
      rw [← h1, smul_smul, inv_mul_cancel₀ h0, one_smul]
    change act (Vᘁ : Rep) .z = _
    rw [act_rightDual, h, map_smul, AddChar.map_neg_eq_inv]
    rfl
  eq_zero_of_ne {g h} (V W : Rep) hV hW hgh f := by
    refine FDRep.hom_ext ?_
    have hf := comp_act f .z
    rw [show act V .z = _ from hV, show act W .z = _ from hW, LinearMap.comp_smul,
      LinearMap.smul_comp] at hf
    have h' : ((ZMod.stdAddChar g : ℂ) - ZMod.stdAddChar h) • f.1 = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hf
    exact (smul_eq_zero.1 h').resolve_left fun h0 =>
      hgh (ZMod.injective_stdAddChar (sub_eq_zero.1 h0))

/-- Every simple representation has a degree. -/
theorem exists_degree (V : HeisenbergRep) (hV : IsSimple ℂ V) : ∃ g, degree g V := by
  let W : Rep := V
  have hcomm : ∀ b : HeisenbergThree, .z * b = b * .z := by decide
  have hz (a : MonoidAlgebra ℂ HeisenbergThree) :
      Commute (MonoidAlgebra.of ℂ _ HeisenbergThree.z) a :=
    MonoidAlgebra.single_commute hcomm (fun _ => Commute.one_left _) a
  let f : W ⟶ W := ⟨act W .z, FDRep.mem_intertwiners fun a => by
    change W.ρ _ * W.ρ a = W.ρ a * W.ρ _
    rw [← map_mul, (hz a).eq, map_mul]⟩
  obtain ⟨c, hc⟩ := hV.2 f
  have hc' : act W .z = c • 1 := (congrArg Subtype.val hc).symm
  have h3 : c ^ 3 = 1 := by
    have h : act W .z ^ 3 = 1 := by
      rw [← map_pow, show HeisenbergThree.z ^ 3 = 1 by decide, map_one]
    rw [hc', smul_pow, one_pow] at h
    exact hV.1 (Subtype.ext (h.trans (one_smul ℂ _).symm))
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp 3 (by decide)).eq_pow_of_pow_eq_one h3
  refine ⟨(i : ℤ), hc'.trans ?_⟩
  rw [← hi, ← Complex.exp_nat_mul, ZMod.stdAddChar_coe]
  congr 2
  push_cast
  ring

/-- On a simple representation of degree zero every linear endomorphism is a multiple of the
identity. -/
theorem exists_smul_eq {V : Rep} (hs : IsSimple ℂ (show HeisenbergRep from V))
    (hV : act V .z = 1) (f : Module.End ℂ V.V) : ∃ c : ℂ, c • 1 = f := by
  have hz : ∀ p q : HeisenbergThree, ∃ n : Fin 3, p * q = q * p * .z ^ n.1 := by decide +kernel
  have hcomm (p q : HeisenbergThree) : act V p * act V q = act V q * act V p := by
    obtain ⟨n, hn⟩ := hz p q
    rw [← map_mul, hn, map_mul, map_pow, hV, one_pow, mul_one, map_mul]
  have hint (f : Module.End ℂ V.V) (hf : ∀ p, f * act V p = act V p * f) : ∃ c : ℂ, c • 1 = f := by
    obtain ⟨c, hc⟩ := hs.2 (⟨f, FDRep.mem_intertwiners fun a => by
      induction a using MonoidAlgebra.induction_on with
      | of p => exact hf p
      | add a b ha hb => rw [map_add, LinearMap.comp_add, ha, hb, LinearMap.add_comp]
      | smul r a ha => rw [map_smul, LinearMap.comp_smul, ha, LinearMap.smul_comp]⟩ : V ⟶ V)
    exact ⟨c, congrArg Subtype.val hc⟩
  refine hint f fun p => ?_
  obtain ⟨c, hc⟩ := hint (act V p) fun q => hcomm p q
  rw [← hc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- An isomorphism of a simple representation of degree zero with its dual is its own mate. -/
theorem eq_mate {V : Rep} (hs : IsSimple ℂ (show HeisenbergRep from V)) (hV : degree 0 V)
    (u : V ⟶ (Vᘁ : Rep)) : u = (FDRep.pivotalIso (isPivotalElem_one_iff.2
      (isInvolutory_monoidAlgebra ℂ HeisenbergThree)) V).hom ≫ (uᘁ) := by
  have hz : act V .z = 1 := (show act V .z = _ from hV).trans (by
    rw [AddChar.map_zero_eq_one, one_smul])
  have h (B : V.V →ₗ[ℂ] V.V →ₗ[ℂ] ℂ) (v w : V.V) : B v w = B w v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
      obtain ⟨c, hc⟩ := exists_smul_eq hs hz (φ.smulRight w)
      obtain rfl : c • v = w := by simpa [hφ] using LinearMap.congr_fun hc v
      simp
  refine FDRep.hom_ext (LinearMap.ext fun v => LinearMap.ext fun w => (h u.1 v w).trans ?_)
  rw [FDRep.comp_val, FDRep.rightAdjointMate_val, FDRep.pivotalIso_hom_val, map_one]
  rfl

/-- A simple representation that is isomorphic to its dual has the second indicator `1`. -/
theorem indicator_eq_one {V : HeisenbergRep} (hs : IsSimple ℂ V) (u : V ≅ (Vᘁ : HeisenbergRep)) :
    FrobeniusSchur.indicator ℂ 2 V = 1 := by
  obtain ⟨g, hg⟩ := exists_degree V hs
  obtain rfl : g = 0 := (by decide : ∀ g : ZMod 3, g + g = 0 → g = 0) g
    (isGrading.add_self_eq_zero hs hg u)
  exact (FurtherTheorems.RelativeSpherical.pairing_eq_iff_indicator hs u).1
    ((familyIso_iff u u).2 (eq_mate hs hg u.hom))

/-- The action on the functions on `ℤ/3` by translations and characters. -/
def functionsHom (g : ZMod 3) : HeisenbergThree →* Module.End ℂ (ZMod 3 → ℂ) where
  toFun p := {
    toFun := fun f t => ZMod.stdAddChar (g * (p.c + p.b * t)) * f (t + p.a)
    map_add' := fun f f' => by ext t; simp [mul_add]
    map_smul' := fun r f => by ext t; simp [mul_left_comm] }
  map_one' := LinearMap.ext fun f => funext fun t => by
    change ZMod.stdAddChar (g * (0 + 0 * t)) * f (t + 0) = f t
    simp
  map_mul' p q := LinearMap.ext fun f => funext fun t => by
    change ZMod.stdAddChar (g * (p.c + q.c + p.a * q.b + (p.b + q.b) * t)) *
      f (t + (p.a + q.a)) = ZMod.stdAddChar (g * (p.c + p.b * t)) *
        (ZMod.stdAddChar (g * (q.c + q.b * (t + p.a))) * f (t + p.a + q.a))
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_assoc t]
    congr 2
    ring

/-- The representation on the functions on `ℤ/3`. -/
def functions (g : ZMod 3) : HeisenbergRep :=
  show Rep from { V := ZMod 3 → ℂ, ρ := MonoidAlgebra.lift ℂ _ _ (functionsHom g) }

theorem degree_functions (g : ZMod 3) : degree g (functions g) := by
  have h : MonoidAlgebra.lift ℂ _ _ (functionsHom g) (MonoidAlgebra.of ℂ _ .z) =
      (ZMod.stdAddChar g : ℂ) • 1 := by
    rw [MonoidAlgebra.lift_of]
    refine LinearMap.ext fun f => funext fun t => ?_
    change ZMod.stdAddChar (g * (1 + 0 * t)) * f (t + 0) = ZMod.stdAddChar g * f t
    simp
  exact h

/-- Every degree has a simple representation. -/
theorem exists_isSimple (g : ZMod 3) : ∃ V, degree g V ∧ IsSimple ℂ V := by
  obtain ⟨J, hJ⟩ := isFiniteSemisimpleSpherical.1.2.2
  obtain ⟨n, a, ha⟩ := hJ.exists_sum_comp_eq_id (functions g)
  obtain ⟨i, hi⟩ : ∃ i, (a i).2.1 ≠ 0 := by
    by_contra! h
    have : Nontrivial (FDRep.V (show Rep from functions g)) :=
      inferInstanceAs (Nontrivial (ZMod 3 → ℂ))
    refine FDRep.id_ne_zero (show Rep from functions g) (ha.symm.trans ?_)
    exact Finset.sum_eq_zero fun i _ => by rw [h i, Limits.zero_comp]
  exact ⟨_, GradedSpherical.mem_of_ne_zero isGrading exists_degree (degree_functions g)
    (hJ.isSimpleObject _) hi, hJ.isSimpleObject _⟩

/-- In a degree `g ≠ 0` the dimensions are multiples of three. -/
theorem three_dvd_finrank {g : ZMod 3} (hg : g ≠ 0) {V : Rep} (hV : degree g V) :
    3 ∣ Module.finrank ℂ V.V := by
  have hxy : act V .x * act V .y = (ZMod.stdAddChar g : ℂ) • (act V .y * act V .x) := by
    rw [← map_mul, show HeisenbergThree.x * .y = .z * (.y * .x) by decide, map_mul, map_mul,
      show act V .z = _ from hV, smul_mul_assoc, one_mul]
  have hdet := congrArg LinearMap.det hxy
  rw [LinearMap.det_smul, map_mul, map_mul, mul_comm (LinearMap.det (act V .y))] at hdet
  have hne (p : HeisenbergThree) : LinearMap.det (act V p) ≠ 0 := fun h => by
    have h1 := congrArg LinearMap.det (map_mul (act V) p p⁻¹)
    rw [mul_inv_cancel, map_one, map_one, map_mul, h, zero_mul] at h1
    exact one_ne_zero h1
  have h1 := (right_eq_mul₀ (mul_ne_zero (hne .x) (hne .y))).1 hdet
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 3))] at h1
  have h2 := ZMod.injective_stdAddChar h1
  rw [nsmul_eq_mul] at h2
  exact (ZMod.natCast_eq_zero_iff _ _).1 ((mul_eq_zero.1 h2).resolve_right hg)

end HeisenbergRep

end FurtherTheory

end
