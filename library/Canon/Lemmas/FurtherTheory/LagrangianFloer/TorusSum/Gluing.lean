/-
The two pieces of the connected sum with a thickened torus.
-/
import Canon.FurtherTheory.LagrangianFloer.TorusSum
import Canon.Lemmas.Topology.GluedSpace

/-!
# The two pieces of the connected sum

The complements of the centres of the two balls are open in the connected sum, and they meet in the
balls without their centres.
-/

open Set Topology

noncomputable section

namespace GluedSpace

variable {A B N : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N] {a : N → A}
  {b : N → B}

/-- Gluing along open embeddings: the quotient map is open. -/
theorem isOpenMap_mk (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) : IsOpenMap (mk a b) := by
  intro C hC
  rw [isOpen_sum_iff] at hC
  rw [isOpen_iff, preimage_inl_image_mk ha.injective hb.injective,
    preimage_inr_image_mk ha.injective hb.injective]
  exact ⟨hC.1.union (ha.isOpenMap _ (hC.2.preimage hb.continuous)),
    hC.2.union (hb.isOpenMap _ (hC.1.preimage ha.continuous))⟩

theorem isOpenEmbedding_inl (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) :
    IsOpenEmbedding (inl a b) :=
  .of_continuous_injective_isOpenMap continuous_inl (inl_injective ha.injective hb.injective)
    ((isOpenMap_mk ha hb).comp IsOpenEmbedding.inl.isOpenMap)

theorem isOpenEmbedding_inr (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) :
    IsOpenEmbedding (inr a b) :=
  .of_continuous_injective_isOpenMap continuous_inr (inr_injective ha.injective hb.injective)
    ((isOpenMap_mk ha hb).comp IsOpenEmbedding.inr.isOpenMap)

end GluedSpace

namespace FurtherTheory.LagrangianFloer

/-- The map `x ↦ exp (2i arctan x)` is an open embedding of the line in the circle. -/
theorem isOpenEmbedding_exp_arctan :
    IsOpenEmbedding fun x : ℝ => Circle.exp (2 * Real.arctan x) := by
  have h : IsOpenEmbedding Real.arctan :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun x y hxy => ?_)
    (isLocalHomeomorph_circleExp.isOpenMap.comp
      ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap.comp h.isOpenMap))
  have := arg_exp_arctan x
  rw [show Circle.exp (2 * Real.arctan x) = Circle.exp (2 * Real.arctan y) from hxy,
    arg_exp_arctan] at this
  exact Real.arctan_injective (by linarith)

theorem coe_torusBall_snd (x : ℂ × ℝ) :
    ((torusBall x).2 : ℝ) = 1 / 2 + Real.arctan x.2 / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan x.2
  have h2 := Real.arctan_lt_pi_div_two x.2
  rw [torusBall, coe_projIcc, min_eq_right, max_eq_right]
  · have : -(1 / 2) ≤ Real.arctan x.2 / (2 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  · have : Real.arctan x.2 / (2 * Real.pi) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith

theorem isOpenEmbedding_torusBall : IsOpenEmbedding torusBall := by
  have h : IsOpenEmbedding Real.arctan :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  let l : ℝ → unitInterval := fun x => (torusBall (0, x)).2
  have hl : IsOpenEmbedding (Subtype.val ∘ l) := by
    have : Subtype.val ∘ l = (Homeomorph.addLeft (1 / 2 : ℝ)) ∘
        (Homeomorph.mulRight₀ _ (inv_ne_zero hpi)) ∘ Real.arctan :=
      funext fun x => (coe_torusBall_snd (0, x)).trans (by rw [div_eq_mul_inv]; rfl)
    rw [this]
    exact (Homeomorph.isOpenEmbedding _).comp ((Homeomorph.isOpenEmbedding _).comp h)
  have hlc : Continuous l := by
    show Continuous fun x : ℝ => projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + Real.arctan x / (2 * Real.pi))
    fun_prop
  have hl' : IsOpenEmbedding l := by
    refine ⟨.of_comp hlc continuous_subtype_val hl.isEmbedding, ?_⟩
    have : range l = Subtype.val ⁻¹' range (Subtype.val ∘ l) := by
      ext t
      exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    rw [this]
    exact hl.isOpen_range.preimage continuous_subtype_val
  exact ((isOpenEmbedding_exp_arctan.prodMap isOpenEmbedding_exp_arctan).prodMap hl').comp
    (Complex.equivRealProdCLM.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding

/-- The squared length of a point of the ball is positive off the centre. -/
theorem normSq_add_sq_pos {x : ℂ × ℝ} (hx : x ≠ 0) : 0 < Complex.normSq x.1 + x.2 ^ 2 := by
  by_cases h : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h h2)
    have := sq_pos_of_ne_zero h2
    linarith [Complex.normSq_nonneg x.1]
  · linarith [Complex.normSq_pos.2 h, sq_nonneg x.2]

theorem evert_ne_zero {x : ℂ × ℝ} (hx : x ≠ 0) : evert x ≠ 0 := fun h => by
  rw [evert, smul_eq_zero] at h
  rcases h with h | h
  · exact (inv_pos.2 (normSq_add_sq_pos hx)).ne' h
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact hx (Prod.ext (star_eq_zero.1 h1) h2)

/-- Turning the ball inside out twice changes nothing. -/
theorem evert_evert {x : ℂ × ℝ} (hx : x ≠ 0) : evert (evert x) = x := by
  have hN := normSq_add_sq_pos hx
  set N := Complex.normSq x.1 + x.2 ^ 2 with hNdef
  have e : evert x = N⁻¹ • (star x.1, x.2) := rfl
  have h2 : Complex.normSq (evert x).1 + (evert x).2 ^ 2 = N⁻¹ := by
    rw [e]
    simp only [Prod.smul_mk, Complex.real_smul, map_mul, Complex.normSq_ofReal, smul_eq_mul, mul_pow]
    rw [show Complex.normSq (star x.1) = Complex.normSq x.1 from Complex.normSq_conj _,
      show N⁻¹ * N⁻¹ * Complex.normSq x.1 + N⁻¹ ^ 2 * x.2 ^ 2 = N⁻¹ * N⁻¹ * N by rw [hNdef]; ring]
    field_simp
  rw [evert, h2, inv_inv, e]
  simp [Prod.smul_mk, hN.ne']

theorem continuousOn_evert : ContinuousOn evert {0}ᶜ := by
  unfold evert
  refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun x hx => (normSq_add_sq_pos hx).ne') (by fun_prop)
  exact ((Complex.continuous_normSq.comp continuous_fst).add (by fun_prop)).continuousOn

/-- The ball without its centre, turned inside out. -/
def evertHomeomorph : {x : ℂ × ℝ // x ≠ 0} ≃ₜ {x : ℂ × ℝ // x ≠ 0} where
  toFun x := ⟨evert x, evert_ne_zero x.2⟩
  invFun x := ⟨evert x, evert_ne_zero x.2⟩
  left_inv x := Subtype.ext (evert_evert x.2)
  right_inv x := Subtype.ext (evert_evert x.2)
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 continuousOn_evert).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 continuousOn_evert).subtype_mk _

variable {Y : Type*} {b : ℂ × ℝ → Y}

/-- The two embeddings of the ball without its centre along which the pieces are glued. -/
def seamFst (hb : b.Injective) (x : {x : ℂ × ℝ // x ≠ 0}) : {y // y ≠ b 0} :=
  ⟨b x, hb.ne x.2⟩

def seamSnd (x : {x : ℂ × ℝ // x ≠ 0}) : {q // q ≠ torusBall 0} :=
  ⟨torusBall (evert x), isOpenEmbedding_torusBall.injective.ne (evert_ne_zero x.2)⟩

theorem torusSum_rel (hb : b.Injective) :
    (fun (p q : {y // y ≠ b 0} ⊕ {q // q ≠ torusBall 0}) =>
      ∃ x hx hx', p = .inl ⟨b x, hx⟩ ∧ q = .inr ⟨torusBall (evert x), hx'⟩) =
      GluedSpace.SeamRel (seamFst hb) seamSnd := by
  ext p q
  constructor
  · rintro ⟨x, hx, hx', rfl, rfl⟩
    exact ⟨⟨x, fun h => hx (congrArg b h)⟩, rfl, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨x, _, _, rfl, rfl⟩

variable [TopologicalSpace Y]

theorem isOpenEmbedding_seamFst [T1Space Y] (hb : IsOpenEmbedding b) :
    IsOpenEmbedding (seamFst hb.injective) :=
  .of_comp _ (isOpen_ne.isOpenEmbedding_subtypeVal : IsOpenEmbedding (Subtype.val : {y // y ≠ b 0} → Y))
    (hb.comp isOpen_ne.isOpenEmbedding_subtypeVal)

theorem isOpenEmbedding_seamSnd : IsOpenEmbedding seamSnd :=
  .of_comp _ (isOpen_ne.isOpenEmbedding_subtypeVal :
      IsOpenEmbedding (Subtype.val : {q // q ≠ torusBall 0} → (Circle × Circle) × unitInterval))
    (isOpenEmbedding_torusBall.comp ((isOpen_ne.isOpenEmbedding_subtypeVal :
      IsOpenEmbedding (Subtype.val : {x : ℂ × ℝ // x ≠ 0} → ℂ × ℝ)).comp
        evertHomeomorph.isOpenEmbedding))

namespace TorusSum

variable (b) in
/-- The inclusion of `Y ∖ {z}` in the connected sum. -/
def inl (y : {y // y ≠ b 0}) : TorusSum b := Quot.mk _ (.inl y)

variable (b) in
/-- The inclusion of the thickened torus without a point in the connected sum. -/
def inr (q : {q // q ≠ torusBall 0}) : TorusSum b := Quot.mk _ (.inr q)

/-- The connected sum as a space glued along a seam. -/
theorem facts [T1Space Y] (hb : IsOpenEmbedding b) :
    IsOpenEmbedding (inl b) ∧ IsOpenEmbedding (inr b) ∧
      ∀ y q, inl b y = inr b q ↔ ∃ x, y = seamFst hb.injective x ∧ q = seamSnd x := by
  have key : ∀ r, r = GluedSpace.SeamRel (seamFst hb.injective) seamSnd →
      IsOpenEmbedding (fun y => Quot.mk r (.inl y)) ∧ IsOpenEmbedding (fun q => Quot.mk r (.inr q)) ∧
        ∀ y q, Quot.mk r (.inl y) = Quot.mk r (.inr q) ↔
          ∃ x, y = seamFst hb.injective x ∧ q = seamSnd x := by
    rintro _ rfl
    exact ⟨GluedSpace.isOpenEmbedding_inl (isOpenEmbedding_seamFst hb) isOpenEmbedding_seamSnd,
      GluedSpace.isOpenEmbedding_inr (isOpenEmbedding_seamFst hb) isOpenEmbedding_seamSnd,
      fun y q => GluedSpace.inl_eq_inr_iff (isOpenEmbedding_seamFst hb).injective
        isOpenEmbedding_seamSnd.injective⟩
  exact key _ (torusSum_rel hb.injective)

end TorusSum

end FurtherTheory.LagrangianFloer

end
