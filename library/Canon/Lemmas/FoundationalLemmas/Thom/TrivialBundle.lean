/-
The Thom space of a trivial bundle.
-/
import Canon.Topology.ThomSpace
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The Thom space of a trivial bundle

For a finite-dimensional real normed space `V` and any space `B` the Thom space
`E ∪ C(E ∖ B)` of the trivial bundle `E = B × V` is homotopy equivalent, relative to the base
point, to `B₊ ∧ S^V`, the smash product of `B` with a point added and the one-point
compactification of `V`.  A point of the cone over `(b, v)` at the height `t` goes to
`b ∧ (1 - t)⁻¹ v`, and the cone point to the base point; in the other direction `b ∧ w` stays in
`E` while the norm of `w` is at most `1`, and a longer `w` goes to the point of the cone over
`(b, w / ‖w‖)` at the height `1 - 1 / ‖w‖`.  The one composite is the identity, and the other is
joined to the identity by rescaling the pairs `(v, 1 - t)`.

## Main definitions

* `FoundationalLemmas.Thom.PlusSmashSphere B V`: the space `B₊ ∧ S^V`.
* `FoundationalLemmas.Thom.toSmash`, `FoundationalLemmas.Thom.fromSmash`: the two maps.
* `FoundationalLemmas.Thom.rescaleHomotopy`: the homotopy, stationary at the cone point.

## Main results

* `FoundationalLemmas.Thom.exists_pointed_homotopy_inverse_smash`
-/

universe u v

open Bundle VectorBundle Topology Filter
open scoped OnePoint unitInterval

noncomputable section

namespace FoundationalLemmas.Thom

variable (B : Type v) [TopologicalSpace B] (V : Type u) [NormedAddCommGroup V]

/-- The vectors other than zero of the trivial bundle `B × V`. -/
abbrev NonzeroVectors : Set (TotalSpace V (Trivial B V)) := zeroSectionCompl V (Trivial B V)

/-- The Thom space of the trivial bundle `B × V`. -/
abbrev TrivialThom : Type max v u := ThomSpace V (Trivial B V)

/-- The space `B₊ ∧ S^V`: the smash product of `B` with a point added and the one-point
compactification of `V`. -/
abbrev PlusSmashSphere : Type max v u :=
  SmashProduct (Sum.inr () : B ⊕ Unit) (∞ : OnePoint V)

variable {B V}

/-- The point of the trivial bundle with the vector `w` over `b`. -/
def ofVec (b : B) (w : V) : TotalSpace V (Trivial B V) := ⟨b, w⟩

/-- The vector of a point of the trivial bundle. -/
def vec (v : TotalSpace V (Trivial B V)) : V := v.2

omit [TopologicalSpace B] [NormedAddCommGroup V] in
/-- A point is the point of its vector over its base point. -/
theorem ofVec_vec (v : TotalSpace V (Trivial B V)) : ofVec v.proj (vec v) = v := rfl

/-- The vector depends continuously on the point. -/
theorem continuous_vec : Continuous (vec : TotalSpace V (Trivial B V) → V) :=
  continuous_snd.comp (Trivial.homeomorphProd B V).continuous

/-- The base point depends continuously on the point. -/
theorem continuous_proj : Continuous (TotalSpace.proj : TotalSpace V (Trivial B V) → B) :=
  continuous_fst.comp (Trivial.homeomorphProd B V).continuous

/-- The point depends continuously on its base point and its vector. -/
theorem continuous_ofVec : Continuous fun p : B × V => ofVec p.1 p.2 :=
  (Trivial.homeomorphProd B V).symm.continuous

omit [TopologicalSpace B] in
/-- A point is off the zero section exactly when its vector is not zero. -/
theorem mem_nonzeroVectors_iff (v : TotalSpace V (Trivial B V)) :
    v ∈ NonzeroVectors B V ↔ vec v ≠ 0 :=
  ⟨fun h h0 => h ⟨v.proj, by rw [← ofVec_vec v, h0]; rfl⟩,
    fun h => by rintro ⟨x, rfl⟩; exact h rfl⟩

omit [TopologicalSpace B] in
/-- The vector of a point off the zero section is not zero. -/
theorem vec_ne_zero (v : NonzeroVectors B V) : vec (v : TotalSpace V (Trivial B V)) ≠ 0 :=
  (mem_nonzeroVectors_iff _).1 v.2

omit [TopologicalSpace B] in
/-- The bottom of the cone is the total space. -/
theorem cone_zero (v : NonzeroVectors B V) :
    (ThomSpace.cone (v, 0) : TrivialThom B V) =
      ThomSpace.ofTotalSpace (v : TotalSpace V (Trivial B V)) :=
  Quot.sound ⟨v, Or.inl ⟨rfl, rfl⟩⟩

omit [TopologicalSpace B] in
/-- The top of the cone is the cone point. -/
theorem cone_one (v : NonzeroVectors B V) :
    (ThomSpace.cone (v, 1) : TrivialThom B V) = ThomSpace.conePoint V (Trivial B V) :=
  Quot.sound ⟨v, Or.inr ⟨rfl, rfl⟩⟩

/-- The inclusion of the total space in the Thom space is continuous. -/
theorem continuous_ofTotalSpace :
    Continuous (ThomSpace.ofTotalSpace : TotalSpace V (Trivial B V) → TrivialThom B V) :=
  isQuotientMap_quot_mk.continuous.comp continuous_inl

/-- The map of the cylinder onto the cone is continuous. -/
theorem continuous_cone :
    Continuous (ThomSpace.cone : NonzeroVectors B V × I → TrivialThom B V) :=
  isQuotientMap_quot_mk.continuous.comp (continuous_inr.comp continuous_inl)

/-! ### Points of the cone -/

/-- The point of the cone over `(b, w)` at the height `1 - h`; the cone point if `w = 0`. -/
def coneOf (b : B) (w : V) (h : ℝ) : TrivialThom B V :=
  open Classical in
  if hw : w = 0 then ThomSpace.conePoint V (Trivial B V)
  else ThomSpace.cone
    (⟨ofVec b w, (mem_nonzeroVectors_iff _).2 hw⟩, Set.projIcc 0 1 zero_le_one (1 - h))

/-- The point of the cone is continuous where the vector is not zero. -/
theorem continuousOn_coneOf :
    ContinuousOn (fun p : B × V × ℝ => coneOf p.1 p.2.1 p.2.2) {p | p.2.1 ≠ 0} := by
  refine continuousOn_iff_continuous_domRestrict.2 ((continuous_cone.comp (?_ : Continuous
    fun p : {p : B × V × ℝ // p.2.1 ≠ 0} =>
      (((⟨ofVec p.1.1 p.1.2.1, (mem_nonzeroVectors_iff _).2 p.2⟩ : NonzeroVectors B V),
        Set.projIcc 0 1 zero_le_one (1 - p.1.2.2)) : NonzeroVectors B V × I))).congr
    fun p => ((by simp [Set.domRestrict, coneOf, (show p.1.2.1 ≠ 0 from p.2)] :
      {p : B × V × ℝ | p.2.1 ≠ 0}.domRestrict (fun p => coneOf p.1 p.2.1 p.2.2) p = _)).symm)
  exact ((continuous_ofVec.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _).prodMk
      (continuous_projIcc.comp (continuous_const.sub
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

omit [TopologicalSpace B] in
/-- The point of the cone at the height `0` is the vector. -/
theorem coneOf_one (b : B) {w : V} (hw : w ≠ 0) :
    coneOf b w 1 = ThomSpace.ofTotalSpace (ofVec b w) := by
  rw [coneOf, dif_neg hw, sub_self, Set.projIcc_left]
  exact cone_zero _

omit [TopologicalSpace B] in
/-- The point of the cone at the height `1` is the cone point. -/
theorem coneOf_zero (b : B) (w : V) : coneOf b w 0 = ThomSpace.conePoint V (Trivial B V) := by
  rcases eq_or_ne w 0 with hw | hw
  · rw [coneOf, dif_pos hw]
  · rw [coneOf, dif_neg hw, sub_zero, Set.projIcc_right]
    exact cone_one _

omit [TopologicalSpace B] in
/-- The point of the cone over a point off the zero section, at the complementary height. -/
theorem coneOf_vec (v : NonzeroVectors B V) (t : I) :
    coneOf (v : TotalSpace V (Trivial B V)).proj (vec (v : TotalSpace V (Trivial B V)))
      (1 - (t : ℝ)) = ThomSpace.cone (v, t) := by
  rw [coneOf, dif_neg (vec_ne_zero v), sub_sub_cancel, Set.projIcc_val]
  rfl

/-! ### To the smash product -/

/-- The class of `(b, x)` in `B₊ ∧ S^V`. -/
def smashMk (b : B) (x : OnePoint V) : PlusSmashSphere B V :=
  SmashProduct.mk (Sum.inr ()) ∞ (Sum.inl b) x

/-- The base point of `B₊ ∧ S^V`. -/
def smashBase : PlusSmashSphere B V := SmashProduct.base (Sum.inr ()) ∞

omit [TopologicalSpace B] [NormedAddCommGroup V] in
/-- The points over `∞` are the base point. -/
theorem smashMk_infty (b : B) : (smashMk b ∞ : PlusSmashSphere B V) = smashBase :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

/-- The class of a pair is continuous. -/
theorem continuous_smashMk :
    Continuous fun p : B × OnePoint V => (smashMk p.1 p.2 : PlusSmashSphere B V) :=
  isQuotientMap_quot_mk.continuous.comp
    ((continuous_inl.comp continuous_fst).prodMk continuous_snd)

variable [NormedSpace ℝ V]

/-- The image in `S^V` of the point of the cone over `w` at the height `t`. -/
def coneVal (w : V) (t : I) : OnePoint V :=
  if t = 1 then ∞ else ((1 - (t : ℝ))⁻¹ • w : V)

/-- The bottom of the cone goes to the vector. -/
theorem coneVal_zero (w : V) : coneVal w 0 = (w : OnePoint V) := by
  simp [coneVal, show (0 : I) ≠ 1 from zero_ne_one]

/-- The top of the cone goes to `∞`. -/
theorem coneVal_one (w : V) : coneVal w 1 = ∞ := by simp [coneVal]

/-- The map of the cone to `S^V` is continuous away from the zero section: near the top the
images leave every compact set. -/
theorem continuous_coneVal : Continuous fun p : NonzeroVectors B V × I =>
    coneVal (vec (p.1 : TotalSpace V (Trivial B V))) p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hw : Continuous fun q : NonzeroVectors B V × I =>
      vec (q.1 : TotalSpace V (Trivial B V)) :=
    continuous_vec.comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous fun q : NonzeroVectors B V × I => 1 - (q.2 : ℝ) := by fun_prop
  by_cases hp : p.2 = 1
  · rw [ContinuousAt,
      show coneVal (vec (p.1 : TotalSpace V (Trivial B V))) p.2 = ∞ by simp [coneVal, hp]]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
    obtain ⟨R, hR0, hR⟩ := hK.2.isBounded.exists_pos_norm_le
    have hev : ∀ᶠ q : NonzeroVectors B V × I in 𝓝 p,
        (1 - (q.2 : ℝ)) * R < ‖vec (q.1 : TotalSpace V (Trivial B V))‖ := by
      refine (isOpen_lt (ht.mul continuous_const) hw.norm).mem_nhds ?_
      show (1 - (p.2 : ℝ)) * R < ‖vec (p.1 : TotalSpace V (Trivial B V))‖
      rw [hp]
      simpa using vec_ne_zero p.1
    filter_upwards [hev] with q hq
    by_cases hq1 : q.2 = 1
    · exact Or.inr (by simp [coneVal, hq1])
    · refine Or.inl ⟨(1 - (q.2 : ℝ))⁻¹ • vec (q.1 : TotalSpace V (Trivial B V)), fun hmem => ?_,
        by simp [coneVal, hq1]⟩
      have hpos : (0 : ℝ) < 1 - (q.2 : ℝ) :=
        sub_pos.2 (lt_of_le_of_ne q.2.2.2 fun h => hq1 (Subtype.ext h))
      have h := hR _ hmem
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos] at h
      exact h.not_gt hq
  · have hne : ∀ᶠ q : NonzeroVectors B V × I in 𝓝 p, q.2 ≠ 1 :=
      continuous_snd.continuousAt.eventually_ne hp
    refine ContinuousAt.congr ?_ (hne.mono fun q hq => (by simp [coneVal, hq] :
      (((1 - (q.2 : ℝ))⁻¹ • vec (q.1 : TotalSpace V (Trivial B V)) : V) : OnePoint V) =
        coneVal (vec (q.1 : TotalSpace V (Trivial B V))) q.2))
    refine OnePoint.continuous_coe.continuousAt.comp ((ht.continuousAt.inv₀ ?_).smul
      hw.continuousAt)
    exact sub_ne_zero.2 fun h => hp (Subtype.ext h.symm)

variable (B V) in
/-- The map from the Thom space of `B × V` to `B₊ ∧ S^V`: the point of the cone over `(b, v)` at
the height `t` goes to `b ∧ (1 - t)⁻¹ v`, the cone point to the base point. -/
def toSmash : C(TrivialThom B V, PlusSmashSphere B V) where
  toFun := Quot.lift
    (Sum.elim (fun v => smashMk v.proj ((vec v : V) : OnePoint V))
      (Sum.elim (fun p => smashMk (p.1 : TotalSpace V (Trivial B V)).proj
        (coneVal (vec (p.1 : TotalSpace V (Trivial B V))) p.2)) fun _ => smashBase))
    fun _ _ h => by
      obtain ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · exact congrArg (smashMk _) (coneVal_zero _)
      · exact (congrArg (smashMk _) (coneVal_one _)).trans (smashMk_infty _)
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2
    ((continuous_smashMk.comp (continuous_proj.prodMk
      (OnePoint.continuous_coe.comp continuous_vec))).sumElim
      ((continuous_smashMk.comp ((continuous_proj.comp (continuous_subtype_val.comp
        continuous_fst)).prodMk continuous_coneVal)).sumElim continuous_const))

/-- A vector goes to its class. -/
theorem toSmash_ofTotalSpace (v : TotalSpace V (Trivial B V)) :
    toSmash B V (ThomSpace.ofTotalSpace v) = smashMk v.proj ((vec v : V) : OnePoint V) := rfl

/-- A point of the cone goes to the class of the rescaled vector, or to the base point. -/
theorem toSmash_cone (p : NonzeroVectors B V × I) :
    toSmash B V (ThomSpace.cone p) = smashMk (p.1 : TotalSpace V (Trivial B V)).proj
      (coneVal (vec (p.1 : TotalSpace V (Trivial B V))) p.2) := rfl

/-! ### Rescaling -/

/-- The factor by which a pair of norm `m` is divided at the time `s`. -/
def divisor (m : ℝ) (s : I) : ℝ := (1 - (s : ℝ)) + (s : ℝ) * m

/-- The factor is positive for a positive norm. -/
theorem divisor_pos {m : ℝ} (hm : 0 < m) (s : I) : 0 < divisor m s := by
  rcases (s.2.1 : (0 : ℝ) ≤ s).eq_or_lt with h | h
  · rw [divisor, ← h]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 s.2.2) (mul_pos h hm)

/-- The rescaled point of the cone over `(b, w)` at the height `1 - h`: the pair `(w, h)` divided
by `(1 - s) + s max(h, ‖w‖)`. -/
def rescaleCone (b : B) (w : V) (h : ℝ) (s : I) : TrivialThom B V :=
  coneOf b ((divisor (max h ‖w‖) s)⁻¹ • w) ((divisor (max h ‖w‖) s)⁻¹ * h)

/-- The rescaling of the points of the cone is continuous where the vector is not zero. -/
theorem continuousOn_rescaleCone :
    ContinuousOn (fun p : (B × V × ℝ) × I => rescaleCone p.1.1 p.1.2.1 p.1.2.2 p.2)
      {p | p.1.2.1 ≠ 0} := by
  have hd : ContinuousOn (fun p : (B × V × ℝ) × I => (divisor (max p.1.2.2 ‖p.1.2.1‖) p.2)⁻¹)
      {p | p.1.2.1 ≠ 0} := by
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by unfold divisor; fun_prop)) fun p hp => ?_
    exact (divisor_pos (lt_max_of_lt_right (norm_pos_iff.2 hp)) _).ne'
  refine continuousOn_coneOf.comp (f := fun p : (B × V × ℝ) × I =>
    ((p.1.1, (divisor (max p.1.2.2 ‖p.1.2.1‖) p.2)⁻¹ • p.1.2.1,
      (divisor (max p.1.2.2 ‖p.1.2.1‖) p.2)⁻¹ * p.1.2.2) : B × V × ℝ))
    ((continuous_fst.comp continuous_fst).continuousOn.prodMk
      ((hd.smul (by fun_prop)).prodMk (hd.mul (by fun_prop)))) fun p hp => ?_
  exact smul_ne_zero (inv_ne_zero (divisor_pos (lt_max_of_lt_right (norm_pos_iff.2 hp)) _).ne') hp

/-- The rescaling of a vector: it stays while its norm is at most `1`. -/
def rescaleVec (v : TotalSpace V (Trivial B V)) (s : I) : TrivialThom B V :=
  if ‖vec v‖ ≤ 1 then ThomSpace.ofTotalSpace v else rescaleCone v.proj (vec v) 1 s

omit [TopologicalSpace B] in
/-- The rescaling of the bottom of the cone is the rescaling of the vector. -/
theorem rescaleCone_one {v : TotalSpace V (Trivial B V)} (hv : vec v ≠ 0) (s : I) :
    rescaleCone v.proj (vec v) 1 s = rescaleVec v s := by
  unfold rescaleVec
  split_ifs with h
  · rw [rescaleCone, max_eq_left h, show divisor 1 s = 1 by simp [divisor], inv_one, one_smul,
      one_mul, coneOf_one _ hv, ofVec_vec]
  · rfl

/-- The rescaling of a vector is continuous. -/
theorem continuous_rescaleVec :
    Continuous fun p : TotalSpace V (Trivial B V) × I => rescaleVec p.1 p.2 := by
  refine continuous_if_le (continuous_vec.comp continuous_fst).norm continuous_const
    (continuous_ofTotalSpace.comp continuous_fst).continuousOn ?_ fun p hp => ?_
  · refine continuousOn_rescaleCone.comp
      (f := fun p : TotalSpace V (Trivial B V) × I => ((p.1.proj, vec p.1, (1 : ℝ)), p.2))
      ((((continuous_proj.comp continuous_fst).prodMk ((continuous_vec.comp continuous_fst).prodMk
        continuous_const)).prodMk continuous_snd).continuousOn) fun p hp h0 => ?_
    have h0' : vec p.1 = 0 := h0
    have hp' : (1 : ℝ) ≤ ‖vec p.1‖ := hp
    rw [h0', norm_zero] at hp'
    exact absurd hp' (by norm_num)
  · have hp' : ‖vec p.1‖ = 1 := hp
    rw [rescaleCone_one (norm_ne_zero_iff.1 (by rw [hp']; exact one_ne_zero)), rescaleVec,
      if_pos hp'.le]

/-- The rescaling on the disjoint union of the vectors, the cylinder and the point. -/
def rescaleRep (s : I) :
    TotalSpace V (Trivial B V) ⊕ NonzeroVectors B V × I ⊕ Unit → TrivialThom B V :=
  Sum.elim (fun v => rescaleVec v s)
    (Sum.elim (fun p => rescaleCone (p.1 : TotalSpace V (Trivial B V)).proj
      (vec (p.1 : TotalSpace V (Trivial B V))) (1 - (p.2 : ℝ)) s)
      fun _ => ThomSpace.conePoint V (Trivial B V))

omit [TopologicalSpace B] in
/-- The rescaling respects the gluing. -/
theorem rescaleRep_eq (s : I) (a b : TotalSpace V (Trivial B V) ⊕ NonzeroVectors B V × I ⊕ Unit)
    (h : ThomSpace.Rel V (Trivial B V) a b) : rescaleRep s a = rescaleRep s b := by
  obtain ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · simpa [rescaleRep] using rescaleCone_one (vec_ne_zero v) s
  · simp [rescaleRep, rescaleCone, coneOf_zero]

variable (B V) in
/-- The rescaling of the Thom space, as a map of the product with the interval. -/
def rescale : C(TrivialThom B V × I, TrivialThom B V) where
  toFun p := Quot.lift (rescaleRep p.2) (rescaleRep_eq p.2) p.1
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_left <| by
    have h1 : Continuous fun p : TotalSpace V (Trivial B V) × I => rescaleVec p.1 p.2 :=
      continuous_rescaleVec
    have h2 : Continuous fun p : (NonzeroVectors B V × I) × I =>
        rescaleCone (p.1.1 : TotalSpace V (Trivial B V)).proj
          (vec (p.1.1 : TotalSpace V (Trivial B V))) (1 - (p.1.2 : ℝ)) p.2 :=
      continuousOn_rescaleCone.comp_continuous
        (f := fun p : (NonzeroVectors B V × I) × I =>
          (((p.1.1 : TotalSpace V (Trivial B V)).proj, vec (p.1.1 : TotalSpace V (Trivial B V)),
            1 - (p.1.2 : ℝ)), p.2))
        (((continuous_proj.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst))).prodMk
          ((continuous_vec.comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_fst))).prodMk (by fun_prop))).prodMk continuous_snd)
        fun p => vec_ne_zero p.1.1
    have h3 : Continuous fun p : ((NonzeroVectors B V × I) ⊕ Unit) × I =>
        rescaleRep p.2 (Sum.inr p.1) := by
      refine Continuous.congr ((h2.sumElim (continuous_const
        (y := ThomSpace.conePoint V (Trivial B V)))).comp
          Homeomorph.sumProdDistrib.continuous) fun p => ?_
      obtain ⟨q | q, s⟩ := p <;> rfl
    refine Continuous.congr ((h1.sumElim h3).comp Homeomorph.sumProdDistrib.continuous) fun p => ?_
    obtain ⟨v | q, s⟩ := p <;> rfl

/-- Nothing moves at the time `0`. -/
theorem rescale_zero (x : TrivialThom B V) : rescale B V (x, 0) = x := by
  induction x using Quot.ind with
  | mk a =>
    rcases a with v | p | u
    · by_cases h : ‖vec v‖ ≤ 1
      · exact if_pos h
      · have hv : vec v ≠ 0 := fun h0 => h (by rw [h0, norm_zero]; exact zero_le_one)
        change rescaleVec v 0 = ThomSpace.ofTotalSpace v
        rw [rescaleVec, if_neg h, rescaleCone]
        simp [divisor, coneOf_one _ hv, ofVec_vec]
    · change rescaleCone _ _ _ 0 = ThomSpace.cone p
      rw [rescaleCone]
      simp [divisor, coneOf_vec]
    · rfl

/-! ### From the smash product -/

/-- The map back on `B × S^V`: a vector is rescaled to the pair of norm `1`. -/
def fromPair (p : B × OnePoint V) : TrivialThom B V :=
  OnePoint.rec (ThomSpace.conePoint V (Trivial B V))
    (fun w => rescaleVec (ofVec p.1 w) 1) p.2

omit [TopologicalSpace B] in
/-- A pair over `∞` goes to the cone point. -/
theorem fromPair_infty (b : B) :
    fromPair (b, (∞ : OnePoint V)) = ThomSpace.conePoint V (Trivial B V) := rfl

variable [FiniteDimensional ℝ V]

/-- The map back on `B × S^V` is continuous: over a neighbourhood of a point of the base the long
vectors go near the cone point, as the unit sphere is compact. -/
theorem continuous_fromPair : Continuous (fromPair : B × OnePoint V → TrivialThom B V) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  refine continuous_iff_continuousAt.2 fun ⟨b, x⟩ => ?_
  induction x using OnePoint.rec with
  | coe w =>
    refine (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (g := fromPair) (x := (b, w)) |>.1 ?_
    exact (continuous_rescaleVec.comp
      (continuous_ofVec.prodMk (continuous_const (y := (1 : I))))).continuousAt
  | infty =>
    rw [ContinuousAt, tendsto_nhds]
    intro U hUo hU
    have hN : IsOpen ({p : B × V × ℝ | p.2.1 ≠ 0} ∩
        (fun p : B × V × ℝ => coneOf p.1 p.2.1 p.2.2) ⁻¹' U) :=
      continuousOn_coneOf.isOpen_inter_preimage
        (isOpen_ne.preimage (continuous_fst.comp continuous_snd)) hUo
    obtain ⟨W, A, hW, hAo, hbW, hSA, hWA⟩ := generalized_tube_lemma
      (isCompact_singleton (x := b)) ((isCompact_sphere (0 : V) 1).prod
        (isCompact_singleton (x := (0 : ℝ)))) hN fun p hp => by
        obtain ⟨-, hp1, hp2⟩ := hp
        have hp2' : p.2.2 = 0 := hp2
        exact ⟨ne_zero_of_mem_unit_sphere ⟨p.2.1, hp1⟩, by
          show coneOf p.1 p.2.1 p.2.2 ∈ U
          rw [hp2', coneOf_zero]
          exact hU⟩
    obtain ⟨A₁, A₂, -, hA₂, hS, h0, hA⟩ := generalized_tube_lemma
      (isCompact_sphere (0 : V) 1) (isCompact_singleton (x := (0 : ℝ)))
      hAo hSA
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hA₂ 0 (h0 rfl)
    filter_upwards [prod_mem_nhds (hW.mem_nhds (hbW rfl))
      ((OnePoint.hasBasis_nhds_infty (X := V)).mem_of_mem
        ⟨Metric.isClosed_closedBall (x := 0) (ε := max 1 δ⁻¹), isCompact_closedBall 0 _⟩)]
      with q hq
    obtain ⟨b', x⟩ := q
    obtain ⟨hb', ⟨w, hw, rfl⟩ | rfl⟩ := hq
    · have hw' : max 1 δ⁻¹ < ‖w‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
      obtain ⟨h1, h2⟩ := max_lt_iff.1 hw'
      have hw0 : (0 : ℝ) < ‖w‖ := one_pos.trans h1
      have hd : divisor (max 1 ‖w‖) 1 = ‖w‖ := by simp [divisor, max_eq_right h1.le]
      have hmem : ((‖w‖⁻¹ • w, ‖w‖⁻¹ * 1) : V × ℝ) ∈ A₁ ×ˢ A₂ := by
        refine ⟨hS ?_, hball ?_⟩
        · simp [norm_smul, hw0.ne']
        · simpa [Metric.mem_ball, abs_of_pos hw0] using (inv_lt_comm₀ hδ hw0).1 h2
      change rescaleVec (ofVec b' w) 1 ∈ U
      rw [rescaleVec, if_neg (by simpa [vec, ofVec] using h1), rescaleCone]
      change coneOf b' ((divisor (max 1 ‖w‖) 1)⁻¹ • w) ((divisor (max 1 ‖w‖) 1)⁻¹ * 1) ∈ U
      rw [hd]
      exact (hWA (Set.mk_mem_prod hb' (hA hmem))).2
    · exact hU

variable (B V) in
/-- The map from `B₊ ∧ S^V` to the Thom space of `B × V`. -/
def fromSmash : C(PlusSmashSphere B V, TrivialThom B V) where
  toFun := Quot.lift
    (fun p : (B ⊕ Unit) × OnePoint V => Sum.elim (fun b => fromPair (b, p.2))
      (fun _ => ThomSpace.conePoint V (Trivial B V)) p.1)
    fun p q h => by
      have key : ∀ r : (B ⊕ Unit) × OnePoint V, (r.1 = Sum.inr () ∨ r.2 = ∞) →
          Sum.elim (fun b => fromPair (b, r.2))
            (fun _ => ThomSpace.conePoint V (Trivial B V)) r.1 =
            ThomSpace.conePoint V (Trivial B V) := by
        rintro ⟨b | b, x⟩ (h | h) <;> simp_all [fromPair_infty]
      exact (key p h.1).trans (key q h.2).symm
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2 <| by
    refine Continuous.congr ((continuous_fromPair.sumElim (continuous_const
      (y := ThomSpace.conePoint V (Trivial B V)))).comp
        Homeomorph.sumProdDistrib.continuous) fun p => ?_
    obtain ⟨b | b, x⟩ := p <;> rfl

/-- The map back is a right inverse. -/
theorem toSmash_fromSmash (x : PlusSmashSphere B V) : toSmash B V (fromSmash B V x) = x := by
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨b | ⟨⟩, x⟩ := p
    · induction x using OnePoint.rec with
      | infty => exact (smashMk_infty b).symm
      | coe w =>
        change toSmash B V (rescaleVec (ofVec b w) 1) = smashMk b (w : OnePoint V)
        by_cases h : ‖w‖ ≤ 1
        · rw [rescaleVec, if_pos (by simpa [vec, ofVec] using h), toSmash_ofTotalSpace]
          rfl
        · have h1 : 1 < ‖w‖ := not_le.1 h
          have hw0 : (0 : ℝ) < ‖w‖ := one_pos.trans h1
          have hd : divisor (max 1 ‖w‖) 1 = ‖w‖ := by simp [divisor, max_eq_right h1.le]
          have hne : ‖w‖⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero hw0.ne') (norm_pos_iff.1 hw0)
          have hlt : ‖w‖⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.2 hw0, inv_lt_one_of_one_lt₀ h1⟩
          rw [rescaleVec, if_neg (by simpa [vec, ofVec] using h), rescaleCone]
          change toSmash B V (coneOf b ((divisor (max 1 ‖w‖) 1)⁻¹ • w)
            ((divisor (max 1 ‖w‖) 1)⁻¹ * 1)) = _
          rw [hd, mul_one, coneOf, dif_neg hne, toSmash_cone]
          have hI : 1 - ‖w‖⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by linarith [hlt.2], by linarith [hlt.1]⟩
          rw [Set.projIcc_of_mem zero_le_one hI]
          have hne1 : (⟨1 - ‖w‖⁻¹, hI⟩ : I) ≠ 1 := fun h' => by
            have h'' : 1 - ‖w‖⁻¹ = (1 : ℝ) := congrArg Subtype.val h'
            linarith [hlt.1]
          simp only [coneVal, hne1, if_false, sub_sub_cancel, inv_inv, vec, ofVec, smul_smul]
          rw [mul_inv_cancel₀ hw0.ne', one_smul]
    · exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

/-- The other composite is the rescaling at the time `1`. -/
theorem fromSmash_toSmash (x : TrivialThom B V) :
    fromSmash B V (toSmash B V x) = rescale B V (x, 1) := by
  induction x using Quot.ind with
  | mk a =>
    rcases a with v | p | u
    · change rescaleVec (ofVec v.proj (vec v)) 1 = rescaleVec v 1
      rw [ofVec_vec]
    · obtain ⟨v, t⟩ := p
      set b := (v : TotalSpace V (Trivial B V)).proj
      change fromPair (b, coneVal (vec (v : TotalSpace V (Trivial B V))) t) =
        rescaleCone b (vec (v : TotalSpace V (Trivial B V))) (1 - (t : ℝ)) 1
      by_cases ht : t = 1
      · subst ht
        rw [coneVal_one, rescaleCone]
        simp [coneOf_zero, fromPair_infty]
      · have hh : (0 : ℝ) < 1 - (t : ℝ) :=
          sub_pos.2 (lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h))
        set h : ℝ := 1 - (t : ℝ) with hh'
        set w := vec (v : TotalSpace V (Trivial B V)) with hw
        rw [coneVal, if_neg ht]
        change rescaleVec (ofVec b (h⁻¹ • w)) 1 = _
        rw [← rescaleCone_one (v := ofVec b (h⁻¹ • w))
          (show h⁻¹ • w ≠ 0 from smul_ne_zero (inv_ne_zero hh.ne') (vec_ne_zero v)),
          rescaleCone, rescaleCone]
        change coneOf b ((divisor (max 1 ‖h⁻¹ • w‖) 1)⁻¹ • h⁻¹ • w)
          ((divisor (max 1 ‖h⁻¹ • w‖) 1)⁻¹ * 1) = _
        have hd : divisor (max 1 ‖h⁻¹ • w‖) 1 = h⁻¹ * divisor (max h ‖w‖) 1 := by
          simp [divisor, norm_smul, abs_of_pos hh, mul_max_of_nonneg _ _ (inv_nonneg.2 hh.le),
            hh.ne']
        rw [hd, mul_inv, inv_inv, smul_smul, mul_right_comm, mul_inv_cancel₀ hh.ne', one_mul]
        congr 1
        ring
    · rfl

variable (B V) in
/-- The rescaling is a homotopy, stationary at the cone point, from the identity to the composite
through `B₊ ∧ S^V`. -/
def rescaleHomotopy : ContinuousMap.HomotopyRel (ContinuousMap.id (TrivialThom B V))
    ((fromSmash B V).comp (toSmash B V)) {ThomSpace.conePoint V (Trivial B V)} where
  toFun p := rescale B V (p.2, p.1)
  continuous_toFun := (rescale B V).continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left x := rescale_zero x
  map_one_left x := (fromSmash_toSmash x).symm
  prop' s x hx := by
    rw [Set.mem_singleton_iff.1 hx]
    rfl

variable (B V) in
/-- **The Thom space of a trivial bundle.**  For a finite-dimensional real normed space `V` and
any space `B` the Thom space of `B × V` is homotopy equivalent, relative to the base point, to
`B₊ ∧ S^V`: there are based maps both ways, a vector `v` over `b` going to `b ∧ v`, one composite
is the identity and the other is homotopic to it relative to the base point. -/
theorem exists_pointed_homotopy_inverse_smash :
    ∃ (f : C((thomSpace V (Trivial B V)).right, PlusSmashSphere B V))
      (g : C(PlusSmashSphere B V, (thomSpace V (Trivial B V)).right)),
      (∀ x, f ((thomSpace V (Trivial B V)).hom x) =
          SmashProduct.base (Sum.inr () : B ⊕ Unit) (∞ : OnePoint V)) ∧
        (∀ x, g (SmashProduct.base (Sum.inr () : B ⊕ Unit) (∞ : OnePoint V)) =
          (thomSpace V (Trivial B V)).hom x) ∧
        (∀ v : TotalSpace V (Trivial B V), f (ThomSpace.ofTotalSpace v) =
          SmashProduct.mk (Sum.inr () : B ⊕ Unit) ∞ (Sum.inl v.proj)
            ((v.2 : V) : OnePoint V)) ∧
        f.comp g = ContinuousMap.id _ ∧
        (g.comp f).HomotopicRel (ContinuousMap.id _)
          (Set.range (thomSpace V (Trivial B V)).hom) := by
  refine ⟨toSmash B V, fromSmash B V, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    ContinuousMap.ext toSmash_fromSmash, ⟨(rescaleHomotopy B V).symm.toHomotopy, ?_⟩⟩
  rintro s _ ⟨y, rfl⟩
  exact (rescaleHomotopy B V).symm.eq_fst s rfl

end FoundationalLemmas.Thom
