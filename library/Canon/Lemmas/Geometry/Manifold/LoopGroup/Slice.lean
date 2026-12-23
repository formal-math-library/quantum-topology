/-
Slices of the based gauge group on Sobolev connections.
-/
import Canon.Lemmas.Analysis.CompactPerturbation
import Canon.Lemmas.Analysis.SobolevCircle.ValuedConst
import Canon.Lemmas.Geometry.Manifold.LoopGroup.SliceDirections
import Canon.Lemmas.SU2Rep.SliceMap

/-!
# Slices

Let `G` be a compact group of unitary elements with Lie algebra `𝔤`.  Near every connection `a₀` of
class `H^(s-1)` with values in `𝔤` each connection is, in exactly one way, the transform by
`exp v`, with `v` small and zero at zero, of a member `a₀ + Ψ X` of a linear family, both `v` and
`X` depending smoothly on the connection, and its transport is then
`exp (step t • X) * h(t) * exp (-v(t))`, where `h` is that of `a₀`.

## Main definitions

* `LoopGauge.gaugeChart`: the map `(v, X) ↦ (transform, value of v at zero)`.

## Main results

* `LoopGauge.exists_slice`: the slices.
-/

open Filter Function Topology NormedSpace SobolevCircle Set
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ} {𝔤 : Submodule ℝ A}

variable (T) in
/-- The transform of `a₀ + Ψ X` by `exp v`, projected to `𝔤`, and the value of `v` at zero. -/
def gaugeChart (hs : 1 / 2 < s) (a₀ : Vec 𝔤 (s - 1)) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s)
    (p : Vec 𝔤 s × 𝔤) : Vec 𝔤 (s - 1) × 𝔤 :=
  (Vec.map (WittenVolume.proj 𝔤) (act T hs (expVec T hs (Vec.map 𝔤.subtypeL p.1))
      (Vec.map 𝔤.subtypeL (a₀ + Vec.incl (sub_le_self s zero_le_one) (Ψ p.2)))),
    Vec.vals hs p.1 (0 : AddCircle T))

/-- The chart is smooth. -/
theorem contDiff_gaugeChart (hs : 1 / 2 < s) (a₀ : Vec 𝔤 (s - 1)) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) :
    ContDiff ℝ ∞ (gaugeChart T hs a₀ Ψ) := by
  have h₁ : ContDiff ℝ ∞ fun p : Vec 𝔤 s × 𝔤 => expVec T hs (Vec.map 𝔤.subtypeL p.1) :=
    (contDiff_expVec (T := T) hs).comp ((Vec.map 𝔤.subtypeL).contDiff.comp contDiff_fst)
  have h₂ : ContDiff ℝ ∞ fun p : Vec 𝔤 s × 𝔤 =>
      Vec.map 𝔤.subtypeL (a₀ + Vec.incl (sub_le_self s zero_le_one) (Ψ p.2)) :=
    (Vec.map 𝔤.subtypeL).contDiff.comp (contDiff_const.add
      ((Vec.incl (sub_le_self s zero_le_one)).contDiff.comp (Ψ.contDiff.comp contDiff_snd)))
  exact ((Vec.map (WittenVolume.proj 𝔤)).contDiff.comp
      ((contDiff_act (T := T) hs).comp (h₁.prodMk h₂))).prodMk
    (((ContinuousMap.evalCLM ℝ (0 : AddCircle T)).comp (Vec.vals hs)).contDiff.comp contDiff_fst)

/-- The derivative of the chart at zero along a direction. -/
theorem fderiv_gaugeChart (hs : 1 / 2 < s) (a₀ : Vec 𝔤 (s - 1)) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s)
    (v : Vec 𝔤 s) (X : 𝔤) : fderiv ℝ (gaugeChart T hs a₀ Ψ) 0 (v, X) =
      (Vec.map (WittenVolume.proj 𝔤)
          (infAct T hs (Vec.map 𝔤.subtypeL a₀) (Vec.map 𝔤.subtypeL v) +
            Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) (Ψ X))),
        Vec.vals hs v (0 : AddCircle T)) := by
  set D := fderiv ℝ (gaugeChart T hs a₀ Ψ) 0
  have hD : HasFDerivAt (gaugeChart T hs a₀ Ψ) D 0 :=
    ((contDiff_gaugeChart hs a₀ Ψ).differentiable (by simp) 0).hasFDerivAt
  have hline : ∀ q : Vec 𝔤 s × 𝔤,
      HasDerivAt (fun δ : ℝ => gaugeChart T hs a₀ Ψ (δ • q)) (D q) 0 := fun q =>
    hD.comp_hasDerivAt_of_eq 0 (((hasDerivAt_id (0 : ℝ)).smul_const q).congr_deriv (one_smul _ q))
      (zero_smul ℝ q).symm
  have h₁ : HasDerivAt (fun δ : ℝ => gaugeChart T hs a₀ Ψ (δ • (v, (0 : 𝔤))))
      (Vec.map (WittenVolume.proj 𝔤) (infAct T hs (Vec.map 𝔤.subtypeL a₀) (Vec.map 𝔤.subtypeL v)),
        Vec.vals hs v (0 : AddCircle T)) 0 := by
    refine (((Vec.map (WittenVolume.proj 𝔤)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_act_expVec (T := T) hs (Vec.map 𝔤.subtypeL a₀) (Vec.map 𝔤.subtypeL v))).prodMk
      ((hasDerivAt_id (0 : ℝ)).smul_const (Vec.vals hs v (0 : AddCircle T)) |>.congr_deriv
        (one_smul _ _))).congr_of_eventuallyEq (Eventually.of_forall fun δ => ?_)
    simp [gaugeChart]
  have h₂ : HasDerivAt (fun δ : ℝ => gaugeChart T hs a₀ Ψ (δ • ((0 : Vec 𝔤 s), X)))
      (Vec.map (WittenVolume.proj 𝔤)
        (Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) (Ψ X))), 0) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).smul_const (Vec.map (WittenVolume.proj 𝔤)
      (Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) (Ψ X))))).congr_deriv
        (one_smul _ _)).const_add (Vec.map (WittenVolume.proj 𝔤) (Vec.map 𝔤.subtypeL a₀)) |>.prodMk
      (hasDerivAt_const (0 : ℝ) (0 : 𝔤))).congr_of_eventuallyEq (Eventually.of_forall fun δ => ?_)
    simp [gaugeChart, act_one, map_add, map_smul]
  rw [show ((v, X) : Vec 𝔤 s × 𝔤) = (v, 0) + (0, X) by simp, map_add, (hline _).unique h₁,
    (hline _).unique h₂, Prod.mk_add_mk, add_zero, ← map_add]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}

/-- Transforms by loops in the group keep the values in the Lie algebra. -/
theorem map_subtype_proj_act (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) {hs : 1 / 2 < s} {u : Vec A s}
    (hur : ∀ x : AddCircle T, Vec.vals hs u x ∈ Set.range ι) (b : Vec 𝔤 (s - 1)) :
    Vec.map 𝔤.subtypeL (Vec.map (WittenVolume.proj 𝔤) (act T hs u (Vec.map 𝔤.subtypeL b))) =
      act T hs u (Vec.map 𝔤.subtypeL b) := by
  set P : A →L[ℝ] A := 𝔤.subtypeL.comp (WittenVolume.proj 𝔤)
  have hP : ∀ X, P (P X) = P X := fun X =>
    congrArg Subtype.val (WittenVolume.proj_apply 𝔤 (WittenVolume.proj 𝔤 X))
  have hker : ∀ X, (ContinuousLinearMap.id ℝ A - P) X = 0 ↔
      X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) := fun X => by
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, ← h𝔤]
    refine ⟨fun h => h ▸ Subtype.prop _, fun h => ?_⟩
    exact (congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨X, h⟩)).symm
  have h0 : Vec.map (ContinuousLinearMap.id ℝ A - P) (Vec.map 𝔤.subtypeL b) = 0 := by
    rw [Vec.map_map, show (ContinuousLinearMap.id ℝ A - P).comp 𝔤.subtypeL = 0 by
      ext X; simp [P, WittenVolume.proj_apply]]
    exact funext fun j => by simp [Vec.map_apply]
  have h := map_act_eq_zero hι hinj hu (Q := ContinuousLinearMap.id ℝ A - P)
    (fun X => by simp [hP]) hker hur h0
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  have hsum := congrFun (Vec.eq_of_forall_incl
    (F := fun y : Vec A (s - 1) => Vec.map (ContinuousLinearMap.id ℝ A - P) y + Vec.map P y)
    (G := fun y => y) ((Vec.map _).continuous.add (Vec.map _).continuous) continuous_id hts
    fun y => by
      rw [← Vec.incl_map, ← Vec.incl_map, ← map_add]
      exact congrArg _ (Vec.ext_vals (T := T) hs fun x => by simp))
    (act T hs u (Vec.map 𝔤.subtypeL b))
  simp only [h, zero_add] at hsum
  rw [Vec.map_map]
  exact hsum

omit [TopologicalSpace G] [CompactSpace G] in
/-- Exponentials of functions with values in the Lie algebra take their values in the group. -/
theorem expVec_subtype_mem_range
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (hs : 1 / 2 < s) (v : Vec 𝔤 s)
    (x : AddCircle T) : Vec.vals hs (expVec T hs (Vec.map 𝔤.subtypeL v)) x ∈ Set.range ι := by
  obtain ⟨g, hg⟩ := (h𝔤 _).1 (Vec.vals (T := T) hs v x).2 1
  exact ⟨g, by rw [hg, one_smul, vals_expVec, Vec.vals_map]; rfl⟩

omit [TopologicalSpace G] [CompactSpace G] in
/-- The chart has bijective derivative at zero. -/
theorem bijective_fderiv_gaugeChart (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (hs : 1 / 2 < s)
    (a₀ : Vec 𝔤 (s - 1)) (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s)
    (hΨ : ∀ (v : Vec 𝔤 s) (X : 𝔤), Vec.vals hs v (0 : AddCircle T) = 0 →
      infAct T hs (Vec.map 𝔤.subtypeL a₀) (Vec.map 𝔤.subtypeL v) +
        Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) (Ψ X)) = 0 → v = 0 ∧ X = 0) :
    Bijective (fderiv ℝ (gaugeChart T hs a₀ Ψ) 0) := by
  have h1 := abs_sub_one_le hs
  set B : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 := (ContinuousLinearMap.compL ℝ 𝔤 A 𝔤 (WittenVolume.proj 𝔤)).comp
    ((mulMap A - (mulMap A).flip).bilinearComp 𝔤.subtypeL 𝔤.subtypeL) with hB
  have hBv : ∀ Y Z : 𝔤, (B Y Z : A) = (Y : A) * Z - Z * Y := fun Y Z => by
    exact congrArg Subtype.val
      (WittenVolume.proj_apply 𝔤 ⟨_, commutator_mem hu h𝔤 Y.2 Z.2⟩)
  have hbr : ∀ v : Vec 𝔤 s, Vec.map 𝔤.subtypeL (Vec.bilin B hs h1 v a₀ - Vec.deriv T v) =
      infAct T hs (Vec.map 𝔤.subtypeL a₀) (Vec.map 𝔤.subtypeL v) := fun v => by
    rw [map_sub, ← Vec.deriv_map, infAct_apply, sub_left_inj]
    have hts : s - 1 ≤ s := sub_le_self s zero_le_one
    refine congrFun (Vec.eq_of_forall_incl
      (F := fun a : Vec 𝔤 (s - 1) => Vec.map 𝔤.subtypeL (Vec.bilin B hs h1 v a))
      (G := fun a => Vec.bilin (mulMap A).flip hs h1 (Vec.map (starMap A) (Vec.map 𝔤.subtypeL v))
          (Vec.map 𝔤.subtypeL a) +
        Vec.bilin (mulMap A) hs h1 (Vec.map 𝔤.subtypeL v) (Vec.map 𝔤.subtypeL a))
      ((Vec.map _).continuous.comp (Vec.bilin B hs h1 v).continuous)
      (((Vec.bilin _ hs h1 _).continuous.comp (Vec.map _).continuous).add
        ((Vec.bilin _ hs h1 _).continuous.comp (Vec.map _).continuous)) hts fun a => ?_) a₀
    rw [← Vec.incl_bilin B hs h1 (abs_self_le hs) hts, ← Vec.incl_map, ← Vec.incl_map,
      ← Vec.incl_bilin _ hs h1 (abs_self_le hs) hts, ← Vec.incl_bilin _ hs h1 (abs_self_le hs) hts,
      ← map_add]
    refine congrArg _ (Vec.ext_vals (T := T) hs fun x => ?_)
    simp [hBv, star_eq_neg_of_mem hu h𝔤 (Vec.vals (T := T) hs v x).2, sub_eq_neg_add]
  obtain ⟨J₀, hJ₀⟩ := Vec.exists_derivEquiv (V := 𝔤) (T := T) hs
  let J : (Vec 𝔤 s × 𝔤) ≃L[ℝ] (Vec 𝔤 (s - 1) × 𝔤) := J₀.trans
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ 𝔤))
  obtain ⟨r, hr, hr1, hrs⟩ : ∃ r, 1 / 2 < r ∧ |s - 1| ≤ r ∧ r < s := by
    have hlt : max (1 / 2) |s - 1| < s := max_lt hs (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact ⟨(max (1 / 2) |s - 1| + s) / 2, by linarith [le_max_left (1 / 2) |s - 1|],
      by linarith [le_max_right (1 / 2) |s - 1|], by linarith⟩
  let p₁ : (Vec 𝔤 s × 𝔤) →L[ℝ] Vec 𝔤 s := ContinuousLinearMap.fst ℝ (Vec 𝔤 s) 𝔤
  let p₂ : (Vec 𝔤 s × 𝔤) →L[ℝ] 𝔤 := ContinuousLinearMap.snd ℝ (Vec 𝔤 s) 𝔤
  let K₁ : Vec 𝔤 r →L[ℝ] (Vec 𝔤 (s - 1) × 𝔤) :=
    (ContinuousLinearMap.inl ℝ (Vec 𝔤 (s - 1)) 𝔤).comp ((Vec.bilin B hr hr1).flip a₀)
  let K₂ : 𝔤 →L[ℝ] (Vec 𝔤 (s - 1) × 𝔤) := (ContinuousLinearMap.inl ℝ (Vec 𝔤 (s - 1)) 𝔤).comp
    ((Vec.incl (sub_le_self s zero_le_one)).comp Ψ - Vec.const T)
  let K : (Vec 𝔤 s × 𝔤) →L[ℝ] (Vec 𝔤 (s - 1) × 𝔤) :=
    K₁.comp ((Vec.incl hrs.le).comp p₁) + K₂.comp p₂
  have hK : IsCompactOperator K :=
    (((Vec.isCompactOperator_incl hrs).comp_clm p₁).clm_comp K₁).add
      ((isCompactOperator_of_locallyCompactSpace_rng K₂).comp_clm p₂)
  have hJK : ∀ v X, ((J : (Vec 𝔤 s × 𝔤) →L[ℝ] (Vec 𝔤 (s - 1) × 𝔤)) + K) (v, X) =
      (Vec.bilin B hs h1 v a₀ - Vec.deriv T v + Vec.incl (sub_le_self s zero_le_one) (Ψ X),
        Vec.vals hs v (0 : AddCircle T)) := fun v X => by
    simp only [J, K, K₁, K₂, p₁, p₂, _root_.add_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, hJ₀, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.neg_apply, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.flip_apply, _root_.sub_apply, Prod.mk_add_mk, add_zero,
      Vec.bilin_incl _ hs hr h1 hr1 hrs.le]
    exact Prod.ext (by simp only; abel) rfl
  have hD : ∀ q, fderiv ℝ (gaugeChart T hs a₀ Ψ) 0 q =
      ((J : (Vec 𝔤 s × 𝔤) →L[ℝ] (Vec 𝔤 (s - 1) × 𝔤)) + K) q :=
    fun ⟨v, X⟩ => by
      rw [hJK, fderiv_gaugeChart, ← hbr, ← map_add, Vec.map_map]
      exact Prod.ext (Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) _) rfl
  rw [show ⇑(fderiv ℝ (gaugeChart T hs a₀ Ψ) 0) =
    ⇑((J : (Vec 𝔤 s × 𝔤) →L[ℝ] (Vec 𝔤 (s - 1) × 𝔤)) + K) from funext hD]
  refine ContinuousLinearMap.bijective_add_of_isCompactOperator J hK
    ((injective_iff_map_eq_zero _).2 fun ⟨v, X⟩ h => ?_)
  rw [hJK, Prod.mk_eq_zero] at h
  obtain ⟨rfl, rfl⟩ := hΨ v X h.2 (by rw [← hbr, ← map_add, h.1, map_zero])
  rfl

/-- **Slices.** -/
theorem exists_slice (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (hs : 1 / 2 < s)
    (a₀ : Vec 𝔤 (s - 1)) :
    ∃ (Ψ : 𝔤 →L[ℝ] Vec 𝔤 s) (W : Set (Vec 𝔤 (s - 1))) (V : Vec 𝔤 (s - 1) → Vec 𝔤 s)
      (X : Vec 𝔤 (s - 1) → 𝔤),
      IsOpen W ∧ a₀ ∈ W ∧ ContDiffOn ℝ ∞ V W ∧ ContDiffOn ℝ ∞ X W ∧ V a₀ = 0 ∧ X a₀ = 0 ∧
      (∀ a ∈ W, Vec.vals hs (V a) (0 : AddCircle T) = 0 ∧
        act T hs (expVec T hs (Vec.map 𝔤.subtypeL (V a)))
            (Vec.map 𝔤.subtypeL (a₀ + Vec.incl (sub_le_self s zero_le_one) (Ψ (X a)))) =
          Vec.map 𝔤.subtypeL a ∧
        ∀ t ∈ Icc 0 T, transport T hs (Vec.map 𝔤.subtypeL a) t =
          exp (step T t • (X a : A)) * transport T hs (Vec.map 𝔤.subtypeL a₀) t *
            exp (-(Vec.vals hs (V a) (t : AddCircle T) : A))) ∧
      ∀ᶠ p : Vec 𝔤 s × 𝔤 in 𝓝 0, Vec.vals hs p.1 (0 : AddCircle T) = 0 →
        (gaugeChart T hs a₀ Ψ p).1 ∈ W ∧ V (gaugeChart T hs a₀ Ψ p).1 = p.1 ∧
          X (gaugeChart T hs a₀ Ψ p).1 = p.2 := by
  obtain ⟨Ψ, htr, hinj'⟩ := exists_directions (T := T) hι hu h𝔤 hs a₀
  obtain ⟨e, he0, -, hee, hes⟩ := SU2Rep.exists_openPartialHomeomorph_of_bijective_fderiv
    isOpen_univ (contDiff_gaugeChart (T := T) hs a₀ Ψ).contDiffOn (mem_univ 0)
    (bijective_fderiv_gaugeChart hu h𝔤 hs a₀ Ψ hinj')
  have h00 : gaugeChart T hs a₀ Ψ 0 = (a₀, 0) := by
    refine Prod.ext ?_ (by simp [gaugeChart])
    simp only [gaugeChart, Prod.fst_zero, Prod.snd_zero, map_zero, add_zero, expVec_zero, act_one,
      Vec.map_map]
    exact Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) _
  have hmem : ((a₀, 0) : Vec 𝔤 (s - 1) × 𝔤) ∈ e.target := by
    rw [← h00, ← hee]; exact e.map_source he0
  set W : Set (Vec 𝔤 (s - 1)) := (fun a => ((a, 0) : Vec 𝔤 (s - 1) × 𝔤)) ⁻¹' e.target
  have hW : IsOpen W := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hS : ContDiffOn ℝ ∞ (fun a => e.symm (a, (0 : 𝔤))) W :=
    hes.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun a ha => ha
  have hinv : ∀ a ∈ W, gaugeChart T hs a₀ Ψ (e.symm (a, (0 : 𝔤))) = (a, 0) := fun a ha => by
    rw [← hee]; exact e.right_inv ha
  refine ⟨Ψ, W, fun a => (e.symm (a, 0)).1, fun a => (e.symm (a, 0)).2, hW, hmem,
    contDiff_fst.comp_contDiffOn hS, contDiff_snd.comp_contDiffOn hS, ?_, ?_, fun a ha => ?_, ?_⟩
  · show (e.symm (a₀, 0)).1 = 0
    rw [← h00, ← hee, e.left_inv he0]
    rfl
  · show (e.symm (a₀, 0)).2 = 0
    rw [← h00, ← hee, e.left_inv he0]
    rfl
  · set v := (e.symm (a, (0 : 𝔤))).1
    set Y := (e.symm (a, (0 : 𝔤))).2
    have hv0 : Vec.vals hs v (0 : AddCircle T) = 0 := congrArg Prod.snd (hinv a ha)
    have hact : act T hs (expVec T hs (Vec.map 𝔤.subtypeL v))
        (Vec.map 𝔤.subtypeL (a₀ + Vec.incl (sub_le_self s zero_le_one) (Ψ Y))) =
        Vec.map 𝔤.subtypeL a := by
      rw [← map_subtype_proj_act hι hinj hu h𝔤 (expVec_subtype_mem_range h𝔤 hs v)]
      exact congrArg (Vec.map 𝔤.subtypeL) (congrArg Prod.fst (hinv a ha))
    refine ⟨hv0, hact, fun t ht => ?_⟩
    have hexp : ∀ x, Vec.vals (T := T) hs (expVec T hs (Vec.map 𝔤.subtypeL v)) x ∈ unitary A :=
      fun x => by
        obtain ⟨g, hg⟩ := expVec_subtype_mem_range h𝔤 hs v x
        exact hg ▸ hu g
    rw [← hact, transport_act hexp (map_star_subtype hu h𝔤 _), htr Y t ht]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    simp only [vals_expVec, Vec.vals_map, Submodule.subtypeL_apply, hv0, ZeroMemClass.coe_zero,
      exp_zero, one_mul, star_exp, star_eq_neg_of_mem hu h𝔤 (Vec.vals (T := T) hs v _).2]
    rfl
  · filter_upwards [e.open_source.mem_nhds he0] with p hp hp0
    have h : gaugeChart T hs a₀ Ψ p = ((gaugeChart T hs a₀ Ψ p).1, 0) := Prod.ext rfl hp0
    have hW' : (gaugeChart T hs a₀ Ψ p).1 ∈ W := by
      show ((gaugeChart T hs a₀ Ψ p).1, (0 : 𝔤)) ∈ e.target
      rw [← h, ← hee]; exact e.map_source hp
    refine ⟨hW', ?_, ?_⟩ <;> rw [← h, ← hee, e.left_inv hp]

end LoopGauge
