/-
One more cylinder inside a dotted surface of the annulus.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.GeneratorRelations

/-!
# One more cylinder inside

A dotted surface of the annulus moves away from the axis to make room for a vertical cylinder.  This
gives linear maps of morphisms which respect composition and which put one more strand on the left
of a generator of the dotted Temperley–Lieb category.

## Main definitions

* `FurtherNotions.AnnularCobordism.DottedSurface.beside`: the surface with one more cylinder.
* `FurtherNotions.AnnularCobordism.besideMap`: the linear map.

## Main results

* `FurtherNotions.AnnularCobordism.besideMap_comp`, `FurtherNotions.AnnularCobordism.besideMap_genMor`:
  compositions and generators.
-/

open Set TopologicalSpace Function FoamCat
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open Block DottedSurface

/-! ### Moving away from the axis -/

/-- The points of space move away from the axis by the distance `c`. -/
def radial (c : ℝ) : ℂ × ℝ → ℂ × ℝ := revolveMap fun p => p + c

/-- The radial shift keeps the height of each point. -/
theorem radial_snd (c : ℝ) (q : ℂ × ℝ) : (radial c q).2 = q.2 := by
  simp [radial, revolveMap]

/-- Off the axis the radial shift by `c` moves the profile of a point by `c`, if the new radius is
not negative. -/
theorem profile_radial {c : ℝ} {q : ℂ × ℝ} (hq : q.1 ≠ 0) (hc : 0 ≤ ‖q.1‖ + c) :
    profile (radial c q) = profile q + c :=
  profile_revolveMap hq (by simpa using hc)

/-- Off the axis the radial shift by `c` adds `c` to the distance from the axis, if the sum is not
negative. -/
theorem norm_radial {c : ℝ} {q : ℂ × ℝ} (hq : q.1 ≠ 0) (hc : 0 ≤ ‖q.1‖ + c) :
    ‖(radial c q).1‖ = ‖q.1‖ + c := by
  simpa using congrArg Complex.re (profile_radial hq hc)

/-- Moving there and back. -/
theorem radial_neg_radial {c : ℝ} {q : ℂ × ℝ} (hq : q.1 ≠ 0) (hc : 0 < ‖q.1‖ + c) :
    radial (-c) (radial c q) = q := by
  refine Prod.ext ?_ (by rw [radial_snd, radial_snd])
  have h1 : (radial (-c) (radial c q)).1 =
      ((‖(radial c q).1‖ + -c) / ‖(radial c q).1‖) • (radial c q).1 := by
    simp [radial, revolveMap]
  have h2 : (radial c q).1 = ((‖q.1‖ + c) / ‖q.1‖) • q.1 := by
    simp [radial, revolveMap]
  rw [h1, norm_radial hq hc.le, add_neg_cancel_right, h2, smul_smul, div_mul_div_cancel₀ hc.ne',
    div_self (norm_ne_zero_iff.2 hq), one_smul]

/-- The radial shift is smooth off the axis. -/
theorem contDiffOn_radial (c : ℝ) : ContDiffOn ℝ ∞ (radial c) {q | q.1 ≠ 0} := by
  intro q hq
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => profile q + c) q :=
    (contDiffAt_profile hq).add contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) q := contDiffAt_fst.norm ℝ hq
  exact ((((Complex.reCLM.contDiff.contDiffAt.comp q h1).div h2 (norm_ne_zero_iff.2 hq)).smul
    contDiffAt_fst).prodMk (Complex.imCLM.contDiff.contDiffAt.comp q h1)).contDiffWithinAt

/-- The points off the axis form an open set. -/
theorem isOpen_offAxis : IsOpen {q : ℂ × ℝ | q.1 ≠ 0} :=
  isOpen_ne_fun continuous_fst continuous_const

/-- Off the axis the derivative of the radial shift by `c` is bijective, if the new radius is
positive. -/
theorem bijective_fderiv_radial {c : ℝ} {q : ℂ × ℝ} (hq : q.1 ≠ 0) (hc : 0 < ‖q.1‖ + c) :
    Bijective (fderiv ℝ (radial c) q) := by
  have h1 : (radial c q).1 ≠ 0 := norm_pos_iff.1 ((norm_radial hq hc.le).symm ▸ hc)
  have h2 : (fderiv ℝ (radial (-c)) (radial c q)).comp (fderiv ℝ (radial c) q) =
      ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
    rw [← fderiv_comp q (((contDiffOn_radial _).contDiffAt
      (isOpen_offAxis.mem_nhds h1)).differentiableAt (by simp)) (((contDiffOn_radial _).contDiffAt
      (isOpen_offAxis.mem_nhds hq)).differentiableAt (by simp)), ← fderiv_id (x := q)]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_offAxis.mem_nhds hq, (isOpen_lt continuous_const
      (f := fun _ => (0 : ℝ)) (g := fun q : ℂ × ℝ => ‖q.1‖ + c) (by fun_prop)).mem_nhds hc]
      with x hx hx'
    exact radial_neg_radial hx hx'
  have h3 : Injective (fderiv ℝ (radial c) q) :=
    HasLeftInverse.injective ⟨fderiv ℝ (radial (-c)) (radial c q), DFunLike.congr_fun h2⟩
  exact ⟨h3, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (radial c) q : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ))).1 h3⟩

/-! ### One more cylinder -/

variable {n m l : ℕ} {k : Type*} [CommRing k]

/-- A surface of the annulus stays away from the axis. -/
theorem DottedSurface.exists_le_norm {C D : Curve annulus} (W : DottedSurface C D) :
    ∃ δ R : ℝ, 0 < δ ∧ ∀ q ∈ W.carrier, δ ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ R := by
  obtain ⟨K, hK, hKM, hW⟩ := W.exists_isCompact
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, R, one_pos, fun q hq => absurd (hW hq).1 (notMem_empty _)⟩
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    exact ⟨‖z‖, R, norm_pos_iff.2 (hKM hz), fun q hq => ⟨hmin (hW hq).1, hR _ (hW hq).1⟩⟩

/-- One more circle inside. -/
theorem mem_circles_succ {q : ℂ × ℝ} : q.1 ∈ circles (n + 1) ↔
    ‖q.1‖ = 1 ∨ 1 < ‖q.1‖ ∧ (radial (-1) q).1 ∈ circles n := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases i with _ | i
    · exact Or.inl (by simpa using h)
    · have h1 : 1 < ‖q.1‖ := by rw [h]; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      refine Or.inr ⟨h1, i, by omega, ?_⟩
      rw [norm_radial (norm_pos_iff.1 (by linarith)) (by linarith), h]
      push_cast
      ring
  · rintro (h | ⟨h1, i, hi, h⟩)
    · exact ⟨0, by omega, by simpa using h⟩
    · rw [norm_radial (norm_pos_iff.1 (by linarith)) (by linarith)] at h
      exact ⟨i + 1, by omega, by push_cast; linarith⟩

/-- The dotted surface with one more cylinder, of radius `1`, inside: the surface itself moves away
from the axis. -/
def DottedSurface.beside (W : DottedSurface (roundCurve n) (roundCurve m)) :
    DottedSurface (roundCurve (n + 1)) (roundCurve (m + 1)) where
  carrier := {q | ‖q.1‖ = 1 ∨ 1 < ‖q.1‖ ∧ radial (-1) q ∈ W.carrier}
  dots := radial 1 '' W.dots
  isClosed := by
    obtain ⟨δ, R, hδ, hW⟩ := W.exists_le_norm
    have e : {q : ℂ × ℝ | ‖q.1‖ = 1 ∨ 1 < ‖q.1‖ ∧ radial (-1) q ∈ W.carrier} =
        {q | ‖q.1‖ = 1} ∪ {q | 1 + δ ≤ ‖q.1‖} ∩ radial (-1) ⁻¹' W.carrier := by
      ext q
      refine or_congr_right ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      · have := (hW _ h.2).1
        rw [norm_radial (norm_pos_iff.1 (by linarith [h.1])) (by linarith [h.1])] at this
        show 1 + δ ≤ ‖q.1‖
        linarith
      · have : 1 + δ ≤ ‖q.1‖ := h.1
        linarith
    rw [e]
    refine (isClosed_eq (by fun_prop) continuous_const).union
      (((contDiffOn_radial _).continuousOn.mono fun q hq => ?_).preimage_isClosed_of_isClosed
        (isClosed_le continuous_const (by fun_prop)) W.isClosed)
    have : 1 + δ ≤ ‖q.1‖ := hq
    exact norm_pos_iff.1 (by linarith)
  isSurfaceAt p hp := by
    obtain ⟨δ, R, hδ, hW⟩ := W.exists_le_norm
    have hn : ∀ q : ℂ × ℝ, 1 < ‖q.1‖ → radial (-1) q ∈ W.carrier → 1 + δ ≤ ‖q.1‖ := by
      intro q h1 h2
      have := (hW _ h2).1
      rw [norm_radial (norm_pos_iff.1 (by linarith)) (by linarith)] at this
      linarith
    rcases hp with hp | ⟨hp1, hp2⟩
    · have h1 : IsSurfaceAt (Metric.sphere (0 : ℂ) 1 ×ˢ univ) p := by
        have e : circles 1 = Metric.sphere 0 1 := by
          ext z
          simp [circles]
        rw [← e]
        exact isSurfaceAt_prod_univ (isCurveAt_circles ⟨0, one_pos, by simpa using hp⟩)
      refine h1.congr (isOpen_lt (f := fun q : ℂ × ℝ => ‖q.1‖) (by fun_prop) continuous_const)
        (show ‖p.1‖ < 1 + δ by linarith) fun q hq => ?_
      have hq : ‖q.1‖ < 1 + δ := hq
      simp only [mem_ofPred_eq, mem_prod, mem_sphere_zero_iff_norm, mem_univ, and_true,
        or_iff_left_iff_imp]
      exact fun h => absurd (hn q h.1 h.2) hq.not_ge
    · have hp0 : p.1 ≠ 0 := norm_pos_iff.1 (by linarith)
      refine ((W.isSurfaceAt _ hp2).preimage isOpen_offAxis hp0 (contDiffOn_radial _)
        (bijective_fderiv_radial hp0 (by linarith)).2).congr
        (isOpen_lt (g := fun q : ℂ × ℝ => ‖q.1‖) continuous_const (by fun_prop)) hp1 fun q hq => ?_
      have hq : 1 < ‖q.1‖ := hq
      simp [hq, hq.ne']
  exists_isCompact := by
    obtain ⟨δ, R, hδ, hW⟩ := W.exists_le_norm
    refine ⟨Metric.closedBall 0 (max 1 (R + 1)) ∩ {z | 1 ≤ ‖z‖},
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm),
      fun z hz => norm_pos_iff.1 (one_pos.trans_le hz.2), fun q hq => ⟨?_, mem_univ _⟩⟩
    rcases hq with hq | ⟨h1, h2⟩
    · exact ⟨by rw [mem_closedBall_zero_iff, hq]; exact le_max_left _ _, hq.ge⟩
    · have := (hW _ h2).2
      rw [norm_radial (norm_pos_iff.1 (by linarith)) (by linarith)] at this
      refine ⟨?_, h1.le⟩
      rw [mem_closedBall_zero_iff]
      exact (by linarith : ‖q.1‖ ≤ R + 1).trans (le_max_right _ _)
  exists_collar := by
    obtain ⟨ε, hε, h⟩ := W.exists_collar
    refine ⟨ε, hε, fun z t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · refine Iff.trans ?_ (mem_circles_succ (q := (z, t))).symm
      exact or_congr_right (and_congr_right fun _ =>
        (h (radial (-1) (z, t)).1 (radial (-1) (z, t)).2).1 (by rwa [radial_snd]))
    · refine Iff.trans ?_ (mem_circles_succ (q := (z, t))).symm
      exact or_congr_right (and_congr_right fun _ =>
        (h (radial (-1) (z, t)).1 (radial (-1) (z, t)).2).2 (by rwa [radial_snd]))
  finite_dots := W.finite_dots.image _
  dots_subset := by
    rintro _ ⟨p, hp, rfl⟩
    have hp' := W.dots_subset hp
    have hp0 : p.1 ≠ 0 := (W.dots_subset_slab hp).1
    have h1 := norm_pos_iff.2 hp0
    refine ⟨Or.inr ⟨?_, ?_⟩, mem_univ _, by rw [radial_snd]; exact hp'.2.2⟩
    · rw [norm_radial hp0 (by linarith)]
      linarith
    · rw [radial_neg_radial hp0 (by linarith)]
      exact hp'.1

/-- The surface with one more cylinder consists of this cylinder, of radius `1`, and of the points
outside it that come from the old surface by the radial shift. -/
theorem mem_carrier_beside {W : DottedSurface (roundCurve n) (roundCurve m)} {q : ℂ × ℝ} :
    q ∈ W.beside.carrier ↔ ‖q.1‖ = 1 ∨ 1 < ‖q.1‖ ∧ radial (-1) q ∈ W.carrier := Iff.rfl

/-- **One more cylinder inside is a placement.** -/
theorem isPlacement_beside : IsPlacement (radial 1) (beside (n := n) (m := m)) := by
  have hpos : ∀ q ∈ slab annulus, 0 < ‖q.1‖ := fun q hq => norm_pos_iff.2 hq.1
  have hinv : ∀ q ∈ slab annulus, radial (-1) (radial 1 q) = q := fun q hq =>
    radial_neg_radial hq.1 (by linarith [hpos q hq])
  have hinj : InjOn (radial 1) (slab annulus) := fun p hp q hq h => by
    rw [← hinv p hp, h, hinv q hq]
  refine ⟨(contDiffOn_radial 1).mono fun q hq => hq.1, hinj,
    fun q hq => bijective_fderiv_radial hq.1 (by linarith [hpos q hq]), fun q hq => ⟨?_, ?_⟩,
    fun W q hq => ?_, fun W q hq => ?_, fun W W' q hq h => ?_, fun W W' q hq h => ?_⟩
  · refine norm_pos_iff.1 ?_
    rw [norm_radial hq.1 (by linarith [hpos q hq])]
    linarith [hpos q hq]
  · rw [radial_snd]
    exact hq.2
  · rw [mem_carrier_beside, norm_radial hq.1 (by linarith [hpos q hq]), hinv q hq]
    have := hpos q hq
    simp [this, this.ne']
  · exact ⟨fun ⟨p, hp, h⟩ => hinj (W.dots_subset_slab hp) hq h ▸ hp, mem_image_of_mem _⟩
  · refine h.imp_right fun h => ⟨h.1, mem_of_notMem_slab (fun hs => hq ⟨_, hs, ?_⟩) h.2⟩
    have := radial_neg_radial (c := -1) (norm_pos_iff.1 (by linarith [h.1])) (by linarith [h.1])
    rwa [neg_neg] at this
  · obtain ⟨p, hp, rfl⟩ := h
    exact absurd (mem_image_of_mem _ (W.dots_subset_slab hp)) hq

/-- **One more cylinder inside**, for morphisms. -/
def besideMap (k : Type*) [CommRing k] (n m : ℕ) : Mor k (roundCurve n) (roundCurve m) →ₗ[k]
    Mor k (roundCurve (n + 1)) (roundCurve (m + 1)) := isPlacement_beside.map

/-- The linear map of one more cylinder sends the class of a surface to the class of the surface
with this cylinder. -/
@[simp]
theorem besideMap_cls (W : DottedSurface (roundCurve n) (roundCurve m)) :
    besideMap k n m (cls k W) = cls k W.beside := IsPlacement.map_cls _ W

/-- One more cylinder inside a stack is the stack of the two surfaces with one more cylinder each.
-/
theorem DottedSurface.beside_stack (W : DottedSurface (roundCurve n) (roundCurve m))
    (V : DottedSurface (roundCurve m) (roundCurve l)) :
    (W.stack V).beside = W.beside.stack V.beside := by
  have h : ∀ a b (c : ℝ) (q : ℂ × ℝ), radial c (squeeze a b q) = squeeze a b (radial c q) :=
    fun a b c q => by simp [radial, revolveMap, squeeze]
  refine DottedSurface.ext (ext fun q => ?_) ?_
  · have h1 : q ∈ (W.stack V).beside.carrier ↔ ‖q.1‖ = 1 ∨ 1 < ‖q.1‖ ∧
        (q.2 ≤ 1 / 2 ∧ squeeze 2 0 (radial (-1) q) ∈ W.carrier ∨
          1 / 2 ≤ q.2 ∧ squeeze 2 (-1) (radial (-1) q) ∈ V.carrier) := by
      rw [← radial_snd (-1) q]
      rfl
    have h2 : q ∈ (W.beside.stack V.beside).carrier ↔
        q.2 ≤ 1 / 2 ∧ (‖q.1‖ = 1 ∨ 1 < ‖q.1‖ ∧ squeeze 2 0 (radial (-1) q) ∈ W.carrier) ∨
          1 / 2 ≤ q.2 ∧ (‖q.1‖ = 1 ∨ 1 < ‖q.1‖ ∧ squeeze 2 (-1) (radial (-1) q) ∈ V.carrier) := by
      rw [← h, ← h]
      rfl
    rw [h1, h2]
    by_cases h3 : ‖q.1‖ = 1
    · simp [h3, le_total]
    · simp only [h3, false_or, and_left_comm (b := 1 < ‖q.1‖), ← and_or_left]
  · show radial 1 '' (_ ∪ _) = _ ∪ _
    rw [image_union]
    congr 1
    all_goals
      show radial 1 '' (_ '' _) = _ '' (radial 1 '' _)
      rw [image_image, image_image]
      exact image_congr fun q _ => h _ _ _ q

/-- The new cylinder respects compositions. -/
theorem besideMap_comp (f : Mor k (roundCurve n) (roundCurve m))
    (g : Mor k (roundCurve m) (roundCurve l)) :
    besideMap k n l (comp _ _ _ f g) = comp _ _ _ (besideMap k n m f) (besideMap k m l g) := by
  have h : (comp (k := k) (roundCurve n) (roundCurve m) (roundCurve l)).compr₂ (besideMap k n l) =
      (comp _ _ _).compl₁₂ (besideMap k n m) (besideMap k m l) :=
    mor_ext fun W => mor_ext fun V => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, comp_cls, besideMap_cls,
        beside_stack]
  exact LinearMap.congr_fun₂ h f g

/-- The cylinder over `n` concentric circles with one more cylinder inside is the cylinder over
`n + 1` concentric circles. -/
theorem DottedSurface.beside_cylinder :
    (cylinder (roundCurve n)).beside = cylinder (roundCurve (n + 1)) := by
  refine DottedSurface.ext (ext fun q => ?_) (image_empty _)
  have h1 : q ∈ (cylinder (roundCurve n)).beside.carrier ↔
      ‖q.1‖ = 1 ∨ 1 < ‖q.1‖ ∧ (radial (-1) q).1 ∈ circles n :=
    or_congr_right (and_congr_right fun _ => and_iff_left (mem_univ _))
  exact h1.trans (mem_circles_succ.symm.trans (and_iff_left (mem_univ _)).symm)

/-- A generator beside one more strand on the left. -/
theorem beside_genSurface (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : a + 1 + g.dom + b = n + 1) (hm' : a + 1 + g.cod + b = m + 1) :
    (genSurface g a b hn hm).beside = genSurface g (a + 1) b hn' hm' := by
  refine DottedSurface.ext (ext fun q => ?_) ?_
  · have h1 : q ∈ (genSurface g (a + 1) b hn' hm').carrier ↔ ‖q.1‖ - 1 / 2 - 1 / 2 = 0 ∨
        ‖q.1‖ - 1 / 2 - 1 ∈ slice (layer a (genBlock g) b) 0 q.2 := by
      rw [carrier_genSurface]
      rfl
    have h2 : radial (-1) q ∈ (genSurface g a b hn hm).carrier ↔
        ‖(radial (-1) q).1‖ - 1 / 2 ∈ slice (layer a (genBlock g) b) 0 q.2 := by
      rw [carrier_genSurface, ← radial_snd (-1) q]
      rfl
    rw [h1, mem_carrier_beside, h2]
    refine or_congr (by constructor <;> intro h <;> linarith) ⟨fun ⟨h3, h4⟩ => ?_, fun h => ?_⟩
    · rw [norm_radial (norm_pos_iff.1 (by linarith)) (by linarith)] at h4
      convert h4 using 1
      ring
    · have h3 : 1 < ‖q.1‖ := by linarith [(mem_Ioo_of_mem_slice h).1]
      refine ⟨h3, ?_⟩
      rw [norm_radial (norm_pos_iff.1 (by linarith)) (by linarith)]
      convert h using 1
      ring
  · rcases g with _ | _ | _
    · show radial 1 '' insert _ ∅ = insert _ ∅
      rw [image_insert_eq, image_empty]
      congr 1
      have h1 : (0 : ℝ) < a + 1 := by positivity
      refine Prod.ext ?_ (radial_snd _ _)
      show ((‖((a + 1 : ℝ) : ℂ)‖ + 1) / ‖((a + 1 : ℝ) : ℂ)‖) • ((a + 1 : ℝ) : ℂ) = _
      rw [Complex.norm_real, Real.norm_of_nonneg h1.le, Complex.real_smul, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ h1.ne']
      push_cast
      rfl
    all_goals exact image_empty _

/-- **The new cylinder is one more strand on the left of a generator.** -/
theorem besideMap_genMor (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : a + 1 + g.dom + b = n + 1) (hm' : a + 1 + g.cod + b = m + 1) :
    besideMap k n m (genMor k g a b hn hm) = genMor k g (a + 1) b hn' hm' := by
  rw [genMor, besideMap_cls, beside_genSurface, genMor]

end FurtherNotions.AnnularCobordism
