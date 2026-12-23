/-
Linear fields and charts adapted to a critical point: the notions of the proofs and the official
ones.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Shared
import Canon.Lemmas.Links2.Morse.Separable
import Canon.Lemmas.Links2.Proofs.Morse.GradientLike
import Canon.Published2.Morse.AdaptedChart
import Canon.Published2.Morse.LinearZero

/-!
# Charts adapted to a critical point

The standard linear fields are the same in the proofs and officially. A chart is officially adapted
to a function at a critical point if the second derivative has the standard form there. The proofs
ask in addition that the function rises along the linear field everywhere in the chart; every
adapted chart has this property after a restriction.

The proofs use fields that are linear in an adapted chart of the function. Officially the standard
form of a function and a field at a critical point asks for a chart in which the field is linear and
the function has no terms of higher order. This is a stronger condition.

## Main results

* `Published2.Links.Morse.linField_eq`: the linear fields.
* `Published2.Links.Morse.isAdaptedChart_iff_exists_restr`: adapted charts.
* `Published2.Links.Morse.isAdaptedAt_iff`: fields that are linear in an adapted chart.
* `Published2.Links.Morse.exists_isAdaptedAt_and_not_isStandardAt`: they need not be in standard
  form.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Morse

variable {n : ℕ}

/-- **The linear fields agree**, for every dimension and every index. -/
theorem linField_eq (k : ℕ) : (Canon.linField k : EuclideanSpace ℝ (Fin n) → _) =
    Published2.Morse.standardField k := by
  funext v
  ext l
  simp only [Canon.linField_apply, Canon.morseSign, Published2.Morse.standardField]
  split_ifs <;> simp

/-- The standard quadratic forms agree. -/
private theorem morseForm_eq (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Canon.morseForm k v = ∑ l : Fin n, if (l : ℕ) < k then -v l ^ 2 else v l ^ 2 :=
  Finset.sum_congr rfl fun l _ => by
    simp only [Canon.morseSign]
    split_ifs <;> ring

/-- The differential of a function that rises along the linear field off the origin vanishes at the
origin. -/
private theorem fderiv_eq_zero {g : EuclideanSpace ℝ (Fin n) → ℝ} {k : ℕ}
    (hg : ContinuousAt (fderiv ℝ g) 0)
    (h : ∀ᶠ y in 𝓝 0, y ≠ 0 → 0 < fderiv ℝ g y (Canon.linField k y)) : fderiv ℝ g 0 = 0 := by
  by_contra h0
  obtain ⟨w, hw⟩ : ∃ w, 0 < fderiv ℝ g 0 w := by
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 h0
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨-w, by simpa using h⟩
    · exact ⟨w, by simpa using h⟩
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hL : Canon.linField k (Canon.linField k w) = w := by
    ext l
    simp only [Canon.linField_apply]
    rcases Canon.morseSign_eq_or k l with h | h <;> simp [h]
  have hLw : Canon.linField k w ≠ 0 := fun h => hw0 (by
    rw [← hL, h]
    ext l
    simp [Canon.linField_apply])
  have hc : Tendsto (fun r : ℝ => (-r) • Canon.linField k w) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => (-r) • Canon.linField k w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < fderiv ℝ g ((-r) • Canon.linField k w) w :=
    hc.eventually ((hg.clm_apply continuousAt_const).eventually (lt_mem_nhds hw))
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := ((h1.and (hc.eventually h)).and self_mem_nhdsWithin).exists
  have hr0 : (0 : ℝ) < r := hr
  have h2 := hr2 (smul_ne_zero (neg_ne_zero.2 hr0.ne') hLw)
  have h3 : Canon.linField k ((-r) • Canon.linField k w) = (-r) • w := by
    conv_rhs => rw [← hL]
    ext l
    simp [Canon.linField_apply]
    ring
  rw [h3, map_smul, smul_eq_mul] at h2
  nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M} {k : ℕ}

/-- **A chart is adapted officially exactly when it is adapted in the sense of the proofs near the
point**, for a smooth function. -/
theorem isAdaptedChart_iff_exists_restr (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hφ : Published2.Morse.IsCentredChart (𝓡 n) p φ) :
    Published2.Morse.IsAdaptedChart (𝓡 n) f p k φ ↔
      ∃ U, IsOpen U ∧ p ∈ U ∧ HandleCalculus.IsAdaptedChart f p k (φ.restr U) := by
  obtain ⟨hat, hp, h0⟩ := isCentredChart_iff.1 hφ
  have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ φ.target := h0 ▸ φ.map_source hp
  have hc2 : ContDiffAt ℝ 2 (f ∘ φ.symm) 0 := HandleCalculus.contDiffAt_comp_symm hf hat h0t
  have hc : ContinuousAt (fderiv ℝ (f ∘ φ.symm)) 0 :=
    (hc2.fderiv_right (m := 1) le_rfl).continuousAt
  have hcrit : Manifold.IsCriticalPoint (𝓡 n) f p ↔ fderiv ℝ (f ∘ φ.symm) 0 = 0 := by
    have := HandleCalculus.fderiv_comp_symm_eq_zero_iff hat hf hp
    rwa [h0] at this
  constructor
  · intro h
    have hs : ∀ u v, fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) 0 u v =
        fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) 0 v u := hc2.isSymmSndFDerivAt (by simp)
    have hq (v : EuclideanSpace ℝ (Fin n)) :
        fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) 0 v v = 2 * Canon.morseForm k v := by
      rw [h.hessian_apply, morseForm_eq]
    have h1 := HandleCalculus.eventually_fderiv_linField_pos (t₀ := 0) (i := k)
      (g := fun q => f (φ.symm q.2)) ?_ (Eventually.of_forall fun _ => hcrit.1 h.isCriticalPoint)
      fun u hu => by
        change 0 < fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) 0 u (Canon.linField k u)
        rw [Canon.apply_linField_self hs hq]
        positivity
    · have h2 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), y ≠ 0 →
          0 < fderiv ℝ (f ∘ φ.symm) y (Canon.linField k y) :=
        ((Continuous.prodMk_right (0 : ℝ)).tendsto (0 : EuclideanSpace ℝ (Fin n))).eventually h1
      obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1 h2
      have hU : IsOpen (φ.source ∩ φ ⁻¹' V) := φ.isOpen_inter_preimage hVo
      have hpos : ∀ x ∈ (φ.restr (φ.source ∩ φ ⁻¹' V)).source, x ≠ p →
          0 < fderiv ℝ (f ∘ φ.symm) (φ x) (Canon.linField k (φ x)) := fun x hx hne => by
        rw [φ.restr_source' _ hU] at hx
        exact hV _ hx.2.2 fun h => hne (φ.injOn hx.1 hp (h.trans h0.symm))
      have hpV : p ∈ φ.source ∩ φ ⁻¹' V := ⟨hp, by rwa [mem_preimage, h0]⟩
      refine ⟨_, hU, hpV, ⟨restr_mem_maximalAtlas _ hat hU, ?_, h0, fun x hx hne hcx => ?_,
        hpos⟩, h.index_le, hq⟩
      · rw [φ.restr_source' _ hU]
        exact ⟨hp, hpV⟩
      · have h3 := hpos x hx hne
        rw [φ.restr_source' _ hU] at hx
        rw [(HandleCalculus.fderiv_comp_symm_eq_zero_iff hat hf hx.1).1 hcx] at h3
        exact lt_irrefl _ h3
    · exact (continuousAt_snd.eventually (φ.open_target.mem_nhds h0t)).mono fun q hq =>
        (HandleCalculus.contDiffAt_comp_symm hf hat hq).comp q contDiffAt_snd
  · rintro ⟨U, hU, hpU, h⟩
    refine ⟨hφ, h.le, hcrit.2 (fderiv_eq_zero (k := k) hc ?_), fun v => ?_⟩
    · have h1 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), y ∈ φ.target ∧ φ.symm y ∈ U :=
        (φ.open_target.eventually_mem h0t).and <| (φ.continuousAt_symm h0t).eventually
          (hU.mem_nhds (by rwa [← h0, φ.left_inv hp]))
      filter_upwards [h1] with y hy hne
      have h2 := h.fderiv_pos (φ.symm y)
        (by rw [φ.restr_source' _ hU]; exact ⟨φ.map_target hy.1, hy.2⟩)
        fun h => hne (by rw [← φ.right_inv hy.1, h, h0])
      have h3 : φ.restr U (φ.symm y) = y := φ.right_inv hy.1
      rwa [h3] at h2
    · rw [← morseForm_eq]
      exact h.hessian v

/-- **A field is adapted in the sense of the proofs exactly when it is linear in an adapted chart**,
officially, for a smooth function. -/
theorem isAdaptedAt_iff (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {X : M → EuclideanSpace ℝ (Fin n)} :
    HandleCalculus.IsAdaptedAt f X p ↔
      ∃ (k : ℕ) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
        Published2.Morse.IsAdaptedChart (𝓡 n) f p k φ ∧
          Published2.Morse.IsLinearChart (𝓡 n) X p k φ := by
  constructor
  · rintro ⟨k, φ, h, hX⟩
    have h1 : Published2.Morse.IsAdaptedChart (𝓡 n) f p k φ :=
      (isAdaptedChart_iff_exists_restr hf (isCentredChart_iff.2
        ⟨h.mem_atlas, h.mem_source, h.map_center⟩)).2
          ⟨univ, isOpen_univ, mem_univ p, by rwa [φ.restr_univ]⟩
    obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 hX
    have h2 : Published2.Morse.IsCentredChart (𝓡 n) p (φ.restr V) :=
      isCentredChart_iff.2 ⟨restr_mem_maximalAtlas _ h.mem_atlas hVo,
        by rw [φ.restr_source' _ hVo]; exact ⟨h.mem_source, hpV⟩, h.map_center⟩
    refine ⟨k, φ.restr V, ⟨h2, h1.index_le, h1.isCriticalPoint, h1.hessian_apply⟩,
      h2, h1.index_le, fun x hx => ?_⟩
    rw [φ.restr_source' _ hVo] at hx
    rw [← linField_eq]
    exact hV x hx.2
  · rintro ⟨k, φ, h, hX⟩
    obtain ⟨U, hU, hpU, h1⟩ := (isAdaptedChart_iff_exists_restr hf h.toIsCentredChart).1 h
    refine ⟨k, φ.restr U, h1, ?_⟩
    filter_upwards [φ.open_source.mem_nhds h.mem_source] with x hx
    rw [linField_eq]
    exact hX.mfderiv_apply x hx

/-- A Morse chart is adapted. -/
private theorem isAdaptedChart_of_isMorseChart
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (h : Published2.Morse.IsMorseChart (𝓡 n) f p k φ) :
    Published2.Morse.IsAdaptedChart (𝓡 n) f p k φ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ φ.target := by
    rw [← h.apply_eq_zero]
    exact φ.map_source h.mem_source
  have e : f ∘ φ.symm =ᶠ[𝓝 0] fun v => f p + ∑ i, Canon.morseSign k i * v i ^ 2 := by
    filter_upwards [φ.open_target.mem_nhds h0] with y hy
    rw [Function.comp_apply, h.apply_eq _ (φ.map_target hy), φ.right_inv hy, ← morseForm_eq]
    rfl
  have h1 (i : Fin n) (t : ℝ) :
      HasDerivAt (fun t => Canon.morseSign k i * t ^ 2) (Canon.morseSign k i * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (Canon.morseSign k i)
  have h2 (i : Fin n) (t : ℝ) :
      HasDerivAt (fun t => Canon.morseSign k i * (2 * t)) (Canon.morseSign k i * 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).const_mul (Canon.morseSign k i)
  have h3 : (fderiv ℝ fun v : EuclideanSpace ℝ (Fin n) =>
      f p + ∑ i, Canon.morseSign k i * v i ^ 2) =
        fderiv ℝ fun v => ∑ i, Canon.morseSign k i * v i ^ 2 := funext fun v => fderiv_const_add _
  refine ⟨h.toIsCentredChart, h.index_le, ?_, fun v => ?_⟩
  · have := HandleCalculus.fderiv_comp_symm_eq_zero_iff
      (isCentredChart_iff.1 h.toIsCentredChart).1 hf h.mem_source
    refine this.2 ?_
    rw [h.apply_eq_zero, e.fderiv_eq, h3,
      (Published2.Morse.hasFDerivAt_sum_coord (x := 0) (h := fun i t => Canon.morseSign k i * t ^ 2)
        (h' := fun i t => Canon.morseSign k i * (2 * t)) fun i => h1 i _).fderiv]
    simp
  · rw [e.fderiv.fderiv_eq, h3, Published2.Morse.fderiv_fderiv_sum_coord h1 h2, ← morseForm_eq,
      Canon.morseForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- A field in standard form together with the function is adapted. -/
theorem isAdaptedAt_of_isStandardAt (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {X : M → EuclideanSpace ℝ (Fin n)} (h : Published2.Morse.IsStandardAt (𝓡 n) f X p) :
    HandleCalculus.IsAdaptedAt f X p := by
  obtain ⟨m, k, φ, h1, h2⟩ := h
  obtain rfl := eq_of_isCentredChart h1.toIsCentredChart
  exact (isAdaptedAt_iff hf).2 ⟨k, φ, isAdaptedChart_of_isMorseChart hf h1, h2⟩

/-- **An adapted field need not be in standard form together with the function**: on the line the
field `x` is adapted to `x² + x³` at the origin, but no chart in which it is linear takes this
function to `± x²`. -/
theorem exists_isAdaptedAt_and_not_isStandardAt :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f ∧
      HandleCalculus.IsAdaptedAt f (fun x => x) 0 ∧
        ¬ Published2.Morse.IsStandardAt (𝓡 1) f (fun x : EuclideanSpace ℝ (Fin 1) => x) 0 := by
  have h1 (i : Fin 1) (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 + t ^ 3) (2 * t + 3 * t ^ 2) t := by
    simpa using (hasDerivAt_pow 2 t).fun_add (hasDerivAt_pow 3 t)
  have h2 (i : Fin 1) (t : ℝ) :
      HasDerivAt (fun t : ℝ => 2 * t + 3 * t ^ 2) (2 + 3 * (2 * t)) t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).fun_add ((hasDerivAt_pow 2 t).const_mul 3)
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ∑ i, (x i ^ 2 + x i ^ 3) with hf
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f := by
    refine ContDiff.contMDiff ?_
    fun_prop
  have hD (x : EuclideanSpace ℝ (Fin 1)) : fderiv ℝ f x x = 2 * x 0 ^ 2 + 3 * x 0 ^ 3 := by
    rw [(Published2.Morse.hasFDerivAt_sum_coord (x := x) (h := fun _ t => t ^ 2 + t ^ 3)
      (h' := fun _ t => 2 * t + 3 * t ^ 2) fun i => h1 i _).fderiv]
    simp
    ring
  have hc : Published2.Morse.IsCentredChart (𝓡 1) 0
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 1))) :=
    ⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl⟩
  refine ⟨f, hs, (isAdaptedAt_iff hs).2 ⟨0, OpenPartialHomeomorph.refl _, ⟨hc, zero_le_one, ?_,
    fun v => ?_⟩, hc, zero_le_one, fun x _ => ?_⟩, ?_⟩
  · refine (Published2.Morse.isCriticalPoint_sum_coord_iff (h := fun _ t => t ^ 2 + t ^ 3)
      (h' := fun _ t => 2 * t + 3 * t ^ 2) fun i => h1 i _).2 ?_
    simp
  · have := Published2.Morse.fderiv_fderiv_sum_coord h1 h2 0 v v
    refine this.trans ?_
    simp
    ring
  · refine (DFunLike.congr_fun (mfderiv_id (I := 𝓡 1) (x := x)) x).trans ?_
    simp [Published2.Morse.standardField]
    rfl
  · rintro ⟨m, k, φ, hM, hL⟩
    obtain rfl := eq_of_isCentredChart hM.toIsCentredChart
    have h3 (x : EuclideanSpace ℝ (Fin 1)) (hx : x ∈ φ.source) : fderiv ℝ f x x = 2 * |f x| := by
      have h4 (y : EuclideanSpace ℝ (Fin 1)) (hy : y ∈ φ.source) :
          f y = Canon.morseSign k (0 : Fin 1) * φ y 0 ^ 2 := by
        rw [hM.apply_eq y hy, ← morseForm_eq]
        simp [f, Canon.morseForm]
      have h5 : HasFDerivAt φ (fderiv ℝ φ x) x :=
        ((contMDiffOn_iff_contDiffOn.1 hM.contMDiffOn).contDiffAt
          (φ.open_source.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
      have h6 : fderiv ℝ φ x x = Published2.Morse.standardField k (φ x) := by
        rw [← mfderiv_eq_fderiv]
        exact hL.mfderiv_apply x hx
      have h7 := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp x h5).pow
        2).const_mul (Canon.morseSign k (0 : Fin 1))
      have h8 : f =ᶠ[𝓝 x] fun y => Canon.morseSign k (0 : Fin 1) * φ y 0 ^ 2 :=
        eventually_of_mem (φ.open_source.mem_nhds hx) h4
      have h9 := DFunLike.congr_fun (h8.fderiv_eq.trans h7.fderiv) x
      rw [h9, h4 x hx]
      simp [h6, ← linField_eq, Canon.linField_apply]
      rcases Canon.morseSign_eq_or k (0 : Fin 1) with h | h <;> simp only [h, abs_neg, abs_one] <;>
        ring
    have h4 : ∀ᶠ r : ℝ in 𝓝[>] 0,
        r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ∈ φ.source := by
      have h5 : Continuous fun r : ℝ =>
          r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by fun_prop
      refine (h5.continuousAt.eventually (φ.open_source.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      simpa using hM.mem_source
    obtain ⟨r, hr, hr0⟩ := (h4.and self_mem_nhdsWithin).exists
    have h5 := h3 _ hr
    rw [hD] at h5
    have h6 : 0 < r ^ 3 := pow_pos hr0 3
    simp only [f, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.smul_apply,
      PiLp.single_apply, if_true, smul_eq_mul, mul_one] at h5
    rw [abs_of_pos (by positivity)] at h5
    linarith

end Published2.Links.Morse
