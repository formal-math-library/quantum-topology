/-
Functions of the model carried to a piece of a trisection.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Glued.Field
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Glued.SurfaceField

/-!
# Heights of the pieces

A function of the model is carried by the map of a piece to a function on the piece, smooth with
the same critical points inside it.  At a point of a face off the surface it extends across the
face, and a vector crossing the face which raises the two functions there gives a field doing so
nearby.

## Main results

* `HandleCalculus.Trisect.exists_localInverse_piece`: the inverse of the map of a piece.
* `HandleCalculus.Trisect.contMDiffOn_pieceHeight`, `isCriticalPoint_pieceHeight_iff`.
* `HandleCalculus.Trisect.exists_faceField`: the field near a face.
* `HandleCalculus.Trisect.exists_pos_smul_fderiv_height`: signs fix the derivative at the boundary.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- An injective map of the model is inverted near the image of a point at which it is a local
diffeomorphism by the inverse of the local diffeomorphism. -/
theorem exists_localInverse_piece {k : ℕ} {f : EuclideanSpace ℝ (Fin 4) → M}
    (hfs : ContinuousOn f (Trisection.model k)) (hinj : InjOn f (Trisection.model k))
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ Trisection.model k)
    (hl : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f q) :
    ∃ Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞, q ∈ Φ.source ∧
      EqOn f Φ Φ.source ∧ f q ∈ Φ.target ∧ Φ.toPartialEquiv.symm (f q) = q ∧
      ∀ᶠ y in 𝓝 (f q), y ∈ f '' Trisection.model k →
        invFunOn f (Trisection.model k) y = Φ.toPartialEquiv.symm y := by
  obtain ⟨Φ, hqΦ, he⟩ := hl
  have hfq : f q = Φ.toPartialEquiv q := he hqΦ
  refine ⟨Φ, hqΦ, he, hfq ▸ Φ.map_source hqΦ, by rw [hfq, Φ.left_inv hqΦ], ?_⟩
  have hC : IsClosed (f '' (Trisection.model k \ Φ.source)) :=
    (((Model.isCompact_model _).diff Φ.open_source).image_of_continuousOn
      (hfs.mono sdiff_subset)).isClosed
  have hqC : f q ∉ f '' (Trisection.model k \ Φ.source) := by
    rintro ⟨p, ⟨hp, hpV⟩, hpq⟩
    exact hpV (hinj hp hq hpq ▸ hqΦ)
  filter_upwards [hC.isOpen_compl.mem_nhds hqC] with y hy hyI
  obtain ⟨r, hr, rfl⟩ := hyI
  have hrs : r ∈ Φ.source := by_contra fun hn => hy ⟨r, ⟨hr, hn⟩, rfl⟩
  rw [hinj.leftInvOn_invFunOn hr, he hrs, Φ.left_inv hrs]

variable {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M} (hT : IsTrisection g k T) {c : Fin 3}
  {f : EuclideanSpace ℝ (Fin 4) → M} (hfs : ContinuousOn f (Trisection.model (k c)))
  (hinj : InjOn f (Trisection.model (k c))) (himg : f '' Trisection.model (k c) = T c)
  (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model (k c) \ f ⁻¹' ⋂ c', T c'))
include hT hfs hinj himg hfl

/-- Inside a piece the inverse of its map is a local diffeomorphism. -/
theorem exists_localInverse_interior {y : M} (hy : y ∈ interior (T c)) :
    ∃ (q : EuclideanSpace ℝ (Fin 4))
      (Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞),
      q ∈ Trisection.model (k c) ∧ f q = y ∧ invFunOn f (Trisection.model (k c)) y = q ∧
      q ∈ Φ.source ∧ EqOn f Φ Φ.source ∧ y ∈ Φ.target ∧
      invFunOn f (Trisection.model (k c)) =ᶠ[𝓝 y] Φ.toPartialEquiv.symm := by
  obtain ⟨q, hq, rfl⟩ := himg.symm.subset (interior_subset hy)
  have hnS : f q ∉ ⋂ c', T c' := fun h => disjoint_left.1
    (hT.disjoint_interior ((by decide : ∀ c : Fin 3, c ≠ c + 1) c)) hy (mem_iInter.1 h _)
  obtain ⟨Φ, hqΦ, he, hqt, -, hev⟩ := exists_localInverse_piece hfs hinj hq (hfl ⟨q, hq, hnS⟩)
  refine ⟨q, Φ, hq, rfl, hinj.leftInvOn_invFunOn hq, hqΦ, he, hqt, ?_⟩
  filter_upwards [hev, isOpen_interior.mem_nhds hy] with z hz hzi
  exact hz (himg.symm.subset (interior_subset hzi))

/-- A function of the model is carried to a function smooth inside the piece. -/
theorem contMDiffOn_pieceHeight {h : EuclideanSpace ℝ (Fin 4) → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y => h (invFunOn f (Trisection.model (k c)) y))
      (interior (T c)) := fun y hy => by
  obtain ⟨q, Φ, -, -, -, -, -, hyt, hev⟩ :=
    exists_localInverse_interior hT hfs hinj himg hfl hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine (hh.contMDiff.contMDiffAt.comp y
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hyt))).congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  exact congrArg h hz

/-- The critical points of a carried function are the images of those in the model. -/
theorem isCriticalPoint_pieceHeight_iff {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hh : ContDiff ℝ ∞ h) {y : M} (hy : y ∈ interior (T c)) :
    IsCriticalPoint (𝓡 4) (fun z => h (invFunOn f (Trisection.model (k c)) z)) y ↔
      fderiv ℝ h (invFunOn f (Trisection.model (k c)) y) = 0 := by
  obtain ⟨q, Φ, -, hfq, hinv, hqΦ, he, -, hev⟩ :=
    exists_localInverse_interior hT hfs hinj himg hfl hy
  set H := fun z => h (invFunOn f (Trisection.model (k c)) z) with hH
  have hHd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) H y :=
    ((contMDiffOn_pieceHeight hT hfs hinj himg hfl hh).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt (by simp)
  have hΦq : Φ.toPartialEquiv q = y := (he hqΦ).symm.trans hfq
  have hl : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Φ q := ⟨Φ, hqΦ, fun _ _ => rfl⟩
  have heq : H ∘ Φ =ᶠ[𝓝 q] h := by
    filter_upwards [Φ.open_source.mem_nhds hqΦ,
      (Φ.toOpenPartialHomeomorph.continuousAt hqΦ).preimage_mem_nhds
        (hΦq.symm ▸ hev : {z | _} ∈ 𝓝 (Φ.toPartialEquiv q))] with z hz hz'
    exact congrArg h (hz'.trans (Φ.left_inv hz))
  have hd : ∀ w, fderiv ℝ h q w =
      differential (𝓡 4) 𝓘(ℝ, ℝ) H y (mfderiv (𝓡 4) (𝓡 4) Φ q w) := fun w => by
    rw [← heq.fderiv_eq]
    have := fderiv_comp_apply_differential (G := H) (φ := Φ) (z := q) (by rw [hΦq]; exact hHd)
      (hl.contMDiffAt.mdifferentiableAt (by simp)) w
    rwa [hΦq] at this
  rw [hinv]
  constructor
  · intro hc
    ext w
    rw [hd w]
    exact DFunLike.congr_fun (hc.2 : differential (𝓡 4) 𝓘(ℝ, ℝ) H y = 0) _
  · intro h0
    refine ⟨hHd, ContinuousLinearMap.ext fun v => ?_⟩
    obtain ⟨w, hw⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
    have hw' : mfderiv (𝓡 4) (𝓡 4) Φ q w = v := hw
    have := hd w
    rw [hw', h0] at this
    exact this.symm

omit hT hfs hinj himg hfl [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The derivative of a function which is not positive on the model and vanishes at a point of
its boundary is there a non-negative multiple of that of the height. -/
theorem exists_pos_smul_fderiv_height {k : ℕ} {q : EuclideanSpace ℝ (Fin 4)}
    (hq : Model.height k q = 0) {G : EuclideanSpace ℝ (Fin 4) → ℝ} (hG : DifferentiableAt ℝ G q)
    (hG0 : G q = 0) (hle : ∀ᶠ z in 𝓝 q, z ∈ Trisection.model k → G z ≤ 0)
    (hne : fderiv ℝ G q ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w, fderiv ℝ G q w = μ * fderiv ℝ (Model.height k) q w := by
  set D := fderiv ℝ (Model.height k) q
  obtain ⟨v₀, hv₀⟩ : ∃ v, D v < 0 := by
    obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra! h
      exact Model.fderiv_height_ne_zero hq (ContinuousLinearMap.ext h)
    rcases hv.lt_or_gt with h | h
    · exact ⟨v, h⟩
    · exact ⟨-v, by simpa using h⟩
  have hlt : ∀ v, D v < 0 → fderiv ℝ G q v ≤ 0 := fun v hv => by
    have hd : HasDerivAt (fun t : ℝ => Model.height k (q + t • v)) (D v) 0 :=
      ((Model.contDiff_height k).differentiable (by simp) q).hasFDerivAt.hasLineDerivAt v
    have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, Model.height k (q + t • v) < 0 := by
      filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t ht => (mem_Ioi.1 ht).ne')).eventually
          (eventually_lt_nhds hv), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      simp only [slope_def_field, zero_smul, add_zero, hq, sub_zero] at ht
      exact (div_neg_iff.1 ht).resolve_left (fun h => absurd h.2 (not_lt.2 ht0.le)) |>.1
    have hlim : Tendsto (fun t : ℝ => q + t • v) (𝓝[>] 0) (𝓝 q) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 q
        (by simp)).mono_left nhdsWithin_le_nhds
    have := nonneg_of_eventually_nonneg_line hG.neg (by simp [hG0]) (v := v) (by
      filter_upwards [hlim.eventually hle, hneg] with t ht ht'
      simpa using ht (Model.mem_model_iff.2 ht'.le))
    rw [fderiv_neg] at this
    simpa using this
  have hker : ∀ v, D v = 0 → fderiv ℝ G q v ≤ 0 := fun v hv => by
    refine le_of_not_gt fun hpos => ?_
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 < s ∧ 0 < fderiv ℝ G q v + s * fderiv ℝ G q v₀ := by
      refine ⟨fderiv ℝ G q v / (2 * (|fderiv ℝ G q v₀| + 1)), by positivity, ?_⟩
      have h1 := neg_abs_le (fderiv ℝ G q v₀)
      have h2 : fderiv ℝ G q v / (2 * (|fderiv ℝ G q v₀| + 1)) * (2 * (|fderiv ℝ G q v₀| + 1)) =
          fderiv ℝ G q v := div_mul_cancel₀ _ (by positivity)
      have h3 : 0 ≤ fderiv ℝ G q v / (2 * (|fderiv ℝ G q v₀| + 1)) := by positivity
      nlinarith
    have := hlt (v + s • v₀) (by
      rw [map_add, map_smul, hv, zero_add, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hs hv₀)
    rw [map_add, map_smul, smul_eq_mul] at this
    linarith
  have hker0 : ∀ v, D v = 0 → fderiv ℝ G q v = 0 := fun v hv => le_antisymm (hker v hv) (by
    have := hker (-v) (by rw [map_neg, hv, neg_zero])
    rw [map_neg] at this
    linarith)
  obtain ⟨μ, hμ⟩ : ∃ μ, fderiv ℝ G q v₀ = μ * D v₀ :=
    ⟨fderiv ℝ G q v₀ / D v₀, (div_mul_cancel₀ _ hv₀.ne).symm⟩
  have hall : ∀ w, fderiv ℝ G q w = μ * D w := fun w => by
    have := hker0 (w - (D w / D v₀) • v₀) (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀.ne, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, hμ] at this
    field_simp [hv₀.ne] at this
    linarith
  refine ⟨μ, lt_of_le_of_ne ?_ fun h0 => hne (ContinuousLinearMap.ext fun w => ?_), hall⟩
  · have := hlt v₀ hv₀
    rw [hμ] at this
    nlinarith
  · simp [hall w, ← h0]

omit hT hfs hinj himg hfl in
/-- A vector which crosses a face and raises the functions of the two pieces beside it gives a
field with these properties near the point. -/
theorem exists_faceField {u : Fin 3 → M → ℝ} (hu : IsFaceFunctions T u) (hT : IsTrisection g k T)
    {f : Fin 3 → EuclideanSpace ℝ (Fin 4) → M}
    (hfs : ∀ c, ContinuousOn (f c) (Trisection.model (k c)))
    (hinj : ∀ c, InjOn (f c) (Trisection.model (k c)))
    (himg : ∀ c, f c '' Trisection.model (k c) = T c)
    (hfl : ∀ c, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (f c)
      (Trisection.model (k c) \ f c ⁻¹' ⋂ c', T c'))
    {h : Fin 3 → EuclideanSpace ℝ (Fin 4) → ℝ} (hh : ∀ c, ContDiff ℝ ∞ (h c))
    {c : Fin 3} {x : M} (hx : x ∈ T (c + 2) ∩ T c) (hxS : x ∉ ⋂ d, T d)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : 0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) x v)
    (hvh : ∀ d, ∀ q ∈ Trisection.model (k d), f d q = x → ∀ w,
      mfderiv (𝓡 4) (𝓡 4) (f d) q w = v → 0 < fderiv ℝ (h d) q w) :
    ∃ N ∈ 𝓝 x, ∃ V : (y : M) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) N ∧
      ∀ y ∈ N, 0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y (V y) ∧
        ∀ d, y ∈ interior (T d) → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
          (fun y => h d (invFunOn (f d) (Trisection.model (k d)) y)) y (V y) := by
  set χ := chartAt (EuclideanSpace ℝ (Fin 4)) x
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hxχ : x ∈ χ.source := mem_chart_source _ x
  obtain ⟨V, hV, hVd⟩ := exists_chartField hχ
    (v := fun _ => differential (𝓡 4) (𝓡 4) χ x v) contDiff_const
  have hVx : V x = v := by
    have hb : Injective (differential (𝓡 4) (𝓡 4) χ x) :=
      (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
        ⟨(contMDiffOn_of_mem_maximalAtlas hχ).mdifferentiableOn (by simp),
          (contMDiffOn_symm_of_mem_maximalAtlas hχ).mdifferentiableOn (by simp)⟩ hxχ).1
    exact hb (hVd x hxχ).1
  -- the rate of a smooth function along the field is continuous at the point
  have hcont : ∀ G : M → ℝ, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ G x →
      ContinuousAt (fun y => differential (𝓡 4) 𝓘(ℝ, ℝ) G y (V y)) x := fun G hG => by
    obtain ⟨W, hW, hGW⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := (1 : ℕ∞)) (by simp)).1
      (hG.of_le (by simp))
    obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.1 hW
    have hGO : ContDiffOn ℝ 1 (G ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' O) :=
      contMDiffOn_iff_contDiffOn.1 ((hGW.mono hOW).comp ((contMDiffOn_symm_of_mem_maximalAtlas
        (I := 𝓡 4) (n := ∞) hχ).of_le (by simp) |>.mono inter_subset_left) fun z hz => hz.2)
    have hop : IsOpen (χ.target ∩ χ.symm ⁻¹' O) := χ.isOpen_inter_preimage_symm hO
    have hmem : χ x ∈ χ.target ∩ χ.symm ⁻¹' O :=
      ⟨χ.map_source hxχ, by rw [mem_preimage, χ.left_inv hxχ]; exact hxO⟩
    refine (((hGO.fderiv_of_isOpen hop (m := 0) (by simp)).continuousOn.continuousAt
      (hop.mem_nhds hmem)).comp (χ.continuousAt hxχ) |>.clm_apply
        (continuousAt_const (y := differential (𝓡 4) (𝓡 4) χ x v))).congr ?_
    filter_upwards [χ.open_source.mem_nhds hxχ, hO.mem_nhds hxO] with y hy hyO
    exact ((hVd y hy).2 G (((hGW.mono hOW).contMDiffAt
      (hO.mem_nhds hyO)).mdifferentiableAt (by simp))).symm
  have hsign : ∀ᶠ y in 𝓝 x, 0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y (V y) := by
    have := (continuousAt_const (y := crossSign c)).mul (hcont (u c) (hu.contMDiff c x))
    refine this.eventually (eventually_gt_nhds ?_)
    show 0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) x (V x)
    rw [hVx]
    exact hv
  have hrise : ∀ d, ∀ᶠ y in 𝓝 x, y ∈ interior (T d) → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ)
      (fun y => h d (invFunOn (f d) (Trisection.model (k d)) y)) y (V y) := fun d => by
    by_cases hxd : x ∈ T d
    swap
    · filter_upwards [(hT.isClosed_piece d).isOpen_compl.mem_nhds hxd] with y hy hyi
      exact absurd (interior_subset hyi) hy
    obtain ⟨q, hq, rfl⟩ := (himg d).symm.subset hxd
    obtain ⟨Φ, hqΦ, he, hqt, hsymm, hev⟩ :=
      exists_localInverse_piece (hfs d) (hinj d) hq (hfl d ⟨q, hq, hxS⟩)
    set E : M → ℝ := fun y => h d (Φ.toPartialEquiv.symm y)
    have hE : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ E (f d q) := (hh d).contMDiff.contMDiffAt.comp _
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hqt))
    have hfe : f d =ᶠ[𝓝 q] Φ := eventually_of_mem (Φ.open_source.mem_nhds hqΦ) fun z hz => he hz
    have hld : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (f d) q := ⟨Φ, hqΦ, he⟩
    obtain ⟨w, hw⟩ := (hld.mfderivToContinuousLinearEquiv (by simp)).surjective v
    have hw' : mfderiv (𝓡 4) (𝓡 4) (f d) q w = v := hw
    have hEq : E ∘ f d =ᶠ[𝓝 q] h d := by
      filter_upwards [Φ.open_source.mem_nhds hqΦ] with z hz
      exact congrArg (h d) ((congrArg Φ.toPartialEquiv.symm (he hz)).trans (Φ.left_inv hz))
    have hpos : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) E (f d q) (V (f d q)) := by
      have h1 := fderiv_comp_apply_differential (φ := f d) (z := q) (G := E)
        (hE.mdifferentiableAt (by simp)) (hld.contMDiffAt.mdifferentiableAt (by simp)) w
      rw [hEq.fderiv_eq] at h1
      rw [hVx]
      refine lt_of_lt_of_eq (hvh d q hq rfl w hw') (h1.trans ?_)
      exact congrArg (differential (𝓡 4) 𝓘(ℝ, ℝ) E (f d q)) hw'
    filter_upwards [(hcont E hE).eventually (eventually_gt_nhds hpos), hev.eventually_nhds]
      with y hy hyev hyi
    have : (fun y => h d (invFunOn (f d) (Trisection.model (k d)) y)) =ᶠ[𝓝 y] E := by
      filter_upwards [hyev, isOpen_interior.mem_nhds hyi] with z hz hzi
      exact congrArg (h d) (hz ((himg d).symm.subset (interior_subset hzi)))
    rw [differential, this.mfderiv_eq]
    exact hy
  refine ⟨_, Filter.inter_mem (χ.open_source.mem_nhds hxχ)
    (hsign.and (eventually_all.2 hrise)), V, hV.mono inter_subset_left, fun y hy => hy.2⟩

end HandleCalculus.Trisect

end
