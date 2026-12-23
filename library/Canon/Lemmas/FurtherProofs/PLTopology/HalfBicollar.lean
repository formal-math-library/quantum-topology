import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts

/-!
# Half bicollars

Let a part of a compact piecewise-linear manifold be fibred in intervals that start on the boundary,
and let it be a neighbourhood of the points below the upper ends of these intervals.  Pushing the
intervals into their upper halves embeds the manifold in itself and leaves a collar free.

## Main definitions

* `PLTopology.HalfBicollar M`: the inner halves of bicollars of parts of the boundary of `M`.
* `PLTopology.HalfBicollar.push`, `PLTopology.HalfBicollar.collar`: the manifold is pushed inwards,
  and the collar that becomes free.
* `PLTopology.HalfBicollar.map`, `PLTopology.HalfBicollar.restrict`: images under homeomorphisms,
  and restrictions to smaller manifolds.
* `PLTopology.HalfBicollar.IsAbove`: pushing moves the manifold above a level of a function.

## Main results

* `PLTopology.HalfBicollar.isCover`: the pushed manifold and the collar cover the manifold.
-/

open Set Topology PLBlob
open scoped Manifold

noncomputable section

namespace PLTopology

/-- A map is piecewise linear if its restrictions to two closed sets that cover the source are. -/
theorem isPL_of_isClosed_union {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] {P A B : Set V} {Q : Set W}
    {f : P → Q} (hA : IsClosed A) (hB : IsClosed B) (hAP : A ⊆ P) (hBP : B ⊆ P) (hAB : P ⊆ A ∪ B)
    (hfA : IsPL (f ∘ inclusion hAP)) (hfB : IsPL (f ∘ inclusion hBP)) : IsPL f := by
  obtain ⟨F, hF⟩ := exists_extension f
  have key {C : Set V} (hC : IsClosed C) (hCP : C ⊆ P) (h : IsPL (f ∘ inclusion hCP)) (x : V) :
      ∃ U ∈ 𝓝 x, IsClosed U ∧ IsPLOn F (U ∩ C) := by
    obtain ⟨U, hU, h'⟩ : ∃ U ∈ 𝓝 x, IsPLOn F (U ∩ C) := by
      by_cases hx : x ∈ C
      · obtain ⟨U, hU, h'⟩ := (isPL_iff_isPLOn fun y : C ↦ hF ⟨y, hCP y.2⟩).1 h x hx
        obtain ⟨O, hO, hOU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
        exact ⟨O, hO, h'.mono hOU⟩
      · refine ⟨Cᶜ, hC.isOpen_compl.mem_nhds hx, ?_⟩
        rw [compl_inter_self]
        exact ⟨continuousOn_empty F, ∅, fun _ h ↦ h.elim⟩
    obtain ⟨O, hO, hOc, hOU⟩ := exists_mem_nhds_isClosed_subset hU
    exact ⟨O, hO, hOc, h'.mono (inter_subset_inter_left C hOU)⟩
  refine (isPL_iff_isPLOn hF).2 fun x _ ↦ ?_
  obtain ⟨U, hU, hUc, hFU⟩ := key hA hAP hfA x
  obtain ⟨O, hO, hOc, hFO⟩ := key hB hBP hfB x
  refine ⟨U ∩ O ∩ P, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hU hO))
    self_mem_nhdsWithin, (hFU.union (hUc.inter hA) (hOc.inter hB) hFO).mono fun y hy ↦ ?_⟩
  exact (hAB hy.2).imp (⟨hy.1.1, ·⟩) (⟨hy.1.2, ·⟩)

variable {k : ℕ} {M : Manifold (k + 1)}

theorem mem_rim_iff {m : M} :
    m ∈ M.rim ↔ (m : Fin M.ambientDim → ℝ) ∈ boundarySet (k + 1) M.carrier :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨(⟨m, h⟩ : boundarySet (k + 1) M.carrier), rfl⟩⟩

/-- Homeomorphisms carry boundary points to boundary points. -/
theorem mem_rim_homeo_iff {M' : Manifold (k + 1)} (e : M.Homeo M') {m : M} :
    e m ∈ M'.rim ↔ m ∈ M.rim := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨Manifold.Homeo.boundary e.symm b, (congrArg e.symm hb).trans (e.symm_apply_apply m)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨Manifold.Homeo.boundary e b, rfl⟩

/-- If an embedded manifold of the same dimension is a neighbourhood of one of its boundary points,
then this is a boundary point. -/
theorem mem_rim_of_mem_nhds {L : Manifold (k + 1)} {i : L → M} (hi : IsPL i)
    (hinj : Function.Injective i) {l : L} (h : range i ∈ 𝓝 (i l)) (hl : l ∈ L.rim) :
    i l ∈ M.rim := by
  obtain ⟨e, he⟩ := exists_plHomeo_range hi hinj
  exact mem_rim_iff.2 ((mem_boundarySet_iff_of_sameGerm (sameGerm_iff.2 ⟨_, subset_rfl, _,
    Subtype.coe_image_subset _ _, self_mem_nhdsWithin, mem_nhds_subtype_iff_nhdsWithin.1 h, e,
      l.2, he l⟩)).1 (mem_rim_iff.1 hl))

variable (M) in
/-- The inner half of a bicollar of a part of the boundary of `M`. -/
structure HalfBicollar where
  /-- The part of the boundary. -/
  seam : Manifold k
  /-- The lengths of the intervals. -/
  height : seam → ℝ
  isPL_height : PL.IsPLMap 𝓘(ℝ, ℝ) height
  height_eq_zero : ∀ y ∈ seam.rim, height y = 0
  height_pos : ∀ y ∉ seam.rim, 0 < height y
  /-- The part of `M` that is fibred in intervals. -/
  body : Manifold (k + 1)
  /-- The inclusion of the fibred part. -/
  incl : body → M
  isPL_incl : IsPL incl
  incl_injective : Function.Injective incl
  /-- The projection to the part of the boundary. -/
  proj : body → seam
  /-- The coordinates of the fibred part. -/
  chart : PLHomeo body.carrier {p : (Fin seam.ambientDim → ℝ) × ℝ |
    ∃ h : p.1 ∈ seam.carrier, p.2 ∈ Icc 0 (height ⟨p.1, h⟩)}
  chart_fst : ∀ d, (chart d).1.1 = proj d
  mem_rim : ∀ d, (chart d).1.2 = 0 → d ∈ body.rim
  incl_mem_rim : ∀ d, (chart d).1.2 = 0 → incl d ∈ M.rim
  eq_of_incl_mem_rim : ∀ d, incl d ∈ M.rim → (chart d).1.2 ≠ 0 → (chart d).1.2 = height (proj d)
  isClosed_top : IsClosed {m | ∀ d, incl d = m → (chart d).1.2 = height (proj d)}

namespace HalfBicollar

variable (H : HalfBicollar M)

/-- The height above the boundary. -/
def level (d : H.body) : ℝ := (H.chart d).1.2

theorem level_mem (d : H.body) : H.level d ∈ Icc 0 (H.height (H.proj d)) := by
  obtain ⟨h, hd⟩ := (H.chart d).2
  have : H.proj d = ⟨_, h⟩ := Subtype.ext (H.chart_fst d).symm
  rwa [this]

theorem height_nonneg (y : H.seam) : 0 ≤ H.height y := by
  by_cases hy : y ∈ H.seam.rim
  · exact (H.height_eq_zero y hy).ge
  · exact (H.height_pos y hy).le

/-- The point above a point of the seam at a given height. -/
def point (y : H.seam) (s : ℝ) (hs : s ∈ Icc 0 (H.height y)) : H.body :=
  H.chart.symm ⟨(y, s), y.2, hs⟩

variable {H}

@[simp] theorem proj_point {y : H.seam} {s : ℝ} (hs : s ∈ Icc 0 (H.height y)) :
    H.proj (H.point y s hs) = y :=
  Subtype.ext (by simp [← H.chart_fst, point])

@[simp] theorem level_point {y : H.seam} {s : ℝ} (hs : s ∈ Icc 0 (H.height y)) :
    H.level (H.point y s hs) = s := by
  simp [level, point]

theorem ext {d d' : H.body} (h : H.proj d = H.proj d') (h' : H.level d = H.level d') : d = d' :=
  EquivLike.injective H.chart (Subtype.ext (Prod.ext
    ((H.chart_fst d).trans ((congrArg Subtype.val h).trans (H.chart_fst d').symm)) h'))

variable (H)

/-! ### Moving points along the intervals -/

theorem half_mem (d : H.body) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    (H.height (H.proj d) + c * H.level d) / 2 ∈ Icc 0 (H.height (H.proj d)) := by
  obtain ⟨h0, h1⟩ := H.level_mem d
  constructor <;> nlinarith [hc.1, hc.2]

/-- The point on the same interval with height `(h + c s) / 2`, where `h` is the length of the
interval and `s` the old height. -/
def move (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) (d : H.body) : H.body :=
  H.point (H.proj d) _ (H.half_mem d hc)

variable {c : ℝ} {hc : c ∈ Icc (-1 : ℝ) 1}

@[simp] theorem proj_move (d : H.body) : H.proj (H.move c hc d) = H.proj d := proj_point _

@[simp] theorem level_move (d : H.body) :
    H.level (H.move c hc d) = (H.height (H.proj d) + c * H.level d) / 2 := level_point _

theorem isPL_move : IsPL (H.move c hc) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin H.seam.ambientDim → ℝ) → ℝ, ∀ y : H.seam, Φ y = H.height y :=
    ⟨Function.extend Subtype.val H.height 0, fun y ↦ Subtype.val_injective.extend_apply _ _ y⟩
  have hΦ' : IsPLOn Φ H.seam.carrier := isPLOn_of_isCompact H.seam.isCompact
    ((isPL_iff_isPLOn (Q := univ) (f := fun y ↦ ⟨H.height y, mem_univ _⟩) hΦ).1 H.isPL_height)
  let fst := ContinuousLinearMap.fst ℝ (Fin H.seam.ambientDim → ℝ) ℝ
  let A : ((Fin H.seam.ambientDim → ℝ) × ℝ) × ℝ →L[ℝ] (Fin H.seam.ambientDim → ℝ) × ℝ :=
    (fst ∘L .fst ℝ _ _).prod ((2⁻¹ : ℝ) • (.snd ℝ _ _ + c • (.snd ℝ _ _ ∘L .fst ℝ _ _)))
  have hF : IsPLOn (fun p ↦ A (p, Φ (fst p)))
      {p | ∃ h : p.1 ∈ H.seam.carrier, p.2 ∈ Icc 0 (H.height ⟨p.1, h⟩)} :=
    (isPLOn_continuousAffineMap A.toContinuousAffineMap univ).comp
      ((isPLOn_continuousAffineMap (.id ℝ _) _).prodMk
        (hΦ'.comp (isPLOn_continuousAffineMap fst.toContinuousAffineMap _)
          fun p hp ↦ hp.1)) (mapsTo_univ _ _)
  have h : IsPL (H.chart ∘ H.move c hc ∘ H.chart.symm) :=
    (isPL_iff_isPLOn (f' := fun p ↦ A (p, Φ (fst p))) fun p ↦ by
      obtain ⟨d, rfl⟩ := EquivLike.surjective H.chart p
      rw [Function.comp_apply, Function.comp_apply, H.chart.symm_apply_apply]
      have h1 := H.chart_fst d
      have h2 : Φ (fst (H.chart d)) = H.height (H.proj d) := (congrArg Φ h1).trans (hΦ _)
      refine Prod.ext ?_ ?_
      · exact h1.trans ((H.chart_fst _).trans (congrArg _ (H.proj_move d))).symm
      · rw [h2]
        exact (mul_comm _ _).trans (H.level_move d).symm).2
      fun _ _ ↦ ⟨_, self_mem_nhdsWithin, hF⟩
  have h' := H.chart.symm.isPL.comp (h.comp H.chart.isPL)
  have heq : H.chart.symm ∘ (H.chart ∘ H.move c hc ∘ H.chart.symm) ∘ H.chart = H.move c hc :=
    funext fun d ↦ by simp
  exact heq ▸ h'

/-! ### Pushing the manifold inwards -/

open Classical in
/-- The map that pushes the intervals into their upper halves. -/
def push (m : M) : M :=
  if h : ∃ d, H.incl d = m then H.incl (H.move 1 (by norm_num) h.choose) else m

/-- The collar that becomes free by pushing, upside down. -/
def collar (d : H.body) : M := H.incl (H.move (-1) (by norm_num) d)

theorem push_incl (d : H.body) : H.push (H.incl d) = H.incl (H.move 1 (by norm_num) d) := by
  have h : ∃ d', H.incl d' = H.incl d := ⟨d, rfl⟩
  rw [push, dif_pos h, H.incl_injective h.choose_spec]

theorem push_of_notMem {m : M} (h : m ∉ range H.incl) : H.push m = m := dif_neg h

theorem push_of_eq {d : H.body} (h : H.level d = H.height (H.proj d)) :
    H.push (H.incl d) = H.incl d := by
  rw [push_incl, ext (H.proj_move d) (by rw [level_move, h]; ring)]

theorem isPL_push : IsPL H.push := by
  obtain ⟨e, he⟩ := exists_plHomeo_range H.isPL_incl H.incl_injective
  have hB : IsClosed (Subtype.val '' {m | ∀ d, H.incl d = m → H.level d = H.height (H.proj d)} :
      Set (Fin M.ambientDim → ℝ)) :=
    (H.isClosed_top.isCompact.image continuous_subtype_val).isClosed
  refine isPL_of_isClosed_union
    ((isCompact_range H.isPL_incl.continuous).image continuous_subtype_val).isClosed hB
    (Subtype.coe_image_subset _ _) (Subtype.coe_image_subset _ _) (fun m hm ↦ ?_) ?_ ?_
  · by_cases h : (⟨m, hm⟩ : M) ∈ range H.incl
    · exact .inl ⟨_, h, rfl⟩
    · exact .inr ⟨⟨m, hm⟩, fun d hd ↦ absurd ⟨d, hd⟩ h, rfl⟩
  · have h : H.push ∘ inclusion (Subtype.coe_image_subset _ _) =
        H.incl ∘ H.move 1 (by norm_num) ∘ e.symm := funext fun p ↦ by
      obtain ⟨d, rfl⟩ := EquivLike.surjective e p
      have hd : inclusion (Subtype.coe_image_subset _ _) (e d) = H.incl d := Subtype.ext (he d)
      rw [Function.comp_apply, hd, push_incl, Function.comp_apply, Function.comp_apply,
        e.symm_apply_apply]
    exact h ▸ H.isPL_incl.comp (H.isPL_move.comp e.symm.isPL)
  · refine (isPL_iff_val fun p ↦ ?_).1 (isPL_inclusion (Subtype.coe_image_subset _ _))
    obtain ⟨_, m, hm, rfl⟩ := p
    refine congrArg Subtype.val (?_ : m = H.push m)
    by_cases h : m ∈ range H.incl
    · obtain ⟨d, rfl⟩ := h
      exact (H.push_of_eq (hm d rfl)).symm
    · exact (H.push_of_notMem h).symm

theorem isPL_collar : IsPL H.collar := H.isPL_incl.comp H.isPL_move

theorem push_injective : Function.Injective H.push := by
  have key (m : M) (d : H.body) (h : H.push m = H.push (H.incl d)) : m = H.incl d := by
    rw [push_incl] at h
    by_cases hm : m ∈ range H.incl
    · obtain ⟨d', rfl⟩ := hm
      rw [push_incl] at h
      have h1 := H.incl_injective h
      have h2 : H.proj d' = H.proj d := by simpa using congrArg H.proj h1
      refine congrArg _ (ext h2 ?_)
      have h3 := congrArg H.level h1
      rw [level_move, level_move, h2] at h3
      linarith
    · exact absurd ⟨_, ((H.push_of_notMem hm).symm.trans h).symm⟩ hm
  intro m m' h
  by_cases hm' : m' ∈ range H.incl
  · obtain ⟨d, rfl⟩ := hm'
    exact key m d h
  by_cases hm : m ∈ range H.incl
  · obtain ⟨d, rfl⟩ := hm
    exact (key m' d h.symm).symm
  rwa [push_of_notMem _ hm, push_of_notMem _ hm'] at h

theorem collar_injective : Function.Injective H.collar := H.incl_injective.comp fun d d' h ↦ by
  have h1 : H.proj d = H.proj d' := by simpa using congrArg H.proj h
  have h2 := congrArg H.level h
  rw [level_move, level_move, h1] at h2
  exact ext h1 (by linarith)

/-- The pushed manifold consists of the upper halves of the intervals and of all other points. -/
theorem mem_range_push_iff {m : M} :
    m ∈ range H.push ↔ ∀ d, H.incl d = m → H.height (H.proj d) ≤ 2 * H.level d := by
  constructor
  · rintro ⟨m, rfl⟩ d hd
    by_cases hm : m ∈ range H.incl
    · obtain ⟨d', rfl⟩ := hm
      rw [push_incl] at hd
      rw [H.incl_injective hd, proj_move, level_move]
      linarith [(H.level_mem d').1]
    · exact absurd ⟨d, hd.trans (H.push_of_notMem hm)⟩ hm
  · intro h
    by_cases hm : m ∈ range H.incl
    · obtain ⟨d, rfl⟩ := hm
      refine ⟨H.incl (H.point (H.proj d) (2 * H.level d - H.height (H.proj d))
        (mem_Icc.2 ⟨sub_nonneg.2 (h d rfl), by linarith [(H.level_mem d).2]⟩)), ?_⟩
      rw [push_incl]
      exact congrArg H.incl (ext (by simp) (by rw [level_move, level_point, proj_point]; ring))
    · exact ⟨m, H.push_of_notMem hm⟩

/-- The collar consists of the lower halves of the intervals. -/
theorem mem_range_collar_iff {m : M} :
    m ∈ range H.collar ↔ ∃ d, H.incl d = m ∧ 2 * H.level d ≤ H.height (H.proj d) := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨_, rfl, ?_⟩
    rw [proj_move, level_move]
    linarith [(H.level_mem d).1]
  · rintro ⟨d, rfl, h⟩
    refine ⟨H.point (H.proj d) (H.height (H.proj d) - 2 * H.level d)
      (mem_Icc.2 ⟨sub_nonneg.2 h, by linarith [(H.level_mem d).1]⟩), ?_⟩
    exact congrArg H.incl (ext (by simp) (by rw [level_move, level_point, proj_point]; ring))

/-! ### The seam -/

theorem zero_mem (y : H.seam) : (0 : ℝ) ∈ Icc 0 (H.height y) := left_mem_Icc.2 (H.height_nonneg y)

/-- The inclusion of the seam in the fibred part. -/
def foot (y : H.seam) : H.body := H.point y 0 (H.zero_mem y)

@[simp] theorem proj_foot (y : H.seam) : H.proj (H.foot y) = y := proj_point _

@[simp] theorem level_foot (y : H.seam) : H.level (H.foot y) = 0 := level_point _

theorem isPL_foot : IsPL H.foot := by
  let f (y : H.seam) : {p : (Fin H.seam.ambientDim → ℝ) × ℝ |
    ∃ h : p.1 ∈ H.seam.carrier, p.2 ∈ Icc 0 (H.height ⟨p.1, h⟩)} := ⟨(y, 0), y.2, H.zero_mem y⟩
  have hf : IsPL f := isPL_of_affine (by fun_prop)
    ((AffineMap.id ℝ _).prod (AffineMap.const ℝ _ 0)) fun y ↦ rfl
  exact H.chart.symm.isPL.comp hf

/-- The inclusion of the seam in the boundary of `M`. -/
def base (y : H.seam) : M.boundary := (H.incl_mem_rim (H.foot y) (H.level_foot y)).choose

/-- The inclusion of the seam in the boundary of the fibred part. -/
def bottom (y : H.seam) : H.body.boundary := (H.mem_rim (H.foot y) (H.level_foot y)).choose

theorem incl_base (y : H.seam) : M.incl (H.base y) = H.incl (H.foot y) :=
  (H.incl_mem_rim (H.foot y) (H.level_foot y)).choose_spec

theorem incl_bottom (y : H.seam) : H.body.incl (H.bottom y) = H.foot y :=
  (H.mem_rim (H.foot y) (H.level_foot y)).choose_spec

/-- The pushed manifold and the collar cover the manifold. -/
theorem isCover : IsCover H.push H.collar H.base H.bottom where
  isPL_left := H.isPL_push
  isPL_right := H.isPL_collar
  injective_left := H.push_injective
  injective_right := H.collar_injective
  mem_or_mem m := by
    by_contra! h
    rw [mem_range_push_iff, mem_range_collar_iff] at h
    push Not at h
    obtain ⟨⟨d, hd, h1⟩, h2⟩ := h
    exact lt_asymm h1 (h2 d hd)
  isPL_seam_left := (isPL_iff_val fun y ↦ congrArg Subtype.val (H.incl_base y).symm).1
    (H.isPL_incl.comp H.isPL_foot)
  isPL_seam_right := (isPL_iff_val fun y ↦ congrArg Subtype.val (H.incl_bottom y).symm).1
    H.isPL_foot
  seam_left_injective y y' h := by
    have := congrArg M.incl h
    rw [incl_base, incl_base] at this
    simpa using congrArg H.proj (H.incl_injective this)
  seam_right_injective y y' h := by
    have := congrArg H.body.incl h
    rw [incl_bottom, incl_bottom] at this
    simpa using congrArg H.proj this
  eq_iff m d := by
    constructor
    · intro h
      have hm : m ∈ range H.incl := by
        by_contra hm
        exact hm ⟨_, ((H.push_of_notMem hm).symm.trans h).symm⟩
      obtain ⟨d', rfl⟩ := hm
      rw [push_incl] at h
      have h1 := H.incl_injective h
      have h2 : H.proj d' = H.proj d := by simpa using congrArg H.proj h1
      have h3 := congrArg H.level h1
      rw [level_move, level_move, h2] at h3
      have h4 := (H.level_mem d).1
      have h5 := (H.level_mem d').1
      refine ⟨H.proj d, ?_, ?_⟩
      · rw [incl_base]
        exact congrArg H.incl (ext (by simpa using h2) (by rw [level_foot]; linarith))
      · rw [incl_bottom]
        exact ext (by simp) (by rw [level_foot]; linarith)
    · rintro ⟨y, rfl, rfl⟩
      rw [incl_base, incl_bottom, push_incl]
      exact congrArg H.incl (ext (by simp) (by simp))

/-- Pushing fixes the boundary points outside the seam. -/
theorem push_boundary {b : M.boundary} (hb : b ∉ range H.base) : H.push (M.incl b) = M.incl b := by
  by_cases hm : M.incl b ∈ range H.incl
  · obtain ⟨d, hd⟩ := hm
    rw [← hd]
    refine H.push_of_eq (H.eq_of_incl_mem_rim d (hd ▸ ⟨b, rfl⟩) fun h0 ↦ hb ⟨H.proj d, ?_⟩)
    exact M.incl_injective ((H.incl_base _).trans
      (.trans (congrArg H.incl (ext (by simp) (by rw [level_foot]; exact h0.symm))) hd))
  · exact H.push_of_notMem hm

/-- The seam is the part of the boundary that lies in the collar. -/
theorem mem_range_base_iff {b : M.boundary} :
    b ∈ range H.base ↔ M.incl b ∈ range H.collar := by
  rw [mem_range_collar_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨H.foot y, (H.incl_base y).symm, by simpa using H.height_nonneg y⟩
  · rintro ⟨d, hd, h⟩
    have h0 : H.level d = 0 := by
      by_contra h0
      have h1 : H.level d = H.height (H.proj d) := H.eq_of_incl_mem_rim d (hd ▸ ⟨b, rfl⟩) h0
      exact h0 (by linarith [(H.level_mem d).1])
    exact ⟨H.proj d, M.incl_injective ((H.incl_base _).trans
      (.trans (congrArg H.incl (ext (by simp) (by rw [level_foot, h0]))) hd))⟩

/-- Pushing fixes the boundary points in the pushed manifold. -/
theorem push_eq_self_of_mem_rim {m : M} (hm : m ∈ M.rim) (h : m ∈ range H.push) :
    H.push m = m := by
  obtain ⟨b, rfl⟩ := hm
  by_cases hb : b ∈ range H.base
  · obtain ⟨y, rfl⟩ := hb
    rw [incl_base] at h ⊢
    have := H.mem_range_push_iff.1 h _ rfl
    rw [proj_foot, level_foot, mul_zero] at this
    exact H.push_of_eq (by rw [level_foot, proj_foot, this.antisymm (H.height_nonneg y)])
  · exact H.push_boundary hb

/-! ### Other manifolds -/

/-- The image of a half bicollar under a homeomorphism. -/
def map {M' : Manifold (k + 1)} (e : M.Homeo M') : HalfBicollar M' where
  __ := H
  incl := e ∘ H.incl
  isPL_incl := e.isPL.comp H.isPL_incl
  incl_injective := (EquivLike.injective e).comp H.incl_injective
  incl_mem_rim d hd := (mem_rim_homeo_iff e).2 (H.incl_mem_rim d hd)
  eq_of_incl_mem_rim d hd := H.eq_of_incl_mem_rim d ((mem_rim_homeo_iff e).1 hd)
  isClosed_top := by
    convert H.isClosed_top.preimage e.symm.isPL.continuous using 1
    ext m
    exact forall_congr' fun d ↦ imp_congr_left ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩

theorem push_map {M' : Manifold (k + 1)} (e : M.Homeo M') (m : M) :
    (H.map e).push (e m) = e (H.push m) := by
  by_cases hm : m ∈ range H.incl
  · obtain ⟨d, rfl⟩ := hm
    rw [push_incl]
    exact (H.map e).push_incl d
  · rw [push_of_notMem _ hm, push_of_notMem]
    rintro ⟨d, hd⟩
    exact hm ⟨d, EquivLike.injective e hd⟩

theorem mem_range_push_map_iff {M' : Manifold (k + 1)} (e : M.Homeo M') {m : M} :
    e m ∈ range (H.map e).push ↔ m ∈ range H.push := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := EquivLike.surjective e x
    exact ⟨x, EquivLike.injective e ((H.push_map e x).symm.trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e x, H.push_map e x⟩

theorem mem_range_collar_map_iff {M' : Manifold (k + 1)} (e : M.Homeo M') {m : M} :
    e m ∈ range (H.map e).collar ↔ m ∈ range H.collar :=
  ⟨fun ⟨d, hd⟩ ↦ ⟨d, EquivLike.injective e hd⟩, fun ⟨d, hd⟩ ↦ ⟨d, congrArg e hd⟩⟩

/-- Pushing moves `M` above the level `β` of the function `h` and fixes the points above the level
`γ`. -/
structure IsAbove (h : M → ℝ) (β γ : ℝ) : Prop where
  mem_range_push_iff : ∀ {m}, m ∈ range H.push ↔ β ≤ h m
  mem_range_collar_iff : ∀ {m}, m ∈ range H.collar ↔ h m ≤ β
  push_eq : ∀ {m}, γ ≤ h m → H.push m = m
  incl_le : ∀ d, h (H.incl d) ≤ γ

variable {H} in
theorem IsAbove.map {h : M → ℝ} {β γ : ℝ} (hH : H.IsAbove h β γ) {M' : Manifold (k + 1)}
    (e : M.Homeo M') : (H.map e).IsAbove (h ∘ e.symm) β γ where
  mem_range_push_iff {m} := by
    obtain ⟨m, rfl⟩ := EquivLike.surjective e m
    rw [mem_range_push_map_iff, hH.mem_range_push_iff, Function.comp_apply, e.symm_apply_apply]
  mem_range_collar_iff {m} := by
    obtain ⟨m, rfl⟩ := EquivLike.surjective e m
    rw [mem_range_collar_map_iff, hH.mem_range_collar_iff, Function.comp_apply, e.symm_apply_apply]
  push_eq {m} hm := by
    obtain ⟨m, rfl⟩ := EquivLike.surjective e m
    rw [Function.comp_apply, e.symm_apply_apply] at hm
    rw [push_map, hH.push_eq hm]
  incl_le d := (congrArg h (e.symm_apply_apply _)).trans_le (hH.incl_le d)

variable {L : Manifold (k + 1)} {i : L → M} (hi : IsPL i) (hinj : Function.Injective i)
  (h : ∀ d, H.incl d ∈ range i)

/-- The inclusion of the fibred part in an embedded manifold that contains it. -/
def lift : H.body → L := (exists_lift hi hinj H.isPL_incl h).choose

theorem isPL_lift : IsPL (H.lift hi hinj h) := (exists_lift hi hinj H.isPL_incl h).choose_spec.1

theorem apply_lift (d : H.body) : i (H.lift hi hinj h d) = H.incl d :=
  (exists_lift hi hinj H.isPL_incl h).choose_spec.2 d

/-- The restriction of a half bicollar to an embedded manifold that contains the fibred part. -/
def restrict : HalfBicollar L where
  __ := H
  incl := H.lift hi hinj h
  isPL_incl := H.isPL_lift hi hinj h
  incl_injective d d' hd := H.incl_injective (by
    rw [← H.apply_lift hi hinj h, hd, H.apply_lift hi hinj h])
  incl_mem_rim d hd := Manifold.mem_range_incl_iff.2 <| mem_boundary_of_injective hi.continuous hinj
    (Manifold.mem_range_incl_iff.1 (H.apply_lift hi hinj h d ▸ H.incl_mem_rim d hd))
  eq_of_incl_mem_rim d hd h0 := by
    by_contra hne
    refine hne (H.eq_of_incl_mem_rim d
      (H.apply_lift hi hinj h d ▸ mem_rim_of_mem_nhds hi hinj ?_ hd) h0)
    rw [H.apply_lift hi hinj h]
    refine Filter.mem_of_superset (H.isClosed_top.isOpen_compl.mem_nhds fun h ↦ hne (h d rfl)) ?_
    intro m hm
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hm
    obtain ⟨d', rfl, -⟩ := hm
    exact h d'
  isClosed_top := by
    convert H.isClosed_top.preimage hi.continuous using 1
    ext l
    refine forall_congr' fun d ↦ imp_congr_left ?_
    rw [← H.apply_lift hi hinj h, hinj.eq_iff]

theorem push_restrict (l : L) : i ((H.restrict hi hinj h).push l) = H.push (i l) := by
  by_cases hl : l ∈ range (H.lift hi hinj h)
  · obtain ⟨d, rfl⟩ := hl
    rw [H.apply_lift hi hinj h, push_incl]
    exact (congrArg i ((H.restrict hi hinj h).push_incl d)).trans (H.apply_lift hi hinj h _)
  · rw [push_of_notMem _ hl, push_of_notMem]
    rintro ⟨d, hd⟩
    exact hl ⟨d, hinj ((H.apply_lift hi hinj h d).trans hd)⟩

theorem collar_restrict (d : H.body) : i ((H.restrict hi hinj h).collar d) = H.collar d :=
  H.apply_lift hi hinj h _

end HalfBicollar

end PLTopology

end
