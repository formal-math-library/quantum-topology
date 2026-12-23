/-
A plane that is boundary parallel in the official sense but not in the sense of the proofs.
-/
import Canon.Bridge.Proofs.Surface.Submanifold
import Canon.Lemmas.Links2.Proofs.ThreeManifold.BoundaryParallel
import Canon.Lemmas.SingularHomology.PathChain
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# A boundary parallel plane without closed product region

The half-space without a line of its boundary plane has two boundary components, both planes. The
plane at height one can be pushed into one of them by an embedded product region, but a product
region with closed image would contain the whole part of the manifold below the plane, and so both
boundary components.

## Main statements

* `Published2.Links.ThreeManifold.exists_isBoundaryParallel_not_isBoundaryParallel`.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Published2.Links.ThreeManifold

/-- A continuous family of increasing maps of the line is an embedding. -/
theorem isEmbedding_of_strictMono {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ → ℝ}
    (hf : Continuous fun p : Y × ℝ => f p.1 p.2) (hm : ∀ y, StrictMono (f y)) :
    IsEmbedding fun p : Y × ℝ => (p.1, f p.1 p.2) := by
  refine ⟨isInducing_iff_nhds.2 fun p => le_antisymm
    (continuous_fst.prodMk hf).continuousAt.tendsto.le_comap ?_, fun p q hpq => ?_⟩
  · have hl : ∀ r, Continuous fun q : Y × ℝ => f q.1 r := fun r =>
      hf.comp (continuous_fst.prodMk continuous_const)
    have ht : Filter.Tendsto (fun p : Y × ℝ => (p.1, f p.1 p.2))
        (Filter.comap (fun p : Y × ℝ => (p.1, f p.1 p.2)) (𝓝 (p.1, f p.1 p.2)))
        (𝓝 (p.1, f p.1 p.2)) := Filter.tendsto_comap
    have h2 : Filter.Tendsto (fun q : Y × ℝ => q.2)
        (Filter.comap (fun p : Y × ℝ => (p.1, f p.1 p.2)) (𝓝 (p.1, f p.1 p.2))) (𝓝 p.2) := by
      refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
      · filter_upwards [ht.eventually ((hl r).continuousAt.eventually_lt
          continuous_snd.continuousAt (hm p.1 hr))] with q hq
        exact (hm q.1).lt_iff_lt.1 hq
      · filter_upwards [ht.eventually (continuous_snd.continuousAt.eventually_lt
          (hl r).continuousAt (hm p.1 hr))] with q hq
        exact (hm q.1).lt_iff_lt.1 hq
    exact Filter.tendsto_id'.1 (((continuous_fst.tendsto _).comp ht).prodMk_nhds h2)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
    refine Prod.ext h1 ((hm q.1).injective ?_)
    simpa only [show p.1 = q.1 from h1] using h2

/-- The closed half-space without the line `z₀ = z₁ = 0` of its boundary plane. -/
def slitHalfSpace : Set (EuclideanHalfSpace 3) := {z | z.1 0 ≠ 0 ∨ z.1 1 ≠ 0}

/-- The plane at height one in the half-space without a boundary line. -/
def heightOnePlane : Set slitHalfSpace := {z | z.1.1 0 = 1}

/-- The point of the half-space without a boundary line with given coordinates. -/
def slitPoint (s a b : ℝ) (hs : 0 ≤ s) (h : s ≠ 0 ∨ a ≠ 0) : slitHalfSpace :=
  ⟨⟨!₂[s, a, b], hs⟩, h⟩

theorem continuous_coord (i : Fin 3) : Continuous fun z : EuclideanHalfSpace 3 => z.1 i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

theorem isOpen_slitHalfSpace : IsOpen slitHalfSpace :=
  (isOpen_ne_fun (continuous_coord 0) continuous_const).union
    (isOpen_ne_fun (continuous_coord 1) continuous_const)

theorem isTopologicalManifold_slitHalfSpace : TopManifold.IsTopologicalManifold 3 slitHalfSpace :=
  TopManifold.isTopologicalManifold_halfSpace.of_isOpen isOpen_slitHalfSpace

theorem mem_boundary_slitHalfSpace_iff (z : slitHalfSpace) :
    z ∈ TopManifold.boundary 3 slitHalfSpace ↔ z.1.1 0 = 0 := by
  rw [TopManifold.boundary_subtype_of_isOpen isOpen_slitHalfSpace, TopManifold.boundary_halfSpace]
  rfl

theorem continuous_slitPoint {X : Type*} [TopologicalSpace X] {s a b : X → ℝ} (hs : Continuous s)
    (ha : Continuous a) (hb : Continuous b) (h0 : ∀ x, 0 ≤ s x) (h : ∀ x, s x ≠ 0 ∨ a x ≠ 0) :
    Continuous fun x => slitPoint (s x) (a x) (b x) (h0 x) (h x) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ?_)) _) _
  fin_cases i
  exacts [hs, ha, hb]

theorem slitPoint_eta (z : slitHalfSpace) {s a b : ℝ} (hs : s = z.1.1 0) (ha : a = z.1.1 1)
    (hb : b = z.1.1 2) {h0 : 0 ≤ s} {h : s ≠ 0 ∨ a ≠ 0} : slitPoint s a b h0 h = z := by
  refine Subtype.ext (Subtype.ext ?_)
  ext i
  fin_cases i
  exacts [hs, ha, hb]

/-- The points of positive height, as an open piece in which the plane is flat. -/
theorem isOpenEmbedding_expHeight : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin 3) =>
    slitPoint (Real.exp (v 2)) (v 0) (v 1) (Real.exp_pos _).le (.inl (Real.exp_pos _).ne') := by
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      slitPoint (Real.exp (v 2)) (v 0) (v 1) (Real.exp_pos _).le (.inl (Real.exp_pos _).ne') :=
    continuous_slitPoint (by fun_prop) (by fun_prop) (by fun_prop) _ _
  have hi : Function.Injective fun v : EuclideanSpace ℝ (Fin 3) =>
      slitPoint (Real.exp (v 2)) (v 0) (v 1) (Real.exp_pos _).le (.inl (Real.exp_pos _).ne') := by
    intro v w hvw
    have h : ∀ i, (!₂[Real.exp (v 2), v 0, v 1] : EuclideanSpace ℝ (Fin 3)) i =
        (!₂[Real.exp (w 2), w 0, w 1] : EuclideanSpace ℝ (Fin 3)) i := fun i =>
      congrArg (fun z : slitHalfSpace => z.1.1 i) hvw
    ext i
    fin_cases i
    exacts [h 1, h 2, Real.exp_injective (h 0)]
  have hE : TopManifold.IsTopologicalManifold 3 (EuclideanSpace ℝ (Fin 3)) :=
    TopManifold.isTopologicalManifold_euclideanSpace
  refine .of_continuous_injective_isOpenMap hc hi (Canon.isOpenMap_of_injective_boundary
    hE.toOther isTopologicalManifold_slitHalfSpace.toOther hc hi fun v hv => ?_)
  rw [← hE.boundary_eq_other, TopManifold.boundary_euclideanSpace] at hv
  exact hv.elim

theorem isProperSubmanifold_heightOnePlane :
    TopManifold.IsProperSubmanifold 3 2 heightOnePlane := by
  refine ⟨by norm_num, isClosed_eq ((continuous_coord 0).comp continuous_subtype_val)
    continuous_const, fun z hz => .inl ?_⟩
  have h := TopManifold.HasFlatChartAt.of_isOpenEmbedding isOpenEmbedding_expHeight (n := 3)
    (k := 2) (S := heightOnePlane) (x := !₂[z.1.1 1, z.1.1 2, 0]) ?_
  · convert h
    exact (slitPoint_eta z (Real.exp_zero.trans (Eq.symm hz)) rfl rfl).symm
  · refine ⟨OpenPartialHomeomorph.refl _, mem_univ _, ?_⟩
    ext v
    have : Real.exp (v 2) = 1 ↔ v ∈ TopManifold.coordPlane 3 2 := by
      rw [TopManifold.mem_coordPlane_three_two_iff, Real.exp_eq_one_iff]
    simpa [heightOnePlane, slitPoint] using this

/-- The plane can be pushed into one of the two boundary planes. -/
theorem isBoundaryParallel_heightOnePlane : Manifold3.IsBoundaryParallel heightOnePlane := by
  let φ : I × ℝ → ℝ → ℝ := fun y r => (1 - (y.1 : ℝ)) * r + y.1 * Real.exp r
  have hφc : Continuous fun p : (I × ℝ) × ℝ => φ p.1 p.2 := by fun_prop
  have hφm : ∀ y, StrictMono (φ y) := fun y r r' h => by
    have h1 := Real.exp_strictMono h
    have h2 := y.1.2.1
    have h3 := y.1.2.2
    rcases eq_or_lt_of_le h2 with h0 | h0
    · simpa [φ, ← h0] using h
    · simp only [φ]
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h.le), mul_pos h0 (sub_pos.2 h1)]
  have hne : ∀ p : heightOnePlane × I,
      1 - (p.2 : ℝ) ≠ 0 ∨ φ (p.2, p.1.1.1.1 2) (p.1.1.1.1 1) ≠ 0 := fun p => by
    rcases eq_or_ne (1 - (p.2 : ℝ)) 0 with h | h
    · exact .inr (by simp [φ, (sub_eq_zero.1 h).symm, (Real.exp_pos _).ne'])
    · exact .inl h
  let e : heightOnePlane × I → (I × ℝ) × ℝ := fun p => ((p.2, p.1.1.1.1 2), p.1.1.1.1 1)
  have hcoord : ∀ i, Continuous fun p : heightOnePlane × I => p.1.1.1.1 i := fun i =>
    (continuous_coord i).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  have hec : Continuous e := (continuous_snd.prodMk (hcoord 2)).prodMk (hcoord 1)
  let d : (I × ℝ) × ℝ → heightOnePlane × I := fun q =>
    (⟨slitPoint 1 q.2 q.1.2 zero_le_one (.inl one_ne_zero), rfl⟩, q.1.1)
  have hdc : Continuous d := ((continuous_slitPoint continuous_const continuous_snd
    (continuous_snd.comp continuous_fst) _ _).subtype_mk _).prodMk
      (continuous_fst.comp continuous_fst)
  have hde : Function.LeftInverse d e := fun p =>
    Prod.ext (Subtype.ext (slitPoint_eta _ (Eq.symm p.1.2) rfl rfl)) rfl
  let h : heightOnePlane × I → slitHalfSpace := fun p =>
    slitPoint (1 - p.2) (φ (p.2, p.1.1.1.1 2) (p.1.1.1.1 1)) (p.1.1.1.1 2)
      (sub_nonneg.2 p.2.2.2) (hne p)
  have hhc : Continuous h := continuous_slitPoint
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)) (hφc.comp hec) (hcoord 2)
    _ _
  let g : slitHalfSpace → (I × ℝ) × ℝ := fun z =>
    ((projIcc 0 1 zero_le_one (1 - z.1.1 0), z.1.1 2), z.1.1 1)
  have hgc : Continuous g :=
    ((continuous_projIcc.comp (continuous_const.sub
      ((continuous_coord 0).comp continuous_subtype_val))).prodMk
        ((continuous_coord 2).comp continuous_subtype_val)).prodMk
          ((continuous_coord 1).comp continuous_subtype_val)
  have hgh : g ∘ h = (fun p : (I × ℝ) × ℝ => (p.1, φ p.1 p.2)) ∘ e := by
    funext p
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    show projIcc 0 1 zero_le_one (1 - (1 - (p.2 : ℝ))) = p.2
    rw [sub_sub_cancel, projIcc_val]
  refine ⟨h, .of_comp hhc hgc (hgh ▸ (isEmbedding_of_strictMono hφc hφm).comp
    (hde.isEmbedding hdc hec)), fun x => ?_,
    fun x => ?_, fun x hx => ?_⟩
  · exact slitPoint_eta _ (by simpa using Eq.symm x.2) (by simp [φ]) rfl
  · rw [mem_boundary_slitHalfSpace_iff]
    exact sub_self 1
  · rw [mem_boundary_slitHalfSpace_iff] at hx
    exact (zero_ne_one (hx.symm.trans x.2)).elim

/-- The part of the manifold below the plane is connected. -/
theorem isPreconnected_below : IsPreconnected {z : slitHalfSpace | z.1.1 0 < 1} := by
  refine isPreconnected_of_forall (slitPoint (1 / 2) 0 0 (by norm_num) (.inl (by norm_num)))
    fun z (hz : z.1.1 0 < 1) => ?_
  have h0 : ∀ t : I, 0 ≤ (1 - (t : ℝ)) * z.1.1 0 + t * (1 / 2) := fun t =>
    add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) z.1.2) (mul_nonneg t.2.1 (by norm_num))
  have hne : ∀ t : I, (1 - (t : ℝ)) * z.1.1 0 + t * (1 / 2) ≠ 0 ∨ (1 - (t : ℝ)) * z.1.1 1 ≠ 0 :=
    fun t => by
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht, sub_zero, one_mul, zero_mul, add_zero, one_mul]
        exact z.2
      · exact .inl (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) z.1.2)
          (mul_pos ht (by norm_num))).ne'
  refine ⟨range fun t : I => slitPoint ((1 - (t : ℝ)) * z.1.1 0 + t * (1 / 2))
    ((1 - (t : ℝ)) * z.1.1 1) ((1 - (t : ℝ)) * z.1.1 2) (h0 t) (hne t), ?_, ⟨1, ?_⟩, ⟨0, ?_⟩,
    isPreconnected_range (continuous_slitPoint (by fun_prop) (by fun_prop) (by fun_prop) _ _)⟩
  · rintro - ⟨t, rfl⟩
    show (1 - (t : ℝ)) * z.1.1 0 + t * (1 / 2) < 1
    nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hz.le)]
  · exact slitPoint_eta _ (by simp [slitPoint]) (by simp [slitPoint]) (by simp [slitPoint])
  · exact slitPoint_eta _ (by simp) (by simp) (by simp)

/-- A product region with closed image would contain both boundary planes at its far end. -/
theorem not_isBoundaryParallel_heightOnePlane : ¬ Canon.IsBoundaryParallel heightOnePlane := by
  intro hpar
  have hM := isTopologicalManifold_slitHalfSpace
  obtain ⟨h, hh, h0, h1, -⟩ := (isBoundaryParallel_iff_exists_isClosedEmbedding hM
    isProperSubmanifold_heightOnePlane).1 hpar
  have hpos : ∀ w : EuclideanHalfSpace 3, 0 < 1 + w.1 0 := fun w => by linarith [w.2]
  let t : EuclideanHalfSpace 3 → I := fun w =>
    ⟨(1 + w.1 0)⁻¹, inv_nonneg.2 (hpos w).le, inv_le_one_of_one_le₀ (by linarith [w.2])⟩
  let e : EuclideanHalfSpace 3 → heightOnePlane × I := fun w =>
    (⟨slitPoint 1 (w.1 1) (w.1 2) zero_le_one (.inl one_ne_zero), rfl⟩, t w)
  have hec : Continuous e := by
    refine ((continuous_slitPoint continuous_const (continuous_coord 1) (continuous_coord 2)
      _ _).subtype_mk _).prodMk (Continuous.subtype_mk ?_ _)
    exact (continuous_const.add (continuous_coord 0)).inv₀ fun w => (hpos w).ne'
  have hei : Function.Injective e := fun v w hvw => by
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hvw
    have h4 : (1 + v.1 0)⁻¹ = (1 + w.1 0)⁻¹ := congrArg Subtype.val h3
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact add_left_cancel (inv_injective h4)
    · exact congrArg (fun z : heightOnePlane => z.1.1.1 1) h2
    · exact congrArg (fun z : heightOnePlane => z.1.1.1 2) h2
  have ht1 : ∀ w : EuclideanHalfSpace 3, w.1 0 = 0 → t w = 1 := fun w hw =>
    Subtype.ext (by simp [t, hw])
  let g : EuclideanHalfSpace 3 → slitHalfSpace := h ∘ e
  have hH : TopManifold.IsTopologicalManifold 3 (EuclideanHalfSpace 3) :=
    TopManifold.isTopologicalManifold_halfSpace
  have hgb : ∀ w : EuclideanHalfSpace 3, w.1 0 = 0 →
      g w ∈ TopManifold.boundary 3 slitHalfSpace := fun w hw => by
    show h (_, t w) ∈ _
    rw [ht1 w hw]
    exact h1 _
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap (hh.continuous.comp hec) (hh.injective.comp hei)
      (Canon.isOpenMap_of_injective_boundary hH.toOther hM.toOther (hh.continuous.comp hec)
        (hh.injective.comp hei) fun w hw => ?_)
    rw [← hH.boundary_eq_other, TopManifold.boundary_halfSpace] at hw
    exact hM.boundary_eq_other ▸ hgb w hw
  have hbelow : {z : slitHalfSpace | z.1.1 0 < 1} ⊆ range g := by
    refine isPreconnected_below.subset_left_of_subset_union hg.isOpen_range
      hh.isClosed_range.isOpen_compl ?_ (fun z (hz : z.1.1 0 < 1) => ?_) ?_
    · exact disjoint_left.2 fun z ⟨w, hw⟩ hz => hz ⟨e w, hw⟩
    · by_contra hz'
      rw [mem_union, not_or, notMem_compl_iff] at hz'
      obtain ⟨hz1, ⟨x, s⟩, rfl⟩ := hz'
      rcases eq_or_lt_of_le s.2.1 with hs | hs
      · obtain rfl : 0 = s := Subtype.ext hs
        rw [h0] at hz
        exact hz.ne x.2
      · refine hz1 ⟨⟨!₂[(s : ℝ)⁻¹ - 1, x.1.1.1 1, x.1.1.1 2],
          sub_nonneg.2 (one_le_inv₀ hs |>.2 s.2.2)⟩, congrArg h (Prod.ext (Subtype.ext
            (slitPoint_eta _ (Eq.symm x.2) rfl rfl)) (Subtype.ext ?_))⟩
        show (1 + ((s : ℝ)⁻¹ - 1))⁻¹ = s
        rw [add_sub_cancel, inv_inv]
    · let o : EuclideanHalfSpace 3 := ⟨0, le_rfl⟩
      have := (mem_boundary_slitHalfSpace_iff _).1 (hgb o rfl)
      exact ⟨g o, this.trans_lt one_pos, o, rfl⟩
  let F : ℝ × ℝ → ℝ := fun p => (g ⟨!₂[0, p.1, p.2], le_rfl⟩).1.1 1
  have hF : Continuous F := ((continuous_coord 1).comp continuous_subtype_val).comp
    (hg.continuous.comp (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) _))
  have hval : ∀ c : ℝ, c ≠ 0 → ∃ p, F p = c := fun c hc => by
    obtain ⟨w, hw⟩ := hbelow (show (slitPoint 0 c 0 le_rfl (.inr hc)).1.1 0 < 1 from one_pos)
    have hwb : w.1 0 = 0 := by
      have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding hg w).1
        ((mem_boundary_slitHalfSpace_iff _).2 (by rw [hw]; rfl))
      rwa [TopManifold.boundary_halfSpace] at this
    refine ⟨(w.1 1, w.1 2), ?_⟩
    have : (⟨!₂[0, w.1 1, w.1 2], le_rfl⟩ : EuclideanHalfSpace 3) = w := by
      refine Subtype.ext ?_
      ext i
      fin_cases i
      exacts [hwb.symm, rfl, rfl]
    show (g ⟨!₂[0, w.1 1, w.1 2], le_rfl⟩).1.1 1 = c
    rw [this, hw]
    rfl
  obtain ⟨p, hp⟩ := hval (-1) (by norm_num)
  obtain ⟨q, hq⟩ := hval 1 one_ne_zero
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hF (c := 0)
    ⟨p, by rw [hp]; norm_num⟩ ⟨q, by rw [hq]; norm_num⟩
  exact (g ⟨!₂[0, r.1, r.2], le_rfl⟩).2.elim
    (fun h => h ((mem_boundary_slitHalfSpace_iff _).1 (hgb _ rfl))) fun h => h hr

/-- The two notions of a boundary parallel surface differ for surfaces that are not compact: some
proper surface of a 3-manifold is boundary parallel in the official sense but not in the sense of
the proofs, which ask for a closed product region. -/
theorem exists_isBoundaryParallel_not_isBoundaryParallel :
    ∃ (M : Set (EuclideanHalfSpace 3)) (S : Set M), TopManifold.IsTopologicalManifold 3 M ∧
      TopManifold.IsProperSubmanifold 3 2 S ∧ Manifold3.IsBoundaryParallel S ∧
      ¬ Canon.IsBoundaryParallel S ∧ ¬ Port.IsBoundaryParallel S :=
  ⟨slitHalfSpace, heightOnePlane, isTopologicalManifold_slitHalfSpace,
    isProperSubmanifold_heightOnePlane, isBoundaryParallel_heightOnePlane,
    not_isBoundaryParallel_heightOnePlane, not_isBoundaryParallel_heightOnePlane⟩

end Published2.Links.ThreeManifold
