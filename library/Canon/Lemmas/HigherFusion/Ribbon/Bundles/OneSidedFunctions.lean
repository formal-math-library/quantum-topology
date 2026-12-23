import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LineFamily

/-!
# Families over a line with functions that are smooth on either side of the walls

Let a family `M` of manifolds with walls `H` over a line have a function that is proper on the
fibres, is smooth on either side of the walls, and is near every point constant in some direction
over the line.  Then the fibres over the ends of a segment are isomorphic: there is a smooth field
along which this function grows slowly.

## Main definitions

* `IsGivenOnSides e f S H x g`: near `x` the function `f` is smooth on either side of `H`.

## Main results

* `LineFamily.hasIsomorphicEnds_of_isGivenOnSides`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

section

variable {X A E : Type*} [TopologicalSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {e : X → A} {f : X → E} {S H : Set X} {x : X}
  {g : Bool → A → E}

/-- Near the point `x` the function `f` on the set `S` is given by two smooth functions of the
coordinates `e`: by both of them on the part `H` of `S`, and near every other point by one of them.
-/
structure IsGivenOnSides (e : X → A) (f : X → E) (S H : Set X) (x : X) (g : Bool → A → E) :
    Prop where
  contDiffAt : ∀ i, ∀ᶠ v in 𝓝 (e x), ContDiffAt ℝ ∞ (g i) v
  eventually : ∀ᶠ y in 𝓝[S] x, (y ∈ H → ∀ i, f y = g i (e y)) ∧
    (y ∉ H → ∃ i, ∀ᶠ z in 𝓝[S] y, f z = g i (e z))

/-- On `H` and on its complement the function is one of the two smooth functions. -/
theorem IsGivenOnSides.exists_eventuallyEq (h : IsGivenOnSides e f S H x g) :
    ∀ᶠ y in 𝓝[S] x, ∃ i, ∀ᶠ z in 𝓝[S] y, (z ∈ H ↔ y ∈ H) → f z = g i (e z) := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h.eventually, h.eventually] with y hy hy'
  by_cases hyH : y ∈ H
  · exact ⟨true, hy.mono fun z hz hzy => hz.1 (hzy.2 hyH) true⟩
  · exact (hy'.2 hyH).imp fun i hi => hi.mono fun z hz _ => hz

/-- On the part of the point itself the function may be taken to be both of the smooth functions. -/
theorem IsGivenOnSides.exists_forall_eventuallyEq (h : IsGivenOnSides e f S H x g) (hx : x ∈ S) :
    ∃ g, IsGivenOnSides e f S H x g ∧
      ∀ i, ∀ᶠ y in 𝓝[S] x, (y ∈ H ↔ x ∈ H) → f y = g i (e y) := by
  by_cases hxH : x ∈ H
  · exact ⟨g, h, fun i => h.eventually.mono fun y hy hyx => hy.1 (hyx.2 hxH) i⟩
  · obtain ⟨i, hi⟩ := (h.eventually.self_of_nhdsWithin hx).2 hxH
    refine ⟨fun _ => g i, ⟨fun _ => h.contDiffAt i, ?_⟩, fun _ => hi.mono fun y hy _ => hy⟩
    filter_upwards [eventually_eventually_nhdsWithin.2 hi, hi] with y hy hy'
    exact ⟨fun _ _ => hy', fun _ => ⟨true, hy⟩⟩

/-- Such functions are continuous. -/
theorem IsGivenOnSides.continuousWithinAt (h : IsGivenOnSides e f S H x g) (hx : x ∈ S)
    (he : ContinuousAt e x) : ContinuousWithinAt f S x := by
  obtain ⟨g, h, hg⟩ := h.exists_forall_eventuallyEq hx
  have h1 (i : Bool) : Tendsto (fun y => g i (e y)) (𝓝[S] x) (𝓝 (f x)) := by
    rw [(hg i).self_of_nhdsWithin hx Iff.rfl]
    exact ((h.contDiffAt i).self_of_nhds.continuousAt.comp he).continuousWithinAt
  refine fun U hU => (?_ : ∀ᶠ y in 𝓝[S] x, f y ∈ U)
  filter_upwards [(h1 true).eventually hU, (h1 false).eventually hU, h.eventually,
    self_mem_nhdsWithin] with y h2 h3 h4 hy
  by_cases hyH : y ∈ H
  · rwa [h4.1 hyH true]
  · obtain ⟨i, hi⟩ := h4.2 hyH
    rw [hi.self_of_nhdsWithin hy]
    cases i
    exacts [h3, h2]

/-- Composites with smooth maps are given by two smooth functions. -/
theorem IsGivenOnSides.comp {A' F : Type*} [NormedAddCommGroup A'] [NormedSpace ℝ A']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : A' → X} {w : A'}
    (h : IsGivenOnSides e f S H (a w) g) (hac : Continuous a) (ha : ContDiff ℝ ∞ fun z => e (a z))
    {M H' : Set A'} (hM : MapsTo a M S) (hH : ∀ z ∈ M, z ∈ H' ↔ a z ∈ H) (hw : w ∈ M) {k : E → F}
    (hk : ∀ i, ∀ᶠ y in 𝓝 (g i (e (a w))), ContDiffAt ℝ ∞ k y) :
    IsGivenOnSides id (fun z => k (f (a z))) M H' w fun i z => k (g i (e (a z))) := by
  have hat : ∀ z ∈ M, Tendsto a (𝓝[M] z) (𝓝[S] (a z)) := fun z _ => tendsto_nhdsWithin_iff.2
    ⟨hac.continuousWithinAt, eventually_mem_nhdsWithin.mono fun y => hM (x := y)⟩
  refine ⟨fun i => ?_, ?_⟩
  · have h1 : ContinuousAt (fun z => g i (e (a z))) w :=
      ContinuousAt.comp (f := fun z => e (a z)) (h.contDiffAt i).self_of_nhds.continuousAt
        ha.continuous.continuousAt
    filter_upwards [ha.continuous.continuousAt.eventually (h.contDiffAt i), h1.eventually (hk i)]
      with z h2 h3 using h3.comp z (h2.comp z ha.contDiffAt)
  · filter_upwards [(hat w hw).eventually h.eventually, self_mem_nhdsWithin] with z hz hzM
    rw [hH z hzM]
    exact ⟨fun h i => congrArg k (hz.1 h i), fun h => (hz.2 h).imp fun i hi =>
      ((hat z hzM).eventually hi).mono fun y hy => congrArg k hy⟩

end

namespace LineFamily

variable {Z V Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {M H : Set (Z × V × ℝ)} {B : Set V}
  {l : Y →L[ℝ] ℝ} {w : Z × V × ℝ} {s s' : Set ℝ} {φ : Z × V × ℝ → Y} {κ : Y × V × ℝ → Z}

/-- A product structure near a point can be changed so that it is constant in a given direction. -/
theorem IsProductAt.exists_twist (h : IsProductAt M H (B ×ˢ univ) l w s s' φ κ)
    {c : ℝ → Z × V × ℝ} {x : Z} (hc0 : c 0 = w) (hc : HasDerivAt c (x, (0, 1)) 0)
    (hcM : ∀ᶠ r in 𝓝 0, c r ∈ M ∧ (c r ∈ H ↔ w ∈ H))
    (hi : w ∉ H → ∀ᶠ z in 𝓝 w, l (φ z) ∈ s ∧ z ∉ H) :
    ∃ s s' φ κ, IsProductAt M H (B ×ˢ univ) l w s s' φ κ ∧
      fderiv ℝ κ (φ w, w.2) (0, (0, 1)) = x := by
  have hcw : Tendsto c (𝓝 0) (𝓝 w) := hc0 ▸ hc.continuousAt
  have hφ : HasFDerivAt φ (fderiv ℝ φ w) (c 0) :=
    hc0 ▸ (h.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hφc := hφ.comp_hasDerivAt 0 hc
  let q : Y := fderiv ℝ φ w (x, (0, 1))
  let a : Y × V × ℝ → Y × V × ℝ := fun y => (y.1 + (y.2.2 - w.2.2) • q, y.2)
  have ha : ContDiff ℝ ∞ a := by fun_prop
  let φ' : Z × V × ℝ → Y := fun z => φ z - (z.2.2 - w.2.2) • q
  let κ' : Y × V × ℝ → Z := fun y => κ (a y)
  have hφ'w : φ' w = φ w := by simp [φ']
  have haφ (z : Z × V × ℝ) : a (φ' z, z.2) = (φ z, z.2) := by simp [a, φ']
  have hat : Tendsto a (𝓝 (φ' w, w.2)) (𝓝 (φ w, w.2)) := haφ w ▸ ha.continuous.tendsto _
  have hκ' := (hat.eventually h.contDiffAt_symm).mono fun y hy => hy.comp y ha.contDiffAt
  have hκ := (h.contDiffAt_symm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  -- the direction
  have hx : fderiv ℝ κ' (φ' w, w.2) (0, (0, 1)) = x := by
    have h1 : HasDerivAt (fun r : ℝ => (φ w, (w.2.1, w.2.2 + r))) (0, (0, 1)) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_id (0 : ℝ)).const_add _))
    have h2 : HasDerivAt (fun r : ℝ => a (φ w, (w.2.1, w.2.2 + r))) (q, (0, 1)) 0 := by
      refine HasDerivAt.prodMk ?_ h1.snd
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add (φ w)
    have h3 : HasDerivAt (fun r : ℝ => κ' (φ w, (w.2.1, w.2.2 + r)))
        (fderiv ℝ κ' (φ' w, w.2) (0, (0, 1))) 0 := by
      exact HasFDerivAt.comp_hasDerivAt_of_eq (l := κ') 0
        (hκ'.self_of_nhds.differentiableAt (by simp)).hasFDerivAt h1 (by simp [hφ'w])
    have h4 : HasDerivAt (fun r : ℝ => κ (a (φ w, (w.2.1, w.2.2 + r))))
        (fderiv ℝ κ (φ w, w.2) (q, (0, 1))) 0 := by
      exact HasFDerivAt.comp_hasDerivAt_of_eq (l := κ) 0 hκ h2 (by simp [a])
    have h5 : HasDerivAt (fun r => κ (φ (c r), (c r).2)) (fderiv ℝ κ (φ w, w.2) (q, (0, 1))) 0 := by
      exact HasFDerivAt.comp_hasDerivAt_of_eq (l := κ) 0 hκ (hφc.prodMk hc.snd) (by simp [hc0])
    have h6 : HasDerivAt (fun r => (c r).1) (fderiv ℝ κ (φ w, w.2) (q, (0, 1))) 0 :=
      h5.congr_of_eventuallyEq (by
        filter_upwards [hcM, hcw.eventually h.mem] with r h7 h8 using (h8.1 h7.1).2.2.symm)
    exact (h3.unique h4).trans (h6.unique hc.fst)
  have hmem : ∀ {s'' : Set ℝ}, (∀ᶠ z in 𝓝 w, l (φ z) ∈ s ↔ l (φ' z) ∈ s'') → ∀ᶠ z in 𝓝 w,
      z ∈ M ↔ z.2 ∈ B ×ˢ univ ∧ l (φ' z) ∈ s'' ∧ κ' (φ' z, z.2) = z.1 := fun hs => by
    filter_upwards [h.mem, hs] with z h7 h8
    rw [h7, h8]
    simp only [κ', haφ]
  have hinv : ∀ᶠ y in 𝓝 (φ' w, w.2), φ' (κ' y, y.2) = y.1 := by
    filter_upwards [hat.eventually h.left_inv] with y hy
    have hy : φ (κ' y, y.2) = y.1 + (y.2.2 - w.2.2) • q := hy
    simp [φ', hy]
  have hφ' : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ φ' z :=
    h.contDiffAt.mono fun z hz => hz.sub (by fun_prop)
  by_cases hwH : w ∈ H
  · have hq : l q = 0 := by
      have h7 := l.hasFDerivAt.comp_hasDerivAt 0 hφc
      refine h7.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hcM, hcw.eventually h.mem_part] with r h8 h9
      exact h.subset_zero (h9.1 (h8.2.2 hwH)).2
    have hl (z : Z × V × ℝ) : l (φ' z) = l (φ z) := by simp [φ', hq]
    refine ⟨s, s', φ', κ', ⟨h.mem_models, h.subset_zero, hφ', hκ', hinv,
      hmem (.of_forall fun z => by rw [hl]), ?_⟩, hx⟩
    simpa only [hl] using h.mem_part
  · refine ⟨univ, ∅, φ', κ', ⟨.inl rfl, empty_subset _, hφ', hκ', hinv,
      hmem ((hi hwH).mono fun z hz => iff_of_true hz.1 trivial), ?_⟩, hx⟩
    exact (hi hwH).mono fun z hz => iff_of_false hz.2 fun h => h.2

section

variable {F : Z × V × ℝ → ℝ} {g : Bool → Z × V × ℝ → ℝ}

/-- The directions at the point `z`, over the unit field of the line, in which the function `F`
grows or falls with speed one at most. -/
def slowVectors (F : Z × V × ℝ → ℝ) (M H : Set (Z × V × ℝ)) (z : Z × V × ℝ) : Set Z :=
  {a | ∀ f : Z × V × ℝ → ℝ, DifferentiableAt ℝ f z →
    (∀ᶠ y in 𝓝[M] z, (y ∈ H ↔ z ∈ H) → F y = f y) → |fderiv ℝ f z (a, (0, 1))| ≤ 1}

/-- These directions form a convex set. -/
theorem convex_slowVectors (z : Z × V × ℝ) : Convex ℝ (slowVectors F M H z) := by
  intro a ha b hb r r' hr hr' hrr f hf hFf
  have e : ((r • a + r' • b, (0, 1)) : Z × V × ℝ) = r • (a, (0, 1)) + r' • (b, (0, 1)) := by
    simp [hrr]
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hr']
  exact (add_le_add (mul_le_of_le_one_right hr (ha f hf hFf))
    (mul_le_of_le_one_right hr' (hb f hf hFf))).trans_eq hrr

/-- Near a point where the function is constant in the direction of a product structure, it grows
slowly in this direction. -/
theorem IsProductAt.eventually_mem_slowVectors (h : IsProductAt M H (B ×ˢ univ) l w s s' φ κ)
    (hg : IsGivenOnSides id F M H w g)
    (hF : ∀ i, fderiv ℝ (g i) w (fderiv ℝ κ (φ w, w.2) (0, (0, 1)), (0, 1)) = 0) :
    ∀ᶠ z in 𝓝 w, z ∈ M → fderiv ℝ κ (φ z, z.2) (0, (0, 1)) ∈ slowVectors F M H z := by
  have h1 (i : Bool) : ∀ᶠ z in 𝓝 w,
      |fderiv ℝ (g i) z (fderiv ℝ κ (φ z, z.2) (0, (0, 1)), (0, 1))| < 1 := by
    have h2 : ContinuousAt
        (fun z => fderiv ℝ (g i) z (fderiv ℝ κ (φ z, z.2) (0, (0, 1)), (0, 1))) w :=
      (((hg.contDiffAt i).self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
        (h.exists_local_field.1.self_of_nhds.continuousAt.prodMk continuousAt_const)
    refine h2.abs.eventually_lt continuousAt_const ?_
    rw [hF i, abs_zero]
    exact one_pos
  filter_upwards [h1 true, h1 false, eventually_nhdsWithin_iff.1 hg.exists_eventuallyEq,
    h.exists_curve (v := (0, 1)) fun b hb r => ⟨by simpa using hb.1, trivial⟩,
    (hg.contDiffAt true).and (hg.contDiffAt false)] with z h2 h3 h4 h5 h6 hz f hf hFf
  obtain ⟨i, hi⟩ := h4 hz
  obtain ⟨c, rfl, hc, hcM⟩ := h5 hz 0 l.map_zero
  have h7 : Tendsto c (𝓝 0) (𝓝[M] (c 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hc.continuousAt, hcM.mono fun r hr => hr.1⟩
  have h8 : DifferentiableAt ℝ (g i) (c 0) := by
    cases i
    exacts [h6.2.differentiableAt (by simp), h6.1.differentiableAt (by simp)]
  have h9 := (h8.hasFDerivAt.comp_hasDerivAt 0 hc).congr_of_eventuallyEq (f₁ := f ∘ c) (by
    filter_upwards [h7.eventually hi, h7.eventually hFf, hcM] with r h9 h10 h11
    exact (h10 h11.2.2).symm.trans (h9 h11.2.2))
  rw [(hf.hasFDerivAt.comp_hasDerivAt 0 hc).unique h9]
  cases i
  exacts [h3.le, h2.le]

/-- Along the trajectories of a slow field the function grows slowly. -/
theorem abs_sub_le_of_mem_slowVectors {A : Z × V × ℝ → Z} {c τ : ℝ} {γ : ℝ → Z × V × ℝ}
    (hF : ∀ w ∈ M, ∃ g, IsGivenOnSides id F M H w g) (hA : ∀ z ∈ M, A z ∈ slowVectors F M H z)
    (hc : c * c = 1) (hτ : 0 ≤ τ) (hγ : ∀ t ∈ Icc 0 τ, γ t ∈ M ∧
      HasDerivAt γ (c • (A (γ t), (0, 1))) t ∧ (γ t ∈ H ↔ γ 0 ∈ H)) :
    |F (γ τ) - F (γ 0)| ≤ τ := by
  have h1 : ∀ t ∈ Icc 0 τ, ∃ a, HasDerivWithinAt (F ∘ γ) a (Icc 0 τ) t ∧ ‖a‖ ≤ 1 := fun t ht => by
    obtain ⟨hM, hd, hH⟩ := hγ t ht
    obtain ⟨g, hg⟩ := hF _ hM
    obtain ⟨i, hi⟩ := hg.exists_eventuallyEq.self_of_nhdsWithin hM
    have hgi := (hg.contDiffAt i).self_of_nhds.differentiableAt (by simp)
    have h2 : Tendsto γ (𝓝[Icc 0 τ] t) (𝓝[M] (γ t)) := tendsto_nhdsWithin_iff.2
      ⟨hd.continuousAt.continuousWithinAt, eventually_mem_nhdsWithin.mono fun r hr => (hγ r hr).1⟩
    refine ⟨_, (hgi.hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_,
      ?_⟩
    · filter_upwards [h2.eventually hi, self_mem_nhdsWithin] with r h3 h4
      exact h3 ((hγ r h4).2.2.trans hH.symm)
    · exact hi.self_of_nhdsWithin hM Iff.rfl
    · have hc : |c| = 1 := by nlinarith [abs_mul_abs_self c, abs_nonneg c]
      rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hc, one_mul]
      exact hA _ hM _ hgi hi
  choose! a ha ha1 using h1
  have h2 := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le ha ha1
    (left_mem_Icc.2 hτ) (right_mem_Icc.2 hτ)
  simpa [abs_of_nonneg hτ] using h2

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V]

/-- **A family over a line is a product** if near every point a function that is proper on the
fibres is constant in a direction over the line. -/
theorem hasIsomorphicEnds_of_isGivenOnSides
    (hM : ∀ w ∈ M, ∃ s s' φ κ, IsProductAt M H (B ×ˢ univ) l w s s' φ κ ∧
      ∃ g, IsGivenOnSides id F M H w g ∧
        ∀ i, fderiv ℝ (g i) w (fderiv ℝ κ (φ w, w.2) (0, (0, 1)), (0, 1)) = 0)
    (hHM : H ⊆ M)
    (hc : ∀ b ∈ B, ∀ R, IsCompact {z ∈ M | z.2.1 = b ∧ z.2.2 ∈ Icc (0 : ℝ) 1 ∧ F z ≤ R}) :
    HasIsomorphicEnds M H := by
  obtain ⟨O, A, hO, hMO, hA, hAt⟩ := exists_field_of_local (M := M) (H := H)
    (convex_slowVectors (F := F)) fun w hw => by
      obtain ⟨s, s', φ, κ, h, g, hg, hF⟩ := hM w hw
      exact ⟨_, h.exists_local_field.1.and (h.exists_local_field.2.and
        (h.eventually_mem_slowVectors hg hF)), _, fun z hz => hz.1.contDiffWithinAt,
          fun z hz hzM => ⟨hz.2.1 hzM, hz.2.2 hzM⟩⟩
  refine hasIsomorphicEnds_of_field (l := l) (B := B) (fun w hw => ?_) hHM hO hMO hA
    (fun z hz => (hAt z hz).1) fun c hcc w hw hwc => ?_
  · obtain ⟨s, s', φ, κ, h, -⟩ := hM w hw
    exact ⟨s, s', φ, κ, h⟩
  obtain ⟨s, s', φ, κ, h, -⟩ := hM w hw
  refine ⟨_, fun z hz => hz.1, hc _ (h.mem.self_of_nhds.1 hw).1.1 (F w + 1), fun τ hτ γ h0 hγ => ?_⟩
  obtain ⟨h1, -, h2, -⟩ := hγ τ (right_mem_Icc.2 hτ.1)
  refine ⟨h1, (Prod.ext_iff.1 h2).1, h2 ▸ hwc τ ⟨hτ.1, hτ.2.le⟩, ?_⟩
  have h3 := abs_sub_le_of_mem_slowVectors (F := F) (fun w hw => ?_) (fun z hz => (hAt z hz).2) hcc
    hτ.1 fun t ht => ⟨(hγ t ht).1, (hγ t ht).2.1, h0.symm ▸ (hγ t ht).2.2.2⟩
  · rw [h0] at h3
    linarith [(abs_le.1 h3).2, hτ.2]
  · obtain ⟨-, -, -, -, -, g, hg, -⟩ := hM w hw
    exact ⟨g, hg⟩

end

end LineFamily

end
