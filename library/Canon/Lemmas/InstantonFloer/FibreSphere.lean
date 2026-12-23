/-
The fibre spheres of the doubled space of a link, and the bundle of singular bundle data on them.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.InstantonFloer.ClutchingSection
import Canon.Lemmas.Topology.BallGluing

/-!
# The fibre spheres of the doubled space of a link

Let `N` be a closed neighbourhood of `K` in `Y` that is a disc bundle over `K`, and `p` a double
cover of `K`.  The doubled space `HausdorffDouble N p` has two copies of every normal disc, one for
each point of the double cover over its centre, glued along the boundary circle: over each point
of `K` it contains a two-sphere.  The doubled space maps to `NonHausdorffDouble K p`, and the
`SO(3)` bundle of singular bundle data has no section along the spheres: on the two normal discs it
has frames that differ on the boundary circle by a loop that is not null-homotopic.

## Main results

* `InstantonFloer.HausdorffDouble.t2Space`: the doubled space of a Hausdorff space is Hausdorff.
* `InstantonFloer.HausdorffDouble.nonempty_homeomorph_fibreSphere`: the fibre spheres are
  two-spheres.
* `InstantonFloer.HausdorffDouble.continuous_collapse`: the map to `NonHausdorffDouble K p` is
  continuous.
* `InstantonFloer.SingularBundleData.not_exists_section_fibreSphere`: the bundle of singular bundle
  data has no section along a fibre sphere.
-/

open Topology MulOpposite Metric

namespace InstantonFloer

variable {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] {K : Set Y}

/-! ### Maps of the plane -/

/-- A map of the punctured plane that is constant near infinity agrees on the unit circle with a
continuous map of the plane. -/
theorem exists_continuous_eq_on_circle {G : Type*} [TopologicalSpace G] {d : ℂ → G}
    (hd : ContinuousOn d {0}ᶜ) {R : ℝ} {g : G} (hR : ∀ z, R ≤ ‖z‖ → d z = g) :
    ∃ d' : ℂ → G, Continuous d' ∧ ∀ z, ‖z‖ = 1 → d' z = d z := by
  refine ⟨Function.update (fun z => d ((starRingEnd ℂ) z)⁻¹) 0 g,
    continuous_iff_continuousAt.2 fun z => ?_, fun z hz => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · refine continuousAt_update_same.2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [(tendsto_norm_cobounded_atTop.comp
        Filter.tendsto_inv₀_nhdsNE_zero).eventually_ge_atTop R] with z hz
      exact (hR _ (by simpa using hz)).symm
    · exact (continuousAt_update_of_ne hz).2 ((hd.continuousAt (isOpen_compl_singleton.mem_nhds
        (by simpa))).comp (Complex.continuous_conj.continuousAt.inv₀ (by simpa)))
  · have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    rw [Function.update_of_ne hz0]
    congr 1
    refine inv_eq_of_mul_eq_one_left ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp

/-- The plane retracts to the unit disc, with the complement of the disc going to the unit
circle. -/
theorem exists_retraction_closedBall : ∃ r : ℂ → closedBall (0 : ℂ) 1, Continuous r ∧
    (∀ z, ‖z‖ ≤ 1 → (r z : ℂ) = z) ∧ ∀ z, 1 ≤ ‖z‖ → ‖(r z : ℂ)‖ = 1 := by
  have h0 : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => zero_lt_one.trans_le (le_max_left _ _)
  have hn : ∀ z : ℂ, ‖(max 1 ‖z‖)⁻¹ • z‖ = (max 1 ‖z‖)⁻¹ * ‖z‖ := fun z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (h0 z).le]
  refine ⟨fun z => ⟨(max 1 ‖z‖)⁻¹ • z, mem_closedBall_zero_iff.2 ?_⟩, ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [hn, inv_mul_le_one₀ (h0 z)]
    exact le_max_right _ _
  · exact (((continuous_const.max continuous_norm).inv₀ fun z => (h0 z).ne').smul
      continuous_id).subtype_mk _
  · simp [max_eq_left hz]
  · rw [hn, max_eq_right hz, inv_mul_cancel₀ (zero_lt_one.trans_le hz).ne']

/-- The inclusion of a subset is an open partial homeomorphism on the interior of the subset. -/
theorem exists_openPartialHomeomorph_coe {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : A.Nonempty) : ∃ ι : OpenPartialHomeomorph A X, ι.source = Subtype.val ⁻¹' interior A ∧
      ι.target = interior A ∧ ∀ x, ι x = x := by
  classical
  exact ⟨
    { toFun := Subtype.val
      invFun := fun x => if h : x ∈ A then ⟨x, h⟩ else ⟨_, hA.some_mem⟩
      source := Subtype.val ⁻¹' interior A
      target := interior A
      map_source' := fun _ h => h
      map_target' := fun x h => by simpa [interior_subset h] using h
      left_inv' := fun x _ => by simp
      right_inv' := fun x h => by simp [interior_subset h]
      open_source := isOpen_interior.preimage continuous_subtype_val
      open_target := isOpen_interior
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        (continuousOn_id.congr fun x h => by simp [interior_subset h]) }, rfl, rfl, fun _ => rfl⟩

/-! ### The normal discs of the neighbourhood -/

/-- The core of a closed tubular neighbourhood is closed. -/
theorem TubularNbhd.isClosed (N : TubularNbhd K) : IsClosed K := by
  have h : IsClosed (Subtype.val ⁻¹' K : Set N.carrier) := by
    refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    obtain ⟨e, hx, he⟩ := N.isDiscBundle (N.retract y)
    have hys : y ∈ e.source := e.mem_source.2 hx
    filter_upwards [(e.toOpenPartialHomeomorph.isOpen_inter_preimage
      ((isOpen_compl_singleton (x := (0 : ℂ))).preimage
        (continuous_subtype_val.comp continuous_snd))).mem_nhds
      ⟨hys, fun h0 => hy ((he y hys).1.2 h0)⟩] with w hw hwK
    exact hw.2 ((he w hw.1).1.1 hwK)
  rw [← Set.inter_eq_right.2 (N.subset_interior.trans interior_subset),
    ← Subtype.image_preimage_coe]
  exact N.isClosed_carrier.isClosedMap_subtype_val _ h

section NormalDisc

variable {N : TubularNbhd K} {e : Bundle.Trivialization (closedBall (0 : ℂ) 1) N.retract}
  {x : K} (hx : x ∈ e.baseSet)

include hx in
/-- The normal disc at `x` in the coordinate of a local trivialisation is continuous. -/
theorem continuous_coe_symm : Continuous fun z : closedBall (0 : ℂ) 1 =>
    e.toOpenPartialHomeomorph.symm (x, z) :=
  e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop)
    fun _ => e.mem_target.2 hx

variable (he : ∀ y ∈ e.source, ((y : Y) ∈ K ↔ ((e y).2 : ℂ) = 0) ∧
  ((y : Y) ∈ interior N.carrier ↔ ‖((e y).2 : ℂ)‖ < 1))

include hx he in
/-- The normal disc at `x` meets the core in its centre, and the interior of the neighbourhood in
the open disc. -/
theorem coe_symm_mem_iff (z : closedBall (0 : ℂ) 1) :
    ((e.toOpenPartialHomeomorph.symm (x, z) : Y) ∈ K ↔ (z : ℂ) = 0) ∧
      ((e.toOpenPartialHomeomorph.symm (x, z) : Y) ∈ interior N.carrier ↔ ‖(z : ℂ)‖ < 1) := by
  have h := he _ (e.map_target (e.mem_target.2 (show (x, z).1 ∈ e.baseSet from hx)))
  rwa [show e (e.toOpenPartialHomeomorph.symm (x, z)) = (x, z) from e.apply_symm_apply' hx] at h

include hx he in
/-- The centre of the normal disc at `x` is `x`. -/
theorem coe_symm_zero {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 0) :
    (e.toOpenPartialHomeomorph.symm (x, z) : Y) = x := by
  have hK := (coe_symm_mem_iff hx he z).1.2 hz
  have h := N.retract_coe ⟨_, hK⟩
  rw [show N.retract ⟨_, interior_subset (N.subset_interior hK)⟩ = x from
    e.proj_symm_apply' hx] at h
  exact congrArg Subtype.val h.symm

include hx he in
/-- Let `φ` be a chart of `Y` in which `K` is a line.  The clutching map, in the normal coordinate
of the chart along the boundary circle of a small normal disc of the neighbourhood, does not extend
to the disc. -/
theorem not_clutchingMap_extends {φ : ℝ × ℂ → Y} (hφ : IsOpenEmbedding φ) (hφ0 : φ 0 = x)
    (hφK : ∀ q, φ q ∈ K ↔ q.2 = 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {w : ℂ → closedBall (0 : ℂ) 1} (hw : ∀ u, ‖u‖ ≤ 1 → (w u : ℂ) = ε • u) {g : ℂ → ℝ × ℂ}
    (hg : ∀ u, ‖u‖ ≤ 1 → φ (g u) = e.toOpenPartialHomeomorph.symm (x, w u)) {c : ℂ → SO3}
    (hc : ContinuousOn c (closedBall 0 1)) (h : ∀ u, ‖u‖ = 1 → c u = clutchingMap (g u).2) :
    False := by
  obtain ⟨i, -, hit, hi⟩ := exists_openPartialHomeomorph_coe (A := closedBall (0 : ℂ) 1)
    ⟨0, by simp⟩
  obtain ⟨j, hjs, -, hj⟩ := exists_openPartialHomeomorph_coe (A := N.carrier)
    ⟨_, interior_subset (N.subset_interior x.2)⟩
  rw [interior_closedBall _ one_ne_zero] at hit
  have := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  -- the neighbourhood as a local product, in the chart `φ`
  let F : OpenPartialHomeomorph (K × ℂ) (ℝ × ℂ) :=
    ((Homeomorph.refl K).prodCongr (Homeomorph.smulOfNeZero ε hε.ne')).transOpenPartialHomeomorph
      ((((OpenPartialHomeomorph.refl K).prod i.symm).trans e.toOpenPartialHomeomorph.symm).trans
        (j.trans (hφ.toOpenPartialHomeomorph φ).symm))
  have hFs : ∀ q, q ∈ F.source ↔ (ε • q.2 ∈ i.target ∧ (q.1, i.symm (ε • q.2)) ∈ e.target) ∧
      e.toOpenPartialHomeomorph.symm (q.1, i.symm (ε • q.2)) ∈ j.source ∧
        (e.toOpenPartialHomeomorph.symm (q.1, i.symm (ε • q.2)) : Y) ∈ Set.range φ := fun q => by
    simp [F, hj]
  have hFφ : ∀ q ∈ F.source, φ (F q) = e.toOpenPartialHomeomorph.symm (q.1, i.symm (ε • q.2)) :=
    fun q hq => by
      have h1 := hφ.toOpenPartialHomeomorph_right_inv φ ((hFs q).1 hq).2.2
      rwa [← hj] at h1 ⊢
  have hFK : ∀ q ∈ F.source, F q ∈ {q : ℝ × ℂ | q.2 = 0} ↔ q.2 = 0 := fun q hq => by
    have h1 := (hFs q).1 hq
    have h2 : (i.symm (ε • q.2) : ℂ) = ε • q.2 := (hi _).symm.trans (i.right_inv h1.1.1)
    rw [Set.mem_ofPred_eq, ← hφK, hFφ q hq, (coe_symm_mem_iff (e.mem_target.1 h1.1.2) he _).1, h2,
      smul_eq_zero_iff_right hε.ne']
  -- the disc over `x` in this local product
  have hu : ∀ u : ℂ, ‖u‖ ≤ 1 → i.symm (ε • u) = w u ∧ ‖ε • u‖ < 1 := fun u hu => by
    have h1 : ‖ε • u‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [norm_nonneg u]
    have h2 : ε • u ∈ i.target := hit ▸ mem_ball_zero_iff.2 h1
    exact ⟨Subtype.ext (((hi _).symm.trans (i.right_inv h2)).trans (hw u hu).symm), h1⟩
  have hxF : ∀ u : ℂ, ‖u‖ ≤ 1 → (x, u) ∈ F.source := fun u hu1 => by
    obtain ⟨h1, h2⟩ := hu u hu1
    refine (hFs _).2 ⟨⟨hit ▸ mem_ball_zero_iff.2 h2, e.mem_target.2 hx⟩, ?_, ?_⟩
    · rw [hjs, h1]
      exact (coe_symm_mem_iff hx he _).2.2 (by rwa [hw u hu1])
    · rw [h1, ← hg u hu1]
      exact Set.mem_range_self _
  have hFg : ∀ u : ℂ, ‖u‖ ≤ 1 → F (x, u) = g u := fun u hu1 => hφ.injective <| by
    rw [hFφ _ (hxF u hu1), (hu u hu1).1, hg u hu1]
  have h0 : ((0, 0) : ℝ × ℂ) = F (x, 0) := hφ.injective <| by
    rw [hFg 0 (by simp), hg 0 (by simp), coe_symm_zero hx he (by simp [hw])]
    exact hφ0
  -- the clutching map would extend to the disc `0 × {|z| ≤ 1}` of the chart
  have hσ : ContinuousOn (fun q : ℝ × ℂ => (q, clutchingMap q.2)) {q | q.2 = 0}ᶜ :=
    continuousOn_id.prodMk (continuousOn_clutchingMap.comp continuous_snd.continuousOn fun _ h => h)
  have hs : ContinuousOn (fun u => (F (x, u), c u)) (closedBall 0 1) :=
    (F.continuousOn.comp (by fun_prop) fun u hu => hxF u (mem_closedBall_zero_iff.1 hu)).prodMk hc
  obtain ⟨s, hs, -, hs1⟩ := (PrincipalBundle.trivial (ℝ × ℂ) SO3).exists_section_of_crossing
    hσ (fun _ _ => rfl) F hFK hxF hs (fun _ _ => rfl)
    (fun u hu1 => Prod.ext rfl ((h u hu1).trans (by rw [hFg u hu1.le]))) (δ := fun z => (0, z))
    (by fun_prop) h0 fun z _ hz => hz
  obtain ⟨r, hr, hr1, -⟩ := exists_retraction_closedBall
  refine not_exists_continuous_eq_clutchingMap ⟨fun z => (s (r z)).2, continuous_snd.comp
    (hs.comp_continuous (continuous_subtype_val.comp hr) fun z => (r z).2), fun z hz => ?_⟩
  exact congrArg Prod.snd ((congrArg s (hr1 z hz.le)).trans (hs1 z hz))

end NormalDisc

/-! ### The doubled space -/

namespace HausdorffDouble

variable {N : TubularNbhd K} {p : E → K}

omit [TopologicalSpace E] in
/-- Points of the normal discs over the same point of `Y`, off the interior of the neighbourhood,
agree in the doubled space. -/
theorem mk_inl_eq_mk_inl {n m : DiskPullback N p} (h : (n.1.2 : Y) = m.1.2)
    (hn : (n.1.2 : Y) ∉ interior N.carrier) : Quot.mk (Rel N p) (.inl n) = Quot.mk _ (.inl m) := by
  have hn' : Rel N p (.inl n) (.inr ⟨n.1.2, hn⟩) := rfl
  have hm : Rel N p (.inl m) (.inr ⟨n.1.2, hn⟩) := h.symm
  exact (Quot.sound hn').trans (Quot.sound hm).symm

/-- The points of the open normal discs over the points of a subset of the double cover. -/
def openDiscs (V : Set E) : Set (HausdorffDouble N p) :=
  {q | Quot.lift (Sum.elim (fun n => n.1.1 ∈ V ∧ (n.1.2 : Y) ∈ interior N.carrier) fun _ => False)
    (by
      rintro (n | x) (m | y) h <;> simp only [Rel] at h
      simp only [Sum.elim_inl, Sum.elim_inr, h]
      exact eq_false fun h' => y.2 h'.2) q}

/-- The open normal discs over the points of an open set form an open set. -/
theorem isOpen_openDiscs {V : Set E} (hV : IsOpen V) :
    IsOpen (openDiscs V : Set (HausdorffDouble N p)) :=
  isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨(hV.preimage (continuous_fst.comp
    continuous_subtype_val)).inter (isOpen_interior.preimage (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))), isOpen_const⟩)

/-- The doubled space of a Hausdorff space is Hausdorff. -/
theorem t2Space [T2Space Y] (hp : IsCoveringMap p) : T2Space (HausdorffDouble N p) := by
  refine ⟨fun a b hab => ?_⟩
  by_cases h : proj a = proj b
  · obtain ⟨a | a, rfl⟩ := Quot.exists_rep a <;> obtain ⟨b | b, rfl⟩ := Quot.exists_rep b
    · have hi : (a.1.2 : Y) ∈ interior N.carrier :=
        by_contra fun hi => hab (mk_inl_eq_mk_inl h hi)
      have h' : a.1.2 = b.1.2 := Subtype.ext h
      have hne : a.1.1 ≠ b.1.1 := fun h0 => hab (by rw [Subtype.ext (Prod.ext h0 h')])
      obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := hp.isSeparatedMap a.1.1 b.1.1
        (a.2.trans (h' ▸ b.2.symm)) hne
      refine ⟨_, _, isOpen_openDiscs hU, isOpen_openDiscs hV, ⟨ha, hi⟩, ⟨hb, h' ▸ hi⟩,
        Set.disjoint_left.2 fun q hq hq' => ?_⟩
      obtain ⟨n | x, rfl⟩ := Quot.exists_rep q
      exacts [Set.disjoint_left.1 hUV hq.1 hq'.1, hq]
    · exact absurd (Quot.sound (show Rel N p (.inl a) (.inr b) from h)) hab
    · exact absurd (Quot.sound (show Rel N p (.inl b) (.inr a) from h.symm)).symm hab
    · exact absurd (by rw [Subtype.ext h]) hab
  · obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation h
    exact ⟨_, _, hU.preimage continuous_proj, hV.preimage continuous_proj, ha, hb, hUV.preimage _⟩

/-- The map from the doubled space of a link to the space with two sheets of the link is
continuous. -/
theorem continuous_collapse : Continuous (collapse N p) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, hV, hpV, rfl⟩
  refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, hU.preimage continuous_subtype_val⟩)
  have h2 : Continuous fun n : DiskPullback N p => (n.1.2 : Y) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  suffices h : {n : DiskPullback N p | (n.1.2 : Y) ∈ U ∩ Kᶜ} ∪
      {n | n.1.1 ∈ V ∧ (n.1.2 : Y) ∈ U} = Sum.inl ⁻¹' (Quot.mk (Rel N p) ⁻¹'
        (collapse N p ⁻¹' {q | Sum.elim (· ∈ U) (· ∈ V) q.toSum})) from
    h ▸ ((hU.inter N.isClosed.isOpen_compl).preimage h2).union
      ((hV.preimage (continuous_fst.comp continuous_subtype_val)).inter (hU.preimage h2))
  ext n
  by_cases hn : (n.1.2 : Y) ∈ K
  · have hpn : p n.1.1 = ⟨n.1.2, hn⟩ := n.2.trans (N.retract_coe ⟨_, hn⟩)
    simpa [collapse, hn] using fun h => (Set.ext_iff.1 hpV ⟨n.1.2, hn⟩).1 ⟨_, h, hpn⟩
  · simp [collapse, hn]

/-- The normal disc over a point `s` of the double cover, in the fibre sphere over its image `x`,
in the coordinate of a local trivialisation of the neighbourhood. -/
noncomputable def normalDisc {e : Bundle.Trivialization (closedBall (0 : ℂ) 1) N.retract} {x : K}
    (hx : x ∈ e.baseSet) {s : E} (hs : p s = x) (z : closedBall (0 : ℂ) 1) :
    fibreSphere (N := N) (p := p) x :=
  ⟨Quot.mk _ (.inl ⟨(s, e.toOpenPartialHomeomorph.symm (x, z)),
    hs.trans (e.proj_symm_apply' hx).symm⟩), _, hs, rfl⟩

variable {e : Bundle.Trivialization (closedBall (0 : ℂ) 1) N.retract} {x : K} (hx : x ∈ e.baseSet)

/-- The normal discs of the doubled space are continuous. -/
theorem continuous_normalDisc {s : E} (hs : p s = x) : Continuous (normalDisc hx hs) :=
  (continuous_quot_mk.comp (continuous_inl.comp ((continuous_const.prodMk
    (continuous_coe_symm hx)).subtype_mk _))).subtype_mk _

omit [TopologicalSpace E] in
/-- The normal discs of the doubled space are injective. -/
theorem injective_normalDisc {s : E} (hs : p s = x) : Function.Injective (normalDisc hx hs) :=
  fun z w h => by
    have h' : e.toOpenPartialHomeomorph.symm (x, z) = e.toOpenPartialHomeomorph.symm (x, w) :=
      Subtype.ext (congrArg (fun y : fibreSphere (N := N) (p := p) x => proj y.1) h)
    exact congrArg Prod.snd (e.toOpenPartialHomeomorph.symm.injOn (e.mem_target.2 hx)
      (e.mem_target.2 hx) h')

/-- The fibre spheres of the doubled space are two-spheres. -/
theorem nonempty_homeomorph_fibreSphere [T2Space Y] (hp : IsDoubleCover p) (x : K) :
    Nonempty (fibreSphere (N := N) (p := p) x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e, hx, he⟩ := N.isDiscBundle x
  obtain ⟨a, b, hab, hfib⟩ := Set.ncard_eq_two.1
    ((Nat.card_coe_set_eq _).symm.trans (hp.card_fiber x))
  have ha : p a = x := hfib.ge (Or.inl rfl)
  have hb : p b = x := hfib.ge (Or.inr rfl)
  have := t2Space (N := N) hp.isCoveringMap
  have hemb : ∀ {s} (hs : p s = x), IsEmbedding (normalDisc hx hs) := fun hs =>
    ((continuous_normalDisc hx hs).isClosedEmbedding (injective_normalDisc hx hs)).isEmbedding
  -- the two discs meet in their boundary circles
  have key : ∀ {s t} (hs : p s = x) (ht : p t = x), s ≠ t → ∀ y : Set.range (normalDisc hx hs),
      (y : fibreSphere x) ∈ Set.range (normalDisc hx ht) ↔
        ‖((hemb hs).toHomeomorph.symm y : ℂ)‖ = 1 := by
    rintro s t hs ht hst ⟨_, z, rfl⟩
    have hz : (hemb hs).toHomeomorph.symm ⟨_, z, rfl⟩ = z :=
      (hemb hs).toHomeomorph.symm_apply_apply z
    have hi := (coe_symm_mem_iff hx he z).2
    rw [hz]
    constructor
    · rintro ⟨w, hw⟩
      by_contra hne
      have h : (normalDisc hx ht w).1 ∈ openDiscs {s} := by
        rw [hw]
        exact ⟨rfl, hi.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hne)⟩
      exact hst h.1.symm
    · exact fun h1 => ⟨z, Subtype.ext (mk_inl_eq_mk_inl rfl fun h => h1.not_lt (hi.1 h))⟩
  -- and cover the fibre sphere
  have hcover : Set.range (normalDisc hx ha) ∪ Set.range (normalDisc hx hb) = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    rintro ⟨_, ⟨⟨s, y⟩, hsy⟩, hs, rfl⟩
    have hs' : p s = x := hs
    have hy : N.retract y = x := hsy.symm.trans hs
    have hmem : ⟨_, ⟨⟨s, y⟩, hsy⟩, hs, rfl⟩ ∈ Set.range (normalDisc hx hs') := by
      have : e.toOpenPartialHomeomorph.symm (x, (e y).2) = y := by
        rw [← hy]
        exact e.symm_apply_mk_proj (e.mem_source.2 (hy ▸ hx))
      exact ⟨(e y).2, Subtype.ext (by simp only [normalDisc, this])⟩
    rcases hfib.le hs' with rfl | rfl
    exacts [Or.inl hmem, Or.inr hmem]
  obtain ⟨G, -⟩ := exists_homeomorph_sphere_of_ballGluing (F := ℂ) (E := EuclideanSpace ℝ (Fin 3))
    (by simp) (EuclideanSpace.single 0 1) (by simp) hcover
    (hemb ha).toHomeomorph.symm (key ha hb hab) (hemb hb).toHomeomorph.symm (key hb ha hab.symm)
  exact ⟨G⟩

end HausdorffDouble

/-! ### The bundle of singular bundle data -/

/-- The bundle of singular bundle data has no section along a fibre sphere: a section would give
frames on the two normal discs, whose quotient on the boundary circle is the clutching loop. -/
theorem SingularBundleData.not_exists_section_fibreSphere (P : SingularBundleData Y K)
    {N : TubularNbhd K} (x : K) :
    ¬ ∃ σ : HausdorffDouble.fibreSphere (N := N) (p := P.cover) x → P.bundle.E, Continuous σ ∧
      ∀ y, P.bundle.proj (σ y) = HausdorffDouble.collapse N P.cover y.1 := by
  rintro ⟨σ, hσ, hσp⟩
  obtain ⟨φ, hφ, hφ0, hφK, s, -, -, hs, τ, hτ, hτp, hτm, -, hτc⟩ := P.localForm x x.2
  obtain ⟨e, hx, he⟩ := N.isDiscBundle x
  obtain ⟨r, hr, hr1, hr2⟩ := exists_retraction_closedBall
  have := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  have hsx : ∀ b, P.cover (s b 0) = x := fun b => Subtype.ext ((hs b 0).trans hφ0)
  have hνc := continuous_subtype_val.comp (continuous_coe_symm hx)
  -- the chart contains a small normal disc
  obtain ⟨ε, hε, hε1, hεφ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ ε →
      (e.toOpenPartialHomeomorph.symm (x, z) : Y) ∈ Set.range φ := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((hφ.isOpen_range.preimage hνc).mem_nhds
      (x := ⟨0, by simp⟩) (by
        rw [Set.mem_preimage, Function.comp_apply, coe_symm_zero hx he rfl]
        exact ⟨0, hφ0⟩))
    refine ⟨min ε 1 / 2, by positivity, by linarith [min_le_right ε 1], fun z hz => h ?_⟩
    rw [mem_ball, Subtype.dist_eq, dist_zero_right]
    linarith [min_le_left ε 1]
  let w : ℂ → closedBall (0 : ℂ) 1 := fun u => r (ε • u)
  have hεn : ∀ u : ℂ, ‖ε • u‖ = ε * ‖u‖ := fun u => by rw [norm_smul, Real.norm_of_nonneg hε.le]
  have hw : Continuous w := hr.comp (continuous_id.const_smul ε)
  have hw1 : ∀ u : ℂ, ‖u‖ ≤ 1 → (w u : ℂ) = ε • u := fun u hu => hr1 _ (by
    rw [hεn]
    nlinarith [norm_nonneg u])
  have hw0 : ∀ u : ℂ, u ≠ 0 → (w u : ℂ) ≠ 0 := fun u hu h => by
    rcases le_total ‖ε • u‖ 1 with h1 | h1
    · rw [hr1 _ h1] at h
      exact smul_ne_zero hε.ne' hu h
    · exact zero_ne_one ((norm_eq_zero.2 h).symm.trans (hr2 _ h1))
  -- the sections along the two normal discs, and their quotient
  let S : Bool → ℂ → P.bundle.E := fun b u => σ (HausdorffDouble.normalDisc hx (hsx b) (w u))
  have hS : ∀ b, Continuous (S b) := fun b =>
    hσ.comp ((HausdorffDouble.continuous_normalDisc hx (hsx b)).comp hw)
  have hνK : ∀ u, u ≠ 0 → (e.toOpenPartialHomeomorph.symm (x, w u) : Y) ∉ K := fun u hu h =>
    hw0 u hu ((coe_symm_mem_iff hx he _).1.1 h)
  have hSp : ∀ b u (hu : u ≠ 0), P.bundle.proj (S b u) =
      ⟨.inl (e.toOpenPartialHomeomorph.symm (x, w u)),
        fun _ hy => Sum.inl_injective hy ▸ hνK u hu⟩ := fun b u hu =>
    (hσp _).trans (dif_neg (hνK u hu))
  obtain ⟨d, hd, hdS⟩ := P.bundle.exists_continuousOn_smul_eq (S := {0}ᶜ)
    (hS true).continuousOn (hS false).continuousOn fun u hu => by rw [hSp _ u hu, hSp _ u hu]
  have hd1 : ∀ u, ε⁻¹ ≤ ‖u‖ → d u = 1 := fun u hu => by
    have hu0 : u ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hε).trans_le hu)
    have hu1 : ‖(w u : ℂ)‖ = 1 := hr2 _ (by rwa [hεn, ← inv_le_iff_one_le_mul₀' hε])
    refine P.bundle.eq_one_of_smul_eq ((hdS u hu0).trans (congrArg σ (Subtype.ext ?_)))
    exact HausdorffDouble.mk_inl_eq_mk_inl rfl fun h => hu1.not_lt
      ((coe_symm_mem_iff hx he _).2.1 h)
  obtain ⟨d', hd', hdd'⟩ := exists_continuous_eq_on_circle hd hd1
  -- the frames of the chart along the two small normal discs
  let g : ℂ → ℝ × ℂ := fun u =>
    (hφ.toOpenPartialHomeomorph φ).symm (e.toOpenPartialHomeomorph.symm (x, w u))
  have hνφ : ∀ u, ‖u‖ ≤ 1 → (e.toOpenPartialHomeomorph.symm (x, w u) : Y) ∈ Set.range φ :=
    fun u hu => hεφ _ (by
      rw [hw1 u hu, hεn]
      nlinarith)
  have hg : ∀ u, ‖u‖ ≤ 1 → φ (g u) = e.toOpenPartialHomeomorph.symm (x, w u) := fun u hu =>
    hφ.toOpenPartialHomeomorph_right_inv φ (hνφ u hu)
  have hgc : ContinuousOn g (closedBall 0 1) :=
    (hφ.toOpenPartialHomeomorph φ).continuousOn_symm.comp (hνc.comp hw).continuousOn fun u hu => by
      rw [hφ.toOpenPartialHomeomorph_target]
      exact hνφ u (mem_closedBall_zero_iff.1 hu)
  have hgK : ∀ u, ‖u‖ ≤ 1 → u ≠ 0 → (g u).2 ≠ 0 := fun u hu hu0 h =>
    hνK u hu0 (hg u hu ▸ (hφK _).2 h)
  have hTp : ∀ b, ∀ u ∈ closedBall (0 : ℂ) 1,
      P.bundle.proj (τ b (g u, 1)) = P.bundle.proj (S b u) := fun b u hu => by
    rw [hτp]
    rcases eq_or_ne u 0 with rfl | hu0
    · have hz : (w 0 : ℂ) = 0 := by simp [hw1]
      rw [hφ.injective ((hg 0 (by simp)).trans ((coe_symm_zero hx he hz).trans hφ0.symm))]
      have h1 : P.bundle.proj (S b 0) = ⟨.inr (s b 0), fun _ hy => absurd hy Sum.inr_ne_inl⟩ :=
        (hσp _).trans (dif_pos ((coe_symm_mem_iff hx he _).1.2 hz))
      exact (dif_pos rfl).trans h1.symm
    · rw [hSp b u hu0]
      refine (dif_neg (hgK u (mem_closedBall_zero_iff.1 hu) hu0)).trans ?_
      simp only [hg u (mem_closedBall_zero_iff.1 hu)]
  choose a ha haT using fun b => P.bundle.exists_continuousOn_smul_eq
    ((hτ b).continuous.comp_continuousOn (hgc.prodMk continuousOn_const)) (hS b).continuousOn
      (hTp b)
  -- the clutching map would extend to the disc
  refine not_clutchingMap_extends hx he hφ hφ0 hφK hε hε1 hw1 hg
    (c := fun u => a true u * d' u * (a false u)⁻¹)
      (((ha true).mul hd'.continuousOn).mul (ha false).inv) fun u hu => ?_
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hu1 : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hu.le
  have h := hdS u hu0
  rw [← haT true u hu1, ← haT false u hu1, Function.comp_apply, Function.comp_apply, ← hτm, ← hτm,
    ← hτm, hτc _ _ (hgK u hu.le hu0)] at h
  have h' := congrArg Prod.snd ((hτ true).injective h)
  rw [hdd' u hu, mul_inv_eq_iff_eq_mul]
  simpa using h'

end InstantonFloer
