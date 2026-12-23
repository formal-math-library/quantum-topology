/-
Extending developments over boxes.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafFan
import Canon.Lemmas.FurtherProofs.GraphManifold.MaximalLift
import Canon.Lemmas.Topology.GluedSpaceOpen

/-!
# Extending developments

A development of a foliation can be extended until a given box lifts with a given point.  The fan of
the box is glued to it along the leaves that meet the largest lift of the axis of the box.

## Main results

* `IsFan.exists_transfer`: the map along which the fan is glued.
* `IsDevelopment.exists_extension`: a development can be extended until a given box lifts.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {E D A : Type*} [TopologicalSpace E] [TopologicalSpace D]
  [TopologicalSpace A] {p : E → Y} {q : D → Y} {h : D → ℝ} {κ : ℝ → D}

/-- Two spokes from one point are homotopic in their leaf. -/
theorem IsDevelopment.exists_isLeafHomotopic_spoke (hq : IsDevelopment F S q) {x : D}
    {d d' : C(I, Y)} (hd : IsSpoke F q h κ x d) (hd' : IsSpoke F q h κ x d') :
    ∃ P P' : Path (q x) (q (κ (h x))), (P : C(I, Y)) = d ∧ (P' : C(I, Y)) = d' ∧ IsLeafMap F P ∧
      IsLeafMap F P' ∧ IsLeafHomotopic F P P' := by
  obtain ⟨hd, c, hc0, hc1, hc⟩ := hd
  obtain ⟨hd', c', hc0', hc1', hc'⟩ := hd'
  exact ⟨⟨d, (hc 0).symm.trans (congrArg q hc0), (hc 1).symm.trans (congrArg q hc1)⟩,
    ⟨d', (hc' 0).symm.trans (congrArg q hc0'), (hc' 1).symm.trans (congrArg q hc1')⟩, rfl, rfl, hd,
    hd', hq.isLeafHomotopic_of_lift hd hd' hc hc' (hc0.trans hc0'.symm) (hc1.trans hc1'.symm)⟩

namespace IsDevelopment

variable [T2Space E] (hp : IsDevelopment F S p)
include hp

/-- The ends of lifts of paths in leaves are continuous if they are so locally. -/
theorem continuous_liftEnd {e : A → E} (he : Continuous e) {g : A → C(I, Y)}
    (h : ∀ a, ∃ (T : Set A) (d : T → C(I, Y)), IsOpen T ∧ a ∈ T ∧
      Continuous (fun z : T × I => d z.1 z.2) ∧ ∀ a : T, d a 0 = p (e a) ∧ IsLeafMap F (d a) ∧
        liftEnd p (e a) (g a) = liftEnd p (e a) (d a)) :
    Continuous fun a => liftEnd p (e a) (g a) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨T, d, hT, ha, hd, h⟩ := h a
  have hc := FurtherProofs.GraphManifold.continuous_liftEnd hp.isLocalHomeomorph
    (he.comp (continuous_subtype_val (p := (· ∈ T)))) hd fun a =>
      hp.exists_lift _ _ (h a).1 (h a).2.1
  rw [← hT.isOpenEmbedding_subtypeVal.continuousAt_iff (f := Subtype.val) (x := ⟨a, ha⟩)]
  exact hc.continuousAt.congr (.of_forall fun a => (h a).2.2.symm)

/-- The ends of the lifts of spokes are continuous. -/
theorem continuous_liftEnd_spoke (hq : IsFan F S q h κ) {δ : D → C(I, Y)}
    (hδ : ∀ x, IsSpoke F q h κ x (δ x)) {e : A → E} (he : Continuous e) {s : A → D}
    (hsc : Continuous s) :
    ((∀ a, p (e a) = q (s a)) → Continuous fun a => liftEnd p (e a) (δ (s a))) ∧
      ((∀ a, p (e a) = q (κ (h (s a)))) →
        Continuous fun a => liftEnd p (e a) (backwards (δ (s a)))) := by
  refine ⟨fun hes => hp.continuous_liftEnd he fun a => ?_,
    fun hes => hp.continuous_liftEnd he fun a => ?_⟩ <;>
  obtain ⟨U, hU, d, hd, hdU⟩ := hq.exists_spokes (s a)
  · have hι : Continuous fun a : s ⁻¹' interior U => (⟨s a, interior_subset a.2⟩ : U) := by fun_prop
    refine ⟨s ⁻¹' interior U, fun a => d ⟨s a, interior_subset a.2⟩, isOpen_interior.preimage hsc,
      mem_interior_iff_mem_nhds.2 hU, hd.comp (hι.prodMap continuous_id), fun a => ?_⟩
    obtain ⟨P, P', hP, hP', h1, h2, h3⟩ := hq.isDevelopment.exists_isLeafHomotopic_spoke (hδ (s a))
      (hdU ⟨s a, interior_subset a.2⟩)
    beta_reduce
    rw [← hP, ← hP']
    exact ⟨P'.source.trans (hes a).symm, h2, hp.liftEnd_congr (hes a) h3⟩
  · have hι : Continuous fun a : s ⁻¹' interior U => (⟨s a, interior_subset a.2⟩ : U) := by fun_prop
    refine ⟨s ⁻¹' interior U, fun a => backwards (d ⟨s a, interior_subset a.2⟩),
      isOpen_interior.preimage hsc, mem_interior_iff_mem_nhds.2 hU,
      hd.comp (hι.prodMap unitInterval.continuous_symm), fun a => ?_⟩
    obtain ⟨P, P', hP, hP', h1, h2, h3⟩ := hq.isDevelopment.exists_isLeafHomotopic_spoke (hδ (s a))
      (hdU ⟨s a, interior_subset a.2⟩)
    beta_reduce
    rw [← hP, ← hP']
    exact ⟨P'.symm.source.trans (hes a).symm, h2.symm, hp.liftEnd_congr (hes a) (h3.symm₂ h1 h2)⟩

end IsDevelopment

/-- A height is constant along paths in leaves. -/
theorem IsCoorientation.apply_eq_of_isLeafMap (hS : IsCoorientation F S) {a : E → ℝ}
    (ha : ∀ e, IsHeightAt S p a e) (hp : Continuous p) {c : C(I, E)}
    (hc : IsLeafMap F fun t => p (c t)) (s t : I) : a (c s) = a (c t) := by
  have h := (hS.isLeafMap_iff (hp.comp c.continuous)).1 hc
  have : IsLocallyConstant (a ∘ c) := (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
    sameOrder_zero_iff.1 (hS.sameOrder_of_isHeightAt (h t)
      ((ha (c t)).comp c.continuous.continuousAt))
  exact this.apply_eq_of_preconnectedSpace s t

/-- A bounded increasing function on an interval extends to the line. -/
theorem exists_strictMono_eqOn {J : Set ℝ} (hJ : OrdConnected J) {k : ℝ → ℝ} (hk : StrictMonoOn k J)
    (hb : ∀ v ∈ J, k v ∈ Ioo (-1) 1) : ∃ G : ℝ → ℝ, StrictMono G ∧ EqOn G k J := by
  classical
  obtain ⟨g, hg, -, -, hgr⟩ := exists_strictMono_isOpenEmbedding 0 one_pos
  have hgb : ∀ v, g v ∈ Ioo (-1) 1 := fun v => by
    simpa [Real.ball_eq_Ioo] using hgr (mem_range_self v)
  refine ⟨fun v => if v ∈ J then k v else if ∃ w ∈ J, w < v then g v + 2 else g v - 2,
    fun v w hvw => ?_, fun v hv => if_pos hv⟩
  have hv := hgb v
  have hw := hgb w
  have hkv := hb v
  have hkw := hb w
  have := hg hvw
  simp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact hk h1 h2 hvw
  · linarith [(hkv h1).2, hw.1]
  · exact absurd ⟨v, h1, hvw⟩ h3
  · obtain ⟨u, hu, huv⟩ := h4
    exact absurd (hJ.out hu h5 ⟨huv.le, hvw.le⟩) h1
  · linarith
  · obtain ⟨u, hu, huv⟩ := h4
    exact absurd ⟨u, hu, huv.trans hvw⟩ h6
  · linarith [(hkw h7).1, hv.2]
  · linarith
  · linarith

/-- **The transfer map.**  Let a point of a development and a point of the fan of a curve lie over
the same point.  Then an open part of the fan that consists of leaves maps injectively to the
development over `Y`, takes the one point to the other and has a closed graph, and heights can be
chosen that agree. -/
theorem IsFan.exists_transfer [T2Space Y] [T2Space E] [T2Space D] (hS : IsCoorientation F S)
    (hq : IsFan F S q h κ) (hp : IsDevelopment F S p) {x₀ : D} {e₀ : E} (he : p e₀ = q x₀) :
    ∃ (U : Set D) (f : D → E) (G : ℝ → ℝ) (a : E → ℝ), IsOpen U ∧ x₀ ∈ U ∧ f x₀ = e₀ ∧
      ContinuousOn f U ∧ InjOn f U ∧ (∀ x ∈ U, p (f x) = q x) ∧
        IsClosed {z : D × E | z.1 ∈ U ∧ f z.1 = z.2} ∧ (∀ e, IsHeightAt S p a e) ∧ StrictMono G ∧
          ∀ x ∈ U, G (h x) = a (f x) := by
  have hδ : ∀ x, ∃ d, IsSpoke F q h κ x d := fun x => by
    obtain ⟨U, hU, d, -, hd⟩ := hq.exists_spokes x
    exact ⟨_, hd ⟨x, mem_of_mem_nhds hU⟩⟩
  choose δ hδ using hδ
  have h0 : ∀ x, δ x 0 = q x := fun x => by
    obtain ⟨-, c, hc0, -, hc⟩ := hδ x
    rw [← hc, hc0]
  have h1 : ∀ x, δ x 1 = q (κ (h x)) := fun x => by
    obtain ⟨-, c, -, hc1, hc⟩ := hδ x
    rw [← hc, hc1]
  obtain ⟨c₀, hc0, hc1, hc⟩ := hp.exists_liftEnd (e := e₀) (d := δ x₀) ((h0 x₀).trans he.symm)
    (hδ x₀).1
  obtain ⟨J, τ, hJo, hJ, hvJ, hτ, hτ0, hτκ, hcl⟩ := exists_maximal_lift hp.isLocalHomeomorph
    (κ := q ∘ κ) (hq.isDevelopment.isLocalHomeomorph.continuous.comp hq.continuous_axis)
    (v₀ := h x₀) (e := c₀ 1) ((hc 1).trans (h1 x₀))
  let f : D → E := fun x => liftEnd p (τ (h x)) (backwards (δ x))
  have hb : ∀ x, IsLeafMap F (backwards (δ x)) := fun x =>
    (hδ x).1.comp unitInterval.continuous_symm
  have hb0 : ∀ x, backwards (δ x) 0 = q (κ (h x)) := fun x => by simp [backwards, h1]
  have hb1 : ∀ x, backwards (δ x) 1 = q x := fun x => by simp [backwards, h0]
  have hf : ∀ x, h x ∈ J → ∃ c : C(I, E), c 0 = τ (h x) ∧ c 1 = f x ∧
      ∀ t, p (c t) = backwards (δ x) t := fun x hx =>
    hp.exists_liftEnd ((hb0 x).trans (hτκ _ hx).symm) (hb x)
  have hfp : ∀ x, h x ∈ J → p (f x) = q x := fun x hx => by
    obtain ⟨c, -, h2, h3⟩ := hf x hx
    rw [← h2, h3, hb1]
  have hfr : ∀ x, h x ∈ J → liftEnd p (f x) (δ x) = τ (h x) := fun x hx => by
    obtain ⟨c, h1, h2, h3⟩ := hf x hx
    rw [← h1, ← h2, ← liftEnd_backwards hp.isLocalHomeomorph h3, backwards_backwards]
  have hrf : ∀ x e, p e = q x → liftEnd p e (δ x) = τ (h x) → f x = e := fun x e he h2 => by
    obtain ⟨c, h3, h4, h5⟩ := hp.exists_liftEnd ((h0 x).trans he.symm) (hδ x).1
    show liftEnd p (τ (h x)) (backwards (δ x)) = e
    rw [← h2, ← h4, liftEnd_backwards hp.isLocalHomeomorph h5, h3]
  obtain ⟨a₀, ha₀⟩ := hp.exists_isHeightAt
  obtain ⟨g, hg, -, -, hgr⟩ := exists_strictMono_isOpenEmbedding 0 one_pos
  have ha : ∀ e, IsHeightAt S p (g ∘ a₀) e := fun e => (ha₀ e).congr (.of_strictMono hg e a₀)
  have haf : ∀ x, h x ∈ J → g (a₀ (τ (h x))) = g (a₀ (f x)) := fun x hx => by
    obtain ⟨c, h1, h2, h3⟩ := hf x hx
    rw [← h1, ← h2]
    refine hS.apply_eq_of_isLeafMap ha hp.isLocalHomeomorph.continuous ?_ 0 1
    rw [funext h3]
    exact hb x
  have hm : StrictMonoOn (g ∘ a₀ ∘ τ) J := by
    refine strictMonoOn_of_sameOrder hJ.ordConnected fun v hv => ?_
    have h2 : IsHeightAt S (p ∘ τ) (g ∘ a₀ ∘ τ) v :=
      (ha (τ v)).comp (hτ.continuousAt (hJo.mem_nhds hv))
    have h3 : IsHeightAt S (q ∘ κ) (h ∘ κ) v :=
      (hq.isHeightAt (κ v)).comp hq.continuous_axis.continuousAt
    rw [show h ∘ κ = id from funext hq.height_axis] at h3
    exact hS.sameOrder_of_isHeightAt
      (h2.congr_map (mem_of_superset (hJo.mem_nhds hv) fun w hw => hτκ w hw)) h3
  obtain ⟨G, hG, hGJ⟩ := exists_strictMono_eqOn hJ.ordConnected hm fun v _ => by
    simpa [Real.ball_eq_Ioo] using hgr (mem_range_self (a₀ (τ v)))
  refine ⟨h ⁻¹' J, f, G, g ∘ a₀, hJo.preimage hq.continuous_height, hvJ,
    hrf x₀ e₀ he (hc1.symm.trans hτ0.symm), ?_, ?_, hfp, ?_, ha, hG,
    fun x hx => (hGJ hx).trans (haf x hx)⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (hp.continuous_liftEnd_spoke hq hδ (A := h ⁻¹' J) (e := fun x => τ (h x))
      (s := Subtype.val) ?_ continuous_subtype_val).2 fun x => hτκ _ x.2
    exact hτ.comp_continuous (hq.continuous_height.comp continuous_subtype_val) fun x => x.2
  · intro x hx x' hx' hxx
    have hh : h x = h x' := hm.injOn hx hx' ((haf x hx).trans ((congrArg (g ∘ a₀) hxx).trans
      (haf x' hx').symm))
    have hqq : q x' = q x := by rw [← hfp x hx, ← hfp x' hx', hxx]
    let P : Path (q x) (q (κ (h x))) := ⟨δ x, h0 x, h1 x⟩
    let P' : Path (q x) (q (κ (h x))) := ⟨δ x', (h0 x').trans hqq, (h1 x').trans (by rw [hh])⟩
    obtain ⟨c, k0, k1, k⟩ := hf x hx
    obtain ⟨c', k0', k1', k'⟩ := hf x' hx'
    have h5 : IsLeafHomotopic F P.symm P'.symm := hp.isLeafHomotopic_of_lift (hb x) (hb x') k k'
      (by rw [k0, k0', hh]) (by rw [k1, k1', hxx])
    have h6 := hq.isDevelopment.liftEnd_congr (e := κ (h x)) rfl h5
    obtain ⟨-, l, l0, l1, hl⟩ := hδ x
    obtain ⟨-, l', l0', l1', hl'⟩ := hδ x'
    have h7 := liftEnd_backwards hq.isDevelopment.isLocalHomeomorph hl
    have h8 := liftEnd_backwards hq.isDevelopment.isLocalHomeomorph hl'
    rw [l0, l1] at h7
    rw [l0', l1', ← hh] at h8
    exact h7.symm.trans (h6.trans h8)
  · have hX : IsClosed {z : D × E | p z.2 = q z.1} :=
      isClosed_eq (hp.isLocalHomeomorph.continuous.comp continuous_snd)
        (hq.isDevelopment.isLocalHomeomorph.continuous.comp continuous_fst)
    have hr : Continuous fun z : {z : D × E | p z.2 = q z.1} => liftEnd p z.1.2 (δ z.1.1) :=
      (hp.continuous_liftEnd_spoke hq hδ (continuous_snd.comp continuous_subtype_val)
        (continuous_fst.comp continuous_subtype_val)).1 fun z => z.2
    have hρ : Continuous fun z : {z : D × E | p z.2 = q z.1} =>
        (h z.1.1, liftEnd p z.1.2 (δ z.1.1)) :=
      (hq.continuous_height.comp (continuous_fst.comp continuous_subtype_val)).prodMk hr
    convert hX.isClosedMap_subtype_val _ (hcl.preimage hρ) using 1
    ext ⟨x, e⟩
    constructor
    · rintro ⟨hx, hxe⟩
      obtain rfl : f x = e := hxe
      exact ⟨⟨(x, f x), hfp x hx⟩, ⟨hx, (hfr x hx).symm⟩, rfl⟩
    · rintro ⟨⟨_, h2⟩, ⟨h3, h4⟩, rfl⟩
      exact ⟨h3, hrf _ _ h2 h4.symm⟩

/-- A space over `Y` with a height is a development if it is covered by open developments. -/
theorem isDevelopment_of_forall_mem_range {E : Type u} [TopologicalSpace E] [T2Space E] {p : E → Y}
    (h : ∀ e, ∃ (D : Type u) (_ : TopologicalSpace D) (j : D → E), IsOpenEmbedding j ∧
      IsDevelopment F S (p ∘ j) ∧ e ∈ range j)
    (ha : ∃ a : E → ℝ, ∀ e, IsHeightAt S p a e) : IsDevelopment F S p := by
  have hp : IsLocalHomeomorph p := isLocalHomeomorph_of_forall_mem_range fun e =>
    let ⟨D, _, j, hj, hD, he⟩ := h e
    ⟨D, _, j, hj, hD.isLocalHomeomorph, he⟩
  refine ⟨hp, fun e d h0 hd => ?_, fun e c hc => ?_, ha⟩ <;> obtain ⟨D, _, j, hj, hD, x, rfl⟩ := h e
  · obtain ⟨c, rfl, hc⟩ := hD.exists_lift x d h0 hd
    exact ⟨(⟨j, hj.continuous⟩ : C(D, E)).comp c, rfl, hc⟩
  · obtain ⟨l, hl0, hl⟩ := hD.exists_lift x ⟨fun t => p (c t), hp.continuous.comp c.continuous⟩
      (congrArg p c.source) hc
    have hlc : j ∘ l = c := (T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective
      (hj.continuous.comp l.continuous) c.continuous (funext hl) 0
      ((congrArg j hl0).trans c.source.symm)
    have hl1 : l 1 = x := hj.injective ((congrFun hlc 1).trans c.target)
    have hl' : (fun t => (p ∘ j) (l t)) = fun t => p (c t) := funext hl
    have := hD.isLeafHomotopic x ⟨l, hl0, hl1⟩
      (show IsLeafMap F fun t => (p ∘ j) (l t) from hl' ▸ hc)
    rwa [show Path.map ⟨l, hl0, hl1⟩ hD.isLocalHomeomorph.continuous = c.map hp.continuous from
      Path.ext hl'] at this

/-- **Extension of developments.**  A development can be extended until a given box lifts with a
given point. -/
theorem IsDevelopment.exists_extension [T2Space Y] [FirstCountableTopology Y]
    (hS : IsCoorientation F S) (hF : NullLoopsClosed F) {E : Type u} [TopologicalSpace E]
    [T2Space E] {p : E → Y} (hp : IsDevelopment F S p) {β : EuclideanSpace ℝ (Fin 2) × ℝ → Y} (hβ : IsBox S β)
    (e : E) (z : EuclideanSpace ℝ (Fin 2) × ℝ) (hz : β z = p e) :
    ∃ (E' : Type u) (_ : TopologicalSpace E') (_ : T2Space E') (p' : E' → Y) (i : E → E')
      (B : EuclideanSpace ℝ (Fin 2) × ℝ → E'), IsDevelopment F S p' ∧ Continuous i ∧
        (∀ x, p' (i x) = p x) ∧ Continuous B ∧ (∀ w, p' (B w) = β w) ∧ B z = i e := by
  obtain ⟨D, _, _, q, h, B, hq, hB, hqB⟩ := hβ.exists_isFan hS hF
  obtain ⟨U, f, G, a, hU, hzU, hf0, hf, hfi, hfp, hcl, ha, hG, hGa⟩ :=
    hq.exists_transfer hS hp (x₀ := B z) (e₀ := e) (by rw [hqB, hz])
  let α : U → D := Subtype.val
  let b : U → E := fun x => f x
  have hα : IsOpenEmbedding α := hU.isOpenEmbedding_subtypeVal
  have hb : IsOpenEmbedding b := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective (.of_comp (g := p) ?_ hp.isLocalHomeomorph
      hf.domRestrict) fun x y hxy => Subtype.ext (hfi x.2 y.2 hxy)
    rw [show p ∘ b = q ∘ α from funext fun x => hfp x x.2]
    exact hq.isDevelopment.isLocalHomeomorph.comp hα.isLocalHomeomorph
  have hs : ∀ x : U, q (α x) = p (b x) := fun x => (hfp x x.2).symm
  have ht : T2Space (GluedSpace α b) := by
    refine GluedSpace.t2Space_of_isOpen hα hb fun x hx y _ => ?_
    obtain ⟨V, W, hV, hW, hxV, hyW, hVW⟩ := isOpen_prod_iff.1 hcl.isOpen_compl x y fun h =>
      hx ⟨⟨x, h.1⟩, rfl⟩
    exact ⟨V, W, hV, hW, hxV, hyW, fun w hwV hwW => @hVW (α w, b w) ⟨hwV, hwW⟩ ⟨w.2, rfl⟩⟩
  have hl := GluedSpace.isOpenEmbedding_inl_of_isOpen hα hb
  have hr := GluedSpace.isOpenEmbedding_inr_of_isOpen hα hb
  refine ⟨GluedSpace α b, inferInstance, ht, GluedSpace.desc q p hs, GluedSpace.inr α b,
    GluedSpace.inl α b ∘ B, isDevelopment_of_forall_mem_range (fun x => ?_)
      ⟨GluedSpace.desc (G ∘ h) a fun x => hGa x x.2, fun x => ?_⟩, GluedSpace.continuous_inr,
    fun x => rfl, GluedSpace.continuous_inl.comp hB, hqB, ?_⟩
  · rcases GluedSpace.exists_inl_or_inr x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨D, inferInstance, _, hl, hq.isDevelopment, mem_range_self y⟩
    · exact ⟨E, inferInstance, _, hr, hp, mem_range_self y⟩
  · rcases GluedSpace.exists_inl_or_inr x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact .of_isOpenEmbedding hl ((hq.isHeightAt y).congr (.of_strictMono hG y h))
    · exact .of_isOpenEmbedding hr (ha y)
  · rw [← hf0]
    exact GluedSpace.inl_seam (a := α) (b := b) ⟨B z, hzU⟩

end FurtherProofs.GraphManifold
