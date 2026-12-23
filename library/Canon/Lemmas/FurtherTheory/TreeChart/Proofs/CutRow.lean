/-
A radial row of balls cut between its last ball and the others.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.CapBall
import Canon.Lemmas.FurtherTheory.TreeChart.Squeezed
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.DiagramRenamed
import Canon.Lemmas.Lasagna.FrameCombination
import Canon.Lemmas.Lasagna.Twist.Base.Cylinder

/-!
# Rows of balls cut in two

A radial row whose last ball lies to the right of the others is a row of two balls: its last ball
and a ball that holds the others, into which a radial row of these is inserted.

## Main results

* `FurtherTheory.TreeChart.IsRadialRow.exists_squeezed`: a row with its balls squeezed.
* `FurtherTheory.TreeChart.IsRadialRow.exists_insertion`: a row cut at a ball around some of its
  balls.
* `FurtherTheory.TreeChart.exists_cutRow`: a row cut between its last ball and the others, and its
  value.
-/

open Set Function Filter Metric Lasagna Knot
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

/-- A compact set on the left of another one lies in a compact convex set, and a plane separates
them. -/
theorem exists_convex_left {B C : Set Space} (hB : IsCompact B) (hC : IsCompact C)
    (hne : C.Nonempty) (h : ∀ x ∈ B, ∀ y ∈ C, x 0 < y 0) :
    ∃ (Q : Set Space) (c : ℝ), IsCompact Q ∧ Convex ℝ Q ∧ Q.Nonempty ∧ B ⊆ Q ∧
      (∀ x ∈ Q, x 0 < c) ∧ ∀ x ∈ C, c < x 0 := by
  have h0 : Continuous fun x : Space => x 0 := by fun_prop
  obtain ⟨y, hy, hmin⟩ := hC.exists_isMinOn hne h0.continuousOn
  have hB' := hB.insert (EuclideanSpace.single 0 (y 0 - 1))
  obtain ⟨x, hx, hmax⟩ := hB'.exists_isMaxOn (insert_nonempty _ _) h0.continuousOn
  have hxy : x 0 < y 0 := by
    rcases hx with rfl | hx
    · simp
    · exact h x hx y hy
  obtain ⟨c, hxc, hcy⟩ := exists_between hxy
  obtain ⟨R, hR⟩ := hB'.isBounded.subset_closedBall 0
  exact ⟨closedBall 0 R ∩ {z | z 0 ≤ x 0}, c,
    (isCompact_closedBall 0 R).inter_right (isClosed_le h0 continuous_const),
    (convex_closedBall 0 R).inter (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _),
    ⟨x, hR hx, le_refl (x 0)⟩,
    fun z hz => ⟨hR (mem_insert_of_mem _ hz), hmax (mem_insert_of_mem _ hz)⟩,
    fun z hz => hz.2.trans_lt hxc, fun z hz => hcy.trans_le (hmin hz)⟩

/-- Positive multiples of the vectors of a positive basis are a positive basis. -/
theorem smul_mem_frames {S : Lasagna.Surface (𝓡 4) R4} {x u w : R4}
    (h : ((⟨x, u⟩, ⟨x, w⟩) : TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ S.frames) {a : ℝ}
    (ha : 0 < a) :
    ((⟨x, a • u⟩, ⟨x, a • w⟩) : TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ S.frames := by
  have h1 := S.mem_frames_of_combination h (a := a) (b := 0) (c := 0) (d := a) (by simp [ha])
  have e1 : a • u + (0 : ℝ) • w = a • u := by rw [zero_smul, add_zero]
  have e2 : (0 : ℝ) • u + a • w = a • w := by rw [zero_smul, zero_add]
  exact e1 ▸ e2 ▸ h1

namespace IsRadialRow

section Cut

variable {κ₁ κ₂ : Type} [Finite κ₁] [Finite κ₂] {L₁ : κ₁ → SphereLink} {L₂ : κ₂ → SphereLink}
  {T M : SphereLink} {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} {K₁ : κ₁ → Set Space}
  {K₂ : κ₂ → Set Space} {s r : ℝ} {P : Set (sphere (0 : R4) 1)}
  {b : Ball (Manifold.Orientation.euclidean 4)}

/-- A ball at the caps of some balls of a row, off the segments over the other links, crosses the
surface along the links in these caps. -/
theorem crosses (h : IsRadialRow D (Sum.elim K₁ K₂) fun _ => s)
    (hM : M.tangents = ⋃ i, (L₁ i).tangents) (hM' : M.framing = ⋃ i, (L₁ i).framing)
    (hb : IsCapBall b P s r) (hP : ∀ i, (L₁ i).carrier ⊆ P)
    (hout : ∀ i, ∀ p ∈ (L₂ i).carrier, ∀ t ∈ Icc s 1, t • (p : R4) ∉ b.image) :
    D.surface.Crosses b M := by
  have hr : r ∈ Icc s 1 := ⟨hb.lt.le, hb.lt_one.le⟩
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rw [h.carrier, OrientedFramedLink.carrier, hM, image_iUnion]
    ext y
    constructor
    · rintro ⟨⟨i | i, p, hp, t, ht, e⟩, q, rfl⟩
      · have h1 := (hb.smul_mem_image_iff (hP i hp) ht.1).1
          (e ▸ mem_image_of_mem _ (sphere_subset_closedBall q.2))
        have h2 := mt (hb.smul_mem_image_ball_iff (hP i hp) ht.1).2
          (e ▸ b.sphereMap_notMem_image_ball q)
        refine ⟨p, mem_iUnion.2 ⟨i, hp⟩, ?_⟩
        rw [e, h1.antisymm (not_lt.1 h2)]
        exact (hb.eventuallyEq_one (hP i hp)).eq_of_nhds
      · exact (hout i p hp t ht (e ▸ mem_image_of_mem _ (sphere_subset_closedBall q.2))).elim
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, hp⟩ := mem_iUnion.1 hp
      exact ⟨⟨.inl i, p, hp, r, hr, (hb.eventuallyEq_one (hP i hp)).eq_of_nhds⟩, mem_range_self p⟩
  · obtain ⟨i, hv⟩ := mem_iUnion.1 (hM ▸ hv)
    have hp := hP i (mem_image_of_mem _ hv)
    refine ⟨v.proj, by simp, ?_⟩
    have e : (⟨b.toFun v.proj, mfderiv (𝓡 4) (𝓡 4) b.toFun (v.proj : R4) (v.proj : R4)⟩ :
      TangentBundle (𝓡 4) R4) = _ := tangentMap_of_eventuallyEq_smul (hb.eventuallyEq_one hp) v.proj
    rw [hb.tangentMap_sphereMap hp, e]
    exact smul_mem_frames (h.frames (.inl i) v hv r hr) hb.radius_pos
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hv⟩ := mem_iUnion.1 (hM' ▸ hv)
    rw [hb.tangentMap_sphereMap (hP i ((L₁ i).proj_mem_carrier_of_mem_framing hv))]
    exact h.normal (.inl i) v hv r hr

/-- **A radial row cut at a ball** around some of its balls: inside the ball and outside it there
are radial rows. -/
theorem exists_insertion (h : IsRadialRow D (Sum.elim K₁ K₂) fun _ => s)
    (hM : M.tangents = ⋃ i, (L₁ i).tangents) (hM' : M.framing = ⋃ i, (L₁ i).framing)
    {Q : Set Space} (hQ : IsCompact Q) (hQv : Convex ℝ Q) (hQn : Q.Nonempty)
    (hKQ : ∀ i, K₁ i ⊆ Q) (hs : 1 / 2 < s) (hb : IsCapBall b (stereoInv '' Q) s r)
    (hin : ∀ i, (D.ball (.inl i)).image ⊆ b.toFun '' ball 0 1)
    (hout : ∀ i, Disjoint (D.ball (.inr i)).image b.image)
    (hout' : ∀ i, ∀ p ∈ (L₂ i).carrier, ∀ t ∈ Icc s 1, t • (p : R4) ∉ b.image) :
    ∃ (D₁ : Lasagna.Diagram L₁ M) (D₂ : Lasagna.Diagram (fun i : Option κ₂ => i.elim M L₂) T),
      IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface ∧ IsRadialRow D₁ K₁ (fun _ => s / r) ∧
      IsRadialRow D₂ (fun i => i.elim Q K₂) (fun i => i.elim r fun _ => s) := by
  have hr0 := hb.radius_pos
  have hP : ∀ i, (L₁ i).carrier ⊆ stereoInv '' Q := fun i p hp => by
    obtain ⟨x, hx, rfl⟩ := h.mem (.inl i) p hp
    exact mem_image_of_mem _ (hKQ i hx)
  have hPv : ∀ i, ∀ v ∈ (L₁ i).tangents, v.proj ∈ stereoInv '' Q := fun i v hv =>
    hP i (mem_image_of_mem _ hv)
  have hPn : ∀ i, ∀ v ∈ (L₁ i).framing, v.proj ∈ stereoInv '' Q := fun i v hv =>
    hP i ((L₁ i).proj_mem_carrier_of_mem_framing hv)
  obtain ⟨D₁, D₂, hins, hn, hsome, hc₂, hf₂, hn₂, hc₁, hf₁, hn₁⟩ :=
    D.exists_insertion_of_crosses b M
      (fun y hy => mem_ball_zero_iff.2 ((hb.norm_le y hy).trans_lt hb.lt_one)) hin hout
      (h.crosses hM hM' hb hP hout')
  refine ⟨D₁, D₂, hins, ?_, ?_⟩
  · -- the row inside the ball
    have hrt : ∀ t ∈ Icc (s / r) 1, r * t ∈ Icc s 1 := fun t ht =>
      ⟨(div_le_iff₀' hr0).1 ht.1, (mul_le_of_le_one_right hr0.le ht.2).trans hb.lt_one.le⟩
    have hcl : ∀ p : sphere (0 : R4) 1, ∀ t ∈ Icc (s / r) 1, t • (p : R4) ∈ closedBall 0 1 :=
      fun p t ht => by
        rw [mem_closedBall_zero_iff, norm_smul_sphere p ((div_pos hb.pos hr0).le.trans ht.1)]
        exact ht.2
    have himg : ∀ p ∈ stereoInv '' Q, ∀ t ∈ Icc (s / r) 1, (r * t) • (p : R4) ∈ b.image :=
      fun p hp t ht => hb.toFun_smul hp ht ▸ mem_image_of_mem _ (hcl p t ht)
    obtain ⟨U, V, f, -, hcU, -, -, -, -, -, -, -, -, hTf, -⟩ := b.exists_inverse
    have hT : ∀ u u' : TangentBundle (𝓡 4) R4, u.proj ∈ closedBall (0 : R4) 1 →
        tangentMap (𝓡 4) (𝓡 4) b.toFun u' = tangentMap (𝓡 4) (𝓡 4) b.toFun u → u' = u :=
      fun u u' hu e => by
        have e' : u'.proj = u.proj := hb.injective (congrArg Bundle.TotalSpace.proj e)
        rw [← hTf u (hcU hu), ← e, hTf u' (hcU (e' ▸ hu))]
    refine ⟨fun i => h.isCompact (.inl i), fun i => h.convex (.inl i), fun i => h.nonempty (.inl i),
      fun i => h.mem (.inl i), fun _ => (lt_div_iff₀ hr0).2 (by linarith [hb.lt_one]),
      fun _ => hb.div_lt_one, fun i => ?_, ?_, fun i v hv t ht => ?_, fun i v hv t ht => ?_⟩
    · have h1 := h.cap (.inl i)
      rw [eventually_nhdsSet_iff_forall] at h1 ⊢
      intro x hx
      have hc : Continuous fun x : Space => (s / r) • (stereoInv x : R4) :=
        (continuous_const_smul (s / r)).comp (continuous_subtype_val.comp continuous_stereoInv)
      filter_upwards [h1 x hx, hc.continuousAt.eventually (hb.eventuallyEq _
        (mem_image_of_mem _ (hKQ i hx)) (s / r) ⟨le_rfl, hb.div_lt_one.le⟩)] with y h1 h2
      refine hb.injective ?_
      rw [h2, smul_smul, mul_div_cancel₀ _ hr0.ne', ← h1, ← hn]
      exact (hins.1 i _ (sphere_subset_closedBall (stereoInv y).2)).symm
    · refine image_injective.2 hb.injective (hc₁.trans ?_)
      rw [h.carrier]
      ext y
      constructor
      · rintro ⟨⟨i | i, p, hp, t, ht, rfl⟩, hy⟩
        · have htr := (hb.smul_mem_image_iff (hP i hp) ht.1).1 hy
          exact ⟨_, ⟨i, p, hp, t / r, ⟨div_le_div_of_nonneg_right ht.1 hr0.le,
            (div_le_one hr0).2 htr⟩, rfl⟩, hb.toFun_div_smul (hP i hp) ⟨ht.1, htr⟩⟩
        · exact (hout' i p hp t ht hy).elim
      · rintro ⟨_, ⟨i, p, hp, t, ht, rfl⟩, rfl⟩
        exact ⟨⟨.inl i, p, hp, r * t, hrt t ht, hb.toFun_smul (hP i hp) ht⟩,
          mem_image_of_mem _ (hcl p t ht)⟩
    · have hp := hPv i v hv
      obtain ⟨⟨q₁, q₂⟩, hq, e⟩ := hf₁.symm.subset
        ⟨smul_mem_frames (h.frames (.inl i) v hv _ (hrt t ht)) hr0, himg _ hp t ht⟩
      obtain rfl := hT ⟨t • (v.proj : R4), (v.proj : R4)⟩ q₁ (hcl _ t ht)
        ((congrArg Prod.fst e).trans (hb.tangentMap_smul hp ht _).symm)
      obtain rfl := hT ⟨t • (v.proj : R4), sphereVec v⟩ q₂ (hcl _ t ht)
        ((congrArg Prod.snd e).trans (hb.tangentMap_smul hp ht _).symm)
      exact hq
    · have hp := hPn i v hv
      obtain ⟨q, hq, e⟩ := hn₁.symm.subset
        ⟨h.normal (.inl i) v hv _ (hrt t ht), himg _ hp t ht⟩
      obtain rfl := hT ⟨t • (v.proj : R4), t • sphereVec v⟩ q (hcl _ t ht)
        (e.trans (by rw [hb.tangentMap_smul hp ht, smul_smul]))
      exact hq
  · -- the row outside it
    have hsc : ∀ t ∈ Icc r 1, t ∈ Icc s 1 := fun t ht => ⟨hb.lt.le.trans ht.1, ht.2⟩
    have hMi : ∀ p ∈ M.carrier, ∃ i, p ∈ (L₁ i).carrier := fun p hp => by
      rw [OrientedFramedLink.carrier, hM, image_iUnion] at hp
      exact mem_iUnion.1 hp
    refine ⟨fun
      | none => hQ
      | some i => h.isCompact (.inr i), fun
      | none => hQv
      | some i => h.convex (.inr i), fun
      | none => hQn
      | some i => h.nonempty (.inr i), fun
      | none => fun p hp => (hMi p hp).elim fun i hp => hP i hp
      | some i => h.mem (.inr i), fun
      | none => hs.trans hb.lt
      | some i => hs, fun
      | none => hb.lt_one
      | some i => hb.lt.trans hb.lt_one, fun
      | none => ?_
      | some i => hsome i ▸ h.cap (.inr i), ?_, fun
      | none => fun v hv t ht => ?_
      | some i => fun v hv t ht => ?_, fun
      | none => fun v hv t ht => ?_
      | some i => fun v hv t ht => ?_⟩
    · rw [hn, eventually_nhdsSet_iff_forall]
      exact fun x hx => (continuous_subtype_val.comp continuous_stereoInv).continuousAt.eventually
        (hb.eventuallyEq_one (mem_image_of_mem _ hx))
    · rw [hc₂, h.carrier]
      ext y
      constructor
      · rintro ⟨⟨i | i, p, hp, t, ht, rfl⟩, hy⟩
        · refine ⟨none, p, ?_, t,
            ⟨not_lt.1 (mt (hb.smul_mem_image_ball_iff (hP i hp) ht.1).2 hy), ht.2⟩, rfl⟩
          obtain ⟨v, hv, rfl⟩ := hp
          exact mem_image_of_mem _ (hM ▸ mem_iUnion.2 ⟨i, hv⟩)
        · exact ⟨some i, p, hp, t, ht, rfl⟩
      · rintro ⟨_ | i, p, hp, t, ht, rfl⟩
        · obtain ⟨i, hp⟩ := hMi p hp
          exact ⟨⟨.inl i, p, hp, t, hsc t ht, rfl⟩,
            mt (hb.smul_mem_image_ball_iff (hP i hp) (hsc t ht).1).1 (not_lt.2 ht.1)⟩
        · exact ⟨⟨.inr i, p, hp, t, ht, rfl⟩,
            fun hy => hout' i p hp t ht (image_mono ball_subset_closedBall hy)⟩
    · obtain ⟨i, hv⟩ := mem_iUnion.1 (hM ▸ hv)
      exact hf₂.symm.subset ⟨h.frames (.inl i) v hv t (hsc t ht),
        mt (hb.smul_mem_image_ball_iff (hPv i v hv) (hsc t ht).1).1 (not_lt.2 ht.1)⟩
    · exact hf₂.symm.subset ⟨h.frames (.inr i) v hv t ht, fun hy =>
        hout' i _ (mem_image_of_mem _ hv) t ht (image_mono ball_subset_closedBall hy)⟩
    · obtain ⟨i, hv⟩ := mem_iUnion.1 (hM' ▸ hv)
      exact hn₂.symm.subset ⟨h.normal (.inl i) v hv t (hsc t ht),
        mt (hb.smul_mem_image_ball_iff (hPn i v hv) (hsc t ht).1).1 (not_lt.2 ht.1)⟩
    · exact hn₂.symm.subset ⟨h.normal (.inr i) v hv t ht, fun hy => hout' i _
        ((L₂ i).proj_mem_carrier_of_mem_framing hv) t ht (image_mono ball_subset_closedBall hy)⟩

end Cut

variable {ι ι' : Type} {L : ι → SphereLink} {L' : ι' → SphereLink} {T : SphereLink}
  {K : ι → Set Space} {s : ι → ℝ}

/-- A radial row with renamed balls. -/
theorem of_renamed [Finite ι] [Finite ι'] {D : Lasagna.Diagram L T} (h : IsRadialRow D K s)
    (e : ι' ≃ ι) (hL : ∀ i, L' i = L (e i)) {D' : Lasagna.Diagram L' T}
    (hb : ∀ i, D'.ball i = D.ball (e i)) (hS : D'.surface = D.surface) :
    IsRadialRow D' (fun i => K (e i)) fun i => s (e i) := by
  obtain rfl := funext hL
  refine ⟨fun i => h.isCompact _, fun i => h.convex _, fun i => h.nonempty _, fun i => h.mem _,
    fun i => h.half_lt _, fun i => h.lt_one _, fun i => hb i ▸ h.cap _, ?_,
    fun i => hS ▸ h.frames _, fun i => hS ▸ h.normal _⟩
  rw [hS, h.carrier]
  ext y
  exact e.surjective.exists (p := fun i => ∃ p ∈ (L i).carrier, ∃ t ∈ Icc (s i) 1, y = t • (p : R4))

variable {N : ℕ} {k : Type} [CommRing k]

/-- The balls of a radial row squeezed into neighbourhoods of their caps. -/
theorem exists_squeezed (A : Theory.{0} k N) [Fintype ι] [LinearOrder ι] {D : Lasagna.Diagram L T}
    (h : IsRadialRow D K s) {O : ι → Set R4} (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, ∀ x ∈ K i, s i • (stereoInv x : R4) ∈ O i) :
    ∃ D' : Lasagna.Diagram L T, IsRadialRow D' K s ∧ (∀ i, (D'.ball i).image ⊆ O i) ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  obtain ⟨D', hS, hi, hW, hv⟩ := TreeChart.exists_squeezed A D h.isCompact h.convex h.nonempty h.mem
    hO fun i x hx => (h.cap i).self_of_nhdsSet x hx ▸ hKO i x hx
  refine ⟨D', ⟨h.isCompact, h.convex, h.nonempty, h.mem, h.half_lt, h.lt_one, fun i => ?_,
    hS ▸ h.carrier, hS ▸ h.frames, hS ▸ h.normal⟩, fun i => (hi i).trans inter_subset_right, hv⟩
  obtain ⟨W, hWo, hKW, hWe⟩ := hW i
  have h1 : ∀ᶠ x in 𝓝ˢ (K i), (stereoInv x : R4) ∈ W :=
    (hWo.preimage (continuous_subtype_val.comp continuous_stereoInv)).mem_nhdsSet.2 hKW
  filter_upwards [h.cap i, h1] with x hx hxW
  exact (hWe ⟨hxW, sphere_subset_closedBall (stereoInv x).2⟩).trans hx

end IsRadialRow

variable {N : ℕ} {k : Type} [CommRing k]

/-- **A radial row cut between its last ball and the others**, if the last ball lies to the right of
them: the others lie in a ball, and there they are a radial row. -/
theorem exists_cutRow (A : Theory.{0} k N) {n : ℕ} {L : Fin (n + 1) → SphereLink}
    {T M : SphereLink} {D : Lasagna.Diagram L T} {K : Fin (n + 1) → Set Space} {s : ℝ}
    (h : IsRadialRow D K fun _ => s) (hK : ∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, x 0 < y 0)
    (hM : M.tangents = ⋃ i : Fin n, (L i.castSucc).tangents)
    (hM' : M.framing = ⋃ i : Fin n, (L i.castSucc).framing) :
    ∃ (D₁ : Lasagna.Diagram (fun i : Fin n => L i.castSucc) M) (s₁ : ℝ)
      (D₂ : Lasagna.Diagram (fun b => bif b then L (Fin.last n) else M) T)
      (K₂ : Bool → Set Space) (s₂ : Bool → ℝ) (c : ℝ),
      IsRadialRow D₁ (fun i => K i.castSucc) (fun _ => s₁) ∧ IsRadialRow D₂ K₂ s₂ ∧
      (∀ x ∈ K₂ false, x 0 < c) ∧ (∀ x ∈ K₂ true, c < x 0) ∧
      ∀ (d : Fin (n + 1) → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) (d₂ : Bool → ℤ × ℤ)
        (w : ∀ b, A.space (bif b then L (Fin.last n) else M) (d₂ b)),
        DirectSum.of (fun p => A.space M p) (d₂ false) (w false) =
            DirectSum.of (fun p => A.space M p) _ (A.evaluate D₁ _ fun i => v i.castSucc) →
          DirectSum.of (fun p => A.space (L (Fin.last n)) p) (d₂ true) (w true) =
            DirectSum.of (fun p => A.space (L (Fin.last n)) p) _ (v (Fin.last n)) →
          DirectSum.of (fun p => A.space T p) (D₂.surface.degree N d₂) (A.evaluate D₂ d₂ w) =
            DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  -- the new ball
  obtain ⟨Q, c, hQ, hQv, hQn, hKQ, hQc, hcK⟩ := exists_convex_left
    (isCompact_iUnion fun i : Fin n => h.isCompact i.castSucc) (h.isCompact (Fin.last n))
    (h.nonempty _) fun x hx y hy => by
      obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      exact hK _ _ (Fin.castSucc_lt_last i) x hx y hy
  obtain ⟨O, O', hO, hO', hOO', hcone, hcone', hQO, hKO⟩ := exists_cones c
  have hs := h.half_lt (Fin.last n)
  have hs0 : 0 < s := by linarith
  obtain ⟨b, r, hb, hbO⟩ := exists_isCapBall hQ hQv hQn hO hcone (fun x hx => hQO x (hQc x hx)) hs0
    (h.lt_one (Fin.last n))
  -- the last ball is put behind the others
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    { toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
      invFun := Fin.lastCases (.inr ()) .inl
      left_inv := by rintro (i | i) <;> simp
      right_inv := fun i => Fin.lastCases (by simp) (fun i => by simp) i }
  let _ := sumOrder (Fin n) Unit
  let _ := optionOrder Unit
  obtain ⟨D₀, hb₀, hS₀, hv₀⟩ := A.exists_renamed D e
    (L' := Sum.elim (fun i => L i.castSucc) fun _ => L (Fin.last n)) (by rintro (i | i) <;> rfl)
  have e₀ : (fun i => K (e i)) = Sum.elim (fun i => K i.castSucc) fun _ => K (Fin.last n) :=
    funext (by rintro (i | i) <;> rfl)
  have h₀ := e₀ ▸ h.of_renamed e (by rintro (i | i) <;> rfl) hb₀ hS₀
  -- the balls are squeezed into the new ball and off it, and the row is cut
  obtain ⟨D', h', hi', hv'⟩ := h₀.exists_squeezed A
    (O := Sum.elim (fun _ => b.toFun '' ball 0 1) fun _ => O') (by
      rintro (i | i)
      exacts [b.isOpen_image_ball, hO']) (by
      rintro (i | i) x hx
      · exact (hb.smul_mem_image_ball_iff (mem_image_of_mem _ (hKQ (mem_iUnion.2 ⟨i, hx⟩)))
          le_rfl).2 hb.lt
      · exact hcone' s hs0 _ (hKO x (hcK x hx)))
  obtain ⟨D₁, D₂, hins, h₁, h₂⟩ := h'.exists_insertion hM hM' hQ hQv hQn
    (fun i => (subset_iUnion _ i).trans hKQ) hs hb (fun i => hi' (.inl i))
    (fun i => hOO'.symm.mono (hi' (.inr i)) hbO) fun i p hp t ht hy => by
      obtain ⟨x, hx, rfl⟩ := h.mem (Fin.last n) p hp
      exact disjoint_left.1 hOO' (hbO hy) (hcone' t (hs0.trans_le ht.1) _ (hKO x (hcK x hx)))
  -- the two balls outside are numbered by `Bool`
  let e' : Bool ≃ Option Unit :=
    { toFun := fun b => bif b then some () else none
      invFun := Option.isSome
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  have he' : StrictMono e'.symm := by
    rintro (_ | i) (_ | j) hij
    · exact absurd hij (lt_irrefl _)
    · exact Bool.false_lt_true
    · exact absurd hij (not_lt_bot (α := WithBot Unit))
    · exact absurd hij (lt_irrefl _)
  obtain ⟨D₃, hb₃, hS₃⟩ := D₂.exists_relabel e' (L' := fun b => bif b then L (Fin.last n) else M)
    (by rintro (_ | _) <;> rfl)
  refine ⟨D₁, s / r, D₃, _, _, c, h₁, h₂.of_renamed e' (by rintro (_ | _) <;> rfl) hb₃ hS₃, hQc,
    hcK, fun d v d₂ w hw hw' => ?_⟩
  refine Eq.trans ?_ ((A.evaluate_comp' D₁ D₂ D' hins (fun i => d i.castSucc)
    (fun _ => d (Fin.last n)) (fun i => v i.castSucc) (fun _ => v (Fin.last n))).symm.trans
      ((hv' _ _).trans (hv₀ d v _ _ (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl) ?_)))
  · refine (A.of_evaluate_eq_of_isCarriedTo D₂ D₃ (f := Diffeomorph.refl _ _ ∞) (e := e'.symm)
      (g := fun _ => Diffeomorph.refl _ _ ∞)
      ⟨by simp [hS₃, Diffeomorph.coe_refl],
        by simp [hS₃, tangentMap_id, Prod.map, Diffeomorph.coe_refl],
        by simp [hS₃, tangentMap_id, Diffeomorph.coe_refl],
        fun i => by simp [hb₃, Diffeomorph.coe_refl],
        fun i p => by simp [hb₃, Diffeomorph.coe_refl],
        fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
        fun
          | none => M.isMappedTo_refl
          | some _ => (L (Fin.last n)).isMappedTo_refl⟩
      (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
      (fun p _ => rfl) (d := fun i : Option Unit =>
        i.elim (D₁.surface.degree N fun i => d i.castSucc) fun _ => d (Fin.last n))
      (v := fun
        | none => A.evaluate D₁ _ fun i => v i.castSucc
        | some _ => v (Fin.last n)) fun
        | none => hw.trans (congrArg _ (A.transport_refl' _ _ _ _ _).symm)
        | some _ => hw'.trans (congrArg _ (A.transport_refl' _ _ _ _ _).symm)).trans ?_
    rw [koszulSign_of_strictMono he', Units.val_one, one_smul]
    congr 2
    funext i
    rcases i with _ | i <;> rfl
  · rintro (i | i) (j | j) hij hji
    · exact absurd (Sum.lex_inl_inl.1 hij) (lt_asymm hji)
    · exact absurd (Fin.castSucc_lt_last i) (lt_asymm hji)
    · exact absurd hij Sum.lex_inr_inl
    · exact absurd hji (lt_irrefl _)

end FurtherTheory.TreeChart

end
