/-
Strips of a bordered surface that separate two discs, which may lie in two components.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.TwoDiscStrips

/-!
# Strips that separate two discs

A compact oriented surface with boundary, all of whose components meet one of two discs, has
strips off the discs that cut it into two pieces, one about each disc.  If the surface is not
connected, it has two components, and each of them has strips beside its disc.

## Main results

* `FurtherProofs.ContactClass.exists_crossStrips_separating`: the strips.
-/

open Set Function Filter Topology Metric AlgebraicTopology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact FarFloer.Contact.BandedDisc

variable {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]
  {i i' : EuclideanSpace ℝ (Fin 2) → K}

omit [T2Space K] [CompactSpace K] [IsManifold (𝓡∂ 2) ∞ K] in
/-- The middle line of a strip is compact. -/
theorem IsCrossStrips.isCompact_middle {k : ℕ} {S : Fin k → ℝ × ℝ → K} {G : Fin k → K → ℝ × ℝ}
    (h : IsCrossStrips S G) (l : Fin k) : IsCompact (S l '' (Icc 0 1 ×ˢ {0})) :=
  (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
    ((h.contMDiffOn_strip l).continuousOn.mono fun p hp =>
      ⟨hp.1, by rw [mem_singleton_iff.1 hp.2]; norm_num⟩)

/-- **Strips beside a disc in a part of a surface** that is open, closed and connected. -/
theorem exists_crossStrips_part (o : Manifold.Orientation (𝓡∂ 2) K) {W : Opens K}
    (hW : IsClosed (W : Set K)) (hc : IsPreconnected (W : Set K))
    (hb : ((W : Set K) ∩ (𝓡∂ 2).boundary K).Nonempty)
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i) (hinj : Injective i)
    (hiW : ∀ v, i v ∈ W) :
    ∃ (k : ℕ) (S : Fin k → ℝ × ℝ → K) (G : Fin k → K → ℝ × ℝ) (U : Set K), IsCrossStrips S G ∧
      (∀ l, S l '' stripBox ⊆ W) ∧ eulerCharacteristic ((𝓡∂ 2).interior W) = 1 - k ∧
      (∀ l, Disjoint (S l '' stripBox) (i '' closedBall 0 1)) ∧ IsOpen U ∧ IsPreconnected U ∧
      U = ((W : Set K) ∩ (𝓡∂ 2).interior K) \
        (i '' closedBall 0 1 ∪ ⋃ l, S l '' (Icc 0 1 ×ˢ {0})) ∧
      (closure U ∩ i '' closedBall 0 1).Nonempty ∧
      ∃ p ∈ closure U ∩ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0}) := by
  classical
  have : CompactSpace W := isCompact_iff_compactSpace.1 hW.isCompact
  have : ConnectedSpace W := isConnected_iff_connectedSpace.1 ⟨⟨_, hiW 0⟩, hc⟩
  let i₁ : EuclideanSpace ℝ (Fin 2) → W := fun v => ⟨i v, hiW v⟩
  have hi₁ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i₁ := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val W (i₁ v)) (hi v)
      (IsInducing.subtypeVal.continuousAt_iff.2 (hi v).contMDiffAt.continuousAt)
  have hb₁ : ((𝓡∂ 2).boundary W).Nonempty := by
    obtain ⟨x, hx, hxb⟩ := hb
    exact ⟨⟨x, hx⟩, by rw [ModelWithCorners.boundary_open]; exact hxb⟩
  obtain ⟨k, S, G, hS, hχ, hd, hp, p, hpb, hpS⟩ := exists_crossStrips_ball (o.restrictOpens W) hb₁
    hi₁ fun v w h => hinj (congrArg Subtype.val h)
  have hval : ∀ A : Set (ℝ × ℝ), ∀ l, (Subtype.val ∘ S l) '' A = Subtype.val '' (S l '' A) :=
    fun A l => image_comp _ _ _
  have hi₁' : ∀ A, i '' A = Subtype.val '' (i₁ '' A) := fun A => image_comp Subtype.val i₁ A
  let r : K → W := fun x => if h : x ∈ W then ⟨x, h⟩ else i₁ 0
  have hr : ∀ x : W, r x = x := fun x => dif_pos x.2
  let C : Set W := i₁ '' closedBall 0 1 ∪ ⋃ l, S l '' (Icc 0 1 ×ˢ {0})
  have hC : IsClosed C := (((isCompact_closedBall 0 1).image hi₁.contMDiff.continuous).union
    (isCompact_iUnion fun l => hS.isCompact_middle l)).isClosed
  have hemb : IsOpenEmbedding (Subtype.val : W → K) := W.2.isOpenEmbedding_subtypeVal
  have hUW : Subtype.val '' ((𝓡∂ 2).interior W \ C) = ((W : Set K) ∩ (𝓡∂ 2).interior K) \
      (i '' closedBall 0 1 ∪ ⋃ l, (Subtype.val ∘ S l) '' (Icc 0 1 ×ˢ {0})) := by
    rw [image_sdiff Subtype.val_injective, ModelWithCorners.interior_open,
      image_preimage_eq_inter_range, Subtype.range_coe, inter_comm, image_union, image_iUnion, hi₁']
    simp only [hval]
  have hin : ∀ v, i₁ v ∈ (𝓡∂ 2).interior W := fun v => by
    rw [← mem_preimage, hi₁.preimage_interior (by simp), ModelWithCorners.interior_eq_univ]
    exact mem_univ v
  have hcl : ∀ {x : W}, x ∈ closure ((𝓡∂ 2).interior W \ C) →
      (x : K) ∈ closure (Subtype.val '' ((𝓡∂ 2).interior W \ C)) := fun h =>
    image_closure_subset_closure_image continuous_subtype_val ⟨_, h, rfl⟩
  refine ⟨k, fun l => Subtype.val ∘ S l, fun l => G l ∘ r, Subtype.val '' ((𝓡∂ 2).interior W \ C),
    ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l q hq => ?_, fun l m hlm => ?_, fun l q hq => ?_⟩,
    fun l => ?_, hχ, fun l => ?_, ?_, hp.image _ continuous_subtype_val.continuousOn, hUW, ?_, ?_⟩
  · exact contMDiff_subtype_val.comp_contMDiffOn (hS.contMDiffOn_strip l)
  · rw [hval]
    exact hemb.isOpenMap _ (hS.isOpen_image l)
  · rintro _ ⟨q, hq, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_subtype_iff (x := S l q)).1 ?_)
    have : (fun x : W => (G l ∘ r) x) = G l := funext fun x => congrArg (G l) (hr x)
    rw [this]
    exact (hS.contMDiffOn_inv l).contMDiffAt ((hS.isOpen_image l).mem_nhds ⟨q, hq, rfl⟩)
  · show G l (r (S l q)) = q
    rw [hr, hS.inv_apply l q hq]
  · show Disjoint ((Subtype.val ∘ S l) '' stripBox) ((Subtype.val ∘ S m) '' stripBox)
    rw [hval, hval]
    exact (disjoint_image_iff Subtype.val_injective).2 (hS.disjoint_image hlm)
  · rw [← hS.strip_mem_boundary_iff l q hq, ModelWithCorners.boundary_open]
    rfl
  · rintro _ ⟨q, -, rfl⟩
    exact (S l q).2
  · rw [hval, hi₁']
    exact (disjoint_image_iff Subtype.val_injective).2 (hd l)
  · exact hemb.isOpenMap _ (((𝓡∂ 2).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)).sdiff hC)
  · let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hvC : i₁ v ∉ ⋃ l, S l '' (Icc 0 1 ×ˢ {0}) := fun h => by
      obtain ⟨l, q, hq, e⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hd l) ⟨q, ⟨hq.1, by rw [mem_singleton_iff.1 hq.2]; norm_num⟩, e⟩
        ⟨v, mem_closedBall_zero_iff.2 hv.le, rfl⟩
    have ht : Tendsto (fun t : ℝ => i₁ (t • v)) (𝓝 1) (𝓝 (i₁ v)) :=
      (hi₁.contMDiff.continuous.comp (by fun_prop : Continuous fun t : ℝ => t • v)).tendsto' 1 _
        (congrArg i₁ (one_smul ℝ v))
    refine ⟨i v, hcl (mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_),
      v, mem_closedBall_zero_iff.2 hv.le, rfl⟩
    filter_upwards [nhdsWithin_le_nhds (ht.eventually ((isCompact_iUnion
      fun l => hS.isCompact_middle l).isClosed.isOpen_compl.mem_nhds hvC)),
      self_mem_nhdsWithin] with t h1 (h2 : 1 < t)
    refine ⟨hin _, fun h => h.elim (fun ⟨w, hw, e⟩ => ?_) h1⟩
    obtain rfl : w = t • v := hinj (congrArg Subtype.val e)
    rw [mem_closedBall_zero_iff, norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith)] at hw
    exact hw.not_gt h2
  · refine ⟨p, ⟨hcl ?_, ?_⟩, fun l hl => ?_⟩
    · rw [sdiff_eq, inter_comm]
      refine (𝓡∂ 2).dense_interior.open_subset_closure_inter hC.isOpen_compl fun h => ?_
      rcases h with ⟨v, -, rfl⟩ | h
      · exact ((𝓡∂ 2).compl_interior.ge hpb : _ ∉ _) (hin v)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact hpS l hl
    · rw [ModelWithCorners.boundary_open] at hpb
      exact hpb
    · rw [hval] at hl
      exact hpS l ((Subtype.val_injective.mem_set_image).1 hl)

omit [T2Space K] [CompactSpace K] [IsManifold (𝓡∂ 2) ∞ K] in
/-- Two families of disjoint strips are one. -/
theorem IsCrossStrips.append {k k' : ℕ} {S : Fin k → ℝ × ℝ → K} {G : Fin k → K → ℝ × ℝ}
    {S' : Fin k' → ℝ × ℝ → K} {G' : Fin k' → K → ℝ × ℝ} (h : IsCrossStrips S G)
    (h' : IsCrossStrips S' G') (hd : ∀ l m, Disjoint (S l '' stripBox) (S' m '' stripBox)) :
    IsCrossStrips (Fin.append S S') (Fin.append G G') := by
  have hdj : ∀ l m, l ≠ m →
      Disjoint (Fin.append S S' l '' stripBox) (Fin.append S S' m '' stripBox) := by
    refine Fin.addCases (fun l => ?_) fun l => ?_ <;>
      refine Fin.addCases (fun m => ?_) fun m => ?_ <;> intro hlm <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [h.disjoint_image fun e => hlm (e ▸ rfl), hd l m, (hd m l).symm,
      h'.disjoint_image fun e => hlm (e ▸ rfl)]
  refine ⟨Fin.addCases (fun l => ?_) fun l => ?_, Fin.addCases (fun l => ?_) fun l => ?_,
    Fin.addCases (fun l => ?_) fun l => ?_, Fin.addCases (fun l => ?_) fun l => ?_, hdj,
    Fin.addCases (fun l => ?_) fun l => ?_⟩ <;> simp only [Fin.append_left, Fin.append_right]
  exacts [h.contMDiffOn_strip l, h'.contMDiffOn_strip l, h.isOpen_image l, h'.isOpen_image l,
    h.contMDiffOn_inv l, h'.contMDiffOn_inv l, h.inv_apply l, h'.inv_apply l,
    h.strip_mem_boundary_iff l, h'.strip_mem_boundary_iff l]

/-- The Euler characteristic of the interior of a surface in two parts. -/
theorem eulerCharacteristic_interior_add {W W' : Opens K} (hW : IsClosed (W : Set K))
    (hW' : IsClosed (W' : Set K)) (hd : Disjoint (W : Set K) W') (hu : (W : Set K) ∪ W' = univ) :
    eulerCharacteristic ((𝓡∂ 2).interior K) =
      eulerCharacteristic ((𝓡∂ 2).interior W) + eulerCharacteristic ((𝓡∂ 2).interior W') := by
  have hfin : ∀ {V : Opens K}, IsClosed (V : Set K) →
      ∃ N, IsHomologyFinite ((𝓡∂ 2).interior V) N := fun {V} hV => by
    have : CompactSpace V := isCompact_iff_compactSpace.1 hV.isCompact
    obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) V
    obtain ⟨E, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := V)
    exact ⟨N, hN.of_homotopyEquiv E⟩
  have himg : ∀ V : Opens K, Subtype.val '' (𝓡∂ 2).interior V = (V : Set K) ∩ (𝓡∂ 2).interior K :=
    fun V => by
      rw [ModelWithCorners.interior_open, image_preimage_eq_inter_range, Subtype.range_coe,
        inter_comm]
  have ho : ∀ V : Opens K, IsOpen (Subtype.val '' (𝓡∂ 2).interior V) := fun V => by
    rw [himg]
    exact V.2.inter ((𝓡∂ 2).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  let e := fun V : Opens K => IsEmbedding.subtypeVal.homeomorphImage ((𝓡∂ 2).interior V)
  obtain ⟨N, hN⟩ := hfin hW
  obtain ⟨N', hN'⟩ := hfin hW'
  have he : IsEmpty ↥(Subtype.val '' (𝓡∂ 2).interior W ∩ Subtype.val '' (𝓡∂ 2).interior W') :=
    ⟨fun ⟨x, hx, hx'⟩ => disjoint_left.1 hd (himg W ▸ hx).1 (himg W' ▸ hx').1⟩
  have h0 := @eulerCharacteristic_of_isEmpty _ _ he
  have h := (IsHomologyFinite.union_of_isOpen (ho W) (ho W')
    ((hN.mono (le_max_left N N')).of_homeomorph (e W))
    ((hN'.mono (le_max_right N N')).of_homeomorph (e W'))
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le _))).2
  rw [h0, sub_zero, ← eulerCharacteristic_eq_of_homeomorph (e W),
    ← eulerCharacteristic_eq_of_homeomorph (e W')] at h
  rw [← h, himg, himg, ← union_inter_distrib_right, hu, univ_inter]

/-- **Strips that separate two discs.**  A compact oriented surface whose components all have a
boundary and meet one of two disjoint discs has strips off the discs that cut it into two pieces,
one about each disc. -/
theorem exists_crossStrips_separating (o : Manifold.Orientation (𝓡∂ 2) K)
    (hb : ∀ x : K, (connectedComponent x ∩ (𝓡∂ 2).boundary K).Nonempty)
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i) (hinj : Injective i)
    (hi' : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i') (hinj' : Injective i')
    (hd : Disjoint (range i) (range i'))
    (hc : ∀ x : K, i 0 ∈ connectedComponent x ∨ i' 0 ∈ connectedComponent x) :
    ∃ (k : ℕ) (S : Fin k → ℝ × ℝ → K) (G : Fin k → K → ℝ × ℝ) (U V : Set K), IsCrossStrips S G ∧
      eulerCharacteristic ((𝓡∂ 2).interior K) = 2 - k ∧
      (∀ l, Disjoint (S l '' stripBox) (i '' closedBall 0 1)) ∧
      (∀ l, Disjoint (S l '' stripBox) (i' '' closedBall 0 1)) ∧
      IsOpen U ∧ IsOpen V ∧ IsPreconnected U ∧ IsPreconnected V ∧ Disjoint U V ∧
      U ∪ V = (𝓡∂ 2).interior K \
        (i '' closedBall 0 1 ∪ i' '' closedBall 0 1 ∪ ⋃ l, S l '' (Icc 0 1 ×ˢ {0})) ∧
      (closure U ∩ i '' closedBall 0 1).Nonempty ∧ (closure V ∩ i' '' closedBall 0 1).Nonempty ∧
      (∃ p ∈ closure U ∩ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0})) ∧
      ∃ p ∈ closure V ∩ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0}) := by
  by_cases hii : i' 0 ∈ connectedComponent (i 0)
  · have : ConnectedSpace K := connectedSpace_iff_connectedComponent.2 ⟨i 0, eq_univ_of_forall
      fun x => by
        rcases hc x with h | h
        · rw [← connectedComponent_eq h]
          exact mem_connectedComponent
        · rw [connectedComponent_eq hii, ← connectedComponent_eq h]
          exact mem_connectedComponent⟩
    exact exists_crossStrips_two_balls o ((hb (i 0)).mono inter_subset_right) hi hinj hi' hinj' hd
  have hdis : Disjoint (connectedComponent (i 0)) (connectedComponent (i' 0)) :=
    connectedComponent_disjoint fun h => hii (h ▸ mem_connectedComponent)
  have hun : connectedComponent (i 0) ∪ connectedComponent (i' 0) = univ :=
    eq_univ_of_forall fun x => (hc x).imp (fun h => by
      rw [← connectedComponent_eq h]
      exact mem_connectedComponent) fun h => by
      rw [← connectedComponent_eq h]
      exact mem_connectedComponent
  have hcompl : connectedComponent (i' 0) = (connectedComponent (i 0))ᶜ :=
    (IsCompl.of_eq hdis.inter_eq hun).compl_eq.symm
  let W : Opens K := ⟨connectedComponent (i 0), by
    rw [← isClosed_compl_iff, ← hcompl]
    exact isClosed_connectedComponent⟩
  let W' : Opens K := ⟨connectedComponent (i' 0), by
    rw [hcompl, isOpen_compl_iff]
    exact isClosed_connectedComponent⟩
  have hiW : ∀ v, i v ∈ W := fun v => (isPreconnected_range
    hi.contMDiff.continuous).subset_connectedComponent (mem_range_self 0) (mem_range_self v)
  have hiW' : ∀ v, i' v ∈ W' := fun v => (isPreconnected_range
    hi'.contMDiff.continuous).subset_connectedComponent (mem_range_self 0) (mem_range_self v)
  obtain ⟨k, S, G, U, hS, hSW, hχ, hSi, hUo, hUc, hU, hUi, p, hp, hpS⟩ :=
    exists_crossStrips_part o isClosed_connectedComponent isPreconnected_connectedComponent
      (hb _) hi hinj hiW
  obtain ⟨k', S', G', V, hS', hSW', hχ', hSi', hVo, hVc, hV, hVi, p', hp', hpS'⟩ :=
    exists_crossStrips_part o isClosed_connectedComponent isPreconnected_connectedComponent
      (hb _) hi' hinj' hiW'
  have hbox : Icc (0 : ℝ) 1 ×ˢ {0} ⊆ stripBox := fun q hq =>
    ⟨hq.1, by rw [mem_singleton_iff.1 hq.2]; norm_num⟩
  have hm : (⋃ l, Fin.append S S' l '' (Icc 0 1 ×ˢ {0})) =
      (⋃ l, S l '' (Icc 0 1 ×ˢ {0})) ∪ ⋃ l, S' l '' (Icc 0 1 ×ˢ {0}) := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩
      revert hl
      refine Fin.addCases (fun l hl => ?_) (fun l hl => ?_) l
      · exact Or.inl ⟨l, by rwa [Fin.append_left] at hl⟩
      · exact Or.inr ⟨l, by rwa [Fin.append_right] at hl⟩
    · rintro (⟨l, hl⟩ | ⟨l, hl⟩)
      · exact ⟨Fin.castAdd k' l, by rwa [Fin.append_left]⟩
      · exact ⟨Fin.natAdd k l, by rwa [Fin.append_right]⟩
  have hBW : i '' closedBall 0 1 ⊆ W := image_subset_iff.2 fun v _ => hiW v
  have hBW' : i' '' closedBall 0 1 ⊆ W' := image_subset_iff.2 fun v _ => hiW' v
  have hmW : (⋃ l, S l '' (Icc 0 1 ×ˢ {0})) ⊆ W :=
    iUnion_subset fun l => (image_mono hbox).trans (hSW l)
  have hmW' : (⋃ l, S' l '' (Icc 0 1 ×ˢ {0})) ⊆ W' :=
    iUnion_subset fun l => (image_mono hbox).trans (hSW' l)
  have hUW : U ⊆ W := hU.le.trans fun x hx => hx.1.1
  have hVW : V ⊆ W' := hV.le.trans fun x hx => hx.1.1
  refine ⟨k + k', Fin.append S S', Fin.append G G', U, V,
    hS.append hS' fun l m => hdis.mono (hSW l) (hSW' m), ?_, Fin.addCases (fun l => ?_) fun l => ?_,
    Fin.addCases (fun l => ?_) fun l => ?_, hUo, hVo, hUc, hVc, hdis.mono hUW hVW, ?_, hUi, hVi,
    ⟨p, hp, Fin.addCases (fun l => ?_) fun l => ?_⟩,
    p', hp', Fin.addCases (fun l => ?_) fun l => ?_⟩
  · rw [eulerCharacteristic_interior_add (W := W) (W' := W') isClosed_connectedComponent
      isClosed_connectedComponent hdis hun, hχ, hχ']
    push_cast
    ring
  · rw [hm]
    ext x
    rcases hun.ge (mem_univ x) with hx | hx
    · have hx' : x ∉ (W' : Set K) := disjoint_left.1 hdis hx
      have h1 : x ∉ i' '' closedBall 0 1 := fun h => hx' (hBW' h)
      have h2 : x ∉ ⋃ l, S' l '' (Icc 0 1 ×ˢ {0}) := fun h => hx' (hmW' h)
      rw [hU, mem_union, or_iff_left fun h => hx' (hVW h)]
      simp only [Set.mem_sdiff, mem_inter_iff, mem_union, h1, h2, or_false]
      exact and_congr_left fun _ => and_iff_right hx
    · have hx' : x ∉ (W : Set K) := disjoint_right.1 hdis hx
      have h1 : x ∉ i '' closedBall 0 1 := fun h => hx' (hBW h)
      have h2 : x ∉ ⋃ l, S l '' (Icc 0 1 ×ˢ {0}) := fun h => hx' (hmW h)
      rw [hV, mem_union, or_iff_right fun h => hx' (hUW h)]
      simp only [Set.mem_sdiff, mem_inter_iff, mem_union, h1, h2, false_or]
      exact and_congr_left fun _ => and_iff_right hx
  · rw [Fin.append_left]
    exact hSi l
  · rw [Fin.append_right]
    exact hdis.symm.mono (hSW' l) hBW
  · rw [Fin.append_left]
    exact hdis.mono (hSW l) hBW'
  · rw [Fin.append_right]
    exact hSi' l
  · rw [Fin.append_left]
    exact hpS l
  · rw [Fin.append_right]
    exact fun h => disjoint_left.1 hdis (closure_minimal hUW isClosed_connectedComponent hp.1)
      (hSW' l (image_mono hbox h))
  · rw [Fin.append_left]
    exact fun h => disjoint_left.1 hdis (hSW l (image_mono hbox h))
      (closure_minimal hVW isClosed_connectedComponent hp'.1)
  · rw [Fin.append_right]
    exact hpS' l

end FurtherProofs.ContactClass

end
