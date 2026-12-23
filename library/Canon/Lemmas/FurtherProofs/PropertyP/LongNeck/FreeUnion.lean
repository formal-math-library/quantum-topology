/-
Free parts of unions along a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreePart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.QuietHalf

/-!
# Free parts of unions along a neck

If parts of both halves on which the perturbations vanish have the same slices in the neck, then
their union is such a part of the union of the halves.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsFreeHalf`: such parts of halves.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsFreeHalf.exists_isFreePart`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A connected space is covered by open sets `O a`, which contain connected sets `D a`.  If the
latter meet whenever the open sets meet, then their union is connected. -/
theorem isPreconnected_iUnion_of_cover {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {O D : ι → Set X} (hO : ∀ a, IsOpen (O a)) (hcover : ∀ x, ∃ a, x ∈ O a) (hDO : ∀ a, D a ⊆ O a)
    (hD : ∀ a, IsPreconnected (D a))
    (h : ∀ a b, (O a ∩ O b).Nonempty → (D a).Nonempty → (D a ∩ D b).Nonempty) :
    IsPreconnected (⋃ a, D a) := by
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  obtain ⟨a, ha⟩ := mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := mem_iUnion.1 hy
  have h1 : ∀ c, ∀ v ∈ D c, ∀ w ∈ D c, f v = f w := fun c v hv w hw =>
    (hD c).constant (hf.mono (subset_iUnion D c)) hv hw
  have h2 : ∀ c d, (O c ∩ O d).Nonempty → (∃ w ∈ D c, f w = f x) → ∃ w ∈ D d, f w = f x := by
    rintro c d hcd ⟨w, hw, hwx⟩
    obtain ⟨v, hv, hv'⟩ := h c d hcd ⟨w, hw⟩
    exact ⟨v, hv', (h1 c v hv w hw).trans hwx⟩
  refine (PreconnectedSpace.induction₂' (fun y z => ∀ c d, y ∈ O c → z ∈ O d →
    (∃ w ∈ D c, f w = f x) → ∃ w ∈ D d, f w = f x) (fun y => ?_) ⟨fun u v w huv hvw c d hc hd => ?_⟩
    x y a b (hDO a ha) (hDO b hb) ⟨x, ha, rfl⟩).elim fun w hw => hw.2.symm.trans (h1 b w hw.1 y hb)
  · obtain ⟨m, hm⟩ := hcover y
    filter_upwards [(hO m).mem_nhds hm] with z hz
    exact ⟨fun c d hc hd hw => h2 m d ⟨z, hz, hd⟩ (h2 c m ⟨y, hc, hm⟩ hw),
      fun c d hc hd hw => h2 m d ⟨y, hm, hd⟩ (h2 c m ⟨z, hc, hz⟩ hw)⟩
  · obtain ⟨m, hm⟩ := hcover v
    exact hvw m d hm hd ∘ huv c m hc hm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- An open part `W` of a half on which the perturbation vanishes. -/
structure TwistedHalf.IsFreeHalf (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (V : Set N) (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (W : Set L.toPiece) : Prop where
  isOpen : IsOpen W
  smul_mem (g : Fin 2 → ℤˣ) {x : L.toPiece} : x ∈ W → g • x ∈ W
  isPreconnected (x : L.toPiece) : IsPreconnected (W ∩ connectedComponent x)
  neck_mem_iff {t : ℝ} {y : N} : 0 < t → (L.neck (t, y) ∈ W ↔ y ∈ V)
  disjoint : Disjoint W P.support
  exists_subset : ∃ T, {x | T < L.time x} ⊆ W

namespace TwistedHalf

section Half

variable (L : TwistedHalf f A c)

/-- The neck of a half after the time `r` is pushed back to this time. -/
def pushNeck (r : ℝ) (x : L.toPiece) : L.toPiece :=
  open Classical in if L.neckTime x ≤ r then x else L.neck (r, (L.neck.symm x).2)

theorem pushNeck_of_le {r : ℝ} {x : L.toPiece} (hx : L.neckTime x ≤ r) : L.pushNeck r x = x :=
  if_pos hx

theorem pushNeck_neck {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) (y : N) :
    L.pushNeck r (L.neck (t, y)) = L.neck (r, y) := by
  have h0 : 0 < t := hr.trans_le ht
  have h1 : L.neckTime (L.neck (t, y)) = t := L.isProductEnd.height (t, y) h0
  rw [pushNeck, L.neck.left_inv (L.isProductEnd.mem_source h0), h1]
  split_ifs with h
  · rw [h.antisymm ht]
  · rfl

theorem continuous_pushNeck {r : ℝ} (hr : 0 < r) : Continuous (L.pushNeck r) := by
  have h0 : ∀ x : L.toPiece, r ≤ L.neckTime x → x ∈ L.neck.target := fun x hx => by
    rw [L.isProductEnd.target_eq]
    exact hr.trans_le hx
  refine continuous_if_le L.continuous_neckTime continuous_const continuousOn_id ?_ fun x hx => ?_
  · refine L.neck.continuousOn.comp (continuousOn_const.prodMk
      (continuous_snd.comp_continuousOn (L.neck.continuousOn_symm.mono h0))) fun x _ => ?_
    exact L.isProductEnd.mem_source hr
  · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x (hr.trans_eq hx.symm)
    rw [hx] at hy
    rw [← hy, L.neck.left_inv (L.isProductEnd.mem_source hr)]

/-- Points of the neck with slices in one component are in one component. -/
theorem neck_mem_connectedComponent {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') {y y' : N}
    (hy : y' ∈ connectedComponent y) :
    L.neck (t', y') ∈ connectedComponent (L.neck (t, y)) := by
  refine (IsPreconnected.subset_connectedComponent (s := L.neck '' (Ioi 0 ×ˢ connectedComponent y))
    ((isPreconnected_Ioi.prod isPreconnected_connectedComponent).image _
      (L.neck.continuousOn.mono fun p hp => L.isProductEnd.mem_source hp.1))
    ⟨(t, y), ⟨ht, mem_connectedComponent⟩, rfl⟩) ⟨(t', y'), ⟨ht', hy⟩, rfl⟩

end Half

namespace IsFreeHalf

variable {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {V : Set N}
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {W₁ : Set L.toPiece}

/-- The part before a time on the neck is connected in each component. -/
theorem isPreconnected_inter_lt (h : L.IsFreeHalf V P₁ W₁) {r : ℝ} (hr : 0 < r) (x : L.toPiece) :
    IsPreconnected (W₁ ∩ connectedComponent x ∩ {z | L.neckTime z < r}) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  set t := max (r / 2) (max (L.neckTime a) (L.neckTime b))
  have ht : 0 < t := lt_max_of_lt_left (half_pos hr)
  have htr : t < r := max_lt (half_lt_self hr) (max_lt ha.2 hb.2)
  refine ⟨L.pushNeck t '' (W₁ ∩ connectedComponent x), ?_,
    ⟨a, ha.1, L.pushNeck_of_le ((le_max_left _ _).trans (le_max_right _ _))⟩,
    ⟨b, hb.1, L.pushNeck_of_le ((le_max_right _ _).trans (le_max_right _ _))⟩,
    (h.isPreconnected x).image _ (L.continuous_pushNeck ht).continuousOn⟩
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
  rcases le_or_gt (L.neckTime z) t with h1 | h1
  · rw [L.pushNeck_of_le h1]
    exact ⟨⟨hz, hz'⟩, h1.trans_lt htr⟩
  · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq z (ht.trans h1)
    rw [← hy] at hz hz' ⊢
    rw [L.pushNeck_neck ht h1.le]
    refine ⟨⟨(h.neck_mem_iff ht).2 ((h.neck_mem_iff (ht.trans h1)).1 hz), ?_⟩,
      (L.isProductEnd.height (t, y) ht).trans_lt htr⟩
    rw [connectedComponent_eq hz']
    exact L.neck_mem_connectedComponent (ht.trans h1) ht mem_connectedComponent

end IsFreeHalf

/-- **The free part of a union.** -/
theorem IsFreeHalf.exists_isFreePart {L : TwistedHalf f A c} {R : TwistedHalf f' A' c}
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] {V : Set N} (hV : ∀ y, (V ∩ connectedComponent y).Nonempty)
    {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} {W₁ : Set L.toPiece}
    {W₂ : Set R.toPiece} (h₁ : L.IsFreeHalf V P₁ W₁) (h₂ : R.IsFreeHalf V P₂ W₂)
    {X : TwistedSpace} (hX : X.IsConnected) {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ} {T : ℝ} (hT : 1 ≤ T)
    (h : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime R.neckTime
      σ T) (hik : ∀ t y, 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y)))
    {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
    (hP : P.support = {y | σ y ≤ 0 ∧ i.symm y ∈ P₁.support ∨ 0 < σ y ∧ k.symm y ∈ P₂.support}) :
    ∃ W, IsFreePart X P W ∧ (∀ x ∈ W₁, L.neckTime x < 2 * T → i x ∈ W) ∧
      ∀ x ∈ W₂, R.neckTime x < 2 * T → k x ∈ W := by
  have := hX.preconnectedSpace_carrier
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) L.toPiece
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) R.toPiece
  have hiS : ∀ x, x ∈ i.source ↔ L.neckTime x < 2 * T := fun x => by
    rw [h.left.source_eq]
    rfl
  have hkS : ∀ x, x ∈ k.source ↔ R.neckTime x < 2 * T := fun x => by
    rw [h.right.source_eq]
    rfl
  -- points which are in both halves
  have hboth : ∀ x ∈ i.source, ∀ z ∈ k.source, i x = k z →
      ∃ t y, 0 < t ∧ t < 2 * T ∧ L.neck (t, y) = x ∧ R.neck (2 * T - t, y) = z :=
    fun x hx z hz hxz => by
      have h1 := (hiS _).1 hx
      have h2 := (hkS _).1 hz
      have h3 := h.right.apply_eq _ h2
      rw [← hxz, h.left.apply_eq _ h1] at h3
      have h4 : 0 < L.neckTime x := by linarith
      obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x h4
      have h5 := R.isProductEnd.height (2 * T - L.neckTime x, y) (sub_pos.2 h1)
      refine ⟨_, y, h4, h1, hy, k.injOn ((hkS _).2 (h5.trans_lt (sub_lt_self _ h4))) hz ?_⟩
      rw [← hik _ y h4 h1, hy, hxz]
  have hmem : ∀ x ∈ i.source, ∀ z ∈ k.source, i x = k z → (x ∈ W₁ ↔ z ∈ W₂) :=
    fun x hx z hz hxz => by
      obtain ⟨t, y, ht, ht', rfl, rfl⟩ := hboth x hx z hz hxz
      rw [h₁.neck_mem_iff ht, h₂.neck_mem_iff (by linarith)]
  have hcover : ∀ z, (∃ x ∈ i.source, L.neckTime x ≤ T ∧ i x = z) ∨
      ∃ x ∈ k.source, R.neckTime x ≤ T ∧ k x = z := fun z => by
    rcases le_or_gt (σ z) 0 with hz | hz
    · have h1 : z ∈ i.target := h.left.target_eq ▸ (hz.trans_lt (by linarith) : σ z < T)
      have h2 := h.left.apply_eq _ ((hiS _).1 (i.map_target h1))
      rw [i.right_inv h1] at h2
      exact Or.inl ⟨_, i.map_target h1, by linarith, i.right_inv h1⟩
    · have h1 : z ∈ k.target := h.right.target_eq ▸ (by linarith : -σ z < T)
      have h2 := h.right.apply_eq _ ((hkS _).1 (k.map_target h1))
      rw [k.right_inv h1] at h2
      exact Or.inr ⟨_, k.map_target h1, by linarith, k.right_inv h1⟩
  set W : Set X := i '' (i.source ∩ W₁) ∪ k '' (k.source ∩ W₂)
  have hWi : ∀ x ∈ i.source, i x ∈ W ↔ x ∈ W₁ := fun x hx => by
    refine ⟨?_, fun h1 => Or.inl ⟨x, ⟨hx, h1⟩, rfl⟩⟩
    rintro (⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩)
    · exact i.injOn hz.1 hx hzx ▸ hz.2
    · exact (hmem x hx z hz.1 hzx.symm).2 hz.2
  have hWk : ∀ x ∈ k.source, k x ∈ W ↔ x ∈ W₂ := fun x hx => by
    refine ⟨?_, fun h1 => Or.inr ⟨x, ⟨hx, h1⟩, rfl⟩⟩
    rintro (⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩)
    · exact (hmem z hz.1 x hx hzx).1 hz.2
    · exact k.injOn hz.1 hx hzx ▸ hz.2
  refine ⟨W, ⟨?_, ?_, fun g x hx => ?_, ?_, ?_⟩, fun x hx hx' => (hWi x ((hiS x).2 hx')).2 hx,
    fun x hx hx' => (hWk x ((hkS x).2 hx')).2 hx⟩
  · exact (i.isOpen_image_of_subset_source (i.open_source.inter h₁.isOpen) inter_subset_left).union
      (k.isOpen_image_of_subset_source (k.open_source.inter h₂.isOpen) inter_subset_left)
  · let O : i.source ⊕ k.source → Set X := Sum.elim
      (fun x => i '' (i.source ∩ connectedComponent x.1))
      fun x => k '' (k.source ∩ connectedComponent x.1)
    let D : i.source ⊕ k.source → Set X := Sum.elim
      (fun x => i '' (W₁ ∩ connectedComponent x.1 ∩ {z | L.neckTime z < 2 * T}))
      fun x => k '' (W₂ ∩ connectedComponent x.1 ∩ {z | R.neckTime z < 2 * T})
    have hW : ⋃ a, D a = W := by
      refine (iUnion_subset ?_).antisymm ?_
      · rintro (x | x) _ ⟨z, hz, rfl⟩
        · exact Or.inl ⟨z, ⟨(hiS z).2 hz.2, hz.1.1⟩, rfl⟩
        · exact Or.inr ⟨z, ⟨(hkS z).2 hz.2, hz.1.1⟩, rfl⟩
      · rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact mem_iUnion.2 ⟨.inl ⟨z, hz.1⟩, z, ⟨⟨hz.2, mem_connectedComponent⟩,
            (hiS z).1 hz.1⟩, rfl⟩
        · exact mem_iUnion.2 ⟨.inr ⟨z, hz.1⟩, z, ⟨⟨hz.2, mem_connectedComponent⟩,
            (hkS z).1 hz.1⟩, rfl⟩
    have hLR : ∀ x y, (O (.inl x) ∩ O (.inr y)).Nonempty → (D (.inl x) ∩ D (.inr y)).Nonempty := by
      rintro x y ⟨_, ⟨u, hu, rfl⟩, v, hv, hvu⟩
      obtain ⟨t, y, ht, ht', rfl, rfl⟩ := hboth u hu.1 v hv.1 hvu.symm
      have ht'' : 0 < 2 * T - t := sub_pos.2 ht'
      obtain ⟨z, hz, hzy⟩ := hV y
      refine ⟨i (L.neck (t, z)), ⟨_, ⟨⟨(h₁.neck_mem_iff ht).2 hz, ?_⟩, ?_⟩, rfl⟩,
        _, ⟨⟨(h₂.neck_mem_iff ht'').2 hz, ?_⟩, ?_⟩, (hik t z ht ht').symm⟩
      · exact connectedComponent_eq hu.2 ▸ L.neck_mem_connectedComponent ht ht hzy
      · exact (L.isProductEnd.height (t, z) ht).trans_lt ht'
      · exact connectedComponent_eq hv.2 ▸ R.neck_mem_connectedComponent ht'' ht'' hzy
      · exact (R.isProductEnd.height (2 * T - t, z) ht'').trans_lt (sub_lt_self _ ht)
    rw [← hW]
    refine isPreconnected_iUnion_of_cover (O := O) ?_ (fun z => ?_) ?_ ?_ ?_
    · rintro (x | x)
      · exact i.isOpen_image_of_subset_source (i.open_source.inter isOpen_connectedComponent)
          inter_subset_left
      · exact k.isOpen_image_of_subset_source (k.open_source.inter isOpen_connectedComponent)
          inter_subset_left
    · rcases hcover z with ⟨x, hx, -, rfl⟩ | ⟨x, hx, -, rfl⟩
      · exact ⟨.inl ⟨x, hx⟩, x, ⟨hx, mem_connectedComponent⟩, rfl⟩
      · exact ⟨.inr ⟨x, hx⟩, x, ⟨hx, mem_connectedComponent⟩, rfl⟩
    · rintro (x | x) _ ⟨z, hz, rfl⟩
      · exact ⟨z, ⟨(hiS z).2 hz.2, hz.1.2⟩, rfl⟩
      · exact ⟨z, ⟨(hkS z).2 hz.2, hz.1.2⟩, rfl⟩
    · rintro (x | x)
      · exact (h₁.isPreconnected_inter_lt (by linarith) _).image _ (i.continuousOn.mono fun z hz =>
          (hiS z).2 hz.2)
      · exact (h₂.isPreconnected_inter_lt (by linarith) _).image _ (k.continuousOn.mono fun z hz =>
          (hkS z).2 hz.2)
    · rintro (x | x) (y | y) hO hD
      · obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, hvu⟩ := hO
        cases i.injOn hv.1 hu.1 hvu
        have h1 : D (.inl x) = D (.inl y) := by
          simp only [D, Sum.elim_inl, connectedComponent_eq hu.2, connectedComponent_eq hv.2]
        rwa [← h1, inter_self]
      · exact hLR x y hO
      · rw [inter_comm] at hO ⊢
        exact hLR y x hO
      · obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, hvu⟩ := hO
        cases k.injOn hv.1 hu.1 hvu
        have h1 : D (.inr x) = D (.inr y) := by
          simp only [D, Sum.elim_inr, connectedComponent_eq hu.2, connectedComponent_eq hv.2]
        rwa [← h1, inter_self]
  · rcases hx with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [← h.left.map_smul g x ((hiS x).1 hx.1), hWi _ (by
        rw [hiS, L.isNeckTimeFunction.smul, ← hiS]
        exact hx.1)]
      exact h₁.smul_mem g hx.2
    · rw [← h.right.map_smul g x ((hkS x).1 hx.1), hWk _ (by
        rw [hkS, R.isNeckTimeFunction.smul, ← hkS]
        exact hx.1)]
      exact h₂.smul_mem g hx.2
  · rw [hP, Set.disjoint_left]
    rintro z hz (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · have h2 : z ∈ i.target := h.left.target_eq ▸ (h0.trans_lt (by linarith) : σ z < T)
      rw [← i.right_inv h2, hWi _ (i.map_target h2)] at hz
      exact Set.disjoint_left.1 h₁.disjoint hz h1
    · have h2 : z ∈ k.target := h.right.target_eq ▸ (by linarith : -σ z < T)
      rw [← k.right_inv h2, hWk _ (k.map_target h2)] at hz
      exact Set.disjoint_left.1 h₂.disjoint hz h1
  · obtain ⟨T₁, hT₁⟩ := h₁.exists_subset
    obtain ⟨T₂, hT₂⟩ := h₂.exists_subset
    set r := max T (max T₁ T₂)
    have hK₁ := ((L.isCompact_le r).inter_right (isClosed_le L.continuous_neckTime
      (continuous_const (y := T)))).image_of_continuousOn (i.continuousOn.mono fun x hx =>
        (hiS x).2 (hx.2.trans_lt (by linarith)))
    have hK₂ := ((R.isCompact_le r).inter_right (isClosed_le R.continuous_neckTime
      (continuous_const (y := T)))).image_of_continuousOn (k.continuousOn.mono fun x hx =>
        (hkS x).2 (hx.2.trans_lt (by linarith)))
    obtain ⟨C, hC⟩ := ((hK₁.union hK₂).image X.isEndSystem.contMDiff.continuous).bddAbove
    refine ⟨C, fun z hz => ?_⟩
    rcases hcover z with ⟨x, hx, hxT, rfl⟩ | ⟨x, hx, hxT, rfl⟩
    · refine (hWi x hx).2 (by_contra fun h1 => not_lt.2 (hC ⟨_, Or.inl ⟨x, ⟨⟨?_, ?_⟩, hxT⟩, rfl⟩,
        rfl⟩) hz)
      · exact (not_lt.1 fun h2 => h1 (hT₁ h2)).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact hxT.trans (le_max_left _ _)
    · refine (hWk x hx).2 (by_contra fun h1 => not_lt.2 (hC ⟨_, Or.inr ⟨x, ⟨⟨?_, ?_⟩, hxT⟩, rfl⟩,
        rfl⟩) hz)
      · exact (not_lt.1 fun h2 => h1 (hT₂ h2)).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact hxT.trans (le_max_left _ _)

end TwistedHalf

end FurtherProofs.PropertyP
