/-
Layers near the walls of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeTerms

/-!
# Layers near walls

The neighbourhood of a wall is a product, also in the part between other walls.  Let the terms of an
equation on such a part live near several walls and only depend on the slices there.  Then it has
unique continuation.

## Main results

* `FurtherProofs.Orbifold.Wall.isProduct`: the neighbourhood of a wall is a product.
* `FurtherProofs.Orbifold.WallPart.AreEarlyEnds.mem_layeredData`: **terms near walls**.
-/

open scoped Manifold
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Layers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **Layers near disjoint walls** with the places `P`: the product `N k` consists of the points
near the wall `i k` whose places are in `Q k`, and at the time `s` the place is `φ k s`. -/
theorem MetricFrame.isLayered_of_places {n : ℕ} {T : MetricFrame I X n} {σ κ : Type*} [Finite σ]
    {P : σ → X → ℝ} {a ρ : ℝ} (ha : a < ρ) (hP : ∀ s, Continuous (P s))
    (hs : ∀ s s' x, s ≠ s' → |P s x| < ρ → ρ ≤ |P s' x|) {i : κ → σ} {Q J : κ → Set ℝ}
    {φ : κ → ℝ → ℝ} {t : κ → X → ℝ} {N : κ → Set X} (hQ : ∀ k, IsOpen (Q k))
    (hQ' : ∀ k, ∀ q ∈ Q k, |q| < ρ) (hN : ∀ k, N k = P (i k) ⁻¹' Q k)
    (hφ : ∀ k, InjOn (φ k) (J k)) (hφ' : ∀ k, ContinuousOn (φ k) (J k))
    (ht : ∀ k, ∀ x ∈ N k, φ k (t k x) = P (i k) x) (hT : ∀ k, T.IsProduct (t k) (N k) (J k))
    (hcov : ∀ s x, |P s x| ≤ a → ∃ k, x ∈ N k)
    (hc : ∀ k O, O.OrdConnected → O ⊆ J k → IsPreconnected (N k ∩ t k ⁻¹' O)) :
    T.IsLayered {x | ∀ s, a < |P s x|} t N J := by
  have h1 {k x} (hx : x ∈ N k) : |P (i k) x| < ρ := hQ' k _ ((hN k).subset hx)
  have h2 (k) {O : Set ℝ} (hO : IsOpen O) : IsOpen (J k ∩ φ k ⁻¹' O) :=
    (hφ' k).isOpen_inter_preimage (hT k).isOpen_times hO
  have h3 {k l x} (hk : x ∈ N k) (hl : x ∈ N l) : i k = i l := by
    by_contra h
    exact (hs _ _ x h (h1 hk)).not_gt (h1 hl)
  refine ⟨?_, hT, fun x => ?_,
    fun k => ⟨_, h2 k (isOpen_lt (f := fun _ => a) continuous_const continuous_abs), ?_⟩,
    fun k l => ?_, fun {k l x y} hx hy => ?_, fun k O _ => hc k O⟩
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun s => isOpen_lt continuous_const (hP s).abs
  · by_contra! h
    obtain ⟨s, hs⟩ := not_forall.1 h.1
    obtain ⟨k, hk⟩ := hcov s x (not_lt.1 hs)
    exact h.2 k hk
  · ext x
    refine and_congr_right fun hx => ⟨fun h => ⟨(hT k).mapsTo hx, ?_⟩, fun h s => ?_⟩
    · show a < |φ k (t k x)|
      rw [ht k x hx]
      exact h (i k)
    · rcases eq_or_ne (i k) s with rfl | h4
      · rw [← ht k x hx]
        exact h.2
      · exact ha.trans_le (hs _ _ x h4 (h1 hx))
  · by_cases h4 : i k = i l
    · refine ⟨_, h2 k (hQ l), ?_⟩
      ext x
      refine and_congr_right fun hx => ?_
      rw [hN l, mem_preimage, ← h4, ← ht k x hx]
      exact ⟨fun h => ⟨(hT k).mapsTo hx, h⟩, fun h => h.2⟩
    · refine ⟨∅, isOpen_empty, ?_⟩
      rw [preimage_empty, inter_empty]
      exact eq_empty_of_forall_notMem fun x hx => h4 (h3 hx.1 hx.2)
  · have h4 {k : κ} (hx : x ∈ N k) (hy : y ∈ N k) : t k y = t k x ↔ P (i k) y = P (i k) x := by
      rw [← ht k x hx, ← ht k y hy]
      exact ((hφ k).eq_iff ((hT k).mapsTo hy) ((hT k).mapsTo hx)).symm
    rw [h4 hx.1 hy.1, h4 hx.2 hy.2, h3 hx.1 hx.2]

end Layers

section Walls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {K : SliceDatum J} {r : ℝ} (u : Wall F K r) {O : Set ℝ}
  (hO : O ⊆ Ioo (-(r + 4)) (r + 4))

namespace Wall

include hO

/-- The points near a wall at given places. -/
theorem preimage_place_eq : u.place ⁻¹' O = u.map '' O ×ˢ univ := by
  ext x
  constructor
  · intro hx
    have h1 : x ∈ u.map.target := u.mem_target_iff.2 (abs_lt.2 (hO hx))
    refine ⟨u.map.symm x, ⟨?_, mem_univ _⟩, u.map.right_inv h1⟩
    rwa [← u.place_map (u.map.map_target h1), u.map.right_inv h1]
  · rintro ⟨p, hp, rfl⟩
    rw [mem_preimage, u.place_map (u.source_eq ▸ ⟨hO hp.1, hp.2⟩)]
    exact hp.1

/-- They are connected. -/
theorem isPreconnected_preimage_place [PreconnectedSpace K.Slice] (hc : O.OrdConnected) :
    IsPreconnected (u.place ⁻¹' O) := by
  rw [u.preimage_place_eq hO]
  exact (hc.isPreconnected.prod isPreconnected_univ).image _
    (u.map.continuousOn.mono fun p hp => u.source_eq ▸ ⟨hO hp.1, hp.2⟩)

/-- **The neighbourhood of a wall** is a product. -/
theorem isProduct (hO' : IsOpen O) (hc : O.OrdConnected) :
    T.IsProduct u.place (u.place ⁻¹' O) O := by
  have h0 : O ×ˢ univ ⊆ u.map.source := fun p hp => u.source_eq ▸ ⟨hO hp.1, hp.2⟩
  have h1 := K.frame.isProduct_cylinder.inter_preimage hO' hc (subset_univ _)
  rw [univ_inter, ← prod_univ] at h1
  have h2 := h1.image u.isIdentification.toIsIdentification h0
  rw [← u.preimage_place_eq hO] at h2
  refine (MetricFrame.isProduct_stretch _).1 (h2.congr fun x hx => ?_)
  have h3 : x ∈ u.map.target := u.mem_target_iff.2 (abs_lt.2 (hO hx))
  rw [Function.comp_apply, ← u.place_map (u.map.map_target h3), u.map.right_inv h3]

end Wall

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {w : ∀ k, Wall F (N k) r}
  {U : TopologicalSpace.Opens M} {T₁ : MetricFrame I U 4} {F₁ : QuaternionBundle T₁}
  {W : F₁.Ends N ε} (h : IsPiece w W) (hx : ∀ x, u.place x ∈ O → ∀ k, ε k * (w k).place x < r + 1)
include h hO hx

/-- **The neighbourhood of a wall** in the part between other walls is a product. -/
theorem IsPiece.isProduct (hO' : IsOpen O) (hc : O.OrdConnected) :
    T₁.IsProduct (fun x => u.place x) {x : U | u.place x ∈ O} O := by
  obtain ⟨G, j, -, -, h1, h2, h3⟩ := h.exists_isIdentification
  have h4 {x : U} (hx' : u.place x ∈ O) : x ∈ j.source := h1 ▸ hx x hx'
  have h5 {x : M} (hx' : u.place x ∈ O) : ∃ y : U, y = x ∧ j y = x :=
    ⟨⟨x, h.mem_iff.2 fun k => (hx x hx' k).trans (by linarith)⟩, rfl, h2 _ (h4 hx')⟩
  have h6 := ((MetricFrame.isProduct_stretch G).2 (u.isProduct hO hO' hc)).image
    h3.toIsIdentification.symm fun x hx' => by
      obtain ⟨y, rfl, hy⟩ := h5 hx'
      exact hy ▸ j.map_source (h4 hx')
  have h7 : j.symm '' (u.place ⁻¹' O) = {x : U | u.place x ∈ O} := by
    ext x
    constructor
    · rintro ⟨x, hx', rfl⟩
      obtain ⟨y, rfl, hy⟩ := h5 hx'
      rw [← hy, j.left_inv (h4 hx')]
      exact hx'
    · exact fun hx' => ⟨x, hx', by rw [← h2 x (h4 hx'), j.left_inv (h4 hx')]⟩
  exact (h7 ▸ h6).congr fun x hx' => congrArg u.place (h2 x (h4 hx')).symm

/-- It is connected. -/
theorem IsPiece.isPreconnected_place [PreconnectedSpace K.Slice] (hc : O.OrdConnected) :
    IsPreconnected {x : U | u.place x ∈ O} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have h1 : Subtype.val '' {x : U | u.place x ∈ O} = u.place ⁻¹' O :=
    Subset.antisymm (image_subset_iff.2 fun _ => id) fun x hx' =>
      ⟨⟨x, h.mem_iff.2 fun k => (hx x hx' k).trans (by linarith)⟩, hx', rfl⟩
  exact h1 ▸ u.isPreconnected_preimage_place hO hc

end Walls

namespace WallPart.AreEarlyEnds

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r b : ℝ} {κ : Type} {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {ε : κ → ℝ} {X : WallPart w ε} {W : X.bundle.Ends N ε} (h : X.AreEarlyEnds b W) (hr : 0 ≤ r)
  (hb : b < 1) {k : κ} {x : X.part}
include h hr hb

/-- The places of the points of early ends. -/
theorem place_eq (hx : x ∈ (W.endAt k).map.target) :
    ε k * (w k).place x = endPlace r (W.time x - b) := by
  have hε (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  rw [QuaternionBundle.Ends.time_eq hx]
  obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hx
  have h1 := ((W.endAt k).mem_source_map p).1 hp
  have h2 := h.2 k (ε k * p.1) p.2 h1
  rw [hε] at h2
  have h3 := endPlace_mem hr (show -1 < ε k * p.1 - b by linarith)
  rw [(W.endAt k).map.left_inv hp, show ((W.endAt k).map p : M) = _ from h2, (w k).place_map, hε]
  rw [(w k).source_eq]
  refine ⟨abs_lt.1 ?_, trivial⟩
  rw [abs_mul, show |ε k| = 1 from (W.toEnd k).toEnd.abs_sign, one_mul, abs_lt]
  exact ⟨h3.1, by linarith [h3.2]⟩

/-- The part which an early end takes. -/
theorem mem_target_iff (hb' : 0 ≤ b) :
    x ∈ (W.endAt k).map.target ↔ -(r + 3 + b) < ε k * (w k).place x := by
  have hε (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  constructor
  · intro hx
    have h1 : 0 < W.time x := W.isEndSystem.iUnion_target.subset (mem_iUnion_of_mem k hx)
    rw [h.place_eq hr hb hx]
    have h2 := strictMonoOn_endPlace hr (show -1 < -b by linarith)
      (show -1 < W.time x - b by linarith) (by linarith)
    rw [endPlace_of_le hr (by linarith)] at h2
    linarith
  · intro hx
    have h1 := X.isPiece.mem_iff.1 x.2 k
    obtain ⟨t, ht, h2⟩ : ∃ t, 0 < t ∧ endPlace r (t - b) = ε k * (w k).place x := by
      rcases lt_or_ge (-(r + 3)) (ε k * (w k).place x) with h2 | h2
      · obtain ⟨t, ht, h3⟩ := exists_endPlace_eq hr h2 h1
        exact ⟨t + b, by linarith, by rwa [add_sub_cancel_right]⟩
      · refine ⟨ε k * (w k).place x + (r + 3) + b, by linarith, ?_⟩
        rw [add_sub_cancel_right, endPlace_of_le hr (by linarith), add_sub_cancel_right]
    have h3 : |(w k).place x| < r + 4 := by
      rw [← one_mul |(w k).place x|, ← show |ε k| = 1 from (W.toEnd k).toEnd.abs_sign, ← abs_mul,
        abs_lt]
      constructor <;> linarith
    obtain ⟨p, hp, hpx⟩ := (w k).map.image_source_eq_target.superset ((w k).mem_target_iff.2 h3)
    have h4 := h.2 k t p.2 ht
    rw [h2, hε, ← hpx, (w k).place_map hp] at h4
    rw [← Subtype.ext (h4.trans hpx)]
    exact (W.endAt k).map.map_source (((W.endAt k).mem_source_map _).2 (by rwa [hε]))

/-- Points at the same place on an early end have the same time. -/
theorem symm_eq {y : X.part} (hx : x ∈ (W.endAt k).map.target) (hy : y ∈ (W.endAt k).map.target)
    (hxy : (w k).place y = (w k).place x) :
    ((W.endAt k).map.symm y).1 = ((W.endAt k).map.symm x).1 := by
  have h0 {x : X.part} (hx : x ∈ (W.endAt k).map.target) : -1 < W.time x - b := by
    have h1 : 0 < W.time x := W.isEndSystem.iUnion_target.subset (mem_iUnion_of_mem k hx)
    linarith
  have h1 := (h.place_eq hr hb hy).symm.trans (hxy ▸ h.place_eq hr hb hx)
  have h2 := sub_left_inj.1 ((strictMonoOn_endPlace hr).injOn (h0 hy) (h0 hx) h1)
  rw [QuaternionBundle.Ends.time_eq hx, QuaternionBundle.Ends.time_eq hy] at h2
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (W.sign_mul_self k)) h2

end WallPart.AreEarlyEnds

section Inner

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r a b c : ℝ} {κ σ : Type} {N : κ → SliceDatum (𝓡 3)}
  {L : σ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {u : ∀ s, Wall F (L s) r} {ε : κ → ℝ}
  {x : M}

variable (w u) in
/-- The places at the walls `w` of a part and at the walls `u`. -/
private def places : κ ⊕ σ → M → ℝ := Sum.elim (fun k => (w k).place) fun s => (u s).place

variable (r ε a) in
/-- The places near these walls, on the ends up to the place `-a`. -/
private def inner : κ ⊕ σ → Set ℝ :=
  Sum.elim (fun k => (ε k * ·) ⁻¹' Ioo (-(r + 4)) (-a)) fun _ => Ioo (-(r + 4)) (r + 4)

private theorem isOpen_inner (j : κ ⊕ σ) : IsOpen (inner r a ε j) := by
  rcases j with k | s
  exacts [isOpen_Ioo.preimage (continuous_const_mul (ε k)), isOpen_Ioo]

private theorem ordConnected_inner (j : κ ⊕ σ) : (inner r a ε j).OrdConnected := by
  rcases j with k | s
  exacts [((convex_Ioo _ _).is_linear_preimage (IsLinearMap.isLinearMap_smul (ε k))).ordConnected,
    ordConnected_Ioo]

variable (X : WallPart w ε)
include X

private theorem abs_sign_mul (k : κ) (q : ℝ) : |ε k * q| = |q| := by
  rw [abs_mul, show |ε k| = 1 from (X.ends.toEnd k).toEnd.abs_sign, one_mul]

private theorem inner_subset (ha : -(r + 4) ≤ a) (j : κ ⊕ σ) :
    inner r a ε j ⊆ Ioo (-(r + 4)) (r + 4) := by
  rcases j with k | s
  · exact fun q hq => abs_lt.1 <| (abs_sign_mul X k q).symm.trans_lt <|
      abs_lt.2 ⟨hq.1, hq.2.trans_le (by linarith)⟩
  · exact subset_rfl

variable (hu : Pairwise fun s s' => Disjoint (u s).core (u s').core)
  (huw : ∀ s k, ∀ x ∈ (u s).core, ε k * (w k).place x ≤ -(r + 4))
include huw

/-- The places near a wall are far from the ends. -/
private theorem sign_mul_place_lt (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a < r + 4) {j : κ ⊕ σ}
    (hx : places w u j x ∈ inner r a ε j) (k : κ) : ε k * (w k).place x < -a := by
  have h1 := abs_lt.2 (inner_subset X (by linarith) j hx)
  rcases j with l | s
  · rcases eq_or_ne l k with rfl | h2
    · exact hx.2
    · have h3 := X.isPiece.place_le h2 ((w l).target_subset ((w l).mem_target_iff.2 h1))
      linarith
  · have h3 := huw s k x ((u s).target_subset ((u s).mem_target_iff.2 h1))
    linarith

/-- The neighbourhoods of the walls are products. -/
private theorem isProduct_places (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a < r + 4) (j : κ ⊕ σ) :
    X.frame.IsProduct (fun x => places w u j x) {x : X.part | places w u j x ∈ inner r a ε j}
      (inner r a ε j) := by
  have h1 (x) (hx : places w u j x ∈ inner r a ε j) (k) :=
    (sign_mul_place_lt X huw hr ha ha' hx k).trans (show -a < r + 1 by linarith)
  have h2 := inner_subset X (σ := σ) (show -(r + 4) ≤ a by linarith)
  rcases j with k | s
  · exact X.isPiece.isProduct (w k) (h2 (.inl k)) h1 (isOpen_inner _) (ordConnected_inner _)
  · exact X.isPiece.isProduct (u s) (h2 (.inr s)) h1 (isOpen_inner _) (ordConnected_inner _)

/-- They have connected slices. -/
private theorem isPreconnected_places [∀ k, PreconnectedSpace (N k).Slice]
    [∀ s, PreconnectedSpace (L s).Slice] (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a < r + 4) {j : κ ⊕ σ}
    {O : Set ℝ} (hO : O.OrdConnected) (hOj : O ⊆ inner r a ε j) :
    IsPreconnected {x : X.part | places w u j x ∈ O} := by
  have h1 (x) (hx : places w u j x ∈ O) (k) :=
    (sign_mul_place_lt X huw hr ha ha' (hOj hx) k).trans (show -a < r + 1 by linarith)
  have h2 := hOj.trans (inner_subset X (by linarith) j)
  rcases j with k | s
  · exact X.isPiece.isPreconnected_place (w k) h2 h1 hO
  · exact X.isPiece.isPreconnected_place (u s) h2 h1 hO

include hu

/-- The walls are apart. -/
private theorem le_abs_places {j j' : κ ⊕ σ} (hne : j ≠ j') (hx : |places w u j x| < r + 4) :
    r + 4 ≤ |places w u j' x| := by
  by_contra! hx'
  have h1 {k s} (hk : |(w k).place x| < r + 4) (hs : |(u s).place x| < r + 4) : False := by
    have h2 := huw s k x ((u s).target_subset ((u s).mem_target_iff.2 hs))
    rw [← abs_sign_mul X k] at hk
    linarith [(abs_lt.1 hk).1]
  rcases j with k | s <;> rcases j' with k' | s'
  · exact disjoint_left.1 (X.isPiece.disjoint_core fun h => hne (congrArg _ h))
      ((w k).target_subset ((w k).mem_target_iff.2 hx))
        ((w k').target_subset ((w k').mem_target_iff.2 hx'))
  · exact h1 hx hx'
  · exact h1 hx' hx
  · exact disjoint_left.1 (hu fun h => hne (congrArg _ h))
      ((u s).target_subset ((u s).mem_target_iff.2 hx))
        ((u s').target_subset ((u s').mem_target_iff.2 hx'))

/-- The ends and the neighbourhoods of the walls are layers. -/
private theorem isLayerSystem [Finite κ] [Finite σ] [∀ k, PreconnectedSpace (N k).Slice]
    [∀ s, PreconnectedSpace (L s).Slice] {W : X.bundle.Ends N ε} (h : X.AreEarlyEnds b W)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 < c) (hc' : c ≤ 1) (ha : r + 3 ≤ a)
    (ha' : a < r + 4) (hbc : r + 3 + b ≤ a + c) : W.IsLayerSystem c
      {x | ∀ j, a < |places w u j x|} (fun j x => places w u j x)
        (fun j => {x | places w u j x ∈ inner r (r + 3 + b - c) ε j})
          (inner r (r + 3 + b - c) ε) := by
  have hε (k) (q : ℝ) : ε k * (ε k * q) = q := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hpart (k) (x : X.part) := X.isPiece.mem_iff.1 x.2 k
  have hlate {x : X.part} (hx : c ≤ W.time x) : ∃ k, -(r + 3 + b - c) ≤ ε k * (w k).place x := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.superset (hc.trans_le hx))
    refine ⟨k, ?_⟩
    rw [h.place_eq hr hb' hk]
    have h1 := (strictMonoOn_endPlace hr).monotoneOn (show -1 < c - b by linarith)
      (show -1 < W.time x - b by linarith) (by linarith)
    rw [endPlace_of_le hr (by linarith)] at h1
    linarith
  refine ⟨MetricFrame.isLayered_of_places (P := fun j (x : X.part) => places w u j x) (ρ := r + 4)
    (i := Sum.elim .inl id)
    (Q := Sum.elim (fun k => {q | -(r + 3 + b) < ε k * q ∧ |q| < r + 4})
      (inner r (r + 3 + b - c) ε))
    (φ := Sum.elim (fun k s => ε k * endPlace r (ε k * s - b)) fun _ => id) ha' (fun j => ?_)
      (fun j j' x => le_abs_places X hu huw) (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_)
        (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun j x hx => ?_) fun k O hO hOJ => ?_,
          fun {x} hx => ?_, fun {j x} hx => ?_⟩
  · rcases j with k | s
    exacts [(w k).continuous_place.comp continuous_subtype_val,
      (u s).continuous_place.comp continuous_subtype_val]
  · rcases k with k | j
    exacts [(isOpen_lt continuous_const (continuous_const_mul (ε k))).inter
      (isOpen_lt continuous_abs continuous_const), isOpen_inner j]
  · rcases k with k | j
    exacts [fun s hs => hs.2, fun s hs => abs_lt.2 (inner_subset X (by linarith) j hs)]
  · rcases k with k | j
    · refine Set.ext fun x => (h.mem_target_iff hr hb' hb).trans ⟨fun hx => ⟨hx, ?_⟩, And.left⟩
      show |(w k).place x| < r + 4
      rw [← abs_sign_mul X k, abs_lt]
      exact ⟨by linarith, by linarith [hpart k x]⟩
    · rfl
  · rcases k with k | j
    · intro x hx y hy hxy
      have h1 : ε k * (ε k * endPlace r (ε k * x - b)) = ε k * (ε k * endPlace r (ε k * y - b)) :=
        congrArg (ε k * ·) hxy
      rw [hε, hε] at h1
      have h2 := (strictMonoOn_endPlace hr).injOn
        (show -1 < ε k * x - b by linarith [show 0 < ε k * x from hx])
        (show -1 < ε k * y - b by linarith [show 0 < ε k * y from hy]) h1
      rw [← hε k x, sub_left_inj.1 h2, hε]
    · exact injOn_id _
  · rcases k with k | j
    · refine continuousOn_const.mul ((endPlace r).continuousOn.comp (by fun_prop) fun s hs => ?_)
      rw [endPlace_source hr]
      show -1 < ε k * s - b
      linarith [show 0 < ε k * s from hs]
    · exact continuousOn_id
  · rcases k with k | j
    · intro x hx
      show ε k * endPlace r (ε k * ((W.endAt k).map.symm x).1 - b) = _
      rw [← QuaternionBundle.Ends.time_eq hx, ← h.place_eq hr hb' hx, hε]
      rfl
    · exact fun _ _ => rfl
  · rcases k with k | j
    exacts [(W.toEnd k).toEnd.isProduct, isProduct_places X huw hr (by linarith) (by linarith) j]
  · rcases j with k | s
    · have h1 : |ε k * (w k).place x| ≤ a := (abs_sign_mul X k _).trans_le hx
      rcases lt_or_ge (ε k * (w k).place x) (-(r + 3 + b - c)) with h2 | h2
      · have h3 : -(r + 4) < ε k * (w k).place x := by linarith [(abs_le.1 h1).1]
        exact ⟨.inr (.inl k), h3, h2⟩
      · exact ⟨.inl k, (h.mem_target_iff hr hb' hb).2 (by linarith)⟩
    · exact ⟨.inr (.inr s), abs_lt.1 (hx.trans_lt ha')⟩
  · rcases k with k | j
    · have : PreconnectedSpace (W.toEnd k).toEnd.Slice :=
        inferInstanceAs (PreconnectedSpace (N k).Slice)
      exact (W.toEnd k).toEnd.isPreconnected_inter hO hOJ
    · have h1 : {x : X.part | places w u j x ∈ inner r (r + 3 + b - c) ε j} ∩
          {x | places w u j x ∈ O} = {x : X.part | places w u j x ∈ O} :=
        inter_eq_right.2 fun x hx => hOJ hx
      exact h1 ▸ isPreconnected_places X huw hr (by linarith) (by linarith) hO hOJ
  · by_contra h1
    obtain ⟨k, hk⟩ := hlate (not_lt.1 h1)
    have h2 : a < |(w k).place x| := hx (.inl k)
    rw [← abs_sign_mul X k] at h2
    exact h2.not_ge (abs_le.2 ⟨by linarith, by linarith [hpart k x]⟩)
  · by_contra h1
    obtain ⟨k, hk⟩ := hlate (not_lt.1 h1)
    exact hk.not_gt (sign_mul_place_lt X huw hr (by linarith) (by linarith) hx k)

variable {X} in
/-- **Terms near walls**, which only depend on the slices there, on a part with early ends. -/
theorem WallPart.AreEarlyEnds.mem_layeredData [Finite κ] [Finite σ]
    [∀ k, PreconnectedSpace (N k).Slice] [∀ s, PreconnectedSpace (L s).Slice]
    {W : X.bundle.Ends N ε} (h : X.AreEarlyEnds b W) (hr : 0 ≤ r) (hb : 0 ≤ b) (hb' : b < 1)
    (hc : 0 < c) (hc' : c ≤ 1) (ha : r + 3 ≤ a) (ha' : a < r + 4) (hbc : r + 3 + b ≤ a + c)
    {z : X.frame.Stretch × ((X.part → FormSpace) → X.part → FormSpace)}
    (hz : ∀ k (x : X.part), (x : M) ∈ (w k).core → z.1.toFun x = 1)
    (h0 : ∀ {A} {x : X.part}, X.bundle.IsConnection A → (∀ k, a < |(w k).place x|) →
      (∀ s, a < |(u s).place x|) → z.2 A x = 0)
    (hw : ∀ k {A A'} {x : X.part}, X.bundle.IsConnection A → X.bundle.IsConnection A' →
      |(w k).place x| < r + 4 → (∀ y : X.part, (w k).place y = (w k).place x → A y = A' y) →
        z.2 A x = z.2 A' x)
    (hu' : ∀ s {A A'} {x : X.part}, X.bundle.IsConnection A → X.bundle.IsConnection A' →
      |(u s).place x| < r + 4 → (∀ y : X.part, (u s).place y = (u s).place x → A y = A' y) →
        z.2 A x = z.2 A' x) : z ∈ W.layeredData c := by
  have h1 {k} {x : X.part} (hx : x ∈ (W.endAt k).map.target) : |(w k).place x| < r + 4 := by
    rw [← abs_sign_mul X k, abs_lt]
    exact ⟨by linarith [(h.mem_target_iff hr hb' hb).1 hx], by linarith [X.isPiece.mem_iff.1 x.2 k]⟩
  refine ⟨fun x hx => ?_, κ ⊕ σ, _, _, _, _,
    isLayerSystem X hu huw h hr hb hb' hc hc' ha ha' hbc,
    fun {A x} hA hx => h0 hA (fun k => hx (.inl k)) fun s => hx (.inr s),
    fun k A A' x hA hA' hx hAA' => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.superset hx)
    exact hz k x ((w k).target_subset ((w k).mem_target_iff.2 (h1 hk)))
  · rcases k with k | j
    · refine hw k hA hA' (h1 hx) fun y hy => ?_
      have hy' : y ∈ (W.endAt k).map.target :=
        (h.mem_target_iff hr hb' hb).2 (hy ▸ (h.mem_target_iff hr hb' hb).1 hx)
      exact hAA' y hy' (h.symm_eq hr hb' hx hy' hy)
    · have hx' : places w u j x ∈ inner r (r + 3 + b - c) ε j := hx
      have h2 := abs_lt.2 (inner_subset X (by linarith) j hx')
      have h3 (y : X.part) (hy : places w u j y = places w u j x) : A y = A' y :=
        hAA' y (show places w u j y ∈ inner r (r + 3 + b - c) ε j from hy ▸ hx') hy
      rcases j with k | s
      exacts [hw k hA hA' h2 h3, hu' s hA hA' h2 h3]

end Inner

end FurtherProofs.Orbifold
