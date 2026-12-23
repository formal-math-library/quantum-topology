/-
Lifts of isomorphisms of marked bundles over contractible sets.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlatComplement
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts

/-!
# Lifts over contractible sets

Two lifts of an isomorphism of bifold bundles differ by signs which are constant near each point,
also near the points of the curve of a marking.  So over a contractible set the isomorphism lifts if
it does so near each point.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isLiftedIso_iUnion`,
  `FurtherProofs.Orbifold.Official.IsLiftedIso.union`: lifts which agree are glued.
* `FurtherProofs.Orbifold.Official.IsLiftedIso.exists_sign_of_isFlatAt`: the signs between lifts.
* `FurtherProofs.Orbifold.Official.exists_isLiftedIso_of_contractible`: lifts over contractible
  sets.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.Marking (paritySign paritySign_add)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S R R' V w : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {L : SpinLift P R} {L' : SpinLift Q R'} {τ : FrameZeroForm A}
  {u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}

/-- A lift of an isomorphism, changed by locally constant signs. -/
theorem IsLiftedIso.smul (h : IsLiftedIso L L' τ V u) {c : M → ZMod 2}
    (hc : ∀ m ∈ V, ∀ᶠ z in 𝓝 m, c z = c m) :
    IsLiftedIso L L' τ V fun p q x y => paritySign (c (A.chart p.1 x)) • u p q x y where
  liftsRotation {p q x y} hp hq hx hy e hm := by
    have h1 := h.liftsRotation hp hq hx hy e hm
    unfold paritySign
    split_ifs
    · rwa [one_smul]
    · simpa using lifts_mul FlatModel.liftsRotation_neg_one h1
  mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' hm := by
    rw [← e, smul_mul_assoc, mul_smul_comm, h.mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' hm]
  continuousOn {p q U ψ} hp hq hψ r hr := by
    have h1 := ((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
      (hψ.2.1 hr.1.1))).eventually (hc _ hr.2.2)
    refine ((h.continuousOn hp hq hψ r hr).const_smul
      (paritySign (c (A.chart p.1 r)))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds h1] with t ht
    rw [ht]
    rfl

/-- **Lifts of an isomorphism are glued** if they agree. -/
theorem exists_isLiftedIso_iUnion {ι : Type*} {V : ι → Set M} (hV : ∀ i, IsOpen (V i))
    {u : ι → A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (h : ∀ i, IsLiftedIso L L' τ (V i) (u i))
    (he : ∀ i j, ∀ ⦃p⦄, p ∈ L.pieces → ∀ ⦃q⦄, q ∈ L'.pieces → ∀ ⦃x⦄, x ∈ p.2 → ∀ ⦃y⦄, y ∈ q.2 →
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ V i ∩ V j → u j p q x y = u i p q x y) :
    ∃ v, IsLiftedIso L L' τ (⋃ i, V i) v := by
  classical
  let v (p q : A.Index × Set (Coord n)) (x y : Coord n) : ℍ[ℝ] :=
    if h : ∃ i, A.chart p.1 x ∈ V i then u h.choose p q x y else 0
  have hv {i p q x y} (hp : p ∈ L.pieces) (hq : q ∈ L'.pieces) (hx : x ∈ p.2) (hy : y ∈ q.2)
      (e : A.chart p.1 x = A.chart q.1 y) (hm : A.chart p.1 x ∈ V i) : v p q x y = u i p q x y := by
    have h1 : ∃ i, A.chart p.1 x ∈ V i := ⟨i, hm⟩
    exact (dif_pos h1).trans (he i _ hp hq hx hy e ⟨hm, h1.choose_spec⟩)
  refine ⟨v, fun {p q x y} hp hq hx hy e hm => ?_,
    fun {p p' q q' x x' y y'} hp hp' hq hq' hx hx' hy hy' e e' e'' hm => ?_,
      fun {p q U ψ} hp hq hψ r hr => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hv hp hq hx hy e hi ▸ (h i).liftsRotation hp hq hx hy e hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rw [hv hp hq hx hy e' hi, hv hp' hq' hx' hy' (e.symm.trans e'') (e ▸ hi),
      (h i).mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' hi]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hr.2.2
    have h1 := ((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
      (hψ.2.1 hr.1.1))).eventually_mem ((hV i).mem_nhds hi)
    refine (((h i).continuousOn hp hq hψ r ⟨hr.1, hr.2.1, hi⟩).mono_of_mem_nhdsWithin
      ?_).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with t ht ht'
        using ⟨ht.1, ht.2.1, ht'⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with t ht ht'
        using hv hp hq ht.1.2 ht.2.1 (hψ.2.2.2.2 t ht.1.1).symm ht'
    · exact hv hp hq hr.1.2 hr.2.1 (hψ.2.2.2.2 r hr.1.1).symm hi

/-- Lifts of an isomorphism over two open sets are glued if they agree. -/
theorem IsLiftedIso.union {W : Set M}
    {u' : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (h : IsLiftedIso L L' τ V u) (h' : IsLiftedIso L L' τ W u') (hV : IsOpen V) (hW : IsOpen W)
    (he : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      A.chart p.1 x ∈ V ∩ W → u' p q x y = u p q x y) : L.IsCompatible L' (V ∪ W) τ := by
  rw [isCompatible_iff, union_eq_iUnion]
  refine exists_isLiftedIso_iUnion (u := fun b => cond b u u') (by simp [hV, hW]) (by simp [h, h'])
    fun a b p hp q hq x hx y hy e hm => ?_
  cases a <;> cases b
  exacts [rfl, (he p hp q hq x hx y hy e hm.symm).symm, he p hp q hq x hx y hy e hm, rfl]

/-- The signs between two lifts off a flat set extend to this set. -/
theorem IsLiftedIso.exists_sign_of_isFlatAt {V' : Set M} (hV : IsOpen V) (hV' : IsOpen V')
    (hwc : IsClosed w) (hw : ∀ m ∈ (V ∩ V') ∩ w, IsFlatAt w m) (hR : (V ∩ V') \ w ⊆ R ∩ R')
    {u' : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (h : IsLiftedIso L L' τ (V \ w) u) (h' : IsLiftedIso L L' τ (V' \ w) u') :
    ∃ a : M → ZMod 2, (∀ m ∈ V ∩ V', ∀ᶠ z in 𝓝 m, a z = a m) ∧
      ∀ ⦃p⦄, p ∈ L.pieces → ∀ ⦃q⦄, q ∈ L'.pieces → ∀ ⦃x⦄, x ∈ p.2 → ∀ ⦃y⦄,
      y ∈ q.2 → A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ (V ∩ V') \ w →
        u' p q x y = paritySign (a (A.chart p.1 x)) • u p q x y := by
  obtain ⟨a, ha⟩ := h.exists_sign h'
  have h1 : (V \ w) ∩ (V' \ w) = (V ∩ V') \ w := inf_sdiff.symm
  rw [h1] at ha
  obtain ⟨b, hb, hb'⟩ := exists_eventually_eq_of_isFlatAt (hV.inter hV') hwc hw (f := a)
    fun m hm => by
      have h2 := h.eventually_eq h' (a := a) (by rwa [h1]) (by rwa [h1]) (hR hm).1 (hR hm).2
      rwa [h1, ((hV.inter hV').sdiff hwc).nhdsWithin_eq hm] at h2
  exact ⟨b, hb', fun p hp q hq x hx y hy e hm => hb hm ▸ ha hp hq hx hy e hm⟩

private theorem paritySign_smul_injective {q : ℍ[ℝ]} (hq : q ≠ 0) :
    Function.Injective fun a : ZMod 2 => paritySign a • q := fun a b h => by
  have h1 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  have h2 := smul_left_injective ℝ hq h
  unfold paritySign at h2
  split_ifs at h2 with h3 h4 h4
  · exact h1 a b (iff_of_true h3 h4)
  · norm_num at h2
  · norm_num at h2
  · exact h1 a b (iff_of_false h3 h4)

/-- **Isomorphisms lift over contractible sets**, off a flat set, if they do so near each point. -/
theorem exists_isLiftedIso_of_contractible [ContractibleSpace V] (hV : IsOpen V) (hwc : IsClosed w)
    (hw : ∀ m ∈ V ∩ w, IsFlatAt w m) (hR : V \ w ⊆ R ∩ R')
    (h : ∀ m ∈ V, ∃ N, IsOpen N ∧ m ∈ N ∧ L.IsCompatible L' (N \ w) τ) :
    ∃ u, IsLiftedIso L L' τ (V \ w) u := by
  classical
  have h1 (i : V) : ∃ N u, IsOpen N ∧ (i : M) ∈ N ∧ N ⊆ V ∧ IsLiftedIso L L' τ (N \ w) u := by
    obtain ⟨N, hN, hi, h1⟩ := h i i.2
    obtain ⟨u, hu⟩ := isCompatible_iff.1 h1
    exact ⟨N ∩ V, u, hN.inter hV, ⟨hi, i.2⟩, inter_subset_right,
      hu.mono (sdiff_subset_sdiff_left inter_subset_left)⟩
  choose N u hN hi hNV hu using h1
  -- the signs between two local lifts
  choose a ha ha' using fun i j => (hu i).exists_sign_of_isFlatAt (hN i) (hN j) hwc
    (fun m hm => hw m ⟨hNV i hm.1.1, hm.2⟩) (fun m hm => hR ⟨hNV i hm.1.1, hm.2⟩) (hu j)
  have hcomp {i j k : V} {m : M} (hm : m ∈ N i ∩ N j ∩ N k) : a i j m + a j k m = a i k m := by
    refine eq_of_isFlatAt (w := w) (f := fun m => a i j m + a j k m) ?_ (ha i k m ⟨hm.1.1, hm.2⟩)
      (fun h => hw m ⟨hNV i hm.1.1, h⟩) ?_
    · filter_upwards [ha i j m hm.1, ha j k m ⟨hm.1.2, hm.2⟩] with z hz hz' using by rw [hz, hz']
    · filter_upwards [(((hN i).inter (hN j)).inter (hN k)).mem_nhds hm] with z hz hzw
      have hzR := hR ⟨hNV i hz.1.1, hzw⟩
      obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece z hzR.1
      obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece _ hzR.2
      have h2 := ha' i j hp hq hx hy e.symm ⟨hz.1, hzw⟩
      have h3 := ha' j k hp hq hx hy e.symm ⟨⟨hz.1.2, hz.2⟩, hzw⟩
      have h4 := ha' i k hp hq hx hy e.symm ⟨⟨hz.1.1, hz.2⟩, hzw⟩
      rw [h2, h4, smul_smul, ← paritySign_add, add_comm] at h3
      exact (paritySign_smul_injective (norm_ne_zero_iff.1
        (((hu i).liftsRotation hp hq hx hy e.symm ⟨hz.1.1, hzw⟩).1 ▸ one_ne_zero)) h3).symm
  have hsub {i j m : V} (hm : (m : M) ∈ N i ∩ N j) : a m j m - a m i m = a i j m :=
    sub_eq_of_eq_add' (hcomp ⟨⟨hi m, hm.1⟩, hm.2⟩).symm
  have hev {P : M → Prop} {m : V} (h : ∀ᶠ z in 𝓝 (m : M), P z) : ∀ᶠ z : V in 𝓝 m, P z :=
    continuousAt_subtype_val.eventually h
  -- they are differences of signs
  obtain ⟨v, ⟨K⟩⟩ := id_nullhomotopic V
  have hK (m : V) : K.symm.toContinuousMap (0, m) = v := K.symm.apply_zero m
  obtain ⟨c, hc⟩ := exists_potential_of_homotopy (V := fun i : V => ((↑) : V → M) ⁻¹' N i)
    (a := fun i m => a m i m) (b := 0) (fun i => (hN i).preimage continuous_subtype_val)
    (fun m => ⟨m, hi m⟩) (fun i j m hm => by
      filter_upwards [hev (((hN i).inter (hN j)).mem_nhds hm), hev (ha i j m hm)] with z hz hz'
      rw [hsub hz, hsub hm, hz']) K.symm.toContinuousMap
    (fun i x _ => .of_forall fun y => by rw [hK, hK]) fun m => K.symm.apply_one m
  let d (i : V) (m : M) : ZMod 2 := if h : m ∈ V then a ⟨m, h⟩ i m - c ⟨m, h⟩ else 0
  have hd (i m : V) : d i m = a m i m - c m := dif_pos m.2
  have hVN : V \ w = ⋃ i, N i \ w := by
    rw [← iUnion_sdiff]
    exact congrArg (· \ w) (Subset.antisymm (fun m hm => mem_iUnion.2 ⟨⟨m, hm⟩, hi ⟨m, hm⟩⟩)
      (iUnion_subset hNV))
  rw [hVN]
  refine exists_isLiftedIso_iUnion (fun i => (hN i).sdiff hwc)
    (fun i => (hu i).smul (c := d i) fun m hm => ?_) fun i j p hp q hq x hx y hy e hm => ?_
  · have hmV := hNV i hm.1
    have h2 := hc i ⟨m, hmV⟩ hm.1
    rw [← hV.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨m, hmV⟩, eventually_map]
    filter_upwards [h2] with z hz
    rw [hd, hz]
    exact (hd i ⟨m, hmV⟩).symm
  · have hmV := hNV i hm.1.1
    have h2 := hsub (m := ⟨_, hmV⟩) ⟨hm.1.1, hm.2.1⟩
    have h3 := hd i ⟨_, hmV⟩
    have h4 := hd j ⟨_, hmV⟩
    dsimp only at h2 h3 h4 ⊢
    rw [ha' i j hp hq hx hy e ⟨⟨hm.1.1, hm.2.1⟩, hm.1.2⟩, smul_smul, ← paritySign_add, h3, h4, ← h2]
    congr 2
    have h5 : ∀ a b c : ZMod 2, a - c + (a - b) = b - c := by decide
    exact h5 _ _ _

end FurtherProofs.Orbifold.Official
