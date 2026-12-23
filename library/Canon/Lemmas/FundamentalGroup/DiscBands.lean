/-
The fundamental group of a disc with bands.
-/
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.Contractible

/-!
# A disc with bands has a free fundamental group

Let `C` be a compact simply connected subset of a Hausdorff space and let `q i` be finitely many
embedded squares, pairwise disjoint, each of which meets `C` exactly in its bottom side `t = 0`
and its top side `t = 1`.  The union of `C` and of the bands `q i` is cut into a simply
connected piece by the middle lines `t = 1 / 2` of the bands: the complement of the middle lines
is pushed into `C`, each half band towards its side on `C`.  So the fundamental group of the
union is free on the bands, by `FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ` applied
to the complement of the middle lines and to the open bands `0 < t < 1`.

## Main results

* `FundamentalGroup.DiscBands.isSimplyConnected_cut`: the disc with its bands, cut along the
  middle lines of the bands, is simply connected.
* `FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands`: the fundamental group of the disc
  with its bands is free on the bands, with the function on paths that counts the crossings of
  the bands.
-/

open Set Function unitInterval Topology MulOpposite

noncomputable section

namespace FundamentalGroup

namespace DiscBands

/-- A set that is deformed inside itself into a simply connected subset, whose points come back
at the end of the deformation, is simply connected. -/
theorem isSimplyConnected_of_deformation_into {E : Type*} [TopologicalSpace E] {S A : Set E}
    (hA : IsSimplyConnected A) (hAS : A ⊆ S) (F : I → E → E)
    (hF : Continuous fun z : I × S => F z.1 z.2) (hS : ∀ s, ∀ x ∈ S, F s x ∈ S)
    (h0 : ∀ x ∈ S, F 0 x = x) (h1 : ∀ x ∈ S, F 1 x ∈ A) (hfix : ∀ x ∈ A, F 1 x = x) :
    IsSimplyConnected S := by
  have : SimplyConnectedSpace A := hA
  let f : C(S, A) := ⟨fun x => ⟨F 1 x, h1 x x.2⟩,
    (hF.comp (Continuous.prodMk_right (1 : I))).subtype_mk _⟩
  let g : C(A, S) := ⟨fun x => ⟨x, hAS x.2⟩, by fun_prop⟩
  have hfg : f.comp g = ContinuousMap.id A := by
    ext x
    exact hfix x x.2
  let H : ContinuousMap.Homotopy (ContinuousMap.id S) (g.comp f) :=
    { toFun := fun z => ⟨F z.1 z.2, hS _ _ z.2.2⟩
      continuous_toFun := hF.subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x x.2)
      map_one_left := fun x => rfl }
  let e : ContinuousMap.HomotopyEquiv S A :=
    { toFun := f
      invFun := g
      left_inv := ⟨H.symm⟩
      right_inv := by rw [hfg] }
  exact e.simplyConnectedSpace

/-- The height to which a point of height `t` of the unit interval is pushed at time `s`: towards
`0` below the middle height `1 / 2`, and towards `1` from the middle height on. -/
def pushHeight (s t : ℝ) : ℝ :=
  if t < 1 / 2 then (1 - s) * t else s + (1 - s) * t

/-- The pushed height is continuous in the time and in the height, off the middle height. -/
theorem continuousOn_pushHeight :
    ContinuousOn (fun z : ℝ × ℝ => pushHeight z.1 z.2) {z | z.2 ≠ 1 / 2} := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne hz with h | h
  · have h1 : (fun z : ℝ × ℝ => (1 - z.1) * z.2) =ᶠ[𝓝 z] fun z => pushHeight z.1 z.2 := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with w hw
      exact (if_pos hw).symm
    exact ContinuousAt.congr (by fun_prop) h1
  · have h1 : (fun z : ℝ × ℝ => z.1 + (1 - z.1) * z.2) =ᶠ[𝓝 z] fun z => pushHeight z.1 z.2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with w hw
      exact (if_neg (not_lt.2 (le_of_lt hw))).symm
    exact ContinuousAt.congr (by fun_prop) h1

/-- The push keeps the heights in the unit interval. -/
theorem pushHeight_mem_Icc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    pushHeight s t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  unfold pushHeight
  split_ifs
  · exact ⟨mul_nonneg (by linarith) ht0, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

/-- At time `0` the heights are in place. -/
theorem pushHeight_zero (t : ℝ) : pushHeight 0 t = t := by
  unfold pushHeight
  split_ifs <;> ring

/-- At time `1` every height has arrived at `0` or at `1`. -/
theorem pushHeight_one (t : ℝ) : pushHeight 1 t = 0 ∨ pushHeight 1 t = 1 := by
  unfold pushHeight
  split_ifs
  · left; ring
  · right; ring

/-- No height comes to the middle height from elsewhere. -/
theorem pushHeight_ne_half {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ≠ 1 / 2) : pushHeight s t ≠ 1 / 2 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  unfold pushHeight
  split_ifs with h1
  · nlinarith
  · have h2 : 1 / 2 < t := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h)
    nlinarith

/-- The height `0` stays in place. -/
theorem pushHeight_zero_right (s : ℝ) : pushHeight s 0 = 0 := by
  unfold pushHeight
  rw [if_pos (by norm_num)]
  ring

/-- The height `1` stays in place. -/
theorem pushHeight_one_right (s : ℝ) : pushHeight s 1 = 1 := by
  unfold pushHeight
  rw [if_neg (by norm_num)]
  ring

/-- The push of the unit square towards its bottom and top sides, at time `s`. -/
def pushSquare (s : I) (p : I × I) : I × I :=
  (p.1, projIcc 0 1 zero_le_one (pushHeight s p.2))

/-- The height of a pushed point of the square. -/
theorem coe_pushSquare_snd (s : I) (p : I × I) :
    ((pushSquare s p).2 : ℝ) = pushHeight s p.2 := by
  show ((projIcc (0 : ℝ) 1 zero_le_one (pushHeight s p.2) : I) : ℝ) = _
  rw [projIcc_of_mem zero_le_one (pushHeight_mem_Icc s.2 p.2.2)]

/-- The push of the square is continuous in the time and in the point, off the middle line. -/
theorem continuousOn_pushSquare :
    ContinuousOn (fun z : I × (I × I) => pushSquare z.1 z.2) {z | (z.2.2 : ℝ) ≠ 1 / 2} := by
  refine ContinuousOn.prodMk (by fun_prop) ?_
  refine continuous_projIcc.comp_continuousOn ?_
  exact continuousOn_pushHeight.comp (f := fun z : I × (I × I) => ((z.1 : ℝ), (z.2.2 : ℝ)))
    (by fun_prop) fun z hz => hz

/-- At time `0` the points of the square are in place. -/
theorem pushSquare_zero (p : I × I) : pushSquare 0 p = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [coe_pushSquare_snd, Icc.coe_zero, pushHeight_zero]

/-- The points of the bottom side and of the top side of the square stay in place. -/
theorem pushSquare_of_snd_eq {p : I × I} (h : p.2 = 0 ∨ p.2 = 1) (s : I) : pushSquare s p = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [coe_pushSquare_snd]
  rcases h with h | h
  · rw [h, Icc.coe_zero, pushHeight_zero_right]
  · rw [h, Icc.coe_one, pushHeight_one_right]

/-- At time `1` every point of the square has arrived on the bottom side or on the top side. -/
theorem pushSquare_one_snd (p : I × I) : (pushSquare 1 p).2 = 0 ∨ (pushSquare 1 p).2 = 1 := by
  rcases pushHeight_one p.2 with h | h
  · left
    exact Subtype.ext (by rw [coe_pushSquare_snd, Icc.coe_one, h, Icc.coe_zero])
  · right
    exact Subtype.ext (by rw [coe_pushSquare_snd, Icc.coe_one, h])

/-- No point of the square comes to the middle line from elsewhere. -/
theorem pushSquare_snd_ne_half (s : I) {p : I × I} (h : (p.2 : ℝ) ≠ 1 / 2) :
    ((pushSquare s p).2 : ℝ) ≠ 1 / 2 := by
  rw [coe_pushSquare_snd]
  exact pushHeight_ne_half s.2 p.2.2 h

section Bands

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (C : Set X) (q : ι → C(I × I, X))

/-- The part of the band `i` at the heights of the set `S`. -/
def slab (i : ι) (S : Set ℝ) : Set X :=
  q i '' {p | (p.2 : ℝ) ∈ S}

/-- The disc with its bands, cut along the middle lines of the bands. -/
def cut : Set X :=
  (C ∪ ⋃ i, range (q i)) \ ⋃ i, slab q i {1 / 2}

open Classical in
/-- The push of the bands towards their bottom and top sides, at time `s`; the points outside the
bands stay in place. -/
def push (s : I) (x : X) : X :=
  if h : ∃ i, x ∈ range (q i) then q h.choose (pushSquare s (invFun (q h.choose) x)) else x

variable {C q}

/-- A slab of a band lies in the band. -/
theorem slab_subset_range (i : ι) (S : Set ℝ) : slab q i S ⊆ range (q i) :=
  image_subset_range _ _

/-- The cut disc with bands lies in the disc with bands. -/
theorem cut_subset : cut C q ⊆ C ∪ ⋃ i, range (q i) :=
  sdiff_subset

/-- The points outside the bands stay in place. -/
theorem push_of_forall_notMem (s : I) {x : X} (hx : ∀ i, x ∉ range (q i)) : push q s x = x := by
  rw [push, dif_neg]
  rintro ⟨i, hi⟩
  exact hx i hi

variable (hq : ∀ i, Injective (q i))
  (hdisj : ∀ i j, i ≠ j → Disjoint (range (q i)) (range (q j)))
  (hqC : ∀ i, range (q i) ∩ C = q i '' {p | p.2 = 0 ∨ p.2 = 1})

include hq in
/-- A point of a band lies in a slab of this band if and only if its height lies in the set of
heights of the slab. -/
theorem apply_mem_slab_iff {i : ι} {p : I × I} {S : Set ℝ} :
    q i p ∈ slab q i S ↔ (p.2 : ℝ) ∈ S :=
  (hq i).mem_set_image

include hdisj in
/-- A point of a band lies in no slab of another band. -/
theorem apply_notMem_slab {i j : ι} (h : i ≠ j) (p : I × I) (S : Set ℝ) : q i p ∉ slab q j S :=
  fun hp => (hdisj i j h).le_bot ⟨mem_range_self p, slab_subset_range j S hp⟩

include hq hdisj in
/-- A point of a band lies in the cut disc with bands if and only if it is off the middle line. -/
theorem apply_mem_cut_iff {i : ι} {p : I × I} : q i p ∈ cut C q ↔ (p.2 : ℝ) ≠ 1 / 2 := by
  constructor
  · intro h h1
    exact h.2 (mem_iUnion.2 ⟨i, (apply_mem_slab_iff hq).2 h1⟩)
  · intro h
    refine ⟨mem_union_right _ (mem_iUnion.2 ⟨i, mem_range_self p⟩), fun h1 => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    by_cases hij : i = j
    · subst hij
      exact h ((apply_mem_slab_iff hq).1 hj)
    · exact apply_notMem_slab hdisj hij p _ hj

include hq hqC in
/-- A point of a band lies in the disc if and only if it lies on the bottom side or on the top
side of the band. -/
theorem apply_mem_iff {i : ι} {p : I × I} : q i p ∈ C ↔ p.2 = 0 ∨ p.2 = 1 := by
  constructor
  · intro h
    have h1 : q i p ∈ q i '' {p | p.2 = 0 ∨ p.2 = 1} := by
      rw [← hqC]
      exact ⟨mem_range_self p, h⟩
    exact (hq i).mem_set_image.1 h1
  · intro h
    have h1 : q i p ∈ range (q i) ∩ C := by
      rw [hqC]
      exact mem_image_of_mem _ h
    exact h1.2

include hq hdisj in
/-- The push of a point of a band is the point of this band with the pushed coordinates. -/
theorem push_apply (s : I) (i : ι) (p : I × I) : push q s (q i p) = q i (pushSquare s p) := by
  have h : ∃ j, q i p ∈ range (q j) := ⟨i, mem_range_self p⟩
  have hi : h.choose = i := by
    by_contra hne
    exact (hdisj _ _ hne).le_bot ⟨h.choose_spec, mem_range_self p⟩
  rw [push, dif_pos h, hi, leftInverse_invFun (hq i) p]

include hq hdisj in
/-- At time `0` all points are in place. -/
theorem push_zero (x : X) : push q 0 x = x := by
  by_cases h : ∃ i, x ∈ range (q i)
  · obtain ⟨i, p, rfl⟩ := h
    rw [push_apply hq hdisj, pushSquare_zero]
  · exact push_of_forall_notMem 0 fun i hi => h ⟨i, hi⟩

include hq hdisj hqC in
/-- The points of the disc stay in place. -/
theorem push_of_mem (s : I) {x : X} (hx : x ∈ C) : push q s x = x := by
  by_cases h : ∃ i, x ∈ range (q i)
  · obtain ⟨i, p, rfl⟩ := h
    rw [push_apply hq hdisj, pushSquare_of_snd_eq ((apply_mem_iff hq hqC).1 hx)]
  · exact push_of_forall_notMem s fun i hi => h ⟨i, hi⟩

include hq hqC in
/-- The disc lies in the cut disc with bands. -/
theorem subset_cut : C ⊆ cut C q := by
  intro x hx
  refine ⟨mem_union_left _ hx, fun h => ?_⟩
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
  have hp' : (p.2 : ℝ) = 1 / 2 := hp
  rcases (apply_mem_iff hq hqC).1 hx with h0 | h1
  · rw [h0, Icc.coe_zero] at hp'
    norm_num at hp'
  · rw [h1, Icc.coe_one] at hp'
    norm_num at hp'

include hq hdisj hqC in
/-- The push preserves the cut disc with bands. -/
theorem push_mem_cut (s : I) {x : X} (hx : x ∈ cut C q) : push q s x ∈ cut C q := by
  rcases hx.1 with hC | hR
  · rw [push_of_mem hq hdisj hqC s hC]
    exact hx
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hR
    rw [push_apply hq hdisj, apply_mem_cut_iff hq hdisj]
    exact pushSquare_snd_ne_half s ((apply_mem_cut_iff hq hdisj).1 hx)

include hq hdisj hqC in
/-- At time `1` every point of the cut disc with bands has arrived in the disc. -/
theorem push_one_mem {x : X} (hx : x ∈ cut C q) : push q 1 x ∈ C := by
  rcases hx.1 with hC | hR
  · rw [push_of_mem hq hdisj hqC 1 hC]
    exact hC
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hR
    rw [push_apply hq hdisj, apply_mem_iff hq hqC]
    exact pushSquare_one_snd p

variable [T2Space X]

/-- A slab of a band at a closed set of heights is closed. -/
theorem isClosed_slab (i : ι) {S : Set ℝ} (hS : IsClosed S) : IsClosed (slab q i S) :=
  ((hS.preimage (by fun_prop : Continuous fun p : I × I => (p.2 : ℝ))).isCompact.image
    (q i).continuous).isClosed

include hq in
/-- The coordinates of the points of a band are continuous on the band. -/
theorem continuousOn_invFun (i : ι) : ContinuousOn (invFun (q i)) (range (q i)) := by
  have hemb : IsClosedEmbedding (q i) := (q i).continuous.isClosedEmbedding (hq i)
  rw [hemb.isInducing.continuousOn_iff]
  exact continuousOn_id.congr fun x hx => invFun_eq hx

include hq hdisj hqC in
/-- The push is continuous in the time and in the point on the cut disc with bands. -/
theorem continuous_push [Finite ι] (hC : IsCompact C) :
    Continuous fun z : I × cut C q => push q z.1 z.2 := by
  let f : Option ι → Set (I × cut C q) := fun o =>
    o.elim {z | (z.2 : X) ∈ C} fun i => {z | (z.2 : X) ∈ range (q i)}
  refine (locallyFinite_of_finite f).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun z => ?_
    rcases z.2.2.1 with h | h
    · exact mem_iUnion.2 ⟨none, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some i, hi⟩
  · rintro (_ | i)
    · exact hC.isClosed.preimage (by fun_prop)
    · exact (isCompact_range (q i).continuous).isClosed.preimage (by fun_prop)
  · rintro (_ | i)
    · refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun z hz => ?_
      exact push_of_mem hq hdisj hqC z.1 hz
    · have h1 : ContinuousOn (fun z : I × cut C q => (z.1, invFun (q i) (z.2 : X)))
          (f (some i)) :=
        continuousOn_fst.prodMk ((continuousOn_invFun hq i).comp
          (continuous_subtype_val.comp continuous_snd).continuousOn fun z hz => hz)
      have h2 : MapsTo (fun z : I × cut C q => (z.1, invFun (q i) (z.2 : X))) (f (some i))
          {z | (z.2.2 : ℝ) ≠ 1 / 2} := by
        intro z hz
        obtain ⟨p, hp⟩ : ∃ p, q i p = (z.2 : X) := hz
        have h3 : q i p ∈ cut C q := hp ▸ z.2.2
        show ((invFun (q i) (z.2 : X)).2 : ℝ) ≠ 1 / 2
        rw [← hp, leftInverse_invFun (hq i) p]
        exact (apply_mem_cut_iff hq hdisj).1 h3
      refine ((q i).continuous.comp_continuousOn (continuousOn_pushSquare.comp h1 h2)).congr
        fun z hz => ?_
      obtain ⟨p, hp⟩ : ∃ p, q i p = (z.2 : X) := hz
      show push q z.1 (z.2 : X) = q i (pushSquare z.1 (invFun (q i) (z.2 : X)))
      rw [← hp, push_apply hq hdisj, leftInverse_invFun (hq i) p]

include hq hdisj hqC in
/-- The disc with its bands cut along the middle lines is simply connected, when the disc is. -/
theorem isSimplyConnected_cut [Finite ι] (hC : IsCompact C) (hCsc : IsSimplyConnected C) :
    IsSimplyConnected (cut C q) :=
  isSimplyConnected_of_deformation_into hCsc (subset_cut hq hqC) (push q)
    (continuous_push hq hdisj hqC hC) (fun s _ hx => push_mem_cut hq hdisj hqC s hx)
    (fun x _ => push_zero hq hdisj x) (fun _ hx => push_one_mem hq hdisj hqC hx)
    fun _ hx => push_of_mem hq hdisj hqC 1 hx

include hq in
/-- A slab of a band at the heights of a convex set is simply connected. -/
theorem isSimplyConnected_slab (i : ι) {S : Set ℝ} (hS : Convex ℝ S) (hne : S.Nonempty)
    (hS01 : S ⊆ Icc 0 1) : IsSimplyConnected (slab q i S) := by
  have hemb : IsClosedEmbedding (q i) := (q i).continuous.isClosedEmbedding (hq i)
  have hj : IsEmbedding (Prod.map Subtype.val Subtype.val : I × I → ℝ × ℝ) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have himg : (Prod.map Subtype.val Subtype.val : I × I → ℝ × ℝ) '' {p | (p.2 : ℝ) ∈ S} =
      Icc (0 : ℝ) 1 ×ˢ S := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨p, hp, h⟩
      rw [← h]
      exact ⟨p.1.2, hp⟩
    · rintro ⟨ha, hb⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hS01 hb⟩), hb, rfl⟩
  rw [slab, hemb.isEmbedding.isSimplyConnected_image, ← hj.isSimplyConnected_image, himg]
  obtain ⟨t, ht⟩ := hne
  have : ContractibleSpace ↥(Icc (0 : ℝ) 1 ×ˢ S) :=
    ((convex_Icc (0 : ℝ) 1).prod hS).contractibleSpace ⟨(0, t), ⟨by simp, ht⟩⟩
  exact SimplyConnectedSpace.ofContractible _

omit [T2Space X] in
include hq in
/-- The slab at a difference of two sets of heights is the difference of the slabs. -/
theorem slab_diff (i : ι) (S S' : Set ℝ) : slab q i (S \ S') = slab q i S \ slab q i S' :=
  image_sdiff (hq i) _ _

include hq hdisj hqC in
/-- The part of a band between its bottom and top sides is open in the disc with its bands. -/
theorem isOpen_preimage_slab_Ioo [Finite ι] (hC : IsCompact C) (i : ι) :
    IsOpen ((Subtype.val : ↥(C ∪ ⋃ i, range (q i)) → X) ⁻¹' slab q i (Ioo 0 1)) := by
  have h : (Subtype.val : ↥(C ∪ ⋃ i, range (q i)) → X) ⁻¹' slab q i (Ioo 0 1) =
      Subtype.val ⁻¹' (C ∪ ⋃ j, ⋃ (_ : j ≠ i), range (q j))ᶜ := by
    ext ⟨x, hx⟩
    simp only [mem_preimage, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨fun hpC => ?_, fun j hj hj' => (hdisj j i hj).le_bot ⟨hj', mem_range_self p⟩⟩
      have hp' : (0 : ℝ) < p.2 ∧ (p.2 : ℝ) < 1 := hp
      rcases (apply_mem_iff hq hqC).1 hpC with h0 | h1
      · rw [h0, Icc.coe_zero] at hp'
        exact lt_irrefl _ hp'.1
      · rw [h1, Icc.coe_one] at hp'
        exact lt_irrefl _ hp'.2
    · rintro ⟨hnC, hj⟩
      rcases hx with hx | hx
      · exact absurd hx hnC
      · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
        have hji : j = i := by
          by_contra hne
          exact hj j hne (mem_range_self p)
        subst hji
        refine (apply_mem_slab_iff hq).2 ⟨?_, ?_⟩
        · exact lt_of_le_of_ne p.2.2.1 fun h0 =>
            hnC ((apply_mem_iff hq hqC).2 (Or.inl (Subtype.ext h0.symm)))
        · exact lt_of_le_of_ne p.2.2.2 fun h1 =>
            hnC ((apply_mem_iff hq hqC).2 (Or.inr (Subtype.ext h1)))
  rw [h]
  refine IsOpen.preimage continuous_subtype_val (isOpen_compl_iff.2 ?_)
  exact hC.isClosed.union (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
    (isCompact_range (q j).continuous).isClosed)

include hq hdisj hqC in
/-- The part of a band strictly between its bottom and top sides and off a closed set of heights
is open in the disc with its bands. -/
theorem isOpen_preimage_slab_diff [Finite ι] (hC : IsCompact C) (i : ι) {S : Set ℝ}
    (hS : IsClosed S) :
    IsOpen ((Subtype.val : ↥(C ∪ ⋃ i, range (q i)) → X) ⁻¹' slab q i (Ioo 0 1 \ S)) := by
  rw [slab_diff hq, preimage_sdiff]
  exact (isOpen_preimage_slab_Ioo hq hdisj hqC hC i).sdiff
    ((isClosed_slab i hS).preimage continuous_subtype_val)

end Bands

end DiscBands

open DiscBands VanKampen in
/-- **A disc with bands.**  Let `C` be a compact simply connected subset of a Hausdorff space and
let `q i` be finitely many embedded squares, pairwise disjoint, each meeting `C` exactly in its
bottom side `t = 0` and its top side `t = 1`.  Then the fundamental group of the union is free
on the bands.  The isomorphism comes with a multiplicative, homotopy invariant function on the
paths of the union which is trivial on the paths inside `C`, takes the generator `i` on the
paths `t ↦ q i (s, t)` that run through the band `i` from the bottom to the top, and computes
the isomorphism on loops. -/
theorem exists_mulEquiv_freeGroup_of_disc_bands {X : Type*} [TopologicalSpace X] [T2Space X]
    {ι : Type*} [Finite ι] {C : Set X} (hC : IsCompact C) (hCsc : IsSimplyConnected C)
    (q : ι → C(unitInterval × unitInterval, X)) (hq : ∀ i, Injective (q i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (q i)) (range (q j)))
    (hqC : ∀ i, range (q i) ∩ C = q i '' {p | p.2 = 0 ∨ p.2 = 1})
    {a₀ : X} (ha₀ : a₀ ∈ C) :
    ∃ (ψ : FundamentalGroup ↥(C ∪ ⋃ i, range (q i)) ⟨a₀, mem_union_left _ ha₀⟩ ≃* FreeGroup ι)
      (Ψ : ∀ a b : ↥(C ∪ ⋃ i, range (q i)), Path a b → (FreeGroup ι)ᵐᵒᵖ),
      (∀ {a b c : ↥(C ∪ ⋃ i, range (q i))} (p : Path a b) (r : Path b c),
        Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r) ∧
      (∀ {a b : ↥(C ∪ ⋃ i, range (q i))} (p r : Path a b), p.Homotopic r →
        Ψ _ _ p = Ψ _ _ r) ∧
      (∀ {a b : ↥(C ∪ ⋃ i, range (q i))} (p : Path a b), (∀ t, (p t : X) ∈ C) →
        Ψ _ _ p = 1) ∧
      (∀ (i : ι) (s : unitInterval) {a b : ↥(C ∪ ⋃ i, range (q i))} (p : Path a b),
        (∀ t, (p t : X) = q i (s, t)) → Ψ _ _ p = op (FreeGroup.of i)) ∧
      ∀ l : Path (⟨a₀, mem_union_left _ ha₀⟩ : ↥(C ∪ ⋃ i, range (q i)))
          ⟨a₀, mem_union_left _ ha₀⟩,
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop := by
  classical
  have hemb : IsEmbedding (Subtype.val : ↥(C ∪ ⋃ i, range (q i)) → X) := IsEmbedding.subtypeVal
  have himg : ∀ s : Set X, s ⊆ C ∪ ⋃ i, range (q i) →
      (Subtype.val : ↥(C ∪ ⋃ i, range (q i)) → X) '' (Subtype.val ⁻¹' s) = s := fun s hs => by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 hs
  have hsc : ∀ s : Set X, s ⊆ C ∪ ⋃ i, range (q i) → IsSimplyConnected s →
      IsSimplyConnected ((Subtype.val : ↥(C ∪ ⋃ i, range (q i)) → X) ⁻¹' s) := fun s hs h => by
    rw [← hemb.isSimplyConnected_image, himg s hs]
    exact h
  have hpc : ∀ s : Set X, s ⊆ C ∪ ⋃ i, range (q i) → IsPathConnected s →
      IsPathConnected ((Subtype.val : ↥(C ∪ ⋃ i, range (q i)) → X) ⁻¹' s) := fun s hs h => by
    rw [hemb.isInducing.isPathConnected_iff, himg s hs]
    exact h
  have hslabW : ∀ i S, slab q i S ⊆ C ∪ ⋃ i, range (q i) := fun i S =>
    (slab_subset_range i S).trans
      ((subset_iUnion (fun i => range (q i)) i).trans subset_union_right)
  have hlow : Ioo (0 : ℝ) (1 / 2) = Ioo 0 1 \ Ici (1 / 2) := by
    ext t
    simp only [mem_Ioo, mem_sdiff, mem_Ici, not_le]
    exact ⟨fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hhigh : Ioo (1 / 2 : ℝ) 1 = Ioo 0 1 \ Iic (1 / 2) := by
    ext t
    simp only [mem_Ioo, mem_sdiff, mem_Iic, not_le]
    exact ⟨fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  -- the cover: the complement of the middle lines, and the open bands with their two halves
  set Y₀ : Set ↥(C ∪ ⋃ i, range (q i)) := Subtype.val ⁻¹' cut C q with hY₀def
  set O : ι → Set ↥(C ∪ ⋃ i, range (q i)) := fun i => Subtype.val ⁻¹' slab q i (Ioo 0 1)
    with hOdef
  set Sm : ι → Set ↥(C ∪ ⋃ i, range (q i)) := fun i => Subtype.val ⁻¹' slab q i (Ioo 0 (1 / 2))
    with hSmdef
  set Sp : ι → Set ↥(C ∪ ⋃ i, range (q i)) := fun i => Subtype.val ⁻¹' slab q i (Ioo (1 / 2) 1)
    with hSpdef
  have hY₀ : IsOpen Y₀ := by
    have h : Y₀ = Subtype.val ⁻¹' (⋃ i, slab q i {1 / 2})ᶜ := by
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
    rw [h]
    exact (isClosed_iUnion_of_finite fun i =>
      isClosed_slab i isClosed_singleton).isOpen_compl.preimage continuous_subtype_val
  have hO : ∀ i, IsOpen (O i) := isOpen_preimage_slab_Ioo hq hdisj hqC hC
  have hcov : Y₀ ∪ ⋃ i, O i = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : (x : X) ∈ cut C q
    · exact Or.inl hx
    · have h : (x : X) ∈ ⋃ i, slab q i {1 / 2} := by
        by_contra h
        exact hx ⟨x.2, h⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, image_mono (fun p hp => by
        rw [mem_ofPred_eq, mem_singleton_iff.1 hp]
        exact ⟨by norm_num, by norm_num⟩) hi⟩)
  have hY₀sc : IsSimplyConnected Y₀ := hsc _ cut_subset (isSimplyConnected_cut hq hdisj hqC hC hCsc)
  have hOsc : ∀ i, IsSimplyConnected (O i) := fun i => hsc _ (hslabW i _)
    (isSimplyConnected_slab hq i (convex_Ioo 0 1) ⟨1 / 2, by norm_num, by norm_num⟩
      Ioo_subset_Icc_self)
  have hOdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    ((hdisj i j hij).mono (slab_subset_range i _) (slab_subset_range j _)).preimage _
  have hSm : ∀ i, IsOpen (Sm i) := fun i => by
    rw [hSmdef, hlow]
    exact isOpen_preimage_slab_diff hq hdisj hqC hC i isClosed_Ici
  have hSp : ∀ i, IsOpen (Sp i) := fun i => by
    rw [hSpdef, hhigh]
    exact isOpen_preimage_slab_diff hq hdisj hqC hC i isClosed_Iic
  have hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i := fun i => by
    ext ⟨x, hx⟩
    simp only [hOdef, hY₀def, hSmdef, hSpdef, mem_inter_iff, mem_union, mem_preimage]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hcut⟩
      rcases lt_or_gt_of_ne ((apply_mem_cut_iff hq hdisj).1 hcut) with h1 | h1
      · exact Or.inl ((apply_mem_slab_iff hq).2 ⟨hp.1, h1⟩)
      · exact Or.inr ((apply_mem_slab_iff hq).2 ⟨h1, hp.2⟩)
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨(apply_mem_slab_iff hq).2 ⟨hp.1, by linarith [hp.2]⟩,
          (apply_mem_cut_iff hq hdisj).2 (ne_of_lt hp.2)⟩
      · exact ⟨(apply_mem_slab_iff hq).2 ⟨by linarith [hp.1], hp.2⟩,
          (apply_mem_cut_iff hq hdisj).2 (ne_of_gt hp.1)⟩
  have hSdisj : ∀ i, Disjoint (Sm i) (Sp i) := fun i =>
    Disjoint.preimage _ ((disjoint_image_iff (hq i)).2
      (disjoint_left.2 fun p h1 h2 => lt_asymm h1.2 h2.1))
  have hSmc : ∀ i, IsPathConnected (Sm i) := fun i => hpc _ (hslabW i _)
    (isSimplyConnected_slab hq i (convex_Ioo 0 (1 / 2)) ⟨1 / 4, by norm_num, by norm_num⟩
      fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩).isPathConnected
  have hSpc : ∀ i, IsPathConnected (Sp i) := fun i => hpc _ (hslabW i _)
    (isSimplyConnected_slab hq i (convex_Ioo (1 / 2) 1) ⟨3 / 4, by norm_num, by norm_num⟩
      fun t ht => ⟨by linarith [ht.1], ht.2.le⟩).isPathConnected
  have hSpuniq : ∀ i j (x : ↥(C ∪ ⋃ i, range (q i))), x ∈ Sp i → x ∈ Sp j → i = j :=
    fun i j x hi hj => by
      by_contra h
      exact (hdisj i j h).le_bot ⟨slab_subset_range i _ hi, slab_subset_range j _ hj⟩
  obtain ⟨ψ, Ψ, h2, h3, hY, hOv, hψ, -⟩ := exists_mulEquiv_cocycle_of_sheets_univ hY₀ hO hcov
    hY₀sc hOsc hOdisj hSm hSp hside hSdisj hSmc hSpc
    (y₀ := ⟨a₀, mem_union_left _ ha₀⟩) (subset_cut hq hqC ha₀)
  refine ⟨ψ, Ψ, h2, h3, fun p hp => hY p fun t => subset_cut hq hqC (hp t), ?_, hψ⟩
  -- a path through the band `i`, cut at the heights `1 / 4` and `3 / 4`
  intro i s a b p hp
  let t₁ : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let t₂ : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have h12 : t₁ ≤ t₂ := Subtype.mk_le_mk.2 (by norm_num)
  have e0 : Ψ _ _ p = Ψ _ _ (p.subpath 0 1) :=
    congr_of_forall_eq Ψ _ _ fun t => by rw [Path.subpath_zero_one]; rfl
  have e1 : Ψ _ _ (p.subpath 0 1) = Ψ _ _ (p.subpath 0 t₁) * Ψ _ _ (p.subpath t₁ 1) := by
    rw [← h2]
    exact (h3 _ _ ⟨Path.Homotopy.subpathTransSubpath p 0 t₁ 1⟩).symm
  have e2 : Ψ _ _ (p.subpath t₁ 1) = Ψ _ _ (p.subpath t₁ t₂) * Ψ _ _ (p.subpath t₂ 1) := by
    rw [← h2]
    exact (h3 _ _ ⟨Path.Homotopy.subpathTransSubpath p t₁ t₂ 1⟩).symm
  have m1 : ∀ x, p.subpath 0 t₁ x ∈ Y₀ := subpath_mem_of_le p t₁.2.1 fun x hx => by
    show (p x : X) ∈ cut C q
    rw [hp, apply_mem_cut_iff hq hdisj]
    have h1 : (x : ℝ) ≤ 1 / 4 := hx.2
    exact ne_of_lt (by linarith)
  have m2 : ∀ x, p.subpath t₁ t₂ x ∈ O i := subpath_mem_of_le p h12 fun x hx => by
    show (p x : X) ∈ slab q i (Ioo 0 1)
    rw [hp, apply_mem_slab_iff hq]
    have h1 : (1 / 4 : ℝ) ≤ x := hx.1
    have h2 : (x : ℝ) ≤ 3 / 4 := hx.2
    exact ⟨by linarith, by linarith⟩
  have m3 : ∀ x, p.subpath t₂ 1 x ∈ Y₀ := subpath_mem_of_le p t₂.2.2 fun x hx => by
    show (p x : X) ∈ cut C q
    rw [hp, apply_mem_cut_iff hq hdisj]
    have h1 : (3 / 4 : ℝ) ≤ x := hx.1
    exact ne_of_gt (by linarith)
  have v1 : sideValue Sp (p t₁) = 1 := sideValue_of_forall_notMem fun j hj => by
    have hj' : (p t₁ : X) ∈ slab q j (Ioo (1 / 2) 1) := hj
    rw [hp] at hj'
    by_cases hij : i = j
    · subst hij
      have h1 : (1 / 2 : ℝ) < 1 / 4 := ((apply_mem_slab_iff hq).1 hj').1
      norm_num at h1
    · exact apply_notMem_slab hdisj hij _ _ hj'
  have v2 : sideValue Sp (p t₂) = FreeGroup.of i := sideValue_of_mem hSpuniq (by
    show (p t₂ : X) ∈ slab q i (Ioo (1 / 2) 1)
    rw [hp, apply_mem_slab_iff hq]
    exact ⟨by norm_num, by norm_num⟩)
  rw [e0, e1, e2, hY _ m1, hY _ m3, hOv i _ m2, v1, v2, inv_one, mul_one, one_mul, mul_one]

end FundamentalGroup
