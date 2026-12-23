/-
Surfaces in slabs which are given by fourth roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Words

/-!
# Surfaces given by fourth roots

Let two maps `E`, `V` of a slab to the circle be given.  Twice the function which joins `E` to `1`
has the fourth power `V` on a surface.  The number with such surfaces, one after the other, is that
with surfaces of `E` in the slices, counted four times for every surface.

## Main definitions

* `FurtherProofs.PropertyP.Slab.rootPlace`: the surface.

## Main results

* `FurtherProofs.PropertyP.IsInvariant.rootPlaces`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- A number which is used to join two functions without zeros. -/
theorem root_add_ne_zero {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {w v : ℂ} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    (1 - r) * ((2 * w) ^ 4 - v) + 16 * r * w ^ 4 ≠ 0 := fun h => by
  have h1 : 16 * w ^ 4 = ((1 - r : ℝ) : ℂ) * v := by
    push_cast
    linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, norm_pow, hw, hv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 hr.2)] at h2
  norm_num at h2
  linarith [hr.1]

namespace Slab

section

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {S : Slab X} {E V : X → ℂ} {a b : ℝ}

/-- Where the function of a place has the norm one half, the map is not near one. -/
theorem half_le_of_norm_placeFun (hE : S.IsAngle E) (h : a < b) {x : X} (hx : x ∈ S.region)
    (h0 : ‖S.placeFun E a b x‖ = 1 / 2) : S.time x ∈ Icc a b ∧ 1 / 2 ≤ ‖E x - 1‖ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra h1
    rw [placeFun_of_le h (not_le.1 h1).le, hE.norm_eq_one x hx] at h0
    norm_num at h0
  · by_contra h1
    rw [placeFun_of_ge h (not_le.1 h1).le, norm_one] at h0
    norm_num at h0
  · have h1 := stepBetween_mem (a := a) (b := b) (t := S.time x)
    have h2 : (1 : ℂ) = S.placeFun E a b x -
        ((1 - stepBetween a b (S.time x) : ℝ) : ℂ) * (E x - 1) := by
      rw [placeFun]
      push_cast
      ring
    have h3 := (congrArg norm h2).trans_le (norm_sub_le _ _)
    rw [norm_one, h0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 h1.2)] at h3
    nlinarith [norm_nonneg (E x - 1), h1.1]

theorem norm_placeFun_of_root {x : X} (hV : S.IsAngle V) (hx : x ∈ S.region)
    (h0 : (2 * S.placeFun E a b x) ^ 4 - V x = 0) : ‖S.placeFun E a b x‖ = 1 / 2 := by
  have h1 := congrArg norm (sub_eq_zero.1 h0)
  rw [hV.norm_eq_one x hx, norm_pow, norm_mul, pow_eq_one_iff_of_nonneg (by positivity) (by simp),
    Complex.norm_ofNat] at h1
  linarith

theorem contMDiffOn_root (hE : S.IsAngle E) (hV : S.IsAngle V) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
    (fun x => (2 * S.placeFun E a b x) ^ 4 - V x) S.region := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => (2 * p.1) ^ 4 - p.2 := by fun_prop
  have h2 := (contMDiffOn_placeFun (a := a) (b := b) hE).prodMk_space hV.contMDiffOn
  exact (h1.contMDiff.comp_contMDiffOn h2).congr fun x _ => rfl

/-- **The surface in a slice** where twice the function of a place has the fourth power `V`. -/
def rootPlace (hE : S.IsAngle E) (hV : S.IsAngle V) (h : 0 < a ∧ a < b ∧ b < 1) : Place X where
  region := S.region
  toFun x := (2 * S.placeFun E a b x) ^ 4 - V x
  isOpen_region := S.isOpen_region
  smul_mem := S.smul_mem
  apply_smul g x hx := by rw [placeFun_smul hE g hx, hV.apply_smul g x hx]
  contMDiffOn := contMDiffOn_root hE hV
  isCompact := isCompact_zeros (F := fun x => (2 * S.placeFun E a b x) ^ 4 - V x) subset_rfl
    (contMDiffOn_root hE hV).continuousOn h.1 h.2.2 (fun _ hx _ => hx) fun _ hx h0 =>
      (half_le_of_norm_placeFun hE h.2.1 hx (norm_placeFun_of_root hV hx h0)).1

theorem rootPlace_zeros (hE : S.IsAngle E) (hV : S.IsAngle V) (h : 0 < a ∧ a < b ∧ b < 1) {x : X}
    (hx : x ∈ (S.rootPlace hE hV h).zeros) : x ∈ S.region ∧ S.time x ∈ Icc a b ∧
      (2 * S.placeFun E a b x) ^ 4 = V x ∧ 1 / 2 ≤ ‖E x - 1‖ :=
  have h1 := half_le_of_norm_placeFun hE h.2.1 hx.1 (norm_placeFun_of_root hV hx.1 hx.2)
  ⟨hx.1, h1.1, sub_eq_zero.1 hx.2, h1.2⟩

/-- The surface can be moved to that of the fourth power. -/
theorem isMove_rootPlace (E : S.angles) (hV : S.IsAngle V) (h : 0 < a ∧ a < b ∧ b < 1) :
    (S.rootPlace E.2 hV h).IsMove (S.place (E ^ 4).2 h) := by
  have h2 : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (Prod.snd : ℝ × X → X) (univ ×ˢ S.region) :=
    contMDiffOn_snd
  have h3 : MapsTo (Prod.snd : ℝ × X → X) (univ ×ˢ S.region) S.region := fun z hz => hz.2
  have h4 : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (Prod.fst : ℝ × X → ℝ) (univ ×ˢ S.region) :=
    contMDiffOn_fst
  have h5 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ × ℂ =>
      (1 - p.1) * ((2 * p.2.1) ^ 4 - p.2.2.1) + 16 * p.1 * p.2.2.2 := by
    have : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ × ℂ => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    fun_prop
  have h6 := h4.prodMk_space (((contMDiffOn_placeFun (a := a) (b := b) E.2).comp h2 h3).prodMk_space
    ((hV.contMDiffOn.comp h2 h3).prodMk_space
      ((contMDiffOn_placeFun (a := a) (b := b) (E ^ 4).2).comp h2 h3)))
  refine S.isMove (h := fun z => (1 - z.1) * ((2 * S.placeFun E.1 a b z.2) ^ 4 - V z.2) +
    16 * z.1 * S.placeFun (E ^ 4).1 a b z.2) (u := fun _ => 16) S.isOpen_region S.smul_mem
    subset_rfl (subset_inter subset_rfl subset_rfl)
    (union_subset (fun x hx => hx.1) fun x hx => hx.1) (h5.contMDiff.comp_contMDiffOn h6)
    contMDiffOn_const (fun g x hx => ⟨rfl, fun t => ?_⟩) (fun x hx => ⟨?_, by norm_num, ?_⟩) h.1
    h.2.2 (fun x hx _ => hx) fun r hr x hx h0 => ?_
  · simp only [placeFun_smul E.2 g hx, placeFun_smul (E ^ 4).2 g hx, hV.apply_smul g x hx]
  · simp [rootPlace]
  · simp [place]
  · have h6 : (E ^ 4).1 x = E.1 x ^ 4 := rfl
    constructor
    · by_contra h7
      refine root_add_ne_zero hr (E.2.norm_eq_one x hx) (hV.norm_eq_one x hx) ?_
      rwa [placeFun_of_le h.2.1 (not_le.1 h7).le, placeFun_of_le h.2.1 (not_le.1 h7).le, h6] at h0
    · by_contra h7
      refine root_add_ne_zero hr norm_one (hV.norm_eq_one x hx) ?_
      rw [placeFun_of_ge h.2.1 (not_le.1 h7).le, placeFun_of_ge h.2.1 (not_le.1 h7).le] at h0
      rwa [one_pow]

/-- The surfaces of copies of one map. -/
theorem places_replicate (E : S.angles) (j k : ℕ) : S.places j (List.replicate k E) =
    (List.range k).map fun i => S.place E.2 (slot_mem (Nat.lt_succ_self (4 * (j + i)))) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, places, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ rfl (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, add_assoc, add_comm i 1]

end

end Slab

namespace IsInvariant

variable {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)

include hn hX

/-- **Several places are replaced** by others in disjoint parts of the space. -/
theorem map_range_append {p p' : ℕ → Place X.toPiece} {Z : ℕ → Set X.toPiece} {m : ℤ} {k : ℕ}
    (hZ : ∀ i < k, ∀ j < i, Disjoint (Z i) (Z j))
    (hp : ∀ i < k, (p i).zeros ⊆ Z i ∧ (p' i).zeros ⊆ Z i)
    (h : ∀ i < k, ∀ l, IsSeparated l → (∀ r ∈ l, Disjoint (Z i) r.zeros) →
      n X (p i :: l) = m * n X (p' i :: l)) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlZ : ∀ i < k, ∀ r ∈ l, Disjoint (Z i) r.zeros) :
    IsSeparated ((List.range k).map p ++ l) ∧
      n X ((List.range k).map p ++ l) = m ^ k * n X ((List.range k).map p' ++ l) := by
  have hs : ∀ p : ℕ → Place X.toPiece, ∀ k' ≤ k, (∀ i < k, (p i).zeros ⊆ Z i) →
      ∀ l : List (Place X.toPiece), IsSeparated l → (∀ i < k', ∀ r ∈ l, Disjoint (Z i) r.zeros) →
        IsSeparated ((List.range k').map p ++ l) := fun p k' hk' hp l hl hlZ => by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem
      fun {i j} hi hj hij => ?_), hl, fun r hr r' hr' => ?_⟩
    · have hj' := (List.mem_range.1 hj).trans_le hk'
      exact (hZ j hj' i hij).symm.mono (hp i (hij.trans hj')) (hp j hj')
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have hi' := List.mem_range.1 hi
      exact (hlZ i hi' r' hr').mono_left (hp i (hi'.trans_le hk'))
  refine ⟨hs p k le_rfl (fun i hi => (hp i hi).1) l hl hlZ, ?_⟩
  have key : ∀ k' ≤ k, ∀ l : List (Place X.toPiece), IsSeparated l →
      (∀ i < k', ∀ r ∈ l, Disjoint (Z i) r.zeros) →
      n X ((List.range k').map p ++ l) = m ^ k' * n X ((List.range k').map p' ++ l) := by
    intro k'
    induction k' with
    | zero =>
      intro _ l _ _
      simp
    | succ j ih =>
      intro hj l hl hlZ
      have hp1 : ∀ i < k, (p i).zeros ⊆ Z i := fun i hi => (hp i hi).1
      have hp2 : ∀ i < k, (p' i).zeros ⊆ Z i := fun i hi => (hp i hi).2
      have h1 : ∀ r : Place X.toPiece, r.zeros ⊆ Z j → IsSeparated (r :: l) ∧
          ∀ i < j, ∀ r' ∈ r :: l, Disjoint (Z i) r'.zeros := fun r hr =>
        ⟨List.pairwise_cons.2 ⟨fun r' hr' => (hlZ j (Nat.lt_succ_self j) r' hr').mono_left hr, hl⟩,
          fun i hi r' hr' => by
            rcases List.mem_cons.1 hr' with rfl | hr'
            · exact (hZ j hj i hi).symm.mono_right hr
            · exact hlZ i (hi.trans (Nat.lt_succ_self j)) r' hr'⟩
      have h2 : ∀ p : ℕ → Place X.toPiece, (List.range (j + 1)).map p ++ l =
          (List.range j).map p ++ p j :: l := fun p => by
        rw [List.range_succ, List.map_append, List.append_assoc]
        rfl
      have h3 := h1 (p j) (hp1 j hj)
      have h4 := h1 (p' j) (hp2 j hj)
      have h5 := hs p' j (Nat.le_of_succ_le hj) hp2
      rw [h2, h2, ih (Nat.le_of_succ_le hj) _ h3.1 h3.2,
        hn.perm hX (h5 _ h3.1 h3.2) List.perm_middle,
        h j hj _ (h5 l hl fun i hi => hlZ i (hi.trans (Nat.lt_succ_self j))) fun r hr => ?_,
        ← hn.perm hX (h5 _ h4.1 h4.2) List.perm_middle, pow_succ, mul_assoc]
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
        have hi' := List.mem_range.1 hi
        exact (hZ j hj i hi').mono_right (hp2 i (hi'.trans hj))
      · exact hlZ j (Nat.lt_succ_self j) r hr
  exact key k le_rfl l hl hlZ

variable {S : Slab X.toPiece}

/-- The number with the surface of a power. -/
theorem place_pow (E : S.angles) {a b : ℝ} (h : 0 < a ∧ a < b ∧ b < 1)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hS : S.IsFree l a b) (m : ℕ) :
    n X (S.place (E ^ m).2 h :: l) = m * n X (S.place E.2 h :: l) := by
  obtain ⟨c, hc, hcb⟩ := exists_between h.2.1
  obtain ⟨d, hd, hdb⟩ := exists_between hcb
  have key : ∀ E' : S.angles, n X (S.place (E * E').2 h :: l) =
      n X (S.place E.2 h :: l) + n X (S.place E'.2 h :: l) := fun E' => by
    refine (hn.place_mul hX E.2 E'.2 h.1 hc hd hdb h.2.2 hl hS).trans ?_
    rw [hn.place_eq hX E.2 _ h hl (hS.mono le_rfl hcb.le) hS,
      hn.place_eq hX E'.2 _ h hl (hS.mono (hc.trans hd).le le_rfl) hS]
  induction m with
  | zero =>
    have h1 := key 1
    simp only [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ m ih =>
    have h1 := key (E ^ m)
    simp only [← pow_succ'] at h1
    rw [h1, ih]
    push_cast
    ring

/-- Copies of one surface are moved to later slices. -/
theorem places_shift (E : S.angles) {a b a' b' : ℕ → ℝ} (h : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1)
    (h' : ∀ i, 0 < a' i ∧ a' i < b' i ∧ b' i < 1) {k : ℕ} (hab : ∀ i < k, ∀ j < i, b j < a i)
    (hab' : ∀ i < k, ∀ j < i, b' j < a' i) (hba : ∀ i < k, ∀ j < k, b i < a' j)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hS : S.IsFree l 0 1) :
    n X ((List.range k).map (fun i => S.place E.2 (h i)) ++ l) =
      n X ((List.range k).map (fun i => S.place E.2 (h' i)) ++ l) := by
  let Z : ℕ → Set X.toPiece := fun i =>
    {x | x ∈ S.region ∧ S.time x ∈ Icc (a i) (b i) ∪ Icc (a' i) (b' i)}
  have h1 := (hn.map_range_append hX (p := fun i => S.place E.2 (h i))
    (p' := fun i => S.place E.2 (h' i)) (Z := Z) (m := 1) (k := k) (fun i hi j hj =>
      disjoint_left.2 fun x hx hx' => ?_) (fun i _ => ⟨fun x hx => ?_, fun x hx => ?_⟩)
    (fun i _ l hl hS => ?_) hl fun i _ r hr => disjoint_left.2 fun x hx hxr => ?_).2
  · rwa [one_pow, one_mul] at h1
  · have hj' := hj.trans hi
    rcases hx.2 with h2 | h2 <;> rcases hx'.2 with h3 | h3
    · exact (hab i hi j hj).not_ge (h2.1.trans h3.2)
    · exact (hba i hi j hj').not_ge (h3.1.trans h2.2)
    · exact (hba j hj' i hi).not_ge (h2.1.trans h3.2)
    · exact (hab' i hi j hj).not_ge (h2.1.trans h3.2)
  · have h2 := Slab.time_mem_of_mem_zeros E.2 (h i) hx
    exact ⟨h2.1, .inl h2.2⟩
  · have h2 := Slab.time_mem_of_mem_zeros E.2 (h' i) hx
    exact ⟨h2.1, .inr h2.2⟩
  · rw [one_mul]
    exact hn.place_eq hX E.2 _ _ hl (fun r hr x hx hxS hxt =>
      disjoint_left.1 (hS r hr) ⟨hxS, .inl hxt⟩ hx) fun r hr x hx hxS hxt =>
        disjoint_left.1 (hS r hr) ⟨hxS, .inr hxt⟩ hx
  · refine hS r hr x hxr hx.1 (hx.2.elim (fun h2 => ?_) fun h2 => ?_)
    · exact ⟨(h i).1.le.trans h2.1, h2.2.trans (h i).2.2.le⟩
    · exact ⟨(h' i).1.le.trans h2.1, h2.2.trans (h' i).2.2.le⟩

/-- **The number with surfaces given by fourth roots** in different slices. -/
theorem rootPlaces (E : S.angles) (V : ℕ → S.angles) {a b : ℕ → ℝ}
    (h : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) (hab : ∀ i, b i < a (i + 1))
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hS : S.IsFree l 0 1) (k : ℕ) :
    IsSeparated ((List.range k).map (fun i => S.rootPlace E.2 (V i).2 (h i)) ++ l) ∧
      n X ((List.range k).map (fun i => S.rootPlace E.2 (V i).2 (h i)) ++ l) =
        4 ^ k * n X (S.places 0 (List.replicate k E) ++ l) := by
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun i => (h i).2.1.trans (hab i)
  have hab' : ∀ i j, j < i → b j < a i := fun i j hij =>
    (hab j).trans_le (ha.monotone (Nat.succ_le_of_lt hij))
  let Z : ℕ → Set X.toPiece := fun i => {x | x ∈ S.region ∧ S.time x ∈ Icc (a i) (b i)}
  have h4 : ∀ i, ∀ l : List (Place X.toPiece), IsSeparated l →
      (∀ r ∈ l, Disjoint (Z i) r.zeros) →
      n X (S.rootPlace E.2 (V i).2 (h i) :: l) = 4 * n X (S.place E.2 (h i) :: l) :=
    fun i l hl hS => by
      have h3 : S.IsFree l (a i) (b i) := fun r hr x hx hxS hxt =>
        disjoint_left.1 (hS r hr) ⟨hxS, hxt⟩ hx
      refine (hn.move hX (List.pairwise_cons.2 ⟨h3.disjoint fun x hx =>
        (Slab.rootPlace_zeros E.2 (V i).2 (h i) hx).imp_right And.left, hl⟩)
        (List.pairwise_cons.2 ⟨h3.disjoint fun x hx =>
          Slab.time_mem_of_mem_zeros (E ^ 4).2 (h i) hx, hl⟩)
        (Slab.isMove_rootPlace E (V i).2 (h i))).trans (hn.place_pow hX E (h i) hl h3 4)
  obtain ⟨h1, h2⟩ := hn.map_range_append hX (p := fun i => S.rootPlace E.2 (V i).2 (h i))
    (p' := fun i => S.place E.2 (h i)) (Z := Z) (m := 4) (k := k) (fun i _ j hj =>
      disjoint_left.2 fun x hx hx' => (hab' i j hj).not_ge (hx.2.1.trans hx'.2.2))
    (fun i _ => ⟨fun x hx => (Slab.rootPlace_zeros E.2 (V i).2 (h i) hx).imp_right And.left,
      fun x hx => Slab.time_mem_of_mem_zeros E.2 (h i) hx⟩) (fun i _ => h4 i) hl
    fun i _ r hr => disjoint_left.2 fun x hx hxr =>
      hS r hr x hxr hx.1 ⟨(h i).1.le.trans hx.2.1, hx.2.2.trans (h i).2.2.le⟩
  refine ⟨h1, h2.trans (congrArg (4 ^ k * ·) ?_)⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - b k))
  have hbk : 0 < 1 - b k := sub_pos.2 (h k).2.2
  have hm' : b k < slotTime (4 * (m + k)) := by
    have h3 : 1 < m * (1 - b k) := (div_lt_iff₀ hbk).1 hm
    rw [slotTime, lt_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hb : ∀ i < k, b i < b k := fun i hi => (hab' k i hi).trans (h k).2.1
  rw [hn.places_shift hX E h (fun i => slot_mem (Nat.lt_succ_self (4 * (m + k + i))))
    (fun i _ j hj => hab' i j hj) (fun i _ j hj => slotTime_lt (by lia)) (fun i hi j _ =>
      (hb i hi).trans (hm'.trans_le (monotone_slotTime (by lia)))) hl hS, Slab.places_replicate]
  exact (hn.places_shift hX E (fun i => slot_mem (Nat.lt_succ_self (4 * (0 + i))))
    (fun i => slot_mem (Nat.lt_succ_self (4 * (m + k + i)))) (fun i _ j hj => slotTime_lt (by lia))
    (fun i _ j hj => slotTime_lt (by lia)) (fun i hi j _ => slotTime_lt (by lia)) hl hS).symm

end IsInvariant

end FurtherProofs.PropertyP
