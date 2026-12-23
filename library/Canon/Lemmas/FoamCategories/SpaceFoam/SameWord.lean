/-
A word determines its foam.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.LikeNodes
import Canon.Lemmas.FoamCategories.SpaceFoam.Matched
import Canon.Lemmas.FoamCategories.SpaceFoam.MotionIsotopy
import Canon.Lemmas.FoamCategories.SpaceFoam.SameSeams
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Heights

/-!
# A word determines its foam

Two left-directed foams that are read as the same word have nodes of the same kinds in the same
order, and at every height between them seams of the same colours from left to right.  So a change
of the heights and a slide of the plane along its horizontal lines carry the one foam to the other,
up to the sizes of the gaps.

## Main results

* `FoamCat.SpaceFoam.IsLeftDirected.exists_isPlaneMotion`: the motion of the plane.
* `FoamCat.SpaceFoam.IsLeftDirected.exists_isIsotopy`: **a word determines its foam** up to isotopy.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {N n : ℕ} {F : SpaceFoam ι}
  {G : SpaceFoam ι'} {x y u : List ℕ} {D : List Layer} {r s t : ℝ} {z w : ℕ → ℂ} {a b a' b' : ℕ → ℕ}
  {τ : ℝ → ℝ} {I J : Set ℝ}

/-! ### Heights -/

/-- An increasing change of the height that carries points of increasing heights to others, near
which it is a translation. -/
theorem exists_increasing_heights (hr : 0 < r) (hw : ∀ i j, i < j → j < n → (w i).im < (w j).im)
    (hz : ∀ i j, i < j → j < n → (z i).im < (z j).im) (hwr : ∀ k < n, |(w k).im| < r)
    (hzr : ∀ k < n, |(z k).im| < r) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧ (∀ t, r ≤ |t| → τ t = t) ∧
      ∀ k < n, ∀ᶠ t in 𝓝 (w k).im, τ t = t + ((z k).im - (w k).im) := by
  have hw' : ∀ i < n, ∀ j < n, (w i).im < (w j).im → i < j := fun i hi j hj h => by
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact h'
    · exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (hw j i h' hi)).elim
  have hc : ∀ t, ∃ s, ∀ k < n, (w k).im = t → (z k).im = s := fun t => by
    by_cases h : ∃ k < n, (w k).im = t
    · obtain ⟨k, hk, rfl⟩ := h
      refine ⟨(z k).im, fun l hl h' => ?_⟩
      rcases lt_trichotomy k l with h'' | rfl | h''
      · exact ((hw k l h'' hl).ne' h').elim
      · rfl
      · exact ((hw l k h'' hk).ne h').elim
    · exact ⟨0, fun k hk h' => (h ⟨k, hk, h'⟩).elim⟩
  choose c hc using hc
  have hA : ∀ a ∈ (Finset.range n).image fun k => (w k).im,
      ∃ k < n, (w k).im = a ∧ c a = (z k).im := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨k, Finset.mem_range.1 hk, rfl, (hc _ k (Finset.mem_range.1 hk) rfl).symm⟩
  obtain ⟨τ, h₁, h₂, h₃, h₄, h₅⟩ := exists_increasing_germs (p := -r) (q := r) (by linarith)
    ((Finset.range n).image fun k => (w k).im) (fun a t => t + (c a - a)) (fun a ha => by
      obtain ⟨k, hk, rfl, -⟩ := hA a ha
      exact abs_lt.1 (hwr k hk)) (fun a _ => contDiff_id.add contDiff_const)
    (fun a _ x => by simp) (fun a ha => by
      obtain ⟨k, hk, -, h⟩ := hA a ha
      rw [add_sub_cancel, h]
      exact abs_lt.1 (hzr k hk)) fun a ha b hb hab => by
      obtain ⟨k, hk, rfl, hk'⟩ := hA a ha
      obtain ⟨l, hl, rfl, hl'⟩ := hA b hb
      simp only [add_sub_cancel, hk', hl']
      exact hz k l (hw' k hk l hl hab) hl
  refine ⟨τ, h₁, h₂, fun t ht => ?_, fun k hk => ?_⟩
  · rcases le_abs'.1 ht with h | h
    exacts [h₃ t h, h₄ t h]
  · rw [hc _ k hk rfl]
    exact h₅ _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk))

/-! ### Rows -/

/-- The number of points of the seams at the height of a node. -/
theorem IsScan.ncard_row (h : F.IsScan κ x D z a b) {k : ℕ} (hk : k < D.length) :
    (row F.trace (z k).im).ncard = D[k].1.length + 1 + D[k].2.2.length := by
  have hz : (z k).re ∈ row F.trace (z k).im := h.isScanned.mem k hk
  have hfin := h.isScanned.finite_row (z k).im
  rw [← (h.isSlice_left k hk).ncard_inter, ← (h.isSlice_right k hk).ncard_inter,
    ← ncard_singleton (z k).re, ← ncard_union_eq ?_ (hfin.inter_of_left _) (finite_singleton _),
    ← ncard_union_eq ?_ ((hfin.inter_of_left _).union (finite_singleton _)) (hfin.inter_of_left _)]
  · congr 1
    ext c
    simp only [mem_union, mem_inter_iff, mem_Iio, mem_singleton_iff, mem_Ioi]
    constructor
    · intro hc
      rcases lt_trichotomy c (z k).re with h | h | h
      exacts [.inl (.inl ⟨hc, h⟩), .inl (.inr h), .inr ⟨hc, h⟩]
    · rintro ((h | rfl) | h)
      exacts [h.1, hz, h.1]
  · rw [Set.disjoint_left]
    rintro c (⟨-, h⟩ | h) ⟨-, h'⟩
    · exact lt_asymm (mem_Iio.1 h) h'
    · exact h'.ne' h
  · rw [Set.disjoint_left]
    rintro c ⟨-, h⟩ h'
    exact h.ne h'

/-- The dots of a scanned foam are nodes. -/
theorem IsScan.exists_eq_dot (hF : F.IsLeftDirected κ N) (h : F.IsScan κ x D z a b) (i : ι) :
    ∃ k < D.length, z k = F.dot i := by
  have h₁ := (hF.dot i _ _ _ rfl).2.2.2.1
  obtain ⟨k, hk, he⟩ : ∃ k < D.length, (z k).im = (F.dot i).im := by
    by_contra! h'
    exact (h.isSlice _ (abs_le.1 h₁.le) h').dot_notMem i rfl (mem_univ _)
  refine ⟨k, hk, Complex.ext ?_ he⟩
  rcases lt_trichotomy (F.dot i).re (z k).re with h₂ | h₂ | h₂
  · exact ((h.isSlice_left k hk).dot_notMem i he.symm h₂).elim
  · exact h₂.symm
  · exact ((h.isSlice_right k hk).dot_notMem i he.symm h₂).elim

/-- A scanned foam has finitely many dots. -/
theorem IsScan.finite_range_dot (hF : F.IsLeftDirected κ N) (h : F.IsScan κ x D z a b) :
    (range F.dot).Finite := by
  refine ((finite_Iio D.length).image z).subset ?_
  rintro _ ⟨i, rfl⟩
  exact h.exists_eq_dot hF i

/-- An increasing map that carries the seams of one slice to those of another slice with the same
word keeps their colours. -/
theorem IsSlice.gap_eq_zero_iff {m : ℝ → ℝ} (hm : StrictMono m) (hm' : Function.Surjective m)
    (hG : G.IsSlice I t u) (hF : F.IsSlice J s u) (hI : ∀ c, c ∈ I ↔ m c ∈ J)
    (h : ∀ c ∈ I, (⟨c, t⟩ : ℂ) ∈ G.trace ↔ (⟨m c, s⟩ : ℂ) ∈ F.trace) {c : ℝ} (hc : c ∈ I) (k : ℕ) :
    G.gap k ⟨c, t⟩ = 0 ↔ F.gap k ⟨m c, s⟩ = 0 := by
  have key : ∀ {ι : Type} {F : SpaceFoam ι} {I : Set ℝ} {t : ℝ}, F.IsSlice I t u → ∃ xs : List ℝ,
      xs.Pairwise (· < ·) ∧ (∀ c k, c ∈ I ∧ F.gap k ⟨c, t⟩ = 0 ↔ (c, k) ∈ xs.zip u) ∧
      ∀ c, c ∈ xs ↔ c ∈ I ∧ (⟨c, t⟩ : ℂ) ∈ F.trace := by
    rintro ι F I t ⟨⟨xs, hl, hxs, h₁⟩, -, h₂⟩
    refine ⟨xs, hxs, h₁, fun c => ⟨fun hc => ?_, ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      obtain ⟨h₃, h₄⟩ := (h₁ xs[i] (u[i]'(hl ▸ hi))).2
        (List.mem_iff_getElem.2 ⟨i, by simpa [hl] using hi, by simp⟩)
      exact ⟨h₃, .inl ⟨_, h₄⟩⟩
    · rintro ⟨hc, ⟨k, hk⟩ | ⟨i, hi⟩⟩
      · exact (List.of_mem_zip ((h₁ c k).1 ⟨hc, hk⟩)).1
      · exact (h₂ i (by rw [hi]) (by rwa [hi])).elim
  obtain ⟨xs, hxs, h₁, h₂⟩ := key hG
  obtain ⟨ys, hys, h₁', h₂'⟩ := key hF
  have he : xs.map m = ys := by
    refine (List.pairwise_map.2 (hxs.imp fun h => hm h)).eq_of_mem_iff hys fun a => ?_
    obtain ⟨a, rfl⟩ := hm' a
    rw [List.mem_map_of_injective hm.injective, h₂, h₂', ← hI]
    exact and_congr_right (h a)
  have h₃ := h₁ c k
  have h₄ := h₁' (m c) k
  rw [← he, List.zip_map_left, show (m c, k) = Prod.map m id (c, k) from rfl,
    List.mem_map_of_injective (hm.injective.prodMap Function.injective_id), ← h₃, ← hI] at h₄
  simpa [hc] using h₄.symm

/-- The colours of the seams at a node. -/
theorem IsNodeAt.gap_eq_zero_iff {v : ℂ} {g : Node} (h : F.IsNodeAt κ v g) (k : ℕ) :
    F.gap k v = 0 ↔ k ∈ g.dom ++ g.cod := by
  cases g with
  | cup l =>
    simp only [Node.dom, Node.cod]
    exact ⟨fun hk => by simpa using by_contra fun hl => h.2.2.2.1 k hl hk, fun hk => by
      obtain rfl : k = l := by simpa using hk
      exact h.1⟩
  | cap l =>
    simp only [Node.dom, Node.cod]
    exact ⟨fun hk => by simpa using by_contra fun hl => h.2.2.2.1 k hl hk, fun hk => by
      obtain rfl : k = l := by simpa using hk
      exact h.1⟩
  | cross l m =>
    simp only [Node.dom, Node.cod]
    constructor
    · intro hk
      by_contra hn
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hn
      exact h.2.2.2.2.2.1 k hn.1 hn.2.1 hk
    · intro hk
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      exacts [h.1, h.2.1, h.2.1, h.1]
  | dot c d j => simp [Node.dom, Node.cod, h.1 k]

/-! ### Two foams with the same word

The function `τ` carries the heights of the nodes of `G` to those of `F`. -/

section Pair

variable (sF : F.IsScan κ x D z a b) (sG : G.IsScan κ' x D w a' b') (hτ' : StrictMono τ)
  (hτw : ∀ k < D.length, τ (w k).im = (z k).im)
include sF sG hτ' hτw

/-- Corresponding heights lie in the same storey. -/
theorem IsScan.storey_apply : storey z D.length (τ t) = storey w D.length t :=
  storey_eq sF.isScanned.im_lt storey_le fun i hi => by
    rw [lt_storey_iff sG.isScanned.im_lt hi, ← hτw i hi, hτ'.lt_iff_lt]

/-- Corresponding rows have the same number of points. -/
theorem IsScan.ncard_row_eq (ht : |t| ≤ 1) (hτt : |τ t| ≤ 1) :
    (row G.trace t).ncard = (row F.trace (τ t)).ncard := by
  by_cases h : ∃ k < D.length, (w k).im = t
  · obtain ⟨k, hk, rfl⟩ := h
    rw [hτw k hk, sF.ncard_row hk, sG.ncard_row hk]
  · push Not at h
    rw [(sG.isSlice t (abs_le.1 ht) h).ncard_row, (sF.isSlice (τ t) (abs_le.1 hτt) fun k hk h' =>
      h k hk (hτ'.injective ((hτw k hk).trans h'))).ncard_row, sF.storey_apply sG hτ' hτw]

/-- Points of corresponding rows with equally many points on their left are nodes together. -/
theorem IsScan.eq_node_iff {p q : ℝ} (hp : (⟨p, t⟩ : ℂ) ∈ G.trace) (hq : (⟨q, τ t⟩ : ℂ) ∈ F.trace)
    (h : leftCount G.trace ⟨p, t⟩ = leftCount F.trace ⟨q, τ t⟩) {k : ℕ} (hk : k < D.length) :
    w k = ⟨p, t⟩ ↔ z k = ⟨q, τ t⟩ := by
  constructor
  · intro hw
    have ht : (w k).im = t := by rw [hw]
    refine eq_of_leftCount_eq (sF.isScanned.finite_row _) (sF.isScanned.mem k hk) hq
      (by rw [← hτw k hk, ht]) ?_
    rw [← h, ← hw, sF.leftCount_eq k hk, sG.leftCount_eq k hk]
  · intro hz
    have ht : (w k).im = t := hτ'.injective (by rw [hτw k hk, hz])
    refine eq_of_leftCount_eq (sG.isScanned.finite_row _) (sG.isScanned.mem k hk) hp ht ?_
    rw [h, ← hz, sF.leftCount_eq k hk, sG.leftCount_eq k hk]

/-- Points of corresponding rows with equally many points on their left look alike. -/
theorem IsScan.isLike (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
    (hτ : ContDiff ℝ ∞ τ)
    (hτe : ∀ k < D.length, ∀ᶠ t in 𝓝 (w k).im, τ t = t + ((z k).im - (w k).im))
    {p q : ℝ} (hp : (⟨p, t⟩ : ℂ) ∈ G.trace) (hq : (⟨q, τ t⟩ : ℂ) ∈ F.trace)
    (h : leftCount G.trace ⟨p, t⟩ = leftCount F.trace ⟨q, τ t⟩) :
    IsLike False G.trace {v | (⟨v.re, τ v.im⟩ : ℂ) ∈ F.trace} ⟨p, t⟩ ⟨q, t⟩ := by
  by_cases hn : ∃ k < D.length, w k = ⟨p, t⟩
  · obtain ⟨k, hk, hw⟩ := hn
    have hz := (sF.eq_node_iff sG hτ' hτw hp hq h hk).1 hw
    have := isLike_of_isNodeAt hF hG (sF.finite_range_dot hF) (sG.finite_range_dot hG)
      (sG.isNodeAt k hk) (sF.isNodeAt k hk) hτ (hτe k hk)
    rwa [hw, hz] at this
  · push Not at hn
    refine isLike_of_isRegularAt (sG.isScanned.regular _ hp fun k hk h' => hn k hk h'.symm)
      (IsRegularAt.comap_im hτ (sF.isScanned.regular _ hq fun k hk h' => hn k hk
        ((sF.eq_node_iff sG hτ' hτw hp hq h hk).2 h'.symm))) hp hq rfl

/-- Near one height a slide carries the rows of one foam to those of the other. -/
theorem IsScan.exists_isSlide_near (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
    (hτ : ContDiff ℝ ∞ τ)
    (hτe : ∀ k < D.length, ∀ᶠ t in 𝓝 (w k).im, τ t = t + ((z k).im - (w k).im)) (hr : 0 < r)
    (hτ1 : ∀ t, |t| ≤ 1 → |τ t| ≤ 1) (hFr : ∀ v ∈ F.trace, |v.im| ≤ 1 → |v.re| < r)
    (hGr : ∀ v ∈ G.trace, |v.im| ≤ 1 → |v.re| < r) (ht : |t| < 1) :
    ∃ p, IsSlide r p ∧
      ∀ᶠ y in 𝓝 t, Matches G.trace {v | (⟨v.re, τ v.im⟩ : ℂ) ∈ F.trace} p y := by
  have hc : IsClosed {v : ℂ | |v.im| ≤ 1} := isClosed_le Complex.continuous_im.abs continuous_const
  have hcτ : Continuous fun v : ℂ => (⟨v.re, τ v.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (hτ.continuous.comp Complex.continuous_im))
  have hrow : ∀ S : Set ℂ, {x : ℝ | (⟨x, t⟩ : ℂ) ∈ S ∩ {v | |v.im| ≤ 1}} = row S t := fun S =>
    Set.ext fun x => and_iff_left ht.le
  have hcount : ∀ (S : Set ℂ) (a : ℝ),
      leftCount (S ∩ {v | |v.im| ≤ 1}) ⟨a, t⟩ = leftCount S ⟨a, t⟩ := fun S a => by
    rw [leftCount_mk, leftCount_mk]
    congr 1
    exact Set.ext fun x => and_congr_left fun _ => and_iff_left ht.le
  obtain ⟨p, hp, hm, -⟩ := exists_isSlide_of_isLike (V := ∅) (y₀ := t)
    (S := G.trace ∩ {v | |v.im| ≤ 1})
    (S' := {v | (⟨v.re, τ v.im⟩ : ℂ) ∈ F.trace} ∩ {v | |v.im| ≤ 1}) hr
    (sG.isScanned.isClosed.inter hc) ((sF.isScanned.isClosed.preimage hcτ).inter hc)
    (fun v hv => hGr v hv.1 hv.2) (fun v hv => hFr ⟨v.re, τ v.im⟩ hv.1 (hτ1 _ hv.2))
    (by rw [hrow]; exact sG.isScanned.finite_row t)
    (by rw [hrow]; exact sF.isScanned.finite_row (τ t))
    (by rw [hrow, hrow]; exact sF.ncard_row_eq sG hτ' hτw ht.le (hτ1 t ht.le))
    fun p q hp hq h => by
      rw [hcount, hcount] at h
      obtain ⟨μ, h₁, h₂, h₃, -, h₄⟩ := sF.isLike sG hτ' hτw hF hG hτ hτe hp.1 hq.1
        (h.trans ((leftCount_mk _ q t).trans (leftCount_mk F.trace q (τ t)).symm))
      exact ⟨μ, h₁, h₂, h₃, False.elim, h₄.mono fun v hv => and_congr_left fun _ => hv⟩
  refine ⟨p, hp, ?_⟩
  filter_upwards [hm, (continuous_abs.tendsto t).eventually (gt_mem_nhds ht)] with y hy hy' a
  simpa [hy'.le] using hy a

/-- A slide carries the rows of one foam to those of the other. -/
theorem IsScan.exists_isSlide (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
    (hτ : ContDiff ℝ ∞ τ)
    (hτe : ∀ k < D.length, ∀ᶠ t in 𝓝 (w k).im, τ t = t + ((z k).im - (w k).im)) (hr : 0 < r)
    (hτ1 : ∀ t, |t| ≤ 1 → |τ t| ≤ 1) (hFr : ∀ v ∈ F.trace, |v.im| ≤ 1 → |v.re| < r)
    (hGr : ∀ v ∈ G.trace, |v.im| ≤ 1 → |v.re| < r)
    (hout : ∀ v : ℂ, r ≤ |v.im| → (v ∈ G.trace ↔ (⟨v.re, τ v.im⟩ : ℂ) ∈ F.trace)) (hrs : r < s)
    (hs : s ≤ 1) :
    ∃ p, IsSlide r p ∧ (∀ y, Matches G.trace {v | (⟨v.re, τ v.im⟩ : ℂ) ∈ F.trace} p y) ∧
      ∀ v : ℂ, s ≤ |v.im| → p v = v.re := by
  have hL : ∀ t, ∃ p, IsSlide r p ∧
      ∀ᶠ y in 𝓝 t, Matches G.trace {v | (⟨v.re, τ v.im⟩ : ℂ) ∈ F.trace} p y := fun t => by
    by_cases ht : |t| < 1
    · exact sF.exists_isSlide_near sG hτ' hτw hF hG hτ hτe hr hτ1 hFr hGr ht
    · refine ⟨fun v => v.re, isSlide_re r, ?_⟩
      filter_upwards [(continuous_abs.tendsto t).eventually
        (lt_mem_nhds ((hrs.trans_le hs).trans_le (not_lt.1 ht)))] with y hy a
      exact hout ⟨a, y⟩ hy.le
  choose L hL hLm using hL
  obtain ⟨p, hp, hm, h₁, h₂, -⟩ := exists_isSlide_matches (s := -r) (t := r) (s' := -s) (t' := s)
    (by linarith) hrs sG.isScanned.finite_row (fun y hy a => hout ⟨a, y⟩ (le_abs'.2 (.inl hy)))
    (fun y hy a => hout ⟨a, y⟩ (le_abs'.2 (.inr hy))) L hL hLm ∅ (by simp)
  exact ⟨p, hp, hm, fun v hv => (le_abs'.1 hv).elim (h₁ v) (h₂ v)⟩

/-- A slide that carries the rows of one foam to those of the other carries nodes to nodes. -/
theorem IsScan.apply_node {p : ℂ → ℝ} (hp : IsSlide r p)
    (hm : ∀ y, Matches G.trace {v | (⟨v.re, τ v.im⟩ : ℂ) ∈ F.trace} p y) {k : ℕ}
    (hk : k < D.length) : (⟨p (w k), τ (w k).im⟩ : ℂ) = z k := by
  have h₁ := hm (w k).im (w k).re
  have h₂ : (⟨p (w k), τ (w k).im⟩ : ℂ) ∈ F.trace := h₁.1 (sG.isScanned.mem k hk)
  refine ((sF.eq_node_iff sG hτ' hτw (sG.isScanned.mem k hk) h₂ ?_ hk).1 rfl).symm
  rw [leftCount_mk, leftCount_mk,
    ← ncard_image_of_injective _ (hp.strictMono (w k).im).injective]
  congr 1
  ext c
  constructor
  · rintro ⟨c, ⟨h₃, h₄⟩, rfl⟩
    exact ⟨(hm _ c).1 h₃, hp.strictMono _ h₄⟩
  · rintro ⟨h₃, h₄⟩
    obtain ⟨c, rfl⟩ := hp.surjective (w k).im c
    exact ⟨c, ⟨(hm _ c).2 h₃, (hp.strictMono (w k).im).lt_iff_lt.1 h₄⟩, rfl⟩

/-- A slide that carries the rows of one foam to those of the other keeps the colours. -/
theorem IsScan.gap_eq_zero_iff {p : ℂ → ℝ} (hp : IsSlide r p)
    (hm : ∀ y, Matches G.trace {v | (⟨v.re, τ v.im⟩ : ℂ) ∈ F.trace} p y)
    (hτ1 : ∀ t, |t| ≤ 1 → |τ t| ≤ 1) {v : ℂ} (hv : |v.im| ≤ 1) (k : ℕ) :
    G.gap k v = 0 ↔ F.gap k ⟨p v, τ v.im⟩ = 0 := by
  have hmono := hp.strictMono v.im
  by_cases h : ∃ l < D.length, (w l).im = v.im
  · obtain ⟨l, hl, he⟩ := h
    have hn := sF.apply_node sG hτ' hτw hp hm hl
    have hre : p ⟨(w l).re, v.im⟩ = (z l).re := by rw [← he]; exact congrArg Complex.re hn
    have him : (z l).im = τ v.im := by rw [← he]; exact congrArg Complex.im hn.symm
    have h₁ := sF.isSlice_left l hl
    have h₂ := sF.isSlice_right l hl
    have h₁' := sG.isSlice_left l hl
    have h₂' := sG.isSlice_right l hl
    rw [he] at h₁' h₂'
    rw [him] at h₁ h₂
    rcases lt_trichotomy v.re (w l).re with h | h | h
    · exact h₁'.gap_eq_zero_iff hmono (hp.surjective v.im) h₁
        (fun c => by rw [mem_Iio, mem_Iio, ← hre, hmono.lt_iff_lt]) (fun c _ => hm v.im c) h k
    · obtain rfl : w l = v := Complex.ext h.symm he
      rw [hn, (sF.isNodeAt l hl).gap_eq_zero_iff, (sG.isNodeAt l hl).gap_eq_zero_iff]
    · exact h₂'.gap_eq_zero_iff hmono (hp.surjective v.im) h₂
        (fun c => by rw [mem_Ioi, mem_Ioi, ← hre, hmono.lt_iff_lt]) (fun c _ => hm v.im c) h k
  · push Not at h
    have h₁ := sF.isSlice (τ v.im) (abs_le.1 (hτ1 _ hv)) fun k hk h' =>
      h k hk (hτ'.injective ((hτw k hk).trans h'))
    rw [sF.storey_apply sG hτ' hτw] at h₁
    exact (sG.isSlice v.im (abs_le.1 hv) h).gap_eq_zero_iff hmono (hp.surjective v.im) h₁
      (fun _ => iff_of_true (mem_univ _) (mem_univ _)) (fun c _ => hm v.im c) (mem_univ _) k

end Pair

/-! ### Dots -/

/-- Dots at nodes of one kind have the same decoration. -/
theorem IsNodeAt.exists_dot {v v' : ℂ} {g : Node} (h : F.IsNodeAt κ v g) (h' : G.IsNodeAt κ' v' g)
    {i : ι} (hi : F.dot i = v) :
    (∃ j, κ' j = κ i ∧ G.dot j = v') ∧ ∀ i', F.dot i' = v → i' = i := by
  cases g with
  | cup k => exact (h.2.2.2.2 i hi).elim
  | cap k => exact (h.2.2.2.2 i hi).elim
  | cross k l => exact (h.2.2.2.2.2.2 i hi).elim
  | dot c d e =>
    obtain ⟨-, i₀, -, h₂, h₃⟩ := h
    obtain ⟨-, j, h₁', h₂', -⟩ := h'
    obtain rfl := h₃ i hi
    exact ⟨⟨j, h₂'.trans h₂.symm, h₁'⟩, h₃⟩

/-- The nodes of a scanned foam are different. -/
theorem IsScan.eq_of_eq (h : F.IsScan κ x D z a b) {k l : ℕ} (hk : k < D.length)
    (hl : l < D.length) (hz : z k = z l) : k = l := by
  rcases lt_trichotomy k l with h' | h' | h'
  · exact ((h.isScanned.im_lt _ _ h' hl).ne (congrArg Complex.im hz)).elim
  · exact h'
  · exact ((h.isScanned.im_lt _ _ h' hk).ne' (congrArg Complex.im hz)).elim

/-- The dots of two foams that are read as the same picture correspond to each other. -/
theorem IsScan.exists_equiv (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
    (sF : F.IsScan κ x D z a b) (sG : G.IsScan κ' x D w a' b') :
    ∃ e : ι ≃ ι', (∀ i, κ' (e i) = κ i) ∧
      ∀ i, ∃ k < D.length, F.dot i = z k ∧ G.dot (e i) = w k := by
  have h₁ : ∀ i, ∃ j, κ' j = κ i ∧ ∃ k < D.length, F.dot i = z k ∧ G.dot j = w k := fun i => by
    obtain ⟨k, hk, hi⟩ := sF.exists_eq_dot hF i
    obtain ⟨⟨j, hj, hj'⟩, -⟩ := (sF.isNodeAt k hk).exists_dot (sG.isNodeAt k hk) hi.symm
    exact ⟨j, hj, k, hk, hi.symm, hj'⟩
  choose e he k hk hF' hG' using h₁
  refine ⟨Equiv.ofBijective e ⟨fun i i' h => ?_, fun j => ?_⟩, he, fun i =>
    ⟨k i, hk i, hF' i, hG' i⟩⟩
  · have h₂ : k i = k i' := sG.eq_of_eq (hk i) (hk i') (by rw [← hG', ← hG', h])
    exact ((sF.isNodeAt _ (hk i')).exists_dot (sG.isNodeAt _ (hk i')) (hF' i')).2 i
      (by rw [hF', h₂])
  · obtain ⟨l, hl, hj⟩ := sG.exists_eq_dot hG j
    obtain ⟨⟨i, -, hi⟩, h₂⟩ := (sG.isNodeAt l hl).exists_dot (sF.isNodeAt l hl) hj.symm
    exact ⟨i, h₂ _ (by rw [hG', sF.eq_of_eq (hk i) hl (by rw [← hF', hi])])⟩

/-- A left-directed foam stays so when its dots are renumbered. -/
theorem IsLeftDirected.comp_equiv (hG : G.IsLeftDirected κ' N) {e : ι ≃ ι'}
    (he : ∀ i, κ' (e i) = κ i) : IsLeftDirected κ ⟨G.gap, G.dot ∘ e⟩ N where
  smooth := hG.smooth
  outer := hG.outer
  side := hG.side
  ends t ht := (hG.ends t ht).imp fun _ h =>
    ⟨h.exists_zip, h.dx_ne_zero, fun i => h.dot_notMem (e i)⟩
  seam := hG.seam
  vertex := hG.vertex
  corner := hG.corner
  dot i b a j h := hG.dot (e i) b a j ((he i).trans h)

/-! ### Foams with the same word -/

/-- A closed set in the strip `|re| < 1` stays away from the sides over a bounded range of
heights. -/
theorem eventually_abs_re_lt {S : Set ℂ} (hS : IsClosed S) (h : ∀ v ∈ S, |v.re| < 1) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ v ∈ S, |v.im| ≤ 1 → |v.re| < r := by
  have hK : IsCompact (S ∩ Icc (-1) 1 ×ℂ Icc (-1) 1) :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_left hS
  obtain ⟨m, hm, hmS⟩ : ∃ m < (1 : ℝ), ∀ v ∈ S ∩ Icc (-1) 1 ×ℂ Icc (-1) 1, |v.re| ≤ m := by
    rcases (S ∩ Icc (-1) 1 ×ℂ Icc (-1) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    · obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.abs.continuousOn
      exact ⟨|v.re|, h v hv.1, fun q hq => hmax hq⟩
  filter_upwards [Ioo_mem_nhdsLT hm] with r hr v hv hv'
  exact (hmS v ⟨hv, abs_le.1 (h v hv).le, abs_le.1 hv'⟩).trans_lt hr.1

/-- Two left-directed foams that are read as the same word and agree near the boundary of the square
are carried to each other by a motion of the plane. -/
theorem IsLeftDirected.exists_isPlaneMotion (hF : F.IsLeftDirected κ N)
    (hG : G.IsLeftDirected κ' N) (h : F.Reads κ (-1) x D 1 y) (h' : G.Reads κ' (-1) x D 1 y)
    (hr : r < 1) (hout : ∀ k (v : ℂ), r ≤ |v.re| ∨ r ≤ |v.im| → G.gap k v = F.gap k v) :
    ∃ e : ι ≃ ι', (∀ i, κ' (e i) = κ i) ∧ ∃ φ, IsPlaneMotion φ ∧
      (∀ k v, (F.comp φ).gap k v = 0 ↔ G.gap k v = 0) ∧ (F.comp φ).dot = G.dot ∘ e := by
  obtain ⟨z, a, b, sF⟩ := hF.exists_isScan h
  obtain ⟨w, a', b', sG⟩ := hG.exists_isScan h'
  obtain ⟨e, he, hen⟩ := sF.exists_equiv hF hG sG
  refine ⟨e, he, ?_⟩
  -- a smaller square that contains everything
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρr, hρF, hρG, hρz, hρw⟩ : ∃ ρ : ℝ, ρ ∈ Ioo (0 : ℝ) 1 ∧ r < ρ ∧
      (∀ v ∈ F.trace, |v.im| ≤ 1 → |v.re| < ρ) ∧ (∀ v ∈ G.trace, |v.im| ≤ 1 → |v.re| < ρ) ∧
      (∀ k < D.length, |(z k).im| < ρ) ∧ ∀ k < D.length, |(w k).im| < ρ := by
    have hlt : ∀ {c : ℝ}, c < 1 → ∀ᶠ ρ in 𝓝[<] (1 : ℝ), c < ρ := fun h =>
      nhdsWithin_le_nhds (lt_mem_nhds h)
    have h₀ : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    exact (h₀.and ((hlt hr).and ((eventually_abs_re_lt sF.isScanned.isClosed fun v hv =>
      hF.abs_re_lt hv).and ((eventually_abs_re_lt sG.isScanned.isClosed fun v hv =>
      hG.abs_re_lt hv).and
      (((eventually_all_finite (finite_lt_nat D.length)).2 fun k hk => hlt (sF.abs_im_lt k hk)).and
      ((eventually_all_finite (finite_lt_nat D.length)).2 fun k hk =>
      hlt (sG.abs_im_lt k hk))))))).exists
  -- the heights
  obtain ⟨τ, hτ, hτd, hτρ, hτe⟩ := exists_increasing_heights hρ0 sG.isScanned.im_lt
    sF.isScanned.im_lt hρw hρz
  have hτ' : StrictMono τ := strictMono_of_deriv_pos hτd
  have hτw : ∀ k < D.length, τ (w k).im = (z k).im := fun k hk => by
    rw [(hτe k hk).self_of_nhds]
    ring
  have hτ1 : ∀ t, |t| ≤ 1 → |τ t| ≤ 1 := fun t ht => by
    have h₁ := hτ'.monotone (abs_le.1 ht).1
    have h₂ := hτ'.monotone (abs_le.1 ht).2
    rw [hτρ (-1) (by simpa using hρ1.le)] at h₁
    rw [hτρ 1 (by simpa using hρ1.le)] at h₂
    exact abs_le.2 ⟨h₁, h₂⟩
  -- the slide
  have hdot : ∀ {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {z : ℕ → ℂ} {a b : ℕ → ℕ},
      F.IsLeftDirected κ N →
      F.IsScan κ x D z a b → (∀ k < D.length, |(z k).im| < ρ) → ∀ v : ℂ, ρ ≤ |v.im| →
      (v ∈ F.trace ↔ ∃ k, F.gap k v = 0) := fun hF sF hz v hv => or_iff_left fun ⟨i, hi⟩ => by
    obtain ⟨k, hk, hk'⟩ := sF.exists_eq_dot hF i
    exact (hz k hk).not_ge (by rwa [hk', hi])
  obtain ⟨s, hρs, hs1⟩ := exists_between hρ1
  obtain ⟨p, hp, hm, hpim⟩ := sF.exists_isSlide sG hτ' hτw hF hG hτ hτe hρ0 hτ1 hρF hρG
    (fun v hv => by
      rw [hτρ _ hv, hdot hG sG hρw v hv, hdot hF sF hρz v hv]
      exact exists_congr fun k => by rw [hout k v (.inr (hρr.le.trans hv))]) hρs hs1.le
  obtain ⟨φ, hφd, hφ⟩ := hp.exists_isOrientedDiffeo
  -- the change of the heights, which is faded out on the sides
  let c : ContDiffBump (0 : ℝ) := ⟨ρ, s, hρ0, hρs⟩
  have hc0 : ∀ t, s ≤ |t| → c t = 0 := fun t ht =>
    c.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs])
  obtain ⟨ψ, hψd, hψ⟩ := exists_isOrientedDiffeo_im (isIncrDiffeo_of_eq hτ hτd (s := -ρ) (t := ρ)
    (fun t ht => hτρ t (le_abs'.2 (.inl ht))) fun t ht => hτρ t (le_abs'.2 (.inr ht)))
    c.contDiff (fun _ => c.nonneg) fun _ => c.le_one
  have hψφ : ∀ v : ℂ, |p v| ≤ ρ → ψ (φ v) = ⟨p v, τ v.im⟩ := fun v hv => by
    rw [hψ, hφ, c.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])]
    simp
  have hfix : ∀ v : ℂ, s ≤ |v.re| ∨ s ≤ |v.im| → ψ (φ v) = v := fun v hv => by
    have h₁ : φ v = v := by
      rw [hφ, show p v = v.re from hv.elim (fun h => hp.eq_re v (hρs.le.trans h)) (hpim v)]
    rw [h₁, hψ]
    refine Complex.ext rfl ?_
    rcases hv with h | h
    · simp [hc0 _ h]
    · simp only [hτρ _ (hρs.le.trans h)]
      ring
  have hφ' : PlaneDiffeo.IsOrientedDiffeo φ := ⟨hφd.1, hφd.2.1, hφd.2.2⟩
  refine ⟨φ.trans ψ, ⟨hφ'.trans ⟨hψd.1, hψd.2.1, hψd.2.2⟩, s, hs1, hfix⟩, fun k v => ?_,
    funext fun i => ?_⟩
  · change F.gap k (ψ (φ v)) = 0 ↔ _
    rcases le_total 1 |v.im| with hv | hv
    · rw [hfix v (.inr (hs1.le.trans hv)), hout k v (.inr (hr.le.trans hv))]
    rw [sF.gap_eq_zero_iff sG hτ' hτw hp hm hτ1 hv]
    by_cases h₁ : |p v| ≤ ρ
    · rw [hψφ v h₁]
    refine iff_of_false (fun h₂ => h₁ ?_) fun h₂ => h₁ (hρF _ (.inl ⟨k, h₂⟩) (hτ1 _ hv)).le
    have h₃ := hρF _ (.inl ⟨k, h₂⟩)
    rw [hψ, hφ] at h₃
    refine (h₃ ?_).le
    have h₄ := c.nonneg (x := p v)
    have h₅ := c.le_one (x := p v)
    have h₆ := abs_le.1 hv
    have h₇ := abs_le.1 (hτ1 _ hv)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨k, hk, hi, hi'⟩ := hen i
    have h₁ := sF.apply_node sG hτ' hτw hp hm hk
    have h₂ : p (w k) = (z k).re := congrArg Complex.re h₁
    change φ.symm (ψ.symm (F.dot i)) = G.dot (e i)
    rw [φ.symm_apply_eq, ψ.symm_apply_eq, hi, hi', hψφ _ (by
      rw [h₂]
      exact (hρF _ (sF.isScanned.mem k hk) (sF.abs_im_lt k hk).le).le), h₁]

/-- **A word determines its foam up to isotopy.** Two left-directed foams that are read as the same
word and agree near the boundary of the square are isotopic, up to the numbers of the dots. -/
theorem IsLeftDirected.exists_isIsotopy (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
    (h : F.Reads κ (-1) x D 1 y) (h' : G.Reads κ' (-1) x D 1 y) (hr : r < 1)
    (hout : ∀ k (v : ℂ), r ≤ |v.re| ∨ r ≤ |v.im| → G.gap k v = F.gap k v) :
    ∃ e : ι ≃ ι', (∀ i, κ' (e i) = κ i) ∧
      ∃ H, IsIsotopy κ N H ∧ H 0 = F ∧ H 1 = ⟨G.gap, G.dot ∘ e⟩ := by
  obtain ⟨e, he, φ, hφ, hgap, hdot⟩ := hF.exists_isPlaneMotion hG h h' hr hout
  obtain ⟨H, hH, hH0, hH1⟩ := hφ.exists_isIsotopy hF
  obtain ⟨K, hK, hK0, hK1⟩ := (hF.comp hφ).exists_isIsotopy_of_gap_eq_zero_iff
    (hG.comp_equiv he) hgap hdot fun k v hv => by
      obtain ⟨s, hs, hfix⟩ := hφ.exists_fixed
      change F.gap k (φ v) = G.gap k v
      rw [hfix v (hv.imp hs.le.trans hs.le.trans), hout k v (hv.imp hr.le.trans hr.le.trans)]
  obtain ⟨L, hL, hL0, hL1⟩ := hH.exists_trans hK (hH1.trans hK0.symm)
  exact ⟨e, he, L, hL, hL0.trans hH0, hL1.trans hK1⟩

end FoamCat.SpaceFoam
