/-
The comparison of the homologies of a linked ball in two charts.
-/
import Canon.FoamCategories.Ball.Linked
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.FloerLinks.Ball.LinkMaps

/-!
# Comparison of charts

Two charts of the boundary of a linked ball are joined by paths of charts; along a path the link
moves by an isotopy, and the map of its track compares the two homologies.  If that map does not
depend on the path, the comparisons are the identity at one chart and compose.

## Main definitions and results

* `FloerLinks.Ball.HasChartPaths`: charts are joined by paths, and along a path the link moves
  by an isotopy with a track.
* `FloerLinks.Ball.IsPathIndependent N k`: the map does not depend on the path.
* `FloerLinks.Ball.IsComparison c c' g`: `g` is the map of some path.
* `FloerLinks.Ball.exists_unique_isComparison`, `FloerLinks.Ball.isComparison_refl`,
  `FloerLinks.Ball.IsComparison.trans`, `FloerLinks.Ball.comparison`: their properties.
-/

open FoamCat Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Any two charts are joined by a path, along every path the link moves by an isotopy, and such
an isotopy has a track. -/
def HasChartPaths : Prop :=
  ∀ (X : BallLink) (c c' : LinkChart X),
    (∃ q χ, BallLink.IsChartPath c c' q χ) ∧
    ∀ q χ, BallLink.IsChartPath c c' q χ →
      (∃ φ : Link.Isotopy c.link c'.link, ∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) ∧
      ∀ φ : Link.Isotopy c.link c'.link, (∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) →
        ∃ S : LinkCobordism c.link c'.link, S.IsTrackOf φ

variable (N : ℕ) (k : Type) [CommRing k]

/-- The map of the track along a path of charts depends only on its two ends. -/
def IsPathIndependent : Prop :=
  ∀ (X : BallLink) (c c' : LinkChart X) (q q' : ℝ → X.space)
    (χ χ' : ℝ → EuclideanSpace ℝ (Fin 3) → X.space) (φ φ' : Link.Isotopy c.link c'.link)
    (S S' : LinkCobordism c.link c'.link) (g : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link),
    BallLink.IsChartPath c c' q χ → BallLink.IsChartPath c c' q' χ' →
    (∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) → (∀ t, X.IsLinkInChart (χ' t) (φ'.toFun t)) →
    S.IsTrackOf φ → S'.IsTrackOf φ' → IsKhRMap N k S g → IsKhRMap N k S' g

variable {N k} {X : BallLink} {c c' c'' : LinkChart X}

/-- The map `g` is that of the track along some path of charts from `c` to `c'`. -/
def IsComparison (c c' : LinkChart X) (g : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link) : Prop :=
  ∃ (q : ℝ → X.space) (χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space)
    (φ : Link.Isotopy c.link c'.link) (S : LinkCobordism c.link c'.link),
    BallLink.IsChartPath c c' q χ ∧ (∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) ∧
      S.IsTrackOf φ ∧ IsKhRMap N k S g

/-- A comparison is the map of every track along every path. -/
theorem IsComparison.isKhRMap (hind : IsPathIndependent N k)
    {g : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link} (hg : IsComparison c c' g)
    {q : ℝ → X.space} {χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space}
    {φ : Link.Isotopy c.link c'.link} {S : LinkCobordism c.link c'.link}
    (hq : BallLink.IsChartPath c c' q χ) (hφ : ∀ t, X.IsLinkInChart (χ t) (φ.toFun t))
    (hS : S.IsTrackOf φ) : IsKhRMap N k S g := by
  obtain ⟨q', χ', φ', S', hq', hφ', hS', hg'⟩ := hg
  exact hind X c c' q' q χ' χ φ' φ S' S g hq' hq hφ' hφ hS' hS hg'

/-- There is exactly one comparison of two charts. -/
theorem exists_unique_isComparison (hM : HasLinkMaps N k) (hP : HasChartPaths)
    (hind : IsPathIndependent N k) (c c' : LinkChart X) :
    ∃! g : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link, IsComparison c c' g := by
  obtain ⟨⟨q, χ, hq⟩, hpath⟩ := hP X c c'
  obtain ⟨⟨φ, hφ⟩, htrack⟩ := hpath q χ hq
  obtain ⟨S, hS⟩ := htrack φ hφ
  obtain ⟨g, hg, huniq⟩ := hM.existsUnique S
  exact ⟨g, ⟨q, χ, φ, S, hq, hφ, hS, hg⟩, fun g' hg' => huniq g' (hg'.isKhRMap hind hq hφ hS)⟩

/-- A chart at rest is a path of charts. -/
theorem isChartPath_refl (c : LinkChart X) :
    BallLink.IsChartPath c c (fun _ => c.point) fun _ => c.toFun :=
  ⟨contMDiff_const, c.isChart'.2.2.1.comp contMDiff_snd, fun _ => c.isChart',
    ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩, ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩⟩

/-- The chart at rest compares a homology with itself by the identity. -/
theorem isComparison_refl (hM : HasLinkMaps N k) (c : LinkChart X) :
    IsComparison c c (LinearMap.id : LinkKhR N k c.link →ₗ[k] LinkKhR N k c.link) :=
  ⟨_, _, Link.Isotopy.refl c.link, LinkCobordism.cylinder c.link, isChartPath_refl c,
    fun _ => c.isLinkInChart', Lasagna.GlTwo.isTrackOf_cylinder _, hM.cylinder _⟩

/-- A link seen in a chart is the only one. -/
theorem link_eq_of_isLinkInChart {p : X.space} {ψ : EuclideanSpace ℝ (Fin 3) → X.space}
    (hψ : X.IsChart p ψ) {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    (h : X.IsLinkInChart ψ K) (h' : X.IsLinkInChart ψ K') : K = K' :=
  Link.ext fun i t => hψ.2.2.2.1 ((h.2 i t).trans (h'.2 i t).symm)

/-- The first of two paths of charts, then the second, each at double speed. -/
private theorem exists_isChartPath_concat {q q' : ℝ → X.space}
    {χ χ' : ℝ → EuclideanSpace ℝ (Fin 3) → X.space}
    (h : BallLink.IsChartPath c c' q χ) (h' : BallLink.IsChartPath c' c'' q' χ') :
    ∃ r w, BallLink.IsChartPath c c'' r w ∧
      (∀ t ≤ 1 / 2, w t = χ (2 * t)) ∧ ∀ t, 1 / 2 ≤ t → w t = χ' (2 * t - 1) := by
  obtain ⟨hq, hχ, hchart, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩⟩ := h
  obtain ⟨hq', hχ', hchart', ⟨ε₀', hε₀', h0'⟩, ⟨ε₁', hε₁', h1'⟩⟩ := h'
  have hmid : ∀ t, 1 / 2 - ε₁ / 2 < t → t < 1 / 2 + ε₀' / 2 →
      (q (2 * t) = q' (2 * t - 1) ∧ χ (2 * t) = χ' (2 * t - 1)) := fun t ht ht' => by
    obtain ⟨a, b⟩ := h1 (2 * t) (by linarith)
    obtain ⟨a', b'⟩ := h0' (2 * t - 1) (by linarith)
    exact ⟨a.trans a'.symm, b.trans b'.symm⟩
  refine ⟨fun t => if t ≤ 1 / 2 then q (2 * t) else q' (2 * t - 1),
    fun t => if t ≤ 1 / 2 then χ (2 * t) else χ' (2 * t - 1),
    ⟨?_, ?_, fun t => ?_, ⟨min (ε₀ / 2) (1 / 2), by positivity, fun t ht => ?_⟩,
      ⟨min (ε₁' / 2) (1 / 2), by positivity, fun t ht => ?_⟩⟩, fun t ht => if_pos ht,
    fun t ht => ?_⟩
  · intro t
    rcases lt_or_ge t (1 / 2) with ht | ht
    · refine ((hq.comp
        (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t).contMDiff) t).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds ht] with s hs
      exact if_pos hs.le
    · refine ((hq'.comp
        (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1).contMDiff) t).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds (show 1 / 2 - ε₁ / 2 < t by linarith)] with s hs
      by_cases hs' : s ≤ 1 / 2
      · exact (if_pos hs').trans (hmid s hs (by linarith)).1
      · exact if_neg hs'
  · rintro ⟨t, x⟩
    rcases lt_or_ge t (1 / 2) with ht | ht
    · refine ((hχ.comp (((by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)) (t, x)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.tendsto (t, x) (eventually_lt_nhds ht)] with s hs
      exact congrFun (if_pos (le_of_lt hs)) s.2
    · refine ((hχ'.comp (((by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)) (t, x)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.tendsto (t, x)
        (eventually_gt_nhds (show 1 / 2 - ε₁ / 2 < t by linarith))] with s hs
      by_cases hs' : s.1 ≤ 1 / 2
      · exact congrFun ((if_pos hs').trans (hmid s.1 hs (by linarith)).2) s.2
      · exact congrFun (if_neg hs') s.2
  · dsimp only
    split_ifs
    exacts [hchart _, hchart' _]
  · have h2 : t < ε₀ / 2 ∧ t < 1 / 2 := lt_min_iff.1 ht
    dsimp only
    rw [if_pos h2.2.le, if_pos h2.2.le]
    exact h0 _ (by linarith)
  · have h2 : 1 - t < ε₁' / 2 ∧ 1 - t < 1 / 2 := lt_min_iff.1 (by linarith)
    dsimp only
    rw [if_neg (by linarith), if_neg (by linarith)]
    exact h1' _ (by linarith)
  · rcases ht.eq_or_lt with h | h
    · exact (if_pos h.ge).trans (hmid t (by linarith) (by linarith)).2
    · exact if_neg (not_le.2 h)

/-- Comparisons compose. -/
theorem IsComparison.trans (hM : HasLinkMaps N k) (hP : HasChartPaths)
    {g : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link}
    {g' : LinkKhR N k c'.link →ₗ[k] LinkKhR N k c''.link}
    (h : IsComparison c c' g) (h' : IsComparison c' c'' g') :
    IsComparison c c'' (g'.comp g) := by
  obtain ⟨q, χ, φ, S, hq, hφ, hS, hg⟩ := h
  obtain ⟨q', χ', φ', S', hq', hφ', hS', hg'⟩ := h'
  obtain ⟨r, w, hr, hlow, hhigh⟩ := exists_isChartPath_concat hq hq'
  obtain ⟨Φ, hΦ⟩ := ((hP X c c'').2 r w hr).1
  refine ⟨r, w, Φ, S.stack S', hr, hΦ, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => ?_⟩,
    hM.stack hg hg'⟩
  have h₁ : t ≤ 1 / 2 → Φ.toFun t = φ.toFun (2 * t) := fun ht =>
    link_eq_of_isLinkInChart (hq.2.2.1 (2 * t)) (hlow t ht ▸ hΦ t) (hφ _)
  have h₂ : 1 / 2 ≤ t → Φ.toFun t = φ'.toFun (2 * t - 1) := fun ht =>
    link_eq_of_isLinkInChart (hq'.2.2.1 (2 * t - 1)) (hhigh t ht ▸ hΦ t) (hφ' _)
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ S'.carrier) ↔
    x ∈ (Φ.toFun t).carrier
  rw [hS.2, hS'.2]
  constructor
  · rintro (⟨ht, hx⟩ | ⟨ht, hx⟩)
    · rwa [h₁ ht]
    · rwa [h₂ ht]
  · intro hx
    rcases le_total t (1 / 2) with ht | ht
    · exact Or.inl ⟨ht, h₁ ht ▸ hx⟩
    · exact Or.inr ⟨ht, h₂ ht ▸ hx⟩

variable (hM : HasLinkMaps N k) (hP : HasChartPaths) (hind : IsPathIndependent N k)

/-- The comparison of the homologies of a linked ball in two charts, as an isomorphism. -/
def comparison (c c' : LinkChart X) : LinkKhR N k c.link ≃ₗ[k] LinkKhR N k c'.link :=
  LinearEquiv.ofLinearMap (exists_unique_isComparison hM hP hind c c').choose
    (exists_unique_isComparison hM hP hind c' c).choose
    ((exists_unique_isComparison hM hP hind c' c').unique
      ((exists_unique_isComparison hM hP hind c' c).choose_spec.1.trans hM hP
        (exists_unique_isComparison hM hP hind c c').choose_spec.1) (isComparison_refl hM c'))
    ((exists_unique_isComparison hM hP hind c c).unique
      ((exists_unique_isComparison hM hP hind c c').choose_spec.1.trans hM hP
        (exists_unique_isComparison hM hP hind c' c).choose_spec.1) (isComparison_refl hM c))

/-- The comparison is the map of some path. -/
theorem isComparison_comparison (c c' : LinkChart X) :
    IsComparison c c' (comparison hM hP hind c c').toLinearMap :=
  (exists_unique_isComparison hM hP hind c c').choose_spec.1

/-- Comparisons in succession are the comparison. -/
theorem comparison_trans (c c' c'' : LinkChart X) :
    (comparison hM hP hind c' c'').toLinearMap.comp (comparison hM hP hind c c').toLinearMap =
      (comparison hM hP hind c c'').toLinearMap :=
  (exists_unique_isComparison hM hP hind c c'').unique
    ((isComparison_comparison hM hP hind c c').trans hM hP
      (isComparison_comparison hM hP hind c' c''))
    (isComparison_comparison hM hP hind c c'')

/-- A comparison and the one back are inverse. -/
theorem comparison_symm (c c' : LinkChart X) :
    (comparison hM hP hind c c').symm.toLinearMap = (comparison hM hP hind c' c).toLinearMap :=
  LinearMap.ext fun _ => rfl

/-- A chart is compared with itself by the identity. -/
theorem comparison_self (c : LinkChart X) :
    (comparison hM hP hind c c).toLinearMap = LinearMap.id :=
  (exists_unique_isComparison hM hP hind c c).unique
    (isComparison_comparison hM hP hind c c) (isComparison_refl hM c)

/-- A comparison keeps both degrees. -/
theorem comparison_mem_part (c c' : LinkChart X) (p : ℤ × ℤ) (x : LinkKhR N k c.link)
    (hx : x ∈ LinkKhR.part c.link p) : comparison hM hP hind c c' x ∈ LinkKhR.part c'.link p := by
  obtain ⟨q, χ, φ, S, -, -, hS, hg⟩ := isComparison_comparison hM hP hind c c'
  exact hM.map_track_mem_part hS hg p x hx

end FloerLinks.Ball

end
