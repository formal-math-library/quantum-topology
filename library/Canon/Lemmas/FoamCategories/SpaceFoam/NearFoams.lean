/-
Foams near a given foam are joined by local moves.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Blending

/-!
# Foams near a given foam

Two foams in general position which are near a third one are joined by local moves. First the dots
are moved one after the other, then the seams, in one small box after the other, and then the dots
again.

## Main definitions

* `FoamCat.SpaceFoam.Joined`: foams joined by local moves through foams in general position.

## Main results

* `FoamCat.SpaceFoam.IsLeftDirected.exists_joined`: foams near a given foam are joined.
-/

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {F H : SpaceFoam ι}

/-- The foams are joined by local moves through foams in general position. -/
def Joined (κ : ι → ℕ × ℕ × ℕ) (N : ℕ) : SpaceFoam ι → SpaceFoam ι → Prop :=
  Relation.EqvGen fun F F' => (F.IsLeftDirected κ N ∧ F.IsGeneric) ∧
    (F'.IsLeftDirected κ N ∧ F'.IsGeneric) ∧ IsLocalMove κ F F'

/-! ### Dots near given dots -/

/-- A function near a positive one is positive nearby. -/
theorem eventually_forall_pos {f : ℂ → ℝ} (hf : Continuous f) {p : ℂ} (hp : 0 < f p) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x y, dist x p < η → dist y (f x) < η → 0 < y := by
  have h1 := eventually_forall_mem_of_isCompact (B := {p}) isCompact_singleton continuous_id
    (isOpen_lt continuous_const hf : IsOpen {x | f p / 2 < f x}) fun z hz => by
      rw [mem_singleton_iff.1 hz]
      exact half_lt_self hp
  filter_upwards [h1, Ioo_mem_nhdsGT (half_pos hp)] with η h1 h2 x y hx hy
  have h3 : f p / 2 < f x := h1 p rfl x hx
  have h4 := abs_lt.1 (Real.dist_eq y (f x) ▸ hy)
  linarith [h2.2, h4.1]

/-- In foams near a given one the dots stay on their facets. -/
theorem IsLeftDirected.eventually_dot [Finite ι] (hF : F.IsLeftDirected κ N) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ H : SpaceFoam ι, (∀ k, k = 0 ∨ N ≤ k → ∀ z, H.gap k z = 1) →
      IsNear η F H → ∀ i b a j, κ i = (b, a, j) → j < a ∧ b + a ≤ N ∧ |(H.dot i).re| < 1 ∧
        |(H.dot i).im| < 1 ∧ 0 < H.gap b (H.dot i) ∧ 0 < H.gap (b + a) (H.dot i) ∧
          ∀ k, b < k → k < b + a → H.gap k (H.dot i) < 0 := by
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, ∀ k ∈ Finset.range N, 0 < F.gap k (F.dot i) →
      ∀ x y, dist x (F.dot i) < η → dist y (F.gap k x) < η → 0 < y :=
    eventually_all.2 fun i => (Finset.range N).eventually_all.2 fun k _ =>
      eventually_imp_distrib_left.2 fun h => eventually_forall_pos (hF.smooth k).continuous h
  have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, ∀ k ∈ Finset.range N, 0 < -F.gap k (F.dot i) →
      ∀ x y, dist x (F.dot i) < η → dist y (-F.gap k x) < η → 0 < y :=
    eventually_all.2 fun i => (Finset.range N).eventually_all.2 fun k _ =>
      eventually_imp_distrib_left.2 fun h => eventually_forall_pos (hF.smooth k).continuous.neg h
  have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, ∀ x, dist x (F.dot i) < η → |x.re| < 1 ∧ |x.im| < 1 :=
    eventually_all.2 fun i => (eventually_forall_mem_of_isCompact (B := {F.dot i})
      isCompact_singleton continuous_id (isOpen_square 1) fun z hz => by
        obtain ⟨-, -, h1, h2, -⟩ := hF.dot i (κ i).1 (κ i).2.1 (κ i).2.2 rfl
        rw [mem_singleton_iff.1 hz]
        exact ⟨h1, h2⟩).mono fun η h x hx => h _ rfl x hx
  filter_upwards [h1, h2, h3] with η h1 h2 h3 H hH hn i b a j hi
  obtain ⟨h4, h5, -, -, h6, h7, h8⟩ := hF.dot i b a j hi
  have hpos : ∀ k, 0 < F.gap k (F.dot i) → 0 < H.gap k (H.dot i) := fun k hk => by
    by_cases hkN : k < N
    · exact h1 i k (Finset.mem_range.2 hkN) hk _ _ (hn.dot i) (hn.gap k _).1
    · rw [hH k (.inr (not_lt.1 hkN))]
      exact one_pos
  refine ⟨h4, h5, (h3 i _ (hn.dot i)).1, (h3 i _ (hn.dot i)).2, hpos b h6, hpos _ h7,
    fun k hk hk' => neg_pos.1 (h2 i k (Finset.mem_range.2 (by omega)) (neg_pos.2 (h8 k hk hk')) _ _
      (hn.dot i) ?_)⟩
  rw [dist_neg_neg]
  exact (hn.gap k _).1

/-- A foam in general position is left-directed if it agrees with a left-directed one outside a
square and its dots sit on their facets. -/
theorem IsLeftDirected.of_isGenericAt (hF : F.IsLeftDirected κ N) (hs : ∀ k, ContDiff ℝ ∞ (H.gap k))
    (ho : ∀ k, k = 0 ∨ N ≤ k → ∀ z, H.gap k z = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (heq : ∀ k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → H.gap k z = F.gap k z)
    (hg : ∀ z, IsGenericAt H.gap z) (hdot : ∀ i b a j, κ i = (b, a, j) → j < a ∧ b + a ≤ N ∧
      |(H.dot i).re| < 1 ∧ |(H.dot i).im| < 1 ∧ 0 < H.gap b (H.dot i) ∧
        0 < H.gap (b + a) (H.dot i) ∧ ∀ k, b < k → k < b + a → H.gap k (H.dot i) < 0) :
    H.IsLeftDirected κ N where
  smooth := hs
  outer := ho
  side k z hz := by
    rw [heq k z (.inl (hr1.trans hz))]
    exact hF.side k z hz
  ends t ht := by
    obtain ⟨w, ⟨xs, h1, h2, h3⟩, h4, -⟩ := hF.ends t ht
    have h5 : ∀ x : ℝ, r ≤ |(⟨x, t⟩ : ℂ).re| ∨ r ≤ |(⟨x, t⟩ : ℂ).im| := fun x => .inr (hr1.trans ht)
    refine ⟨w, ⟨xs, h1, h2, fun x k => by rw [heq k _ (h5 x)]; exact h3 x k⟩, fun x hx k hk => ?_,
      fun i hi => ?_⟩
    · have h6 := fderiv_eq_zero_of_square ((hs k).sub (hF.smooth k)) hr
        (fun w hw => sub_eq_zero.2 (heq k w hw)) (h5 x)
      rw [fderiv_fun_sub ((hs k).differentiable (by simp) _)
        ((hF.smooth k).differentiable (by simp) _)] at h6
      rw [dx, sub_eq_zero.1 h6]
      exact h4 x hx k (by rwa [← heq k _ (h5 x)])
    · obtain ⟨-, -, -, h6, -⟩ := hdot i (κ i).1 (κ i).2.1 (κ i).2.2 rfl
      exact absurd (hi ▸ h6) ht.not_gt
  seam k z := (hg z).seam k
  vertex k l z hkl hk hl := .inr ((hg z).vertex k l hkl hk hl)
  corner k l m z hkl hlm hk hl hm := absurd hm ((hg z).corner k l m hkl hlm hk hl)
  dot := hdot

/-! ### Choice of dots -/

/-- Different points of a dense set near given points, outside a finite set. -/
theorem exists_injective_near [Finite ι] {D E : Set ℂ} (hD : Dense D) (hE : E.Finite) (d : ι → ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ι → ℂ, f.Injective ∧ ∀ i, f i ∈ D ∧ f i ∉ E ∧ dist (f i) (d i) < δ := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ f : ι → ℂ, InjOn f s ∧
      ∀ i ∈ s, f i ∈ D ∧ f i ∉ E ∧ dist (f i) (d i) < δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨d, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨f, hf, h⟩ := ih
      have hfin : (E ∪ f '' s).Finite := hE.union (s.finite_toSet.image f)
      have hne : (ball (d i) δ \ (E ∪ f '' s)).Nonempty :=
        ((infinite_of_mem_nhds (d i) (ball_mem_nhds _ hδ)).sdiff hfin).nonempty
      obtain ⟨z, hz, hzD⟩ := hD.inter_open_nonempty _ (isOpen_ball.sdiff hfin.isClosed) hne
      refine ⟨Function.update f i z, ?_, fun j hj => ?_⟩
      · have hne : ∀ j ∈ s, Function.update f i z j = f j := fun j hj =>
          Function.update_of_ne (ne_of_mem_of_not_mem hj hi) z f
        rw [Finset.coe_insert, injOn_insert (by simpa using hi)]
        refine ⟨hf.congr fun j hj => (hne j hj).symm, ?_⟩
        rw [Function.update_self]
        rintro ⟨j, hj, h⟩
        exact hz.2 (.inr ⟨j, hj, (hne j hj).symm.trans h⟩)
      · rcases eq_or_ne j i with rfl | hji
        · rw [Function.update_self]
          exact ⟨hzD, fun h => hz.2 (.inl h), hz.1⟩
        · rw [Function.update_of_ne hji]
          exact h j (Finset.mem_of_mem_insert_of_ne hj hji)
  obtain ⟨f, hf, h⟩ := key Finset.univ
  exact ⟨f, by simpa using hf, fun i => h i (Finset.mem_univ i)⟩

/-- The seams in general position are nowhere dense. -/
theorem dense_ne_zero {f : ℂ → ℝ} (h : ∀ z, f z = 0 → fderiv ℝ f z ≠ 0) : Dense {z | f z ≠ 0} := by
  rw [← compl_ofPred, ← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro z hz
  have h1 : f =ᶠ[𝓝 z] fun _ => 0 := mem_interior_iff_mem_nhds.1 hz
  exact h z h1.self_of_nhds (by rw [h1.fderiv_eq, fderiv_fun_const]; rfl)

/-! ### Moving the dots -/

/-- The dots of a foam may be moved near given places. -/
theorem joined_dot [Finite ι] {g : ℕ → ℂ → ℝ} {e f : ι → ℂ}
    (hgood : ∀ d : ι → ℂ, (∀ i, d i = e i ∨ d i = f i) → d.Injective →
      IsLeftDirected κ ⟨g, d⟩ N ∧ IsGeneric ⟨g, d⟩)
    (hmove : ∀ (i : ι) (d d' : ι → ℂ), (∀ j, d j = e j ∨ d j = f j) →
      (∀ j, d' j = e j ∨ d' j = f j) → (∀ j, j ≠ i → d' j = d j) → IsLocalMove κ ⟨g, d⟩ ⟨g, d'⟩)
    (he : e.Injective) (hf : f.Injective) (hef : ∀ i j, f i ≠ e j) :
    Joined κ N ⟨g, e⟩ ⟨g, f⟩ := by
  classical
  have := Fintype.ofFinite ι
  have hor : ∀ (s : Finset ι) i, s.piecewise f e i = e i ∨ s.piecewise f e i = f i := fun s i => by
    by_cases hi : i ∈ s
    · exact .inr (s.piecewise_eq_of_mem f e hi)
    · exact .inl (s.piecewise_eq_of_notMem f e hi)
  have hinj : ∀ s : Finset ι, (s.piecewise f e).Injective := fun s i j hij => by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp only [Finset.piecewise, hi, hj, if_true,
      if_false] at hij
    exacts [hf hij, absurd hij (hef i j), absurd hij.symm (hef j i), he hij]
  have key : ∀ s : Finset ι, Joined κ N ⟨g, e⟩ ⟨g, s.piecewise f e⟩ := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]; exact .refl _
    | insert i s hi ih =>
      refine ih.trans _ _ _ (.rel _ _ ⟨hgood _ (hor s) (hinj s), hgood _ (hor _) (hinj _),
        hmove i _ _ (hor s) (hor _) fun j hj => ?_⟩)
      rw [Finset.piecewise_insert, Function.update_of_ne hj]
  simpa using key Finset.univ

/-! ### Foams near a given foam -/

/-- All seams of a generic left-directed foam are in general position. -/
theorem IsLeftDirected.isGenericAt (hF : F.IsLeftDirected κ N) (h : F.IsGeneric) (z : ℂ) :
    IsGenericAt F.gap z :=
  ⟨fun k => hF.seam k z, fun k l => h.vertex k l z, fun k l m => h.corner k l m z⟩

/-- **Foams near a given foam are joined** by local moves, if they agree with it outside a
square. -/
theorem IsLeftDirected.exists_joined [Finite ι] (hF : F.IsLeftDirected κ N) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) : ∃ η > 0, ∀ H H' : SpaceFoam ι, H.IsLeftDirected κ N → H.IsGeneric →
      (∀ k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → H.gap k z = F.gap k z) → IsNear η F H →
      H'.IsLeftDirected κ N → H'.IsGeneric →
      (∀ k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → H'.gap k z = F.gap k z) → IsNear η F H' →
      Joined κ N H H' := by
  -- small discs
  have hloc : ∀ p : ℂ, ∃ ρ > 0, ∃ η > 0, |p.re| < 1 ∧ |p.im| < 1 → ∀ H H' : SpaceFoam ι,
      (∀ k, k = 0 ∨ N ≤ k → ∀ z, H.gap k z = 1) → (∀ k, k = 0 ∨ N ≤ k → ∀ z, H'.gap k z = 1) →
      IsNear η F H → IsNear η F H' → (∀ k, ∀ z ∉ closedBall p ρ, H'.gap k z = H.gap k z) →
      (∀ i, H'.dot i = H.dot i ∨ H.dot i ∈ closedBall p ρ ∧ H'.dot i ∈ closedBall p ρ) →
      IsLocalMove κ H H' := fun p => by
    by_cases hp : |p.re| < 1 ∧ |p.im| < 1
    · obtain ⟨ρ, hρ, η, hη, h⟩ := hF.exists_isLocalMove hp
      exact ⟨ρ, hρ, η, hη, fun _ => h⟩
    · exact ⟨1, one_pos, 1, one_pos, fun h => absurd h hp⟩
  choose ρ hρ η hη hmove using hloc
  let b : ∀ p : ℂ, ContDiffBump p := fun p => ⟨ρ p / 2, ρ p, half_pos (hρ p), half_lt_self (hρ p)⟩
  obtain ⟨t, htK, ht⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc (-r) r ×ℂ Icc (-r) r)).elim_nhds_subcover (fun p => closedBall p (ρ p / 2))
      fun p _ => closedBall_mem_nhds p (half_pos (hρ p))
  have ht1 : ∀ p ∈ t, |p.re| < 1 ∧ |p.im| < 1 := fun p hp =>
    ⟨(abs_le.2 (htK p hp).1).trans_lt hr1, (abs_le.2 (htK p hp).2).trans_lt hr1⟩
  obtain ⟨θ, hθ0, hθ, hθ1⟩ := (isOpen_square r).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨B, hB⟩ := exists_bound_cutoff hθ b t
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ∅ (Finset.empty_subset t) 0).1
  -- the distance
  have hlt : ∀ {y : ℝ}, 0 < y → ∀ᶠ x in 𝓝[>] 0, x < y := fun hy =>
    Filter.mem_of_superset (Ioo_mem_nhdsGT hy) fun x hx => hx.2
  obtain ⟨η₀, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hη₀⟩⟩ := (((((t.eventually_all.2 fun p _ => hlt (hη p)).and
    (eventually_all.2 fun i => hlt (hη (F.dot i)))).and (eventually_all.2 fun i =>
      hlt (hρ (F.dot i)))).and hF.eventually_dot).and self_mem_nhdsWithin).exists
  replace hη₀ : 0 < η₀ := hη₀
  have hB1 : 0 < 1 + 3 * B := by linarith
  set δ := η₀ / (1 + 3 * B) with hδ'
  have hδ : 0 < δ := div_pos hη₀ hB1
  have hδη : δ ≤ η₀ := div_le_self hη₀.le (by linarith)
  refine ⟨δ, hδ, fun H H' hH hHg hHe hHn hH' hHg' hHe' hHn' => ?_⟩
  -- the shift
  have hcut := contDiff_cutoff b
  have hae : ∀ᵐ c : Fin N → ℝ, ∀ u ∈ t.powerset, ∀ z,
      IsGenericAt (blend c θ (cutoff b u) H.gap H'.gap) z :=
    t.powerset.eventually_all.2 fun u _ => ae_isGenericAt_blend hθ (hcut u) hH.smooth hH'.smooth
      (cutoff_mem b u) (fun z => (hθ1 (mem_range_self z)).1) hr (fun z hz => ?_) hH.outer hH'.outer
      (fun k z hz => (hHe' k z hz).trans (hHe k z hz).symm) (hH.isGenericAt hHg)
      (hH'.isGenericAt hHg')
  swap
  · have h5 : z ∉ Function.support θ := fun h => h hz
    rw [hθ0] at h5
    by_contra! h6
    exact h5 h6
  obtain ⟨c, hc, hcδ⟩ := (Measure.dense_of_ae hae).exists_dist_lt 0 hδ
  rw [dist_zero_left] at hcδ
  set g : Finset ℂ → ℕ → ℂ → ℝ := fun u => blend c θ (cutoff b u) H.gap H'.gap with hg
  have hgen : ∀ u ⊆ t, ∀ z, IsGenericAt (g u) z := fun u hu => hc u (Finset.mem_powerset.2 hu)
  have hθz : ∀ z : ℂ, r ≤ |z.re| ∨ r ≤ |z.im| → θ z = 0 := fun z hz => by
    by_contra h
    have h5 : z ∈ Function.support θ := h
    rw [hθ0] at h5
    exact hz.elim h5.1.not_ge h5.2.not_ge
  have hgs : ∀ u k, ContDiff ℝ ∞ (g u k) := fun u k =>
    ((hH.smooth k).add ((hcut u).mul ((hH'.smooth k).sub (hH.smooth k)))).sub
      (contDiff_const.mul (hθ.mul ((hcut u).mul (contDiff_const.sub (hcut u)))))
  have hgo : ∀ u k, k = 0 ∨ N ≤ k → ∀ z, g u k z = 1 := fun u k hk z => by
    rw [hg]
    simp only [blend, shift]
    rw [coeff, dif_neg (by omega), hH.outer k hk, hH'.outer k hk]
    ring
  have hge : ∀ u k (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → g u k z = F.gap k z := fun u k z hz => by
    rw [hg]
    simp only [blend, shift]
    rw [hθz z hz, hHe k z hz, hHe' k z hz]
    ring
  have hg0 : g ∅ = H.gap := funext fun k => funext fun z => by
    rw [hg]
    simp only [blend, shift, cutoff_empty]
    ring
  have hgt : g t = H'.gap := funext fun k => funext fun z => by
    by_cases hz : r ≤ |z.re| ∨ r ≤ |z.im|
    · rw [hge t k z hz, hHe' k z hz]
    · push Not at hz
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht (⟨abs_le.1 hz.1.le, abs_le.1 hz.2.le⟩ :
        z ∈ Icc (-r) r ×ℂ Icc (-r) r))
      rw [hg]
      simp only [blend, shift, cutoff_eq_one (b := b) hp hzp]
      ring
  have hclose : ∀ u ⊆ t, IsClose η₀ F.gap (g u) := fun u hu => by
    have h := isClose_blend hθ (hcut u) hH.smooth hH'.smooth (cutoff_mem b u) (hB u hu) hcδ hHn.gap
      hHn'.gap
    rwa [hδ', mul_div_cancel₀ _ hB1.ne'] at h
  have hgood : ∀ u ⊆ t, ∀ d : ι → ℂ, (∀ i, dist (d i) (F.dot i) < η₀) → (∀ i k, g u k (d i) ≠ 0) →
      d.Injective → IsLeftDirected κ ⟨g u, d⟩ N ∧ IsGeneric ⟨g u, d⟩ := fun u hu d hd hd' hinj =>
    ⟨hF.of_isGenericAt (hgs u) (hgo u) hr hr1.le (hge u) (hgen u hu) (h4 ⟨g u, d⟩ (hgo u)
      ⟨hclose u hu, hd⟩), fun k l z => (hgen u hu z).vertex k l,
        fun k l m z => (hgen u hu z).corner k l m, hd', hinj⟩
  -- the dots in between
  have hdense : Dense {z | ∀ u ⊆ t, ∀ k, g u k z ≠ 0} :=
    (dense_iInter_of_isOpen (fun q : {u // u ∈ t.powerset} × ℕ =>
      isOpen_ne_fun (hgs q.1 q.2).continuous continuous_const) fun q => dense_ne_zero fun z =>
        (hgen q.1 (Finset.mem_powerset.1 q.1.2) z).seam q.2).mono fun z hz u hu k =>
          mem_iInter.1 hz ⟨⟨u, Finset.mem_powerset.2 hu⟩, k⟩
  obtain ⟨f, hf, hfD⟩ := exists_injective_near hdense ((finite_range H.dot).union
    (finite_range H'.dot)) F.dot hη₀
  have hdots : ∀ K : SpaceFoam ι, K.IsGeneric → IsNear δ F K →
      range K.dot ⊆ range H.dot ∪ range H'.dot → ∀ u ⊆ t, g u = K.gap →
        Joined κ N K ⟨g u, f⟩ := fun K hK hKn hKr u hu huK => by
    have hd : ∀ d : ι → ℂ, (∀ i, d i = K.dot i ∨ d i = f i) → ∀ i, dist (d i) (F.dot i) < η₀ :=
      fun d hd i => (hd i).elim (fun h => h ▸ (hKn.dot i).trans_le hδη) fun h => h ▸ (hfD i).2.2
    have h : Joined κ N ⟨g u, K.dot⟩ ⟨g u, f⟩ := by
      refine joined_dot (fun d hd' hinj => hgood u hu d (hd d hd') (fun i k => ?_) hinj)
        (fun i d d' hd₁ hd₂ hdd => ?_) hK.dot_injective hf
          fun i j h => (hfD i).2.1 (h ▸ hKr (mem_range_self j))
      · rcases hd' i with h | h
        · rw [h, huK]
          exact hK.gap_dot i k
        · rw [h]
          exact (hfD i).1 u hu k
      · obtain ⟨-, -, h5, h6, -⟩ := hF.dot i (κ i).1 (κ i).2.1 (κ i).2.2 rfl
        refine hmove (F.dot i) ⟨h5, h6⟩ _ _ (hgo u) (hgo u) ⟨(hclose u hu).mono (h2 i).le,
          fun j => (hd d hd₁ j).trans (h2 i)⟩ ⟨(hclose u hu).mono (h2 i).le,
            fun j => (hd d' hd₂ j).trans (h2 i)⟩ (fun _ _ _ => rfl) fun j => ?_
        by_cases hj : j = i
        · subst hj
          exact .inr ⟨((hd d hd₁ j).trans (h3 j)).le, ((hd d' hd₂ j).trans (h3 j)).le⟩
        · exact .inl (hdd j hj)
    rwa [huK] at h ⊢
  -- the seams
  have hchain : ∀ u ⊆ t, Joined κ N ⟨g ∅, f⟩ ⟨g u, f⟩ := by
    intro u
    induction u using Finset.induction_on with
    | empty => exact fun _ => .refl _
    | insert p u hp ih =>
      intro hu
      have hu' : u ⊆ t := (Finset.subset_insert p u).trans hu
      have hpt : p ∈ t := hu (Finset.mem_insert_self p u)
      refine (ih hu').trans _ _ _ (.rel _ _ ⟨hgood u hu' f (fun i => (hfD i).2.2)
        (fun i k => (hfD i).1 u hu' k) hf, hgood _ hu f (fun i => (hfD i).2.2)
          (fun i k => (hfD i).1 _ hu k) hf, hmove p (ht1 p hpt) _ _ (hgo _) (hgo _)
            ⟨(hclose u hu').mono (h1 p hpt).le, fun i => (hfD i).2.2.trans (h1 p hpt)⟩
              ⟨(hclose _ hu).mono (h1 p hpt).le, fun i => (hfD i).2.2.trans (h1 p hpt)⟩
                (fun k z hz => ?_) fun i => .inl rfl⟩)
      simp only [hg, blend, shift, cutoff_insert (b := b) hp hz]
  exact ((hdots H hHg hHn subset_union_left ∅ (Finset.empty_subset t) hg0).trans _ _ _
    (hchain t subset_rfl)).trans _ _ _ (hdots H' hHg' hHn' subset_union_right t subset_rfl hgt).symm

end FoamCat.SpaceFoam
