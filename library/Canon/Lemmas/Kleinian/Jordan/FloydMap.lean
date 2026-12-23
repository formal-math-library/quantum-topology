/-
Comparison of the limit points of two orbit maps of one group.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Group

/-!
# The limit map between two orbit maps

Let a group `H` with an integer-valued left-invariant distance with finite balls act on two
compact spaces, with orbit maps `f` and `g`, and suppose that distant segments look small in both:
if the images of the ends of segments tend to two different points, the segments pass at bounded
distance from `1`.  If every limit point of `f` is conical, or parabolic with a stabiliser that
has a single limit point under `g`, then sequences with one limit under `f` have one limit under
`g`, so that a continuous map carries the limit points of `f` to those of `g`.  For two
geometrically finite groups this is Floyd's map.

## Main results

* `Kleinian.Jordan.eq_of_tendsto_of_tendsto`: one limit under `f` gives one limit under `g`.
* `Kleinian.Jordan.exists_limitMap`: the continuous map.
* `Kleinian.Jordan.limitMap_apply_limitMap`: it is inverted by the map in the other direction.
-/

open Filter Topology Set

noncomputable section

namespace Kleinian.Jordan

variable {H X Y : Type*} [Group H]

/-- An integer-valued left-invariant distance with finite balls, such as a word distance. -/
structure IsWordDistance (D : H → H → ℕ) : Prop where
  /-- It is symmetric. -/
  symm : ∀ a b, D a b = D b a
  /-- The triangle inequality. -/
  triangle : ∀ a b c, D a c ≤ D a b + D b c
  /-- It is left invariant. -/
  mul_left : ∀ g a b, D (g * a) (g * b) = D a b
  /-- Balls are finite. -/
  finite_ball : ∀ N, {h | D 1 h ≤ N}.Finite

/-- Segments whose ends go to two different points under `f` pass near `1`: some point at bounded
distance from `1` lies between the ends. -/
def HasSmallSegments [TopologicalSpace X] (D : H → H → ℕ) (f : H → X) : Prop :=
  ∀ (a b : ℕ → H) (x y : X), Tendsto (f ∘ a) atTop (𝓝 x) → Tendsto (f ∘ b) atTop (𝓝 y) → x ≠ y →
    ∃ N, ∀ᶠ k in atTop, ∃ h, D 1 h ≤ N ∧ D (a k) h + D h (b k) = D (a k) (b k)

/-- The limit points of `f`. -/
def limitPoints [TopologicalSpace X] (f : H → X) : Set X :=
  {x | ∃ a : ℕ → H, Tendsto a atTop cofinite ∧ Tendsto (f ∘ a) atTop (𝓝 x)}

/-- `x` is conical for the orbit map `f`: elements pull it apart from the whole orbit. -/
def IsConicalLimit [TopologicalSpace X] (act : H → X → X) (f : H → X) (x : X) : Prop :=
  ∃ (c : ℕ → H) (p q : X), p ≠ q ∧ Tendsto (fun n => act (c n) x) atTop (𝓝 p) ∧
    ∀ h, Tendsto (fun n => f (c n * h)) atTop (𝓝 q)

/-- `x` is parabolic for the orbit map `f`, with one limit point of its group under `g`: a
subgroup fixing `x` moves every orbit point into a compact set without `x`, and its sequences
leaving finite sets carry every orbit point to `x`, and have one limit under `g`. -/
def IsParabolicLimit [TopologicalSpace X] [TopologicalSpace Y] (act : H → X → X) (f : H → X)
    (g : H → Y) (x : X) : Prop :=
  ∃ (P : Subgroup H) (K : Set X) (y : Y), IsCompact K ∧ x ∉ K ∧ (∀ p ∈ P, act p x = x) ∧
    (∀ h, ∃ p ∈ P, f (p * h) ∈ K) ∧
    ∀ p : ℕ → H, (∀ n, p n ∈ P) → Tendsto p atTop cofinite → ∀ h,
      Tendsto (fun n => f (p n * h)) atTop (𝓝 x) ∧ Tendsto (fun n => g (p n * h)) atTop (𝓝 y)

/-- A sequence with a frequent value has a constant subsequence. -/
theorem exists_strictMono_forall_eq {α : Type*} {a : ℕ → α} {S : Set α} (hS : S.Finite)
    (h : ∃ᶠ n in atTop, a n ∈ S) : ∃ s ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, a (φ n) = s := by
  obtain ⟨s, hs, hfr⟩ : ∃ s ∈ S, ∃ᶠ n in atTop, a n = s := by
    by_contra hcon
    push Not at hcon
    exact h ((hS.eventually_all.2 hcon).mono fun n hn hmem => hn _ hmem rfl)
  exact ⟨s, hs, extraction_of_frequently_atTop hfr⟩

/-- Diagonal sequences. -/
theorem exists_tendsto_diagonal [TopologicalSpace X] [FirstCountableTopology X] {u : ℕ → ℕ → X}
    {y : ℕ → X} {p : X} {P : ℕ → ℕ → Prop} (hu : ∀ n, Tendsto (u n) atTop (𝓝 (y n)))
    (hy : Tendsto y atTop (𝓝 p)) (hP : ∀ n, ∀ᶠ k in atTop, P n k) :
    ∃ k : ℕ → ℕ, Tendsto (fun n => u n (k n)) atTop (𝓝 p) ∧ ∀ n, P n (k n) := by
  obtain ⟨V, hV⟩ := (𝓝 p).exists_antitone_basis
  have hsel : ∀ n, ∃ k, P n k ∧ ∀ m ∈ Finset.range (n + 1), y n ∈ interior (V m) → u n k ∈ V m := by
    intro n
    refine ((hP n).and ((eventually_all_finset _).2 fun m _ => ?_)).exists
    by_cases hm : y n ∈ interior (V m)
    · exact ((hu n).eventually_mem (mem_interior_iff_mem_nhds.1 hm)).mono fun k hk _ => hk
    · exact Eventually.of_forall fun k h => absurd h hm
  choose k hkP hk using hsel
  refine ⟨k, hV.1.tendsto_right_iff.2 fun m _ => ?_, hkP⟩
  filter_upwards [hy.eventually_mem (interior_mem_nhds.2 (hV.1.mem_of_mem trivial)),
    eventually_ge_atTop m] with n hn hnm
  exact hk n m (Finset.mem_range.2 (Nat.lt_succ_of_le hnm)) hn

variable {D : H → H → ℕ} {f : H → X} {g : H → Y} {act : H → X → X}

/-- Two points between the ends of two segments with a common end, at bounded distance from each
other, are at bounded distance from the common end. -/
theorem IsWordDistance.add_le_of_between (hD : IsWordDistance D) {a b c A B : H}
    (hc : D a c + D c b = D a b) (hA : D a A + D A c = D a c) (hB : D c B + D B b = D c b) :
    D A c + D c B ≤ D A B := by
  have := hD.triangle a A b
  have := hD.triangle A B b
  omega

/-- The distance from the translate of a point near `1`. -/
theorem IsWordDistance.dist_inv_le (hD : IsWordDistance D) (c h : H) :
    D c⁻¹ (c⁻¹ * h) = D 1 h := by
  rw [← hD.mul_left c⁻¹ 1 h, mul_one]

/-- A conical point is not the common end of the two halves of distant segments. -/
theorem false_of_isConicalLimit [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    (hD : IsWordDistance D) (hact : ∀ h, Continuous (act h))
    (hequiv : ∀ h k, f (h * k) = act h (f k)) (hseg : HasSmallSegments D f) {a b : ℕ → H} {x : X}
    (ha : Tendsto (f ∘ a) atTop (𝓝 x)) (hb : Tendsto (f ∘ b) atTop (𝓝 x)) {g₀ : H}
    (hg₀ : ∀ k, D (a k) g₀ + D g₀ (b k) = D (a k) (b k)) (hx : IsConicalLimit act f x) :
    False := by
  obtain ⟨c, p, q, hpq, hcx, hcq⟩ := hx
  have hlim : ∀ {u : ℕ → H}, Tendsto (f ∘ u) atTop (𝓝 x) → ∀ n,
      Tendsto (fun k => f (c n * u k)) atTop (𝓝 (act (c n) x)) := fun {u} hu n => by
    simp only [hequiv]
    exact ((hact (c n)).tendsto x).comp hu
  -- one index for both halves
  obtain ⟨k, hk, -⟩ := exists_tendsto_diagonal (X := X × X) (P := fun _ _ => True)
    (u := fun n k => (f (c n * a k), f (c n * b k)))
    (fun n => (hlim ha n).prodMk_nhds (hlim hb n)) (hcx.prodMk_nhds hcx)
    fun _ => Eventually.of_forall fun _ => trivial
  obtain ⟨N, hN⟩ := hseg (fun n => c n * a (k n)) (fun n => c n * g₀) p q
    ((continuous_fst.tendsto _).comp hk) (hcq g₀) hpq
  obtain ⟨N', hN'⟩ := hseg (fun n => c n * g₀) (fun n => c n * b (k n)) q p
    (hcq g₀) ((continuous_snd.tendsto _).comp hk) hpq.symm
  have hev : ∀ᶠ n in atTop, D g₀ (c n)⁻¹ ≤ 2 * N + 2 * N' := by
    filter_upwards [hN, hN'] with n ⟨h, hh, he⟩ ⟨h', hh', he'⟩
    have tr : ∀ u v, D u ((c n)⁻¹ * v) = D (c n * u) v := fun u v => by
      rw [← hD.mul_left (c n) u, mul_inv_cancel_left]
    have tr' : ∀ u v, D ((c n)⁻¹ * v) u = D v (c n * u) := fun u v => by
      rw [← hD.mul_left (c n) _ u, mul_inv_cancel_left]
    set A := (c n)⁻¹ * h with hA
    set B := (c n)⁻¹ * h' with hB
    have eA : D (a (k n)) A + D A g₀ = D (a (k n)) g₀ := by
      rw [hA, tr, tr', he, hD.mul_left]
    have eB : D g₀ B + D B (b (k n)) = D g₀ (b (k n)) := by
      rw [hB, tr, tr', he', hD.mul_left]
    have h1 := hD.add_le_of_between (hg₀ (k n)) eA eB
    have h2 : D A B ≤ N + N' := by
      rw [hA, hB, hD.mul_left]
      exact (hD.triangle h 1 h').trans (by rw [hD.symm h 1]; omega)
    have h3 := hD.triangle g₀ A (c n)⁻¹
    have h4 : D A (c n)⁻¹ ≤ N := by rw [hD.symm, hA, hD.dist_inv_le]; exact hh
    rw [hD.symm g₀ A] at h3
    omega
  have hfin : {v : H | D g₀ v⁻¹ ≤ 2 * N + 2 * N'}.Finite := by
    refine ((hD.finite_ball (2 * N + 2 * N')).image fun h => (g₀ * h)⁻¹).subset fun v hv =>
      ⟨g₀⁻¹ * v⁻¹, ?_, by group⟩
    show D 1 (g₀⁻¹ * v⁻¹) ≤ _
    rw [← hD.mul_left g₀, mul_one, mul_inv_cancel_left]
    exact hv
  obtain ⟨c₀, -, φ, hφ, hc₀⟩ := exists_strictMono_forall_eq hfin hev.frequently
  have hq : ∀ h, f (c₀ * h) = q := fun h =>
    tendsto_nhds_unique (tendsto_const_nhds (x := f (c₀ * h)) (f := atTop))
      (((hcq h).comp hφ.tendsto_atTop).congr fun n => by simp [hc₀ n])
  have hp : act c₀ x = p :=
    tendsto_nhds_unique (tendsto_const_nhds (x := act c₀ x) (f := atTop))
      ((hcx.comp hφ.tendsto_atTop).congr fun n => by simp [hc₀ n])
  refine hpq (tendsto_nhds_unique (((hact c₀).tendsto x).comp ha) ?_ |>.symm.trans hp).symm
  exact tendsto_const_nhds.congr fun n => (show q = act c₀ (f (a n)) by rw [← hequiv, hq])

/-- Along segments which have a parabolic point for the image of one end, the images under `g` of
that end tend to the limit point of the parabolic group. -/
theorem eq_of_isParabolicLimit [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    [TopologicalSpace Y] (hD : IsWordDistance D) (hact : ∀ h, Continuous (act h))
    (hequiv : ∀ h k, f (h * k) = act h (f k)) (hseg : HasSmallSegments D f)
    (hseg' : HasSmallSegments D g) {P : Subgroup H} {K : Set X} {y : Y} {x : X} (hK : IsCompact K)
    (hxK : x ∉ K) (hfix : ∀ p ∈ P, act p x = x) (hcov : ∀ h, ∃ p ∈ P, f (p * h) ∈ K)
    (hlim : ∀ p : ℕ → H, (∀ n, p n ∈ P) → Tendsto p atTop cofinite → ∀ h,
      Tendsto (fun n => f (p n * h)) atTop (𝓝 x) ∧ Tendsto (fun n => g (p n * h)) atTop (𝓝 y))
    {a : ℕ → H} (ha : Tendsto (f ∘ a) atTop (𝓝 x)) {z : Y}
    (hgz : Tendsto (g ∘ a) atTop (𝓝 z)) (g₀ : H) : z = y := by
  by_contra hne
  choose p hp hpK using fun k => hcov (a k)
  have hesc : Tendsto p atTop cofinite := by
    refine le_cofinite_iff_eventually_ne.2 fun v => ?_
    rw [eventually_map]
    by_contra hfr
    rw [not_eventually] at hfr
    obtain ⟨p₀, -, φ, hφ, hp₀⟩ := exists_strictMono_forall_eq (finite_singleton v)
      (hfr.mono fun n hn => mem_singleton_iff.2 (not_not.1 hn))
    refine hxK ?_
    have hp₀P : p₀ ∈ P := hp₀ 0 ▸ hp _
    rw [← hfix p₀ hp₀P]
    refine hK.isClosed.mem_of_tendsto (((hact p₀).tendsto x).comp
      (ha.comp hφ.tendsto_atTop)) (Eventually.of_forall fun n => ?_)
    show act p₀ (f (a (φ n))) ∈ K
    rw [← hequiv, ← hp₀ n]
    exact hpK _
  obtain ⟨w, hw, φ, hφ, hφw⟩ := hK.tendsto_subseq hpK
  have hwx : w ≠ x := fun e => hxK (e ▸ hw)
  have hpe : Tendsto (p ∘ φ) atTop cofinite := hesc.comp hφ.tendsto_atTop
  have hpi : Tendsto (fun n => (p (φ n))⁻¹) atTop cofinite :=
    (inv_injective.tendsto_cofinite).comp hpe
  obtain ⟨N, hN⟩ := hseg (fun n => p (φ n) * a (φ n)) (fun n => p (φ n) * g₀) w x hφw
    (hlim _ (fun n => hp (φ n)) hpe g₀).1 hwx
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hN
  choose h hh he using fun n => hn₀ (n + n₀) (Nat.le_add_left n₀ n)
  obtain ⟨h₀, -, ψ, hψ, hψh⟩ := exists_strictMono_forall_eq (hD.finite_ball N)
    (Eventually.of_forall hh).frequently (a := h)
  set θ : ℕ → ℕ := fun n => φ (ψ n + n₀) with hθ
  have hθt : Tendsto θ atTop atTop :=
    hφ.tendsto_atTop.comp ((tendsto_add_atTop_nat n₀).comp hψ.tendsto_atTop)
  set A : ℕ → H := fun n => (p (θ n))⁻¹ * h₀
  have hA : Tendsto (g ∘ A) atTop (𝓝 y) :=
    ((hlim _ (fun n => inv_mem (hp (φ n))) hpi h₀).2).comp
      ((tendsto_add_atTop_nat n₀).comp hψ.tendsto_atTop)
  obtain ⟨N', hN'⟩ := hseg' (a ∘ θ) A z y (hgz.comp hθt) hA hne
  have hev : ∀ᶠ n in atTop, D 1 (A n) ≤ 2 * N' + 2 * D 1 g₀ := by
    filter_upwards [hN'] with n ⟨h', hh', he'⟩
    have e := he (ψ n)
    rw [hψh n] at e
    have eA : D (a (θ n)) (A n) + D (A n) g₀ = D (a (θ n)) g₀ := by
      have t1 : D (p (θ n) * a (θ n)) h₀ = D (a (θ n)) (A n) := by
        rw [← hD.mul_left (p (θ n)) (a (θ n)) (A n), mul_inv_cancel_left]
      have t2 : D h₀ (p (θ n) * g₀) = D (A n) g₀ := by
        rw [← hD.mul_left (p (θ n)) (A n) g₀, mul_inv_cancel_left]
      rw [← t1, ← t2, ← hD.mul_left (p (θ n)) (a (θ n)) g₀]
      exact e
    simp only [Function.comp_apply] at he'
    have := hD.triangle (a (θ n)) h' g₀
    have := hD.triangle h' 1 g₀
    have := hD.triangle 1 g₀ (A n)
    rw [hD.symm g₀ (A n)] at this
    rw [hD.symm h' 1] at *
    omega
  obtain ⟨s, -, χ, hχ, hs⟩ := exists_strictMono_forall_eq (hD.finite_ball _) hev.frequently
  have hθχ : Tendsto (fun n => (p (θ (χ n)))⁻¹) atTop cofinite :=
    (inv_injective.tendsto_cofinite).comp (hesc.comp (hθt.comp hχ.tendsto_atTop))
  have := hθχ.eventually (eventually_cofinite_ne (s * h₀⁻¹))
  obtain ⟨n, hn⟩ := this.exists
  exact hn (by rw [← hs n]; simp [A])

/-- **One limit under `f` gives one limit under `g`.** -/
theorem eq_of_tendsto_of_tendsto [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    [TopologicalSpace Y] (hD : IsWordDistance D) (hact : ∀ h, Continuous (act h))
    (hequiv : ∀ h k, f (h * k) = act h (f k)) (hseg : HasSmallSegments D f)
    (hseg' : HasSmallSegments D g) {x : X}
    (hx : IsConicalLimit act f x ∨ IsParabolicLimit act f g x) {a b : ℕ → H}
    (ha : Tendsto (f ∘ a) atTop (𝓝 x)) (hb : Tendsto (f ∘ b) atTop (𝓝 x)) {y y' : Y}
    (hy : Tendsto (g ∘ a) atTop (𝓝 y)) (hy' : Tendsto (g ∘ b) atTop (𝓝 y')) : y = y' := by
  by_contra hne
  obtain ⟨N, hN⟩ := hseg' a b y y' hy hy' hne
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hN
  choose h hh he using fun n => hn₀ (n + n₀) (Nat.le_add_left n₀ n)
  obtain ⟨g₀, -, φ, hφ, hφh⟩ := exists_strictMono_forall_eq (hD.finite_ball N)
    (Eventually.of_forall hh).frequently (a := h)
  set θ : ℕ → ℕ := fun n => φ n + n₀
  have hθ : Tendsto θ atTop atTop := (tendsto_add_atTop_nat n₀).comp hφ.tendsto_atTop
  rcases hx with hx | ⟨P, K, w, hK, hxK, hfix, hcov, hlim⟩
  · refine false_of_isConicalLimit hD hact hequiv hseg (a := a ∘ θ) (b := b ∘ θ) (g₀ := g₀)
      (ha.comp hθ) (hb.comp hθ) (fun k => ?_) hx
    have e := he (φ k)
    rwa [hφh k] at e
  · exact hne ((eq_of_isParabolicLimit hD hact hequiv hseg hseg' hK hxK hfix hcov hlim ha hy
      g₀).trans (eq_of_isParabolicLimit hD hact hequiv hseg hseg' hK hxK hfix hcov hlim hb hy'
        g₀).symm)

variable [TopologicalSpace X] [T2Space X] [FirstCountableTopology X] [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] [FirstCountableTopology Y]

/-- **The limit map.** -/
theorem exists_limitMap [Nonempty Y] (hD : IsWordDistance D) (hact : ∀ h, Continuous (act h))
    (hequiv : ∀ h k, f (h * k) = act h (f k)) (hseg : HasSmallSegments D f)
    (hseg' : HasSmallSegments D g)
    (hx : ∀ x ∈ limitPoints f, IsConicalLimit act f x ∨ IsParabolicLimit act f g x) :
    ∃ j : X → Y, ContinuousOn j (limitPoints f) ∧ MapsTo j (limitPoints f) (limitPoints g) ∧
      ∀ (a : ℕ → H) (x : X), Tendsto a atTop cofinite → Tendsto (f ∘ a) atTop (𝓝 x) →
        Tendsto (g ∘ a) atTop (𝓝 (j x)) := by
  have hsub : ∀ a : ℕ → H, ∃ y φ, StrictMono φ ∧ Tendsto (g ∘ a ∘ φ) atTop (𝓝 (y : Y)) :=
    fun a => by
      obtain ⟨y, -, φ, hφ, h⟩ := isCompact_univ.tendsto_subseq (x := g ∘ a) fun _ => mem_univ _
      exact ⟨y, φ, hφ, h⟩
  have hex : ∀ x, ∃ y : Y, ∀ a : ℕ → H, Tendsto a atTop cofinite →
      Tendsto (f ∘ a) atTop (𝓝 x) → Tendsto (g ∘ a) atTop (𝓝 y) := by
    intro x
    by_cases hmem : x ∈ limitPoints f
    · obtain ⟨a₀, ha₀, hfa₀⟩ := hmem
      obtain ⟨y, φ, hφ, hy⟩ := hsub a₀
      refine ⟨y, fun a ha hfa => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
      obtain ⟨y', ψ, hψ, hy'⟩ := hsub (a ∘ ns)
      refine ⟨ψ, ?_⟩
      rwa [eq_of_tendsto_of_tendsto hD hact hequiv hseg hseg'
        (hx x ⟨a₀, ha₀, hfa₀⟩) (a := a₀ ∘ φ) (b := a ∘ ns ∘ ψ)
        (hfa₀.comp hφ.tendsto_atTop) (hfa.comp (hns.comp hψ.tendsto_atTop)) hy hy']
    · exact ⟨Classical.arbitrary Y, fun a ha hfa => absurd ⟨a, ha, hfa⟩ hmem⟩
  choose j hj using hex
  refine ⟨j, fun x hxm => ?_, fun x ⟨a, ha, hfa⟩ => ⟨a, ha, hj x a ha hfa⟩,
    fun a x => hj x a⟩
  refine ((closed_nhds_basis (j x)).tendsto_right_iff).2 fun V ⟨hV, hVc⟩ => ?_
  obtain ⟨W, hW⟩ := (𝓝 x).exists_antitone_basis
  have key : ∃ m, ∃ S : Set H, S.Finite ∧ ∀ h, f h ∈ W m → h ∉ S → g h ∈ V := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha⟩ : ∃ a : ℕ → H, ∀ m, f (a m) ∈ W m ∧ g (a m) ∉ V ∧
        ∀ i < m, a m ≠ a i := by
      choose a ha using fun (m : ℕ) (S : {S : Set H // S.Finite}) => hcon m S.1 S.2
      let step : ∀ m : ℕ, (∀ i < m, H) → H := fun m prev =>
        a m ⟨range fun i : Fin m => prev i i.2, finite_range _⟩
      let b : ℕ → H := fun m => Nat.strongRecOn m step
      have hb : ∀ m, b m = step m fun i _ => b i := fun m => Nat.strongRecOn_eq _ _
      refine ⟨b, fun m => ?_⟩
      rw [hb m]
      obtain ⟨h1, h2, h3⟩ := ha m ⟨range fun i : Fin m => b i, finite_range _⟩
      exact ⟨h1, h3, fun i hi e => h2 ⟨⟨i, hi⟩, e.symm⟩⟩
    have hainj : Function.Injective a := fun i k e => by
      rcases lt_trichotomy i k with h | h | h
      · exact absurd e.symm ((ha k).2.2 i h)
      · exact h
      · exact absurd e ((ha i).2.2 k h)
    have hfa : Tendsto (f ∘ a) atTop (𝓝 x) := hW.tendsto fun m => (ha m).1
    obtain ⟨m, hm⟩ :=
      ((hj x a (Nat.cofinite_eq_atTop ▸ hainj.tendsto_cofinite) hfa).eventually_mem hV).exists
    exact (ha m).2.1 hm
  obtain ⟨m, S, hS, hmS⟩ := key
  filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hW.1.mem_of_mem trivial)),
    self_mem_nhdsWithin] with x' hx' ⟨a, ha, hfa⟩
  refine hVc.mem_of_tendsto (hj x' a ha hfa) ?_
  filter_upwards [hfa.eventually_mem (mem_interior_iff_mem_nhds.1 hx'),
    ha.eventually hS.eventually_cofinite_notMem] with n h1 h2
  exact hmS _ h1 h2

omit [Group H] [FirstCountableTopology X] [T2Space Y] [CompactSpace Y] [FirstCountableTopology Y] in
/-- The limit maps in the two directions invert each other. -/
theorem limitMap_apply_limitMap {j : X → Y} {k : Y → X}
    (hj : ∀ (a : ℕ → H) (x : X), Tendsto a atTop cofinite → Tendsto (f ∘ a) atTop (𝓝 x) →
      Tendsto (g ∘ a) atTop (𝓝 (j x)))
    (hk : ∀ (a : ℕ → H) (y : Y), Tendsto a atTop cofinite → Tendsto (g ∘ a) atTop (𝓝 y) →
      Tendsto (f ∘ a) atTop (𝓝 (k y))) {x : X} (hx : x ∈ limitPoints f) : k (j x) = x := by
  obtain ⟨a, ha, hfa⟩ := hx
  exact tendsto_nhds_unique (hk a _ ha (hj a x ha hfa)) hfa

end Kleinian.Jordan
