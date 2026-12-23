/-
The seams of a left-directed foam near a point.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Rows
import Canon.Lemmas.FoamCategories.SpaceFoam.Transport
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.Manifold.SmoothRoot
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Nearby
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The seams of a left-directed foam near a point

By the implicit function theorem the seams of a left-directed foam go up as graphs over the height,
but for the nodes, each of which has the legs of its words.

## Main definitions

* `FoamCat.SpaceFoam.trace`: the seams and dots of a foam.
* `FoamCat.SpaceFoam.IsKindAt`: the kinds of nodes, seen from a set in the plane.

## Main results

* `FoamCat.SpaceFoam.IsLeftDirected.isClosed_trace`: they form a closed set in the plane.
* `FoamCat.SpaceFoam.IsLeftDirected.isRegularAt_slice`: the points of a slice are regular.
* `FoamCat.SpaceFoam.IsNodeAt.isKindAt`: a node, seen from the seams and dots.
* `FoamCat.SpaceFoam.IsNodeAt.exists_hasLegs`: the legs of a node.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy
open scoped ContDiff Manifold

namespace FoamCat.SpaceFoam

/-! ### Zeros of functions of the plane -/

section Zeros

/-- The zeros of a smooth function of two real numbers are a graph where its second partial
derivative does not vanish. -/
theorem exists_implicit {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ => φ q.1 q.2)
    {a b d : ℝ} (h₀ : φ a b = 0) (h : HasDerivAt (φ a) d b) (hd : d ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ q in 𝓝 (a, b), φ q.1 q.2 = 0 ↔ q.2 = g q.1 := by
  have hpart : ∀ x t, HasDerivAt (φ x) (fderiv ℝ (fun q : ℝ × ℝ => φ q.1 q.2) (x, t) (0, 1)) t :=
    fun x t => ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hab : fderiv ℝ (fun q : ℝ × ℝ => φ q.1 q.2) (a, b) (0, 1) ≠ 0 := (hpart a b).unique h ▸ hd
  have hinv : (fderiv ℝ (fun q : ℝ × ℝ => φ q.1 q.2) (a, b) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hab),
      ContinuousLinearMap.ext_ring (by simp)⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc := hφ.contDiffAt (x := (a, b))
  have hs := hc.contDiffAt_implicitFunction hn hinv
  have hiff := hc.eventually_apply_eq_iff_implicitFunction hn hinv
  have hroot := hc.eventually_apply_implicitFunction hn hinv
  have hp := hc.implicitFunction_apply_self hn hinv
  set ψ := hc.implicitFunction hn hinv
  simp only [h₀] at hiff hroot hs hp
  have hne : ∀ᶠ x in 𝓝 a, fderiv ℝ (fun q : ℝ × ℝ => φ q.1 q.2) (x, ψ x) (0, 1) ≠ 0 := by
    have h₁ : Continuous fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => φ q.1 q.2) p (0, 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (h₁.continuousAt.comp (f := fun x => (x, ψ x))
      (continuousAt_id.prodMk hs.continuousAt)).eventually_ne (by rwa [← hp] at hab)
  obtain ⟨g, hg, hgψ⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (g := ψ) (p := a) <| by
    filter_upwards [hroot.eventually_nhds, hne, (hs.of_le (m := 1) (by simp)).eventually (by simp)]
      with x hx hx' hx''
    have h₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ => φ q.2 q.1) (ψ x, x) :=
      (hφ.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt.contMDiffAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h₁
    exact (Manifold.contMDiffAt_root (F := fun t x => φ x t) h₁ (hpart x _) hx' hx''.continuousAt
      hx).contDiffAt
  refine ⟨g, hg, ?_⟩
  filter_upwards [hiff, continuous_fst.continuousAt.eventually hgψ] with q hq hq'
  rw [hq, hq', eq_comm]

variable {f : ℂ → ℝ} {z : ℂ}

/-- The derivative of a function along a curve. -/
theorem hasDerivAt_curve {a b : ℝ → ℝ} {a' b' s : ℝ} (hf : DifferentiableAt ℝ f ⟨a s, b s⟩)
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) : HasDerivAt (fun s => f ⟨a s, b s⟩)
      (a' * dx f ⟨a s, b s⟩ + b' * dt f ⟨a s, b s⟩) s := by
  have h : HasDerivAt (fun s => (⟨a s, b s⟩ : ℂ)) (a' • 1 + b' • Complex.I) s := by
    refine ((ha.smul_const (1 : ℂ)).add (hb.smul_const Complex.I)).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    apply Complex.ext <;> simp
  refine (hf.hasFDerivAt.comp_hasDerivAt s h).congr_deriv ?_
  rw [map_add, map_smul, map_smul]
  rfl

/-- Where the zeros of a function go up, they are the graph of a function of the height. -/
theorem exists_eventually_re_eq (hf : ContDiff ℝ ∞ f) (h₀ : f z = 0) (hx : dx f z ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ deriv g z.im = -(dt f z / dx f z) ∧
      ∀ᶠ w in 𝓝 z, f w = 0 ↔ w.re = g w.im := by
  have hf' := hf.differentiable (by simp)
  obtain ⟨g, hg, h⟩ := exists_implicit (φ := fun t x => f ⟨x, t⟩)
    (hf.comp (contDiff_mk contDiff_snd contDiff_fst)) h₀ (hasDerivAt_dx (hf' z)) hx
  have hz : z.re = g z.im := h.self_of_nhds.1 h₀
  have hd := hasDerivAt_curve (f := f) (a := g) (b := id) (s := z.im) (hf' _)
    (hg.differentiable (by simp) _).hasDerivAt (hasDerivAt_id _)
  have h₁ : ∀ᶠ t in 𝓝 z.im, f ⟨g t, t⟩ = 0 := by
    have : Tendsto (fun t => (t, g t)) (𝓝 z.im) (𝓝 (z.im, z.re)) := by
      rw [hz]
      exact (continuous_id.prodMk hg.continuous).tendsto _
    exact (this.eventually h).mono fun t ht => ht.2 rfl
  have h₂ := hd.unique ((hasDerivAt_const z.im (0 : ℝ)).congr_of_eventuallyEq h₁)
  simp only [id, ← hz, one_mul] at h₂
  refine ⟨g, hg, by field_simp; linarith, ?_⟩
  exact (Complex.continuous_im.prodMk Complex.continuous_re).tendsto z |>.eventually h

/-- Where the zeros of a function have an extremum of the height, they are the graph of a function
of the real part. -/
theorem exists_eventually_im_eq (hf : ContDiff ℝ ∞ f) (h₀ : f z = 0) (hx : dx f z = 0)
    (ht : dt f z ≠ 0) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ deriv g z.re = 0 ∧
      deriv (deriv g) z.re = -(dx (dx f) z / dt f z) ∧ ∀ᶠ w in 𝓝 z, f w = 0 ↔ w.im = g w.re := by
  have hf' := hf.differentiable (by simp)
  obtain ⟨g, hg, h⟩ := exists_implicit (φ := fun x t => f ⟨x, t⟩)
    (hf.comp (contDiff_mk contDiff_fst contDiff_snd)) h₀ (hasDerivAt_dt (hf' z)) ht
  have hz : z.im = g z.re := h.self_of_nhds.1 h₀
  have hg' : ContDiff ℝ ∞ (deriv g) := hg.deriv' 
  have h₁ : ∀ᶠ x in 𝓝 z.re, f ⟨x, g x⟩ = 0 := by
    have : Tendsto (fun x => (x, g x)) (𝓝 z.re) (𝓝 (z.re, z.im)) := by
      rw [hz]
      exact (continuous_id.prodMk hg.continuous).tendsto _
    exact (this.eventually h).mono fun t ht => ht.2 rfl
  have h₂ : ∀ᶠ x in 𝓝 z.re, dx f ⟨x, g x⟩ + deriv g x * dt f ⟨x, g x⟩ = 0 := by
    filter_upwards [h₁.eventually_nhds] with x hx
    have := (hasDerivAt_curve (f := f) (a := id) (b := g) (s := x) (hf' _) (hasDerivAt_id _)
      (hg.differentiable (by simp) _).hasDerivAt).unique
        ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hx)
    simpa using this
  have h₃ := h₂.self_of_nhds
  rw [← hz] at h₃
  have h₄ : deriv g z.re = 0 := by simpa [hx, ht] using h₃
  have h₅ := (hasDerivAt_curve (f := dx f) (a := id) (b := g) (s := z.re)
    ((contDiff_dx hf).differentiable (by simp) _) (hasDerivAt_id _)
    (hg.differentiable (by simp) _).hasDerivAt).add
      ((hg'.differentiable (by simp) z.re).hasDerivAt.mul (hasDerivAt_curve (f := dt f) (a := id)
        (b := g) (s := z.re) ((contDiff_dt hf).differentiable (by simp) _) (hasDerivAt_id _)
        (hg.differentiable (by simp) _).hasDerivAt))
  have h₆ := h₅.unique ((hasDerivAt_const z.re (0 : ℝ)).congr_of_eventuallyEq h₂)
  simp only [id, ← hz, h₄, one_mul, zero_mul, add_zero] at h₆
  refine ⟨g, hg, h₄, by field_simp; linarith, ?_⟩
  exact (Complex.continuous_re.prodMk Complex.continuous_im).tendsto z |>.eventually h

end Zeros

/-! ### Seams and dots -/

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {z : ℂ} {t : ℝ} {I : Set ℝ}
  {w : List ℕ}

/-- The points of the plane over which there is a seam or a dot. -/
def _root_.FoamCat.SpaceFoam.trace (F : SpaceFoam ι) : Set ℂ :=
  {q | (∃ k, F.gap k q = 0) ∨ ∃ i, F.dot i = q}

/-- Near a point there are only the seams and dots at that point. -/
theorem IsLeftDirected.eventually_mem_trace (hF : F.IsLeftDirected κ N)
    (hd : (range F.dot).Finite) (z : ℂ) : ∀ᶠ q in 𝓝 z, q ∈ F.trace ↔
      (∃ k, F.gap k z = 0 ∧ F.gap k q = 0) ∨ q = z ∧ ∃ i, F.dot i = z := by
  have h₁ : ∀ᶠ q in 𝓝 z, ∀ k ∈ Iio N, F.gap k z ≠ 0 → F.gap k q ≠ 0 :=
    (eventually_all_finite (finite_Iio N)).2 fun k _ => eventually_imp_distrib_left.2 fun h =>
      (hF.smooth k).continuous.continuousAt.eventually_ne h
  have h₂ : ∀ᶠ q in 𝓝 z, q ∈ range F.dot → q = z := by
    filter_upwards [(hd.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds
      (by simp : z ∈ (range F.dot \ {z})ᶜ)] with q hq h
    by_contra h'
    exact hq ⟨h, h'⟩
  filter_upwards [h₁, h₂] with q hq hq'
  refine or_congr ⟨?_, fun ⟨k, _, h⟩ => ⟨k, h⟩⟩ ⟨fun h => ?_, fun ⟨h, h'⟩ => h ▸ h'⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    by_contra hz
    by_cases hN : k < N
    · exact hq k hN hz hk
    · rw [hF.outer k (.inr (not_lt.1 hN))] at hk
      exact one_ne_zero hk
  · obtain rfl := hq' h
    exact ⟨rfl, h⟩

/-- The seams and dots form a closed set. -/
theorem IsLeftDirected.isClosed_trace (hF : F.IsLeftDirected κ N) (hd : (range F.dot).Finite) :
    IsClosed F.trace := by
  refine ⟨isOpen_iff_eventually.2 fun z hz => ?_⟩
  filter_upwards [hF.eventually_mem_trace hd z] with q hq h
  rcases hq.1 h with ⟨k, h, -⟩ | ⟨-, h⟩
  exacts [hz (.inl ⟨k, h⟩), hz (.inr h)]

/-- The points of a slice are regular. -/
theorem IsLeftDirected.isRegularAt_slice (hF : F.IsLeftDirected κ N) (hd : (range F.dot).Finite)
    (h : F.IsSlice I z.im w) (hI : z.re ∈ I) (hz : z ∈ F.trace) : IsRegularAt F.trace z := by
  have hdot : ¬ ∃ i, F.dot i = z := fun ⟨i, hi⟩ =>
    h.dot_notMem i (by rw [hi]) (by rwa [hi])
  obtain ⟨k, hk⟩ := hz.resolve_right hdot
  obtain ⟨g, hg, -, hz⟩ := exists_eventually_re_eq (hF.smooth k) hk (h.dx_ne_zero _ hI k hk)
  refine ⟨g, hg, ?_⟩
  filter_upwards [hz, hF.eventually_mem_trace hd z] with q hq hq'
  rw [hq', ← hq]
  constructor
  · rintro (⟨l, hl, h'⟩ | ⟨-, h'⟩)
    · rwa [h.eq_of_gap_eq_zero hI hk hl]
    · exact (hdot h').elim
  · exact fun h' => .inl ⟨k, hk, h'⟩

/-! ### The kinds of nodes -/

section Kinds

variable {S : Set ℂ}

/-- Near `z` the set `S` consists of two curves which go up and cross each other at `z`. -/
def IsCrossAt (S : Set ℂ) (z : ℂ) : Prop :=
  ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ f z.im = z.re ∧ g z.im = z.re ∧
    deriv f z.im < deriv g z.im ∧ ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.re = f w.im ∨ w.re = g w.im

/-- The set `S` has at `z` a point of the same kind as the node `g`: a nondegenerate minimum or
maximum, a crossing or an isolated point. -/
def IsKindAt (S : Set ℂ) (z : ℂ) : Node → Prop
  | .cup _ => IsMinAt S z
  | .cap _ => IsMaxAt S z
  | .cross _ _ => IsCrossAt S z
  | .dot _ _ _ => IsVertexAt 0 S z

/-- The legs of two curves. -/
theorem exists_hasLegs_two {l : Filter ℝ} {f g : ℝ → ℝ} (hl : l ≤ 𝓝 z.im)
    (hf : Tendsto f (𝓝 z.im) (𝓝 z.re)) (hg : Tendsto g (𝓝 z.im) (𝓝 z.re))
    (h : ∀ᶠ y in l, f y < g y) (hS : ∀ᶠ q in 𝓝 z, q ∈ S ↔ q.re = f q.im ∨ q.re = g q.im) :
    ∃ x, HasLegs S z l 2 x := by
  refine ⟨fun j => if j = 0 then f else g, fun j _ => ?_, fun i j hi hj => ?_, ?_⟩
  · split_ifs
    exacts [hf.mono_left hl, hg.mono_left hl]
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    simpa using h
  · filter_upwards [(tendsto_mk z hl).eventually hS] with p hp
    rw [hp]
    constructor
    · rintro (h | h)
      exacts [⟨0, by simpa using h⟩, ⟨1, by simpa using h⟩]
    · rintro ⟨j, -, h⟩
      split_ifs at h
      exacts [.inl h, .inr h]

/-- The legs of a crossing. -/
theorem IsCrossAt.exists_hasLegs (h : IsCrossAt S z) :
    (∃ x, HasLegs S z (𝓝[<] z.im) 2 x) ∧ ∃ x, HasLegs S z (𝓝[>] z.im) 2 x := by
  obtain ⟨f, g, hf, hg, hfz, hgz, hd, h⟩ := h
  have hft : Tendsto f (𝓝 z.im) (𝓝 z.re) := hfz ▸ hf.continuous.tendsto _
  have hgt : Tendsto g (𝓝 z.im) (𝓝 z.re) := hgz ▸ hg.continuous.tendsto _
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y => g y - f y) (x₀ := z.im)
    (by
      rw [deriv_fun_sub (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)]
      exact sub_pos.2 hd) (by rw [hfz, hgz, sub_self])
  refine ⟨exists_hasLegs_two nhdsWithin_le_nhds hgt hft ?_ (h.mono fun q hq => hq.trans or_comm),
    exists_hasLegs_two nhdsWithin_le_nhds hft hgt ?_ h⟩
  · filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    rwa [sign_neg (a := y - z.im) (sub_neg.2 hy'), sign_eq_neg_one_iff, sub_neg] at hy
  · filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    rwa [sign_pos (a := y - z.im) (sub_pos.2 hy'), sign_eq_one_iff, sub_pos] at hy

/-- The legs of a point of the kind of a node. -/
theorem IsKindAt.exists_hasLegs {g : Node} (h : IsKindAt S z g) (hz : z ∈ S) :
    (∃ x, HasLegs S z (𝓝[<] z.im) g.dom.length x) ∧
      ∃ x, HasLegs S z (𝓝[>] z.im) g.cod.length x := by
  cases g with
  | cup k => exact ⟨⟨fun _ => id, IsMinAt.hasLegs_below hz h _⟩, IsMinAt.hasLegs_above hz h⟩
  | cap k => exact ⟨IsMaxAt.hasLegs_below hz h, fun _ => id, IsMaxAt.hasLegs_above hz h _⟩
  | cross k l => exact IsCrossAt.exists_hasLegs h
  | dot b a j => exact ⟨⟨fun _ => id, IsVertexAt.hasLegs_below h _⟩, _, IsVertexAt.hasLegs_above h⟩

end Kinds

/-- A node of a foam, seen among the seams and dots. -/
theorem IsNodeAt.isKindAt (hF : F.IsLeftDirected κ N) (hd : (range F.dot).Finite) {g : Node}
    (h : F.IsNodeAt κ z g) : z ∈ F.trace ∧ IsKindAt F.trace z g := by
  have hS := hF.eventually_mem_trace hd z
  have hone : ∀ k, F.gap k z = 0 → (∀ l, l ≠ k → F.gap l z ≠ 0) → (∀ i, F.dot i ≠ z) →
      ∀ᶠ q in 𝓝 z, q ∈ F.trace ↔ F.gap k q = 0 := fun k hk hl hi => by
    filter_upwards [hS] with q hq
    rw [hq]
    constructor
    · rintro (⟨l, h₁, h₂⟩ | ⟨-, i, h₁⟩)
      · obtain rfl : l = k := by_contra fun h => hl l h h₁
        exact h₂
      · exact (hi i h₁).elim
    · exact fun h => .inl ⟨k, hk, h⟩
  cases g with
  | cup k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    obtain ⟨g, hg, hg₁, hg₂, hgS⟩ := exists_eventually_im_eq (hF.smooth k) h₀ h₁
      (right_ne_zero_of_mul h₂.ne)
    refine ⟨.inl ⟨k, h₀⟩, g, hg, hg₁, ?_, ?_⟩
    · rw [hg₂, neg_pos, div_neg_iff, ← mul_neg_iff]
      exact h₂
    · filter_upwards [hone k h₀ h₃ h₄, hgS] with q hq hq'
      rw [hq, hq']
  | cap k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    obtain ⟨g, hg, hg₁, hg₂, hgS⟩ := exists_eventually_im_eq (hF.smooth k) h₀ h₁
      (right_ne_zero_of_mul h₂.ne')
    refine ⟨.inl ⟨k, h₀⟩, g, hg, hg₁, ?_, ?_⟩
    · rw [hg₂, neg_lt_zero, div_pos_iff, ← mul_pos_iff]
      exact h₂
    · filter_upwards [hone k h₀ h₃ h₄, hgS] with q hq hq'
      rw [hq, hq']
  | cross k l =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    obtain ⟨g, hg, hg', hgS⟩ := exists_eventually_re_eq (hF.smooth k) h₀ h₂
    obtain ⟨f, hf, hf', hfS⟩ := exists_eventually_re_eq (hF.smooth l) h₁ h₃
    refine ⟨.inl ⟨k, h₀⟩, f, g, hf, hg, (hfS.self_of_nhds.1 h₁).symm, (hgS.self_of_nhds.1 h₀).symm,
      by rwa [hf', hg', neg_lt_neg_iff], ?_⟩
    filter_upwards [hS, hgS, hfS] with q hq hq' hq''
    rw [hq, ← hq', ← hq'']
    constructor
    · rintro (⟨m, h, h'⟩ | ⟨-, i, h⟩)
      · by_cases hk : m = k
        · exact .inr (hk ▸ h')
        · by_cases hl : m = l
          · exact .inl (hl ▸ h')
          · exact (h₅ m hk hl h).elim
      · exact (h₆ i h).elim
    · rintro (h | h)
      exacts [.inl ⟨l, h₁, h⟩, .inl ⟨k, h₀, h⟩]
  | dot b a j =>
    obtain ⟨h₀, i, h₁, -, -⟩ := h
    refine ⟨.inr ⟨i, h₁⟩, ?_⟩
    filter_upwards [hS] with q hq
    simpa [hq, h₀, cone, sub_eq_zero] using fun _ => ⟨i, h₁⟩

/-- The legs of a node. -/
theorem IsNodeAt.exists_hasLegs (hF : F.IsLeftDirected κ N) (hd : (range F.dot).Finite) {g : Node}
    (h : F.IsNodeAt κ z g) : z ∈ F.trace ∧ (∃ x, HasLegs F.trace z (𝓝[<] z.im) g.dom.length x) ∧
      ∃ x, HasLegs F.trace z (𝓝[>] z.im) g.cod.length x :=
  let ⟨hz, h⟩ := h.isKindAt hF hd
  ⟨hz, h.exists_hasLegs hz⟩

end FoamCat.SpaceFoam
