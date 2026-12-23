/-
The holonomy from one position of the feet straight to another.
-/
import Canon.Lemmas.Jacobi.StrandResolution.Algebra
import Canon.Lemmas.Jacobi.Strands.Symmetry.Radial
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.Jacobi.Strands.Symmetry.Reversal

/-!
# Segments of feet, and limits of series

The holonomy of the straight segment from feet `P` to feet `Q`, parametrised by `[0, 1]`: a part of
it is the segment of its ends, going back gives the inverse, and common translations and
homotheties change nothing.  A family of series tends to a series if, degree by degree, every
linear functional does; the limit is unique and products go to products.

## Main definitions

* `Jacobi.Strands.StrandSeries`: the series of diagrams on strands.
* `Jacobi.Strands.segment`: the holonomy of a segment.
* `Jacobi.Strands.TermTendsto`: convergence of series degree by degree.

## Main results

* `Jacobi.Strands.segment_part`, `Jacobi.Strands.segment_mul_segment`
* `Jacobi.Strands.segment_mul_symm`
* `Jacobi.Strands.segment_eq_one_of_radial`
* `Jacobi.Strands.TermTendsto.mul`, `Jacobi.Strands.TermTendsto.unique`
* `Jacobi.Strands.termTendsto_holonomy_ends`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ}

/-- The series of diagrams on `n` strands. -/
abbrev StrandSeries (n : ℕ) : Type 1 :=
  ↥(GradedCompletion (TangleSpace.degreePart ℝ (fun _ : Fin n => SiteKind.interval)))

/-- The holonomy of the segment of feet from `P` to `Q`. -/
def segment (P Q : Feet n) : StrandSeries n :=
  holonomy P (Q - P) 0 1

/-- **A part of a segment of feet is the segment of its ends.** -/
theorem segment_part (p v : Feet n) {a b : ℝ} (hab : a < b) :
    segment (p + a • v) (p + b • v) = holonomy p v a b := by
  have h : IsAffineMove p v (p + a • v) (p + b • v - (p + a • v)) 1 (b - a) a 0 0 := by
    constructor
    · exact one_pos
    · exact sub_pos.2 hab
    all_goals
      intro i j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
  have e := h.holonomy_eq 0 1
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at e
  exact e.symm

/-- A point on a segment splits it. -/
theorem segment_mul_segment (P Q : Feet n) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    segment P (P + a • (Q - P)) * segment (P + a • (Q - P)) Q = segment P Q := by
  have h0 : P + (0 : ℝ) • (Q - P) = P := by simp
  have h1 : P + (1 : ℝ) • (Q - P) = Q := by simp
  have e0 := segment_part P (Q - P) ha
  have e1 := segment_part P (Q - P) ha'
  rw [h0] at e0
  rw [h1] at e1
  rw [e0, e1]
  exact holonomy_mul P (Q - P) ha.le ha'.le

/-- **Going back gives the inverse.** -/
theorem segment_mul_symm (P Q : Feet n) : segment P Q * segment Q P = 1 := by
  have h0 : Q = P + (-1 : ℝ) • (P - Q) := by simp
  have h1 : P = P + (0 : ℝ) • (P - Q) := by simp
  have e := segment_part P (P - Q) (neg_one_lt_zero (R := ℝ))
  rw [← h0, ← h1] at e
  rw [e]
  have e' := holonomy_mul_reverse P (Q - P) (zero_le_one (α := ℝ))
  rwa [neg_sub, neg_zero] at e'

/-- A segment along a homothety with a translation has trivial holonomy. -/
theorem segment_eq_one_of_radial {P Q : Feet n} {μ : ℝ} {w : Fin 2 → ℝ}
    (h : ∀ i j, Q i j = μ * P i j + w j) : segment P Q = 1 :=
  holonomy_eq_one_of_radial (μ := μ - 1) (w := w)
    (fun i j => by simp only [Pi.sub_apply, h]; ring) 0 1

/-- The constant segment has trivial holonomy. -/
theorem segment_self (P : Feet n) : segment P P = 1 :=
  segment_eq_one_of_radial (μ := 1) (w := 0) fun i j => by simp

section Limit

variable {α : Type*} {l : Filter α} {f g : α → StrandSeries n} {x y : StrandSeries n}

/-- Convergence degree by degree, tested on linear functionals. -/
def TermTendsto (f : α → StrandSeries n) (l : Filter α) (x : StrandSeries n) : Prop :=
  ∀ (d : ℕ) (φ : Module.Dual ℝ (TangleSpace ℝ (fun _ : Fin n => SiteKind.interval))),
    Tendsto (fun c => φ (GradedCompletion.component _ d (f c))) l
      (𝓝 (φ (GradedCompletion.component _ d x)))

/-- A constant family tends to itself. -/
theorem termTendsto_const (x : StrandSeries n) : TermTendsto (fun _ : α => x) l x :=
  fun _ _ => tendsto_const_nhds

/-- Families that agree eventually have the same limits. -/
theorem TermTendsto.congr' (h : TermTendsto f l x) (e : ∀ᶠ c in l, f c = g c) :
    TermTendsto g l x :=
  fun d φ => (h d φ).congr' (e.mono fun _ hc => by rw [hc])

/-- Composition with a map of parameters. -/
theorem TermTendsto.comp {β : Type*} {m : Filter β} {k : β → α} (h : TermTendsto f l x)
    (hk : Tendsto k m l) : TermTendsto (f ∘ k) m x :=
  fun d φ => (h d φ).comp hk

/-- The limit is unique. -/
theorem TermTendsto.unique [l.NeBot] (h : TermTendsto f l x) (h' : TermTendsto f l y) : x = y :=
  GradedCompletion.ext fun d => sub_eq_zero.1 <|
    (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => by
      rw [map_sub, tendsto_nhds_unique (h d φ) (h' d φ), sub_self]

/-- A functional of a product of two members of finitely spanned spaces, in coordinates. -/
theorem tendsto_dual_mul {s : Finset (TangleSpace ℝ (fun _ : Fin n => SiteKind.interval))}
    {u v : α → TangleSpace ℝ (fun _ : Fin n => SiteKind.interval)}
    {u₀ v₀ : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval)}
    (hu : ∀ c, u c ∈ Submodule.span ℝ (s : Set _)) (hu₀ : u₀ ∈ Submodule.span ℝ (s : Set _))
    (hul : ∀ φ : Module.Dual ℝ _, Tendsto (fun c => φ (u c)) l (𝓝 (φ u₀)))
    (hvl : ∀ φ : Module.Dual ℝ _, Tendsto (fun c => φ (v c)) l (𝓝 (φ v₀)))
    (φ : Module.Dual ℝ (TangleSpace ℝ (fun _ : Fin n => SiteKind.interval))) :
    Tendsto (fun c => φ (u c * v c)) l (𝓝 (φ (u₀ * v₀))) := by
  classical
  set S := Submodule.span ℝ (s : Set (TangleSpace ℝ (fun _ : Fin n => SiteKind.interval))) with hS
  have : Module.Finite ℝ S := Module.Finite.span_of_finite ℝ s.finite_toSet
  set b := Module.finBasis ℝ S
  have hext : ∀ i, ∃ ψ : Module.Dual ℝ (TangleSpace ℝ (fun _ : Fin n => SiteKind.interval)),
      ∀ w : S, ψ w = b.repr w i := fun i => by
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (b.coord i)
    exact ⟨ψ, fun w => DFunLike.congr_fun hψ w⟩
  choose ψ hψ using hext
  have key : ∀ w ∈ S, ∀ z, φ (w * z) =
      ∑ i, ψ i w * φ ((b i : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval)) * z) := by
    intro w hw z
    have e := congrArg (Subtype.val) (b.sum_repr ⟨w, hw⟩)
    rw [Submodule.coe_sum] at e
    simp only [Submodule.coe_smul] at e
    conv_lhs => rw [← e, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, hψ i ⟨w, hw⟩]
  rw [key u₀ hu₀ v₀]
  refine (tendsto_finsetSum _ fun i _ => (hul (ψ i)).mul
    (hvl (φ ∘ₗ LinearMap.mulLeft ℝ (b i).1))).congr fun c => ?_
  exact (key (u c) (hu c) (v c)).symm

/-- Members of a degree part lie in one finitely spanned space. -/
theorem exists_finset_degreePart (d : ℕ) :
    ∃ s : Finset (TangleSpace ℝ (fun _ : Fin n => SiteKind.interval)),
      TangleSpace.degreePart ℝ (fun _ : Fin n => SiteKind.interval) d ≤
        Submodule.span ℝ (s : Set _) := by
  have := StrandChord.ChordAlgebra.finite_degreePart ℝ (Fin n) d
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg.1 this).map
    (StrandResolution.downEquiv ℝ (Fin n)).toLinearMap
  refine ⟨s, fun x hx => hs.ge ⟨_, StrandResolution.downEquiv_symm_mem_degreePart hx, ?_⟩⟩
  exact LinearEquiv.apply_symm_apply _ _

/-- **Products go to products.** -/
theorem TermTendsto.mul (hf : TermTendsto f l x) (hg : TermTendsto g l y) :
    TermTendsto (fun c => f c * g c) l (x * y) := by
  intro d φ
  simp only [GradedCompletion.component_mul, map_sum]
  refine tendsto_finsetSum _ fun p _ => ?_
  obtain ⟨s, hs⟩ := exists_finset_degreePart (n := n) p.1
  exact tendsto_dual_mul (fun c => hs (GradedCompletion.component_mem p.1 (f c)))
    (hs (GradedCompletion.component_mem p.1 x)) (hf p.1) (hg p.2) φ

/-- The holonomy is continuous in the ends of its interval. -/
theorem termTendsto_holonomy_ends (p v : Feet n) {A B : α → ℝ} {a b : ℝ}
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b)) :
    TermTendsto (fun c => holonomy p v (A c) (B c)) l (holonomy p v a b) := by
  intro d φ
  simp only [component_holonomy, holonomyTerm, map_sum, map_smul, smul_eq_mul]
  exact tendsto_finsetSum _ fun L _ => (((continuous_iterated (isDensityFamily_piece p v) L).tendsto
    (a, b)).comp (hA.prodMk_nhds hB)).mul_const _

/-- **Limits of iterated weights give limits of holonomies.** -/
theorem termTendsto_holonomy {p v : α → Feet n} {p₀ v₀ : Feet n} {A B : α → ℝ} {a b : ℝ}
    (h : ∀ L : List (Piece n), Tendsto (fun c => iterated (pieceDensity (p c) (v c))
      (pieceParameter (p c) (v c)) L (A c) (B c)) l
      (𝓝 (iterated (pieceDensity p₀ v₀) (pieceParameter p₀ v₀) L a b))) :
    TermTendsto (fun c => holonomy (p c) (v c) (A c) (B c)) l (holonomy p₀ v₀ a b) := by
  intro d φ
  simp only [component_holonomy, holonomyTerm, map_sum, map_smul, smul_eq_mul]
  exact tendsto_finsetSum _ fun L _ => (h L).mul_const _

end Limit

end Jacobi.Strands

end
