/-
A unitriangular block of a twisted triangle map.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.TwistedTriangle
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FloerAnalysis.TRI.MultiDiagramDomains
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unitriangular blocks of twisted triangle maps

If all rigid triangles between three generators vanish at a set where an odd number of them is
known to, and the weighted points lie in that set, their weights add up to one.  A matrix with
ones on the diagonal whose other entries follow a strict order has determinant one.

## Main results

* `FloerTheory.TorsionNonvanishing.det_eq_one_of_strictOrder`: unitriangular matrices.
* `FloerTheory.TorsionNonvanishing.triangleWeight_eq_one`: triangles that vanish at the points.
* `FloerTheory.TorsionNonvanishing.finsum_triangleWeight_eq_one`: a diagonal entry.
-/

open scoped Manifold
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Surgery (trianglesVanishingAt)

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- A matrix with ones on the diagonal whose other non-zero entries follow a strict order has
determinant one. -/
theorem det_eq_one_of_strictOrder {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (hM : ∀ i, M i i = 1) {r : ι → ι → Prop}
    (htrans : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a)
    (hzero : ∀ a b, a ≠ b → ¬ r b a → M a b = 0) : M.det = 1 := by
  classical
  set w : ι → ℕ := fun a => (Finset.univ.filter fun b => r b a).card with hw
  have hlt : ∀ a b, r b a → w b < w a := fun a b h => by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun e => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact htrans c b a hc h
    · have : b ∈ Finset.univ.filter fun c => r c b := e ▸ by simpa using h
      exact hirr b (by simpa using this)
  have ht : M.transpose.BlockTriangular w := fun a b hab => by
    rw [Matrix.transpose_apply]
    exact hzero b a (fun e => hab.ne (by rw [e])) fun h => (hlt b a h).asymm hab
  rw [← Matrix.det_transpose, ht.det]
  refine Finset.prod_eq_one fun m _ => ?_
  have : M.transpose.toSquareBlock w m = 1 := Matrix.ext fun a b => by
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    split_ifs with e
    · rw [e, hM]
    · refine hzero b.1 a.1 (fun h => e (Subtype.ext h.symm)) fun h => (hlt _ _ h).ne ?_
      exact a.2.trans b.2.symm
  rw [this, Matrix.det_one]

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N}

/-- A triangle that vanishes at the weighted points has weight one. -/
theorem triangleWeight_eq_one {K : ℂ → ∀ y : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) y}
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l} {L : ℕ}
    {p : Fin L → M.Surface} (hoff : ∀ a, p a ∉ ⋃ b, familySet M.curve b)
    (t : Weighted.Triangle (M.curve i) (M.curve j) (M.curve l) K x y v)
    (ht : ∀ a, IsTriangleMultiplicity (p a) t.1.1 0) {R : Type*} [CommRing R] (u : Fin L → R) :
    Weighted.triangleWeight u (M.curve i) (M.curve j) (M.curve l) p K t = 1 := by
  rw [Weighted.triangleWeight, Weighted.weight]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [Weighted.triangleExponent, exponentOf_eq (n := fun _ => 0) (fun a' m => ?_) a]
  · simp
  · exact ⟨fun hm => (existsUnique_isTriangleMultiplicity (M.notMem_circle (hoff a') i)
      (M.notMem_circle (hoff a') j) (M.notMem_circle (hoff a') l) t.1.1).unique hm (ht a'),
      fun e => e ▸ ht a'⟩

/-- **A diagonal entry is one.** If every rigid triangle between three generators vanishes on `D`,
the classes of index zero are selected and those that vanish on `D` have oddly many triangles,
then the weights at points in `D` add up to one. -/
theorem finsum_triangleWeight_eq_one (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {K : ℂ → ∀ y : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) y}
    {P : ∀ x y v : SymmetricProductSpace M.Surface M.d, TriangleClass (torus (range ∘ M.curve i))
      (torus (range ∘ M.curve j)) (torus (range ∘ M.curve l)) x y v → Prop}
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l} {D : Set M.Surface}
    (hvanish : ∀ t : MinusTriangle.RigidTriangles (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) K x.1 y.1 v.1, ∀ w ∈ D, IsTriangleMultiplicity w t.1.1 0)
    (hP : ∀ e, IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) e 0 →
      P x.1 y.1 v.1 e)
    (hodd : Odd (trianglesVanishingAt M i j l K x.1 y.1 v.1 D).ncard)
    {L : ℕ} {p : Fin L → M.Surface} (hp : ∀ a, p a ∈ D)
    (hoff : ∀ a, p a ∉ ⋃ b, familySet M.curve b)
    {R : Type*} [CommRing R] [CharP R 2] (u : Fin L → R) :
    ∑ᶠ t : Selected (M.curve i) (M.curve j) (M.curve l) K P x y v,
      Weighted.triangleWeight u (M.curve i) (M.curve j) (M.curve l) p K t.1 = 1 := by
  set S := trianglesVanishingAt M i j l K x.1 y.1 v.1 D
  have huniq := fun e => Polygon.existsUnique_isTriangleIndex (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) (M.transverse i j hij)
    (M.transverse j l hjl) (M.transverse i l hil) (x := x.1) (y := y.1) (v := v.1) e
  let Φ : Selected (M.curve i) (M.curve j) (M.curve l) K P x y v → S := fun t =>
    ⟨t.1.2.1, t.1.1.1, hvanish t.1,
      fun μ => ⟨fun hμ => (huniq _).unique hμ t.1.1.2, fun e => e ▸ t.1.1.2⟩, t.1.2.2⟩
  have hΦ : Bijective Φ := by
    refine ⟨fun t t' e => ?_, fun w => ?_⟩
    · obtain ⟨⟨⟨e₁, he₁⟩, u₁, hu₁⟩, hP₁⟩ := t
      obtain ⟨⟨⟨e₂, he₂⟩, u₂, hu₂⟩, hP₂⟩ := t'
      obtain rfl : u₁ = u₂ := congrArg Subtype.val e
      obtain rfl : e₁ = e₂ := hu₁.2.1.symm.trans hu₂.2.1
      rfl
    · obtain ⟨w, e, -, hi, hw⟩ := w
      exact ⟨⟨⟨⟨e, (hi 0).2 rfl⟩, w, hw⟩, hP e ((hi 0).2 rfl)⟩, rfl⟩
  have hS : S.Finite := finite_of_ncard_ne_zero hodd.pos.ne'
  have := hS.to_subtype
  have := Finite.of_injective Φ hΦ.1
  have := Fintype.ofFinite (Selected (M.curve i) (M.curve j) (M.curve l) K P x y v)
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun t _ =>
    triangleWeight_eq_one hoff t.1 (fun a => hvanish t.1 _ (hp a)) u,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_eq_of_bijective Φ hΦ,
    Nat.card_coe_set_eq, nsmul_one]
  obtain ⟨m, hm⟩ := hodd
  rw [hm]
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]

end FloerTheory.TorsionNonvanishing

end
