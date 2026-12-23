/-
The products with cycles commute with the actions of loops up to homotopy.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.CornerMaps
import Canon.Lemmas.FurtherTheory.RibbonMaps.DerivedCorners
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.PointTriangles
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.HasLevelEnds

/-!
# Products with cycles and loops

The points beside the crossings of a loop with a family of circles weigh the discs of the pairs with
that family, and they pair off in the regions of the other pairs.  So by the derivative of the
Leibniz rule the map of triangles with a cycle in one corner commutes with the actions of the loop,
up to the homotopy of the weighted triangles (Ozsváth and Szabó, *Holomorphic triangles and
invariants for smooth four-manifolds*, Section 2.3).

## Main results

* `FurtherTheory.RibbonMaps.natCast_card_glue_eq_zero`: broken triangles are evenly many.
* `FurtherTheory.RibbonMaps.convolve_loopTriangles`: the derivative of the Leibniz rule.
* `FurtherTheory.RibbonMaps.convolve_rightProduct_loopDiscs`,
  `FurtherTheory.RibbonMaps.convolve_leftProduct_loopDiscs`: the homotopies.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FurtherTheory.TriangleLevels FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.RibbonMaps

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1) (m : Fin D.k)

include hij hjl hil hp hp' hJij hJjl hJil hK hk m

/-- **The broken triangles over a class are evenly many**, at regular paths and a regular family. -/
theorem natCast_card_glue_eq_zero {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (ψ : D.TriClass x y v) :
    (Nat.card {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v t = ψ} : ZMod 2) = 0 := by
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' hJij
    hJjl hJil hindex hK g he le_rfl
  obtain ⟨-, T, -, hfam⟩ := id hK
  have hi := D.isCurveFamily_curve i
  have hj := D.isCurveFamily_curve j
  have hl := D.isCurveFamily_curve l
  have hab := D.transverse i j hij
  have hbc := D.transverse j l hjl
  have hac := D.transverse i l hil
  rcases finite_or_infinite {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v t = ψ} with hfin | hinf
  swap
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero]
  rcases isEmpty_or_nonempty {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v t = ψ} with he₀ | ⟨⟨t₀, ht₀⟩⟩
  · rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have hψ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 1 := by
    rw [← ht₀]
    rcases t₀ with ((t | t) | t)
    · exact Polygon.isTriangleIndex_spliceFirst hi hj hl hab hbc hac t.2.1.1.2 t.2.2.1.2
    · exact Polygon.isTriangleIndex_spliceSecond hi hj hl hab hbc hac t.2.1.1.2 t.2.2.1.2
    · exact Polygon.isTriangleIndex_spliceThird hi hj hl hab hbc hac t.2.1.1.2 t.2.2.1.2
  obtain ⟨n, hn, hnu⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ψ
  obtain ⟨C, hC⟩ := Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam g ψ
  have hb : ∀ m' r, IsTriangleMultiplicity (D.w m') ψ r → r ≤ (n.toNat : ℤ) := fun m' r hr => by
    obtain rfl := Subsingleton.elim m' m
    exact (hnu r hr).trans_le (Int.self_le_toNat n)
  exact Δ.natCast_card_glue_eq_zero hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK he hψ
    fun u hu => hcharts x y v (fun _ => ψ) u n.toNat C hu (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ => hb)
      fun a => hC (u a) (hu a)

variable {ι : Type*} [Fintype ι] {P : ι → D.Surface} (hP : ∀ a, P a ∉ ⋃ b, familySet D.curve b)

include hP

/-- **The derivative of the Leibniz rule** along finitely many points, at three corners. -/
theorem convolve_loopTriangles {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hat : LevelEndsAt (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l) (J i l) K x y v)
    (n : ℤ) :
    convolve (loopDiscs (D.curve i) (D.curve j) (D.w m) P (J i j))
          (fun x' v => triangles m K x' y v) x v n +
        convolve (discs m (J i j)) (fun x' v => loopTriangles (D.curve i) (D.curve j) (D.curve l)
          (D.w m) P K x' y v) x v n +
        (convolve (loopDiscs (D.curve j) (D.curve l) (D.w m) P (J j l))
            (fun y' v => triangles m K x y' v) y v n +
          convolve (discs m (J j l)) (fun y' v => loopTriangles (D.curve i) (D.curve j) (D.curve l)
            (D.w m) P K x y' v) y v n) =
      convolve (fun x v' => loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) P K x y v')
          (discs m (J i l)) x v n +
        convolve (fun x v' => triangles m K x y v')
          (loopDiscs (D.curve i) (D.curve l) (D.w m) P (J i l)) x v n := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have hoff : ∀ a k, P a ∉ range (D.curve i k) ∧ P a ∉ range (D.curve j k) ∧
      P a ∉ range (D.curve l k) := fun a k =>
    ⟨D.notMem_circle (hP a) i k, D.notMem_circle (hP a) j k, D.notMem_circle (hP a) l k⟩
  have key := fun a => convolve_pointTriangles (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    hat (hoff a) (natCast_card_glue_eq_zero Δ hij hjl hil hp hp' hJij hJjl hJil hK hk m) n
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (convolve_sum_left _ _ _ _ _)
    (convolve_sum_right _ _ _ _ _)) (congrArg₂ (· + ·) (convolve_sum_left _ _ _ _ _)
      (convolve_sum_right _ _ _ _ _))).trans (Eq.trans ?_ (congrArg₂ (· + ·)
        (convolve_sum_left _ _ _ _ _) (convolve_sum_right _ _ _ _ _)).symm)
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => key a

/-- **The product with a cycle from the right commutes with the points up to homotopy**, where they
have no weight on the discs from the cycle. -/
theorem convolve_rightProduct_loopDiscs (θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (hθ : ∀ y' (k : ℤ), k ≤ 0 →
      θ.sum (fun y r => r * discs m (J j l) y.1 y' ((y.2 : ℤ) - k)) = 0)
    (hmid : ∀ y ∈ θ.support, ∀ y' n,
      loopDiscs (D.curve j) (D.curve l) (D.w m) P (J j l) y.1 y' n = 0)
    {x : D.Generator i j} {v : D.Generator i l}
    (hat : ∀ y ∈ θ.support, LevelEndsAt (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l)
      (J i l) K x y.1 v) (n : ℤ) :
    convolve (loopDiscs (D.curve i) (D.curve j) (D.w m) P (J i j)) (rightProduct m K θ) x v n +
      convolve (rightProduct m K θ) (loopDiscs (D.curve i) (D.curve l) (D.w m) P (J i l)) x v n +
      convolve (discs m (J i j)) (FloerTheory.TriangleEdges.cornerSum (loopTriangles (D.curve i)
        (D.curve j) (D.curve l) (D.w m) P K) θ) x v n +
      convolve (FloerTheory.TriangleEdges.cornerSum (loopTriangles (D.curve i) (D.curve j)
        (D.curve l) (D.w m) P K) θ) (discs m (J i l)) x v n = 0 := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨-, T, -, hfam⟩ := id hK
  exact convolve_cornerSum_derived (c := triangles m K)
    (e := loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) P K) (dX := discs m (J i j))
    (A := loopDiscs (D.curve i) (D.curve j) (D.w m) P (J i j)) (dY := discs m (J j l))
    (B := loopDiscs (D.curve j) (D.curve l) (D.w m) P (J j l)) (dV := discs m (J i l))
    (C := loopDiscs (D.curve i) (D.curve l) (D.w m) P (J i l)) θ
    (fun x y v n => triangles_of_neg hK m x y v)
    (fun x y v n => loopTriangles_of_neg fun t n hn => (Δ.multiplicity_nonneg_of_triangle hfam t.2.2
      (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) hn).1)
    (fun x x' n => DiscLevels.count_of_neg x x')
    (fun x x' n => loopDiscs_of_neg (Δ.disc_nonneg_basepoint m hij hJij.path x x'))
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
    (fun x x' n => loopDiscs_of_neg (Δ.disc_nonneg_basepoint m hil hJil.path x x'))
    hmid hθ (fun y hy n => convolve_loopTriangles Δ hij hjl hil hp hp' hJij hJjl hJil hK hk m hP
      (hat y hy) n) n

/-- **The product with a cycle from the left commutes with the points up to homotopy**, where they
have no weight on the discs from the cycle. -/
theorem convolve_leftProduct_loopDiscs (θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (hθ : ∀ x' (k : ℤ), k ≤ 0 →
      θ.sum (fun x r => r * discs m (J i j) x.1 x' ((x.2 : ℤ) - k)) = 0)
    (hmid : ∀ x ∈ θ.support, ∀ x' n,
      loopDiscs (D.curve i) (D.curve j) (D.w m) P (J i j) x.1 x' n = 0)
    {y : D.Generator j l} {v : D.Generator i l}
    (hat : ∀ x ∈ θ.support, LevelEndsAt (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l)
      (J i l) K x.1 y v) (n : ℤ) :
    convolve (loopDiscs (D.curve j) (D.curve l) (D.w m) P (J j l)) (leftProduct m K θ) y v n +
      convolve (leftProduct m K θ) (loopDiscs (D.curve i) (D.curve l) (D.w m) P (J i l)) y v n +
      convolve (discs m (J j l)) (FloerTheory.TriangleEdges.cornerSum (fun y x v =>
        loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) P K x y v) θ) y v n +
      convolve (FloerTheory.TriangleEdges.cornerSum (fun y x v => loopTriangles (D.curve i)
        (D.curve j) (D.curve l) (D.w m) P K x y v) θ) (discs m (J i l)) y v n = 0 := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨-, T, -, hfam⟩ := id hK
  exact convolve_cornerSum_derived (c := fun y x v => triangles m K x y v)
    (e := fun y x v => loopTriangles (D.curve i) (D.curve j) (D.curve l) (D.w m) P K x y v)
    (dX := discs m (J j l)) (A := loopDiscs (D.curve j) (D.curve l) (D.w m) P (J j l))
    (dY := discs m (J i j)) (B := loopDiscs (D.curve i) (D.curve j) (D.w m) P (J i j))
    (dV := discs m (J i l)) (C := loopDiscs (D.curve i) (D.curve l) (D.w m) P (J i l)) θ
    (fun y x v n => triangles_of_neg hK m x y v)
    (fun y x v n => loopTriangles_of_neg fun t n hn => (Δ.multiplicity_nonneg_of_triangle hfam t.2.2
      (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) hn).1)
    (fun x x' n => DiscLevels.count_of_neg x x')
    (fun x x' n => loopDiscs_of_neg (Δ.disc_nonneg_basepoint m hjl hJjl.path x x'))
    (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
    (fun x x' n => loopDiscs_of_neg (Δ.disc_nonneg_basepoint m hil hJil.path x x'))
    hmid hθ (fun x hx n => ((add_comm _ _).trans (convolve_loopTriangles Δ hij hjl hil hp hp' hJij
      hJjl hJil hK hk m hP (hat x hx) n))) n

end FurtherTheory.RibbonMaps

end
