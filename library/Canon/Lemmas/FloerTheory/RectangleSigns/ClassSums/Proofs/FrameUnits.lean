/-
Lemmas only: the values of the configurations at a framed quadruple are units.
-/
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.QuadrupleSystems
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FramedOrientation
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Proofs.Units

/-!
# Unit values at a framed quadruple

A system of signs for all generic ends orients the rectangles of a plumbed family above the height
a fifth in each of the four frames.  So with transported signs of the discs and triangles and units
of the corners the values of the class sums are units over each class up to the truncation
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.isUnit_configurationSign_frameOrientation`: the units.
-/

open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsSignSystem)
open FloerTheory.SignedRectangles
open FloerTheory.InfinityPrime (pathSystem tamedFamilies mem_tamedFamilies)
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (SignFunction IsNormalised)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ℝ≥0∞) ≤ 4)]

section Quadruple

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M)
  {J : Fin 4 → Fin 4 → M.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hgood : ∀ a b (h : a < b), Δ.IsGoodPath 4 a b h.ne (J a b))
  {F : FramedQuadruple (d := M.d) (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
    (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3))} (hF : F.ExtendsLocally)
  {s : (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d}
  (hs : IsSignSystem s) (hins : IsNormalised s)
  {sgnR : (Fin 4 → Fin M.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps M.d) → RectangleBorder M.d hH → ℤ}
  (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgnR φ))
  {L₁ L₂ L₃ L₄ : M.FamilyOn} (hL₁ : Δ.IsRegularFamily 4 J 0 1 2 L₁)
  (hL₂ : Δ.IsRegularFamily 4 J 0 2 3 L₂) (hL₃ : Δ.IsRegularFamily 4 J 1 2 3 L₃)
  (hL₄ : Δ.IsRegularFamily 4 J 0 1 3 L₄)
  (o012 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.1)
    (pathSystem Δ hs hins (by decide) hF.1.2.1) (pathSystem Δ hs hins (by decide) hF.1.2.2)
    (J 0 1) (J 1 2) (J 0 2) (tamedFamilies M 0 1 2) ∅)
  (o023 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.2.2)
    (pathSystem Δ hs hins (by decide) hF.2.1.2.1) (pathSystem Δ hs hins (by decide) hF.2.1.2.2)
    (J 0 2) (J 2 3) (J 0 3) (tamedFamilies M 0 2 3) ∅)
  (o123 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.2.1)
    (pathSystem Δ hs hins (by decide) hF.2.1.2.1) (pathSystem Δ hs hins (by decide) hF.2.2)
    (J 1 2) (J 2 3) (J 1 3) (tamedFamilies M 1 2 3) ∅)
  (o013 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.1)
    (pathSystem Δ hs hins (by decide) hF.2.2) (pathSystem Δ hs hins (by decide) hF.2.1.2.2)
    (J 0 1) (J 1 3) (J 0 3) (tamedFamilies M 0 1 3) ∅)
  {β : ℕ} {ς : ℝ → ℝ} {T a b : ℝ} {Jr : RectangleFields M.Surface M.d}
  (hPl : IsRegularPlumbing Δ 4 0 1 2 3 J L₁ L₂ L₃ L₄ β ς T a b Jr)
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {ε₁ ε₂ ε₃ : M.Generator 0 1 → M.Generator 0 3 → ℤ}
  (hε₁ : ∀ x v, IsUnit (ε₁ x v)) (hε₂ : ∀ x v, IsUnit (ε₂ x v)) (hε₃ : ∀ x v, IsUnit (ε₃ x v))
  {η : M.Generator 0 1 → M.Generator 1 2 → M.Generator 2 3 → M.Generator 0 3 → ℤ}
  (hη : ∀ x y z v, IsUnit (η x y z v))
  {k₂ k₂' : M.Generator 0 1 → M.Generator 1 2 → M.Generator 0 3 → ℤ}
  (hk₂ : ∀ x y v, IsUnit (k₂ x y v)) (hk₂' : ∀ x y v, IsUnit (k₂' x y v))
  {k₃ k₃' : M.Generator 0 1 → M.Generator 2 3 → M.Generator 0 3 → ℤ}
  (hk₃ : ∀ x z v, IsUnit (k₃ x z v)) (hk₃' : ∀ x z v, IsUnit (k₃' x z v))
  {μ : M.Generator 0 1 → ℤ} (hμ : ∀ x, IsUnit (μ x))

include hJ hgood hsys hL₁ hL₂ hL₃ hL₄ hPl hε₁ hε₂ hε₃ hη hk₂ hk₂' hk₃ hk₃' hμ

/-- **The values over a class at a framed quadruple are units**: the unit clause of the signs in
the frames, for transported signs. -/
theorem isUnit_configurationSign_frameOrientation [Subsingleton (Fin M.k)] (m : Fin M.k)
    {x : M.Generator 0 1} {v : M.Generator 0 3} {k : M.RectClass x θ θ' v}
    (hkβ : ∀ r, HasRectangleWinding (M.w m) k r → r ≤ (β : ℤ))
    (t : Weighted.RectangleConfigurations (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3)
      (J 0 1) (J 1 2) (J 2 3) (J 0 3) L₁ L₂ L₃ L₄ Jr x θ θ' v)
    (ht : Weighted.rectangleGlue (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3)
      (J 0 1) (J 1 2) (J 2 3) (J 0 3) L₁ L₂ L₃ L₄ Jr (x := x) (y := θ) (z := θ') (v := v) t = k) :
    IsUnit (configurationSign
      (fun x y t => (pathSystem Δ hs hins (by decide) hF.1.1).diskSign (x := x) (y := y)
        (J 0 1) t.1.1 t.2.1)
      (fun x y t => (pathSystem Δ hs hins (by decide) hF.1.2.1).diskSign (x := x) (y := y)
        (J 1 2) t.1.1 t.2.1)
      (fun x y t => (pathSystem Δ hs hins (by decide) hF.2.1.2.1).diskSign (x := x) (y := y)
        (J 2 3) t.1.1 t.2.1)
      (fun x y t => (pathSystem Δ hs hins (by decide) hF.2.1.2.2).diskSign (x := x) (y := y)
        (J 0 3) t.1.1 t.2.1)
      (fun x y v t => o012.triangleSign (x := x) (y := y) (v := v) L₁ t.1.1 t.2.1)
      (fun x y v t => o023.triangleSign (x := x) (y := y) (v := v) L₂ t.1.1 t.2.1)
      (fun x y v t => o123.triangleSign (x := x) (y := y) (v := v) L₃ t.1.1 t.2.1)
      (fun x y v t => o013.triangleSign (x := x) (y := y) (v := v) L₄ t.1.1 t.2.1)
      (cornerValue (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr
        (fun x y z v => frameOrientation Jr F sgnR x.1 y.1 z.1 v.1 0)
        (fun x y z v => frameOrientation Jr F sgnR x.1 y.1 z.1 v.1 1)
        (fun x y z v => frameOrientation Jr F sgnR x.1 y.1 z.1 v.1 2)
        (fun x y z v => frameOrientation Jr F sgnR x.1 y.1 z.1 v.1 3)
        ε₁ ε₂ ε₃ θ θ' η k₂ k₂' k₃ k₃')
      (fun _ => 1) (fun _ _ => 1) μ x θ θ' v t) := by
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J 0 1, J 1 2, J 2 3, J 0 3] c) := fun c => by fin_cases c <;> exact hJ _ _
  have ho := fun x y z v R => isRectangleOrientation_frameOrientation Δ h01.ne h12.ne h23.ne h03.ne
    hP hPl.family.moved (he 0 1 h01.ne) hF hsys (x := x) (y := y) (z := z) (v := v) R
  have hpath := fun a b (h : a < b) => (hgood a b h).toIsRegularPath
  exact isUnit_configurationSign_cornerValue h01 h12 h23 hPl
    (fun x y z v R _ _ => (ho x y z v R).1) (fun x y z v R _ _ => (ho x y z v R).2.1)
    (fun x y z v R _ _ => (ho x y z v R).2.2.1) (fun x y z v R _ _ => (ho x y z v R).2.2.2)
    hε₁ hε₂ hε₃ θ θ' hη hk₂ hk₂' hk₃ hk₃' hJ (fun _ _ t => isUnit_diskSign hgood h01 _ t)
    (fun _ _ t => isUnit_diskSign hgood h12 _ t) (fun _ _ t => isUnit_diskSign hgood h23 _ t)
    (fun _ _ t => isUnit_diskSign hgood h03 _ t)
    (fun _ _ _ t => isUnit_triangleSign hpath h01 h12 hL₁ o012 (mem_tamedFamilies Δ hL₁) t)
    (fun _ _ _ t => isUnit_triangleSign hpath h02 h23 hL₂ o023 (mem_tamedFamilies Δ hL₂) t)
    (fun _ _ _ t => isUnit_triangleSign hpath h12 h23 hL₃ o123 (mem_tamedFamilies Δ hL₃) t)
    (fun _ _ _ t => isUnit_triangleSign hpath h01 h13 hL₄ o013 (mem_tamedFamilies Δ hL₄) t)
    hμ m hkβ t ht

end Quadruple

end FloerTheory.RectangleSigns

end
