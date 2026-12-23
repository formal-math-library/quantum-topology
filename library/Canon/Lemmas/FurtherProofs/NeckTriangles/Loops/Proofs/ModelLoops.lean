/-
Triangles of a triple stabilised with thin circles differ by loops.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TwoTorsionCorners
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.Proofs.TorsionGuards
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinAdmissible
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelAdmissible
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelPeriodic

/-!
# Triangles of a triple with a thin circle

Let two families of a triple have the same windings, and stabilise it with the circles of a thin
triple, so that a thin circle joins one of them, the dual circle the other one and the second thin
circle the remaining family.  Periodic domains of the two families jump across the old circles of
the first one as often as one likes, and periodic domains of the thin pair across its thin circle.
So triangles with torsion corners at this family differ by loops.

## Main results

* `FurtherProofs.NeckTriangles.exists_periodicDomains_thinCircles`: the domains.
* `FurtherProofs.NeckTriangles.hasCornerLoops_thinCircles`,
  `FurtherProofs.NeckTriangles.hasCornerLoops_thinCircles_first`: the loops.
* `FurtherProofs.NeckTriangles.isProductSetting_thinCircles`,
  `FurtherProofs.NeckTriangles.isProductSetting_thinCircles_first`: the settings of the triangle
  maps.
-/

open Set Metric Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerTheory.AbsoluteGrading
open FurtherTheory.FloerNaturality
open HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerNaturality

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {h R : ℝ} {q : Fin 3 → ℂ}

/-- **Periodic domains with given jumps** across a family with a thin circle: one of the thin pair
for the jump across this circle, and one of two families with the same windings for the others. -/
theorem exists_periodicDomains_thinCircles (hk : D.k = 1) (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (hq : IsThinMarking h q R) {a b : Fin 3} (hab : a ≠ b) (hb : 2 ≠ b)
    (hspan : windingSpan (range (range ∘ D.curve 2)) = windingSpan (range (range ∘ D.curve b)))
    (θ : D.Generator 2 b) (hspan' : windingSpan (range (range ∘ (thinDiagram h0 h1 hq).curve a)) =
      windingSpan (range (range ∘ (thinDiagram h0 h1 hq).curve b)))
    (θ' : (thinDiagram h0 h1 hq).Generator a b) (p : Fin (D.d + 1) → ℤ) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem
    ∃ (r s : Fin (D.d + 1) → ℤ) (P P' : M.Surface → ℤ), r + s = p ∧
      IsPeriodicDomain univ (circleSet (M.curve a)) (circleSet (M.curve b)) (range M.w) P ∧
      IsPeriodicDomain univ (circleSet (M.curve 2)) (circleSet (M.curve b)) (range M.w) P' ∧
      (∀ k t, (∀ n, M.curve b k (Circle.exp t) ∉ range (M.curve a n)) →
        HasJump P (M.curve b k) t (r k)) ∧
      ∀ k t, (∀ n, M.curve b k (Circle.exp t) ∉ range (M.curve 2 n)) →
        HasJump P' (M.curve b k) t (s k) := by
  intro M
  obtain ⟨P, hP, hPj⟩ := exists_periodicDomain rfl hspan' θ' fun _ => p (Fin.last _)
  obtain ⟨P', hP', hPj'⟩ := exists_periodicDomain hk hspan θ fun k => p k.castSucc
  have hzero : ∀ {X : Type} [TopologicalSpace X] {A B b : Set X},
      IsPeriodicDomain univ A B b (0 : X → ℤ) := SpinAdmissible.isPeriodicDomain_zero
  have hδ := (thinCircles h0 h1 hq).isTorusSystem
  have hi := disjoint_circleSet hdis hδ
  have hPc : ∀ y ∈ (torusCoordinates.coord 0).source, P y = 0 := fun y hy =>
    (eq_of_isPeriodicDomain hP (isPreconnected_coord_source torusCoordinates_target) (hi a).2
      (hi b).2 (torusCoordinates.point_mem 0) hy).trans (hP.2.1 _ ⟨0, rfl⟩)
  have hPc' : ∀ p ∈ (c.coord 0).source, P' p = P' (c.point 0) := fun p hp =>
    eq_of_isPeriodicDomain hP' (isPreconnected_coord_source hc) (hi 2).1 (hi b).1 (c.point_mem 0) hp
  refine ⟨Fin.snoc (α := fun _ => ℤ) 0 (p (Fin.last _)),
    Fin.snoc (α := fun _ => ℤ) (fun k => p k.castSucc) 0, handleDomain (D := D.pair a b hab) c 0 P,
    handleDomain (D := D.pair 2 b hb) c P' 0, funext fun k => ?_,
    isPeriodicDomain_handleDomain hc hdis _ hab hzero hP,
    isPeriodicDomain_handleDomain hc hdis _ hb hP' hzero,
    hasJump_handleDomain hc hdis hδ hab (fun _ _ => rfl) hPc (fun _ _ _ => hasJump_const 0)
      fun t ht => hPj 0 t fun _ => ht,
    hasJump_handleDomain hc hdis hδ hb hPc' (fun _ _ => rfl) hPj' fun _ _ => hasJump_const 0⟩
  change (Fin.snoc (α := fun _ => ℤ) (0 : Fin D.d → ℤ) (p (Fin.last _)) : Fin (D.d + 1) → ℤ) k +
    (Fin.snoc (α := fun _ => ℤ) (fun k => p k.castSucc) 0 : Fin (D.d + 1) → ℤ) k = p k
  induction k using Fin.lastCases with
  | last => simp
  | cast k => simp

/-- **Triangles with torsion corners** at the middle family differ by loops. -/
theorem hasCornerLoops_thinCircles (hk : D.k = 1) (m : Fin D.k)
    (hspan : windingSpan (range (range ∘ D.curve 2)) = windingSpan (range (range ∘ D.curve 1)))
    (θ : D.Generator 1 2) (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem
    ∀ {x : M.Generator 0 1} {y : M.Generator 1 2} {v : M.Generator 0 2},
      IsTorsionGenerator (range ∘ M.curve 0) (range ∘ M.curve 1) (M.w m) x →
      IsTorsionGenerator (range ∘ M.curve 1) (range ∘ M.curve 2) (M.w m) y →
      HasCornerLoops (blockDomains M univ) x y v := by
  intro M x y v hx hy
  refine hasCornerLoops_of_domains m (by decide) (by decide) (by decide) le_rfl hx hy
    fun (p : Fin (D.d + 1) → ℤ) => ?_
  obtain ⟨r, s, P, P', hp, hP, hP', hr, hs⟩ := exists_periodicDomains_thinCircles (hc := hc)
    (hdis := hdis) hk h0 h1 hq (a := 0) (b := 1) (by decide) (by decide) hspan ⟨θ.1, θ.2.symm⟩
    (windingSpan_thinDiagram h0 h1 hq) (nonempty_generator_thinDiagram h0 h1 hq).some p
  exact ⟨r, s, P, P', hp, hP, isPeriodicDomain_swap hP', hr, hs⟩

/-- **Triangles with torsion corners** at the first family, in the cyclic order. -/
theorem hasCornerLoops_thinCircles_first (hk : D.k = 1) (m : Fin D.k)
    (hspan : windingSpan (range (range ∘ D.curve 2)) = windingSpan (range (range ∘ D.curve 0)))
    (θ : D.Generator 2 0) (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem
    ∀ {x : M.Generator 2 0} {y : M.Generator 0 1} {v : M.Generator 2 1},
      IsTorsionGenerator (range ∘ M.curve 2) (range ∘ M.curve 0) (M.w m) x →
      IsTorsionGenerator (range ∘ M.curve 0) (range ∘ M.curve 1) (M.w m) y →
      HasCornerLoops (blockDomains M univ) x y v := by
  intro M x y v hx hy
  refine hasCornerLoops_of_domains m (by decide) (by decide) (by decide) le_rfl hx hy
    fun (p : Fin (D.d + 1) → ℤ) => ?_
  have y₀ := (nonempty_generator_thinDiagram h0 h1 hq).some
  obtain ⟨r, s, P, P', hp, hP, hP', hr, hs⟩ := exists_periodicDomains_thinCircles (hc := hc)
    (hdis := hdis) hk h0 h1 hq (a := 1) (b := 0) (by decide) (by decide) hspan θ
    (windingSpan_thinDiagram h0 h1 hq).symm ⟨y₀.1, y₀.2.symm⟩ p
  exact ⟨s, r, P', P, (add_comm s r).trans hp, hP', isPeriodicDomain_swap hP, hs, hr⟩

/-- Torsion generators have guards and antichains on the model of an admissible triple, when the
triangles with torsion corners differ by loops. -/
theorem isProductSetting_model (hk : D.k = 1) (m : Fin D.k) (hD : D.IsAdmissible) (h0 : 0 < h)
    (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
    (Δ : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem))
    (f₁ f₂ f : Flavour) {i j l : Fin 3} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem
    (∀ x ∈ torsionGenerators M m i j, ∀ y ∈ torsionGenerators M m j l,
      ∀ v ∈ torsionGenerators M m i l, HasCornerLoops (blockDomains M univ) x y v) →
    IsProductSetting M m f₁ f₂ f (torsionGenerators M m i j) (torsionGenerators M m j l)
      (torsionGenerators M m i l) := by
  intro M hloops
  have hM : M.IsAdmissible := isAdmissible_modelMultiDiagram hc hdis _ hD
    (isAdmissible_thinDiagram h0 h1 hq)
  have g := fun {i j : Fin 3} (hij : i ≠ j) W =>
    hasDomainGuard_of_isAdmissible (D := M) hk m hij hM le_rfl W (subset_refl _)
  have hd := fun {i j : Fin 3} (hij : i ≠ j) f => isDiscSetting_of_hasDomainGuard (D := M) (f := f)
    hij (isClassClosed_torsionGenerators (D := M) m hij) (g hij _) fun _ => g hij _
  exact isProductSetting_of_loops Δ hk hij hjl hil (hd _ f₁) (hd _ f₂)
    (isClassClosed_torsionGenerators (D := M) m _) (g hil _) (fun _ => g hil _) hloops

/-- **The setting of the maps** with a torsion corner at the middle family. -/
theorem isProductSetting_thinCircles (hk : D.k = 1) (m : Fin D.k) (hD : D.IsAdmissible)
    (hspan : windingSpan (range (range ∘ D.curve 2)) = windingSpan (range (range ∘ D.curve 1)))
    (θ : D.Generator 1 2) (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
    (Δ : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem))
    (f₁ f₂ f : Flavour) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem
    IsProductSetting M m f₁ f₂ f (torsionGenerators M m 0 1) (torsionGenerators M m 1 2)
      (torsionGenerators M m 0 2) :=
  isProductSetting_model hk m hD h0 h1 hq Δ f₁ f₂ f (by decide) (by decide) (by decide)
    fun _ hx _ hy _ _ => hasCornerLoops_thinCircles hk m hspan θ h0 h1 hq hx hy

/-- **The setting of the maps** with a torsion corner at the first family, in the cyclic order. -/
theorem isProductSetting_thinCircles_first (hk : D.k = 1) (m : Fin D.k) (hD : D.IsAdmissible)
    (hspan : windingSpan (range (range ∘ D.curve 2)) = windingSpan (range (range ∘ D.curve 0)))
    (θ : D.Generator 2 0) (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
    (Δ : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem))
    (f₁ f₂ f : Flavour) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hq).isTorusSystem
    IsProductSetting M m f₁ f₂ f (torsionGenerators M m 2 0) (torsionGenerators M m 0 1)
      (torsionGenerators M m 2 1) :=
  isProductSetting_model hk m hD h0 h1 hq Δ f₁ f₂ f (by decide) (by decide) (by decide)
    fun _ hx _ hy _ _ => hasCornerLoops_thinCircles_first hk m hspan θ h0 h1 hq hx hy

end FurtherProofs.NeckTriangles

end
