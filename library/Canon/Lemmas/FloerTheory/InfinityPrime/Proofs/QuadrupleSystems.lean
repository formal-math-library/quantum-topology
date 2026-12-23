/-
Lemmas only: the systems of orientations of a framed quadruple.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Nonempty
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Systems
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Laws
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.FramedQuadruple
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly

/-!
# The systems of orientations of a framed quadruple

The frames of a framed quadruple orient the disks of the six pairs at the paths of analytic data
and the triangles of the four triples at all tamed families, by transport to the complex
structure, with one system for each pair in both triples that contain it (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Definition 8.6 and
Lemma 8.7).

## Main definitions

* `FloerTheory.InfinityPrime.pathSystem`: the system of transported signs at the paths of a pair.

## Main results

* `FloerTheory.InfinityPrime.exists_triangleOrientation_sign`: the system of a framed triple, with
  its signs.
* `FloerTheory.InfinityPrime.exists_quadrupleSystems`: the four systems of a framed quadruple.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath IsSignSystem FramedTori orientationSign)
open FarFloer.ContactIndependence
open FarFloer.Signs

noncomputable section

namespace FloerTheory.InfinityPrime

section Triple

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ Tγ : Set X}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {F : FramedTriple (d := d) Tα Tβ Tγ}
  {P₁ P₂ P₃ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **The system of a framed triple**, with its signs: the transported signs of triangles make a
coherent system with those of disks on any tamed paths, at paths of which the first is tamed. -/
theorem exists_triangleOrientation_sign (hF : F.ExtendsLocally) (hs : IsSignSystem s)
    (hins : IsNormalised s) (hsgn : IsTriangleSignSystem s sgn)
    (h₁ : ∀ J ∈ P₁, IsTamedPath Tα Tβ J) (h₂ : ∀ J ∈ P₂, IsTamedPath Tβ Tγ J)
    (h₃ : ∀ J ∈ P₃, IsTamedPath Tα Tγ J) {Jab : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJab : IsTamedPath Tα Tβ Jab) (Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    ∃ O : TriangleOrientation (orientationOfSigns (P := P₁) hs hins hF.1 h₁)
        (orientationOfSigns (P := P₂) hs hins hF.2.1 h₂)
        (orientationOfSigns (P := P₃) hs hins hF.2.2 h₃) Jab Jbc Jac
        {K | IsTamedTriangleFamily Tα Tβ Tγ K} ∅,
      ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
        (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b,
        O.sign ψ K r b = triangleOrientationSign sgn F (x : X) y v K r b := by
  obtain ⟨o, ho⟩ := exists_triangleDeterminantOrientation hF hsgn.isModelSign
  exact ⟨.ofDegree o (isTriangleDegree_endParity hF hs hins ho (hasTriangleGlueLaws hF hs hsgn) h₁ h₂
    h₃ hJab Jbc Jac) fun _ hx => hx.elim, ho⟩

end Triple

section Diagram

variable {n : ℕ} {M : MultiDiagram n} (Δ : MultiAnalyticData M)

/-- The system of transported signs at the paths of a pair. -/
def pathSystem {s : (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d} (hs : IsSignSystem s)
    (hins : IsNormalised s) {a b : Fin n} (h : a ≠ b)
    {G : FramedTori (d := M.d) (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b))}
    (hG : G.ExtendsLocally) :
    CoherentOrientation {J : M.PathOn | (Δ.pairData a b h).IsPath J}
      (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b)) :=
  orientationOfSigns hs hins hG fun _ hJ => isTamedPath_of_isPath hJ

variable (M) in
/-- The tamed families of a triple. -/
abbrev tamedFamilies (a b c : Fin n) :
    Set (EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)) :=
  {K | IsTamedTriangleFamily (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b))
    (torus (range ∘ M.curve c)) K}

/-- A regular family is tamed. -/
theorem mem_tamedFamilies {p : ENNReal} [Fact (1 ≤ p)] {J : Fin n → Fin n → M.PathOn}
    {i j l : Fin n} {K : M.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) :
    K ∈ tamedFamilies M i j l := by
  obtain ⟨-, T, -, hfam⟩ := id hK
  have hang : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => M.curve a k (Circle.exp t) :=
    fun a k => (M.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  exact isTamedTriangleFamily_of_isTriangleFamily (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) (hang i) (hang j) (hang l) hfam

end Diagram

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M)
  {s : (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d}
  {sgn : (Fin M.d → ℝ) → (Fin M.d → ℝ) → (Fin M.d → ℝ) → SignFunction M.d}
  {F : RectangleSigns.FramedQuadruple (d := M.d) (torus (range ∘ M.curve 0))
    (torus (range ∘ M.curve 1)) (torus (range ∘ M.curve 2)) (torus (range ∘ M.curve 3))}

/-- **The systems of a framed quadruple**: with the six systems of the pairs, the transported
signs make coherent systems for the tamed families of its four triples at any paths. -/
theorem exists_quadrupleSystems (hF : F.ExtendsLocally) (hs : IsSignSystem s)
    (hins : IsNormalised s) (hsgn : IsTriangleSignSystem s sgn) {J : Fin 4 → Fin 4 → M.PathOn}
    (hJ : ∀ a b (h : a < b), (Δ.pairData a b h.ne).IsPath (J a b)) :
    ∃ (o012 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.1)
          (pathSystem Δ hs hins (by decide) hF.1.2.1) (pathSystem Δ hs hins (by decide) hF.1.2.2)
          (J 0 1) (J 1 2) (J 0 2) (tamedFamilies M 0 1 2) ∅)
      (o023 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.2.2)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.1)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.2)
          (J 0 2) (J 2 3) (J 0 3) (tamedFamilies M 0 2 3) ∅)
      (o123 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.2.1)
          (pathSystem Δ hs hins (by decide) hF.2.1.2.1) (pathSystem Δ hs hins (by decide) hF.2.2)
          (J 1 2) (J 2 3) (J 1 3) (tamedFamilies M 1 2 3) ∅)
      (o013 : TriangleOrientation (pathSystem Δ hs hins (by decide) hF.1.1)
          (pathSystem Δ hs hins (by decide) hF.2.2) (pathSystem Δ hs hins (by decide) hF.2.1.2.2)
          (J 0 1) (J 1 3) (J 0 3) (tamedFamilies M 0 1 3) ∅),
      (∀ x y v ψ K r b, o012.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.abc x.1 y.1 v.1 K r b) ∧
      (∀ x y v ψ K r b, o023.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.acd x.1 y.1 v.1 K r b) ∧
      (∀ x y v ψ K r b, o123.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.bcd x.1 y.1 v.1 K r b) ∧
      ∀ x y v ψ K r b, o013.sign (x := x) (y := y) (v := v) ψ K r b =
        triangleOrientationSign sgn F.abd x.1 y.1 v.1 K r b := by
  have ht : ∀ {a b : Fin 4} (h : a ≠ b) (P : M.PathOn), (Δ.pairData a b h).IsPath P →
      IsTamedPath (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b)) P :=
    fun _ _ hP => isTamedPath_of_isPath hP
  have key : ∀ {a b c : Fin 4} (hab : a < b) (hbc : b < c) (hac : a < c)
      (T : FramedTriple (d := M.d) (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b))
        (torus (range ∘ M.curve c))) (hT : T.ExtendsLocally),
      ∃ O : TriangleOrientation (pathSystem Δ hs hins hab.ne hT.1)
          (pathSystem Δ hs hins hbc.ne hT.2.1) (pathSystem Δ hs hins hac.ne hT.2.2)
          (J a b) (J b c) (J a c) (tamedFamilies M a b c) ∅,
        ∀ x y v ψ K r β, O.sign (x := x) (y := y) (v := v) ψ K r β =
          triangleOrientationSign sgn T x.1 y.1 v.1 K r β := fun hab hbc hac T hT =>
    let ⟨O, hO⟩ := exists_triangleOrientation_sign hT hs hins hsgn (ht hab.ne) (ht hbc.ne)
      (ht hac.ne) (ht hab.ne _ (hJ _ _ hab)) (J _ _) (J _ _)
    ⟨O, fun _ _ _ ψ K r β => hO ψ K r β⟩
  have hsame : ∀ {a b : Fin 4} (h : a ≠ b)
      {G G' : FramedTori (d := M.d) (torus (range ∘ M.curve a)) (torus (range ∘ M.curve b))}
      (hG : G.ExtendsLocally) (hG' : G'.ExtendsLocally), G = G' →
      pathSystem Δ hs hins h hG = pathSystem Δ hs hins h hG' := by
    rintro a b h G _ hG hG' rfl
    rfl
  obtain ⟨o₁, h₁⟩ := key (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) F.abc hF.1
  obtain ⟨o₂, h₂⟩ := key (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide) F.acd hF.2.1
  obtain ⟨o₃, h₃⟩ := key (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide) F.bcd
    hF.bcd
  obtain ⟨o₄, h₄⟩ := key (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide) F.abd
    hF.abd
  revert o₂ h₂
  rw [hsame (show (0 : Fin 4) ≠ 2 by decide) hF.2.1.1 hF.1.2.2 F.ac_eq]
  intro o₂ h₂
  exact ⟨o₁, o₂, o₃, o₄, h₁, h₂, h₃, h₄⟩

end FloerTheory.InfinityPrime

end
