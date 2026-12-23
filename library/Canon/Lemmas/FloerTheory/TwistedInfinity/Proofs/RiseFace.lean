/-
The risen face has one line when the winding with one direction less has.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.OneLineFace
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.RiseStep
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.ThetaPaths

/-!
# The risen face

A small sine takes one direction out of a winding.  At paths near the complex structure the signed
twisted triangles at the distinguished point are a chain map which is zero off the risen generators
of a torsion part and invertible on them, so the one line of the winding with one direction less is
one line of the risen face (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, Section 10).

## Main result

* `FloerTheory.TwistedInfinity.exists_risenLines`: the lines of the risen face.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FarFloer.Signs (IsCoordinateSystem)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} (F : WindFrame X d k) (hd : 0 < d)

/-- **The lines of the risen face** of a winding come from the winding with one direction less, at a
path with any property that holds for generic paths, and those of a coordinate system come from one.
-/
theorem exists_risenLines {A : Finset (Fin k)} {j : Fin k} (hj : j ∈ A)
    {Q : ∀ (N : ℕ) (h : Fin d → ℝ → ℝ), F.IsWinding (-(N : ℤ)) h →
      EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d) → Prop}
    (hQ : HoldsForWindings F fun N h hw => ∀ Δ : AnalyticData (windDiagram hd (A.erase j) hw),
      Δ.HoldsForGenericPath (Q N h hw)) :
    HoldsForWindings F fun N h hw => ∀ Δ : AnalyticData (windDiagram hd A hw),
      HoldsNearComplexStructure Δ fun J => ∃ (h' : Fin d → ℝ → ℝ) (hw' : F.IsWinding (-(N : ℤ)) h')
        (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d)), Q N h' hw' J' ∧
        ∀ (os : TamedSystem (windDiagram hd A hw)) (x : (windDiagram hd A hw).Generator),
          IsTorsionAt _ x → ∃ (os' : TamedSystem (windDiagram hd (A.erase j) hw'))
            (x' : (windDiagram hd (A.erase j) hw').Generator), IsTorsionAt _ x' ∧
            (IsCoordinateSystem os → IsCoordinateSystem os') ∧
            ∀ [Fintype (part _ x')] [Fintype {y : part _ x // F.IsRisenAt (-(N : ℤ)) h j y.1.1}]
              {s : ℕ} (e : Fin s ↪ Fin k), (∀ i, e i ∈ A) → ∀ {R : Type} [CommRing R]
              (u : Fin (s + s) → R) (χ : R →+* ℤ),
              HasOneLine χ (signedTwistedMatrix os' J' (windPoints F e) u (part _ x')) →
              HasOneLine χ ((signedTwistedMatrix os J (windPoints F e) u
                (part _ x)).submatrix
                  (Subtype.val : {y : part _ x // F.IsRisenAt (-(N : ℤ)) h j y.1.1} → part _ x)
                  Subtype.val) := by
  classical
  refine (exists_hasRiseMatrix F hd hj hQ).mono
    fun N h hw hN ⟨η, ψ, hs, hw', hQ, hη, hb, ι, _, a, b, D, hone, hmatrix⟩ Δ P hP O hO => ?_
  obtain ⟨J, J', K, hJO, hJ, hJP, hJ', hK, hpos, hchain⟩ := exists_signedThetaPaths hs hd hb hη hw
    hw' (by omega) (hs.isAdmissible hη hw hw' (by omega) fun q r => (hb q r).le) a
    (fun _ => F.thetaPoint _ _ _ h ψ) b D hone (θ := ⟨_, hs.thetaPoint_mem⟩) rfl Δ hP
    (fun Δ' => holdsNearComplexStructure_of_generic (hQ Δ')) hO
  refine ⟨J, hJO, hJ, hJP, _, hw', J', hJ', fun os x hx => ?_⟩
  obtain ⟨g₀, hg₀, hmatrix⟩ := hmatrix K hK hpos x hx
  obtain ⟨os', σ, hos, hchain⟩ := hchain os x hx g₀ hg₀
  refine ⟨os', g₀, hg₀, hos, fun {inst' inst} s e he R _ u χ hχ => ?_⟩
  have : Finite (Gen F.lower (F.family A (-(N : ℤ)) h)) := (windDiagram hd A hw).finite_generator
  let G : Set (Gen F.lower (F.family A (-(N : ℤ)) h)) := part (windDiagram hd A hw) x
  let G' : Set (Gen F.lower (F.family (A.erase j) (-(N : ℤ)) (F.shiftHeights j h η ψ))) :=
    part (windDiagram hd (A.erase j) hw') g₀
  have : Fintype G := Fintype.ofFinite _
  let : Fintype G' := inst'
  obtain ⟨h0, T, hTP, hPT⟩ := hmatrix e u σ
  obtain rfl : inst = Subtype.fintype fun y : G => F.IsRisenAt (-(N : ℤ)) h j y.1.1 :=
    Subsingleton.elim _ _
  exact hχ.submatrix_of_chainMap (G := G) (G' := G') _ (hchain e he u) h0 hTP hPT

end FloerTheory.TwistedInfinity

end
