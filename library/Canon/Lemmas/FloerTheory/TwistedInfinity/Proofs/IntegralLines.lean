/-
Every winding has one line on each torsion part.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.OneLine
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.BaseLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Continuation
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.RiseFace
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Split

/-!
# One line for every winding

By induction on the number of wound directions.  The signed twisted matrix of a winding splits along
each of its directions, the risen face has one line by the winding with that direction taken out,
and a complex over the Laurent polynomials that splits along every variable has one line (Ozsváth
and Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
Section 10).

## Main results

* `FloerTheory.TwistedInfinity.exists_lines_of_faces`: the lines of a winding restrict to those of the
  windings with one direction less.
* `FloerTheory.TwistedInfinity.hasIntegralLines`
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Matrix HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerTheory.TorsionNonvanishing
open FarFloer.Signs (IsCoordinateSystem)

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- The directions without the `i`-th one. -/
theorem map_withoutDirection {k s : ℕ} (e : Fin (s + 1) ↪ Fin k) (i : Fin (s + 1)) :
    Finset.univ.map (withoutDirection e i) = (Finset.univ.map e).erase (e i) := by
  ext j
  simp only [withoutDirection, Finset.mem_erase, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨fun h => i.succAbove_ne m (e.injective h), _, rfl⟩
  · rintro ⟨hj, l, rfl⟩
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (fun h => hj (congrArg e h))
    exact ⟨m, rfl⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} (F : WindFrame X d k) (hd : 0 < d)

/-- **The lines of a winding** are determined by those of the windings with one direction less, at
paths with any properties that hold for generic paths. -/
theorem exists_lines_of_faces {s : ℕ} (e : Fin (s + 1) ↪ Fin k) {A : Fin (s + 1) → Finset (Fin k)}
    (hA : ∀ i, A i = (Finset.univ.map e).erase (e i))
    {Q : Fin (s + 1) → ∀ (N : ℕ) (h : Fin d → ℝ → ℝ), F.IsWinding (-(N : ℤ)) h →
      EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d) → Prop}
    (hQ : ∀ i, HoldsForWindings F fun N h hw => ∀ Δ : AnalyticData (windDiagram hd (A i) hw),
      Δ.HoldsForGenericPath (Q i N h hw)) :
    HoldsForWindings F fun N _ hw => ∀ Δ : AnalyticData (windDiagram hd (Finset.univ.map e) hw),
      Δ.HoldsForGenericPath fun J => ∃ (h' : Fin (s + 1) → Fin d → ℝ → ℝ)
        (hw' : ∀ i, F.IsWinding (-(N : ℤ)) (h' i))
        (J' : Fin (s + 1) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d)),
        (∀ i, Q i N (h' i) (hw' i) (J' i)) ∧
        ∀ (os : TamedSystem (windDiagram hd (Finset.univ.map e) hw)) (x), IsTorsionAt _ x →
          ∃ (os' : ∀ i, TamedSystem (windDiagram hd (A i) (hw' i)))
            (x' : ∀ i, (windDiagram hd (A i) (hw' i)).Generator), (∀ i, IsTorsionAt _ (x' i)) ∧
            (∀ i, IsCoordinateSystem os → IsCoordinateSystem (os' i)) ∧
            ∀ [Fintype (part _ x)] [∀ i, Fintype (part _ (x' i))]
              {χ : Fin (s + 1) → Laurent s →+* ℤ},
              (∀ i, HasOneLine (χ i) (signedTwistedMatrix (os' i) (J' i)
                (windPoints F (withoutDirection e i)) (laurentTurns s) (part _ (x' i)))) →
              ∃ χ' : Laurent (s + 1) →+* ℤ, (∀ i, χ'.comp (laurentFace i) = χ i) ∧
                HasOneLine χ' (signedTwistedMatrix os J (windPoints F e) (laurentTurns (s + 1))
                  (part _ x)) := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain rfl : A = fun i => (Finset.univ.map e).erase (e i) := funext hA
  refine (HoldsForWindings.all fun i => (exists_split F hd e i).and
    (exists_risenLines F hd (Finset.mem_map_of_mem e (Finset.mem_univ i)) (hQ i))).mono
      fun N h hw hN hi Δ => ?_
  have hadm := hw.isAdmissible hd (by omega) (Finset.univ.map e)
  obtain ⟨G, hG, hGd, hreg⟩ :=
    Δ.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top
  refine ⟨G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨hJp, hJr⟩ := hreg J hJ
  have hq := windPoints_notMem hw (by omega) (Finset.univ.map e) e
  choose J₁ _ hJ₁ h₁ h' hw' J' hJ' hf using fun i => (hi i).2 Δ _ (fun Δ' =>
    holdsForGenericPath_both ((hi i).1 Δ')
      (Q := fun J => (windDiagram hd (Finset.univ.map e) hw).IsMinusRegular 3 J)
      (let ⟨G, hG, hGd, h⟩ :=
        Δ'.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top
      ⟨G, hG, hGd, fun J hJ => (h J hJ).2⟩)) Set.univ Filter.univ_mem
  refine ⟨h', hw', J', hJ', fun os x hx => ?_⟩
  choose os' x' hx' hos H using fun i => hf i os x hx
  refine ⟨os', x', hx', hos, fun {_ _ χ} hχ => exists_hasOneLine
    (signedTwistedMatrix_mul_self Δ rfl hadm hJp hJr os hx hq _) fun i => ?_⟩
  obtain ⟨P, hP, hPM⟩ := exists_isUnit_mul_signedTwistedMatrix Δ rfl hadm hJp hJr (hJ₁ i) (h₁ i).2
    os hx hq (laurentTurns (s + 1))
  exact ⟨P, _, _, _, hP, hPM, (h₁ i).1 os x hx, H i (withoutDirection e i)
    (fun l => Finset.mem_map_of_mem e (Finset.mem_univ _)) _ _ (hχ i)⟩

/-- **One more wound direction**: a winding has one line when all windings with one direction less
have. -/
theorem hasIntegralLines_succ {s : ℕ} (e : Fin (s + 1) ↪ Fin k)
    (hprev : ∀ i, HasIntegralLines F hd (withoutDirection e i)) : HasIntegralLines F hd e := by
  refine (exists_lines_of_faces F hd e (map_withoutDirection e) hprev).mono fun N h hw _ H Δ => ?_
  obtain ⟨G, hG, hGd, H⟩ := H Δ
  refine ⟨G, hG, hGd, fun J hJ os x hx _ => ?_⟩
  obtain ⟨h', hw', J', hJ', H⟩ := H J hJ
  obtain ⟨os', x', hx', -, H⟩ := H os x hx
  have hfin i := (windDiagram hd (Finset.univ.map (withoutDirection e i)) (hw' i)).finite_generator
  have inst i := Fintype.ofFinite (part _ (x' i))
  choose χ hχ using fun i => hJ' i (os' i) (x' i) (hx' i)
  exact (H hχ).imp fun _ h => h.2

/-- **Every winding has one line** on each torsion part. -/
theorem hasIntegralLines : ∀ {s : ℕ} (e : Fin s ↪ Fin k), HasIntegralLines F hd e
  | 0, e => hasIntegralLines_zero F hd e
  | _ + 1, e => hasIntegralLines_succ F hd e fun _ => hasIntegralLines _

end FloerTheory.TwistedInfinity
