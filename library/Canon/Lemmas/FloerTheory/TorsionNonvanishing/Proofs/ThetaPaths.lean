/-
Paths and a family at which the triangle map of taking one index out is a chain map.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.GoodPaths
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaCycle
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaInputs
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.TwistedLines
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.FloerAnalysis.Diagram.MultiDiagramData
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedTriangle

/-!
# The choice of the paths and the family

For any data of the first pair there are, as near the complex structure as wanted, a path of these
data with any property that is generic for every data, a path of the third pair with any property
met near the complex structure, and a regular family of the data of the triple between them and a
path of the middle pair.  At them rigid triangles are not negative, there is one of each of given
small triangles, the twisted triangle map takes its inputs on torsion parts and the distinguished
point is a cycle.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_path_of_two_data`: a path of two data near the structure.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.exists_thetaPaths`: the choice.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.AbsoluteGrading
open FloerTheory.TwistedInfinity (HasOneTriangleAt)
open FloerAnalysis.Surgery (trianglesVanishingAt)

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- Near the complex structure some path of two data has any property that is generic for every
data. -/
theorem exists_path_of_two_data {D : PointedDiagram} (A A' : AnalyticData D)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : ∀ B : AnalyticData D, B.HoldsForGenericPath P)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))) :
    ∃ J ∈ O, A.IsPath J ∧ A'.IsPath J ∧ P J := by
  obtain ⟨B, -, hBV, -, hBA⟩ := A.exists_refinement_union A'.toNearlySymmetricData
      A'.disjoint_closure
  obtain ⟨B', -, hB'V, -, hB'A'⟩ :=
    A'.exists_refinement_union A.toNearlySymmetricData A.disjoint_closure
  have hV : B'.nearDiagonal = B.nearDiagonal := by rw [hB'V, hBV, union_comm]
  obtain ⟨J, hJO, hJ, hPJ⟩ := B.exists_generic_near_complexStructure (hP B)
    (inter_mem hO (eventually_nhdsWithin_iff.1 B'.eventually_isPath))
  exact ⟨J, hJO.1, hBA J hJ,
    hB'A' J (hJO.2 ⟨hJ.1, fun s hs x hx => hJ.2.1 s hs x (hV ▸ hx)⟩), hPJ⟩

namespace WindFrame.IsThetaShift

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ} (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
  (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
  (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ)
  (hb : ∀ q s, |h q s| + 2 * |η| < 1)

include hb in
/-- **The paths and the family**, with the inputs on all torsion parts and the cycle. -/
theorem exists_thetaPaths (hη : 0 < η) (hw : F.IsWinding n h)
    (hw' : F.IsWinding n (F.shiftHeights j h η ψ)) (hn : n ≠ 0)
    (hadm : (hs.triple hd hA hA').IsAdmissible)
    {ι : Type*} [Finite ι]
    (x y v : ι → SymmetricProductSpace (hs.triple hd hA hA').Surface (hs.triple hd hA hA').d)
    (Ds : ι → Set (hs.triple hd hA hA').Surface)
    (hone : ∀ Δ i, HasOneTriangleAt (M := hs.triple hd hA hA') Δ 0 1 2 (x i) (y i) (v i) (Ds i))
    {θ : (hs.triple hd hA hA').Generator 1 2} (hθ : θ.1 = F.thetaPoint A j n h ψ)
    (Δ₁ : AnalyticData ((hs.triple hd hA hA').pair 0 1 (by decide)))
    {P Q : (hs.triple hd hA hA').PathOn → Prop}
    (hP : ∀ Δ' : AnalyticData ((hs.triple hd hA hA').pair 0 1 (by decide)),
      Δ'.HoldsForGenericPath P)
    (hQ : ∀ Δ' : AnalyticData ((hs.triple hd hA hA').pair 0 2 (by decide)),
      HoldsNearComplexStructure Δ' Q)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin (hs.triple hd hA hA').d → ℂ)
      (SymmetricProductSpace (hs.triple hd hA hA').Surface (hs.triple hd hA hA').d))}
    (hO : O ∈ 𝓝 (complexStructurePath
      (SymmetricProductSpace (hs.triple hd hA hA').Surface (hs.triple hd hA hA').d)))
    {s : ℕ} (hk : s ≤ k) (hsA : ∀ i : Fin s, Fin.castLE hk i ∈ A) :
    ∃ (J₁ J₂ J₃ : (hs.triple hd hA hA').PathOn) (K : (hs.triple hd hA hA').FamilyOn),
      J₁ ∈ O ∧ Δ₁.IsPath J₁ ∧ P J₁ ∧ Q J₃ ∧
      (∀ i, (trianglesVanishingAt (hs.triple hd hA hA') 0 1 2 K (x i) (y i) (v i)
        (Ds i)).ncard = 1) ∧
      (∀ (a : (hs.triple hd hA hA').Generator 0 1) (b : (hs.triple hd hA hA').Generator 1 2)
        (c : (hs.triple hd hA hA').Generator 0 2)
        (t : MinusTriangle.RigidTriangles (range ∘ (hs.triple hd hA hA').curve 0)
          (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) K
          a.1 b.1 c.1)
        (p : (hs.triple hd hA hA').Surface),
          p ∉ (⋃ l, familySet (hs.triple hd hA hA').curve l) →
            ∀ m, IsTriangleMultiplicity p t.1.1 m → 0 ≤ m) ∧
      (∀ x₀ : ((hs.triple hd hA hA').pair 0 1 (by decide)).Generator, IsTorsionAt _ x₀ →
      ∀ v₀ : ((hs.triple hd hA hA').pair 0 2 (by decide)).Generator, IsTorsionAt _ v₀ →
        TriangleInputs ((hs.triple hd hA hA').curve 0) ((hs.triple hd hA hA').curve 1)
          ((hs.triple hd hA hA').curve 2) (F.twistPoints hk) J₁ J₂ J₃ K (fun _ _ _ _ => True)
          (part ((hs.triple hd hA hA').pair 0 1 (by decide)) x₀) θ
          (part ((hs.triple hd hA hA').pair 0 2 (by decide)) v₀)) ∧
      ∀ (R : Type) [CommRing R] [CharP R 2] (u : Fin (s + s) → R) y,
        Weighted.discSum u ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2)
          (F.twistPoints hk) J₂ θ y = 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (hs.triple hd hA hA')
  obtain ⟨_, hJ₀⟩ := id Δ.exists_isNearlySymmetric
  -- where every generic set of families has the small triangles
  obtain ⟨O', hO', hfamily⟩ := exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 2).1
    (Q := fun K => ∀ i, (trianglesVanishingAt (hs.triple hd hA hA') 0 1 2 K (x i) (y i) (v i)
      (Ds i)).ncard = 1)
    fun J hJ hlim K hK hKlim => eventually_all.2 fun i => hone Δ i J hJ hlim K hK hKlim
  -- the three paths
  obtain ⟨J₁, hJ₁O, hJ₁A, hJ₁, hJ₁P, hJ₁g⟩ := exists_path_of_two_data Δ₁ (Δ.pairData 0 1 h01)
    (fun B => holdsForGenericPath_both (hP B)
      (holdsForGenericPath_isGoodPath_of_data Δ (p := 3) hp hp' h01 (hadm.pair h01) B))
    (inter_mem hO hO')
  obtain ⟨J₃, hJ₃O, hJ₃, hJ₃g, hJ₃Q⟩ := hQ (Δ.pairData 0 2 h02) _
    (fun B => holdsForGenericPath_isGoodPath_of_data Δ (p := 3) hp hp' h02 (hadm.pair h02) B) O' hO'
  obtain ⟨J₂, hJ₂O, hJ₂, hJ₂g, hJ₂θ⟩ := (Δ.pairData 1 2 h12).exists_generic_near_complexStructure
    (holdsForGenericPath_both (Δ.holdsForGenericPath_isGoodPath (p := 3) hp hp' h12 (hadm.pair h12))
      (hs.holdsForGenericPath_thetaCycle.{0} hη hd hA hA' (Δ.pairData 1 2 h12))) hO'
  let J : Fin 3 → Fin 3 → (hs.triple hd hA hA').PathOn :=
    fun a b => if a = 0 then (if b = 1 then J₁ else J₃) else J₂
  -- the family
  obtain ⟨K, hK, hKone⟩ := hfamily J₁ hJ₁O.2 J₂ hJ₂O J₃ hJ₃O hJ₁ hJ₂ hJ₃
    (Δ.IsRegularFamily 3 J 0 1 2) fun T hT => by
      obtain ⟨hex, G, hG, hGd, hGP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles h01 h12
        h02 hJ₁ hJ₂ hJ₃ hp hp' (fun T _ => Δ.hasTriangleCoefficients h01 h12 _ _ _ T)
        (fun T _ => Δ.hasTriangleFredholm h01 h12 h02 hJ₁ hJ₂ hJ₃ hp hp' T) T hT
      exact ⟨hex, G, hG, hGd, fun L hL => ⟨hGP L hL, T, hT, L.2⟩⟩
  obtain ⟨-, T, -, hfam⟩ := id hK
  have hq := fun (i : Fin (s + s)) => hw.twistPoints_notMem F hn A hk i
  have hq' := fun (i : Fin (s + s)) => hw'.twistPoints_notMem F hn (A.erase j) hk i
  refine ⟨J₁, J₂, J₃, K, hJ₁O.1, hJ₁A, hJ₁P, hJ₃Q, hKone,
    fun a b c t p hp m hm => (Δ.multiplicity_nonneg_of_triangle hfam t.2.2 hp hm).1,
    fun x₀ hx₀ v₀ hv₀ => triangleInputs_parts hs hd hA hA' hb Δ hadm (J := J) (K := K)
      (hJ₁g hJ₁) hJ₂g (hJ₃g hJ₃) hK hθ (hJ₂θ θ hθ).1 hx₀ hv₀ hq hq', fun R _ _ u => ?_⟩
  refine (((hJ₂θ θ hθ).2 (s + s) (F.twistPoints hk) (fun i hm => hq i (Or.inr hm))
    (fun i hm => hq' i (Or.inr hm)) fun i l _ q hlq he => ?_).2 R u)
  refine Fin.addCases (fun i he => ?_) (fun i he => ?_) i he
  · rw [twistPoints, Fin.append_left] at he
    exact F.windBand_ne_turn n (hsA i) (abs_of_pos F.gap_pos) l hlq he
  · rw [twistPoints, Fin.append_right] at he
    exact F.windBand_ne_turn n (hsA i) (by rw [abs_neg, abs_of_pos F.gap_pos]) l hlq he

end WindFrame.IsThetaShift

end FloerTheory.TorsionNonvanishing

end
