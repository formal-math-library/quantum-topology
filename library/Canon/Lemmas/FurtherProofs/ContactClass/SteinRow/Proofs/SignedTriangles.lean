/-
Lemmas only: integral counts of the triangles with the top of a table of lenses in one corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopProduct.Proofs.RegularProducts
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.LensSystem
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.PointTwist
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.SelectedSigns
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTop

/-!
# Integral triangles with a top of lenses

In an admissible triple let the regions of the second and third families without the basepoint be
lenses in pairs.  At a regular path near the complex structure where the top of the lenses is a
cycle modulo two it is one over the integers for some system of orientations.  Hence the signed
counts of the triangles with the top in the middle corner are a chain map over the integers that
reduces to the numbers of these triangles modulo two.

## Main results

* `FurtherProofs.ContactClass.exists_mem_region_notMem`: points off all families.
* `FurtherProofs.ContactClass.exists_integralTriangles`: the integral chain map.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable FloerAnalysis.Degeneration
open FloerTheory.NegativeDefinite FloerTheory.TriangleLevels
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- A region of a pair of families has a point off all families. -/
theorem exists_mem_region_notMem {R : Set D.Surface}
    (hR : R ∈ regions (range ∘ D.curve j) (range ∘ D.curve l)) :
    ∃ x ∈ R, ∀ n k, x ∉ range (D.curve n k) := by
  obtain ⟨x, hx, rfl⟩ := hR
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have := D.isOfType.t2Space
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hclosed : ∀ n, IsClosed (⋃ k, range (D.curve n k)) := fun n =>
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((D.isCurveFamily_curve n).continuous k)).isClosed
  have hopen : IsOpen (offCurves (range ∘ D.curve j) (range ∘ D.curve l)) :=
    ((hclosed j).union (hclosed l)).isOpen_compl
  obtain ⟨y, hy, hy'⟩ := D.dense_compl_curves.exists_mem_open
    hopen.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
  exact ⟨y, hy', fun n k hk => hy (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, hk⟩⟩)⟩

variable (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {ι C : Type*}
  [Fintype ι]
  {T : RegionTable (range ∘ (D.pair j l hjl).lower) (range ∘ (D.pair j l hjl).upper)
    (range (D.pair j l hjl).w) (ι × Bool) C} {e : ι × Bool → C}

/-- **The integral triangles with a top of lenses.** -/
theorem exists_integralTriangles (hinj : Injective e)
    (he : ∀ c k, T.quarter (e c) k = (lensQuarter c.2 k).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ k, T.quarter c k = none) (hk : D.k = 1)
    (hchoice : ∀ x : (D.pair j l hjl).Generator, IsBandChoice T e x.1) (m : Fin D.k)
    (hadm : D.IsAdmissible) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {top : D.Generator j l} (htop : lowerCount T e top.1 = 0) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J : Fin N → Fin N → D.PathOn, J j l ∈ V → Δ.IsRegularPath p i j hij (J i j) →
        Δ.IsRegularPath p j l hjl (J j l) → Δ.IsRegularPath p i l hil (J i l) →
        (∀ y n, DiscLevels.count (D.curve j) (D.curve l) (D.w m) (J j l) top y n = 0) →
        ∃ (oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
            (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)))
          (oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
            (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))),
          ∀ K, Δ.IsRegularFamily p J i j l K →
            ∃ f : D.Generator i j → D.Generator i l → ℤ → ℤ,
              (∀ x v n, n < 0 → f x v n = 0) ∧
              (∀ x v n, (f x v n : ZMod 2) = triangleLevelCount (range ∘ D.curve i)
                (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K x.1 top.1 v.1 n) ∧
              FlavourLevels.convolve (signedDiscs oab (J i j) (D.w m)) f =
                FlavourLevels.convolve f (signedDiscs oac (J i l) (D.w m)) := by
  classical
  choose q hq hqoff using fun a : ι => exists_mem_region_notMem (j := j) (l := l)
    (T.region_mem (a, true))
  obtain ⟨obc₀, oab, obc, oac, hsys⟩ := exists_systems_of_signs Δ hij hjl hil hqoff (z := D.w m)
    fun n k hk => D.w_notMem m n (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨V, hV, htwist⟩ := exists_twist_weightCount_lenses hinj he hne hk hchoice
    (Δ.pairData j l hjl) top m (fun y φ n hμ hn => by
      have := index_eq_lowerCount hinj he hne hk hchoice m hμ hn
      rw [htop] at this
      omega) obc₀ hq
  refine ⟨V, hV, fun J hJV h₁ h₂ h₃ hcyc => ?_⟩
  obtain ⟨s, hs⟩ := htwist (J j l) hJV h₂.path (fun x y φ hμ O hO => Int.isUnit_iff.2
    (FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc (Δ.pairData j l hjl) hp hp'
      (fun _ hK => hK) obc₀ h₂.path hμ (fun u hu => h₂.regular h₂.path x y u
        (TR.mem_moduliSpace_iff_isDisc.1 hu).1 (GLUA.exists_ne_of_isMaslovIndex
          (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse j l hjl) x.2 hμ
          one_ne_zero hu.2.choose hu.2.choose_spec.1)) hO)) hcyc
  refine ⟨oab s, oac s, fun K hK => ?_⟩
  obtain ⟨-, R, -, hfam⟩ := id hK
  obtain ⟨𝒦, G, hK𝒦, ⟨o⟩⟩ := (hsys s).2 h₁.path h₂.path h₃.path hfam
  have good := fun {a b : Fin N} (hab : a ≠ b) {P : D.PathOn} (h : Δ.IsRegularPath p a b hab P) =>
    FurtherTheory.FloerNaturality.isGoodPath_of_isRegularPath Δ hp hp' hab (hadm.pair hab) h
  have hends := (levelEnds_and_signedLeibniz Δ hij hjl hil hp hp' hK hk m o hK𝒦 (good hij h₁)
    (good hjl h₂) (good hil h₃) hadm).1
  refine ⟨fun x v => selectedSignedTriangles Δ (fun _ _ _ _ => True) o K (D.w m) x top v,
    fun x v n hn => triangleWeightCount_of_neg hends x _ v hn, fun x v n => ?_,
    convolve_selectedSignedTriangles_comm Δ hp hp' h₁ h₂ h₃ hK hk m o hK𝒦 _ hends
      (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl)
      (hs (obc s) (hsys s).1)⟩
  rw [cast_selectedSignedTriangles Δ hp hp' h₁ h₂ h₃ hK m o hK𝒦 _ hends]
  exact BasepointChange.selectedLevelCount_univ _ _ _ _ _ _ _ _

end FurtherProofs.ContactClass

end
