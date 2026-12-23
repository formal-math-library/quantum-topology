/-
Lemmas only: the groups of the bidegrees of a rigid marked diagram depend neither on the path nor on
the data.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Continuation
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SameData
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.BidegreeEntries

/-!
# Independence of path and data in every bidegree

A class of index `μ` that meets neither kind of points lowers the pair of degree and level by
`(μ, 0)`.  So the continuation map of two paths, which counts solutions of index zero, keeps the
pair.  Hence two regular paths of one rigid marked diagram give the same group in every bidegree,
and so do two choices of data, which share a regular path.

## Main results

* `FurtherNotions.SignedKnotFloer.IsBigrading.eq_add`: classes that meet neither kind of points.
* `FurtherNotions.SignedKnotFloer.nonempty_bidegreeGroup_addEquiv_of_isRigid`: independence of the path.
* `FurtherNotions.SignedKnotFloer.hasSameBidegreeGroups_self`: independence of the data.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation
open FarFloer.Signs
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {D : PointedDiagram} {z : Finset D.Surface} {N : D.Generator → ℤ × ℤ}

/-- A class of index `μ` that meets neither kind of points lowers the pair by `(μ, 0)`. -/
theorem IsBigrading.eq_add (hN : IsBigrading D z N) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hw : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ 0)
    (hz : ∀ p ∈ z, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ 0) :
    N x = N y + (μ, 0) := by
  have h₁ := hN.degree x y μ ⟨φ, μ, fun _ => 0, hμ, hw, by simp [maslovDifference]⟩
  have h₂ : (N x).2 - (N y).2 = 0 := by simpa using hN.level x y φ 0 0 hw hz
  exact Prod.ext (by simpa [sub_eq_iff_eq_add'] using h₁) (by simpa [sub_eq_zero] using h₂)

/-- **Independence of the path in every bidegree.**  Two paths of the data regular for the hat
complex have isomorphic groups, for every system of orientations and every bigrading. -/
theorem nonempty_bidegreeGroup_addEquiv_of_paths (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsHatRegular p J₀)
    (hJ₁ : A.IsPath J₁) (hr₁ : D.IsHatRegular p J₁)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (hN : IsBigrading D z N) (b : ℤ × ℤ) :
    Nonempty (bidegreeGroup D z o J₀ N b ≃+ bidegreeGroup D z o J₁ N b) := by
  obtain ⟨f, hclass, hcomm, hbij⟩ :=
    exists_bijective_continuation z A hp hp' hadm hz hJ₀ hr₀ hJ₁ hr₁ o
  have hc := LinearMap.congr_fun hcomm
  simp only [LinearMap.comp_apply] at hc
  have h := nonempty_supportedHomology_linearEquiv_of_homogeneous (N := N) (N' := N) (c := 0)
    (hN.blockedDifferential_single_mem o J₀) (hN.blockedDifferential_single_mem o J₁)
    (fun x y hy => by
      rw [Finset.mem_coe, mem_support_iff] at hy
      obtain ⟨φ, hμ, hw, hφ⟩ := hclass x y hy
      exact ((hN.eq_add hμ (fun i => (hw i 0).2 rfl) hφ).trans (add_zero _)).symm.trans
        (add_zero _).symm) hcomm
    (fun a _ ⟨w, hw⟩ => by
      obtain ⟨u, rfl⟩ := hbij.2 w
      exact ⟨u, hbij.1 ((hc u).trans hw)⟩)
    (fun b' hb' => by
      obtain ⟨a, rfl⟩ := hbij.2 b'
      exact ⟨a, hbij.1 ((hc a).trans (hb'.trans (map_zero f).symm)), 0, by simp⟩) b
  rw [add_zero] at h
  exact ⟨h.some.toAddEquiv⟩

/-- **Independence of the path** on a rigid marked diagram: paths regular for the hat complex give
the same groups of all bidegrees. -/
theorem nonempty_bidegreeGroup_addEquiv_of_isRigid {P : MarkedDiagram} (hR : IsRigid P.1 P.2)
    {A : AnalyticData P.1} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
      (torus (range ∘ P.1.upper)))
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d)}
    (hJ₀ : A.IsPath J₀) (hr₀ : P.1.IsHatRegular p J₀)
    (hJ₁ : A.IsPath J₁) (hr₁ : P.1.IsHatRegular p J₁)
    {N : P.1.Generator → ℤ × ℤ} (hN : IsBigrading P.1 P.2 N) (b : ℤ × ℤ) :
    Nonempty (bidegreeGroup P.1 P.2 o J₀ N b ≃+ bidegreeGroup P.1 P.2 o J₁ N b) :=
  nonempty_bidegreeGroup_addEquiv_of_paths A hp hp' hR.isAdmissible
    (fun _ hq => hR.vanishes.mem_offCurves hq) hJ₀ hr₀ hJ₁ hr₁ o hN b

/-- For all data and generic paths every system and bigrading of `Q` have counterparts on `P` with
isomorphic groups of all pairs. -/
def CarriesBidegrees (P Q : MarkedDiagram) : Prop :=
  ∀ (A : AnalyticData P.1) (A' : AnalyticData Q.1),
    ∃ Good Good', A.HoldsForGenericPath Good ∧ A'.HoldsForGenericPath Good' ∧
      ∀ J J', Good J → Good' J' →
        ∀ (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ Q.1.lower))
            (torus (range ∘ Q.1.upper))) (N' : Q.1.Generator → ℤ × ℤ),
          IsBigrading Q.1 Q.2 N' →
          ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
              (torus (range ∘ P.1.upper))) (N : P.1.Generator → ℤ × ℤ),
            IsBigrading P.1 P.2 N ∧
              ∀ b, Nonempty (bidegreeGroup P.1 P.2 o J N b ≃+ bidegreeGroup Q.1 Q.2 o' J' N' b)

/-- The systems and bigradings of a rigid marked diagram are carried between any data and generic
paths. -/
theorem carriesBidegrees_self (P : MarkedDiagram) (hR : IsRigid P.1 P.2) :
    CarriesBidegrees P P := fun A A' => by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by simp
  refine ⟨fun J => A.IsPath J ∧ P.1.IsMinusRegular 3 J,
    fun J => A'.IsPath J ∧ P.1.IsMinusRegular 3 J, A.holdsForGenericPath_isMinusRegular hp hp',
    A'.holdsForGenericPath_isMinusRegular hp hp', fun J J' hJ hJ' o' N hN => ?_⟩
  obtain ⟨õ, hõ⟩ := exists_tamed_extension_pointed o'
  let o := restrictPaths õ (𝒥 := {J | A.IsPath J}) fun _ h => isTamedPath_of_isPath h
  refine ⟨o, N, hN, fun b => ?_⟩
  obtain ⟨Jc, hc, hc', hcr⟩ := A.exists_common_path A'
    (Reg := fun J => P.1.IsMinusRegular 3 J)
    fun A'' _ => by
      obtain ⟨G, hG, hGd, h⟩ := A''.holdsForGenericPath_isMinusRegular hp hp'
      exact ⟨G, hG, hGd, fun J hJ => (h J hJ).2⟩
  have hcount : ∀ x y, o.signedCount Jc x y (IsBlockedClass P.1 P.2 x y) =
      o'.signedCount Jc x y (IsBlockedClass P.1 P.2 x y) := fun x y => by
    have hsign : ∀ φ O, o.diskSign (x := x) (y := y) Jc φ O = o'.diskSign Jc φ O := fun φ O =>
      (diskSign_eq_of_sign_eq (o := õ) (o' := o) (isTamedPath_of_isPath hc) hc
        (fun _ _ _ _ => rfl) O).trans
        (hõ Jc hc' x y φ O)
    simp only [CoherentOrientation.signedCount, hsign]
  have he : blockedDifferential P.2 o Jc = blockedDifferential P.2 o' Jc := by
    simp only [blockedDifferential, hcount]
  have h : Nonempty (bidegreeGroup P.1 P.2 o J N b ≃+ supportedHomology
      (blockedDifferential P.2 o Jc) {x | N x = b} {x | N x = b + (1, 0)}) :=
    nonempty_bidegreeGroup_addEquiv_of_isRigid hR hp hp' o hJ.1 hJ.2.isHatRegular hc
      hcr.isHatRegular hN b
  have h' := nonempty_bidegreeGroup_addEquiv_of_isRigid hR hp hp' o' hc' hcr.isHatRegular hJ'.1
    hJ'.2.isHatRegular hN b
  rw [he] at h
  exact ⟨h.some.trans h'.some⟩

/-- **Every rigid marked diagram has the same groups as itself**: neither the path nor the data
matter. -/
theorem hasSameBidegreeGroups_self (P : MarkedDiagram) (hR : IsRigid P.1 P.2) :
    HasSameBidegreeGroups P P := fun hspan => ⟨hspan, carriesBidegrees_self P hR⟩

end FurtherNotions.SignedKnotFloer

end
