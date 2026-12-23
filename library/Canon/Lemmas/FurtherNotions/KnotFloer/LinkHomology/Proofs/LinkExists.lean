/-
Lemmas only: the hat knot Floer homology of every link exists.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.FreeSystems
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.JoinExists
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.OneHandles
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.Diagrams
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.FreeTop
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.Gradings
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.PointDegrees
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.SecondTop
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.BigradedDiagram
import Canon.FurtherNotions.KnotFloer.LinkHatHomology

/-!
# Existence of the hat knot Floer homology of a link

The knot of a link has an admissible diagram with two basepoints on which all generators have
gradings.  Its manifold is reached by surgeries on framed zero-spheres, so there is a system of
orientations for which the homology of the manifold is free.  The greatest degrees of the
homologies of the discs off the one and off the other basepoint have the same parity, so the
gradings can be counted from the top.  In every bidegree the homology of the discs off both
basepoints is the same for all generic paths.

## Main results

* `FurtherNotions.KnotFloer.exists_isReadOn`: the homology of a knot on such a diagram.
* `FurtherNotions.KnotFloer.exists_isLinkHatHomology`: the homology of a link.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherNotions.LinkKnotFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {hd : 0 < D.genus + 1 - 1} {z : D.Surface} {M A : D.Generator → ℤ}

/-- The difference of the Maslov grading and twice the Alexander grading gives the relative degrees
at the second basepoint. -/
theorem sub_eq_of_hasDegreeDifference_atPoint
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (h : IsBigraded (AnalyticBridge.pointed D hd) {z} M A) {x y : D.Generator} {m : ℤ}
    (hm : ((AnalyticBridge.pointed D hd).atPoint rfl hz).HasDegreeDifference x y m) :
    M x - 2 * A x - (M y - 2 * A y) = m := by
  obtain ⟨φ, μ, n, hμ, hn, rfl⟩ := hm
  obtain ⟨P, hP⟩ := exists_isDomain φ
  obtain ⟨h₁, h₂⟩ := h.eq_sub x y φ μ P hμ hP
  have h₃ : P z = n (0 : Fin 1) := ((hP _ hz _).1 (hn (0 : Fin 1))).symm
  have h₄ : maslovDifference μ n = μ - 2 * n (0 : Fin 1) := by
    rw [maslovDifference]
    exact congrArg (μ - 2 * ·) (Fin.sum_univ_one (n : Fin 1 → ℤ))
  rw [finsum_mem_singleton, h₃] at h₂
  rw [h₄]
  linarith

/-- **The homology of a knot on one diagram.** -/
theorem exists_isReadOn (R : Type) [CommRing R] {K : Knot.Link (𝓡 3) Y 1} (or : D.Orientations)
    (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)
    (hF : BP.IsFiltered ⟨AnalyticBridge.pointed D hd, {z}⟩)
    (h : IsBigraded (AnalyticBridge.pointed D hd) {z} M A)
    (hfree : D.HoldsForGenericPath fun J => Module.Free ℤ (D.integralHomology or J .hat univ) ∧
      Nontrivial (D.integralHomology or J .hat univ)) :
    ∃ H, IsLinkHatHomology.IsReadOn R o K H := by
  have hw : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (AnalyticBridge.pointed D hd).w_notMem (0 : Fin 1)
  have hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rintro (h | h) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exacts [(notMem_of_isKnotDiagram hK j).1 hj, (notMem_of_isKnotDiagram hK j).2 hj]
  have hs := D.isDiagram.isPointed.isHeegaardSplitting
  have := hs.compactSpace
  have := hs.connectedSpace
  have hD : D.IsAdmissible := isAdmissible_of_isFiltered hF
  have hMA := isRelativeGrading_of_isBigraded hz h
  obtain ⟨P₁, hP₁, h₁⟩ := exists_generic_piece_linearEquiv D hd hD hz
  obtain ⟨P₂, hP₂, h₂⟩ := exists_generic_classDegrees_eq D hd hw or hF.1
  obtain ⟨P₃, hP₃, h₃⟩ := exists_generic_classDegrees_eq D hd hz or (isAdmissible_atPoint rfl hz hF)
  have hP := AnalyticDiagram.holdsForGenericPath_and hP₁
    (AnalyticDiagram.holdsForGenericPath_and hP₂ hP₃)
  obtain ⟨J₀, ⟨hJ₁, hJ₂, hJ₃⟩, ⟨hJf, hJn⟩, ht, ht'⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hP (AnalyticDiagram.holdsForGenericPath_and hfree
      (AnalyticDiagram.holdsForGenericPath_and
        (exists_isGreatest_of_free hd hD or fun _ _ _ hm => sub_eq_of_isBigraded h hm)
        (exists_isGreatest_second hd hz hF h))))
  obtain ⟨c, hc⟩ := ht hJf hJn
  obtain ⟨c', hc', k, hk⟩ := ht' c hc
  -- the gradings counted from the top
  have hM₂ : (fun x => M x - c - 2 * (A x + k)) = fun x => M x - 2 * A x - c' :=
    funext fun x => by omega
  have hMA' : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z (fun x => M x - c) fun x => A x + k :=
    ⟨fun x y φ μ n hμ hn => (sub_sub_sub_cancel_right _ _ _).trans (hMA.1 x y φ μ n hμ hn),
      fun x y φ m n hm hn => (add_sub_add_right_eq_sub _ _ _).trans (hMA.2 x y φ m n hm hn)⟩
  refine ⟨fun e i => IsHatHomology.piece (IsHatHomology.differential SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J₀
      (fun _ _ φ O => CoherentOrientation.diskSign or J₀ φ O) R) (fun x => M x - c)
        (fun x => A x + k) e i, D, z, or, hD, hK,
    AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and hfree hP)
      fun J ⟨hJf', hJ₁', hJ₂', hJ₃'⟩ => ⟨hJf'.1, _, _, ⟨hMA', ?_, ?_⟩,
        fun e i => h₁ J₀ J hJ₁ hJ₁' _ _ hMA' or R e i⟩⟩
  · exact isGreatest_classDegrees_sub
      (h₂ J₀ J hJ₂ hJ₂' M (fun _ _ _ hm => sub_eq_of_isBigraded h hm) ▸ hc)
  · have := isGreatest_classDegrees_sub (h₃ J₀ J hJ₃ hJ₃' (fun x => M x - 2 * A x)
      (fun _ _ _ hm => sub_eq_of_hasDegreeDifference_atPoint hz h hm) ▸ hc')
    exact hM₂ ▸ this

/-- **Every link has a hat knot Floer homology**, over every commutative ring. -/
theorem exists_isLinkHatHomology (R : Type) [CommRing R] {m : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) :
    ∃ H, IsLinkHatHomology R L H := by
  classical
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  obtain ⟨Y, _, _, _, _, _, o, K, hL⟩ := exists_isKnotification (Manifold.sphereOrientation 3) L
  obtain ⟨D, hd, z, M, A, hK, hF, h⟩ := hL.exists_bigraded
  obtain ⟨_, hN⟩ := hL.exists_reflTransGen_isOneHandleSurgery
  obtain ⟨or, hor⟩ := exists_free_orientations hN D (by omega) (isAdmissible_of_isFiltered hF)
    h.joined
  obtain ⟨H, hH⟩ := exists_isReadOn R or hK hF h hor
  -- the degrees in `m / 2 + ℤ`
  have hinj : Injective fun e : ℤ => (e : ℚ) + m / 2 := fun e e' he => by
    exact_mod_cast add_right_cancel he
  refine ⟨fun d i => if hd : ∃ e : ℤ, (e : ℚ) + m / 2 = d then H hd.choose i else
    ModuleCat.of R PUnit, ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, o, K, hL,
      ?_⟩, fun d i hd => ?_⟩
  · have e : (fun (e i : ℤ) => if hd : ∃ e' : ℤ, (e' : ℚ) + m / 2 = (e : ℚ) + m / 2 then
        H hd.choose i else ModuleCat.of R PUnit) = H := by
      funext e i
      have hd : ∃ e' : ℤ, (e' : ℚ) + m / 2 = (e : ℚ) + m / 2 := ⟨e, rfl⟩
      rw [dif_pos hd, hinj hd.choose_spec]
    rwa [e]
  · beta_reduce
    rw [dif_neg fun ⟨e, he⟩ => hd e he.symm]
    infer_instance

end FurtherNotions.KnotFloer

end
