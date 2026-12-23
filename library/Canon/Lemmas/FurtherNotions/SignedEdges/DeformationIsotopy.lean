/-
The isotopy of a deformation of analytic data on a diagram of genus one.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.FloerAnalysis.Naturality.Deformation
import Canon.Lemmas.Checks.HeegaardFloer.ImageDiagrams
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PulledBackPath
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The isotopy of a deformation on a diagram of genus one

A deformation of the analytic data of a diagram identifies the symmetric products by diffeomorphisms
that, seen through the embedded surfaces, form an isotopy which fixes both tori.  In genus one there
are no repeated tuples, so it is a smooth isotopy of the surface.  Where the deformation leads from
a diagram to itself, the isotopy leads from the identity to the identification of the two ends.

## Main results

* `FurtherNotions.SignedEdges.exists_isotopy_of_isGenericDeformation`: the isotopy.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (sweepTime)
open FloerTheory.SuturedShellSigns.PointPath

noncomputable section

namespace FurtherNotions.SignedEdges

section Surface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}

/-- A diffeomorphism of surfaces acts smoothly on the first symmetric products. -/
theorem exists_carries (hd : d = 1) (hd' : d' = 1) (e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') :
    ∃ H : SymmetricProductSpace S d → SymmetricProductSpace S' d',
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) ∞ H ∧ Bijective H ∧ ∀ x, Carries e x (H x) := by
  subst hd hd'
  let Φ := (singleDiffeo (S := S)).symm.trans (e.trans (singleDiffeo (S := S')))
  refine ⟨Φ, Φ.contMDiff, Φ.bijective, fun x => ⟨fun _ => entry x, Equiv.refl _, ?_, ?_⟩⟩
  · exact single_entry x
  · rfl

/-- A smooth map of the first symmetric product that a diffeomorphism of surfaces carries to a
diffeomorphism is a diffeomorphism. -/
theorem exists_diffeomorph_of_carries (hd : d = 1) (hd' : d' = 1)
    (e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    {G : SymmetricProductSpace S d → SymmetricProductSpace S d}
    {F : SymmetricProductSpace S d → SymmetricProductSpace S' d'}
    (hG : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ G) (hF : Bijective F)
    (hF' : ∀ x, Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) F x))
    (hc : ∀ x, Carries e (G x) (F x)) :
    ∃ Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S d, ⇑Φ = G := by
  obtain ⟨H, hH, hHb, hHc⟩ := exists_carries hd hd' e
  obtain rfl : F = H ∘ G := funext fun x => (hc x).unique (hHc (G x))
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ G := fun x => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hG y) ?_
    have h1 := hF' x
    rw [mfderiv_comp x (hH.mdifferentiable (by simp) _) (hG.mdifferentiable (by simp) x)] at h1
    have hinj : Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) G x) :=
      Injective.of_comp h1.injective
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) G x).toLinearMap)).1 hinj⟩
  exact ⟨hloc.diffeomorphOfBijective ((hHb.of_comp_iff' G).1 hF), rfl⟩

end Surface

section Diagram

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}

/-- Tuples of one point have no repetition. -/
theorem repeatedTuples_eq_empty {S : Type*} [TopologicalSpace S] {d : ℕ} (hd : d = 1) :
    repeatedTuples S d = ∅ := by
  subst hd
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨p, hp, -⟩
  exact hp (injective_of_subsingleton p)

/-- Where the identification of the diagrams and the map are those of one diagram, the isotopy is
the map. -/
theorem eq_of_sigma_eq {C : AnalyticDiagram X.orientation} {F : D.SymProduct → C.SymProduct}
    {F' : D.SymProduct → D.SymProduct} {h : D.Surface → C.Surface} {G : D.SymProduct → D.SymProduct}
    (he : (⟨C, F⟩ : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct)) = ⟨D, F'⟩)
    (hi : ∃ e : D.Surface ≃ₜ C.Surface, ⇑e = h ∧
      IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D C e)
    (hc : ∀ x, Carries h (G x) (F x)) : G = F' := by
  cases he
  obtain ⟨e, rfl, he⟩ := hi
  have h1 : (⇑e : D.Surface → D.Surface) = id := funext fun p =>
    D.isDiagram.complexStructure.isEmbedding.injective (congrFun he.2.2.2.1 p)
  rw [h1] at hc
  exact funext fun x => ((carries_id_iff _ _).1 (hc x)).symm

/-- **The isotopy of a deformation** from a diagram of genus one to itself: it leads from the
identity to the identification of the two ends and fixes both tori. -/
theorem exists_isotopy_of_isGenericDeformation (hg : D.genus = 1) {J J' : D.StructurePath} {T : ℝ}
    {E : ℝ → AnalyticDiagram X.orientation} {F : ∀ t, D.SymProduct → (E t).SymProduct}
    {F' : D.SymProduct → D.SymProduct}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (h : IsGenericDeformation D J D J' T E F F' K) :
    ∃ Ψ : ℝ → D.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ),
        𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯ D.SymProduct,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ))
        𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞ (fun p : ℝ × D.SymProduct => Ψ p.1 p.2) ∧
      Ψ 0 = Diffeomorph.refl _ D.SymProduct ∞ ∧ ⇑(Ψ 1) = F' ∧
      ∀ τ, ∀ x ∈ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper), Ψ τ x = x := by
  obtain ⟨⟨U, -, hK, hearly, hlate, k, hk, ⟨G, hG, -, hGs⟩, -, -⟩, -⟩ := h
  have hd : D.genus + 1 - 1 = 1 := by omega
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ))
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞ fun p : ℝ × D.SymProduct => G p.1 p.2 := by
    rw [repeatedTuples_eq_empty hd] at hGs
    exact contMDiffOn_univ.1 (hGs.mono fun _ _ => ⟨notMem_empty _, notMem_empty _⟩)
  have hex : ∀ t, ∃ Φ : D.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯ D.SymProduct, ⇑Φ = G t := fun t => by
    obtain ⟨e, he, hi⟩ := hk t
    obtain ⟨⟨e', he'⟩, -⟩ := Checks.ImageDiagrams.exists_diffeomorph hi
    refine exists_diffeomorph_of_carries hd (by have := hi.1; omega) e'
      (hs.comp (contMDiff_const.prodMk contMDiff_id)) (hG t).2.1 (hG t).2.2.1 ?_
    rw [he', he]
    exact (hG t).2.2.2.1
  choose Φ hΦ using hex
  have h0 : sweepTime T 0 < -T := by
    rw [sweepTime]
    linarith [le_abs_self T]
  have h1 : T < sweepTime T 1 := by
    rw [sweepTime]
    linarith [le_abs_self T]
  refine ⟨fun τ => Φ (sweepTime T τ), ?_, ?_, ?_, fun τ x hx => ?_⟩
  · simp only [hΦ]
    have hc : ContDiff ℝ ∞ (sweepTime T) := by
      unfold sweepTime
      fun_prop
    exact hs.comp ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  · exact Diffeomorph.ext fun x => congrFun ((hΦ _).trans
      (eq_of_sigma_eq (hearly _ h0).1 (hk _) (hG _).2.2.2.1)) x
  · exact (hΦ _).trans (eq_of_sigma_eq (hlate _ h1).1 (hk _) (hG _).2.2.2.1)
  · rw [hΦ]
    exact (hG _).2.2.2.2.1 x hx

end Diagram

end FurtherNotions.SignedEdges

end
