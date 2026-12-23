/-
Links between a diagram and its images on nearby surfaces.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.CarriedTamed

/-!
# Links to nearby surfaces

The diffeomorphisms of the symmetric products of a trivialised family of surfaces are isotopic to
those that the maps of the surfaces induce.  So a pointed diagram is linked to its image on a nearby
surface, if tamed paths lead from the path of the diagram to the one there, pulled back, and both
have the same signed counts.

## Main results

* `FurtherProofs.ContactClass.isIsotopicRel_of_isTrivialisedFamily`: the isotopy.
* `FurtherProofs.ContactClass.signedLink_of_isTrivialisedFamily`: the link.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.SymFamily
open FloerAnalysis.Orientation (IsTamedPath)
open FarFloer.Sutured (classImage intersectionImage)

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The isotopy.**  The diffeomorphisms of a trivialised family are isotopic to those that the
maps of the surfaces induce, relative to the sets off the support. -/
theorem isIsotopicRel_of_isTrivialisedFamily {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : E → Type*} [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)]
    [∀ a, RiemannSurface (R a)] [∀ a, Nonempty (R a)]
    {σ : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
    {Ψ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (R a) d}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x} {a₀ : E} {W T : Set (SymmetricProductSpace S d)}
    (hF : IsTrivialisedFamily σ Ψ g g' univ a₀ W) (hT : Disjoint T W) (a : E) :
    IsIsotopicRel T ((symmetricHomeomorph (σ a)).symm ∘ Ψ a) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let γ : ℝ → E := fun τ => a₀ + τ • (a - a₀)
  have hγ1 : γ 1 = a := by simp [γ]
  have hγ0 : γ 0 = a₀ := by simp [γ]
  have h : IsIsotopicRel T ((symmetricHomeomorph (d := d) (σ a)).toEquiv.trans
      (Ψ a).symm.toEquiv) := by
    refine ⟨fun τ x => (Ψ (γ τ)).symm (symmetricHomeomorph (σ (γ τ)) x), ?_, fun τ _ =>
      ⟨(Ψ (γ τ)).symm.bijective.comp (symmetricHomeomorph (σ (γ τ))).bijective, fun x hx => ?_⟩,
      fun x => ?_, fun x => ?_⟩
    · refine Continuous.continuousOn (((IsOpenQuotientMap.id (X := ℝ)).prodMap
        (SymmetricProductSpace.isOpenQuotientMap_mk (S := S)
          (d := d))).isQuotientMap.continuous_iff.2 ?_)
      have hc : Continuous fun q : ℝ × (Fin d → S) => tupleMap σ Ψ (γ q.1) q.2 :=
        hF.contMDiffOn_tupleMap.continuousOn.comp_continuous ((continuous_const.add
          (continuous_fst.smul continuous_const)).prodMk continuous_snd) fun q =>
            ⟨mem_univ _, mem_univ _⟩
      exact hc.congr fun q => congrArg (Ψ (γ q.1)).symm (symmetricMap_mk _ _).symm
    · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      refine (congrArg (Ψ (γ τ)).symm ((symmetricMap_mk _ _).trans
        (hF.apply_of_notMem _ (mem_univ _) p (disjoint_left.1 hT hx)).symm)).trans
          ((Ψ (γ τ)).symm_apply_apply _)
    · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      dsimp only
      rw [hγ0]
      exact (congrArg (Ψ a₀).symm ((symmetricMap_mk _ _).trans (hF.apply_base p).symm)).trans
        ((Ψ a₀).symm_apply_apply _)
    · dsimp only
      rw [hγ1]
      rfl
  exact h.symm

variable {D : PointedDiagram} {A : AnalyticData D} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {R : E → Type} [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)]
  [∀ a, RiemannSurface (R a)] [∀ a, Nonempty (R a)]
  {σ : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Ψ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {a₀ a : E} {W T : Set (SymmetricProductSpace D.Surface D.d)} {S : Set D.Generator}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (R a) D.d)}
  {𝒬 : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {t t' : ℝ}

/-- **Nearby surfaces are linked**: a diagram and its image on another surface of a trivialised
family, if tamed paths lead from a path to the pullback of the other one, and both have the same
signed counts. -/
theorem signedLink_of_isTrivialisedFamily
    (hF : IsTrivialisedFamily σ Ψ A.metric g' univ a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hTW : Disjoint T W) (hσ : IsOrientationPreservingOn (σ a) univ)
    (A' : AnalyticData (D.pushforward (σ a) hσ))
    (hP : ∀ K, A'.IsPath K → IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (pullbackPath (Ψ a) K)) (hK : A'.IsPath K) (hL : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (L τ))
    (hLc : ContinuousOn L (Icc 0 1)) (hLP : PassesThrough 𝒬 t t' L)
    (hL1 : L 1 = pullbackPath (Ψ a) K) (m : Fin D.k)
    (hsum : ∀ x ∈ S, ∀ y ∈ S, ∀ o : TamedOrientations D,
      o.signedCount (pullbackPath (Ψ a) K) x y
          (IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x y) =
        o.signedCount (L 0) x y (IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x y)) :
    SignedLink {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      {J | IsTamedPath (torus (range ∘ (D.pushforward (σ a) hσ).lower))
        (torus (range ∘ (D.pushforward (σ a) hσ).upper)) J}
      (IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m))
      (IsHatClass (range ∘ (D.pushforward (σ a) hσ).lower)
        (range ∘ (D.pushforward (σ a) hσ).upper) (σ a (D.w m))) S
      (D.pushGenerator (σ a) hσ '' S) (L 0) K T (symmetricHomeomorph (σ a)) 𝒬 t t' := by
  have hoff : ∀ z ∉ W, Ψ a z = symmetricHomeomorph (d := D.d) (σ a) z := fun z hz => by
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective z
    exact (hF.apply_of_notMem _ (mem_univ a) q hz).trans (symmetricMap_mk _ q).symm
  have hlW : Disjoint (torus (range ∘ D.lower)) W := disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (Or.inl hs)
  have huW : Disjoint (torus (range ∘ D.upper)) W := disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (Or.inr hs)
  have hA : ∀ s ∈ torus (range ∘ D.lower), Ψ a s = symmetricHomeomorph (d := D.d) (σ a) s :=
    fun s hs => hoff s (disjoint_left.1 hlW hs)
  have hB : ∀ s ∈ torus (range ∘ D.upper), Ψ a s = symmetricHomeomorph (d := D.d) (σ a) s :=
    fun s hs => hoff s (disjoint_left.1 huW hs)
  have hΦ : ∀ (x y : D.Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u →
        (((Ψ a).toHomeomorph : C(_, _)).comp u).HomotopicWith ((symmetricMap (σ a)).comp u)
          (IsWhitneyDisk (torus (range ∘ (D.pushforward (σ a) hσ).lower))
            (torus (range ∘ (D.pushforward (σ a) hσ).upper))
            (symmetricHomeomorph (σ a) x.1) (symmetricHomeomorph (σ a) y.1)) := fun x y u hu => by
    obtain ⟨w, hwc, -, hhom⟩ := hF.exists_homotopicWith_comparisonMap (subset_univ _)
      (mem_ball.2 (lt_add_one (dist a a₀))) hlW huW hu
    have h1 : ((Ψ a).toHomeomorph : C(_, _)).comp u = (symmetricMap (σ a)).comp w :=
      ContinuousMap.ext fun z => by
        show Ψ a (u z) = SymmetricProductSpace.map (σ a) (w z)
        rw [hwc z, map_comparisonMap]
    rw [h1]
    exact MaslovTransport.homotopicWith_comp (symmetricMap (σ a)) (D.mapsTo_push (σ a) D.lower)
      (D.mapsTo_push (σ a) D.upper) rfl rfl hhom.symm
  have hα := FarFloer.Signs.image_torus_of_entrywise hA
  have hβ := FarFloer.Signs.image_torus_of_entrywise hB
  have hi : Intertwines (Ψ a) (L 1) K := hL1 ▸ intertwines_pullbackPath (Ψ a) K
  obtain ⟨F, hFt⟩ := FloerAnalysis.Orientation.exists_framedTori D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper
  obtain ⟨hfwd, hbwd⟩ := exists_agreeAlong (hh := hσ) hA hB hΦ A' hP
  refine signedLink_of_agreeAlong (𝒦 := {K | A'.IsPath K}) hα hβ
    (isIsotopicRel_of_isTrivialisedFamily hF hTW a)
    (FarFloer.Signs.hasTransports_of_tamed hFt fun _ h => h) (fun _ h => h) hL hLc hLP hi
    (FarFloer.Signs.isTamedPath_of_isPath hK) hK (fun x x' hx => ?_) (fun x y x' y' hx hy φ => ?_)
    (hL1 ▸ hsum) hfwd hbwd
  · obtain rfl : x' = D.pushGenerator (σ a) hσ x := Subtype.ext (hx.symm.trans (hA _ x.2.1))
    exact (Equiv.injective _).mem_set_image.symm
  · obtain rfl : x' = D.pushGenerator (σ a) hσ x := Subtype.ext (hx.symm.trans (hA _ x.2.1))
    obtain rfl : y' = D.pushGenerator (σ a) hσ y := Subtype.ext (hy.symm.trans (hA _ y.2.1))
    have hmatch : classImage hα hβ hx hy φ = D.pushClass (σ a) hσ x.1 y.1 φ := by
      induction φ using Quot.ind with
      | mk u => exact Quot.sound (hΦ x y u.1 u.2)
    rw [hmatch]
    exact and_congr (forall_congr' fun μ => iff_congr (D.isMaslovIndex_pushClass_iff _ hσ x y φ μ)
      Iff.rfl) (forall_congr' fun k => iff_congr
        (D.isClassMultiplicity_pushClass_iff _ hσ x.1 y.1 φ (D.w m) k) Iff.rfl)

end FurtherProofs.ContactClass

end
