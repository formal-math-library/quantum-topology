/-
The signs of a diagram are locally constant along a curve of marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.NearbySigns
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.PushedSigns
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Persistence

/-!
# The signs over marked surfaces are locally constant

Let the complex structure of the surface of a pointed diagram move along a smooth curve of marked
surfaces, and let nearly symmetric paths with regular discs of index at most one move continuously
over it.  Then the diagrams at nearby times have the same signs.

## Main definitions

* `FurtherProofs.ContactClass.markedPlaced P X`: a placed diagram with the complex structure of a
  marked surface.
* `FurtherProofs.ContactClass.pushedPlaced P X Y`: its image on a second marked surface.

## Main results

* `FurtherProofs.ContactClass.eventually_haveSameSigns`: nearby times.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality Metric
  FurtherProofs.FloerNaturality
open FloerAnalysis.Degeneration (Cls Orbits)
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FurtherProofs.ContactClass

/-- Over a marked surface that has not moved the complex structure is carried to itself. -/
theorem pullbackPath_complexStructurePath {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {X Y : MarkedSurface S} (e : Y = X)
    {Φ : SymmetricProductSpace X.Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace Y.Carrier d}
    (hΦ : ∀ p : Fin d → X.Carrier, Φ (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk fun k => X.map.symm.trans Y.map (p k)) :
    pullbackPath Φ (complexStructurePath (SymmetricProductSpace Y.Carrier d)) =
      complexStructurePath (SymmetricProductSpace X.Carrier d) := by
  subst e
  obtain rfl : Φ = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact (hΦ p).trans (congrArg SymmetricProductSpace.mk (funext fun k =>
      Y.map.apply_symm_apply (p k)))
  exact pullbackPath_refl _

/-- Analytic data of one of two equal diagrams are data of the other one. -/
theorem exists_data_of_eq {D D' : PointedDiagram} (e : D = D') (A : AnalyticData D') :
    ∃ A' : AnalyticData D, ∀
      (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (K' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)),
      HEq K K' → (A'.IsPath K ↔ A.IsPath K') := by
  subst e
  exact ⟨A, fun K K' h => by rw [eq_of_heq h]⟩

section Curve

variable {D : PointedDiagram} {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface}
  {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c t).Carrier D.d)}

/-- **The paths along a curve of marked surfaces are nearby paths**, read on the surface at the time
zero through a family that is trivialised off a given neighbourhood of the diagonal. -/
theorem exists_isNearbyPaths (hc : IsContinuousCurve A.nearDiagonal c J)
    (hJ : ∀ t, (markedData (c t) A).IsPath (J t))
    {V : Set (SymmetricProductSpace (c 0).Carrier D.d)} (hV : IsOpen V)
    (hdV : repeatedTuples (c 0).Carrier D.d ⊆ V)
    (hVA : V ⊆ (markedData (c 0) A).nearDiagonal) :
    ∃ (τ : ℝ → ℝ) (W : Set (SymmetricProductSpace (c 0).Carrier D.d))
      (Φ : ∀ a, SymmetricProductSpace (c 0).Carrier D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
        𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (c (τ a)).Carrier D.d),
      ContDiff ℝ ∞ τ ∧ (∀ᶠ a in 𝓝 (0 : ℝ), τ a = a) ∧ W ⊆ V ∧
      IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
        (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A).metric
        (fun a => (markedData (c (τ a)) A).metric) univ 0 W ∧
      (∀ a, Φ a '' (markedData (c 0) A).nearDiagonal = (markedData (c (τ a)) A).nearDiagonal) ∧
      IsNearbyPaths (markedData (c 0) A) Φ id (fun a => pullbackPath (Φ a) (J (τ a))) 0 (J 0)
        (𝓝 0) := by
  obtain ⟨ε, τ, W, Φ, hε, hτ, hτid, -, hWV, hF⟩ :=
    hc.isSurfaceFamily.exists_isTrivialisedFamily isOpen_univ (mem_univ (0 : ℝ))
      (g := fun t => (markedData (c t) A).metric)
      (fun t _ => (markedData (c t) A).toNearlySymmetricData.metric_mul_I)
      (fun t _ => metric_markedData (c t) A) hV hdV
  have hWA := hWV.trans hVA
  have hτev : ∀ᶠ a in 𝓝 (0 : ℝ), τ a = a := eventually_of_mem (ball_mem_nhds 0 hε) hτid
  have himg : ∀ a, Φ a '' (markedData (c 0) A).nearDiagonal =
      (markedData (c (τ a)) A).nearDiagonal := fun a => by
    rw [(hF.isInducedOff hWA (mem_univ a)).image_eq, nearDiagonal_markedData,
      nearDiagonal_markedData]
    exact image_image_marking A.nearDiagonal (c 0) (c (τ a))
  refine ⟨τ, W, Φ, hτ, hτev, hWV, hF, himg, .of_eq_pullback hF hWA (hJ 0) tendsto_id
    (hc.tendsto τ W Φ _ _ hτ hτev (nearDiagonal_markedData (c 0) A ▸ hWA) hF)
    (Eventually.of_forall fun a =>
      (isAlmostComplexPath_iff (intertwines_pullbackPath (Φ a) _)).1 (hJ (τ a)).1)
    (Eventually.of_forall fun a s hs x hx => ?_)⟩
  refine ContinuousLinearMap.ext fun v => mfderiv_injective (Φ a) x ?_
  exact (intertwines_pullbackPath (Φ a) _ s x v).trans (((hJ (τ a)).2.1 s hs _
    (himg a ▸ mem_image_of_mem _ hx) _).trans
      (intertwines_pullbackPath (Φ a) (complexStructurePath _) s x v).symm)

end Curve

variable {Y : Type}

/-- The placed diagram `P` with the complex structure of a marked surface. -/
abbrev markedPlaced (P : PlacedSet Y) (X : MarkedSurface P.diagram.Surface) : PlacedSet Y where
  diagram := markedDiagram P.diagram X
  lowerBody := P.lowerBody
  upperBody := P.upperBody
  map := P.map ∘ X.map.symm
  gens := markedGenerator P.diagram X '' P.gens

variable [TopologicalSpace Y] {P : PlacedSet Y} {A : AnalyticData P.diagram}
  {c : ℝ → MarkedSurface P.diagram.Surface}
  {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin P.diagram.d → ℂ)
    (SymmetricProductSpace (c t).Carrier P.diagram.d)}

/-- The image of the diagram of one marked surface, placed in the manifold. -/
abbrev pushedPlaced (P : PlacedSet Y) (X X' : MarkedSurface P.diagram.Surface)
    (hh : IsOrientationPreservingOn (X.map.symm.trans X'.map) univ) : PlacedSet Y where
  diagram := (markedDiagram P.diagram X).pushforward (X.map.symm.trans X'.map) hh
  lowerBody := P.lowerBody
  upperBody := P.upperBody
  map := P.map ∘ X'.map.symm
  gens := (markedDiagram P.diagram X).pushGenerator (X.map.symm.trans X'.map) hh ''
    (markedGenerator P.diagram X '' P.gens)

/-- The image of the diagram of one marked surface is the diagram of the other one. -/
theorem isMovedBy_pushedPlaced (hemb : Topology.IsEmbedding P.map)
    (X X' : MarkedSurface P.diagram.Surface)
    (hh : IsOrientationPreservingOn (X.map.symm.trans X'.map) univ) (hk : P.diagram.k = 1) :
    IsMovedBy (P := pushedPlaced P X X' hh) (Q := markedPlaced P X') (Homeomorph.refl Y)
      (Homeomorph.refl X'.Carrier) := by
  have hc : ∀ c : Fin P.diagram.d → Circle → P.diagram.Surface,
      range (fun i => range (Homeomorph.refl X'.Carrier ∘ X.map.symm.trans X'.map ∘ X.map ∘ c i)) =
        range (range ∘ fun i => X'.map ∘ c i) := fun c => congrArg range (funext fun i =>
    congrArg range (funext fun t => congrArg X'.map (X.map.symm_apply_apply (c i t))))
  refine ⟨fun θ => ⟨1, fun y => by simp⟩, (image_id _).symm, (image_id _).symm, rfl,
    hemb.comp X'.map.symm.toHomeomorph.isEmbedding, mdifferentiable_id, mdifferentiable_id,
    hc _, hc _, fun m m' => ?_, fun x x' hx => ?_⟩
  · have : Subsingleton (Fin P.diagram.k) := by rw [hk]; infer_instance
    obtain rfl := Subsingleton.elim m m'
    exact congrArg X'.map (X.map.symm_apply_apply (P.diagram.w m)).symm
  · have hxx : x.1 = x'.1 := by
      obtain ⟨p, σ, hp, hq⟩ := hx
      exact hp.symm.trans (((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩).trans hq)
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, Subtype.ext ((pushGenerator_markedGenerator X X' hh y).symm.trans hxx)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩,
        Subtype.ext ((pushGenerator_markedGenerator X X' hh y).trans hxx.symm)⟩

/-- Along a curve of marked surfaces the diagram at the time zero and its images on the nearby
surfaces have the same signs. -/
theorem eventually_haveSameSigns_pushedPlaced (hc : IsContinuousCurve A.nearDiagonal c J)
    (hJ : ∀ t, (markedData (c t) A).IsPath (J t)) (hk : P.diagram.k = 1)
    (hS : ∀ x ∈ P.gens, ∀ y : P.diagram.Generator,
      Nonempty (Cls P.diagram.lower P.diagram.upper x y) → y ∈ P.gens)
    (hord : HasDomainOrder P.diagram P.gens) [Fact ((1 : ℝ≥0∞) ≤ 4)]
    (hlow : IsLowRegular (D := markedDiagram P.diagram (c 0)) 4
      (markedGenerator P.diagram (c 0) '' P.gens) (J 0)) :
    ∀ᶠ t in 𝓝 0, ∃ hh : IsOrientationPreservingOn ((c 0).map.symm.trans (c t).map) univ,
      HaveSameSigns (markedPlaced P (c 0)) (pushedPlaced P (c 0) (c t) hh) (J 0) (J t)
          (fun x : markedGenerator P.diagram (c 0) '' P.gens => x.1)
          (fun x => (markedDiagram P.diagram (c 0)).pushGenerator _ hh x.1) ∧
        HaveSameSigns (pushedPlaced P (c 0) (c t) hh) (markedPlaced P (c 0)) (J t) (J 0)
          (fun x : markedGenerator P.diagram (c 0) '' P.gens =>
            (markedDiagram P.diagram (c 0)).pushGenerator _ hh x.1) fun x => x.1 := by
  obtain ⟨τ, W, Φ, -, hτ, hWV, hF, himg, H⟩ := exists_isNearbyPaths hc hJ
    (markedData (c 0) A).toNearlySymmetricData.isOpen_nearDiagonal
    (markedData (c 0) A).toNearlySymmetricData.diagonal_subset subset_rfl
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  set A₀ := markedData (c 0) A with hA₀
  obtain ⟨-, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := A₀.exists_isNearlySymmetric
  have : CompactSpace (c 0).Carrier := (c 0).map.toHomeomorph.compactSpace
  have htame := FarFloer.Signs.eventually_isTamedPath_pullbackPath hF hWV hdiag
    (pullbackPath_complexStructurePath (congrArg c hτ.self_of_nhds) (hF.apply_base)) hg (hJ 0)
    (markedDiagram P.diagram (c 0)).isCurveFamily_lower
    (markedDiagram P.diagram (c 0)).isCurveFamily_upper
    (markedDiagram P.diagram (c 0)).contMDiff_lower (markedDiagram P.diagram (c 0)).contMDiff_upper
    hVT
  have hS₀ := isClassClosed_marked (c 0) hS
  have hord₀ := hasDomainOrder_marked (c 0) hord
  have hsum := eventually_finsum_diskSign_eq H hF hWV (hJ 0) hk hS₀ hlow hord₀
    (htame.mono fun a ha => ha _ (by rw [himg a]; exact hJ (τ a)))
  set Q : ℝ → Prop := fun t =>
    ∃ hh : IsOrientationPreservingOn ((c 0).map.symm.trans (c t).map) univ,
      HaveSameSigns (markedPlaced P (c 0)) (pushedPlaced P (c 0) (c t) hh) (J 0) (J t)
          (fun x : markedGenerator P.diagram (c 0) '' P.gens => x.1)
          (fun x => (markedDiagram P.diagram (c 0)).pushGenerator _ hh x.1) ∧
        HaveSameSigns (pushedPlaced P (c 0) (c t) hh) (markedPlaced P (c 0)) (J t) (J 0)
          (fun x : markedGenerator P.diagram (c 0) '' P.gens =>
            (markedDiagram P.diagram (c 0)).pushGenerator _ hh x.1) (fun x => x.1) with hQ
  show ∀ᶠ t in 𝓝 0, Q t
  filter_upwards [hsum, htame, hτ, H.eventually_isLowRegular hF hWV (hJ 0) hk hp hp' hS₀ hlow hord₀]
    with a hsa hta hτa hreg
  rw [← hτa]
  have hball : a ∈ ball (0 : ℝ) (|a| + 1) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_add_one _
  have hh : IsOrientationPreservingOn ((c 0).map.symm.trans (c (τ a)).map) univ :=
    hF.isOrientationPreservingOn (mem_univ a) A₀.toNearlySymmetricData.metric_mul_I
  obtain ⟨A', hA'⟩ := exists_data_of_eq (pushforward_markedDiagram (c 0) (c (τ a)) hh)
    (markedData (c (τ a)) A)
  have hpath := fun K => hA' K K HEq.rfl
  have hK := (hpath (J (τ a))).2 (hJ (τ a))
  have hlow' : IsLowRegular (D := (markedDiagram P.diagram (c 0)).pushforward _ hh) 4
      ((markedDiagram P.diagram (c 0)).pushGenerator _ hh ''
        (markedGenerator P.diagram (c 0) '' P.gens)) (J (τ a)) := by
    have h1 := hreg.carried hF hWV (subset_univ _) hball hh
    rwa [show pullbackPath (Φ a).symm (pullbackPath (Φ a) (J (τ a))) = J (τ a) from
      transport_pullbackPath (J (τ a))] at h1
  let X' : MarkedSurface (c 0).Carrier := ⟨(c (τ a)).Carrier, _, hh⟩
  exact ⟨hh, haveSameSigns_of_isTrivialisedFamily (D := markedDiagram P.diagram (c 0))
    (A := A₀) (J := J 0) (S := markedGenerator P.diagram (c 0) '' P.gens)
    (lb := P.lowerBody) (ub := P.upperBody) (g := P.map ∘ (c 0).map.symm)
    (R := fun a => (c (τ a)).Carrier) (σ := fun a => (c 0).map.symm.trans (c (τ a)).map)
    (Ψ := Φ) (a := a) (L := J (τ a)) (ι := P.map ∘ (c (τ a)).map.symm) hF hWV hh A'
    (fun K hK => hta K (by rw [himg a]; exact (hpath K).1 hK)) hK hk
    (fun p => congrArg P.map ((c (τ a)).map.symm_apply_apply _))
    (fun x hx y _ φ hφ => finite_orbits_of_isLowRegular hK hk hp hp' (isClassClosed_marked X' hS₀)
      hlow' (hasDomainOrder_marked X' hord₀) (mem_image_of_mem _ hx)
      (((markedDiagram P.diagram (c 0)).isMaslovIndex_pushClass_iff _ hh x y φ 1).2 hφ)) hsa⟩

/-- **The signs are locally constant** along a curve of marked surfaces. -/
theorem eventually_haveSameSigns (hc : IsContinuousCurve A.nearDiagonal c J)
    (hJ : ∀ t, (markedData (c t) A).IsPath (J t)) (hk : P.diagram.k = 1)
    (hemb : Topology.IsEmbedding P.map)
    (hS : ∀ x ∈ P.gens, ∀ y : P.diagram.Generator,
      Nonempty (Cls P.diagram.lower P.diagram.upper x y) → y ∈ P.gens)
    (hord : HasDomainOrder P.diagram P.gens) [Fact ((1 : ℝ≥0∞) ≤ 4)]
    (hlow : IsLowRegular (D := markedDiagram P.diagram (c 0)) 4
      (markedGenerator P.diagram (c 0) '' P.gens) (J 0)) :
    ∀ᶠ t in 𝓝 0,
      HaveSameSigns (markedPlaced P (c 0)) (markedPlaced P (c t)) (J 0) (J t)
          (fun x : P.gens => markedGenerator P.diagram (c 0) x.1)
          (fun x => markedGenerator P.diagram (c t) x.1) ∧
        HaveSameSigns (markedPlaced P (c t)) (markedPlaced P (c 0)) (J t) (J 0)
          (fun x : P.gens => markedGenerator P.diagram (c t) x.1)
          fun x => markedGenerator P.diagram (c 0) x.1 := by
  filter_upwards [eventually_haveSameSigns_pushedPlaced hc hJ hk hS hord hlow]
    with t ⟨hh, h1, h2⟩
  have M := isMovedBy_pushedPlaced hemb (c 0) (c t) hh hk
  obtain ⟨A', hA'⟩ := exists_data_of_eq (pushforward_markedDiagram (c 0) (c t) hh)
    (markedData (c t) A)
  have ht := FarFloer.Signs.isTamedPath_of_isPath (A := A') ((hA' (J t) (J t) HEq.rfl).2 (hJ t))
  have ht' := FarFloer.Signs.isTamedPath_of_isPath (A := markedData (c t) A) (hJ t)
  let f : P.gens → markedGenerator P.diagram (c 0) '' P.gens :=
    fun x => ⟨_, mem_image_of_mem _ x.2⟩
  have hcar : ∀ x : P.gens, Carries (Homeomorph.refl (c t).Carrier)
      ((markedDiagram P.diagram (c 0)).pushGenerator _ hh (f x).1).1
      (markedGenerator P.diagram (c t) x.1).1 := fun x => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (markedGenerator P.diagram (c t) x.1).1
    exact ⟨p, Equiv.refl _, hp.trans (pushGenerator_markedGenerator (c 0) (c t) hh x.1).symm, hp⟩
  exact ⟨(h1.comp f).trans (M.symm.haveSameSigns hk hk ht' ht (intertwinesPaths_refl _)
    fun x => (hcar x).symm) (hk ▸ one_pos), (M.haveSameSigns hk hk ht ht' (intertwinesPaths_refl _)
      hcar).trans (h2.comp f) (hk ▸ one_pos)⟩

end FurtherProofs.ContactClass

end
