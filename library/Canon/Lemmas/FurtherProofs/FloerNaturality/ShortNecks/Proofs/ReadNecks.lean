/-
Short necks over a marked multi-diagram, read on one surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks

/-!
# Reading the necks of a marked multi-diagram

A diffeomorphism that fixes the circles and the basepoints of a multi-diagram does not change its
diagrams over a marked surface.  So the short necks of these diagrams are short necks over the
marked surface with the marking changed by the diffeomorphism, read on one surface.

## Main results

* `FurtherProofs.FloerNaturality.IsShortNeck.exists_of_eq`: short necks on equal diagrams.
* `FurtherProofs.FloerNaturality.pair_markedMulti_eq`: the diagrams are equal.
* `FurtherProofs.FloerNaturality.IsShortNeck.isMultiNeck`: the necks, read on one surface.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Transport

/-- Marked surfaces with the same map to the same surface are equal. -/
theorem markedSurface_ext {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
    [ChartedSpace ℂ T] [RiemannSurface T] {f g : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
    (hf : IsOrientationPreservingOn f univ) (hg : IsOrientationPreservingOn g univ)
    (h : ∀ x, f x = g x) : (⟨T, f, hf⟩ : MarkedSurface S) = ⟨T, g, hg⟩ := by
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

variable {D₁ D₂ : PointedDiagram} {N₁ : NeckPlace D₁} {N₂ : NeckPlace D₂}
  {c₁ : BoundaryCoordinates D₁.Surface 1} {c₂ : BoundaryCoordinates D₂.Surface 1} {l : ℝ}
  {h₁ : IsShrunkCoordinate c₁ N₁.coord l} (h₂ : IsShrunkCoordinate c₂ N₂.coord l)
  {A₁ : AnalyticData D₁} {A₂ : AnalyticData D₂} {J₁ : D₁.target.Path D₁.d}
  {J₂ : D₂.target.Path D₂.d} {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {X₁ : MarkedSurface (ModelSurface c₁)}
  {X₂ : MarkedSurface (ModelSurface c₂)} {A' : AnalyticData (N₁.model h₁)}
  {Q₁ : (markedDiagram (N₁.model h₁) X₁).target.Path (D₁.d + 1)}
  {Q₂ : (markedDiagram (N₂.model h₂) X₂).target.Path (D₂.d + 1)}

/-- **Short necks on equal diagrams**, for data with the same open set and the same metric. -/
theorem IsShortNeck.exists_of_eq (h : IsShortNeck N₁ h₁ A₁ J₁ U K b P X₁ A' Q₁) (e : D₁ = D₂)
    (hN : HEq N₁.coord N₂.coord) (hc : HEq c₁ c₂) (hV : HEq A₁.nearDiagonal A₂.nearDiagonal)
    (hg : HEq A₁.metric A₂.metric) (hJ : HEq J₁ J₂) (hX : HEq X₁ X₂) (hQ : HEq Q₁ Q₂) :
    ∃ A'', IsShortNeck N₂ h₂ A₂ J₂ U K b P X₂ A'' Q₂ := by
  subst e
  obtain ⟨n₁, _, _⟩ := N₁
  obtain ⟨n₂, _, _⟩ := N₂
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hJ
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hQ
  have hV := eq_of_heq hV
  have hg := eq_of_heq hg
  have hpath : ∀ L : D₁.target.Path D₁.d, A₁.IsPath L ↔ A₂.IsPath L := fun L =>
    iff_of_eq (congrArg₂ (fun V g => IsNearlySymmetricPathFor SymmetricProductSpace.mk V g L) hV hg)
  exact ⟨A', h.toIsNeckMarking, ⟨h.hasAreaBound, hg ▸ h.metric_old, h.norm_le⟩, h.isPath, h.eq_I,
    fun s hs p hp => (h.split s hs p hp).imp fun L hL => ⟨(hpath L).1 hL.1, hL.2⟩⟩

/-- The disc of a neck misses the circles and the basepoints of an equal diagram. -/
theorem NeckPlace.disjoint_of_eq (N : NeckPlace D₁) (e : D₁ = D₂) (hc : HEq N.coord c₂) :
    Disjoint (c₂.coord 0).source
      (Manifold3.circleSet D₂.lower ∪ Manifold3.circleSet D₂.upper ∪ range D₂.w) := by
  subst e
  obtain rfl := eq_of_heq hc
  exact N.disjoint

end Transport

section Pair

variable {n : ℕ} {D : MultiDiagram n} {Z : MarkedSurface D.Surface}
  {ψ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hψ : IsOrientationPreservingOn ψ univ)
  (hfix : ∀ x ∈ circleUnion D ∪ range D.w, ψ x = x)

include hfix in
/-- A diffeomorphism that fixes the circles does not change the diagrams of the pairs. -/
theorem pair_markedMulti_eq {i j : Fin n} (hij : i ≠ j) :
    (markedMulti D Z).pair i j hij =
      markedDiagram (D.pair i j hij) (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) := by
  have h1 : ∀ i, (fun m => Z.map ∘ D.curve i m) =
      fun m => (markedThrough ⟨D.Surface, ψ, hψ⟩ Z).map ∘ D.curve i m := fun i =>
    funext fun m => funext fun t =>
      congrArg Z.map (hfix _ (.inl (mem_iUnion₂.2 ⟨i, m, t, rfl⟩))).symm
  have h2 : Z.map ∘ D.w = (markedThrough ⟨D.Surface, ψ, hψ⟩ Z).map ∘ D.w :=
    funext fun m => congrArg Z.map (hfix _ (.inr ⟨m, rfl⟩)).symm
  have h3 := h1 i
  have h4 := h1 j
  simp only [markedMulti, imageDiagram, MultiDiagram.pair, markedDiagram,
    PointedDiagram.pushforward]
  congr 1

end Pair

section Torus

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {c : BoundaryCoordinates S 1} {Z : MarkedSurface S} {c' : BoundaryCoordinates Z.Carrier 1}
  (h : IsMatched c c' Z.map) {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)

/-- The diffeomorphism of the torus may be applied before or after the marking of the surface. -/
theorem extendTorusDiffeomorph_sewnDiffeomorph (q : ModelSurface c) :
    extendTorusDiffeomorph hσ h.target' (sewnDiffeomorph h q) =
      sewnDiffeomorph h (extendTorusDiffeomorph hσ h.target q) := by
  rcases mem_oldMap_target_or c q with hq | hq
  · have hx := (oldMap c).map_target hq
    rw [← (oldMap c).right_inv hq, sewnDiffeomorph_oldMap h hx, extendTorusDiffeomorph_oldMap hσ
      h.target hx, sewnDiffeomorph_oldMap h hx, extendTorusDiffeomorph_oldMap hσ h.target'
        (h.mem_oldMap_source hx)]
  · have hy := (newMap c).map_target hq
    have hy' : (newMap c).symm q ∈ (newMap c').source := by
      rwa [newMap_source c' h.target', ← newMap_source c h.target]
    rw [← (newMap c).right_inv hq, sewnDiffeomorph_newMap h hy, extendTorusDiffeomorph_newMap hσ
      h.target hy, extendTorusDiffeomorph_newMap hσ h.target' hy']
    exact (sewnDiffeomorph_newMap h
      (FloerTheory.AbsoluteGrading.mapsTo_newMap_source h.target σ.injective hσ hy)).symm

variable {ρ σ₁ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hρ : ∀ y ∈ (torusCoordinates.coord 0).source, ρ y = y)
  (hσ₁ : ∀ y ∈ (torusCoordinates.coord 0).source, σ₁ y = y) (hc : (c.coord 0).target = ball 0 4)

/-- The extensions of two diffeomorphisms of the torus, one after the other. -/
theorem extendTorusDiffeomorph_comp (h : ∀ y, σ₁ y = ρ (σ y)) (q : ModelSurface c) :
    extendTorusDiffeomorph hσ₁ hc q =
      extendTorusDiffeomorph hρ hc (extendTorusDiffeomorph hσ hc q) := by
  rcases mem_oldMap_target_or c q with hq | hq
  · have hx := (oldMap c).map_target hq
    rw [← (oldMap c).right_inv hq, extendTorusDiffeomorph_oldMap hσ₁ hc hx,
      extendTorusDiffeomorph_oldMap hσ hc hx, extendTorusDiffeomorph_oldMap hρ hc hx]
  · have hy := (newMap c).map_target hq
    rw [← (newMap c).right_inv hq, extendTorusDiffeomorph_newMap hσ₁ hc hy,
      extendTorusDiffeomorph_newMap hσ hc hy, h]
    exact (extendTorusDiffeomorph_newMap hρ hc
      (FloerTheory.AbsoluteGrading.mapsTo_newMap_source hc σ.injective hσ hy)).symm

end Torus

/-- Short necks read on an equal surface. -/
theorem IsNeckOver.of_eq {D : PointedDiagram} {N : NeckPlace D}
    {c : BoundaryCoordinates D.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
    {Z : MarkedSurface D.Surface} {A : AnalyticData D}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)}
    {U : Set AngleTorus} {K : ℝ≥0} {r b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
    {X X' : MarkedSurface (ModelSurface c)}
    {Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace X.Carrier (D.d + 1))}
    {Q' : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace X'.Carrier (D.d + 1))}
    (h : IsNeckOver N hc A J U K r P b X Q) (e : X = X') (hQ : HEq Q Q') :
    IsNeckOver N hc A J U K r P b X' Q' := by
  subst e
  exact eq_of_heq hQ ▸ h

section Read

variable {D : MultiDiagram 3} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) {δ : Fin 3 → Circle → AngleTorus}
  (hδ : IsTorusSystem δ) {i j : Fin 3} (hij : i ≠ j) {Δ : MultiAnalyticData D}
  {Z : MarkedSurface D.Surface} {ψ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
  (hψ : IsOrientationPreservingOn ψ univ) (hfix : ∀ x ∈ circleUnion D ∪ range D.w, ψ x = x)
  {N' N₁ : MultiPlace (markedMulti D Z)}
  (hN : IsMatched N.coord N'.coord (markedThrough ⟨D.Surface, ψ, hψ⟩ Z).map) {t : ℝ} (ht : 0 ≤ t)
  {c' : BoundaryCoordinates Z.Carrier 1} (hc' : IsShrunkCoordinate c' N'.coord (Real.exp (-t) / 2))
  {r l b : ℝ} (hr : IsShrunkCoordinate N₁.coord N'.coord r) (hc₁ : IsShrunkCoordinate c' N₁.coord l)
  {σ ρ σ₁ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
  (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)
  (hρ : ∀ y ∈ (torusCoordinates.coord 0).source, ρ y = y)
  (hσ₁ : ∀ y ∈ (torusCoordinates.coord 0).source, σ₁ y = y)
  {A : AnalyticData ((markedMulti D Z).pair i j hij)} {P : MarkedPath (M := D) Z}
  {U : Set AngleTorus} {K : ℝ≥0} {S : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  {A' : AnalyticData ((N₁.pair hij).model hc₁)}
  {Q : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace (ModelSurface c') (D.d + 1))}

include hfix hr in
/-- **A short neck over the marked multi-diagram** is one for two of the families, read on one
surface. -/
theorem IsShortNeck.isMultiNeck
    (h : IsShortNeck (N₁.pair hij) hc₁ A P U K b S
      (torusMarking (D := (markedMulti D Z).pair i j hij) hc₁.target hσ₁) A' Q)
    (hρσ : ∀ y, σ₁ y = ρ (σ y)) (hb : Real.exp (-t) / 2 ≤ b)
    (hV : A.nearDiagonal = (markedData (markedThrough ⟨D.Surface, ψ, hψ⟩ Z)
      (Δ.pairData i j hij)).nearDiagonal)
    (hg : A.metric = (markedData (markedThrough ⟨D.Surface, ψ, hψ⟩ Z)
      (Δ.pairData i j hij)).metric) :
    IsMultiNeck N hc hδ hij Δ (Z := markedThrough ⟨D.Surface, ψ, hψ⟩ Z) P U K r S b hσ
      (markedThrough (sewnMarking (stretchedSurface N.coord N.target
        (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) t)
          (IsMatched.stretched (Z := markedThrough ⟨D.Surface, ψ, hψ⟩ Z) hN hc ht hc'))
        (torusMarking (D := (markedMulti D Z).pair i j hij) hc₁.target hρ)) Q := by
  have e := pair_markedMulti_eq hψ hfix hij (Z := Z)
  let N₂' : NeckPlace (markedDiagram (D.pair i j hij) (markedThrough ⟨D.Surface, ψ, hψ⟩ Z)) :=
    ⟨N'.coord, N'.target, (N'.pair hij).disjoint_of_eq e HEq.rfl⟩
  let N₂ : NeckPlace (markedDiagram (D.pair i j hij) (markedThrough ⟨D.Surface, ψ, hψ⟩ Z)) :=
    ⟨N₁.coord, N₁.target, (N₁.pair hij).disjoint_of_eq e HEq.rfl⟩
  obtain ⟨A'', h''⟩ := h.exists_of_eq (N₂ := N₂) (c₂ := c') hc₁
    (A₂ := markedData (markedThrough ⟨D.Surface, ψ, hψ⟩ Z) (Δ.pairData i j hij)) (J₂ := P)
    (X₂ := torusMarking (D := (markedMulti D Z).pair i j hij) hc₁.target hσ₁) (Q₂ := Q) e HEq.rfl
    HEq.rfl (heq_of_eq hV) (heq_of_eq hg) HEq.rfl HEq.rfl HEq.rfl
  have hneck := IsNeckOver.mk (N := N.pair hij) (hc := hc)
    (Z := markedThrough ⟨D.Surface, ψ, hψ⟩ Z) (A := Δ.pairData i j hij) (J := P) (U := U) (K := K)
    (r := r) (P := S) N₂' hN t ht hb hc' N₂ hr hc₁
    (torusMarking (D := (markedMulti D Z).pair i j hij) hc₁.target hσ₁) A'' Q h''
  exact hneck.of_eq (markedSurface_ext _ _ fun q => (extendTorusDiffeomorph_comp hσ hρ hσ₁
    hc₁.target hρσ _).trans (congrArg _ (extendTorusDiffeomorph_sewnDiffeomorph
      (IsMatched.stretched (Z := markedThrough ⟨D.Surface, ψ, hψ⟩ Z) hN hc ht hc') hσ q))) HEq.rfl

end Read

end FurtherProofs.FloerNaturality

end
