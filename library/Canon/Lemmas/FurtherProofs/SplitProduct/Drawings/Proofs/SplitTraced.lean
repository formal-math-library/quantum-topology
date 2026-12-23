/-
Movie maps of isotopies with disjoint regular projections respect the split product.
-/
import Canon.Lemmas.FloerLinks.EventValues.Proofs.DrawnDirection
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.SplitRedraw
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.UnionFamily

/-!
# Traced cobordisms and the split product

When two links and a link drawn as their union side by side move with regular projections that do
not meet, one motion of the plane carries all three diagrams, so the movie map of the union is
the split product of those of the two links.

* `FurtherProofs.SplitProduct.movedLink`: a drawing carried along.
* `FurtherProofs.SplitProduct.exists_moved`: a traced cobordism as a motion and a redrawing.
* `FurtherProofs.SplitProduct.movieMap_splitMul_traced`: **traced cobordisms.**
-/

open Set GlFoam FoamCat Knot
open FloerLinks
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- A drawing carried along by a homeomorphism of the plane onto the last link of a family. -/
abbrev movedLink (X : DrawnLink)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents)
    (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (h : Draws X.diagram (Φ 1) (X.chart.trans g)) : DrawnLink :=
  ⟨X.diagram, X.uncoloured, X.apart, X.numComponents, Φ 1, X.chart.trans g, h⟩

/-- **A traced cobordism is a motion of the diagram followed by a redrawing.** -/
theorem exists_moved {X X' : DrawnLink} {S : LinkCobordism X.link X'.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    (hS : IsTracedBy X X' S Φ) (h₀ : Draws X.diagram (Φ 0) X.chart)
    {G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hG : Continuous fun p : ℝ × (ℝ × ℝ) => G p.1 p.2)
    (hG₀ : ∀ x, G 0 x = x)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (X.chart.trans (G t))) :
    ∃ R : LinkCobordism (Φ 1) X'.link, (LinkCobordism.cylinder (Φ 1)).SameFrames R ∧
      ∀ f, IsMovieMap N k (movedLink X Φ (G 1) (hdraw 1 ⟨zero_le_one, le_rfl⟩)) X' R f →
        IsMovieMap N k X X' S f := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsl := EventValues.isSliceAt_of_draws hS h₀ (fun _ _ => rfl) h1
  obtain ⟨E, hE⟩ := S.exists_sameFrames_of_isSliceAt (M₀ := X.link) (M₁ := Φ 1)
    S.toSlab.slice_zero hsl
  set c := LinkCobordism.cylinder X'.link
  obtain ⟨R, hR⟩ := c.exists_sameFrames_of_isSliceAt (M₀ := Φ 1) (M₁ := X'.link)
    (Canon.LinkCobordism.IsSliceAt.transfer S.toSlab.slice_one hsl c.toSlab.slice_zero)
    c.toSlab.slice_one
  refine ⟨R, (LinkCobordism.sameFrames_cylinder hsl S.toSlab.slice_one).trans hR, fun f hf => ?_⟩
  obtain ⟨C, hC, hid⟩ := exists_isotopyMap_refl (N := N) X.uncoloured
  have he : IsMovieMap N k X (movedLink X Φ (G 1) (hdraw 1 h1)) E LinearMap.id :=
    .event (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, C, Φ, fun t => X.chart.trans (G t),
      hC.isIsotopyMap, (homologyMap_eq_id k C hid).symm, ⟨hS.1, fun t ht x => by
        rw [← hE.carrier_eq]; exact hS.2 t ht x⟩,
      hG.comp (continuous_fst.prodMk (X.chart.continuous.comp continuous_snd)), hdraw,
      fun x _ => hG₀ (X.chart x), fun _ _ => rfl⟩) (LinkCobordism.SameFrames.refl E).isotopicB
  have := IsMovieMap.comp he hf ((LinkCobordism.isotopic_stack_cylinder S).comp
    (hE.stack hR).isotopicB)
  rwa [LinearMap.comp_id] at this

variable {X X' Y Y' Z Z' : DrawnLink} {S : LinkCobordism X.link X'.link}
  {S' : LinkCobordism Y.link Y'.link} {T : LinkCobordism Z.link Z'.link}
  {f : KhR N k X.diagram →ₗ[k] KhR N k X'.diagram}
  {g : KhR N k Y.diagram →ₗ[k] KhR N k Y'.diagram}
  {h : KhR N k Z.diagram →ₗ[k] KhR N k Z'.diagram}

/-- **Cobordisms traced by links of regular projection, with disjoint projections.** -/
theorem movieMap_splitMul_traced (hone : Ball.HasOneMovieMap N k)
    (hZ : IsBeside X Y Z) (hZ' : IsBeside X' Y' Z')
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) Y.numComponents}
    (hS : IsTracedBy X X' S Φ) (hS' : IsTracedBy Y Y' S' Ψ)
    (hΦ₀ : Draws X.diagram (Φ 0) X.chart) (hΨ₀ : Draws Y.diagram (Ψ 0) Y.chart)
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram X.numComponents, P.IsProjectionOf (Φ t))
    (hΨ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram Y.numComponents, P.IsProjectionOf (Ψ t))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1,
      Disjoint (planeProj '' (Φ t).carrier) (planeProj '' (Ψ t).carrier))
    (hT : T.carrier = S.carrier ∪ S'.carrier)
    (hf : IsMovieMap N k X X' S f) (hg : IsMovieMap N k Y Y' S' g) (hh : IsMovieMap N k Z Z' T h)
    (x : KhR N k X.diagram) (y : KhR N k Y.diagram) :
    h (splitMul N k hZ.sideBySide x y) = splitMul N k hZ'.sideBySide (f x) (g y) := by
  obtain ⟨B⟩ := exists_beside hZ.sideBySide X.uncoloured Y.uncoloured Z.uncoloured
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the carriers at the ends are those of the links
  have hends : ∀ {A A' : DrawnLink} {U : LinkCobordism A.link A'.link}
      {Ω : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) A.numComponents},
      IsTracedBy A A' U Ω →
        (Ω 0).carrier = A.link.carrier ∧ (Ω 1).carrier = A'.link.carrier := fun {A A' U Ω} hU =>
    ⟨Set.ext fun p => ((hU.2 0 h0 p).symm.trans ⟨fun hp => ⟨hp, h0⟩, And.left⟩).trans
        ((Set.ext_iff.1 U.toSlab.slice_zero.1 p).trans (Set.ext_iff.1 A.link.image_toPeriodOne p)),
      Set.ext fun p => ((hU.2 1 h1 p).symm.trans ⟨fun hp => ⟨hp, h1⟩, And.left⟩).trans
        ((Set.ext_iff.1 U.toSlab.slice_one.1 p).trans (Set.ext_iff.1 A'.link.image_toPeriodOne p))⟩
  obtain ⟨hΦZ, hΦ'⟩ := hends hS
  obtain ⟨hΨZ, hΨ'⟩ := hends hS'
  have hne := ne_of_disjoint_proj (hd 0 h0)
  have hdraw₀ : Draws Z.diagram ((Φ 0).append (Ψ 0) hne) Z.chart :=
    B.draws_append hΦ₀ hΨ₀ hne Z.draws.1
      (exists_isProjectionOf_append (hΦ 0 h0) (hΨ 0 h0) (hd 0 h0) hne) hZ.chart_left hZ.chart_right
  obtain ⟨e, -, -⟩ := EventValues.exists_reparam_of_draws hdraw₀ Z.draws
    (by rw [Link.carrier_append, hΦZ, hΨZ, hZ.carrier_eq])
  obtain ⟨W, ι, κ, hWc, hW, hW₀⟩ :=
    exists_unionFamily hS.1 hS'.1 hΦ hΨ hd (Fin.equiv_iff_eq.1 ⟨e⟩)
  have hZd : Draws Z.diagram (W 0) Z.chart := hW₀ _ _ fun _ => hdraw₀
  have htr : IsTracedBy Z Z' T W := ⟨hWc, fun t ht p => by
    rw [hT, (hW t ht).1]
    exact or_congr (hS.2 t ht p) (hS'.2 t ht p)⟩
  obtain ⟨G, φ, hG, hG₀, hφ, hφc, hφ₀, hGW⟩ :=
    PlanarStep.exists_planeMotion hWc fun t ht => (hW t ht).2.1
  have hZm : ∀ t ∈ Icc (0 : ℝ) 1, Draws Z.diagram (W t) (Z.chart.trans (G t)) := fun t ht =>
    PlanarStep.draws_motion hZd (fun i => (hWc i).continuous) (fun t ht => (hW t ht).2.1) hG hG₀
      hφ hφc hφ₀ hGW ht
  have hXm : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (X.chart.trans (G t)) := fun t ht =>
    PlanarStep.draws_motion hΦ₀ (fun i => (hS.1 i).continuous) hΦ hG hG₀
      (φ := fun t i => φ t (ι i)) (fun t i => hφ t _) (fun i => hφc _) (fun i => hφ₀ _)
      (fun t ht i s => by rw [← (hW 0 h0).2.2.1, hGW t ht, (hW t ht).2.2.1]) ht
  have hYm : ∀ t ∈ Icc (0 : ℝ) 1, Draws Y.diagram (Ψ t) (Y.chart.trans (G t)) := fun t ht =>
    PlanarStep.draws_motion hΨ₀ (fun i => (hS'.1 i).continuous) hΨ hG hG₀
      (φ := fun t j => φ t (κ j)) (fun t i => hφ t _) (fun i => hφc _) (fun i => hφ₀ _)
      (fun t ht j s => by rw [← (hW 0 h0).2.2.2, hGW t ht, (hW t ht).2.2.2]) ht
  obtain ⟨R, hR, hRm⟩ := exists_moved (N := N) (k := k) hS hΦ₀ hG hG₀ hXm
  obtain ⟨R', hR', hRm'⟩ := exists_moved (N := N) (k := k) hS' hΨ₀ hG hG₀ hYm
  obtain ⟨Q, hQ, hQm⟩ := exists_moved (N := N) (k := k) htr hZd hG hG₀ hZm
  obtain ⟨f₁, hf₁, -⟩ := hone (movedLink X Φ (G 1) (hXm 1 h1)) X' R
  obtain ⟨g₁, hg₁, -⟩ := hone (movedLink Y Ψ (G 1) (hYm 1 h1)) Y' R'
  obtain ⟨h₁, hh₁, -⟩ := hone (movedLink Z W (G 1) (hZm 1 h1)) Z' Q
  rw [(hone X X' S).unique hf (hRm _ hf₁), (hone Y Y' S').unique hg (hRm' _ hg₁),
    (hone Z Z' T).unique hh (hQm _ hh₁)]
  exact movieMap_splitMul_redraw hone
    (X := movedLink X Φ (G 1) (hXm 1 h1)) (Y := movedLink Y Ψ (G 1) (hYm 1 h1))
    (Z := movedLink Z W (G 1) (hZm 1 h1))
    ⟨(hW 1 h1).1, hZ.sideBySide, fun p hp => congrArg (G 1) (hZ.chart_left hp),
      fun p hp => congrArg (G 1) (hZ.chart_right hp)⟩ hZ' hR hR' hQ hf₁ hg₁ hh₁ x y

end FurtherProofs.SplitProduct
