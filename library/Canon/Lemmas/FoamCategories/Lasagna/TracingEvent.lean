/-
Planar events through isotopies whose traces are foams.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.Checks.MarkedSurface.AmbientIsotopy
import Canon.Lemmas.FloerLinks.TraceMatching.Ends
import Canon.Lemmas.FoamCategories.Lasagna.MarkedPoints

/-!
# Planar events and traces

The map of an isotopy of the plane is made of the traces of an isotopy with the same end.  So the
isotopy of a planar event may be chosen such that its own traces are foams.

## Main results

* `FoamCat.IsTracingMap.isIsotopyMap`: an isotopy whose traces are foams has their map.
* `Supplements.IsIsotopyMap.exists_isTracingMap`: the map of an isotopy is made of the traces of
  one that ends like it on every resolution.
* `Supplements.IsIsotopyMap.image_webSupport`: an isotopy with a map carries every resolution.
* `FoamCat.IsIsotopyMap.congr`: the maps of an isotopy are those of any other with its end.
* `FoamCat.IsIsotopyMap.carriesDiagram`: an isotopy with a map carries the diagram.
* `FoamCat.isPlanarEvent_iff`: planar events through such isotopies.
-/

open GlFoam Knot
open scoped Manifold ContDiff

namespace Supplements

open FoamCat FloerLinks.TraceMatching

variable {N : ℕ} {D D' : DrawnDiagram} {φ ψ : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {f : GradedChainMap N D D' 0}

/-- **The map of an isotopy** is made of the traces of one that ends like it on every resolution. -/
theorem IsIsotopyMap.exists_isTracingMap (h : IsIsotopyMap ψ σ f) : ∃ φ : PlaneIsotopy,
    (∀ r, Set.EqOn (φ.toFun 1) (ψ.toFun 1) (webSupport (D.resolution r))) ∧
      IsTracingMap φ σ f := by
  obtain ⟨-, χ, φ, hχ, hφ, hf⟩ := h
  refine ⟨φ, fun r x hx => ?_, hf⟩
  obtain ⟨r', hr'⟩ := exists_matched hf.1 hf.2.1 σ r
  obtain ⟨W, hW, -⟩ := (hf.2.2.2 r r').2 hr'
  exact (χ.toFun 1).injective
    ((hχ r' _ (image_webSupport hW ▸ Set.mem_image_of_mem _ hx)).trans (hφ 1 x))

/-- **An isotopy with a map carries every resolution** onto the matched one. -/
theorem IsIsotopyMap.image_webSupport (h : IsIsotopyMap ψ σ f) {r : D.State} {r' : D'.State}
    (hr : ∀ c, (r c : ℕ) = r' (σ c)) :
    ψ.toFun 1 '' webSupport (D.resolution r) = webSupport (D'.resolution r') := by
  obtain ⟨φ, hφ, hf⟩ := IsIsotopyMap.exists_isTracingMap h
  obtain ⟨W, hW, -⟩ := (hf.2.2.2 r r').2 hr
  rw [← FloerLinks.TraceMatching.image_webSupport hW]
  exact Set.image_congr fun x hx => (hφ r hx).symm

end Supplements

namespace FoamCat

section

variable {N : ℕ} {D D' : DrawnDiagram} {φ ψ : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {f : GradedChainMap N D D' 0}

/-- An isotopy that ends like one that carries the diagram carries it, too. -/
theorem CarriesDiagram.congr (h : CarriesDiagram D D' φ σ)
    (he : Set.EqOn (φ.toFun 1) (ψ.toFun 1) (markedSupport D)) : CarriesDiagram D D' ψ σ := by
  obtain ⟨hc, hσ, hp, ho⟩ := h
  have htail : ∀ e, ψ.toFun 1 (D.tail e) = φ.toFun 1 (D.tail e) := fun e =>
    (he (.inl ⟨e, rfl⟩)).symm
  have hhead : ∀ e, ψ.toFun 1 (D.head e) = φ.toFun 1 (D.head e) := fun e => by
    obtain ⟨e', he', -⟩ := D.existsUnique_next e
    rw [← he', htail]
  have hplain : ∀ e, D.IsPlain e → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ψ.toFun 1 (AffineMap.lineMap (D.tail e) (D.head e) s) =
        φ.toFun 1 (AffineMap.lineMap (D.tail e) (D.head e) s) := fun e hpe s hs => by
    refine (he (.inr (Set.mem_biUnion (show e ∈ {e | D.IsPlain e} from hpe) ?_))).symm
    rw [segment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩
  refine ⟨fun c => ?_, hσ, ?_, fun e e' hpe hpe' s t s' t' hs ht hs' ht' h₁ h₂ => ?_⟩
  · rw [htail, hhead, htail, hhead]
    exact hc c
  · rw [← hp]
    exact Set.image_congr fun x hx => (he (.inr hx)).symm
  · rw [hplain e hpe s hs] at h₁
    rw [hplain e hpe t ht] at h₂
    exact ho e e' hpe hpe' s t s' t' hs ht hs' ht' h₁ h₂

/-- An isotopy whose traces are foams has the map made of them. -/
theorem IsTracingMap.isIsotopyMap (h : IsTracingMap ψ σ f) : IsIsotopyMap ψ σ f :=
  ⟨h.2.2.1, PlaneIsotopy.refl, ψ, fun _ _ _ => rfl, fun _ _ => rfl, h⟩

/-- An isotopy with a map carries the one diagram onto the other. -/
theorem IsIsotopyMap.carriesDiagram (h : IsIsotopyMap ψ σ f) : CarriesDiagram D D' ψ σ :=
  h.1

/-- The maps of an isotopy are those of any other that ends like it on every resolution. -/
theorem IsIsotopyMap.congr (h : IsIsotopyMap φ σ f)
    (he : ∀ r, Set.EqOn (φ.toFun 1) (ψ.toFun 1) (webSupport (D.resolution r))) :
    IsIsotopyMap ψ σ f := by
  obtain ⟨χ, hχ, hf⟩ := Supplements.IsIsotopyMap.exists_isTracingMap h
  have hc := Checks.MarkedSurface.continuous_symm_of_locallyConnected ψ.2.1
  let δ : PlaneIsotopy := ⟨fun t => (ψ.toFun t).symm.trans (χ.toFun t),
    χ.2.1.comp (continuous_fst.prodMk hc), fun x => by
      show χ.toFun 0 ((ψ.toFun 0).symm x) = x
      rw [(ψ.toFun 0).symm_apply_eq.2 (ψ.2.2 x).symm]
      exact χ.2.2 x⟩
  refine ⟨h.1.congr fun x hx => he 0 (Supplements.markedSupport_subset_webSupport hf.1 0 hx), δ,
    χ, fun r' x' hx' => ?_, fun t x => congrArg (χ.toFun t) ((ψ.toFun t).symm_apply_apply x).symm,
    hf⟩
  obtain ⟨r, hr⟩ := Supplements.exists_matched hf.2.1 hf.1 σ.symm r'
  rw [← Supplements.IsIsotopyMap.image_webSupport h (r := r) fun c => by
    rw [hr, σ.symm_apply_apply]] at hx'
  obtain ⟨x, hx, rfl⟩ := hx'
  show χ.toFun 1 ((ψ.toFun 1).symm (φ.toFun 1 x)) = _
  rw [he r hx, (ψ.toFun 1).symm_apply_apply, hχ r hx, he r hx]

end

/-- **Planar events.**  The isotopy between the diagrams may be taken with foams as traces. -/
theorem isPlanarEvent_iff {N : ℕ} {k : Type} [CommRing k] {X Y : DrawnLink}
    {E : LinkCobordism X.link Y.link} {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} :
    IsPlanarEvent N k X Y E f ↔
      ∃ (ψ : PlaneIsotopy) (σ : Fin X.diagram.numCrossings ≃ Fin Y.diagram.numCrossings)
        (F : GradedChainMap N X.diagram Y.diagram 0)
        (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents)
        (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
        IsTracingMap ψ σ F ∧ f = F.homologyMap k ∧ IsTracedBy X Y E Φ ∧
        Continuous (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (H t)) ∧
        Set.EqOn (H 0) X.chart (diagramSupport X.diagram) ∧
        Set.EqOn (H 1) (fun x => Y.chart (ψ.toFun 1 x)) (markedSupport X.diagram) := by
  constructor
  · rintro ⟨ψ, σ, F, Φ, H, h, hf, hE, hH, hdraw, h₀, h₁⟩
    obtain ⟨φ, hφ, hF⟩ := Supplements.IsIsotopyMap.exists_isTracingMap h
    exact ⟨φ, σ, F, Φ, H, hF, hf, hE, hH, hdraw, h₀, fun x hx => (h₁ hx).trans (congrArg Y.chart
      (hφ 0 (Supplements.markedSupport_subset_webSupport hF.1 0 hx)).symm)⟩
  · rintro ⟨ψ, σ, F, Φ, H, hF, h⟩
    exact ⟨ψ, σ, F, Φ, H, hF.isIsotopyMap, h⟩

end FoamCat
