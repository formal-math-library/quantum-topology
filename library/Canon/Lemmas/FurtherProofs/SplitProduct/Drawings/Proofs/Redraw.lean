/-
Drawings of one link have trace maps that follow the link.
-/
import Canon.Lemmas.FloerLinks.Ball.MovieCore
import Canon.Lemmas.FloerLinks.SameLink.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.TraceFollow

/-!
# Redrawings as traces

Two drawings of one link are joined by planar isotopies along which the link rests, so the map of
the product cobordism between them is made of the traces of one isotopy, under which each plain
point stays on its arc of the projection between double points.

* `FurtherProofs.SplitProduct.exists_follower`: the traces of two joined drawings.
* `FurtherProofs.SplitProduct.exists_redraw`: **the map of a redrawing is made of such traces.**
-/

open Set GlFoam FoamCat Knot
open FloerLinks FloerLinks.TraceMatching CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

variable {N : ℕ} (k : Type) [CommRing k]

/-- The map of an isotopy along which the link rests is a movie map of the product. -/
theorem isMovieMap_of_step {a b : SameLink.Drawing L} {χ : PlaneIsotopy}
    {τ : Fin a.diagram.numCrossings ≃ Fin b.diagram.numCrossings}
    {G : GradedChainMap N a.diagram b.diagram 0} (hG : IsTracingMap χ τ G)
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws a.diagram L (H t))
    (h₀ : EqOn (H 0) a.chart (diagramSupport a.diagram))
    (h₁ : EqOn (H 1) (fun x => b.chart (χ.toFun 1 x)) (markedSupport a.diagram)) :
    IsMovieMap N k a.toDrawnLink b.toDrawnLink (LinkCobordism.cylinder L) (G.homologyMap k) :=
  IsMovieMap.event (X := a.toDrawnLink) (Y := b.toDrawnLink) (S := LinkCobordism.cylinder L)
    (E := LinkCobordism.cylinder L)
    (Or.inl ⟨χ, τ, G, fun _ => L, H, hG.isIsotopyMap, rfl,
      ⟨fun i => (contMDiff_iff_contDiff.1 (L.contMDiff i)).comp contDiff_snd,
        fun _ _ _ => Iff.rfl⟩, hH, hdraw, h₀, h₁⟩)
    ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      Set.image_id _, fun _ _ hφ => hφ⟩

/-- Movie maps made by chain maps compose to that of a composite chain map. -/
theorem isMovieMap_of_homMk_eq {X Y Z : DrawnLink} {S₁ : LinkCobordism X.link Y.link}
    {S₂ : LinkCobordism Y.link Z.link} {S : LinkCobordism X.link Z.link}
    {F : GradedChainMap N X.diagram Y.diagram 0} {G : GradedChainMap N Y.diagram Z.diagram 0}
    {H : GradedChainMap N X.diagram Z.diagram 0}
    (e : FoamKom.homMk (X := (⟨X.diagram⟩ : FoamKom N)) (Y := ⟨Z.diagram⟩) H =
      FoamKom.homMk (X := (⟨X.diagram⟩ : FoamKom N)) (Y := ⟨Y.diagram⟩) F ≫
        FoamKom.homMk (X := (⟨Y.diagram⟩ : FoamKom N)) (Y := ⟨Z.diagram⟩) G)
    (hf : IsMovieMap N k X Y S₁ (F.homologyMap k)) (hg : IsMovieMap N k Y Z S₂ (G.homologyMap k))
    (h : S.IsotopicB (S₁.stack S₂)) : IsMovieMap N k X Z S (H.homologyMap k) := by
  have e' := congrArg (FoamKom.homologyMap k) e
  rw [FoamKom.homologyMap_comp, FoamKom.homologyMap_homMk, FoamKom.homologyMap_homMk,
    FoamKom.homologyMap_homMk] at e'
  rw [e']
  exact .comp hf hg h

/-- **The traces of two joined drawings.** -/
theorem exists_follower (a b : SameLink.Drawing L) :
    ∃ (ρ : PlaneIsotopy) (σ : Fin a.diagram.numCrossings ≃ Fin b.diagram.numCrossings)
      (F : GradedChainMap N a.diagram b.diagram 0), IsTraceMap ρ σ F ∧
        Follows a.diagram a.chart b.chart ρ ∧
        IsMovieMap N k a.toDrawnLink b.toDrawnLink (LinkCobordism.cylinder L)
          (F.homologyMap k) := by
  obtain ⟨h, -⟩ := SameLink.isJoined N a b
  induction h with
  | refl =>
    obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) a.uncoloured
    refine ⟨_, _, F, isTraceMap_of_isTracingMap hF,
      fun x hx => JoinedIn.refl ⟨x, mem_freeSupport_of_plain hx, rfl⟩, ?_⟩
    rw [homologyMap_eq_id k F hid]
    exact isMovieMap_cylinder k a.toDrawnLink
  | @tail b c _ hs ih =>
    obtain ⟨ψ, σ, F, hF, hψ, hf⟩ := ih
    obtain ⟨χ, τ, G, H, hG, hH, hdraw, h₀, h₁⟩ := hs
    obtain ⟨ρ, hρ, K, hK, e⟩ := hF.trans (isTraceMap_of_isTracingMap hG)
    have hg := isMovieMap_of_step k hG hH hdraw h₀ h₁
    refine ⟨ρ, _, K, hK, fun x hx => ?_, ?_⟩
    · rw [hρ]
      refine (hψ x hx).trans ?_
      rw [image_freeSupport_of_draws a.draws b.draws]
      have hy : ψ.toFun 1 x ∈ plainSupport b.diagram := hF.plain.subset ⟨x, hx, rfl⟩
      refine JoinedIn.ofLine (f := fun t => H t (ψ.toFun 1 x))
        (hH.comp (continuous_id.prodMk continuous_const)).continuousOn
        (h₀ (mem_freeSupport_of_plain hy).1) (h₁ (.inr hy)) ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [image_freeSupport_of_draws b.draws (hdraw t ht)]
      exact ⟨_, mem_freeSupport_of_plain hy, rfl⟩
    · exact isMovieMap_of_homMk_eq k (X := a.toDrawnLink) (Y := b.toDrawnLink)
        (Z := c.toDrawnLink) e hf hg (LinkCobordism.isotopic_cylinder_stack _)

variable {k}

/-- **The map of a redrawing is made of traces that follow the link.** -/
theorem exists_redraw (hone : Ball.HasOneMovieMap N k) {X X' : DrawnLink}
    {S : LinkCobordism X.link X'.link} (hS : (LinkCobordism.cylinder X.link).SameFrames S)
    {f : KhR N k X.diagram →ₗ[k] KhR N k X'.diagram} (hf : IsMovieMap N k X X' S f) :
    ∃ (ρ : PlaneIsotopy) (σ : Fin X.diagram.numCrossings ≃ Fin X'.diagram.numCrossings)
      (F : GradedChainMap N X.diagram X'.diagram 0), IsTraceMap ρ σ F ∧
        Follows X.diagram X.chart X'.chart ρ ∧ f = F.homologyMap k := by
  let a : SameLink.Drawing X.link := ⟨X.diagram, X.chart, X.uncoloured, X.apart, X.draws⟩
  let b : SameLink.Drawing X.link :=
    ⟨X'.diagram, X'.chart, X'.uncoloured, X'.apart, SameLink.draws_of_sameFrames hS⟩
  obtain ⟨ρ, σ, F, hF, hρ, hg⟩ := exists_follower (N := N) k a b
  obtain ⟨R, hR, hid⟩ := exists_isTracingMap_id (N := N) X'.uncoloured
  have h2 : IsMovieMap N k b.toDrawnLink X' S (R.homologyMap k) :=
    IsMovieMap.event (X := b.toDrawnLink) (Y := X') (E := S) (S := S)
      (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, R, fun _ => X.link, fun _ => X'.chart,
        hR.isIsotopyMap, rfl,
        ⟨fun i => (contMDiff_iff_contDiff.1 (X.link.contMDiff i)).comp contDiff_snd,
          fun t _ x => by rw [← hS.carrier_eq]; exact Iff.rfl⟩,
        X'.chart.continuous.comp continuous_snd, fun _ _ => b.draws, fun _ _ => rfl,
        fun _ _ => rfl⟩) (LinkCobordism.SameFrames.refl S).isotopicB
  have h3 : IsMovieMap N k X X' S (F.homologyMap k) :=
    isMovieMap_of_homMk_eq k (X := X) (Y := b.toDrawnLink) (Z := X')
      (by rw [hid, Category.comp_id]) hg h2 (LinkCobordism.isotopic_cylinder_stack _)
  exact ⟨ρ, σ, F, hF, hρ, (hone X X' S).unique hf h3⟩

end FurtherProofs.SplitProduct
