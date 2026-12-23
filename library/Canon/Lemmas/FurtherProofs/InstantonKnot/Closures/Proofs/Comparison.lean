/-
Two closures of one sutured manifold differ by a regluing.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.NoTori
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureOrientation
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus
import Canon.Lemmas.Sutured.ClosureSurface
import Canon.Surface.ClosedOriented
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceCollar

/-!
# Comparison of closures

Two closures of one sutured manifold whose auxiliary surfaces correspond differ by cutting along the
surface and gluing again after an orientation-preserving homeomorphism.

## Main result

* `InstantonKnot.exists_oriented_isReglued_closure`: the comparison.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}
  {μ : M ≃ₜ M'} {e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli} {r : Fin γ.numAnnuli → Circle ≃ₜ Circle}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  {oY : Manifold.Orientation I Y} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [T2Space Z] {oZ : Manifold.Orientation I Z}
  {S S' : Type*} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S] [TopologicalSpace S']
  [CompactSpace S'] [ConnectedSpace S']

/-- **Closures whose auxiliary surfaces correspond differ by a regluing.**  The collar `u` of the
surface of the first may be chosen. -/
theorem exists_isReglued_closure (hT : γ.tori = ∅) (i : Fin γ.numAnnuli)
    (hμ : IsSuturedHomeomorph γ γ' μ e r) (C : γ.Closure oY) (D : γ'.Closure oZ) {τ : C.T ≃ₜ D.T}
    (hτ : ∀ i z, τ (C.edge i z) = D.edge (e i) (r i z)) {u : S × ℝ → Y} (hu : IsOpenEmbedding u)
    (hd : IsDual C.dual u) {u' : S' × ℝ → Z} (hu' : IsOpenEmbedding u') (hd' : IsDual D.dual u') :
    ∃ (v : S × ℝ → Z) (φ : S ≃ₜ S) (Ψ : Y ≃ Z), IsReglued u v φ Ψ ∧ IsDual D.dual v ∧
      (∀ x ∉ γ.rMinus, Ψ (C.inclM x) = D.inclM (μ x)) ∧
        ∀ q : Icc (-1 : ℝ) 1 × C.T, (q.1 : ℝ) ≠ -1 → Ψ (C.inclT q) = D.inclT (q.1, τ q.2) := by
  obtain ⟨f, g, h⟩ := exists_isHeight hT
  have h' := h.comp_symm hμ
  have : CompactSpace C.T := C.isOfType.compactSpace
  let σ : M ⊕ Icc (-1 : ℝ) 1 × C.T ≃ₜ M' ⊕ Icc (-1 : ℝ) 1 × C.T := μ.sumCongr (.refl _)
  have hσ : piecesHeight (f ∘ μ.symm) g ∘ σ = piecesHeight f g := by
    funext x
    rcases x with x | p
    · exact congrArg f (μ.symm_apply_apply x)
    · rfl
  have hq := isFolding_pieces h C (.refl C.T)
  have hr := hσ ▸ (isFolding_pieces h' D τ).comp σ
  have hqr : ∀ x x', piecesHeight f g x = piecesHeight f g x' →
      (pieces C (.refl C.T) x = pieces C (.refl C.T) x' ↔
        (pieces D τ ∘ σ) x = (pieces D τ ∘ σ) x') := fun x x' he => by
    rw [pieces_eq_iff h C _ he, glued_iff hμ hτ]
    exact (pieces_eq_iff h' D τ (x := σ x) (x' := σ x')
      ((congrFun hσ x).trans (he.trans (congrFun hσ x').symm))).symm
  have hu0 : range (fun p => u (p, 0)) =
      pieces C (.refl C.T) '' {x | piecesHeight f g x = 1} := by
    rw [image_pieces_top h]
    ext y
    rw [← hd.eq_one_iff, C.dual_eq_one]
    rfl
  obtain ⟨h1, h2⟩ := eventually_sides h i C (.refl C.T) hu hd
  obtain ⟨v, φ, Ψ, hv, hΨ⟩ := hq.exists_isReglued (continuous_piecesHeight h) hr hqr hu hu0 h1 h2
  -- the surface goes to the surface
  have hmid : range (fun p => v (p, 0)) = D.surface := by
    have h3 : range (fun p => v (p, 0)) = Ψ '' range fun p => u (p, 0) := by
      rw [← range_comp]
      exact congrArg range (funext fun p => (hv.apply_of_nonpos p 0 le_rfl).symm)
    rw [h3, hu0, image_image, ← image_pieces_top h' D τ, ← σ.surjective.image_preimage
      {x | piecesHeight (f ∘ μ.symm) g x = 1}, image_image]
    refine (image_congr fun x hx => ?_).trans (congrArg _ ?_)
    · exact hΨ x (by rw [show piecesHeight f g x = 1 from hx]; norm_num)
    · ext x
      exact (congrFun hσ x).congr_left.symm
  have hsurf : ∀ p, v (p, 0) ∈ D.surface := fun p => hmid ▸ mem_range_self p
  have hoff : ∀ p t x, t ≠ 0 → pieces C (.refl C.T) x = u (p, t) →
      piecesHeight f g x ≠ 1 ∧ piecesHeight f g x ≠ -1 := fun p t x ht hx => by
    refine hq.ne_of_notMem fun h3 => ht ?_
    obtain ⟨p', hp⟩ := hu0.superset (hx ▸ h3)
    exact (Prod.mk.inj (hu.injective hp)).2.symm
  have him := fun p => (hv.isOpenEmbedding_target.continuous.tendsto (p, 0)).eventually
    (eventually_im_dual h' (e i) D τ hu' hd' (hsurf p))
  have hline : ∀ p : S, Tendsto (fun t => (p, t)) (𝓝 (0 : ℝ)) (𝓝 (p, 0)) := fun p =>
    Continuous.tendsto (by fun_prop) 0
  refine ⟨v, φ, Ψ, hv, ⟨hd'.continuous, hd'.norm_eq_one, fun z => ?_, fun p => ?_, fun p => ?_⟩,
    fun x hx => hΨ (.inl x) fun h3 => hx ((h.eq_neg_one_iff x).1 h3),
    fun q hq => hΨ (.inr q) fun h3 => hq ((h.eq_neg_one_iff' _ q.1.2).1 h3)⟩
  · rw [hmid, D.dual_eq_one]
    rfl
  · filter_upwards [((hline p).eventually (him p)).filter_mono nhdsWithin_le_nhds,
      ((hline (φ.symm p)).eventually (h2 _)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h3 h4 (h5 : 0 < t)
    obtain ⟨x, hx, hx0⟩ := h4 h5
    have h6 := hoff _ _ x h5.ne' hx
    have h7 := hv.apply_of_pos (φ.symm p) t h5
    rw [φ.apply_symm_apply, ← hx, hΨ x h6.2] at h7
    exact (h3 (σ x) h7).2 ((congrFun hσ x).trans_lt hx0) ((congrFun hσ x).trans_ne h6.2)
  · filter_upwards [((hline p).eventually (him p)).filter_mono nhdsWithin_le_nhds,
      ((hline p).eventually (h1 _)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h3 h4 (h5 : t < 0)
    obtain ⟨x, hx, hx0⟩ := h4 h5
    have h6 := hoff _ _ x h5.ne hx
    have h7 := hv.apply_of_nonpos p t h5.le
    rw [← hx, hΨ x h6.2] at h7
    exact (h3 (σ x) h7).1 (hx0.trans_eq (congrFun hσ x).symm) ((congrFun hσ x).trans_ne h6.1)

/-- The interior of the sutured manifold reaches the collar on both sides of the surface. -/
theorem exists_interior_sides (hT : γ.tori = ∅) (i : Fin γ.numAnnuli) (C : γ.Closure oY)
    {u : S × ℝ → Y} (hu : IsOpenEmbedding u) (hd : IsDual C.dual u) :
    (∃ p, ∃ t < 0, ∃ x, (𝓡∂ 3).IsInteriorPoint x ∧ C.inclM x = u (p, t)) ∧
      ∃ p, ∃ t > 0, ∃ x, (𝓡∂ 3).IsInteriorPoint x ∧ C.inclM x = u (p, t) := by
  obtain ⟨f, g, h⟩ := exists_isHeight hT
  obtain ⟨δ, hδ, hsign⟩ := hd.exists_band hu
  have key : ∀ x₀, C.inclM x₀ ∈ C.surface → ∀ P : M → Prop, (∀ᶠ x in 𝓝 x₀, P x) →
      ∃ x, (𝓡∂ 3).IsInteriorPoint x ∧ P x ∧ ∃ p t, |t| < δ ∧ C.inclM x = u (p, t) ∧
        (0 < f x → (C.dual (u (p, t))).im < 0) ∧ (f x < 0 → 0 < (C.dual (u (p, t))).im) := by
    intro x₀ hx₀ P hP
    obtain ⟨p₀, hp₀⟩ := (hd.eq_one_iff _).1 ((C.dual_eq_one _).2 hx₀)
    obtain ⟨x, hx, h1, h2, ⟨p, t⟩, ht, h3⟩ := (mem_closure_iff_frequently.1
      ((𝓡∂ 3).dense_interior x₀)).and_eventually (hP.and
        ((C.inclM.continuous.continuousAt.eventually
          (eventually_im_dual h i C (.refl C.T) hu hd hx₀)).and
            (C.inclM.continuous.continuousAt.eventually ((hu.isOpenMap _ (isOpen_lt
              continuous_snd.abs (continuous_const (y := δ)))).mem_nhds
                ⟨(p₀, 0), by simpa using hδ, hp₀⟩)))) |>.exists
    have hb : ∀ {s : Set M}, s ⊆ (𝓡∂ 3).boundary M → x ∉ s := fun hs hxs =>
      ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1 (hs hxs) hx
    have hbd := γ.boundary_eq.superset
    refine ⟨x, hx, h1, p, t, ht, h3.symm, fun h4 => h3 ▸ (h2 (.inl x) rfl).1 h4 fun h5 => ?_,
      fun h4 => h3 ▸ (h2 (.inl x) rfl).2 h4 fun h5 => ?_⟩
    · exact hb (fun _ hz => hbd (.inl (.inl (.inl hz)))) ((h.eq_one_iff x).1 h5)
    · exact hb (fun _ hz => hbd (.inl (.inl (.inr hz)))) ((h.eq_neg_one_iff x).1 h5)
  have hp : γ.collar i (1, 2) ∈ γ.rPlus := (γ.mem_rPlus_iff i _).2 (by norm_num)
  have hm : γ.collar i (1, -2) ∈ γ.rMinus := (γ.mem_rMinus_iff i _).2 (by norm_num)
  constructor
  · obtain ⟨x, hx, h1, p, t, ht, h2, h3, -⟩ := key _ (.inl ⟨_, hp, rfl⟩) _
      (h.continuous.continuousAt.eventually_const_lt (show 0 < f (γ.collar i (1, 2)) by
        rw [(h.eq_one_iff _).2 hp]; exact one_pos))
    exact ⟨p, t, (hsign p t ht).1.1 (h3 h1), x, hx, h2⟩
  · obtain ⟨x, hx, h1, p, t, ht, h2, -, h3⟩ := key _
      (C.top_eq_bottom.superset (.inl ⟨_, hm, rfl⟩)) _
        (h.continuous.continuousAt.eventually_lt_const (show f (γ.collar i (1, -2)) < 0 by
          rw [(h.eq_neg_one_iff _).2 hm]; norm_num))
    exact ⟨p, t, (hsign p t ht).2.1 (h3 h1), x, hx, h2⟩

section Smooth

variable {M M' Y Z : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}
  {μ : M ≃ₜ M'} {e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli} {r : Fin γ.numAnnuli → Circle ≃ₜ Circle}
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **Two closures of one sutured manifold differ by a regluing**, if their auxiliary surfaces
correspond.  The gluing map preserves orientation.  The collar `u` of the surface of the first may
be chosen. -/
theorem exists_oriented_isReglued_closure (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) (i : Fin γ.numAnnuli)
    (hμ : IsSuturedHomeomorph γ γ' μ e r) (C : γ.Closure oY) (D : γ'.Closure oZ) {τ : C.T ≃ₜ D.T}
    (hτ : ∀ i z, τ (C.edge i z) = D.edge (e i) (r i z)) {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [ConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) {u : S × ℝ → Y}
    (hu : IsOpenEmbedding u) (hd : IsDual C.dual u) :
    ∃ (v : S × ℝ → Z) (φ : S ≃ₜ S) (Ψ : Y ≃ Z), IsReglued u v φ Ψ ∧
      oS.HomeomorphPreserves oS φ ∧ IsDual D.dual v ∧
      (∀ x ∉ γ.rMinus, Ψ (C.inclM x) = D.inclM (μ x)) ∧
        ∀ q : Icc (-1 : ℝ) 1 × C.T, (q.1 : ℝ) ≠ -1 → Ψ (C.inclT q) = D.inclT (q.1, τ q.2) := by
  have hT := GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hb
  obtain ⟨S', _, _, _, _, _, _, -, -, u', -, -, hu', hd', -⟩ :=
    exists_closureCollar (hμ.meets_annuli hb) D
  obtain ⟨v, φ, Ψ, h1, h2, h3, h4⟩ := exists_isReglued_closure hT i hμ C D hτ hu hd hu' hd'
  obtain ⟨h5, h6⟩ := exists_interior_sides hT i C hu hd
  refine ⟨v, φ, Ψ, h1, h1.homeomorphPreserves (oY := oY) (oZ := oZ) oS ?_ ?_, h2, h3, h4⟩
  · obtain ⟨p, t, ht, x, hx, hxu⟩ := h5
    exact ⟨p, t, ht, hxu ▸ keepsSignAt_inclM hμ C D hx h3⟩
  · obtain ⟨p, t, ht, x, hx, hxu⟩ := h6
    exact ⟨p, t, ht, hxu ▸ keepsSignAt_inclM hμ C D hx h3⟩

end Smooth

end FurtherProofs.InstantonKnot
