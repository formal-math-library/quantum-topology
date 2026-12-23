/-
Embeddings of the surfaces that cap closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.AnnulusTopology
import Canon.Lemmas.FurtherNotions.CircleCapping.Capping
import Canon.Lemmas.FurtherNotions.CircleCapping.Continuation
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Lifts

/-!
# Embeddings of the caps

An embedding of the surfaces that cap closed boundaries is determined by the outgoing boundaries.

## Main results

* `FurtherNotions.CircleCapping.IsCapping.eq_of_outgoing`
* `FurtherNotions.CircleCapping.IsCapping.isExceptional_of_left`: gluing caps makes no new discs or
  annuli.
-/

open Set Filter Topology Function Manifold TopologicalSpace ChainFactorization
open FurtherNotions StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

/-- Holomorphic maps of a connected open part of the half-plane that agree near a point agree. -/
theorem eqOn_of_eventuallyEq {T : Type} [TopologicalSpace T] [T2Space T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T]
    {J : ∀ x : T, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : IsComplexFamily (n := 0) fun _ => J) {U : Set (EuclideanHalfSpace 2)} (hU : IsOpen U)
    (hc : IsPreconnected U) {φ ψ : EuclideanHalfSpace 2 → T}
    (hφ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x)
    (hψ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ x)
    (hφJ : ∀ x ∈ U, ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (planeI v) =
      J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v))
    (hψJ : ∀ x ∈ U, ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x (planeI v) =
      J (ψ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x v))
    {x₀ : EuclideanHalfSpace 2} (hx₀ : x₀ ∈ U) (h₀ : φ =ᶠ[𝓝 x₀] ψ) : EqOn φ ψ U := by
  let P : Opens (EuclideanHalfSpace 2) := ⟨U, hU⟩
  have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.1 hc
  have h1 : ∀ {f : EuclideanHalfSpace 2 → T},
      (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f x) →
        IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun p : P => f p.1 := fun hf p =>
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val P p) (hg := hf p.1 p.2)
  have h2 : ∀ {f : EuclideanHalfSpace 2 → T},
      (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f x) → ∀ p : P,
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun p : P => f p.1) p : Plane →L[ℝ] Plane) =
          mfderiv (𝓡∂ 2) (𝓡∂ 2) f p.1 := fun {f} hf p => by
    have h3 := mfderiv_comp (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (I'' := 𝓡∂ 2) (g := f)
      (f := (Subtype.val : P → EuclideanHalfSpace 2)) p ((hf p.1 p.2).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val (n := ∞) P p).mdifferentiableAt (by simp))
    rw [mfderiv_opens_subtype_val] at h3
    exact h3
  have h3 := eq_of_eventually_eq (isComplexFamily_planeI 0 (M := P) fun _ _ => rfl) hJ (h1 hφ)
    (h1 hψ) (fun p v => ((DFunLike.congr_fun (h2 hφ p) _).trans (hφJ p.1 p.2 v)).trans
      (congrArg (J (φ p.1)) (DFunLike.congr_fun (h2 hφ p) v).symm))
    (fun p v => ((DFunLike.congr_fun (h2 hψ p) _).trans (hψJ p.1 p.2 v)).trans
      (congrArg (J (ψ p.1)) (DFunLike.congr_fun (h2 hψ p) v).symm))
    (x₀ := ⟨x₀, hx₀⟩) (h₀.comp_tendsto continuous_subtype_val.continuousAt)
  exact fun x hx => congrFun h3 ⟨x, hx⟩

/-- Components with outgoing open boundaries are not discs or annuli. -/
theorem not_isExceptional_outgoing {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}
    (Z : OpenClosedFamily α β n) (k : Fin β.numOpen) (b : ExtendedSimplex n) (z : halfAnnulus) :
    ¬ IsExceptional (Z.outgoing (.inr k) b z) := by
  intro hx
  have hc : Continuous (Z.outgoing (.inr k) b) :=
    ((Z.isCollar_outgoing (.inr k)).1.isOpenEmbedding b).continuous
  have : PreconnectedSpace (collar (.inr k : Fin β.numClosed ⊕ Fin β.numOpen)) :=
    inferInstanceAs (PreconnectedSpace halfAnnulus)
  have h1 := (isPreconnected_range hc).subset_connectedComponent (mem_range_self z)
  have h2 : (comap (fun z : halfAnnulus => ‖z.1.1‖) (𝓝[<] (8 : ℝ))).NeBot := by
    refine comap_neBot fun s hs => ?_
    obtain ⟨r, hr, hr'⟩ := Filter.nonempty_of_mem (inter_mem hs (Ioo_mem_nhdsLT
      (show (1 : ℝ) < 8 by norm_num)))
    have h : ‖(EuclideanSpace.single 1 r : Plane)‖ = r := by simp [abs_of_pos (one_pos.trans hr'.1)]
    refine ⟨⟨⟨EuclideanSpace.single 1 r, by simp⟩, h.symm ▸ hr'.1, h.symm ▸ hr'.2⟩, ?_⟩
    exact mem_of_eq_of_mem h hr
  obtain ⟨w, hw⟩ := h2.nonempty_of_mem ((Z.tendsto_outgoing (.inr k) b).eventually
    hx.isCompact.compl_mem_cocompact)
  exact hw (h1 (mem_range_self w))

variable {L : Type u} {α α' : OpenClosedBoundary L} {β : OpenBoundary L} {n : ℕ}
  {A : OpenClosedFamily α β.1 0} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier} {θ : Fin (n + 1) → Fin (0 + 1)}
  {X : OpenClosedFamily α' α n} {Z : OpenClosedFamily α' β.1 n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → A.carrier → Z.carrier}

/-- Every component of the caps has an outgoing boundary. -/
theorem IsCapping.exists_outgoing_mem (hA : IsCapping A e g) (b : ExtendedSimplex 0)
    (y : A.carrier) : ∃ k, A.outgoing (.inr k) b (middlePoint 0) ∈ connectedComponent y := by
  rcases hA.mem_range b y with ⟨k, x, hx, rfl⟩ | ⟨k, z, rfl⟩
  · have hz : dilate (middlePoint 0).1 ∈ annulus 1 := by
      refine mem_annulus_of_norm (by norm_num) ?_ ?_ <;> rw [norm_dilate] <;>
        linarith [(middlePoint 0).2.1, (middlePoint 0).2.2]
    exact ⟨e (.inl k), mem_of_eq_of_mem (hA.outgoing_closed k b _) <|
      ((isPreconnected_annulus (by norm_num)).image (g k) fun x hx =>
        (hA.isLocalDiffeomorphAt k x hx).contMDiffAt.continuousAt.continuousWithinAt
        ).subset_connectedComponent (mem_image_of_mem _ hx) (mem_image_of_mem _ hz)⟩
  · have : PreconnectedSpace (collar (.inr k : Fin α.numClosed ⊕ Fin α.numOpen)) :=
      inferInstanceAs (PreconnectedSpace halfAnnulus)
    exact ⟨e (.inr k), mem_of_eq_of_mem (hA.outgoing_open k b _) <|
      (isPreconnected_range ((A.isCollar_incoming (.inr k)).1.isOpenEmbedding b).continuous
        ).subset_connectedComponent (mem_range_self z) (mem_range_self _)⟩

/-- The caps are not in discs or annuli. -/
theorem IsCapping.not_isExceptional_right (hA : IsCapping A e g)
    (h : OpenClosedFamily.IsComposite X (A.comap θ) Z i j) (b : ExtendedSimplex n) (y : A.carrier) :
    ¬ IsExceptional (j b y) := by
  obtain ⟨k, hk⟩ := hA.exists_outgoing_mem (ExtendedSimplex.map θ b) y
  have h1 := (h.right.isEmbeddingFamily.isOpenEmbedding b).continuous
    |>.image_connectedComponent_subset y (mem_image_of_mem _ hk)
  rw [IsExceptional, connectedComponent_eq h1]
  exact h.outgoing (.inr k) b (middlePoint 0) ▸ not_isExceptional_outgoing Z k b (middlePoint 0)

/-- Gluing the caps does not make new discs or annuli. -/
theorem IsCapping.isExceptional_of_left (hA : IsCapping A e g)
    (h : OpenClosedFamily.IsComposite X (A.comap θ) Z i j) (b : ExtendedSimplex n) {x : X.carrier}
    (hx : IsExceptional (i b x)) : IsExceptional x := by
  refine isExceptional_of_image (h.left.isEmbeddingFamily.isOpenEmbedding b) hx fun z hz => ?_
  refine (h.mem_range b z).resolve_right ?_
  rintro ⟨y, rfl⟩
  refine hA.not_isExceptional_right h b y ?_
  rwa [IsExceptional, ← connectedComponent_eq hz]

/-- Embeddings of the caps that agree on the outgoing boundaries agree. -/
theorem IsCapping.eq_of_outgoing (hA : IsCapping A e g) {β' : OpenClosedBoundary L}
    {W : OpenClosedFamily α' β' n}
    {F G : ExtendedSimplex n → A.carrier → W.carrier}
    (hF : OpenClosedFamily.IsEmbedding (A.comap θ) W F)
    (hG : OpenClosedFamily.IsEmbedding (A.comap θ) W G)
    (h : ∀ k b z, F b ((A.comap θ).outgoing k b z) = G b ((A.comap θ).outgoing k b z))
    (b : ExtendedSimplex n) (y : A.carrier) : F b y = G b y := by
  have hd : ∀ {F : ExtendedSimplex n → A.carrier → W.carrier},
      OpenClosedFamily.IsEmbedding (A.comap θ) W F → ∀ k, ∀ x ∈ annulus 1,
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun x => F b (g k x)) x := fun hF k x hx =>
    (hA.isLocalDiffeomorphAt k x hx).comp _ _ (hF.isEmbeddingFamily.isLocalDiffeomorph_apply b _)
  have hJ : ∀ {F : ExtendedSimplex n → A.carrier → W.carrier},
      OpenClosedFamily.IsEmbedding (A.comap θ) W F → ∀ k, ∀ x ∈ annulus 1, ∀ v : Plane,
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => F b (g k x)) x (planeI v) =
          W.J b (F b (g k x)) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => F b (g k x)) x v) :=
    fun {F} hF k x hx v => by
      have h1 := mfderiv_comp x (hF.mdifferentiableAt b (g k x))
        ((hA.isLocalDiffeomorphAt k x hx).mdifferentiableAt (by simp))
      refine (DFunLike.congr_fun h1 _).trans ?_
      refine Eq.trans ?_ (congrArg (W.J b (F b (g k x))) (DFunLike.congr_fun h1 v)).symm
      exact (congrArg _ (hA.holomorphic _ k x hx v)).trans (hF.holomorphic b (g k x) _)
  rcases hA.mem_range (ExtendedSimplex.map θ b) y with ⟨k, x, hx, rfl⟩ | ⟨k, z, rfl⟩
  · let z : halfAnnulus := middlePoint 0
    have hz : 20 < ‖(dilate z.1).1‖ ∧ ‖(dilate z.1).1‖ < 160 := by
      rw [norm_dilate]
      constructor <;> linarith [z.2.1, z.2.2]
    refine eqOn_of_eventuallyEq (J := W.J b) ⟨fun _ => W.isComplexFamily.comp_self b,
      W.isComplexFamily.contMDiff.comp ((contMDiff_const (c := b)).prodMk contMDiff_snd)⟩
      (isOpen_annulus 1) (isPreconnected_annulus (by norm_num)) (hd hF k) (hd hG k) (hJ hF k)
      (hJ hG k) (mem_annulus_of_norm (by norm_num) hz.1.le hz.2) ?_ hx
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val.norm).mem_nhds hz.1,
      (isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds hz.2] with w hw hw'
    have h1 : 20 * ‖(dilate.symm w).1‖ = ‖w.1‖ := by
      rw [← norm_dilate, Diffeomorph.apply_symm_apply]
    let u : halfAnnulus := ⟨dilate.symm w, by
      change 20 < ‖w.1‖ at hw
      change ‖w.1‖ < 160 at hw'
      constructor <;> linarith⟩
    have h2 : (A.comap θ).outgoing (.inr (e (.inl k))) b u = g k w :=
      (hA.outgoing_closed k _ u).trans (congrArg (g k) (dilate.apply_symm_apply w))
    exact h2 ▸ h (.inr (e (.inl k))) b u
  · exact hA.outgoing_open k (ExtendedSimplex.map θ b) z ▸ h (.inr (e (.inr k))) b z

end FurtherNotions.CircleCapping
