/-
Lemmas only: pairs related by a slide in a disc of the capped surface are realised together.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.DiscSlide
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.DiscSystem
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.RealisedPairs

/-!
# Slides in discs of the capped surface

Two families of circles inside a capping agree but for one circle, which an isotopy of a disc with
a hole carries from its place in the first to that in the second.  A diagram that realises the
first with a transverse family gives one that realises the second, with the same classes at
crossings outside the disc.

## Main results

* `FarFloer.Sutured.Nodes.exists_isRealisedBy_discSlide`: the slid realisation.
-/

noncomputable section

open Set Function Filter Metric HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram)
open scoped Manifold ContDiff Topology

namespace FarFloer.Sutured.Nodes

section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℝ, ℂ) ∞ Y] {ι : OpenPartialHomeomorph X Y}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ Y] in
/-- The derivative of the inverse of a smooth change of surface is injective. -/
private theorem injective_mfderiv_symm (hι : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι ι.source)
    (hι' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι.symm ι.target) {y : Y} (hy : y ∈ ι.target) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι.symm y) := by
  have h := mfderiv_comp y
    ((hι.contMDiffAt (ι.open_source.mem_nhds (ι.map_target hy))).mdifferentiableAt (by simp))
    ((hι'.contMDiffAt (ι.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [(show ι ∘ ι.symm =ᶠ[𝓝 y] id from ι.eventually_right_inverse hy).mfderiv_eq,
    mfderiv_id] at h
  exact LeftInverse.injective (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι (ι.symm y)) fun v =>
    (congrArg (fun L => L v) h).symm

/-- A circle in the target goes back to a smooth circle. -/
private theorem isSmoothEmbedding_symm_comp [T2Space X] [T2Space Y]
    (hι : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι ι.source)
    (hι' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι.symm ι.target) {c : Circle → Y}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hsub : range c ⊆ ι.target) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (ι.symm ∘ c) := by
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hι'.comp_contMDiff h1 fun x => hsub (mem_range_self x),
      fun s t hst => h2 (ι.symm.injOn (hsub (mem_range_self s)) (hsub (mem_range_self t)) hst),
      fun x => ?_⟩
  rw [mfderiv_comp x ((hι'.contMDiffAt (ι.open_target.mem_nhds
    (hsub (mem_range_self x)))).mdifferentiableAt (by simp)) (h1.mdifferentiable (by simp) _)]
  exact (injective_mfderiv_symm hι hι' (hsub (mem_range_self x))).comp (h3 x)

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D E : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size}

/-- **A slide in a disc of the capped surface.** -/
theorem exists_isRealisedBy_discSlide {b b' a : Fin D.size → Circle → C.Closed}
    (hb : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b l))
    (hbd : Pairwise fun l m => Disjoint (range (b l)) (range (b m)))
    (hbt : circleSet b ⊆ C.map.target)
    (hb' : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' l))
    (hb'd : Pairwise fun l m => Disjoint (range (b' l)) (range (b' m)))
    (hb't : circleSet b' ⊆ C.map.target)
    (ha : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a l))
    (had : Pairwise fun l m => Disjoint (range (a l)) (range (a m)))
    (hat : circleSet a ⊆ C.map.target) (hcr : CurveFamily.Crosses b' a)
    {U : Set ℂ} {f : ℂ → C.Closed} (hU : IsOpen U) (hinj : InjOn f U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U)
    (hfd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z))
    (hft : f '' U ⊆ C.map.target) {i j : Fin D.size} (hij : i ≠ j)
    {o' c : ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (hin : ‖c - o'‖ + ρ < R)
    (hsub : closedBall o' R \ ball c ρ ⊆ U) (hi : f '' sphere c ρ = range (b i))
    (hmiss : ∀ l, l ≠ i → l ≠ j →
      Disjoint (f '' (closedBall o' R \ ball c ρ)) (range (b l)))
    (hrest : ∀ l, l ≠ j → range (b' l) = range (b l))
    {σ σ' : Set ℂ} (hσ : σ ⊆ U) (hj : range (b j) = f '' σ)
    (hj' : range (b' j) = f '' σ')
    (hout : σ' \ closedBall o' R = σ \ closedBall o' R)
    (hhole : Disjoint (σ ∪ σ') (closedBall c ρ))
    {S₀ : Set ℂ} (hS₀ : IsCompact S₀) (hS₀R : S₀ ⊆ ball o' R)
    (G : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) S₀ᶜ)
    (hG : G.map 1 '' (σ ∩ closedBall o' R) = σ' ∩ closedBall o' R)
    (hE : IsRealisedBy (C := C) (hs := hs) (b, a) E) :
    ∃ E', IsRealisedBy (C := C) (hs := hs) (b', a) E' ∧
      ∀ q : Fin D.size → C.Closed, range q ⊆ C.map.target →
        Disjoint (range q) (f '' (closedBall o' R \ closedBall c ρ)) →
        ∀ s, E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ q)) s →
          E'.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ q)) s := by
  classical
  have := E.t2Space_surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E D hE.range_inclusion.symm
  set ι := readMap C e with hιdef
  obtain ⟨hι, hι'⟩ := contMDiffOn_readMap (C := C) (e := e)
  have htgt : ι.target = C.map.target := readMap_target
  have hft' : ∀ z ∈ U, f z ∈ ι.target := fun z hz => htgt ▸ hft (mem_image_of_mem f hz)
  -- the disc read in the realisation
  set P : ℂ → E.Surface := ι.symm ∘ f with hPdef
  have hPinj : InjOn P U := fun x hx y hy h =>
    hinj hx hy (ι.symm.injOn (hft' x hx) (hft' y hy) h)
  have hPd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z) := fun z hz => by
    rw [hPdef, mfderiv_comp z
      ((hι'.contMDiffAt (ι.open_target.mem_nhds (hft' z hz))).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))]
    exact (injective_mfderiv_symm hι hι' (hft' z hz)).comp (hfd z hz)
  have himg : ∀ A : Set ℂ, P '' A = ι.symm '' (f '' A) := fun A => image_comp _ _ _
  have hsub' : ∀ {A : Set C.Closed}, A ⊆ C.map.target → A ⊆ ι.target := fun h => htgt ▸ h
  have hrb : ∀ k, range (b k) ⊆ ι.target := fun k =>
    hsub' ((subset_iUnion (fun k => range (b k)) k).trans hbt)
  have hrb' : ∀ k, range (b' k) ⊆ ι.target := fun k =>
    hsub' ((subset_iUnion (fun k => range (b' k)) k).trans hb't)
  have hdisj : ∀ {A B : Set C.Closed}, A ⊆ ι.target → B ⊆ ι.target → Disjoint A B →
      Disjoint (ι.symm '' A) (ι.symm '' B) := fun hA hB hAB =>
    disjoint_image_image fun x hx y hy h =>
      disjoint_left.1 hAB hx (ι.symm.injOn (hA hx) (hB hy) h ▸ hy)
  -- the numbering of the lower circles
  obtain ⟨hsrc, π, hπ⟩ := exists_index_readMap (e := e) hbt hb hbd E.lower_isSmoothEmbedding
    E.lower_pairwise_disjoint (eq_readMap_symm he hE.lower)
  have hlow : ∀ l, range (E.lower l) = ι.symm '' range (b (π l)) := fun l => by
    rw [← hπ l, ← range_comp]
    exact congrArg range (funext fun t => (ι.left_inv ((hsrc l).1 (mem_range_self t))).symm)
  have hij' : π.symm i ≠ π.symm j := π.symm.injective.ne hij
  set j₀ := π.symm j with hj₀
  -- the moved circle
  set δ : Circle → E.Surface := ι.symm ∘ b' j with hδdef
  have hδs : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ :=
    isSmoothEmbedding_symm_comp hι hι' (hb' j) (hrb' j)
  have hjσ : range (E.lower j₀) = P '' σ := by
    rw [hlow, hj₀, π.apply_symm_apply, hj, himg]
  have hδr : range δ = P '' σ' := by rw [hδdef, range_comp, hj', himg]
  have hsphere : P '' sphere c ρ = range (E.lower (π.symm i)) := by
    rw [hlow, π.apply_symm_apply, himg, hi]
  have hmiss' : ∀ l, l ≠ π.symm i → l ≠ j₀ →
      Disjoint (P '' (closedBall o' R \ ball c ρ)) (range (E.lower l)) := fun l hli hlj => by
    rw [himg, hlow]
    exact hdisj (by rintro _ ⟨z, hz, rfl⟩; exact hft' z (hsub hz)) (hrb _)
      (hmiss (π l) (fun h => hli (by rw [← h, π.symm_apply_apply]))
        fun h => hlj (by rw [hj₀, ← h, π.symm_apply_apply]))
  have hJ : {z | z ∈ closedBall o' R \ ball c ρ ∧ P z ∈ range (E.lower j₀)} =
      σ ∩ closedBall o' R := by
    ext z
    rw [mem_ofPred_eq, hjσ]
    refine ⟨fun ⟨hz, y, hy, hyz⟩ => ⟨hPinj (hσ hy) (hsub hz) hyz ▸ hy, hz.1⟩, fun ⟨hz, hzR⟩ => ?_⟩
    exact ⟨⟨hzR, fun h => disjoint_left.1 hhole (Or.inl hz) (ball_subset_closedBall h)⟩,
      mem_image_of_mem P hz⟩
  have hG' : ∀ z ∈ closedBall o' R \ ball c ρ, P z ∈ range (E.lower j₀) →
      G.map 1 z ∉ closedBall c ρ := fun z hz hz' =>
    disjoint_left.1 hhole (Or.inr (hG.subset (mem_image_of_mem _ (hJ.subset ⟨hz, hz'⟩))).1)
  have hsplit : ∀ {s : Set ℂ}, s ⊆ U → Disjoint s (closedBall c ρ) →
      P '' s \ P '' (closedBall o' R \ ball c ρ) = P '' (s \ closedBall o' R) :=
    fun {s} hs hd => by
      rw [show s \ closedBall o' R = s \ (closedBall o' R \ ball c ρ) from ?_]
      · simpa [image_union] using ((hPinj.mono (union_subset hs hsub)).image_sdiff_subset
          (subset_union_right (s := s))).symm
      · ext z
        simp only [Set.mem_sdiff, not_and, not_not, and_congr_right_iff]
        exact fun hz => ⟨fun h hR => absurd hR h,
          fun h hR => disjoint_left.1 hd hz (ball_subset_closedBall (h hR))⟩
  have hδ : range δ = range (E.lower j₀) \ P '' (closedBall o' R \ ball c ρ) ∪
      P '' (G.map 1 '' {z | z ∈ closedBall o' R \ ball c ρ ∧ P z ∈ range (E.lower j₀)}) := by
    rw [hJ, hG, hjσ, hsplit hσ (disjoint_union_left.1 hhole).1, hδr, ← image_union, ← hout,
      sdiff_union_inter]
  have hsys := isCompleteSystem_update_of_discChange E.isCompleteSystem_lower hij' hδs hU hPinj
    (hι'.comp hf fun z hz => hft' z hz) hPd hρ hin hsub hsphere hmiss'
    (G.map 1).toHomeomorph
    (fun z hz => G.map_eq_self 1 z fun h => hz (hS₀R h)) hG' hδ
  -- the new family
  have hupd : ∀ l, range (update E.lower j₀ δ l) = ι.symm '' range (b' (π l)) := fun l => by
    rcases eq_or_ne l j₀ with rfl | hl
    · rw [update_self, hj₀, π.apply_symm_apply, hδdef, range_comp]
    · rw [update_of_ne hl, hlow,
        hrest _ fun h => hl (by rw [hj₀, ← h, π.symm_apply_apply])]
  have hset : circleSet (update E.lower j₀ δ) = ι.symm '' circleSet b' := by
    rw [show circleSet b' = ⋃ k, range (b' k) from rfl, image_iUnion]
    exact (iUnion_congr hupd).trans (π.surjective.iUnion_comp fun k => ι.symm '' range (b' k))
  have hcr' : CurveFamily.Crosses (update E.lower j₀ δ) E.upper :=
    crosses_readMap hb' hb'd ha had hcr hb't hat
      (fun l => by
        rcases eq_or_ne l j₀ with rfl | hl
        · rw [update_self]; exact hδs
        · rw [update_of_ne hl]; exact E.lower_isSmoothEmbedding l)
      (fun l m hlm => by
        show Disjoint (range _) (range _)
        rw [hupd, hupd]
        exact hdisj (hrb' _) (hrb' _) (hb'd (π.injective.ne hlm)))
      E.upper_isSmoothEmbedding E.upper_pairwise_disjoint hset (eq_readMap_symm he hE.upper)
  obtain ⟨E', h, hr, hl, hu, hclass⟩ := exists_discSlide E hij' hU hPinj
    (hι'.comp hf fun z hz => hft' z hz) hPd hρ hin hsub hsphere hmiss' hS₀ hS₀R G hG' hδ hsys hcr'
  refine ⟨E', ⟨hr.trans hE.range_inclusion, ?_, ?_⟩, fun q hq hqd s hs' => hclass _ _ ?_ hs'⟩
  · rw [← image_readMap_symm he, ← hset, ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp]
    exact (iUnion_congr fun l => congrArg range (hl l)).trans
      ((finCongr h).surjective.iUnion_comp fun l => range (E.inclusion ∘ update E.lower j₀ δ l))
  · rw [← hE.upper, ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp]
    exact (iUnion_congr fun l => congrArg range (hu l)).trans
      ((finCongr h).surjective.iUnion_comp fun l => range (E.inclusion ∘ E.upper l))
  · rw [← comp_assoc, range_comp, image_comp, ← image_readMap_symm he, himg]
    refine disjoint_image_image fun x hx y hy hxy => disjoint_left.1
      (hdisj (hsub' hq) ?_ hqd) hx (E.isEmbedding.injective hxy ▸ hy)
    rintro _ ⟨z, hz, rfl⟩
    exact hft' z (hsub (sdiff_subset_sdiff_right ball_subset_closedBall hz))

end FarFloer.Sutured.Nodes

end
