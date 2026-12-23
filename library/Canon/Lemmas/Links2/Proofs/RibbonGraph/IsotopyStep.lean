/-
Isotopy of ribbon graphs by one smooth family of curves and squares.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Isotopy
import Canon.Lemmas.Manifold.SigmaManifold

/-!
# Isotopy of ribbon graphs by one smooth family

Closed ribbon graphs given by framed curves and squares are one step of isotopy apart
(`Canon.ClosedEmbeddedRibbonGraph.IsotopyStep`) when one smooth family of curves and squares joins
them.  By isotopy extension the families for two steps can be put together to one, so that one step
is an isotopy in the sense of the official notion `RibbonSkein.EmbeddedRibbonGraph.Isotopic`, and
every isotopy is one step.

## Main results

* `Published2.Links.RibbonGraph.isotopyStep_iff_isIsotopic`: one step is enough.
* `Published2.Links.RibbonGraph.isotopyStep_iff_isotopic`: steps and the official isotopies, in
  closed oriented 3-manifolds.
* `Published2.Links.RibbonGraph.isotopyStep_iff_isotopic_space`: the same in space.
-/

universe v u

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph TangleEnd)
open RibbonSkein.OtherBridge

section Squares

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Isotopy extension for squares.**  A smooth family of disjoint embedded squares is followed by
an ambient isotopy, in some smooth reparametrisation of the time. -/
theorem exists_isotopy_squares {n : ℕ} {f : Fin n → ℝ × (ℝ × ℝ) → M}
    (hf : ∀ c, ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, E) ∞ (f c))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun p : Fin n × (ℝ × ℝ) => f p.1 (s, p.2))
      {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1})
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun p => f c (s, p)) p)) :
    ∃ (Φ : ℝ → M → M) (σ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      (∀ y, Φ 0 y = y) ∧ ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      ∀ t c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Φ t (f c (0, p)) = f c (σ t, p) := by
  obtain ⟨_, _, hs⟩ := Manifold.exists_sigma (fun _ : Fin n => ℝ × ℝ) (fun _ => ℝ × ℝ) (ℝ × ℝ)
    fun _ _ => .refl ℝ _
  let F : ℝ × (Σ _ : Fin n, ℝ × ℝ) → M := fun p => f p.2.1 (p.1, p.2.2)
  have hnear : ∀ c p, ∀ᶠ x : Σ _ : Fin n, ℝ × ℝ in 𝓝 ⟨c, p⟩, x.1 = c := fun c p =>
    Filter.mem_of_superset ((isOpen_range_sigmaMk (σ := fun _ : Fin n => ℝ × ℝ)).mem_nhds
      (mem_range_self p)) fun x ⟨q, hq⟩ => hq ▸ rfl
  have hF : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E) ∞ F := by
    rintro ⟨s, c, p⟩
    obtain ⟨g, hg, hg'⟩ := (hs c).2 p
    have h1 : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞
        (fun x : ℝ × (Σ _ : Fin n, ℝ × ℝ) => (x.1, g x.2)) (s, ⟨c, p⟩) :=
      contMDiffAt_fst.prodMk_space (hg.comp (s, (⟨c, p⟩ : Σ _ : Fin n, ℝ × ℝ)) contMDiffAt_snd)
    refine ((hf c).contMDiffAt.comp _ h1).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hnear c p)]
    rintro ⟨s, c, p⟩ rfl
    exact congrArg (fun q => f c (s, q)) (hg' p).symm
  have hK : IsCompact {x : Σ _ : Fin n, ℝ × ℝ | x.2 ∈ Icc (0 : ℝ × ℝ) 1} := by
    convert isCompact_iUnion fun c : Fin n => (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1)).image
      (continuous_sigmaMk (σ := fun _ : Fin n => ℝ × ℝ) (i := c))
    ext ⟨c, p⟩
    simp
  have hinj' : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (s, x))
      {x : Σ _ : Fin n, ℝ × ℝ | x.2 ∈ Icc (0 : ℝ × ℝ) 1} := by
    rintro s hs' ⟨c, p⟩ hp ⟨d, q⟩ hq h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj s hs' (x₁ := (c, p)) (x₂ := (d, q)) hp hq h)
    rfl
  have himm' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ {x : Σ _ : Fin n, ℝ × ℝ | x.2 ∈ Icc (0 : ℝ × ℝ) 1},
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun x => F (s, x)) x) := by
    rintro s hs' ⟨c, p⟩ hp
    obtain ⟨g, hg, hg'⟩ := (hs c).2 p
    have h1 : (fun x => F (s, x)) =ᶠ[𝓝 ⟨c, p⟩] (fun p => f c (s, p)) ∘ g := by
      filter_upwards [hnear c p]
      rintro ⟨c, p⟩ rfl
      exact congrArg (fun q => f c (s, q)) (hg' p).symm
    have h2 : (fun q => (⟨c, q⟩ : Σ _ : Fin n, ℝ × ℝ)) ∘ g =ᶠ[𝓝 ⟨c, p⟩] id := by
      filter_upwards [hnear c p]
      rintro ⟨c, p⟩ rfl
      exact congrArg (Sigma.mk c) (hg' p)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun p => f c (s, p)) (g ⟨c, p⟩) :=
      ((hf c).comp (contMDiff_const.prodMk_space contMDiff_id)).mdifferentiableAt (by simp)
    have h4 := mfderiv_comp (⟨c, p⟩ : Σ _ : Fin n, ℝ × ℝ)
      ((hs c).1.mdifferentiableAt (x := g ⟨c, p⟩) (by simp)) (hg.mdifferentiableAt (by simp))
    rw [h2.mfderiv_eq, mfderiv_id] at h4
    rw [h1.mfderiv_eq, mfderiv_comp _ h3 (hg.mdifferentiableAt (by simp)), hg' p]
    exact (himm s hs' c p hp).comp (LeftInverse.injective fun v => (DFunLike.congr_fun h4 v).symm)
  obtain ⟨Φ, σ, h1, -, h2, -, h3, h4, h5, -, h6⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family (F := F) isOpen_univ hF.contMDiffOn hK
      (subset_univ _) hinj' himm' isOpen_univ fun _ _ _ _ => mem_univ _
  exact ⟨fun t => Φ t, σ, h1, h2, h3, h4, h5, fun t c p hp => h6 t ⟨c, p⟩ hp⟩

end Squares

section Steps

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A graph with pieces numbered by those of `T'` has them as pieces numbered by those of `T`, when
the pieces of `T` and `T'` correspond to each other with their colours. -/
private theorem hasPieces_renumber {S T T' : EmbeddedRibbonGraph κ Coupon I M}
    {eL : Fin T.numLoops ≃ Fin T'.numLoops} {eE : Fin T.numEdges ≃ Fin T'.numEdges}
    {eC : Fin T.numCoupons ≃ Fin T'.numCoupons} (hl : ∀ i, T'.loopColour (eL i) = T.loopColour i)
    (he : ∀ i, T'.edgeColour (eE i) = T.edgeColour i) (hc : ∀ c, T'.label (eC c) = T.label c)
    {l : Fin T'.numLoops → ℝ → TangentBundle I M} {e : Fin T'.numEdges → ℝ → TangentBundle I M}
    {c : Fin T'.numCoupons → ℝ × ℝ → M} (h : S.HasPieces T' l e c) :
    S.HasPieces T (fun i => l (eL i)) (fun i => e (eE i)) fun i => c (eC i) := by
  obtain ⟨fL, fE, fC, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨eL.trans fL, eE.trans fE, eC.trans fC, fun i => (h1 _).trans (hl i),
    fun i => (h2 _).trans (he i), fun i => (h3 _).trans (hc i), fun i t => h4 _ t,
    fun i t ht => h5 _ t ht, fun i p hp => h6 _ p hp⟩

/-- A step of isotopy can be run backwards. -/
theorem isotopyStep_symm {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M} (h : T.IsotopyStep T') :
    T'.IsotopyStep T := by
  obtain ⟨l, e, c, hl, he, hc, hS, hl0, he0, hc0, eL, eE, eC, kl, ke, kc, hl1, he1, hc1⟩ := h
  have kl' : ∀ i, T.1.loopColour (eL.symm i) = T'.1.loopColour i := fun i => by
    rw [← kl, eL.apply_symm_apply]
  have ke' : ∀ i, T.1.edgeColour (eE.symm i) = T'.1.edgeColour i := fun i => by
    rw [← ke, eE.apply_symm_apply]
  have kc' : ∀ i, T.1.label (eC.symm i) = T'.1.label i := fun i => by
    rw [← kc, eC.apply_symm_apply]
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hr' : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (1 - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨fun i p => l (eL.symm i) (1 - p.1, p.2), fun i p => e (eE.symm i) (1 - p.1, p.2),
    fun i p => c (eC.symm i) (1 - p.1, p.2), fun i => (hl _).comp hr.contMDiff,
    fun i => (he _).comp hr.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩,
    fun i => (hc _).comp hr'.contMDiff, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
    fun i p hp => ?_, ?_⟩
  · exact (hS (1 - s)).imp fun S h => hasPieces_renumber kl' ke' kc' h
  · simpa using (hl1 (eL.symm i) t).symm
  · simpa using (he1 (eE.symm i) t ht).symm
  · simpa using (hc1 (eC.symm i) p hp).symm
  · have h0 : T.1.HasPieces T.1 (fun i t => l i (1 - 1, t)) (fun i t => e i (1 - 1, t))
        fun i p => c i (1 - 1, p) := (EmbeddedRibbonGraph.hasPieces_self T.1).congr
      (fun i t => by rw [sub_self, hl0]) (fun i t ht => by rw [sub_self, he0 i t ht])
      fun i p hp => by rw [sub_self, hc0 i p hp]
    exact hasPieces_renumber kl' ke' kc' h0

/-- Two families of maps that agree for the times between `1/3` and `2/3` are put together at the
time `1/2`. -/
private theorem contMDiffOn_glue {N : Type*} [TopologicalSpace N] {H' : Type*} [TopologicalSpace H']
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {J : ModelWithCorners ℝ E' H'}
    [ChartedSpace H' N] {f g : ℝ × ℝ → N} {D : Set (ℝ × ℝ)} (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ f D)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ g D)
    (h : ∀ p ∈ D, p.1 ∈ Ioo (1 / 3 : ℝ) (2 / 3) → f p = g p) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun p => if p.1 ≤ 1 / 2 then f p else g p) D := by
  intro p hp
  rcases le_or_gt p.1 (1 / 2) with h1 | h1
  · have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝[D] p, q.1 < 2 / 3 :=
      nhdsWithin_le_nhds (continuousAt_fst.eventually_lt continuousAt_const (by linarith))
    refine (hf p hp).congr_of_eventuallyEq ?_ (if_pos h1)
    filter_upwards [h2, self_mem_nhdsWithin] with q hq hqD
    split_ifs with h3
    exacts [rfl, (h q hqD ⟨by linarith, hq⟩).symm]
  · have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝[D] p, 1 / 3 < q.1 :=
      nhdsWithin_le_nhds (continuousAt_const.eventually_lt continuousAt_fst (by linarith))
    refine (hg p hp).congr_of_eventuallyEq ?_ (if_neg h1.not_ge)
    filter_upwards [h2, self_mem_nhdsWithin] with q hq hqD
    split_ifs with h3
    exacts [h q hqD ⟨hq, by linarith⟩, rfl]

end Steps

section Transitive

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {T T' T'' : ClosedEmbeddedRibbonGraph κ Coupon 𝓘(ℝ, E) M}

/-- Two steps of isotopy one after the other are one step. -/
theorem isotopyStep_trans (h : T.IsotopyStep T') (h' : T'.IsotopyStep T'') :
    T.IsotopyStep T'' := by
  obtain ⟨l, e, c, hl, he, hc, hS, hl0, he0, hc0, eL, eE, eC, kl, ke, kc, hl1, he1, hc1⟩ := h
  obtain ⟨l', e', c', hl', he', hc', hS', hl0', he0', hc0', hT⟩ := h'
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun p : Fin T'.1.numCoupons × (ℝ × ℝ) => c' p.1 (s, p.2))
      {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1} := by
    rintro s - ⟨i, p⟩ hp ⟨j, q⟩ hq hpq
    obtain ⟨S, -, -, eC, -, -, -, -, -, hC⟩ := hS' s
    have h1 := S.1.injOn_coupon (x₁ := (eC i, p)) (x₂ := (eC j, q)) hp hq
      ((hC i p hp).trans (hpq.trans (hC j q hq).symm))
    simpa using h1
  have himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun p => c' i (s, p)) p) := by
    intro s _ i p hp
    obtain ⟨S, -, -, eC, -, -, -, -, -, hC⟩ := hS' s
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ × ℝ) 1) p := by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt, Icc_prod_eq]
      exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one) p
        ((Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp)
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun p => c' i (s, p)) p :=
      ((hc' i).comp (contMDiff_const.prodMk_space contMDiff_id)).mdifferentiableAt (by simp)
    have h2 := (S.1.smooth_coupon (eC i)).mdifferentiableAt (x := p) (by simp)
    rw [← mfderivWithin_eq_mfderiv hu h1,
      ← mfderivWithin_congr (fun q hq => hC i q hq) (hC i p hp), mfderivWithin_eq_mfderiv hu h2]
    exact S.1.immersed_coupon (eC i) p hp
  obtain ⟨Φ, σ, hΦ, hΦ0, hσ, hσ0, hσ1, hΦc⟩ := exists_isotopy_squares hc' hinj himm
  have hcc : ∀ i, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, c i (1, p) = c' (eC i) (0, p) := fun i p hp =>
    (hc1 i p hp).symm.trans (hc0' _ p hp).symm
  let α : ℝ → ℝ := fun s => Real.smoothTransition (3 * s)
  let β : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 2)
  have hα : ContDiff ℝ ∞ α := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hα1 : ∀ {s}, 1 / 3 ≤ s → α s = 1 := fun hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hβ0 : ∀ {s}, s ≤ 2 / 3 → β s = 0 := fun hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hα0 : α 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hβ1 : β 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hα' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (α p.1, p.2) :=
    (hα.comp contDiff_fst).prodMk contDiff_snd
  have hβ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ (β p.1), p.2) :=
    (hσ.comp (hβ.comp contDiff_fst)).prodMk contDiff_snd
  refine ⟨fun i p => if p.1 ≤ 1 / 2 then l i (α p.1, p.2) else l' (eL i) (σ (β p.1), p.2),
    fun i p => if p.1 ≤ 1 / 2 then e i (α p.1, p.2) else e' (eE i) (σ (β p.1), p.2),
    fun i p => Φ (β p.1) (c i (α p.1, p.2)), fun i => ?_, fun i => ?_, fun i => ?_, fun s => ?_,
    fun i t => ?_, fun i t ht => ?_, fun i p hp => ?_, ?_⟩
  · refine contMDiffOn_univ.1 (contMDiffOn_glue ((hl i).comp hα'.contMDiff).contMDiffOn
      ((hl' _).comp hβ'.contMDiff).contMDiffOn fun p _ hp => ?_)
    simp only [hα1 hp.1.le, hβ0 hp.2.le, hσ0, hl0', hl1]
  · refine contMDiffOn_glue ((he i).comp hα'.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩)
      ((he' _).comp hβ'.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩) fun p hp hp' => ?_
    simp only [hα1 hp'.1.le, hβ0 hp'.2.le, hσ0, he0' _ _ hp.2, he1 _ _ hp.2]
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (α p.1, p.2) :=
      (hα.comp contDiff_fst).prodMk contDiff_snd
    exact hΦ.comp ((hβ.comp contDiff_fst).contMDiff.prodMk ((hc i).comp h1.contMDiff))
  · rcases le_or_gt s (1 / 2) with h | h
    · refine (hS (α s)).imp fun S h1 => h1.congr (fun i t => (if_pos h).symm)
        (fun i t _ => (if_pos h).symm) fun i p _ => ?_
      show _ = Φ (β s) _
      rw [hβ0 (by linarith), hΦ0]
    · refine (hS' (σ (β s))).imp fun S h1 => (hasPieces_renumber kl ke kc h1).congr
        (fun i t => (if_neg h.not_ge).symm) (fun i t _ => (if_neg h.not_ge).symm) fun i p hp => ?_
      show _ = Φ (β s) (c i (α s, p))
      rw [hα1 (by linarith), hcc i p hp, hΦc _ _ p hp]
  · show (if (0 : ℝ) ≤ 1 / 2 then l i (α 0, t) else _) = _
    rw [if_pos (by norm_num), hα0, hl0]
  · show (if (0 : ℝ) ≤ 1 / 2 then e i (α 0, t) else _) = _
    rw [if_pos (by norm_num), hα0, he0 i t ht]
  · show Φ (β 0) (c i (α 0, p)) = _
    rw [hβ0 (by norm_num), hΦ0, hα0, hc0 i p hp]
  · refine (hasPieces_renumber kl ke kc hT).congr (fun i t => ?_) (fun i t _ => ?_) fun i p hp => ?_
    · show _ = if (1 : ℝ) ≤ 1 / 2 then _ else l' (eL i) (σ (β 1), t)
      rw [if_neg (by norm_num), hβ1, hσ1]
    · show _ = if (1 : ℝ) ≤ 1 / 2 then _ else e' (eE i) (σ (β 1), t)
      rw [if_neg (by norm_num), hβ1, hσ1]
    · show _ = Φ (β 1) (c i (α 1, p))
      rw [hα1 (by norm_num), hcc i p hp, hΦc _ _ p hp, hβ1, hσ1]

/-- **One step is enough for an isotopy**: closed graphs by curves and squares which are joined by
smooth families are joined by one such family. -/
theorem isotopyStep_iff_isIsotopic : T.IsotopyStep T' ↔ T.IsIsotopic T' := by
  have h : Equivalence (ClosedEmbeddedRibbonGraph.IsotopyStep (κ := κ) (Coupon := Coupon)
      (I := 𝓘(ℝ, E)) (M := M)) :=
    ⟨fun T => .of_hasPieces T.1.hasPieces_self, isotopyStep_symm, isotopyStep_trans⟩
  exact h.eqvGen_iff.symm

end Transitive

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **In a closed oriented three-manifold** two closed graphs by curves and squares are one step of
isotopy apart exactly when their pictures are isotopic. -/
theorem isotopyStep_iff_isotopic {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {S S' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {A A' : RibbonGraphB.InManifold V o} (hA : IsPictureOf S A) (hA' : IsPictureOf S' A') :
    S.IsotopyStep S' ↔ RibbonSkein.EmbeddedRibbonGraph.Isotopic A A' :=
  isotopyStep_iff_isIsotopic.trans (isIsotopic_iff_isotopic_of_compact hA hA')

/-- **In space** two closed graphs by curves and squares are one step of isotopy apart exactly when
their pictures are isotopic. -/
theorem isotopyStep_iff_isotopic_space
    {S S' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {A A' : RibbonGraphB.InManifold V (Manifold.Orientation.euclidean 3)} (hA : IsPictureOf S A)
    (hA' : IsPictureOf S' A') :
    S.IsotopyStep S' ↔ RibbonSkein.EmbeddedRibbonGraph.Isotopic A A' :=
  isotopyStep_iff_isIsotopic.trans (isIsotopic_iff_isotopic_space hA hA')

end Published2.Links.RibbonGraph

end
