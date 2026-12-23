/-
An isotopy which carries one system of strict charts to another.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Strict
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.ChartPath
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.DiffeomorphImage

/-!
# Moving strict charts into each other

Two systems of strict charts of the same indices at the critical points are joined by paths of
definite changes of coordinates, and these are followed by an isotopy of the manifold with compact
support which fixes the critical points.  Every pullback of the function by the isotopy is strict
in the first system, and the pullback by the end carries a field linear in the second system to one linear in
the first.

## Main results

* `HandleCalculus.Rechart.exists_isotopy_strict`: the isotopy.
-/

noncomputable section

open Set Filter Function Metric Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Rechart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {g : M → ℝ}
  {X Y : M → EuclideanSpace ℝ (Fin n)}

/-- **The isotopy between two systems of strict charts.** -/
theorem exists_isotopy_strict (hg : IsMorseFunction (𝓡 n) g)
    (hfin : {p | IsCriticalPoint (𝓡 n) g p}.Finite)
    {i : {p // IsCriticalPoint (𝓡 n) g p} → ℕ}
    {e χ : {p // IsCriticalPoint (𝓡 n) g p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ∀ q, IsStrictChart g Y q.1 (i q) (e q))
    (hχ : ∀ q, IsStrictChart g X q.1 (i q) (χ q)) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M,
      ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => Φ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => (Φ z.1).symm z.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∃ C, IsCompact C ∧ ∀ t, ∀ x ∉ C, Φ t x = x) ∧
      (∀ t (q : {p // IsCriticalPoint (𝓡 n) g p}), Φ t q.1 = q.1) ∧
      (∀ t q v, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ ((g ∘ Φ t) ∘ (e q).symm)) 0 v (linField (i q) v)) ∧
      ∀ q, ∀ᶠ x in 𝓝 q.1, differential (𝓡 n) (𝓡 n) (e q) x (fieldImage (Φ 1).symm X x) =
        linField (i q) (e q x) := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  have : Finite {p // IsCriticalPoint (𝓡 n) g p} := hfin.to_subtype
  choose σ hσ r hr K hKs hK0 hKd hKu hKle hKge using fun q : {p // IsCriticalPoint (𝓡 n) g p} =>
    ChartPath.exists_chartPath hg.1 q.2 (he q).mem_atlas (he q).mem_source (he q).map_center
      (hχ q).mem_atlas (hχ q).mem_source (hχ q).map_center (he q).pos (hχ q).pos
  obtain ⟨W, hW, hdisW⟩ := hfin.t2_separation
  -- neighbourhoods on which the path is defined and stays near the points
  have hnb : ∀ q : {p // IsCriticalPoint (𝓡 n) g p}, ∃ O, IsOpen O ∧ q.1 ∈ O ∧ O ⊆ W q.1 ∧
      ∀ x ∈ O, x ∈ (e q).source ∧ e q x ∈ ball 0 (r q) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (e q).symm (K q t (e q x)) ∈ W q.1 := fun q => by
    have hb : ∀ᶠ x in 𝓝 q.1, x ∈ (e q).source ∧ e q x ∈ ball 0 (r q) :=
      ((e q).open_source.eventually_mem (he q).mem_source).and
        (((e q).continuousAt (he q).mem_source).eventually
          (isOpen_ball.eventually_mem (by rw [(he q).map_center]; exact mem_ball_self (hr q))))
    have htube : ∀ᶠ x in 𝓝 q.1, ∀ t ∈ Icc (0 : ℝ) 1, (e q).symm (K q t (e q x)) ∈ W q.1 := by
      refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
        fun t _ => ?_
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 (r q) := mem_ball_self (hr q)
      have hcK : ContinuousAt (fun z : M × ℝ => K q z.2 (e q z.1)) (q.1, t) :=
        ContinuousAt.comp (g := uncurry (K q)) (f := fun z : M × ℝ => (z.2, e q z.1))
          (((hKs q).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
            ⟨mem_univ t, by rw [(he q).map_center]; exact h0⟩)).continuousAt)
          (continuousAt_snd.prodMk (ContinuousAt.comp (g := e q) (f := Prod.fst) (x := (q.1, t))
            ((e q).continuousAt (he q).mem_source) continuousAt_fst))
      have h00 : K q t (e q q.1) = 0 := by rw [(he q).map_center, hK0]
      have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ (e q).target :=
        (he q).map_center ▸ (e q).map_source (he q).mem_source
      have hc : ContinuousAt (fun z : M × ℝ => (e q).symm (K q z.2 (e q z.1))) (q.1, t) :=
        ContinuousAt.comp (g := (e q).symm) ((e q).continuousAt_symm (by rw [h00]; exact h0t)) hcK
      refine hc.eventually ((hW q.1).2.eventually_mem ?_)
      show (e q).symm (K q t (e q q.1)) ∈ W q.1
      rw [h00, ← (he q).map_center, (e q).left_inv (he q).mem_source]
      exact (hW q.1).1
    obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1
      ((((hW q.1).2.eventually_mem (hW q.1).1)).and (hb.and htube))
    exact ⟨O, hOo, hqO, fun x hx => (hO x hx).1,
      fun x hx => ⟨(hO x hx).2.1.1, (hO x hx).2.1.2, (hO x hx).2.2⟩⟩
  choose O hOo hqO hOW hO using hnb
  choose Q hQc hqQ hQO using fun q => exists_compact_subset (hOo q) (hqO q)
  let F : ℝ × M → M := fun z =>
    if h : ∃ q, z.2 ∈ O q then (e h.choose).symm (K h.choose z.1 (e h.choose z.2)) else z.2
  have hFq : ∀ q t x, x ∈ O q → F (t, x) = (e q).symm (K q t (e q x)) := fun q t x hx => by
    have h : ∃ q, x ∈ O q := ⟨q, hx⟩
    have hq : h.choose = q := by_contra fun hne =>
      (hdisW h.choose.2 q.2 fun e => hne (Subtype.ext e)).notMem_of_mem_left
        (hOW _ h.choose_spec) (hOW _ hx)
    simp only [F, dif_pos h, hq]
  have hpt : ∀ q x, x ∈ O q → ∀ t,
      (t, e q x) ∈ (univ : Set ℝ) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (r q) :=
    fun q x hx t => ⟨mem_univ t, (hO q x hx).2.1⟩
  have hKat : ∀ q x, x ∈ O q → ∀ t, ContDiffAt ℝ ∞ (uncurry (K q)) (t, e q x) := fun q x hx t =>
    (hKs q).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds (hpt q x hx t))
  have hFs : ContMDiffOn (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ F (Icc (0 : ℝ) 1 ×ˢ ⋃ q, O q) := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    obtain ⟨q, hxq⟩ := mem_iUnion.1 hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
        (fun z : ℝ × M => (z.1, e q z.2)) (t, x) :=
      contMDiffAt_fst.prodMk_space
        ((contMDiffAt_of_mem_maximalAtlas (he q).mem_atlas (hO q x hxq).1).comp (t, x)
          contMDiffAt_snd)
    have h2 := ((hKat q x hxq t).contMDiffAt).comp (t, x) h1
    have h3 := (contMDiffAt_symm_of_mem_maximalAtlas (he q).mem_atlas
      ((hKu q t).2.1 (hO q x hxq).2.1)).comp (t, x) h2
    exact h3.congr_of_eventuallyEq ((continuousAt_snd.eventually
      ((hOo q).eventually_mem hxq)).mono fun z hz => hFq q z.1 z.2 hz)
  have hmem : ∀ {x}, x ∈ ⋃ q, Q q → ∃ q, x ∈ Q q := fun {x} hx => mem_iUnion.1 hx
  obtain ⟨Φ, τ, hΦ, hΦs, hΦ0, ⟨C, hC, -, hCfix⟩, -, hτ0, hτ1, hτ, hΦF⟩ :=
    Isotopy.exists_isotopy_of_family
    (E := EuclideanSpace ℝ (Fin n)) (I' := 𝓡 n) (isOpen_iUnion hOo) hFs (isCompact_iUnion hQc)
    (iUnion_mono fun q => hQO q)
    (fun t ht x hx y hy hxy => by
      obtain ⟨a, ha⟩ := hmem hx
      obtain ⟨b, hb⟩ := hmem hy
      simp only [hFq a t x (hQO a ha), hFq b t y (hQO b hb)] at hxy
      obtain rfl : a = b := by_contra fun hne =>
        (hdisW a.2 b.2 fun e => hne (Subtype.ext e)).notMem_of_mem_left
          ((hO a x (hQO a ha)).2.2 t ht) (hxy ▸ (hO b y (hQO b hb)).2.2 t ht)
      obtain ⟨hx1, hx2, -⟩ := hO a x (hQO a ha)
      obtain ⟨hy1, hy2, -⟩ := hO a y (hQO a hb)
      exact (e a).injOn hx1 hy1 ((hKu a t).1 hx2 hy2
        ((e a).symm.injOn ((hKu a t).2.1 hx2) ((hKu a t).2.1 hy2) hxy)))
    (fun t _ x hx => by
      obtain ⟨q, hq⟩ := hmem hx
      obtain ⟨hxs, hxb, -⟩ := hO q x (hQO q hq)
      have hxt := (hKu q t).2.1 hxb
      have hc := MorseDynamics.mdifferentiable_chart (he q).mem_atlas
      have hdK : DifferentiableAt ℝ (K q t) (e q x) :=
        ((hKat q x (hQO q hq) t).comp (e q x)
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hev : (fun y => F (t, y)) =ᶠ[𝓝 x] ((e q).symm ∘ K q t) ∘ e q :=
        ((hOo q).eventually_mem (hQO q hq)).mono fun y hy => hFq q t y hy
      have hin : MDifferentiableAt (𝓡 n) (𝓡 n) ((e q).symm ∘ K q t) (e q x) :=
        (hc.mdifferentiableAt_symm hxt).comp (e q x) hdK.mdifferentiableAt
      rw [hev.mfderiv_eq, mfderiv_comp x hin (hc.mdifferentiableAt hxs),
        mfderiv_comp (e q x) (hc.mdifferentiableAt_symm hxt) hdK.mdifferentiableAt,
        mfderiv_eq_fderiv]
      exact ((hc.symm.mfderiv_injective hxt).comp ((hKu q t).2.2 (e q x) hxb).1.1).comp
        (hc.mfderiv_injective hxs))
    isOpen_univ (fun _ _ _ _ => mem_univ _)
  have hloc : ∀ q, ∀ᶠ x in 𝓝 q.1, x ∈ O q ∧ ∀ t, Φ t x = (e q).symm (K q (τ t) (e q x)) := fun q =>
    (isOpen_interior.eventually_mem (hqQ q)).mono fun x hx =>
      have hxQ : x ∈ Q q := interior_subset hx
      ⟨hQO q hxQ, fun t => by
        have h0 : F (0, x) = x := by
          rw [hFq q 0 x (hQO q hxQ), hKle q 0 le_rfl, (e q).left_inv (hO q x (hQO q hxQ)).1]
        have h1 := hΦF t x (mem_iUnion.2 ⟨q, hxQ⟩)
        rwa [h0, hFq q (τ t) x (hQO q hxQ)] at h1⟩
  have hs0 : ∀ q, (e q).symm 0 = q.1 := fun q => by
    rw [← (he q).map_center, (e q).left_inv (he q).mem_source]
  refine ⟨Φ, hΦ, hΦs, hΦ0, ⟨C, hC, hCfix⟩, fun t q => ?_, fun t q v hv => ?_, fun q => ?_⟩
  · rw [(hloc q).self_of_nhds.2 t, (he q).map_center, hK0, hs0]
  · have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ (e q).target :=
      (he q).map_center ▸ (e q).map_source (he q).mem_source
    have hev : (g ∘ Φ t) ∘ (e q).symm =ᶠ[𝓝 0] (g ∘ (e q).symm) ∘ K q (τ t) := by
      filter_upwards [(e q).open_target.eventually_mem h0t,
        ((e q).continuousAt_symm h0t).eventually ((hs0 q).symm ▸ hloc q)] with y hy hy'
      simp only [comp_apply, hy'.2 t, (e q).right_inv hy]
    rw [hev.fderiv.fderiv_eq]
    exact hKd q (τ t) v hv
  · set S := ChartPath.signMap (σ q)
    have hend : ∀ᶠ x in 𝓝 q.1, Φ 1 x ∈ (χ q).source ∧ x ∈ (e q).source ∧
        χ q (Φ 1 x) = S (e q x) := by
      filter_upwards [hloc q] with x ⟨hxO, hx⟩
      obtain ⟨hxs, hxb, -⟩ := hO q x hxO
      obtain ⟨ht, hts, hK⟩ := hKge q (τ 1) hτ1.ge (e q x) hxb
      have hΦ1 : Φ 1 x = (χ q).symm (S (e q x)) := by rw [hx 1, hK, (e q).left_inv hts]
      exact ⟨hΦ1 ▸ (χ q).map_target ht, hxs, by rw [hΦ1, (χ q).right_inv ht]⟩
    have hSS : ∀ v, S (S v) = v := fun v => PiLp.ext fun l => by
      rcases hσ q l with h | h <;> simp [S, h]
    obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1 hend
    filter_upwards [hUo.eventually_mem hqU] with x hxU
    obtain ⟨hxχ, hxe, hχx⟩ := hU x hxU
    have hce := MorseDynamics.mdifferentiable_chart (he q).mem_atlas
    have hcχ := MorseDynamics.mdifferentiable_chart (hχ q).mem_atlas
    have hev : e q ∘ (Φ 1).symm =ᶠ[𝓝 (Φ 1 x)] S ∘ χ q := by
      filter_upwards [((Φ 1).symm.contMDiff.continuous.continuousAt).eventually
        (hUo.eventually_mem (by rwa [(Φ 1).symm_apply_apply]))] with z hz
      have h := (hU _ hz).2.2
      rw [(Φ 1).apply_symm_apply] at h
      simp only [comp_apply, h, hSS]
    show differential (𝓡 n) (𝓡 n) (e q) x
      (differential (𝓡 n) (𝓡 n) (Φ 1).symm (Φ 1 x) (X (Φ 1 x))) = _
    have hd : differential (𝓡 n) (𝓡 n) (e q ∘ (Φ 1).symm) (Φ 1 x) =
        (differential (𝓡 n) (𝓡 n) (e q) x).comp
          (differential (𝓡 n) (𝓡 n) (Φ 1).symm (Φ 1 x)) := by
      rw [differential_comp (by rw [(Φ 1).symm_apply_apply]; exact hce.mdifferentiableAt hxe)
        ((Φ 1).symm.mdifferentiable (by simp) _), (Φ 1).symm_apply_apply]
    have hd' := DFunLike.congr_fun hd (X (Φ 1 x))
    rw [ContinuousLinearMap.comp_apply] at hd'
    rw [← hd']
    change mfderiv (𝓡 n) (𝓡 n) (e q ∘ (Φ 1).symm) (Φ 1 x) (X (Φ 1 x)) = _
    rw [hev.mfderiv_eq, mfderiv_comp (Φ 1 x) S.differentiableAt.mdifferentiableAt
      (hcχ.mdifferentiableAt hxχ), mfderiv_eq_fderiv, S.fderiv]
    show S (differential (𝓡 n) (𝓡 n) (χ q) (Φ 1 x) (X (Φ 1 x))) = _
    rw [differential_eq_linField (hχ q).toIsLinearChart hxχ, hχx]
    exact PiLp.ext fun l => by
      simp only [S, ChartPath.signMap_apply, linField_apply]
      rcases hσ q l with h | h <;> simp [h]

end HandleCalculus.Rechart

end
