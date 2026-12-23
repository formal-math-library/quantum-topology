/-
The critical points of a smooth family near a Morse member move along smooth curves.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Family
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Critical points of a family near a Morse member

For a smooth family `F` of functions on a closed manifold and a time `t₀` at which the member is
Morse, the critical points of the members for times near `t₀` are the values of finitely many
smooth curves, one through each critical point of `F t₀`.

## Main results

* `HandleCalculus.exists_critical_curve`: the curve through one non-degenerate critical point;
* `HandleCalculus.exists_critical_curves_of_compact`, `HandleCalculus.exists_critical_curves`:
  the critical sets for all times near `t₀`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : ℝ → M → ℝ}

/-- Near a non-degenerate critical point of a member the critical points of the nearby members
form a smooth curve through it. -/
theorem exists_critical_curve (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {t₀ : ℝ} {p : M} (hp : IsNondegenerateCriticalPoint (𝓡 n) (F t₀) p) :
    ∃ c : ℝ → M, c t₀ = p ∧ (∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ c t) ∧
      ∀ᶠ z in 𝓝 (t₀, p), (IsCriticalPoint (𝓡 n) (F z.1) z.2 ↔ z.2 = c z.1) := by
  set E := EuclideanSpace ℝ (Fin n)
  set χ := chartAt E p
  have he : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp' : p ∈ χ.source := mem_chart_source E p
  set G : ℝ × E → ℝ := fun q => F q.1 (χ.symm q.2)
  have hGs : ContDiffOn ℝ ∞ G (univ ×ˢ χ.target) := contDiffOn_familyInChart hF he
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ χ.target) := isOpen_univ.prod χ.open_target
  set D : ℝ × E → E →L[ℝ] ℝ := fun q => (fderiv ℝ G q).comp (.inr ℝ ℝ E)
  have hDs : ContDiffOn ℝ ∞ D (univ ×ˢ χ.target) :=
    (hGs.fderiv_of_isOpen hopen le_rfl).clm_comp contDiffOn_const
  have hslice : ∀ q ∈ (univ : Set ℝ) ×ˢ χ.target, fderiv ℝ (fun y => G (q.1, y)) q.2 = D q :=
    fun q hq => (HasFDerivAt.comp (g := G) q.2
      ((hGs.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
  set u : ℝ × E := (t₀, χ p)
  have hu : u ∈ (univ : Set ℝ) ×ˢ χ.target := ⟨trivial, χ.map_source hp'⟩
  have hDu : ContDiffAt ℝ ∞ D u := hDs.contDiffAt (hopen.mem_nhds hu)
  have hcritD : ∀ t y, y ∈ χ.source → (IsCriticalPoint (𝓡 n) (F t) y ↔ D (t, χ y) = 0) := by
    intro t y hy
    rw [isCriticalPoint_iff_fderiv_extend_eq_zero he hy BoundarylessManifold.isInteriorPoint
      ((contMDiff_member hF t).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
      ← hslice (t, χ y) ⟨trivial, χ.map_source hy⟩]
    simp [G, comp_def]
    rfl
  have hD0 : D u = 0 := (hcritD t₀ p hp').1 hp.2.2.1
  -- the second derivative is invertible
  have hsec : fderiv ℝ D u ∘L .inr ℝ ℝ E = chartHessian (𝓡 n) (F t₀) p := by
    have hev : (fun y => fderiv ℝ (fun z => G (t₀, z)) y) =ᶠ[𝓝 (χ p)] fun y => D (t₀, y) :=
      (χ.open_target.eventually_mem (χ.map_source hp')).mono fun y hy =>
        hslice (t₀, y) ⟨trivial, hy⟩
    have h2 : fderiv ℝ (fun y => D (t₀, y)) (χ p) = fderiv ℝ D u ∘L .inr ℝ ℝ E :=
      (HasFDerivAt.comp (g := D) (χ p) (hDu.differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t₀ (χ p))).fderiv
    rw [← h2, ← hev.fderiv_eq]
    simp [chartHessian, G, χ, comp_def]
    rfl
  have hinj : Injective (chartHessian (𝓡 n) (F t₀) p) :=
    (injective_iff_map_eq_zero _).2 fun v hv => hp.2.2.2 v fun w => by simp [hv]
  have hinv : (fderiv ℝ D u ∘L .inr ℝ ℝ E).IsInvertible := by
    rw [hsec]
    have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
      (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
        LinearMap.toContinuousLinearMap.finrank_eq
    exact ⟨(LinearEquiv.ofBijective (chartHessian (𝓡 n) (F t₀) p).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
        ).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  set ψ := hDu.implicitFunction (by simp) hinv
  have hψ0 : ψ t₀ = χ p :=
    (hDu.eventually_apply_eq_iff_implicitFunction (by simp) hinv).self_of_nhds.1 rfl
  have hψs : ContDiffAt ℝ ∞ ψ t₀ := hDu.contDiffAt_implicitFunction (by simp) hinv
  -- smoothness at all nearby times: the implicit function is the one of each nearby point
  have hψev : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t := by
    have hpath : Tendsto (fun t => (t, ψ t)) (𝓝 t₀) (𝓝 u) := by
      simpa only [u, hψ0, id] using (continuousAt_id.prodMk hψs.continuousAt).tendsto
    have hinvo : ∀ᶠ q in 𝓝 u, (fderiv ℝ D q ∘L .inr ℝ ℝ E).IsInvertible := by
      have hc : ContinuousAt (fun q => fderiv ℝ D q ∘L .inr ℝ ℝ E) u :=
        ((hDu.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
      exact hc.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hinv)
    have hDo : ∀ᶠ q in 𝓝 u, ContDiffAt ℝ ∞ D q :=
      (hopen.eventually_mem hu).mono fun q hq => hDs.contDiffAt (hopen.mem_nhds hq)
    have huniq := (hDu.eventually_apply_eq_iff_implicitFunction (by simp) hinv).eventually_nhds
    filter_upwards [hpath.eventually (hinvo.and (hDo.and huniq)),
      (hDu.eventually_apply_implicitFunction (by simp) hinv).eventually_nhds]
      with t ⟨hi, hd, hun⟩ happ
    have hθ0 : hd.implicitFunction (by simp) hi t = ψ t :=
      (hd.eventually_apply_eq_iff_implicitFunction (by simp) hi).self_of_nhds.1 rfl
    have hθs : ContDiffAt ℝ ∞ (hd.implicitFunction (by simp) hi) t :=
      hd.contDiffAt_implicitFunction (by simp) hi
    refine hθs.congr_of_eventuallyEq ?_
    have hθpath : Tendsto (fun s => (s, hd.implicitFunction (by simp) hi s)) (𝓝 t)
        (𝓝 (t, ψ t)) := by
      simpa only [hθ0, id] using (continuousAt_id.prodMk hθs.continuousAt).tendsto
    filter_upwards [hθpath.eventually hun, hd.eventually_apply_implicitFunction (by simp) hi]
      with s hs hs'
    exact (hs.1 (hs'.trans happ.self_of_nhds)).symm ▸ rfl
  refine ⟨fun t => χ.symm (ψ t), by simp [hψ0, χ.left_inv hp'], ?_, ?_⟩
  · filter_upwards [hψev, hψs.continuousAt.eventually_mem
      (χ.open_target.mem_nhds (by rw [hψ0]; exact χ.map_source hp'))] with t h1 h2
    exact (contMDiffAt_symm_of_mem_maximalAtlas he h2).comp t h1.contMDiffAt
  · have hmap : Tendsto (fun z : ℝ × M => (z.1, χ z.2)) (𝓝 (t₀, p)) (𝓝 u) :=
      continuousAt_fst.prodMk
        (ContinuousAt.comp (x := (t₀, p)) (χ.continuousAt hp') continuousAt_snd)
    have hψt : ∀ᶠ z : ℝ × M in 𝓝 (t₀, p), ψ z.1 ∈ χ.target :=
      (ContinuousAt.comp (g := ψ) (x := (t₀, p)) hψs.continuousAt continuousAt_fst).eventually_mem
        (χ.open_target.mem_nhds (by simpa [hψ0] using χ.map_source hp'))
    filter_upwards [hmap.eventually (hDu.eventually_apply_eq_iff_implicitFunction (by simp) hinv),
      continuousAt_snd.eventually (χ.open_source.mem_nhds hp'), hψt] with z hz hzs hzt
    rw [hD0] at hz
    rw [hcritD z.1 z.2 hzs, hz]
    constructor
    · intro h
      rw [show ψ z.1 = χ z.2 from h, χ.left_inv hzs]
    · intro h
      change ψ z.1 = χ z.2
      rw [h, χ.right_inv hzt]

/-- For times near that of a Morse member with finitely many critical points, near which the members
have none outside a compact set, the critical points of the members are the values of smooth
curves through the critical points of that member. -/
theorem exists_critical_curves_of_compact
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {t₀ : ℝ} (hf : IsMorseFunction (𝓡 n) (F t₀))
    (hfin : {p | IsCriticalPoint (𝓡 n) (F t₀) p}.Finite) {K : Set M} (hK : IsCompact K)
    (hout : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, ¬IsCriticalPoint (𝓡 n) (F t) x) :
    ∃ c : {p // IsCriticalPoint (𝓡 n) (F t₀) p} → ℝ → M, (∀ q, c q t₀ = q.1) ∧
      (∀ q, ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (c q) t) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x, IsCriticalPoint (𝓡 n) (F t) x ↔ ∃ q, x = c q t := by
  have : Finite {p // IsCriticalPoint (𝓡 n) (F t₀) p} :=
    hfin.to_subtype
  choose c hc0 hcs hciff using
    fun q : {p // IsCriticalPoint (𝓡 n) (F t₀) p} => exists_critical_curve hF (hf.2 q.1 q.2)
  refine ⟨c, hc0, hcs, ?_⟩
  have hfwd : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K,
      IsCriticalPoint (𝓡 n) (F t) x → ∃ q, x = c q t := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun t x => IsCriticalPoint (𝓡 n) (F t) x → ∃ q, x = c q t) fun x _ => ?_
    by_cases hx : IsCriticalPoint (𝓡 n) (F t₀) x
    · exact (hciff ⟨x, hx⟩).mono fun z hz h => ⟨⟨x, hx⟩, hz.1 h⟩
    · exact (Canon.eventually_not_isCriticalPoint hF BoundarylessManifold.isInteriorPoint hx).mono
        fun z hz h => absurd h hz
  have hbwd : ∀ᶠ t in 𝓝 t₀, ∀ q, IsCriticalPoint (𝓡 n) (F t) (c q t) := by
    refine eventually_all.2 fun q => ?_
    have hpath : Tendsto (fun t => (t, c q t)) (𝓝 t₀) (𝓝 (t₀, q.1)) := by
      simpa only [hc0 q, id] using
        (continuousAt_id.prodMk (hcs q).self_of_nhds.continuousAt).tendsto
    exact (hpath.eventually (hciff q)).mono fun t ht => ht.2 rfl
  filter_upwards [hfwd, hbwd, hout] with t h1 h2 h3 x
  exact ⟨fun hx => h1 x (by_contra fun hxK => h3 x hxK hx) hx, fun ⟨q, hq⟩ => hq ▸ h2 q⟩

/-- On a closed manifold, for times near that of a Morse member the critical points of the members
are the values of smooth curves through the critical points of that member. -/
theorem exists_critical_curves [CompactSpace M]
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {t₀ : ℝ} (hf : IsMorseFunction (𝓡 n) (F t₀)) :
    ∃ c : {p // IsCriticalPoint (𝓡 n) (F t₀) p} → ℝ → M, (∀ q, c q t₀ = q.1) ∧
      (∀ q, ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (c q) t) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ x, IsCriticalPoint (𝓡 n) (F t) x ↔ ∃ q, x = c q t :=
  exists_critical_curves_of_compact hF hf hf.finite_setOf_isCriticalPoint isCompact_univ
    (.of_forall fun _ x hx => absurd (mem_univ x) hx)

end HandleCalculus
