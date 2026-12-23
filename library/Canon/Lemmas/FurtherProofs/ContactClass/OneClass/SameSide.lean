/-
Two fields on the same side of a graph.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CommonAngle

/-!
# Fields on the same side of a graph

A function that vanishes on a graph and increases along one field is carried by an isotopy to one
that increases along a second field, if no field between the two is tangent to the graph.  A third
function increases along both fields: near a point of a smooth edge it is a linear form of the
chart, corrected along the edge, and a partition of unity joins these functions.

## Main results

* `FurtherProofs.ContactClass.exists_function_of_curve`: a function that vanishes on a curve and
  increases along two tangent vectors on the same side of it;
* `FurtherProofs.ContactClass.exists_isotopy_of_sameSide`: the isotopy.
-/

open Function Set Filter Topology FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A linear form that vanishes on a line and is positive on a segment that misses it. -/
theorem exists_dual_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v w e : E}
    (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, (1 - a) • v + a • w ≠ b • e) :
    ∃ l : StrongDual ℝ E, l e = 0 ∧ 0 < l v ∧ 0 < l w := by
  have hs : IsCompact (segment ℝ v w) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hd : Disjoint ((ℝ ∙ e : Submodule ℝ E) : Set E) (segment ℝ v w) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [segment_eq_image] at hx'
    obtain ⟨a, ha, hab⟩ := hx'
    exact h a ha b hab
  obtain ⟨l, s, t, hl, hst, hlt⟩ := geometric_hahn_banach_closed_compact (ℝ ∙ e).convex
    (Submodule.closed_of_finiteDimensional _) (convex_segment v w) hs hd
  have h0 : 0 < s := by simpa using hl 0 (Submodule.zero_mem _)
  refine ⟨l, ?_, h0.trans (hst.trans (hlt v (left_mem_segment ℝ v w))),
    h0.trans (hst.trans (hlt w (right_mem_segment ℝ v w)))⟩
  by_contra hle
  have := hl _ (Submodule.smul_mem _ (s / l e) (Submodule.mem_span_singleton_self e))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hle] at this
  exact this.false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function near a point of a curve that vanishes on the curve, with a given derivative. -/
theorem exists_contDiffAt_of_curve {γ : ℝ → E} {u : ℝ} {e : E}
    (hγ : ∀ᶠ s in 𝓝 u, ContDiffAt ℝ ∞ γ s) (he : HasDerivAt γ e u) (he0 : e ≠ 0)
    {l : StrongDual ℝ E} (hl : l e = 0) :
    ∃ k : E → ℝ, (∀ᶠ z in 𝓝 (γ u), ContDiffAt ℝ ∞ k z) ∧ (∀ᶠ s in 𝓝 u, k (γ s) = 0) ∧
      HasFDerivAt k l (γ u) := by
  obtain ⟨q, hq⟩ := SeparatingDual.exists_eq_one (R := ℝ) he0
  have hp' : HasFDerivAt (q ∘ γ) (ContinuousLinearMap.id ℝ ℝ) u := by
    refine (q.hasFDerivAt.comp u he.hasFDerivAt).congr_fderiv ?_
    ext
    simp [hq]
  have hp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (q ∘ γ) u := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (hγ.mono fun s hs => (q.contDiff.contDiffAt.comp s hs).contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, hp'.fderiv]
    exact bijective_id
  set σ := hp.localInverse with hσd
  have hσ : ∀ᶠ t in 𝓝 (q (γ u)), ContDiffAt ℝ ∞ σ t := by
    filter_upwards [σ.open_source.mem_nhds hp.localInverse_mem_source] with t ht
    exact (σ.contMDiffOn_toFun.contMDiffAt (σ.open_source.mem_nhds ht)).contDiffAt
  have hσp : ∀ᶠ s in 𝓝 u, σ (q (γ s)) = s := hp.localInverse_eventuallyEq_left
  have hσu : σ (q (γ u)) = u := hσp.self_of_nhds
  refine ⟨fun z => l (z - γ (σ (q z))), ?_, hσp.mono fun s hs => by simp [hs], ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 (γ u), ContDiffAt ℝ ∞ σ (q z) := q.continuous.continuousAt.eventually hσ
    have h2 : ∀ᶠ z in 𝓝 (γ u), ContDiffAt ℝ ∞ γ (σ (q z)) :=
      (ContinuousAt.comp (f := q) hσ.self_of_nhds.continuousAt
        q.continuous.continuousAt).eventually (by simpa only [comp_apply, hσu] using hγ)
    filter_upwards [h1, h2] with z h1 h2
    exact l.contDiff.contDiffAt.comp z (contDiffAt_id.sub
      (h2.comp z (h1.comp z q.contDiff.contDiffAt)))
  · have h1 := (hσ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt γ _ (σ (q (γ u))) := hσu.symm ▸ he.hasFDerivAt
    refine (l.hasFDerivAt.comp (γ u) ((hasFDerivAt_id (γ u)).sub
      (h2.comp (γ u) (h1.comp (γ u) q.hasFDerivAt)))).congr_fderiv ?_
    ext v
    simp [hl]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A function that vanishes on a curve** and increases along two tangent vectors on the same
side of it. -/
theorem exists_function_of_curve {c : ℝ → M} {u : ℝ} {v w e : E}
    (hc : ∀ᶠ s in 𝓝 u, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c s)
    (hce : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c u (1 : ℝ) = e) (he : e ≠ 0)
    (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, (1 - a) • v + a • w ≠ b • e) :
    ∃ h : M → ℝ, (∀ᶠ y in 𝓝 (c u), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h y) ∧
      (∀ᶠ s in 𝓝 u, h (c s) = 0) ∧ 0 < rate h (c u) v ∧ 0 < rate h (c u) w := by
  obtain ⟨l, hle, hlv, hlw⟩ := exists_dual_pos h
  have hcu := hc.self_of_nhds
  set φ := extChartAt 𝓘(ℝ, E) (c u) with hφ
  have hφs : ∀ᶠ y in 𝓝 (c u), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ y := by
    filter_upwards [(chartAt E (c u)).open_source.mem_nhds (mem_chart_source E (c u))] with y hy
      using contMDiffAt_extChartAt' hy
  have hφ' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (c u) (ContinuousLinearMap.id ℝ E) := by
    have h1 := (hφs.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [hφ, mfderiv_extChartAt_self] at h1
  have hγ : ∀ᶠ s in 𝓝 u, ContDiffAt ℝ ∞ (φ ∘ c) s := by
    filter_upwards [hc, hcu.continuousAt.eventually hφs] with s hs hs'
    exact (hs'.comp s hs).contDiffAt
  have hγ' : HasDerivAt (φ ∘ c) e u := by
    let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c u
    have h1 : HasFDerivAt (φ ∘ c) L u :=
      (hφ'.comp u (hcu.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    exact h1.hasDerivAt.congr_deriv hce
  obtain ⟨k, hk, hk0, hk'⟩ := exists_contDiffAt_of_curve hγ hγ' he hle
  have hr : ∀ x : E, rate (k ∘ φ) (c u) x = l x := fun x => by
    have h1 := hk'.hasMFDerivAt.comp (c u) hφ'
    exact congrArg (fun L : E →L[ℝ] ℝ => L x) h1.mfderiv
  refine ⟨k ∘ φ, ?_, hk0, (hr v).symm ▸ hlv, (hr w).symm ▸ hlw⟩
  filter_upwards [hφs, hφs.self_of_nhds.continuousAt.eventually hk] with y h1 h2
  exact h2.contMDiffAt.comp y h1

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- Functions that vanish on a compact set near each of its points and increase along two fields
are joined to one function. -/
theorem exists_function_of_local {Γ : Set M} (hΓ : IsCompact Γ)
    {N N' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hN : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, N x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hN' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, N' x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (h : ∀ x ∈ Γ, ∃ H : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ᶠ y in 𝓝 x, y ∈ Γ → H y = 0) ∧
      0 < rate H x (N x) ∧ 0 < rate H x (N' x)) :
    ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x ∈ Γ, g x = 0) ∧
      ∀ x ∈ Γ, 0 < rate g x (N x) ∧ 0 < rate g x (N' x) := by
  have hg : ∀ {F : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F → ∀ {X : (x : M) → TangentSpace 𝓘(ℝ, E) x},
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) →
      Continuous fun x => rate F x (X x) := fun hF _ hX =>
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hF hX.contMDiffOn)).continuous
  choose! H hH hH0 hHN hHN' using h
  let U : M → Set M := fun x => interior {y | (y ∈ Γ → H x y = 0) ∧ 0 < rate (H x) y (N y) ∧
    0 < rate (H x) y (N' y)}
  have hU : ∀ x ∈ Γ, U x ∈ 𝓝 x := fun x hx => interior_mem_nhds.2 <| (hH0 x hx).and <|
    ((hg (hH x hx) hN).continuousAt.eventually (lt_mem_nhds (hHN x hx))).and
      ((hg (hH x hx) hN').continuousAt.eventually (lt_mem_nhds (hHN' x hx)))
  obtain ⟨t, ht, hΓt⟩ := hΓ.elim_nhds_subcover U hU
  let p : Fin t.card → M := fun i => t.equivFin.symm i
  have hp : ∀ i, p i ∈ Γ := fun i => ht _ (t.equivFin.symm i).2
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hΓ.isClosed
    (fun i => U (p i)) (fun i => isOpen_interior) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hΓt hx)
      exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [p] using hxy⟩
  have hρU : ∀ i x, ρ i x ≠ 0 → x ∈ U (p i) := fun i x hx => hρ i (subset_tsupport _ hx)
  have h0 : ∀ x ∈ Γ, ∀ i, ρ i x * H (p i) x = 0 := fun x hx i => by
    by_cases hi : ρ i x = 0
    · rw [hi, zero_mul]
    · rw [(interior_subset (hρU i x hi)).1 hx, mul_zero]
  let L : Fin t.card → (x : M) → E →L[ℝ] ℝ := fun i x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (H (p i)) x
  have hd : ∀ x ∈ Γ, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (∑ i, (ρ i : M → ℝ) * H (p i)) x
      (∑ i, ρ i x • L i x : E →L[ℝ] ℝ) := fun x hx => by
    refine HasMFDerivAt.sum fun i _ => ?_
    by_cases hi : x ∈ tsupport (ρ i)
    · refine ((((ρ i).contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt.mul
        ((hH (p i) (hp i) x).mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv ?_
      let R : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (ρ i) x
      refine ContinuousLinearMap.ext fun v => ?_
      show ρ i x * L i x v + H (p i) x * R v = ρ i x * L i x v
      rw [(interior_subset (hρ i hi)).1 hx, zero_mul, add_zero]
    · have h1 := notMem_tsupport_iff_eventuallyEq.1 hi
      refine ((hasMFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_).congr_mfderiv ?_
      · filter_upwards [h1] with y hy
        simp [hy]
      · rw [h1.self_of_nhds]
        exact (zero_smul ℝ (L i x)).symm
  have hpos : ∀ {X : (x : M) → TangentSpace 𝓘(ℝ, E) x},
      (∀ i, ∀ x ∈ U (p i), 0 < rate (H (p i)) x (X x)) → ∀ x ∈ Γ,
        0 < rate (∑ i, (ρ i : M → ℝ) * H (p i)) x (X x) := fun {X} hX x hx => by
    have h1 : rate (∑ i, (ρ i : M → ℝ) * H (p i)) x (X x) =
        ∑ i, ρ i x * rate (H (p i)) x (X x) :=
      (congrArg (fun A : E →L[ℝ] ℝ => A (X x)) (hd x hx).mfderiv).trans (sum_apply ..)
    obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem hx
    rw [h1]
    refine Finset.sum_pos' (fun j _ => ?_)
      ⟨i, Finset.mem_univ i, mul_pos hi (hX i x (hρU i x hi.ne'))⟩
    by_cases hj : ρ j x = 0
    · rw [hj, zero_mul]
    · exact mul_nonneg (ρ.nonneg j x) (hX j x (hρU j x hj)).le
  refine ⟨∑ i, (ρ i : M → ℝ) * H (p i), ?_, fun x hx => ?_, fun x hx =>
    ⟨hpos (fun i x hx => (interior_subset hx).2.1) x hx,
      hpos (fun i x hx => (interior_subset hx).2.2) x hx⟩⟩
  · exact contMDiff_finsetSum' fun i _ => (ρ i).contMDiff.mul (hH (p i) (hp i))
  · simp [h0 x hx]

/-- **Fields on the same side of a graph.**  Let `f` vanish on the compact set `Γ` and increase
along the field `N`.  If at every point of `Γ` it increases along a second field `N'` too, or `Γ` is
a smooth curve there and no field between `N` and `N'` is tangent to it, then an isotopy that fixes
`Γ` carries `f` to a function that increases along `N'`. -/
theorem exists_isotopy_of_sameSide {Γ : Set M} (hΓ : IsCompact Γ)
    {N N' : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hN : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, N x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hN' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, N' x⟩ : TangentBundle 𝓘(ℝ, E) M))
    {f : M → ℝ} (hf : ∀ᶠ x in 𝓝ˢ Γ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) (hf0 : ∀ x ∈ Γ, f x = 0)
    (hfN : ∀ x ∈ Γ, 0 < rate f x (N x))
    (hside : ∀ x ∈ Γ, 0 < rate f x (N' x) ∨ ∃ (c : ℝ → M) (u : ℝ) (e : E), c u = x ∧
      (∀ᶠ s in 𝓝 u, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c s) ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c u (1 : ℝ) = e ∧ e ≠ 0 ∧
      (∀ V ∈ 𝓝 u, ∀ᶠ y in 𝓝 x, y ∈ Γ → y ∈ c '' V) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, (1 - a) • N x + a • N' x ≠ b • e) :
    ∃ (g : M → ℝ) (ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
      (∀ᶠ x in 𝓝ˢ Γ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g x) ∧ (∀ x ∈ Γ, g x = 0) ∧
      (∀ x ∈ Γ, 0 < rate g x (N' x)) ∧ Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ t, ∀ x ∈ Γ, ψ t x = x) ∧ ∀ᶠ x in 𝓝ˢ Γ, g (ψ 1 x) = f x := by
  have hr : ∀ {F f : M → ℝ} {x : M}, F =ᶠ[𝓝 x] f → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      rate F x v = rate f x v := fun he v => by
    rw [rate, rate, he.mfderiv_eq]
    rfl
  obtain ⟨g, hg, hg0, hgN⟩ := exists_function_of_local hΓ hN hN' fun x hx => by
    rcases hside x hx with h | ⟨c, u, e, rfl, hc, hce, he, hcΓ, hne⟩
    · obtain ⟨F, hF, hFf⟩ := exists_contMDiff_eventuallyEq hΓ.isClosed hf
      have h1 := hr (hFf.filter_mono (nhds_le_nhdsSet hx))
      exact ⟨F, hF, Eventually.of_forall fun y hy =>
        (hFf.self_of_nhdsSet hy).trans (hf0 y hy), (h1 _).symm ▸ hfN x hx, (h1 _).symm ▸ h⟩
    · obtain ⟨k, hk, hk0, hkN, hkN'⟩ := exists_function_of_curve hc hce he hne
      obtain ⟨F, hF, hFk⟩ := exists_contMDiff_eventuallyEq (isClosed_singleton (x := c u))
        (f := k) (by rwa [nhdsSet_singleton])
      rw [nhdsSet_singleton] at hFk
      refine ⟨F, hF, ?_, (hr hFk _).symm ▸ hkN, (hr hFk _).symm ▸ hkN'⟩
      filter_upwards [hFk, hcΓ _ hk0] with y h1 h2 hy
      obtain ⟨s, hs, rfl⟩ := h2 hy
      exact h1.trans hs
  obtain ⟨ψ, hψ, -, hψΓ, hψg⟩ := exists_isotopy_comp_eq hΓ isOpen_univ (subset_univ Γ) hf
    (Eventually.of_forall fun x => hg x) (fun x hx => (hf0 x hx).trans (hg0 x hx).symm)
    fun x hx => ⟨N x, hfN x hx, (hgN x hx).1⟩
  exact ⟨g, ψ, Eventually.of_forall fun x => hg x, hg0, fun x hx => (hgN x hx).2, hψ, hψΓ, hψg⟩

end FurtherProofs.ContactClass
