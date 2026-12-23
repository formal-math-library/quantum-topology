/-
Isotopies of graphs with strips are extended to the manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.TopologicalFour.Immersion.StableImmersion
import Canon.Manifold.CompactIsotopy

/-!
# Isotopies of strips

A graph in a closed manifold moves with a strip along it, and rests near its vertices.  An isotopy
of the manifold that rests near the resting points carries the graph and the directions in which
the strip leaves it.

## Main results

* `FurtherProofs.ContactClass.exists_isotopy_of_strips`: the isotopy.
-/

open Function Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {β : ℝ → ℝ × ℝ → M}

/-- Where one member of a smooth family of strips is immersed, the members near by are injective
near by. -/
theorem exists_nhds_injective_strip
    (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ fun p : ℝ × ℝ × ℝ => β p.1 p.2) {p : ℝ × ℝ × ℝ}
    (hp : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (β p.1) p.2)) :
    ∃ U ∈ 𝓝 p, ∀ s x y, (s, x) ∈ U → (s, y) ∈ U → β s x = β s y → x = y := by
  let D : ℝ × ℝ × ℝ →L[ℝ] E :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) (fun p : ℝ × ℝ × ℝ => β p.1 p.2) p
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) (fun p : ℝ × ℝ × ℝ => β p.1 p.2) p D :=
    (hβ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun v : ℝ × ℝ => (p.1, v)) p.2
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (β p.1) p.2 =
      D.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := (HasMFDerivAt.comp p.2 h1 h2).mfderiv
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (fun p : ℝ × ℝ × ℝ => (p.1, β p.1 p.2)) p
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod D) :=
    (hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_fst).prodMk h1
  rw [h3] at hp
  obtain ⟨U, hU, hinj⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
    (J := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
    (x := fun p : ℝ × ℝ × ℝ => (p.1, β p.1 p.2)) (c := p)
    ((contDiff_fst.contMDiff.prodMk (hβ.of_le (by simp))) p) (by
      rw [h4.mfderiv]
      refine (injective_iff_map_eq_zero ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod D)).2 ?_
      rintro ⟨a, v⟩ h
      obtain ⟨rfl, h⟩ : a = 0 ∧ D (a, v) = 0 := Prod.ext_iff.1 h
      rw [(injective_iff_map_eq_zero (D.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))).1 hp v h]
      rfl)
  exact ⟨U, hU, fun s x y hx hy h => congrArg Prod.snd (hinj hx hy (Prod.ext rfl h))⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- **Isotopies of strips.**  A graph consists of the points `β s (x, 0)`, `x` in `[A, B]`, and
`β s` is a strip along it.  For `s` in the unit interval the graph moves, but near the points of `Z`
it rests with its strip.  Elsewhere the graph has no double points, the strip is immersed, and the
graph misses a closed set `G`.  Then an isotopy of the manifold that rests near the resting points
and near `G` carries the graph and the directions of the strips. -/
theorem exists_isotopy_of_strips {A B r : ℝ} {Z : Set ℝ} {G : Set M} (hG : IsClosed G)
    (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ fun p : ℝ × ℝ × ℝ => β p.1 p.2) (hr : 0 < r)
    (hrest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x h, |h| < r → (∃ z ∈ Z, |x - z| < r) →
      β s (x, h) = β 0 (x, h))
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc A B, (∀ z ∈ Z, r / 4 ≤ |x - z|) →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (β s) (x, 0)))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc A B, (∀ z ∈ Z, r / 4 ≤ |x - z|) → ∀ y ∈ Icc A B,
      β s (x, 0) = β s (y, 0) → x = y)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc A B, (∀ z ∈ Z, r / 4 ≤ |x - z|) → β s (x, 0) ∉ G) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ᶠ y in 𝓝ˢ G, ∀ t, ψ t y = y) ∧
      (∀ x ∈ Icc A B, (∃ z ∈ Z, |x - z| < r / 2) → ∀ᶠ y in 𝓝 (β 0 (x, 0)), ∀ t, ψ t y = y) ∧
      ∀ x ∈ Icc A B, ψ 1 (β 0 (x, 0)) = β 1 (x, 0) ∧
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ 1) (β 0 (x, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (β 0) (x, 0) ((0 : ℝ), (1 : ℝ))) =
            (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (β 1) (x, 0) ((0 : ℝ), (1 : ℝ))) := by
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E) ∞ fun p : ℝ × ℝ × ℝ => β p.1 p.2 :=
    hβ.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hβc : Continuous fun p : ℝ × ℝ × ℝ => β p.1 p.2 := hβ.continuous
  -- the moving part and the resting part
  let Y : ℝ → Set ℝ := fun a => Icc A B \ Metric.thickening a Z
  have hY : ∀ a, IsCompact (Y a) := fun a => isCompact_Icc.diff Metric.isOpen_thickening
  have hYr : ∀ {a x}, r / 4 ≤ a → x ∈ Y a → ∀ z ∈ Z, r / 4 ≤ |x - z| := fun ha hx z hz =>
    ha.trans (not_lt.1 fun h => hx.2 (Metric.mem_thickening_iff.2 ⟨z, hz, h⟩))
  let D : Set ℝ := Icc A B ∩ Metric.cthickening (r / 2) Z
  have hD : IsCompact D := isCompact_Icc.inter_right Metric.isClosed_cthickening
  have hDr : ∀ x ∈ D, x ∈ Metric.thickening (3 * r / 4) Z := fun x hx =>
    Metric.cthickening_subset_thickening' (by linarith) (by linarith) Z hx.2
  have hrest' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.thickening (3 * r / 4) Z, ∀ h, |h| < r →
      β s (x, h) = β 0 (x, h) := fun s hs x hx h hh => by
    obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
    exact hrest s hs x h hh ⟨z, hz, lt_trans hxz (by linarith)⟩
  -- near the graph the strip is immersed, has no double points and keeps off the resting part
  have h1 : ∀ᶠ k : ℝ × ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Y (r / 2),
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (β q.1) (q.2, k.1)) := by
    refine (isCompact_Icc.prod (hY _)).eventually_forall_of_forall_eventually fun q hq => ?_
    have h := TopologicalFour.eventually_injective_mfderiv (p := (q.1, (q.2, (0 : ℝ))))
      ((hF _).of_le (by simp)) (himm q.1 hq.1 q.2 hq.2.1 (hYr (by linarith) hq.2))
    exact (Continuous.tendsto' (f := fun x : (ℝ × ℝ) × ℝ × ℝ => (x.2.1, (x.2.2, x.1.1)))
      (by fun_prop) (0, q) _ rfl).eventually h
  have hc : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => β x.2.1 (x.2.2.1, x.1.1) :=
    hβc.comp (f := fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => (x.2.1, (x.2.2.1, x.1.1))) (by fun_prop)
  have h2 : ∀ᶠ k : ℝ × ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Y (r / 2) ×ˢ Y (r / 2),
      β q.1 (q.2.1, k.1) = β q.1 (q.2.2, k.2) → (q.2.1, k.1) = (q.2.2, k.2) := by
    refine (isCompact_Icc.prod ((hY _).prod (hY _))).eventually_forall_of_forall_eventually
      fun q hq => ?_
    by_cases h : q.2.1 = q.2.2
    · obtain ⟨U, hU, hUinj⟩ := exists_nhds_injective_strip hβ (p := (q.1, (q.2.1, (0 : ℝ))))
        (himm q.1 hq.1 q.2.1 hq.2.1.1 (hYr (by linarith) hq.2.1))
      have h1 : Tendsto (fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => (x.2.1, (x.2.2.1, x.1.1))) (𝓝 (0, q))
          (𝓝 (q.1, (q.2.1, 0))) := Continuous.tendsto' (by fun_prop) _ _ rfl
      have h2 : Tendsto (fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => (x.2.1, (x.2.2.2, x.1.2))) (𝓝 (0, q))
          (𝓝 (q.1, (q.2.1, 0))) := Continuous.tendsto' (by fun_prop) _ _ (h ▸ rfl)
      filter_upwards [h1 hU, h2 hU] with x hx hx' using hUinj _ _ _ hx hx'
    · have h1 : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => β x.2.1 (x.2.2.2, x.1.2) :=
        hβc.comp (f := fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => (x.2.1, (x.2.2.2, x.1.2))) (by fun_prop)
      exact ((hc.continuousAt.ne_iff_eventually_ne h1.continuousAt).1 fun h' => h (hinj q.1 hq.1
        q.2.1 hq.2.1.1 (hYr (by linarith) hq.2.1) q.2.2 hq.2.2.1 h')).mono fun x hx h => absurd h hx
  have h3 : ∀ᶠ k : ℝ × ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Y (3 * r / 4) ×ˢ D,
      β q.1 (q.2.1, k.1) ≠ β 0 (q.2.2, 0) := by
    refine (isCompact_Icc.prod ((hY _).prod hD)).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have h1 : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => β 0 (x.2.2.2, 0) :=
      hβc.comp (f := fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => ((0 : ℝ), (x.2.2.2, (0 : ℝ)))) (by fun_prop)
    refine (hc.continuousAt.ne_iff_eventually_ne h1.continuousAt).1 fun h => ?_
    have h := h.trans (hrest' q.1 hq.1 q.2.2 (hDr _ hq.2.2) 0 (by simpa using hr)).symm
    have h := hinj q.1 hq.1 q.2.1 hq.2.1.1 (hYr (by linarith) hq.2.1) q.2.2 hq.2.2.1 h
    exact hq.2.1.2 (h ▸ hDr _ hq.2.2)
  have h3' : ∀ᶠ k : ℝ × ℝ in 𝓝 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Y (3 * r / 4), β q.1 (q.2, k.1) ∉ G := by
    refine (isCompact_Icc.prod (hY _)).eventually_forall_of_forall_eventually fun q hq => ?_
    have h1 : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ => β x.2.1 (x.2.2, x.1.1) :=
      hβc.comp (f := fun x : (ℝ × ℝ) × ℝ × ℝ => (x.2.1, (x.2.2, x.1.1))) (by fun_prop)
    exact (h1.continuousAt (x := (0, q))).eventually (hG.isOpen_compl.mem_nhds
      (hoff q.1 hq.1 q.2 hq.2.1 (hYr (by linarith) hq.2)))
  obtain ⟨ε, hε, hε'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (((h1.and h2).and h3).and h3')
  obtain ⟨a, ha, har, haε⟩ : ∃ a, 0 < a ∧ a < r ∧ a ≤ ε :=
    ⟨min (r / 2) ε, by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  have hmem : ∀ h ∈ Icc (-a) a, ∀ k ∈ Icc (-a) a, (h, k) ∈ Metric.closedBall (0 : ℝ × ℝ) ε :=
    fun h hh k hk => by
      rw [mem_closedBall_zero_iff, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (max_le (abs_le.2 hh) (abs_le.2 hk)).trans haε
  have hlt : ∀ h ∈ Icc (-a) a, |h| < r := fun h hh => (abs_le.2 hh).trans_lt har
  let W : Set M := ((fun x => β 0 (x, 0)) '' D ∪ G)ᶜ
  have hW : IsOpen W := ((hD.image
    (hβc.comp (f := fun x : ℝ => ((0 : ℝ), (x, (0 : ℝ)))) (by fun_prop))).isClosed.union
      hG).isOpen_compl
  obtain ⟨ψ, σ, h4, -, h5, ⟨C, hC, hCW, hfix⟩, -, -, hσ, -, h6⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family_of_stationary (E := E) (I' := 𝓘(ℝ, ℝ × ℝ))
      isOpen_univ hF.contMDiffOn ((hY (r / 2)).prod (isCompact_Icc (a := -a) (b := a)))
      (subset_univ _)
      (fun s hs p hp q hq h =>
        (hε' (hmem _ hp.2 _ hq.2)).1.1.2 (s, (p.1, q.1)) ⟨hs, hp.1, hq.1⟩ h)
      (fun s hs p hp => (hε' (hmem _ hp.2 _ hp.2)).1.1.1 (s, p.1) ⟨hs, hp.1⟩)
      ((hY (3 * r / 4)).prod (isCompact_Icc (a := -a) (b := a)))
      (prod_mono (sdiff_subset_sdiff_right (Metric.thickening_mono (by linarith) Z)) Subset.rfl)
      (fun p hp hp' s hs => hrest' s hs p.1
        (by_contra fun h => hp' ⟨⟨hp.1.1, h⟩, hp.2⟩) p.2 (hlt _ hp.2)) hW
      (fun s hs p hp => by
        rintro (⟨y, hy, h⟩ | h)
        · exact (hε' (hmem _ hp.2 _ hp.2)).1.2 (s, (p.1, y)) ⟨hs, hp.1, hy⟩ h.symm
        · exact (hε' (hmem _ hp.2 _ hp.2)).2 (s, p.1) ⟨hs, hp.1⟩ h)
  have h7 : ∀ x ∈ Icc A B, x ∈ Metric.thickening (r / 2) Z →
      ∀ᶠ y in 𝓝 (β 0 (x, 0)), ∀ t, ψ t y = y := fun x hx h => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h' =>
      hCW h' (Or.inl ⟨x, ⟨hx, Metric.thickening_subset_cthickening _ _ h⟩, rfl⟩)] with y hy t
    exact hfix t y hy
  refine ⟨ψ, ⟨h4, Diffeomorph.ext h5, C, hC, hfix⟩,
    mem_of_superset (hC.isClosed.isOpen_compl.mem_nhdsSet.2 fun y hy hy' => hCW hy' (Or.inr hy))
      fun y hy t => hfix t y hy,
    fun x hx ⟨z, hz, h⟩ => h7 x hx (Metric.mem_thickening_iff.2 ⟨z, hz, h⟩), fun x hx => ?_⟩
  -- the isotopy carries the fibre of the strip at `x`
  have h8 : ∀ᶠ h : ℝ in 𝓝 0, ψ 1 (β 0 (x, h)) = β 1 (x, h) := by
    by_cases hxZ : x ∈ Metric.thickening (r / 2) Z
    · have h1 : Continuous fun h : ℝ => β 0 (x, h) :=
        hβc.comp (f := fun h : ℝ => ((0 : ℝ), (x, h))) (by fun_prop)
      filter_upwards [h1.continuousAt.eventually (h7 x hx hxZ), Icc_mem_nhds (neg_lt_zero.2 ha) ha]
        with h hh hha
      rw [hh 1, hrest' 1 ⟨zero_le_one, le_rfl⟩ x (Metric.thickening_mono (by linarith) Z hxZ) h
        (hlt h hha)]
    · filter_upwards [Icc_mem_nhds (neg_lt_zero.2 ha) ha] with h hh
      simpa only [hσ] using h6 1 (x, h) ⟨⟨hx, hxZ⟩, hh⟩
  refine ⟨h8.self_of_nhds, ?_⟩
  have h9 : ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun h => β s (x, h)) 0
      ((show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (β s) (x, 0)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℝ)) := fun s => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun h : ℝ => (x, h)) 0
        (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0))
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (β s) :=
      hβ.comp (contDiff_const.prodMk contDiff_id).contMDiff
    exact HasMFDerivAt.comp 0 (h2.mdifferentiableAt (by simp)).hasMFDerivAt h1
  have h10 := ((((ψ 1).mdifferentiable (by simp)) (β 0 (x, 0))).hasMFDerivAt.comp 0
    (h9 0)).congr_of_eventuallyEq (h8.mono fun _ h => h.symm)
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) (h10.mfderiv.symm.trans (h9 1).mfderiv)

end FurtherProofs.ContactClass
