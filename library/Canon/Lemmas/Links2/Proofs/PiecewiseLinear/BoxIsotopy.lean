/-
Piecewise-linear isotopies of space with support in a box.
-/
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Bijection
import Canon.Lemmas.PiecewiseLinear.PolygonMove
import Canon.Other.Proofs.Lemmas.Manifold.PL.ComplexMotion
import Canon.Published2.Polyhedra.AmbientIsotopy
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Piecewise-linear isotopies of space with support in a box

`PiecewiseLinear.BoxIsotopic R P Q` says that a piecewise-linear isotopy of three-space that moves
only points of norm less than `R` carries `P` to `Q`.  The isotopy is given by one map of point and
time that is piecewise affine with finitely many pieces and bijective at every time.  So it is the
official notion for the open ball of radius `R` of the maximum norm: the inverse of such a map is
piecewise linear as well, and an official isotopy with bounded support has finitely many pieces.

## Main results

* `Published2.Links.PiecewiseLinear.boxIsotopic_iff`
-/

open Set Filter Topology

namespace Published2.Links.PiecewiseLinear

open _root_.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous selection among finitely many affine maps is piecewise affine. -/
private theorem isPiecewiseAffineOn_of_isAffineSelectionOn {f : E → F} (hc : Continuous f)
    (hf : IsAffineSelectionOn f univ) : Canon.IsPiecewiseAffineOn f univ := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨hc.continuousOn, fun x _ => ⟨univ, univ_mem, (fun a : E →ᵃ[ℝ] F =>
    (⟨a, a.continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] F)) '' A, A.finite_toSet.image _,
    fun y hy => ?_⟩⟩
  obtain ⟨a, ha, hya⟩ := hA y hy
  exact ⟨_, mem_image_of_mem _ ha, hya⟩

omit [FiniteDimensional ℝ E] in
/-- On a compact set a piecewise affine map is a selection among finitely many affine maps. -/
private theorem isAffineSelectionOn_of_isCompact {f : E → F} {s : Set E}
    (hf : Canon.IsPiecewiseAffineOn f s) (hs : IsCompact s) : IsAffineSelectionOn f s := by
  classical
  obtain ⟨A, hA, h⟩ := hf.exists_finite_selection hs
  refine ⟨hA.toFinset.image fun a => a.toAffineMap, fun p hp => ?_⟩
  obtain ⟨a, ha, hpa⟩ := h p hp
  exact ⟨_, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 ha), hpa⟩

/-- A map that keeps the time and moves only points of bounded norm is a homeomorphism if it is
continuous and bijective. -/
private theorem exists_homeomorph {h : E × ℝ → E} (hc : Continuous h)
    (hb : ∀ t, Function.Bijective fun x => h (x, t)) {R : ℝ} (hR : ∀ x t, R ≤ ‖x‖ → h (x, t) = x) :
    ∃ G : ℝ × E ≃ₜ ℝ × E, ∀ p, G p = (p.1, h (p.2, p.1)) := by
  let G : ℝ × E → ℝ × E := fun p => (p.1, h (p.2, p.1))
  have hGc : Continuous G := continuous_fst.prodMk (hc.comp (continuous_snd.prodMk continuous_fst))
  have hGb : Function.Bijective G := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · obtain ⟨t, x⟩ := p
      obtain ⟨s, y⟩ := q
      obtain ⟨rfl, he⟩ := Prod.ext_iff.1 hpq
      exact Prod.ext rfl ((hb t).1 he)
    · obtain ⟨x, hx⟩ := (hb q.1).2 q.2
      exact ⟨(q.1, x), Prod.ext rfl hx⟩
  have hle : ∀ p, ‖p‖ - |R| ≤ ‖G p‖ := fun p => by
    rcases le_or_gt R ‖p.2‖ with h1 | h1
    · rw [show G p = p from Prod.ext rfl (hR _ _ h1)]
      linarith [abs_nonneg R]
    · have h2 : ‖p.1‖ ≤ ‖G p‖ := norm_fst_le (G p)
      rw [sub_le_iff_le_add, Prod.norm_def]
      exact max_le (by linarith [abs_nonneg R]) (by linarith [le_abs_self R, norm_nonneg (G p)])
  have hGp : IsProperMap G := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hGc, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono hle (tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop)
  exact ⟨(Equiv.ofBijective G hGb).toHomeomorphOfContinuousClosed hGc hGp.isClosedMap,
    fun _ => rfl⟩

/-- **Piecewise-linear isotopies with support in a box.**  For all subsets `P` and `Q` of
three-space and all `R`, a piecewise-linear isotopy that moves no point of norm at least `R` carries
`P` to `Q` in the sense of `PiecewiseLinear.BoxIsotopic` exactly when `P` and `Q` are officially
ambient isotopic with support in the open ball of radius `R`. -/
theorem boxIsotopic_iff {R : ℝ} {P Q : Set (Fin 3 → ℝ)} :
    BoxIsotopic R P Q ↔ Published2.Polyhedra.AmbientIsotopicIn (Metric.ball 0 R) P Q := by
  constructor
  · rintro ⟨h, hc, hs, hb, h0, hR, rfl⟩
    obtain ⟨G, hG⟩ := exists_homeomorph hc hb hR
    have hGpl : Canon.IsPiecewiseAffineOn G univ := by
      have h1 : IsAffineSelectionOn (fun p : ℝ × (Fin 3 → ℝ) => p.1) univ :=
        isAffineSelectionOn_affine (LinearMap.fst ℝ ℝ (Fin 3 → ℝ)).toAffineMap univ
      have h2 : IsAffineSelectionOn (fun p : ℝ × (Fin 3 → ℝ) => p.2) univ :=
        isAffineSelectionOn_affine (LinearMap.snd ℝ ℝ (Fin 3 → ℝ)).toAffineMap univ
      exact isPiecewiseAffineOn_of_isAffineSelectionOn G.continuous
        ((h1.prodMk (hs.comp (h2.prodMk h1) (mapsTo_univ _ _))).congr fun p _ => hG p)
    have hGX : BijOn G (Icc (0 : ℝ) 1 ×ˢ univ) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      ⟨fun p hp => by rw [hG]; exact ⟨hp.1, trivial⟩, G.injective.injOn, fun q hq =>
        ⟨G.symm q, ⟨by
          have := congrArg Prod.fst (G.apply_symm_apply q)
          rw [hG] at this
          exact this ▸ hq.1, trivial⟩, G.apply_symm_apply q⟩⟩
    obtain ⟨H, hH, -⟩ := (exists_plHomeo_iff (X := Icc (0 : ℝ) 1 ×ˢ univ)
      (Y := Icc (0 : ℝ) 1 ×ˢ univ) G G.symm).2 ⟨⟨hGpl.mono (subset_univ _), hGX⟩,
        ⟨hGpl.homeomorph_symm.mono (subset_univ _), hGX.symm ⟨fun x _ => G.apply_symm_apply x,
          fun x _ => G.symm_apply_apply x⟩⟩, fun x _ => G.symm_apply_apply x⟩
    refine ⟨H, fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hH, hG]
    · refine Subtype.ext ((hH p).trans ((hG _).trans (Prod.ext rfl ?_)))
      rcases hp with hp | hp
      · rw [hp, h0]
      · exact hR _ _ (by simpa using hp)
    · rw [hH, hG, hp]
      exact ((hb 1).1.mem_set_image (s := P)).symm
  · rintro ⟨H, h1, h2, h3⟩
    have hX : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let c : (Fin 3 → ℝ) × ℝ → (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × (Fin 3 → ℝ))) := fun p =>
      ⟨(max 0 (min 1 p.2), p.1), hX p.2, trivial⟩
    have hcc : Continuous c := by fun_prop
    have hfst : ∀ p, (H (c p)).1.1 = max 0 (min 1 p.2) := fun p => h1 (c p)
    have hbij : ∀ t, Function.Bijective fun x => (H (c (x, t))).1.2 := fun t => by
      refine ⟨fun x y he => ?_, fun y => ?_⟩
      · exact congrArg (fun q => q.1.2) ((EquivLike.injective H) (Subtype.ext
          (Prod.ext ((hfst (x, t)).trans (hfst (y, t)).symm) he)))
      · have h4 : (H.symm (c (y, t))).1.1 = max 0 (min 1 t) := by
          rw [← h1, H.apply_symm_apply]
        have h5 : c ((H.symm (c (y, t))).1.2, t) = H.symm (c (y, t)) :=
          Subtype.ext (Prod.ext h4.symm rfl)
        refine ⟨(H.symm (c (y, t))).1.2, ?_⟩
        simp only [h5, H.apply_symm_apply]
        rfl
    have hfix : ∀ x t, R ≤ ‖x‖ → (H (c (x, t))).1.2 = x := fun x t hx => by
      rw [h2 _ (.inr (by simpa [c] using hx))]
    refine ⟨fun p => (H (c p)).1.2, by fun_prop, ?_, hbij, fun x => ?_, hfix, ?_⟩
    · let f : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) := fun q =>
        if hq : q ∈ Icc (0 : ℝ) 1 ×ˢ univ then (H ⟨q, hq⟩).1 else q
      have hf : ∀ q, (H q : ℝ × (Fin 3 → ℝ)) = f q := fun q => by simp only [f, dif_pos q.2]
      have hfK := isAffineSelectionOn_of_isCompact
        (((isPL_iff_isPiecewiseAffineOn hf).1 H.isPL).mono
          (prod_mono_right (subset_univ (Metric.closedBall 0 R))))
        (isCompact_Icc.prod (isCompact_closedBall 0 R))
      have hx : IsAffineSelectionOn (fun p : (Fin 3 → ℝ) × ℝ => p.1) univ :=
        isAffineSelectionOn_affine (LinearMap.fst ℝ (Fin 3 → ℝ) ℝ).toAffineMap univ
      have ht : IsAffineSelectionOn (fun p : (Fin 3 → ℝ) × ℝ => max 0 (min 1 p.2)) univ :=
        (isAffineSelectionOn_const 0 univ).max ((isAffineSelectionOn_const 1 univ).min
          (isAffineSelectionOn_affine (LinearMap.snd ℝ (Fin 3 → ℝ) ℝ).toAffineMap univ))
      classical
      obtain ⟨A, hA⟩ := ((hfK.comp ((ht.prodMk hx).mono
        (subset_univ {p : (Fin 3 → ℝ) × ℝ | ‖p.1‖ ≤ R}))
          fun p hp => ⟨hX _, mem_closedBall_zero_iff.2 hp⟩).affine_comp
            (LinearMap.snd ℝ ℝ (Fin 3 → ℝ)).toAffineMap)
      obtain ⟨B, hB⟩ := hx
      refine ⟨A ∪ B, fun p _ => ?_⟩
      rcases le_total ‖p.1‖ R with hp | hp
      · obtain ⟨a, ha, hpa⟩ := hA p hp
        exact ⟨a, Finset.mem_union_left _ ha, (congrArg Prod.snd (hf (c p))).trans hpa⟩
      · obtain ⟨b, hb, hpb⟩ := hB p trivial
        exact ⟨b, Finset.mem_union_right _ hb, (hfix p.1 p.2 hp).trans hpb⟩
    · show (H (c (x, 0))).1.2 = x
      rw [h2 _ (.inl (by simp [c]))]
    · ext y
      obtain ⟨x, rfl⟩ := (hbij 1).2 y
      rw [(hbij 1).1.mem_set_image]
      exact h3 (c (x, 1)) (by simp [c])

end Published2.Links.PiecewiseLinear
