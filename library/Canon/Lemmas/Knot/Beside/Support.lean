/-
Isotopies of link cobordisms with the motion cut off far away, and unions with cylinders.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Knot.Cobordism.FamilyInverse
import Canon.Lemmas.Knot.Beside.Cobordism

/-!
# Cutting an isotopy of cobordisms off

The velocity of a motion of `ℝ³ × ℝ` that is still outside the slab `0 < t < 1`, cut off outside a
large ball of `ℝ³`, has as its flow a motion that is still outside a compact set of `ℝ³` and agrees
with the first one over a given compact set.  So isotopic cobordisms stay isotopic with a cylinder
beside them that is far away.

## Main results

* `Knot.exists_family_eq_on_prod`: the cut motion.
* `Knot.LinkCobordism.IsotopicB.exists_beside`: isotopy of cobordisms beside a far cylinder.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Metric

noncomputable section

namespace Knot

/-- A motion of `ℝ³ × ℝ` that is still outside the slab `0 < t < 1` agrees at time `1`, over a
compact set of `ℝ³`, with one that is still outside a larger compact set as well. -/
theorem exists_family_eq_on_prod (ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ)
    ≃ₘ⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ)), 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ))⟯
      (EuclideanSpace ℝ (Fin 3) × ℝ))
    (hψ : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2)
      (h0 : ∀ p, ψ 0 p = p)
    (hfix : ∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p) {A : Set (EuclideanSpace ℝ (Fin 3))}
      (hA : IsCompact A) :
    ∃ ψ' : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ)),
      𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ))⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ' p.1 p.2) ∧ (∀ p, ψ' 0 p = p) ∧
      (∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ' u p = p) ∧
      (∃ B, IsCompact B ∧ ∀ u p, p.1 ∉ B → ψ' u p = p) ∧
      ∀ p, p.1 ∈ A → ψ' 1 p = ψ 1 p := by
  set Ψ : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → (EuclideanSpace ℝ (Fin 3) × ℝ) := fun p => ψ p.1 p.2
  -- the velocity of the motion
  set w : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → (EuclideanSpace ℝ (Fin 3) × ℝ) := fun x => fderiv ℝ Ψ
    (x.1, (ψ x.1).symm x.2) (1, 0)
  have hw : ContDiff ℝ ∞ w := ((hψ.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_fst.prodMk (contDiff_symm_family ψ hψ))).clm_apply contDiff_const
  have hwd : ∀ u p, HasDerivAt (fun v => ψ v p) (w (u, ψ u p)) u := by
    intro u p
    have h := ((hψ.differentiable (by simp) (u, p)).hasFDerivAt).comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u p))
    simpa [w, Ψ, Function.comp_def] using h
  have hw0 : ∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → w (u, p) = 0 := by
    intro u p hp
    have h := hwd u p
    rw [hfix u p hp, funext fun v => hfix v p hp] at h
    exact h.unique (hasDerivAt_const u p)
  -- the region swept by the set
  set A₁ : Set (EuclideanSpace ℝ (Fin 3)) := Prod.fst ''
    (Ψ '' (Icc (0 : ℝ) 1 ×ˢ (A ×ˢ Icc (0 : ℝ) 1))) ∪ A
  have hA₁ : IsCompact A₁ :=
    (((isCompact_Icc.prod (hA.prod isCompact_Icc)).image hψ.continuous).image continuous_fst).union
      hA
  obtain ⟨R, hR⟩ := hA₁.isBounded.subset_closedBall 0
  set χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨max R 1, max R 1 + 1, by positivity, by
    linarith⟩
  set η : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set W : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) := fun x =>
    (0, (η x.1 * χ x.2.1) • w x)
  have hW : ContDiff ℝ ∞ W := contDiff_const.prodMk
    (((η.contDiff.comp contDiff_fst).mul (χ.contDiff.comp (contDiff_fst.comp contDiff_snd))).smul
      hw)
  have hWs : HasCompactSupport W := by
    refine HasCompactSupport.intro (K := closedBall (0 : ℝ) 2 ×ˢ
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max R 1 + 1) ×ˢ Icc (0 : ℝ) 1))
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)) ?_
    rintro ⟨u, x, t⟩ hx
    simp only [mem_prod, not_and_or] at hx
    rcases hx with hu | hx | ht
    · simp [W, η.zero_of_le_dist (x := u) (not_le.1 fun h => hu h).le]
    · simp [W, χ.zero_of_le_dist (x := x) (not_le.1 fun h => hx h).le]
    · have : t ≤ 0 ∨ 1 ≤ t := by
        rcases lt_or_ge t 0 with h | h
        · exact .inl h.le
        · exact .inr (le_of_lt (not_le.1 fun h' => ht ⟨h, h'⟩))
      simp [W, hw0 u (x, t) this]
  obtain ⟨C, hC⟩ := hWs.exists_bound_of_continuous hW.continuous
  obtain ⟨K, hK⟩ := hW.lipschitzWith_of_hasCompactSupport hWs (by simp)
  set V : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) := fun x => (1, 0)
    + W x
  have hVK : LipschitzWith K V := fun x y => by simpa [V, edist_add_left] using hK x y
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded
    (contDiff_const.add hW : ContDiff ℝ ∞ V) hVK
    (C := ⟨‖((1, 0) : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ))‖ + max C 0, by positivity⟩) fun x =>
      (norm_add_le _ _).trans (add_le_add le_rfl ((hC x).trans (le_max_left _ _)))
  -- the first coordinate moves with unit speed
  have hfst : ∀ s x, (Θ s x).1 = x.1 + s := by
    intro s x
    have hg : ∀ r, HasDerivAt (fun r => (Θ r x).1 - r) 0 r := fun r => by
      have h :=
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)).hasFDerivAt.comp_hasDerivAt r
          (hΘd r x)).sub
        (hasDerivAt_id r)
      simp [W] at h
      exact h
    have := is_const_of_deriv_eq_zero (fun r => (hg r).differentiableAt)
      (fun r => (hg r).deriv) s 0
    simp only [hΘ0, sub_zero] at this
    linarith
  -- where the field is the unit time field the motion is still
  have hstill : ∀ p : (EuclideanSpace ℝ (Fin 3) × ℝ), (∀ u, W (u, p) = 0) → ∀ s u, Θ s (u, p) =
    (u + s, p) := by
    intro p hp s u
    refine congrFun (ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ)
      (fun _ => hVK.lipschitzOnWith) (t₀ := 0) (g := fun r => (u + r, p))
      (fun r => ⟨hΘd r (u, p), mem_univ _⟩)
      (fun r => ⟨?_, mem_univ _⟩) ?_) s
    · simpa [V, hp] using ((hasDerivAt_id r).const_add u).prodMk (hasDerivAt_const r p)
    simp [hΘ0]
  have hθ : ContDiff ℝ ∞ fun x : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => (Θ x.1 (0, x.2)).2 :=
    (hΘ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).snd
  have hθ' : ContDiff ℝ ∞ fun x : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => (Θ (-x.1) x).2 :=
    (hΘ.comp (contDiff_fst.neg.prodMk contDiff_id)).snd
  let ψ' : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ)),
    𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ))⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) := fun u =>
    { toFun := fun p => (Θ u (0, p)).2
      invFun := fun p => (Θ (-u) (u, p)).2
      left_inv := fun p => by
        have h : (u, (Θ u (0, p)).2) = Θ u (0, p) := Prod.ext (by simp [hfst]) rfl
        simp only [h, ← hΘadd, neg_add_cancel, hΘ0]
      right_inv := fun p => by
        have h : (0, (Θ (-u) (u, p)).2) = Θ (-u) (u, p) := Prod.ext (by simp [hfst]) rfl
        simp only [h, ← hΘadd, add_neg_cancel, hΘ0]
      contMDiff_toFun := (hθ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hθ'.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨ψ', hθ, fun p => by show (Θ 0 (0, p)).2 = p; rw [hΘ0], fun u p hp => ?_,
    ⟨closedBall 0 (max R 1 + 1), isCompact_closedBall _ _, fun u p hp => ?_⟩, fun p hp => ?_⟩
  · show (Θ u (0, p)).2 = p
    rw [hstill p fun v => by simp [W, hw0 v p hp]]
  · show (Θ u (0, p)).2 = p
    rw [hstill p fun v => by
      simp [W, χ.zero_of_le_dist (x := p.1) (not_le.1 fun h => hp h).le]]
  · show (Θ 1 (0, p)).2 = ψ 1 p
    by_cases ht : p.2 ≤ 0 ∨ 1 ≤ p.2
    · rw [hstill p fun v => by simp [W, hw0 v p ht], hfix 1 p ht]
    have hsol : ∀ r ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun r => (r, ψ r p)) (V (r, ψ r p)) (Ici r) r := by
      intro r hr
      have hη : η r = 1 := η.one_of_mem_closedBall (by
        simp only [mem_closedBall, Real.dist_eq, sub_zero, η]
        exact abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩)
      have hχ : χ (ψ r p).1 = 1 := χ.one_of_mem_closedBall
        (closedBall_subset_closedBall (le_max_left R 1) (hR (.inl ⟨ψ r p, ⟨(r, p),
          ⟨⟨hr.1, hr.2.le⟩, hp, (le_of_not_ge fun h => ht (.inl h)),
            le_of_not_ge fun h => ht (.inr h)⟩, rfl⟩, rfl⟩)))
      have h := ((hasDerivAt_id r).prodMk (hwd r p)).hasDerivWithinAt (s := Ici r)
      simpa [V, W, hη, hχ] using h
    have h := ODE_solution_unique (v := fun _ => V) (fun _ => hVK)
      (f := fun r => Θ r (0, p)) (g := fun r => (r, ψ r p))
      (hΘ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun r _ => (hΘd r (0, p)).hasDerivWithinAt)
      ((continuous_id.prodMk (hψ.continuous.comp (continuous_id.prodMk continuous_const))
        ).continuousOn) hsol (by simp [hΘ0, h0]) (right_mem_Icc.2 zero_le_one)
    simp [h]

namespace LinkCobordism

variable {n₀ n₁ m : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The levels of a cobordism lie in a compact set of `ℝ³`. -/
theorem exists_isCompact_levels (S : LinkCobordism L₀ L₁) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), IsCompact B ∧ ∀ p ∈ S.carrier, p.1 ∈ B := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨δ, hδ, ht⟩ := S.top'
  refine ⟨Prod.fst '' S.surface, S.isCompact'.image continuous_fst, fun p hp => ?_⟩
  rcases le_or_gt p.2 0 with h0 | h0
  · have := ((hb p.2 (by linarith)).1 p.1).1 hp
    exact ⟨(p.1, 0), ⟨((hb 0 hε).1 _).2 this, le_rfl, zero_le_one⟩, rfl⟩
  rcases le_or_gt 1 p.2 with h1 | h1
  · have := ((ht p.2 (by linarith)).1 p.1).1 hp
    exact ⟨(p.1, 1), ⟨((ht 1 (by linarith)).1 _).2 this, zero_le_one, le_rfl⟩, rfl⟩
  · exact ⟨p, ⟨hp, h0.le, h1.le⟩, rfl⟩

/-- Isotopic cobordisms, each with one cylinder beside it, are isotopic when the cylinder is far
away from the levels. -/
theorem IsotopicB.exists_beside {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), IsCompact B ∧ ∀ {m : ℕ}
      (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) (hS : S.AvoidsLink K)
      (hS' : S'.AvoidsLink K), Disjoint K.carrier B →
        (S.beside K hS).IsotopicB (S'.beside K hS') := by
  obtain ⟨ψ, hψ, h0, hfix, himg, hch⟩ := h
  obtain ⟨A, hA, hSA⟩ := S.exists_isCompact_levels
  obtain ⟨ψ', hψ', h0', hfix', ⟨B, hB, hout⟩, heq⟩ := exists_family_eq_on_prod ψ hψ h0 hfix hA
  refine ⟨B, hB, fun K hS hS' hK => ?_⟩
  have hK1 : ∀ p : (EuclideanSpace ℝ (Fin 3) × ℝ), p.1 ∈ K.carrier → ψ' 1 p = p := fun p hp =>
    hout 1 p (Set.disjoint_left.1 hK hp)
  have himg' : ψ' 1 '' (S.beside K hS).carrier = (S'.beside K hS').carrier := by
    show ψ' 1 '' (S.carrier ∪ _) = S'.carrier ∪ _
    rw [image_union, image_congr (fun p hp => heq p (hSA p hp)), himg]
    congr 1
    exact (image_congr fun p hp => hK1 p hp).trans (image_id' _)
  refine ⟨ψ', hψ', h0', hfix', himg', fun V φ hφ => himg' ▸
    hφ.comp_homeomorph (ψ' 1).toHomeomorph (ψ' 1).contMDiff.contDiff fun q hq => ?_⟩
  show 0 < wedge (besideCoframe S' K (ψ' 1 (φ q))) (fderiv ℝ (ψ' 1) (φ q) _)
    (fderiv ℝ (ψ' 1) (φ q) _)
  rcases hφ.mapsTo hq with hp | hp
  · -- near the first cobordism the cut motion is the given one
    obtain ⟨W, ξ, hξ, hξ', r, hr, hrq⟩ := exists_chart_beside_left hS hp
    obtain ⟨a, b, c, d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq hξ' hq hr hrq.symm
    have hpos := (hch W ξ hξ).wedge_pos hr
    have hev : (ψ 1 ∘ ξ) =ᶠ[𝓝 r] (ψ' 1 ∘ ξ) := by
      filter_upwards [hξ.isOpen.mem_nhds hr] with x hx
      exact (heq _ (hSA _ (hξ.mapsTo hx))).symm
    rw [hev.fderiv_eq, fderiv_comp r ((ψ' 1).contMDiff.contDiff.differentiable (by simp) _)
      (hξ.differentiableAt hr), hev.eq_of_nhds] at hpos
    have hn : (ψ' 1 (φ q)).1 ∉ K.carrier := hS' _ (himg ▸ ⟨φ q, hp, (heq _ (hSA _ hp)).symm⟩)
    rw [besideCoframe_of_notMem hn, h1, h2, ← hrq]
    simp only [wedge, ContinuousLinearMap.comp_apply, Function.comp_apply, map_add, map_smul,
      smul_eq_mul] at hpos ⊢
    nlinarith [mul_pos hdet hpos]
  · -- near the cylinder the cut motion is still
    have hev : (ψ' 1 : (EuclideanSpace ℝ (Fin 3) × ℝ) → (EuclideanSpace ℝ (Fin 3) × ℝ)) =ᶠ[𝓝 (φ q)]
      id := by
      filter_upwards [(hB.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
        (Set.disjoint_left.1 hK hp)] with x hx
      exact hout 1 x hx
    rw [hev.fderiv_eq, fderiv_id, hK1 _ hp, besideCoframe_of_mem hp, ← besideCoframe_of_mem
      (S := S) hp]
    exact hφ.wedge_pos hq

end LinkCobordism

end Knot

end
