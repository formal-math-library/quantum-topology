/-
The cylinder without round tubes in place of slits.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Crosswise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.RoundPlane
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Slice

/-!
# Round tubes

Without the circle the join of a cylinder is the cylinder without two slits.  The slits are widened
to discs, so that the join is the cylinder without two round tubes.

## Main results

* `FurtherProofs.InstantonKnot.Join.IsTubePair.exists_widened`: the slits of two tubes.
* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.exists_round`: the join of the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Function
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

section Tubes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S X : Type} [TopologicalSpace S] [ChartedSpace H' S] [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X]

/-- The complement of two tubes is the complement of the slits. -/
theorem IsTubePair.exists_widened [CompactSpace S] [T2Space X] {Φ : (S ⊕ S) × ℂ → X}
    (hΦ : IsTubePair I J Φ) : ∃ e : OpenPartialHomeomorph X X,
      e.source = (Φ '' {p | ‖p.2‖ ≤ 1})ᶜ ∧ e.target = (slits Φ)ᶜ ∧ ContMDiffOn I I ∞ e e.source ∧
      ContMDiffOn I I ∞ e.symm e.target ∧
      (∀ (o : Manifold.Orientation I X), ∀ x ∈ e.source, o.PreservesAt o e x) ∧
      (∀ p w, 1 < ‖w‖ → ‖w‖ < Real.exp (2 * Real.pi) → e (Φ (p, w)) = Φ (p, fold w)) ∧
      (∀ p w, 1 < ‖w‖ → ∃ w', e (Φ (p, w)) = Φ (p, w')) ∧
      ∀ x ∉ Φ '' {p | ‖p.2‖ < far}, e x = x := by
  obtain ⟨g, hg, hg', hgs, hgs', hg1, hg2⟩ := exists_roundPlane
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  have hs {w : ℂ} (hw : 1 < ‖w‖) : w ∈ g.target := hg' ▸ hw
  have hsymm {w : ℂ} (hw : far ≤ ‖w‖) : g.symm w = w := by
    refine (congrArg g.symm (hg2 w hw)).symm.trans (g.left_inv (hg ▸ fun h => ?_))
    rw [← Complex.abs_im_eq_norm.2 h.1] at hw
    exact (hfar.trans_le hw).not_ge h.2
  let f : X → X := extend Φ (fun p => Φ (p.1, g.symm p.2)) id
  have hf (p : (S ⊕ S) × ℂ) : f (Φ p) = Φ (p.1, g.symm p.2) :=
    hΦ.isOpenEmbedding.injective.extend_apply _ _ p
  have hf0 {x : X} (hx : x ∉ range Φ) : f x = x := extend_apply' _ _ _ hx
  have hf' {x : X} (hx : x ∉ Φ '' {p | ‖p.2‖ < far}) : f x = x := by
    by_cases h : x ∈ range Φ
    · obtain ⟨p, rfl⟩ := h
      rw [hf, hsymm (not_lt.1 fun h => hx ⟨p, h, rfl⟩)]
    · exact hf0 h
  have hK (a : ℝ) : IsClosed (Φ '' {p | ‖p.2‖ ≤ a}) := by
    have h : {p : (S ⊕ S) × ℂ | ‖p.2‖ ≤ a} = univ ×ˢ Metric.closedBall 0 a := by
      ext p
      simp
    rw [h]
    exact ((isCompact_univ.prod (isCompact_closedBall 0 a)).image
      hΦ.isOpenEmbedding.continuous).isClosed
  have hi := hΦ.isOpenEmbedding.injective
  have hcases {x : X} (hx : x ∈ (Φ '' {p | ‖p.2‖ ≤ 1})ᶜ) :
      (∃ p, 1 < ‖p.2‖ ∧ Φ p = x) ∨ x ∉ range Φ := by
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨p, rfl⟩ := not_not.1 h
    exact ⟨p, not_le.1 fun h => hx ⟨p, h, rfl⟩, rfl⟩
  have hinj : InjOn f (Φ '' {p | ‖p.2‖ ≤ 1})ᶜ := fun x hx y hy h => by
    rcases hcases hx with ⟨p, hp, rfl⟩ | hx <;> rcases hcases hy with ⟨q, hq, rfl⟩ | hy
    · rw [hf, hf] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi h)
      exact congrArg Φ (Prod.ext h1 (g.symm.injOn (hs hp) (hs hq) h2))
    · rw [hf, hf0 hy] at h
      exact absurd ⟨_, h⟩ hy
    · rw [hf, hf0 hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [hf0 hx, hf0 hy] at h
  have hid {x : X} (hx : x ∉ Φ '' {p | ‖p.2‖ ≤ far}) : id =ᶠ[𝓝 x] f := by
    filter_upwards [(hK far).isOpen_compl.mem_nhds hx] with y hy
    exact (hf' fun ⟨p, hp, h⟩ => hy ⟨p, le_of_lt (show ‖p.2‖ < far from hp), h⟩).symm
  have hloc : ∀ x ∈ (Φ '' {p | ‖p.2‖ ≤ 1})ᶜ, IsLocalDiffeomorphAt I I ∞ f x := fun x hx => by
    rcases hcases hx with ⟨⟨p, w⟩, hp, rfl⟩ | hx
    · have h1 (s : S) : IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℂ)) (J.prod 𝓘(ℝ, ℂ)) ∞
          (Prod.map id g.symm : S × ℂ → S × ℂ) (s, w) :=
        ((Diffeomorph.refl J S ∞).isLocalDiffeomorph s).prodMap
          (isLocalDiffeomorphAt_of_symm_contMDiffOn g.symm hgs'.contMDiffOn hgs.contMDiffOn (hs hp))
      rcases p with s | s
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq
          (j := fun q : S × ℂ => Φ (.inl q.1, q.2)) (hΦ.isLocalDiffeomorph_inl (s, w))
          ((h1 s).comp (g := fun q : S × ℂ => Φ (.inl q.1, q.2)) _ _ (hΦ.isLocalDiffeomorph_inl _))
          (Eventually.of_forall fun q => hf (.inl q.1, q.2))
      · exact isLocalDiffeomorphAt_of_eventually_comp_eq
          (j := fun q : S × ℂ => Φ (.inr q.1, q.2)) (hΦ.isLocalDiffeomorph_inr (s, w))
          ((h1 s).comp (g := fun q : S × ℂ => Φ (.inr q.1, q.2)) _ _ (hΦ.isLocalDiffeomorph_inr _))
          (Eventually.of_forall fun q => hf (.inr q.1, q.2))
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl I X ∞).isLocalDiffeomorph x)
        (hid fun h => hx (image_subset_range _ _ h))
  have himg : f '' (Φ '' {p | ‖p.2‖ ≤ 1})ᶜ = (slits Φ)ᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases hcases hx with ⟨p, hp, rfl⟩ | hx
      · rintro ⟨q, hq, h⟩
        rw [hf] at h
        obtain rfl := hi h
        exact (hg ▸ g.map_target (hs hp) :) hq
      · rw [hf0 hx]
        exact fun h => hx (image_subset_range _ _ h)
    · by_cases h : y ∈ range Φ
      · obtain ⟨⟨p, z⟩, rfl⟩ := h
        have hz : z ∈ g.source := hg ▸ fun h => hy ⟨(p, z), h, rfl⟩
        refine ⟨Φ (p, g z), ?_, ?_⟩
        · rintro ⟨q, hq, h⟩
          obtain rfl := hi h
          have h1 : 1 < ‖g z‖ := (hg' ▸ g.map_source hz :)
          exact h1.not_ge hq
        · rw [hf, g.left_inv hz]
      · exact ⟨y, fun h' => h (image_subset_range _ _ h'), hf0 h⟩
  rcases isEmpty_or_nonempty X with h | h
  · refine ⟨.refl X, ?_, ?_, contMDiffOn_id, contMDiffOn_id, fun o x => isEmptyElim x,
      fun p w => isEmptyElim (Φ (p, w)), fun p w => isEmptyElim (Φ (p, w)),
      fun x => isEmptyElim x⟩ <;>
    · ext x
      exact isEmptyElim x
  obtain ⟨e, he, he', hef, hes, hes'⟩ :=
    exists_openPartialHomeomorph_of_injOn (hK 1).isOpen_compl hinj hloc
  refine ⟨e, he, he'.trans himg, hes, hes', fun o x hx => ?_, fun p w hw hw' => ?_,
    fun p w _ => ⟨_, (congrFun hef _).trans (hf (p, w))⟩,
    fun x hx => (congrFun hef x).trans (hf' hx)⟩
  · have h0 {x : X} (hx : x ∉ Φ '' {p | ‖p.2‖ ≤ far}) : o.PreservesAt o e x :=
      (Orientation.preservesAt_id o x).congr_of_eventuallyEq (hef ▸ hid hx)
    rcases hcases (he ▸ hx) with ⟨⟨p, w⟩, hp, rfl⟩ | hx
    · -- a half line leads to the points which are not moved
      have h1 : IsPreconnected ((fun c : ℝ => Φ (p, c * w)) '' Ici 1) :=
        isPreconnected_Ici.image _ (hΦ.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn
      have h2 {c : ℝ} (hc : 0 ≤ c) : ‖(c * w : ℂ)‖ = c * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
      refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) h1
        ?_ ⟨far, hfar.le, rfl⟩ (h0 ?_) ⟨1, self_mem_Ici, by simp⟩
      · rintro _ ⟨c, hc, rfl⟩
        refine hef ▸ hloc _ ?_
        rintro ⟨q, hq, h⟩
        obtain rfl := hi h
        rw [mem_ofPred_eq, h2 (zero_le_one.trans hc)] at hq
        exact (one_lt_mul_of_le_of_lt hc hp).not_ge hq
      · rintro ⟨q, hq, h⟩
        obtain rfl := hi h
        rw [mem_ofPred_eq, h2 (zero_le_one.trans hfar.le)] at hq
        exact (lt_mul_of_one_lt_right (zero_lt_one.trans hfar) hp).not_ge hq
    · exact h0 fun h => hx (image_subset_range _ _ h)
  · have h1 : fold w ∈ g.source := hg ▸ fun h =>
      hw.ne' ((fold_mem_slit_iff (norm_pos_iff.1 (zero_lt_one.trans hw))).1 h)
    rw [hef, hf, ← g.left_inv h1, hg1 w hw hw']

end Tubes

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}

/-- Without the circle the join is the cylinder without two round tubes. -/
theorem IsCylinderJoin.exists_round [CompactSpace S] [T2Space Y] (hΨ : IsCrossing oS o o' u v Ψ)
    (h : IsCylinderJoin o oZ u i r t) : ∃ j : OpenPartialHomeomorph (ℝ × Y) Z,
      j.source = (collarTube u '' {p | ‖p.2‖ ≤ 1})ᶜ ∧ j.target = i.target ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ j j.source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ j.symm j.target ∧
      (∀ q ∈ j.source, (realLine.prod o).PreservesAt oZ j q) ∧
      (∀ s w, 1 < ‖w‖ → ‖w‖ < Real.exp (2 * Real.pi) →
        j (collarTube u (.inl s, w)) = r (s, w) ∧ j (collarTube u (.inr s, w)) = r (s, -w⁻¹)) ∧
      (∀ q, far ≤ |q.1| → j q = i q) ∧
      ∀ q ∈ j.source, ∃ q' ∈ i.source, j q = i q' ∧
        (q'.2 = q.2 ∨ ∃ p x x', q.2 = u (p, x) ∧ q'.2 = u (p, x')) := by
  have hΦ := isTubePair_collarTube hΨ.isReglued.isOpenEmbedding_source hΨ.source_inl hΨ.source_inr
  obtain ⟨e, he, he', hes, hes', heo, he1, he2, he3⟩ := hΦ.exists_widened
  have hs : (e.trans i).source = e.source := by
    rw [OpenPartialHomeomorph.trans_source, h.source_left, ← he', inter_eq_left]
    exact fun q hq => e.map_source hq
  have hi {q : ℝ × Y} (hq : q ∈ e.source) : e q ∈ i.source := by
    rw [h.source_left, ← he']
    exact e.map_source hq
  have hi' {z : Z} (hz : z ∈ i.target) : i.symm z ∈ e.target := by
    rw [he', ← h.source_left]
    exact i.map_target hz
  have ht : (e.trans i).target = i.target := by
    rw [OpenPartialHomeomorph.trans_target, inter_eq_left]
    exact fun z => hi'
  refine ⟨e.trans i, hs.trans he, ht, ?_, ?_, fun q hq => ?_, fun s w hw hw' => ⟨?_, ?_⟩,
    fun q hq => congrArg i (he3 q ?_), fun q hq => ⟨e q, hi (hs ▸ hq), rfl, ?_⟩⟩
  · rw [hs]
    exact h.contMDiffOn_left.comp hes fun q => hi
  · rw [ht]
    exact hes'.comp h.contMDiffOn_symm_left fun z => hi'
  · rw [hs] at hq
    have h1 := (h.contMDiffOn_left.contMDiffAt (i.open_source.mem_nhds (hi hq))).mdifferentiableAt
      (by simp)
    have h2 := (hes.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
    exact (h.preservesAt_left _ (hi hq)).comp (heo _ q hq) h1 h2
  · rw [h.apply_eq_inl s w hw, ← he1 _ _ hw hw']
    rfl
  · have h1 : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hw)
    rw [h.apply_eq_inr s (-w⁻¹) (neg_ne_zero.2 (inv_ne_zero h1)) (by
      rw [norm_neg, norm_inv]
      exact inv_lt_one_of_one_lt₀ hw), fold_neg_inv, ← he1 _ _ hw hw']
    rfl
  · rintro ⟨p, hp, rfl⟩
    exact (hq.trans (Complex.abs_im_le_norm p.2)).not_gt hp
  · by_cases hq' : q ∈ range (collarTube u)
    · obtain ⟨⟨p, w⟩, rfl⟩ := hq'
      obtain ⟨w', hw'⟩ := he2 p w (not_le.1 fun hw => (he ▸ hs ▸ hq :) ⟨_, hw, rfl⟩)
      exact Or.inr ⟨p, w.re, w'.re, rfl, congrArg Prod.snd hw'⟩
    · exact Or.inl (congrArg Prod.snd (he3 q fun h => hq' (image_subset_range _ _ h)))

end FurtherProofs.InstantonKnot.Join
