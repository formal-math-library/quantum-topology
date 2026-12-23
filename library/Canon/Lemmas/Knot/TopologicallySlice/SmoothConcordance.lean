/-
Smooth concordances are locally flat.
-/
import Canon.Lemmas.Knot.ConcordanceSlice
import Canon.Lemmas.Knot.StackedConcordance
import Canon.Lemmas.TopManifold.SmoothLink

/-!
# Smoothly concordant knots are topologically concordant

A smooth concordance of knots of the 3-sphere is a locally flat annulus in `S³ × [0, 1]`.

Route: between the ends the adapted charts of the radial model of the annulus are used
(`Knot.Capping.exists_chart_interior`), and at its two ends, where it is a product, the product of a
flat chart of the knot with the interval.

## Main results

* `Knot.Concordant.topologicallyConcordant`: smoothly concordant knots are topologically
  concordant.
-/

open Set Metric Topology Function TopManifold FarTopology.CG
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace Knot

namespace ConcordanceDisc

/-- At each of its ends the interval has a chart into `[0, ∞)` that sends only the end to `0`. -/
theorem exists_endChart {s : I} (hs : s = 0 ∨ s = 1) :
    ∃ φ : OpenPartialHomeomorph I ℝ≥0, s ∈ φ.source ∧
      ∀ t ∈ φ.source, (t = 0 ∨ t = 1) ↔ φ t = 0 := by
  let φ : OpenPartialHomeomorph I ℝ≥0 :=
    { toFun := fun t => ⟨t, t.2.1⟩
      invFun := fun r => ⟨min r 1, le_min r.2 zero_le_one, min_le_right _ _⟩
      source := {t | (t : ℝ) < 1}
      target := {r | (r : ℝ) < 1}
      map_source' := fun _ ht => ht
      map_target' := fun r hr => show min (r : ℝ) 1 < 1 from (min_le_left _ _).trans_lt hr
      left_inv' := fun t ht => Subtype.ext (min_eq_left (le_of_lt ht))
      right_inv' := fun r hr => NNReal.eq (min_eq_left (le_of_lt hr))
      open_source := isOpen_lt continuous_subtype_val continuous_const
      open_target := isOpen_lt NNReal.continuous_coe continuous_const
      continuousOn_toFun := (continuous_subtype_val.subtype_mk _).continuousOn
      continuousOn_invFun := Continuous.continuousOn (by fun_prop) }
  have hφ : ∀ t : I, (t : ℝ) < 1 → ((t = 0 ∨ t = 1) ↔ φ t = 0) := fun t ht =>
    ⟨fun h => NNReal.eq (show (t : ℝ) = 0 from
        congrArg Subtype.val (h.resolve_right fun h1 => by simp [h1] at ht)),
      fun h => Or.inl (Subtype.ext (congrArg NNReal.toReal h))⟩
  rcases hs with rfl | rfl
  · exact ⟨φ, by simp [φ], hφ⟩
  · refine ⟨unitInterval.symmHomeomorph.transOpenPartialHomeomorph φ, ?_, fun t ht => ?_⟩
    · simp [φ]
    · refine Iff.trans ?_ (hφ (unitInterval.symm t) ht)
      rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

/-- At an end of the cylinder over the sphere, a set that is there a product over a locally flat
knot has a chart into `[0, ∞) × ℝ³` that carries it onto the half-plane over the axis and the end
onto the face. -/
theorem exists_splitChart_end {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : HasFlatChartAt 3 1 A x) {s : I}
    (hs : s = 0 ∨ s = 1) {E W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I)}
    (hW : W ∈ 𝓝 (x, s))
    (hE : ∀ q ∈ W, q ∈ E ↔ q.1 ∈ A) :
    ∃ Φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I)
        (ℝ≥0 × (Fin 3 → ℝ)), (x, s) ∈ Φ.source ∧
      (∀ q ∈ Φ.source, q ∈ E ↔ OnAxis (Φ q).2) ∧
        ∀ q ∈ Φ.source,
          q ∈ {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I | q.2 = 0 ∨ q.2 = 1} ↔
            (Φ q).1 = 0 := by
  obtain ⟨Φ₀, hx₀, hΦ₀⟩ := hx
  obtain ⟨φ, hsφ, hφ⟩ := exists_endChart hs
  obtain ⟨O, hOW, hO, hxO⟩ := _root_.mem_nhds_iff.1 hW
  let m : EuclideanSpace ℝ (Fin 3) × ℝ≥0 ≃ₜ ℝ≥0 × (Fin 3 → ℝ) :=
    (Homeomorph.prodComm _ _).trans
      ((Homeomorph.refl _).prodCongr (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph)
  refine ⟨((Φ₀.prod φ).transHomeomorph m).restrOpen O hO, ⟨⟨hx₀, hsφ⟩, hxO⟩, fun q hq => ?_,
    fun q hq => hφ _ hq.1.2⟩
  rw [hE q (hOW hq.2), mem_iff_of_image_source_inter_eq Φ₀ hΦ₀ hq.1.1]
  refine ⟨fun h => ⟨h 1 le_rfl, h 2 (by decide)⟩, fun h i hi => ?_⟩
  fin_cases i <;> simp at hi <;> first | exact h.1 | exact h.2

/-- The open cylinder over the sphere as the open shell between the spheres of radii `1 / 2` and
`1`. -/
theorem exists_shellChart :
    ∃ e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I)
        (EuclideanSpace ℝ (Fin 4)),
    e.source = (fun q => (q.2 : ℝ)) ⁻¹' Ioo 0 1 ∧
      ∀ q, e q = (1 - (q.2 : ℝ) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4)) := by
  have v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hn : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I,
      ‖(1 - (q.2 : ℝ) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 - (q.2 : ℝ) / 2 := fun q => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [q.2.2.2])]
  have hne : ∀ x : EuclideanSpace ℝ (Fin 4), 1 / 2 < ‖x‖ → x ≠ 0 := fun x hx h => by
    rw [h, norm_zero] at hx
    norm_num at hx
  let w : EuclideanSpace ℝ (Fin 4) → I := fun x => projIcc 0 1 zero_le_one (2 * (1 - ‖x‖))
  have hw : ∀ x, ‖x‖ ∈ Ioo (1 / 2 : ℝ) 1 → (w x : ℝ) = 2 * (1 - ‖x‖) := fun x hx =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hwc : Continuous w := continuous_projIcc.comp (by fun_prop)
  refine ⟨{ toFun := fun q => (1 - (q.2 : ℝ) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4))
            invFun := fun x => (Manifold.SphereCone.radial v x, w x)
            source := (fun q => (q.2 : ℝ)) ⁻¹' Ioo 0 1
            target := norm ⁻¹' Ioo (1 / 2) 1
            map_source' := fun q hq => by
              rw [mem_preimage, hn]
              exact ⟨by linarith [hq.2], by linarith [hq.1]⟩
            map_target' := fun x hx => by
              rw [mem_preimage, hw x hx]
              exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
            left_inv' := fun q hq => by
              refine Prod.ext (Manifold.SphereCone.radial_smul v (by linarith [hq.2]) _)
                (Subtype.ext ?_)
              rw [hw _ (by rw [hn]; exact ⟨by linarith [hq.2], by linarith [hq.1]⟩), hn]
              ring
            right_inv' := fun x hx => by
              rw [hw x hx, Manifold.SphereCone.coe_radial v (hne x hx.1),
                show 1 - 2 * (1 - ‖x‖) / 2 = ‖x‖ by ring,
                smul_inv_smul₀ (norm_ne_zero_iff.2 (hne x hx.1))]
            open_source := isOpen_Ioo.preimage (by fun_prop)
            open_target := isOpen_Ioo.preimage continuous_norm
            continuousOn_toFun := Continuous.continuousOn (by fun_prop)
            continuousOn_invFun := ((Manifold.SphereCone.continuousOn_radial v).mono
              fun x hx => hne x hx.1).prodMk hwc.continuousOn }, rfl, fun q => rfl⟩

section Smooth

open Capping

variable {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ}

/-- A smooth concordance is flat between its ends. -/
theorem hasFlatChartAt_of_isConcordance (h : IsConcordance K J F)
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I)}
    (hE : ∀ q, q ∈ E ↔ ∃ (t : ℝ) (u : I), F (t, u) = (q.1, (q.2 : ℝ)))
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I} {t u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hq : F (t, u) = (q.1, (q.2 : ℝ))) : HasFlatChartAt 4 2 E q := by
  obtain ⟨e, hes, he⟩ := exists_shellChart
  obtain ⟨φ, hqφ, -, -, hball, hcap⟩ := exists_chart_interior h (p₀ := (t, u)) hu0 (by
    show u < 2
    linarith)
  have hshell : ∀ {t u : ℝ} {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I},
      F (t, u) = (q.1, (q.2 : ℝ)) → shell F (t, u) = e q := by
    intro t u q hq
    rw [he, shell, hq]
  obtain ⟨hh0, hh1⟩ := h.2.2.2.2.1 t u hu0 hu1
  rw [hq] at hh0 hh1
  refine ⟨e.trans φ, ⟨(hes ▸ ⟨hh0, hh1⟩ : q ∈ e.source), show e q ∈ φ.source from hshell hq ▸ hqφ⟩,
    image_source_inter_eq_of_mem_iff _ _ _ fun p hp => ?_⟩
  have hp' : 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 := by
    have : p ∈ e.source := hp.1
    rwa [hes] at this
  have hnorm : ‖e p‖ = 1 - (p.2 : ℝ) / 2 := by
    rw [he, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
  have hpφ : e p ∈ φ.source := hp.2
  have hpos : 0 ≤ φ (e p) 0 := (mem_iff_of_image_source_inter_eq φ hball hpφ).1
    (mem_closedBall_zero_iff.2 (by linarith))
  have key : p ∈ E ↔ e p ∈ cap F := by
    rw [hE]
    constructor
    · rintro ⟨t, u, htu⟩
      exact ⟨(t, u), ⟨trivial, u.2.1, u.2.2.trans one_le_two⟩, hshell htu⟩
    · rintro ⟨⟨t, u⟩, ⟨-, hu⟩, htu⟩
      have hheight : (F (t, u)).2 = p.2 := by
        have := congrArg norm htu
        rw [norm_shell_of_mem h t hu.1 hu.2, hnorm] at this
        linarith
      have hu1 : u < 1 := by
        by_contra hu1
        rcases apply_cases h t hu.1 with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1⟩
        · linarith
        · exact hu1 h1
        · rw [h1] at hheight
          linarith [hp'.2, show u = (p.2 : ℝ) from hheight]
      refine ⟨t, ⟨u, hu.1, hu1.le⟩, Prod.ext (Subtype.ext ?_) hheight⟩
      rw [shell, hheight, he] at htu
      exact smul_right_injective _ (by linarith : 1 - (p.2 : ℝ) / 2 ≠ 0) htu
  rw [key, mem_iff_of_image_source_inter_eq φ hcap hpφ]
  exact (and_iff_right hpos).trans (mem_coordPlane_four_two).symm

end Smooth

end ConcordanceDisc

open ConcordanceDisc Capping in
/-- **Smoothly concordant knots are topologically concordant.** -/
theorem Concordant.topologicallyConcordant
    {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : Concordant K J)
    {k j : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hk : ∀ i t, k (i, Circle.exp t) = K i t) (hj : ∀ i t, j (i, Circle.exp t) = J i t) :
    TopologicallyConcordant k j := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨hs, hp, ⟨ε₀, hε₀, hb⟩, ⟨ε₁, hε₁, ht⟩, hmid, hi, -⟩ := id hF
  have hD := Annulus.isClosedEmbedding_descent (Annulus.contMDiff_descent hs hp).continuous
    (Annulus.descent_injective hi) (fun t u hu => by rw [hb t u (by linarith)])
    (fun t u hu => by rw [ht t u (by linarith)])
  have hheight : ∀ (t : ℝ) (u : I), (F (t, u)).2 ∈ Icc (0 : ℝ) 1 ∧
      ((F (t, u)).2 = 0 → u = 0) ∧ ((F (t, u)).2 = 1 → u = 1) := by
    intro t u
    rcases apply_cases hF t u.2.1 with ⟨h0, h1⟩ | ⟨-, -, h0, h1⟩ | ⟨h0, h1⟩
    · rw [h1]
      exact ⟨by simp, fun _ => Subtype.ext h0, fun h => absurd h zero_ne_one⟩
    · exact ⟨⟨h0.le, h1.le⟩, fun h => absurd h h0.ne', fun h => absurd h h1.ne⟩
    · obtain rfl : u = 1 := Subtype.ext (le_antisymm u.2.2 h0)
      rw [h1]
      exact ⟨by simp, fun h => absurd h one_ne_zero, fun _ => rfl⟩
  let c : Fin 1 × Circle × I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I := fun p =>
    ((Annulus.descent F (p.2.1, p.2.2)).1,
      projIcc 0 1 zero_le_one (Annulus.descent F (p.2.1, p.2.2)).2)
  have hc : ∀ i t (u : I), F (t, u) = ((c (i, Circle.exp t, u)).1,
      ((c (i, Circle.exp t, u)).2 : ℝ)) := fun i t u => by
    simp only [c, Annulus.descent_exp hp]
    rw [projIcc_of_mem zero_le_one (hheight t u).1]
  have hcont : Continuous c := by
    have hd := hD.continuous
    exact (continuous_fst.comp (hd.comp (by fun_prop))).prodMk
      (continuous_projIcc.comp (continuous_snd.comp (hd.comp (by fun_prop))))
  have hinj : Injective c := by
    rintro ⟨i, z, u⟩ ⟨i', z', u'⟩ h
    obtain rfl : i' = i := Subsingleton.elim _ _
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z'
    have h' : F (t, u) = F (t', u') := by rw [hc i', hc i' t', h]
    have := Annulus.descent_injective hi (a₁ := (Circle.exp t, (u : ℝ)))
      (a₂ := (Circle.exp t', (u' : ℝ))) (by rw [Annulus.descent_exp hp, Annulus.descent_exp hp, h'])
    exact Prod.ext rfl (Prod.ext (congrArg Prod.fst this :)
      (Subtype.ext (congrArg Prod.snd this :)))
  have hE : ∀ q, q ∈ range c ↔ ∃ (t : ℝ) (u : I), F (t, u) = (q.1, (q.2 : ℝ)) := by
    intro q
    constructor
    · rintro ⟨⟨i, z, u⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨t, u, hc i t u⟩
    · rintro ⟨t, u, h⟩
      rw [hc 0] at h
      exact ⟨(0, Circle.exp t, u), Prod.ext (congrArg Prod.fst h :)
        (Subtype.ext (congrArg Prod.snd h :))⟩
  -- the two ends
  have hend : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (s : I)
      (P : Set ℝ), (s = 0 ∨ s = 1) → P ∈ 𝓝 (s : ℝ) → (∀ t, ∀ u ∈ P, F (t, u) = (L 0 t, u)) →
      ∀ t, ∃ Φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I)
        (ℝ≥0 × (Fin 3 → ℝ)), (L 0 t, s) ∈ Φ.source ∧
          (∀ q ∈ Φ.source, q ∈ range c ↔ OnAxis (Φ q).2) ∧
          ∀ q ∈ Φ.source, q ∈ {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × I |
            q.2 = 0 ∨ q.2 = 1} ↔ (Φ q).1 = 0 := by
    intro L s P hs' hP hL t
    have hflat : HasFlatChartAt 3 1 (range (L.toCircle 0)) (L 0 t) := by
      rw [← L.toCircle_exp]
      exact hasFlatChartAt_of_isSmoothEmbedding (L.isSmoothEmbedding_toCircle 0) _
        ⟨univ, isOpen_univ, mem_univ _, rfl⟩
    obtain ⟨W, hW, hWF⟩ := exists_nhds_of_isInducing_descent hp hD.isInducing (t, (s : ℝ))
      (V := Prod.snd ⁻¹' P) (continuous_snd.continuousAt.preimage_mem_nhds hP)
    rw [hL t s (mem_of_mem_nhds hP)] at hW
    refine exists_splitChart_end hflat hs'
      (W := (fun q => (q.1, (q.2 : ℝ))) ⁻¹' W ∩ (fun q => (q.2 : ℝ)) ⁻¹' P)
      (Filter.inter_mem (ContinuousAt.preimage_mem_nhds (by fun_prop) hW)
        (ContinuousAt.preimage_mem_nhds (by fun_prop) hP)) fun q hq => ?_
    rw [hE]
    constructor
    · rintro ⟨t', u, h⟩
      obtain ⟨⟨a, b⟩, hb', hab⟩ := hWF (t', u) (by rw [h]; exact hq.1)
      rw [hL a b hb', h] at hab
      exact ⟨Circle.exp a, (L.toCircle_exp _ _).trans (congrArg Prod.fst hab :)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      exact ⟨a, q.2, by rw [hL a _ hq.2, ← hz, L.toCircle_exp]⟩
  have h0 : ∀ t, F (t, 0) = (K 0 t, 0) := fun t => hb t 0 hε₀
  have h1 : ∀ t, F (t, 1) = (J 0 t, 1) := fun t => ht t 1 (by linarith)
  refine ⟨c, fun i z => ?_, fun i z => ?_, ?_, StackedConcordance.isLocallyFlatEmbedding_of_charts
    (hcont.isClosedEmbedding hinj).isEmbedding ?_ ?_⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have := (hc 0 t 0).symm.trans (h0 t)
    exact Prod.ext ((congrArg Prod.fst this).trans (hk 0 t).symm)
      (Subtype.ext (congrArg Prod.snd this :))
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have := (hc 0 t 1).symm.trans (h1 t)
    exact Prod.ext ((congrArg Prod.fst this).trans (hj 0 t).symm)
      (Subtype.ext (congrArg Prod.snd this :))
  · rintro ⟨i, z, u⟩ h
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hcu := congrArg Prod.snd (hc i t u)
    rcases h with h | h
    · exact Or.inl ((hheight t u).2.1 (hcu.trans (congrArg Subtype.val h)))
    · exact Or.inr ((hheight t u).2.2 (hcu.trans (congrArg Subtype.val h)))
  · rintro q hq hqB
    obtain ⟨t, u, h⟩ := (hE q).1 hq
    have hu : u ≠ 0 ∧ u ≠ 1 := by
      constructor <;> rintro rfl <;> refine hqB ?_
      · exact Or.inl (Subtype.ext (congrArg Prod.snd (h.symm.trans (h0 t)) :))
      · exact Or.inr (Subtype.ext (congrArg Prod.snd (h.symm.trans (h1 t)) :))
    exact hasFlatChartAt_of_isConcordance hF hE (unitInterval.pos_iff_ne_zero.2 hu.1)
      (unitInterval.lt_one_iff_ne_one.2 hu.2) h
  · rintro q hq hqB
    obtain ⟨t, u, h⟩ := (hE q).1 hq
    rcases hqB with hq0 | hq1
    · obtain rfl : u = 0 := (hheight t u).2.1 (by rw [h, hq0]; rfl)
      have hq' : q = (K 0 t, 0) := Prod.ext (congrArg Prod.fst (h.symm.trans (h0 t)) :) hq0
      rw [hq']
      exact hend K 0 (Iio ε₀) (Or.inl rfl) (Iio_mem_nhds hε₀) (fun t u hu => hb t u hu) t
    · obtain rfl : u = 1 := (hheight t u).2.2 (by rw [h, hq1]; rfl)
      have hq' : q = (J 0 t, 1) := Prod.ext (congrArg Prod.fst (h.symm.trans (h1 t)) :) hq1
      rw [hq']
      exact hend J 1 (Ioi (1 - ε₁)) (Or.inr rfl) (Ioi_mem_nhds (by simpa using hε₁))
        (fun t u hu => ht t u hu) t

end Knot
