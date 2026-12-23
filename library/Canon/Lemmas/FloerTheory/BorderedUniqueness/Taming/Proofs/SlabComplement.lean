/-
The complement of an open slab in a compact three-manifold.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.OffSlab
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.Corner
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The complement of an open slab

An open copy `E` of the closed disc times the line in a compact three-manifold, less the part
between the heights `-1` and `1`: a manifold whose boundary gains the two faces, a retract of the
manifold when the faces are joined off the slab, and two circle maps on the faces extend with a
given one on the boundary as soon as they agree with it on the rims.

## Main results

* `FloerTheory.BorderedUniqueness.exists_slab_retraction`
* `FloerTheory.BorderedUniqueness.isTopologicalManifold_compl_slab`
* `FloerTheory.BorderedUniqueness.exists_circleMap_faces`
-/

open Set Metric Topology Function Filter TopManifold
open scoped unitInterval

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {X : Type} [TopologicalSpace X] [T2Space X] {E : closedBall (0 : ℂ) 1 × ℝ → X}

/-- The centre of the disc. -/
private abbrev centre : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩

/-- **The retraction off a slab** whose faces are joined in a set off the slab. -/
theorem exists_slab_retraction (hE : IsOpenEmbedding E) {P : Set X}
    (hP : Disjoint P (E '' (univ ×ˢ Ioo (-1 : ℝ) 1)))
    (hface : ∀ z (s : ℝ), |s| = 1 → E (z, s) ∈ P)
    (γ : Path (E (⟨0, mem_closedBall_self zero_le_one⟩, -1))
      (E (⟨0, mem_closedBall_self zero_le_one⟩, 1)))
    (hγ : ∀ t, γ t ∈ P) :
    ∃ r : C(X, X), (∀ x, r x ∉ E '' (univ ×ˢ Ioo (-1 : ℝ) 1)) ∧
      (∀ x ∉ E '' (univ ×ˢ Ioo (-1 : ℝ) 1), r x = x) ∧
      (∀ x ∈ E '' (univ ×ˢ Ioo (-1 : ℝ) 1), r x ∈ P) ∧
      ∃ y, ∀ z, r (E (z, 0)) = y := by
  set T := E '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  let c : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X := fun w => E (w.1, w.2)
  have hc : IsClosedEmbedding c :=
    (hE.continuous.comp (by fun_prop)).isClosedEmbedding fun a b h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hE.injective h)
      exact Prod.ext h1 (Subtype.ext h2)
  have hcT : c '' {w | |(w.2 : ℝ)| < 1} = T := Subset.antisymm
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, ⟨mem_univ _, abs_lt.1
      (show |(w.2 : ℝ)| < 1 from hw)⟩, rfl⟩)
    (by rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩; exact ⟨(z, ⟨t, Ioo_subset_Icc_self ht⟩), abs_lt.2 ht, rfl⟩)
  have hopen : IsOpen (c '' {w | |(w.2 : ℝ)| < 1}) :=
    hcT ▸ hE.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  let u : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X := fun w =>
    if (w.2 : ℝ) ≤ -(1 / 2) then E (FloerLinks.Greene.slabShrink w, -1) else
      if (w.2 : ℝ) ≤ 1 / 2 then γ.extend ((w.2 : ℝ) + 1 / 2)
      else E (FloerLinks.Greene.slabShrink w, 1)
  have hshrink : ∀ w : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1, |(w.2 : ℝ)| = 1 / 2 →
      FloerLinks.Greene.slabShrink w = centre :=
    fun w hw => Subtype.ext (by simp [FloerLinks.Greene.slabShrink, hw])
  have hs := FloerLinks.Greene.continuous_slabShrink
  have hu : Continuous u := by
    refine continuous_if_le (by fun_prop) continuous_const
      (hE.continuous.comp (hs.prodMk continuous_const)).continuousOn
      (Continuous.continuousOn ?_) fun w hw => ?_
    · refine continuous_if_le (by fun_prop) continuous_const (by fun_prop)
        (hE.continuous.comp (hs.prodMk continuous_const)).continuousOn fun w hw => ?_
      rw [hw, hshrink w (by norm_num [hw]), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        Path.extend_one]
    · rw [if_pos (by rw [hw]; norm_num), hw, hshrink w (by norm_num [hw]),
        show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Path.extend_zero]
  have huP : ∀ w, u w ∈ P := fun w => by
    simp only [u]
    split_ifs
    · exact hface _ _ (by norm_num)
    · rw [← (Path.extend_range γ |>.subset (mem_range_self _) |>.choose_spec)]
      exact hγ _
    · exact hface _ _ (by norm_num)
  obtain ⟨r, hrc, hrW⟩ := FloerLinks.Greene.exists_continuousMap_of_slab hc hopen ⟨u, hu⟩
    (ContinuousMap.id X) fun w hw => by
      rcases (abs_eq zero_le_one).1 hw with h | h
      · simp only [ContinuousMap.coe_mk, u, h, ContinuousMap.id_apply]
        rw [if_neg (by norm_num), if_neg (by norm_num)]
        exact congrArg E (Prod.ext (Subtype.ext
          (by simp [FloerLinks.Greene.slabShrink, h]; norm_num)) h.symm)
      · simp only [ContinuousMap.coe_mk, u, h, ContinuousMap.id_apply]
        rw [if_pos (by norm_num)]
        exact congrArg E (Prod.ext (Subtype.ext
          (by simp [FloerLinks.Greene.slabShrink, h]; norm_num)) h.symm)
  rw [hcT] at hrW
  have hrT : ∀ x ∈ T, r x ∈ P := fun x hx => by
    obtain ⟨w, -, rfl⟩ := hcT.ge hx
    exact (hrc w).symm ▸ huP w
  refine ⟨r, fun x hx => ?_, hrW, hrT, γ.extend (1 / 2), fun z => ?_⟩
  · by_cases h : x ∈ T
    · exact disjoint_left.1 hP (hrT x h) hx
    · rw [hrW x h] at hx
      exact h hx
  · refine (hrc (z, ⟨0, by norm_num⟩)).trans ?_
    show u _ = _
    simp only [u]
    rw [if_neg (by norm_num), if_pos (by norm_num), zero_add]

/-- **The complement of an open slab is a manifold**, its boundary what is left of the boundary
with the two faces. -/
theorem isTopologicalManifold_compl_slab [CompactSpace X] (hX : IsTopologicalManifold 3 X)
    (hE : IsOpenEmbedding E) :
    IsTopologicalManifold 3 ↥(E '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∧
      ∀ x : ↥(E '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ, x ∈ TopManifold.boundary 3 _ ↔
        (x : X) ∈ TopManifold.boundary 3 X ∨ ∃ z s, |s| = 1 ∧ E (z, s) = x := by
  classical
  set T := E '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  have : CompactSpace ↥Tᶜ := isCompact_iff_compactSpace.1
    (hE.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl.isCompact
  have key : ∀ x : ↥Tᶜ, (∃ Φ : OpenPartialHomeomorph ↥Tᶜ (EuclideanHalfSpace 3), x ∈ Φ.source) ∧
      (x ∈ TopManifold.boundary 3 ↥Tᶜ ↔
        (x : X) ∈ TopManifold.boundary 3 X ∨ ∃ z s, |s| = 1 ∧ E (z, s) = x) := by
    rintro ⟨x, hx⟩
    by_cases h : ∃ z s, |s| = 1 ∧ E (z, s) = x
    · obtain ⟨z, s, hs, rfl⟩ := h
      have hs0 : s ≠ 0 := fun h => by simp [h] at hs
      let V : Set (closedBall (0 : ℂ) 1 × I) := {p | (p.2 : ℝ) < 1}
      have hV : IsOpen V :=
        isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
      have hsI : ∀ t : I, 1 ≤ |s * (1 + (t : ℝ))| := fun t => by
        rw [abs_mul, hs, one_mul, abs_of_pos (by linarith [t.2.1])]
        linarith [t.2.1]
      have hgT : ∀ p : V, E (p.1.1, s * (1 + (p.1.2 : ℝ))) ∈ Tᶜ := fun p => by
        rintro ⟨q, ⟨-, hq⟩, hqe⟩
        rw [hE.injective hqe] at hq
        exact absurd (abs_lt.2 hq) (not_lt.2 (hsI _))
      let g : V → ↥Tᶜ := fun p => ⟨E (p.1.1, s * (1 + (p.1.2 : ℝ))), hgT p⟩
      have hemb : IsEmbedding fun p : V => E (p.1.1, s * (1 + (p.1.2 : ℝ))) :=
        (hE.isEmbedding.comp (IsEmbedding.id.prodMap (((Homeomorph.addLeft (1 : ℝ)).trans
          (Homeomorph.mulLeft₀ s hs0)).isEmbedding.comp IsEmbedding.subtypeVal))).comp
          IsEmbedding.subtypeVal
      have hg : IsOpenEmbedding g := by
        refine ⟨hemb.codRestrict _ hgT, ?_⟩
        have : range g = Subtype.val ⁻¹' (E '' (univ ×ˢ {t | 0 < s * t ∧ s * t < 2})) := by
          ext y
          refine ⟨fun ⟨p, hp⟩ => ⟨_, ⟨mem_univ _, ?_⟩, congrArg Subtype.val hp⟩, ?_⟩
          · have h2 : s * s = 1 := by rw [← abs_mul_self s, abs_mul, hs, one_mul]
            show 0 < s * (s * (1 + (p.1.2 : ℝ))) ∧ s * (s * (1 + (p.1.2 : ℝ))) < 2
            rw [← mul_assoc, h2, one_mul]
            exact ⟨by linarith [p.1.2.2.1], by linarith [show (p.1.2 : ℝ) < 1 from p.2]⟩
          · rintro ⟨⟨w, t⟩, ⟨-, ht0, ht2⟩, hy⟩
            have h2 : s * s = 1 := by rw [← abs_mul_self s, abs_mul, hs, one_mul]
            have h1 : 1 ≤ |t| :=
              not_lt.1 fun h => y.2 ⟨(w, t), ⟨mem_univ _, abs_lt.1 h⟩, hy⟩
            have hst : |t| = s * t := by rw [← one_mul |t|, ← hs, ← abs_mul, abs_of_pos ht0]
            refine ⟨⟨(w, ⟨s * t - 1, by linarith, by linarith⟩), show s * t - 1 < 1 by linarith⟩,
              Subtype.ext ?_⟩
            show E (w, s * (1 + (s * t - 1))) = _
            rw [add_sub_cancel, ← mul_assoc, h2, one_mul, hy]
        rw [this]
        have hlin : Continuous fun t : ℝ => s * t := by fun_prop
        exact (hE.isOpenMap _ (isOpen_univ.prod ((isOpen_lt continuous_const hlin).inter
          (isOpen_lt hlin continuous_const)))).preimage continuous_subtype_val
      let p₀ : V := ⟨(z, 0), show ((0 : I) : ℝ) < 1 by norm_num⟩
      have : Nonempty V := ⟨p₀⟩
      have hgp : g p₀ = ⟨E (z, s), hx⟩ := Subtype.ext (by simp [g, p₀])
      obtain ⟨ψ, hψ⟩ := Manifold3.exists_complexClosedBall_chart z
      obtain ⟨φ, hφ⟩ := exists_halfSpaceChart_unitInterval (0 : I)
      obtain ⟨Θ, hΘ, -⟩ := exists_chart_prod_of_halfSpace_charts ψ hψ φ hφ
      refine ⟨⟨(hg.toOpenPartialHomeomorph g).symm.trans
        ((hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans Θ), ?_⟩, ?_⟩
      · rw [← hgp]
        simp [hΘ, p₀, hg.toOpenPartialHomeomorph_left_inv g]
      · refine iff_of_true ?_ (Or.inr ⟨z, s, hs, rfl⟩)
        rw [← hgp, mem_boundary_iff_of_isOpenEmbedding hg,
          ← mem_boundary_iff_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal,
          boundary_closedBall_prod_unitInterval]
        exact Or.inr (Or.inl rfl)
    · set K := E '' (univ ×ˢ Icc (-1 : ℝ) 1)
      have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image hE.continuous).isClosed
      have hxK : x ∈ Kᶜ := by
        rintro ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩
        exact h ⟨w, t, le_antisymm (abs_le.2 ht)
          (not_lt.1 fun h' => hx ⟨_, ⟨mem_univ _, abs_lt.1 h'⟩, rfl⟩), rfl⟩
      have hsub : Kᶜ ⊆ Tᶜ :=
        compl_subset_compl.2 (image_mono (prod_mono_right Ioo_subset_Icc_self))
      have hi : IsOpenEmbedding (inclusion hsub) := by
        refine ⟨IsEmbedding.inclusion hsub, ?_⟩
        rw [range_inclusion]
        exact hK.isOpen_compl.preimage continuous_subtype_val
      obtain ⟨Φ, hΦ⟩ :=
        (hX.of_isOpen hK.isOpen_compl).exists_halfSpace_chart ⟨x, hxK⟩
      have : Nonempty ↥Kᶜ := ⟨⟨x, hxK⟩⟩
      refine ⟨⟨(hi.toOpenPartialHomeomorph (inclusion hsub)).symm.trans Φ, ?_⟩, ?_⟩
      · rw [show (⟨x, hx⟩ : ↥Tᶜ) = inclusion hsub ⟨x, hxK⟩ from rfl]
        refine ⟨⟨⟨x, hxK⟩, mem_univ _, rfl⟩, ?_⟩
        show (hi.toOpenPartialHomeomorph (inclusion hsub)).symm _ ∈ Φ.source
        rw [hi.toOpenPartialHomeomorph_left_inv (inclusion hsub)]
        exact hΦ
      · rw [show (⟨x, hx⟩ : ↥Tᶜ) = inclusion hsub ⟨x, hxK⟩ from rfl,
          mem_boundary_iff_of_isOpenEmbedding hi,
          ← mem_boundary_iff_of_isOpenEmbedding hK.isOpen_compl.isOpenEmbedding_subtypeVal]
        exact (or_iff_left h).symm
  exact ⟨isTopologicalManifold_of_compactSpace fun x => (key x).1, fun x => (key x).2⟩

/-- A circle map on the disc that is one on the circle is the exponential of a real function that
vanishes there. -/
theorem exists_log_disc (q : C(closedBall (0 : ℂ) 1, Circle))
    (hq : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → q z = 1) :
    ∃ θ : C(closedBall (0 : ℂ) 1, ℝ), (∀ z, Circle.exp (θ z) = q z) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → θ z = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let one : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  obtain ⟨θ, hθ1, hθ⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts q one 0
    (by rw [hq one (by simp [one]), Circle.exp_zero])).exists
  refine ⟨θ, congrFun hθ, fun z hz => ?_⟩
  let L : sphere (0 : ℂ) 1 → ℝ := fun w => θ ⟨w, sphere_subset_closedBall w.2⟩
  have hL : Continuous L := θ.continuous.comp (by fun_prop)
  have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
    (isConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one).isPreconnected
  have : PreconnectedSpace (sphere (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1 hconn
  have hval : MapsTo L univ (range fun n : ℤ => (n : ℝ) * (2 * Real.pi)) := fun w _ => by
    have h1 := (congrFun hθ ⟨w, sphere_subset_closedBall w.2⟩).trans
      (hq _ (mem_sphere_zero_iff_norm.1 w.2))
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
    exact ⟨n, hn.symm⟩
  have h : L ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ = L ⟨1, by simp⟩ :=
    (countable_range (fun n : ℤ => (n : ℝ) * (2 * Real.pi))).isTotallyDisconnected _
      hval.image_subset (isPreconnected_univ.image L hL.continuousOn)
      (mem_image_of_mem L (mem_univ _)) (mem_image_of_mem L (mem_univ _))
  exact h.trans hθ1

/-- **Circle maps on the faces.** Two maps of the faces to the circle that agree with `F` on the
rims are given by a map that agrees with `F` wherever the slab is met only in rims. -/
theorem exists_circleMap_faces (hE : IsOpenEmbedding E) (F : C(X, Circle))
    (g : ℝ → C(closedBall (0 : ℂ) 1, Circle))
    (hg : ∀ s, |s| = 1 → ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g s z = F (E (z, s))) :
    ∃ F' : C(X, Circle), (∀ z s, |s| = 1 → F' (E (z, s)) = g s z) ∧
      ∀ x, (∀ p, E p = x → ‖(p.1 : ℂ)‖ = 1) → F' x = F x := by
  classical
  choose θ hθ hθ0 using fun (s : ℝ) (hs : |s| = 1) => exists_log_disc
    ⟨fun z => g s z / F (E (z, s)), (g s).continuous.div'
      (F.continuous.comp (hE.continuous.comp (by fun_prop)))⟩
    fun z hz => div_eq_one.2 (hg s hs z hz)
  let ψ : closedBall (0 : ℂ) 1 × ℝ → ℝ := fun p =>
    θ 1 abs_one p.1 * max 0 (1 - |p.2 - 1|) + θ (-1) (by norm_num) p.1 * max 0 (1 - |p.2 + 1|)
  have hψ : Continuous ψ := by fun_prop
  have hψ0 : ∀ p : closedBall (0 : ℂ) 1 × ℝ, (‖(p.1 : ℂ)‖ = 1 ∨ 2 ≤ |p.2|) → ψ p = 0 := by
    rintro p (h | h)
    · simp [ψ, hθ0 _ _ _ h]
    · have h1 : 1 ≤ |p.2 - 1| := by linarith [abs_sub_abs_le_abs_sub p.2 1, abs_one (α := ℝ)]
      have h2 : 1 ≤ |p.2 + 1| := by
        have := abs_add_le (p.2 + 1) (-1)
        rw [add_neg_cancel_right, abs_neg, abs_one] at this
        linarith
      simp [ψ, max_eq_left (sub_nonpos.2 h1), max_eq_left (sub_nonpos.2 h2)]
  let Ψ : X → ℝ := extend E ψ 0
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ E '' (univ ×ˢ Icc (-2 : ℝ) 2)
    · obtain ⟨p, -, rfl⟩ := hx
      refine hE.continuousAt_iff.1 ?_
      rw [show Ψ ∘ E = ψ from funext (hE.injective.extend_apply _ _)]
      exact hψ.continuousAt
    · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [((isCompact_univ.prod isCompact_Icc).image
        hE.continuous).isClosed.isOpen_compl
        |>.mem_nhds hx] with y hy
      by_cases h : y ∈ range E
      · obtain ⟨p, rfl⟩ := h
        exact ((hE.injective.extend_apply _ _ p).trans (hψ0 p (Or.inr (le_of_lt
          (not_le.1 fun h' => hy ⟨p, ⟨mem_univ _, abs_le.1 h'⟩, rfl⟩))))).symm
      · exact (extend_apply' ψ (0 : X → ℝ) y h).symm
  refine ⟨⟨fun x => F x * Circle.exp (Ψ x), by fun_prop⟩, fun z s hs => ?_, fun x hx => ?_⟩
  · show F (E (z, s)) * Circle.exp (Ψ (E (z, s))) = g s z
    have hv : ψ (z, s) = θ s hs z := by
      rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;> norm_num [ψ]
    rw [show Ψ (E (z, s)) = ψ (z, s) from hE.injective.extend_apply _ _ _, hv, hθ]
    exact mul_div_cancel _ _
  · show F x * Circle.exp (Ψ x) = F x
    have h0 : Ψ x = 0 := by
      by_cases h : x ∈ range E
      · obtain ⟨p, rfl⟩ := h
        exact (hE.injective.extend_apply _ _ p).trans (hψ0 p (Or.inl (hx p rfl)))
      · exact extend_apply' _ _ _ h
    rw [h0, Circle.exp_zero, mul_one]

end FloerTheory.BorderedUniqueness

end
