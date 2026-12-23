/-
Boxes whose sides correspond exactly.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.StageBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Mathlib.Analysis.Complex.Isometry

/-!
# Boxes with corresponding sides

If the points of some tubes of one field node near their cores are related to those of tubes of
another, up to rotations and reflections of the parameters, then boxes of the first narrowed and
turned by linear maps and narrowed boxes of the second have sides with related crossings.  Boxes
whose sides cross a second cut are boxes above that one.

## Main results

* `HandleCalculus.exists_matchedBoxes`: the boxes.
* `HandleCalculus.AreBoxesAbove.recut`: boxes over a second cut.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

/-- A rotation or reflection of the plane moves the unit circle by an affine map of the angle. -/
theorem exists_linearIsometry_exp (a : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ ρ : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ s : ℝ, ρ (Circle.exp s) = Circle.exp (a + ε * s) := by
  rcases hε with rfl | rfl
  · exact ⟨rotation (Circle.exp a), fun s => by simp [Circle.exp_add]⟩
  · exact ⟨Complex.conjLIE.trans (rotation (Circle.exp a)), fun s => by
      simp [Circle.exp_add, Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_neg]⟩

/-- Squashing commutes with conjugation. -/
theorem squash_conj (w : ℂ) : squash (starRingEnd ℂ w) = starRingEnd ℂ (squash w) := by
  simp [squash, Complex.real_smul]

/-- A point of the disc of radius one half comes from the closed unit disc. -/
theorem norm_unsquash_le_one {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) : ‖unsquash v‖ ≤ 1 := by
  have h0 : (0 : ℝ) < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [unsquash, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_le_iff₀ (Real.sqrt_pos.2 h0), mul_one]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [norm_nonneg v]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M} {m : ℕ}
  {b : Fin N.count → ℂ × ℂ → M}

/-- Boxes whose sides cross a second cut are boxes above it, and the crossings with it of a side
and of its crossing are the same. -/
theorem AreBoxesAbove.recut {h g : M → ℝ} {c : Fin m → ℂ × ℂ → M}
    (H : AreBoxesAbove X φ h c) (hg : IsFlowCut X g)
    (hc : ∀ i (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ < 1 →
      crossPoint φ h (c i q) ∈ IsFlowCut.crossed φ g) :
    AreBoxesAbove X φ g c ∧ ∀ i (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ < 1 →
      crossPoint φ g (c i q) = crossPoint φ g (crossPoint φ h (c i q)) := by
  have key : ∀ i (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ < 1 → c i q ∈ IsFlowCut.crossed φ g ∧
      crossPoint φ g (c i q) = crossPoint φ g (crossPoint φ h (c i q)) := fun i q h1 h2 => by
    have hx := hc i q h1 h2
    have e : φ (IsFlowCut.crossTime φ h (c i q)) (crossPoint φ h (c i q)) = c i q :=
      H.isFlow.apply_neg _ _
    refine ⟨e ▸ (hg.crossTime_flow H.isFlow hx _).1, ?_⟩
    conv_lhs => rw [← e]
    exact crossPoint_flow hg H.isFlow hx _
  exact ⟨⟨H.isFlow, H.contMDiff_field, hg, H.isFlowBox, fun i q h1 h2 => (key i q h1 h2).1, H.once,
    H.center_injective⟩, fun i q h1 h2 => (key i q h1 h2).2⟩

/-- A point of the side of a box of a node crosses the level in the tube. -/
theorem crossPoint_boxSide (hN : IsFieldNode X φ N)
    (hside : ∀ i s w, ∃ t, φ t (b i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w))
    (i : Fin N.count) (s : ℝ) (w : ℂ) :
    b i ((Circle.exp s : ℂ), squash w) ∈ IsFlowCut.crossed φ N.cut ∧
      crossPoint φ N.cut (b i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w) :=
  let ⟨_, ht⟩ := hside i s w
  crossPoint_eq_of_flow_eq hN.isFlowCut hN.isFlow ht (hN.isTubeSystem.mem i (s, w))

/-- Boxes of a node at some of the centres, changed by linear isometries of the axes and narrowed,
are boxes above the cut. -/
theorem areBoxesAbove_precomp (hN : IsFieldNode X φ N) (hb : ∀ i, IsFlowBox φ (b i))
    (hdis : Pairwise fun i j => Disjoint (b i '' boxDomain) (b j '' boxDomain))
    (hside : ∀ i s w, ∃ t, φ t (b i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w))
    {ι : Fin m → Fin N.count} (hι : Injective ι) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ρ τ : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ) :
    AreBoxesAbove X φ N.cut fun i q => b (ι i) (ρ i q.1, r • τ i q.2) := by
  have hnorm : ∀ (i : Fin m) (v : ℂ), ‖r • τ i v‖ ≤ ‖v‖ := fun i v => by
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hr1
  have hpt : ∀ (i : Fin m) (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ < 1 → ∃ s : ℝ,
      ρ i q.1 = (Circle.exp s : ℂ) ∧
        squash (unsquash (r • τ i q.2)) = r • τ i q.2 := fun i q h1 h2 =>
    ⟨_, (congrArg Subtype.val (Circle.exp_arg
      ⟨ρ i q.1, mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map, h1])⟩)).symm,
      squash_unsquash ((hnorm i q.2).trans_lt h2)⟩
  have hcross : ∀ (i : Fin m) (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ < 1 → ∃ s : ℝ,
      ρ i q.1 = (Circle.exp s : ℂ) ∧
        b (ι i) (ρ i q.1, r • τ i q.2) ∈ IsFlowCut.crossed φ N.cut ∧
        crossPoint φ N.cut (b (ι i) (ρ i q.1, r • τ i q.2)) =
          N.tube (ι i) (s, unsquash (r • τ i q.2)) := fun i q h1 h2 => by
    obtain ⟨s, hs, hw⟩ := hpt i q h1 h2
    have := crossPoint_boxSide hN hside (ι i) s (unsquash (r • τ i q.2))
    rw [hw, ← hs] at this
    exact ⟨s, hs, this⟩
  refine ⟨hN.isFlow, hN.contMDiff_field, hN.isFlowCut, fun i => ?_, fun i q h1 h2 => ?_,
    fun i j q q' h1 h2 h1' h2' t e => ?_, fun i j e => ?_⟩
  · let L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := (ρ i).toContinuousLinearEquiv.prodCongr
      ((τ i).toContinuousLinearEquiv.trans (ContinuousLinearEquiv.smulLeft
        (Units.mk0 r hr.ne')))
    refine isFlowBox_precomp (hb (ι i)) L (fun p hp => ⟨?_, ?_⟩) fun t p => ?_
    · exact ((ρ i).norm_map p.1).trans_lt hp.1
    · exact (hnorm i p.2).trans_lt hp.2
    · refine Prod.ext ?_ ?_
      · exact ((ρ i).toLinearEquiv.map_smul (Real.exp (-t)) p.1).symm
      · show Real.exp t • (r • τ i p.2) = r • τ i (Real.exp t • p.2)
        rw [map_smul, smul_comm]
  · exact (hcross i q h1 h2).choose_spec.2.1
  · obtain ⟨s, hs, hx, hxp⟩ := hcross i q h1 h2
    obtain ⟨s', hs', hx', hxp'⟩ := hcross j q' h1' h2'
    have h := crossPoint_flow hN.isFlowCut hN.isFlow hx t
    rw [show φ t _ = _ from e, hxp, hxp'] at h
    obtain ⟨hij, hw, k, hk⟩ := hN.isTubeSystem.injective _ _ _ _ _ _ h
    obtain rfl := hι hij
    refine ⟨rfl, Prod.ext ((ρ j).injective ?_) ?_⟩
    · rw [hs, hs']
      exact congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩)
    · have := congrArg squash hw
      rw [squash_unsquash ((hnorm _ _).trans_lt h2), squash_unsquash ((hnorm _ _).trans_lt h2')]
        at this
      exact ((τ j).injective (smul_right_injective ℂ hr.ne' this)).symm
  · refine hι (by_contra fun hne => ?_)
    have h0 : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, smul_zero, Prod.mk_zero_zero] at e
    exact Set.disjoint_left.1 (hdis hne) (mem_image_of_mem _ h0) ⟨0, h0, e.symm⟩

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'} {N' : Node M'}
  {b' : Fin N'.count → ℂ × ℂ → M'}

/-- **Boxes with corresponding sides**: where points of tubes of `N` near the cores are related to
those of tubes of `N'` up to parameters, narrowed boxes have sides with related crossings. -/
theorem exists_matchedBoxes (hN : IsFieldNode X φ N) (hN' : IsFieldNode X' φ' N')
    (hb : ∀ i, IsFlowBox φ (b i))
    (hdis : Pairwise fun i j => Disjoint (b i '' boxDomain) (b j '' boxDomain))
    (hside : ∀ i s w, ∃ t, φ t (b i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w))
    (hb' : ∀ i, IsFlowBox φ' (b' i))
    (hdis' : Pairwise fun i j => Disjoint (b' i '' boxDomain) (b' j '' boxDomain))
    (hside' : ∀ i s w, ∃ t, φ' t (b' i ((Circle.exp s : ℂ), squash w)) = N'.tube i (s, w))
    {ι : Fin m → Fin N.count} (hι : Injective ι) {ι' : Fin m → Fin N'.count} (hι' : Injective ι')
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {R : M → M' → Prop}
    (hR : ∀ i, ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧ (σ = id ∨ σ = starRingEnd ℂ) ∧
      ∀ s w, ‖squash w‖ < r → R (N.tube (ι i) (a + ε * s, σ w)) (N'.tube (ι' i) (s, w))) :
    ∃ (c : Fin m → ℂ × ℂ → M) (c' : Fin m → ℂ × ℂ → M'),
      AreBoxesAbove X φ N.cut c ∧ AreBoxesAbove X' φ' N'.cut c' ∧
        (∀ i, c i 0 = b (ι i) 0) ∧ (∀ i, c' i 0 = b' (ι' i) 0) ∧
        ∀ i (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ < 1 →
          R (crossPoint φ N.cut (c i q)) (crossPoint φ' N'.cut (c' i q)) := by
  choose a ε σ hε hσ hR using hR
  choose ρ hρ using fun i => exists_linearIsometry_exp (a i) (hε i)
  have hτ : ∀ i, ∃ τ : ℂ ≃ₗᵢ[ℝ] ℂ, (∀ v, τ v = σ i v) ∧
      ∀ w, squash (σ i w) = σ i (squash w) := fun i => by
    rcases hσ i with h | h <;> rw [h]
    · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨Complex.conjLIE, fun _ => rfl, squash_conj⟩
  choose τ hτ hτs using hτ
  refine ⟨fun i q => b (ι i) (ρ i q.1, r • τ i q.2),
    fun i q => b' (ι' i) (q.1, r • q.2),
    areBoxesAbove_precomp hN hb hdis hside hι hr hr1 ρ τ,
    areBoxesAbove_precomp hN' hb' hdis' hside' hι' hr hr1
      (fun _ => LinearIsometryEquiv.refl ℝ ℂ) fun _ => LinearIsometryEquiv.refl ℝ ℂ,
    fun i => by simp [Prod.mk_zero_zero], fun i => by simp [Prod.mk_zero_zero],
    fun i q h1 h2 => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, q.1 = (Circle.exp s : ℂ) :=
    ⟨_, (congrArg Subtype.val (Circle.exp_arg ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩)).symm⟩
  have hv : ‖r • q.2‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr h2
  set w := unsquash (r • q.2)
  have hw : squash w = r • q.2 := squash_unsquash (hv.trans_le hr1)
  have e : r • τ i q.2 = squash (σ i w) := by
    rw [hτs, ← hτ, hw, map_smul]
  simp only [hs, hρ, e]
  rw [(crossPoint_boxSide hN hside (ι i) _ _).2, ← hw,
    (crossPoint_boxSide hN' hside' (ι' i) s w).2]
  exact hR i s w (hw.symm ▸ hv)

end HandleCalculus

end
