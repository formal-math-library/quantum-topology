/-
The handle step between the bodies of a configuration and of its cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Balls
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Collar
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Connected

/-!
# The handle step of a configuration

The body of the cut configuration lies in the body of the configuration and differs from it only
near the two balls of its boundary; the boundaries of both are connected.  With the collared sphere
over the slit and the reflections in the horizontal axis and in a fibre coordinate this is a handle
step, and for at least two holes the reflection in the vertical axis takes the sphere to one
jointly non-separating with it.

## Main results

* `HandleCalculus.IsRound.preconnectedSpace_carrier`
* `HandleCalculus.IsCut.exists_handleStep`
* `HandleCalculus.exists_mirror`
-/

open Set Metric Filter Function Topology Manifold Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The boundary of the body of a round configuration is not empty. -/
theorem IsRound.nonempty_carrier {n : ℕ} {c : Fin n → Plane} {r : ℝ} (h : IsRound c r) :
    Nonempty h.isDefining.Carrier := by
  refine ⟨h.isDefining.point (!₂[1, 0], 0) ?_⟩
  simp [spinFun, roundFun, plane_norm_sq]

/-- **The boundary of the body of a round configuration is connected.** -/
theorem IsRound.preconnectedSpace_carrier {n : ℕ} {c : Fin n → Plane} {r : ℝ} (h : IsRound c r) :
    PreconnectedSpace h.isDefining.Carrier := by
  obtain ⟨c₀, r₀, h₀, he⟩ := exists_round_eq_height n
  obtain ⟨A, hA⟩ := h₀.exists_ambient h
  have hzero : ∀ q, spinFun (roundFun c r) q = 0 ↔
      spinFun (roundFun c₀ r₀) (A.symm q) = 0 := fun q => by
    obtain ⟨u, hu, e⟩ := hA (A.symm q)
    rw [A.apply_symm_apply] at e
    rw [e, mul_eq_zero, or_iff_right hu.ne']
  refine ⟨h.isDefining.isEmbedding_val.isInducing.isPreconnected_image.1 ?_⟩
  have himage : h.isDefining.val '' univ =
      (A ∘ splitEquiv) '' frontier (Trisection.model n) := by
    rw [image_univ, Model.frontier_model]
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨splitEquiv.symm (A.symm (h.isDefining.val y)), ?_, by simp⟩
      show Model.height n _ = 0
      rw [← he, ContinuousLinearEquiv.apply_symm_apply]
      exact (hzero _).1 (h.isDefining.spinFun_val y)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨h.isDefining.point _ ((hzero _).2 ?_), rfl⟩
      show spinFun (roundFun c₀ r₀) (A.symm (A (splitEquiv x))) = 0
      rw [A.symm_apply_apply, he]
      exact hx
  rw [himage]
  exact (Model.isPathConnected_frontier n).isConnected.isPreconnected.image _
    (A.continuous.comp splitEquiv.continuous).continuousOn

variable {m : ℕ} {g : Plane → ℝ}

/-- **The handle step.** -/
theorem IsCut.exists_handleStep (hg : IsCut m g) :
    ∃ D : HandleStep (SpunBody.incl (isDefining_step m)) (SpunBody.incl hg.isDefining),
      core D.c = {y | ((isDefining_step m).val y).1 ∈ slit m} := by
  classical
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  set hf := isDefining_step m
  set hd := hg.isDefining
  have : PreconnectedSpace hf.Carrier := (isRound_step m).preconnectedSpace_carrier
  obtain ⟨p₀⟩ : Nonempty hf.Carrier := (isRound_step m).nonempty_carrier
  obtain ⟨c, hc, hcore, hband, hsign, hτc, hρc⟩ := exists_collar_step m
  obtain ⟨e, he, hei, hed, hcut, hside⟩ := hg.exists_balls
  -- off the cut region the functions agree
  set O : Set Ambient := {q | q.1 ∉ cutRegion m}
  have hcc : ∀ i : Fin 2, Continuous fun q : Plane => q i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hO : IsOpen O := (((isClosed_le continuous_const (hcc 0)).inter
    (isClosed_le (hcc 1).abs (continuous_const.mul (hcc 0)))).preimage
      continuous_fst).isOpen_compl
  have hOeq : ∀ q ∈ O, spinFun g q = spinFun (stepFun m) q := fun q hq => by
    have h1 : q.1 0 ≤ 1 / 2 - stepRadius m / 2 ∨ 4 * stepRadius m * q.1 0 ≤ |q.1 1| := by
      by_contra h
      push Not at h
      exact hq ⟨h.1.le, h.2.le⟩
    simp only [spinFun, hg.eq_of _ h1]
  let a : hd.Carrier → hf.Carrier := fun y =>
    if hy : spinFun (stepFun m) (hd.val y) = 0 then hf.point (hd.val y) hy else p₀
  have ha : ∀ y, hd.val y ∈ O → hf.val (a y) = hd.val y := fun y hy => by
    simp only [a]
    rw [dif_pos ((hOeq _ hy).symm.trans (hd.spinFun_val y))]
    rfl
  let κ : SpunBody hd → SpunBody hf := fun x => SpunBody.point hf (SpunBody.val hd x)
    ((add_le_add_left (hg.le _) _).trans (SpunBody.spinFun_val hd x))
  have hflip : ∀ p : Plane, ‖flipY p‖ = ‖p‖ := flipY.norm_map
  let idP : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.refl ℝ Plane
  obtain ⟨τ, hτ, hτe⟩ := SpunBody.extends_of_ambient hf
    (flipY.toContinuousLinearEquiv.prodCongr idP).toDiffeomorph fun q => by
      show stepFun m (flipY q.1) + ‖q.2‖ ^ 2 = stepFun m q.1 + ‖q.2‖ ^ 2
      rw [stepFun_flipY]
  obtain ⟨ρ, hρ, hρe⟩ := SpunBody.extends_of_ambient hf
    (idP.prodCongr flipY.toContinuousLinearEquiv).toDiffeomorph fun q => by
      show stepFun m q.1 + ‖flipY q.2‖ ^ 2 = stepFun m q.1 + ‖q.2‖ ^ 2
      rw [hflip]
  have hle : ∀ y : hf.Carrier, stepFun m (hf.val y).1 ≤ 0 := fun y => by
    have h1 := hf.spinFun_val y
    simp only [spinFun] at h1
    linarith [sq_nonneg ‖(hf.val y).2‖]
  have hoff : ∀ (v : S2) (t : ℝ), t ≠ 0 → (hf.val (c (v, t))).1 ∈ offSlits m := fun v t ht =>
    ⟨hle _, fun h => ht ((hsign v t).2.1 h.1), fun h => ht ((hsign v t).2.1 (by
      simpa [flipX_apply] using h.1))⟩
  refine ⟨{
    c := c
    e := e
    κ := κ
    a := a
    τ := τ
    ρ := ρ
    isSphereChart := hc
    isPreconnected_compl := ?_
    isLocalDiffeomorph_ball := he
    injective_ball := hei
    disjoint_ball := hed
    injective_κ := fun x y h => SpunBody.val_injective hd (congrArg (SpunBody.val hf) h)
    isLocalDiffeomorphAt_κ := fun p hp => ?_
    isLocalDiffeomorphAt_a := fun y hy =>
      SpunBody.isLocalDiffeomorphAt_boundary hO (fun q hq => by rw [hOeq q hq]) ha (hcut y hy)
    injOn_a := fun y hy z hz h => hd.val_injective (by
      rw [← ha y (hcut y hy), ← ha z (hcut z hz), h])
    comm := fun y hy => SpunBody.val_injective hf (ha y (hcut y hy))
    compl_band_subset := fun z hz => ?_
    disjoint_core := ?_
    extends_τ := hτe
    extends_ρ := hρe
    τ_apply := fun v t => hf.val_injective (by
      rw [hτ, hτc]
      rfl)
    ρ_apply := fun v t => hf.val_injective (by
      rw [hρ, hρc]
      rfl) }, hcore⟩
  · -- the sphere does not separate
    let v : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    refine hc.isPreconnected_compl_core (isPreconnected_over_offSlits m) ?_ (v := v) (w := v)
      one_pos (show (-1 : ℝ) < 0 by norm_num) (hoff v 1 one_ne_zero) (hoff v (-1) (by norm_num))
    rw [hcore]
    exact disjoint_left.2 fun y hy hy' => hy.2.1 hy'
  · -- the inclusion of the bodies
    refine SpunBody.isLocalDiffeomorphAt_of_eventuallyEq (κ := κ) (fun _ => rfl) ?_
    rcases (SpunBody.spinFun_val hd p).lt_or_eq with h | h
    · filter_upwards [hd.contDiff_spinFun.continuous.continuousAt.eventually_lt_const h] with q hq
      exact iff_of_true ((add_le_add_left (hg.le q.1) _).trans hq.le) hq.le
    · let y : hd.Carrier := hd.point (SpunBody.val hd p) h
      have hy : y ∈ stepDomain e := not_not.1 fun hy => hp y hy rfl
      filter_upwards [hO.mem_nhds (hcut y hy)] with q hq
      rw [hOeq q hq]
  · -- off the band
    have hz' : ¬(1 / 2 - 3 / 5 * stepRadius m ≤ (hf.val z).1 0 ∧
        |(hf.val z).1 1| ≤ 5 * stepRadius m * (hf.val z).1 0) := fun h => hz (hband z h.1 h.2)
    have hzO : hf.val z ∈ O := fun h => hz' ⟨by linarith [h.1], by nlinarith [h.1, h.2]⟩
    refine ⟨hd.point (hf.val z) ((hOeq _ hzO).trans (hf.spinFun_val z)), hside _ (fun h => ?_)
      (fun h => ?_), hf.val_injective (ha _ hzO)⟩
    · obtain ⟨h1, h2, h3⟩ := h
      simp only [IsDefining.val_point] at h1 h2 h3
      exact hz' ⟨h1.le, abs_le.2 ⟨by nlinarith, h3.le⟩⟩
    · obtain ⟨h1, h2, h3⟩ := h
      simp only [IsDefining.val_point, flipY_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        at h1 h2 h3
      exact hz' ⟨h1.le, abs_le.2 ⟨by linarith, by nlinarith⟩⟩
  · -- the image misses the sphere
    rw [hcore]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ h
    simp only [mem_ofPred_eq, ha y (hcut y hy)] at h
    have h1 := hg.pos_of (hd.val y).1 (by linarith [h.2.1])
      (by rw [h.1, abs_zero]; nlinarith [h.2.1])
    have h2 := hd.spinFun_val y
    simp only [spinFun] at h2
    linarith [sq_nonneg ‖(hd.val y).2‖]

/-- **The mirror image of the sphere**: for at least two holes an extending diffeomorphism takes
the sphere over the slit to one jointly non-separating with it. -/
theorem exists_mirror (hm : 1 ≤ m) :
    ∃ Q : (isDefining_step m).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (isDefining_step m).Carrier,
      Extends (SpunBody.incl (isDefining_step m)) Q ∧
      Disjoint (Q '' {y | ((isDefining_step m).val y).1 ∈ slit m})
        {y | ((isDefining_step m).val y).1 ∈ slit m} ∧
      IsPreconnected ({y | ((isDefining_step m).val y).1 ∈ slit m} ∪
        Q '' {y | ((isDefining_step m).val y).1 ∈ slit m})ᶜ := by
  set hf := isDefining_step m
  let idP : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.refl ℝ Plane
  obtain ⟨Q, hQ, hQe⟩ := SpunBody.extends_of_ambient hf
    (flipX.toContinuousLinearEquiv.prodCongr idP).toDiffeomorph fun q => by
      show stepFun m (flipX q.1) + ‖q.2‖ ^ 2 = stepFun m q.1 + ‖q.2‖ ^ 2
      rw [stepFun_flipX hm]
  have hQ1 : ∀ y, (hf.val (Q y)).1 = flipX (hf.val y).1 := fun y => by
    rw [hQ]
    rfl
  have hinv : ∀ p : Plane, flipX (flipX p) = p := fun p => flipX.left_inv p
  have himage : Q '' {y | (hf.val y).1 ∈ slit m} = {y | flipX (hf.val y).1 ∈ slit m} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [mem_ofPred_eq, hQ1, hinv]
    · intro hy
      refine ⟨Q y, ?_, hf.val_injective ?_⟩
      · show (hf.val (Q y)).1 ∈ slit m
        rwa [hQ1]
      · rw [hQ, hQ]
        exact Prod.ext (hinv _) rfl
  refine ⟨Q, hQe, ?_, ?_⟩
  · rw [himage]
    refine disjoint_left.2 fun y hy hy' => ?_
    have h1 : 1 / 2 + stepRadius m ≤ -(hf.val y).1 0 := by simpa [flipX_apply] using hy.2.1
    linarith [hy'.2.1, stepRadius_pos m]
  · convert isPreconnected_over_offSlits m using 1
    rw [himage]
    ext y
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, offSlits, not_or]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    have h1 := hf.spinFun_val y
    simp only [spinFun] at h1
    linarith [sq_nonneg ‖(hf.val y).2‖]

end HandleCalculus
