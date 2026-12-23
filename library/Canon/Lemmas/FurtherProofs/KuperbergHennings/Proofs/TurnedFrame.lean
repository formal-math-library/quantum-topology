/-
Framings which are turned along an isotopy of the page.
-/
import Canon.Lemmas.Manifold.SpunDomain.Basic
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageTurn

/-!
# Turned framings

Over the slab about the page `0` of the open book with trivial monodromy the framing is constant in
the page.  To glue the two halves of the book by the end of an isotopy of the page, the framing of
the upper half is turned, on the way from the inside of the half to the page, by the differentials
of the isotopy.

## Main definitions

* `FurtherProofs.KuperbergHennings.planeTurn`: the linear maps by which the framing is turned.
* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurn D Ψ ε G`: the framing is turned by
  the family `G` of these maps.

## Main results

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.exists_isTurn`: there are such families.
* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurn.mfderiv_twist`: the action of the
  monodromy carries the turned framing to the framing.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff
open FarFloer.Contact (spaceCoord)
open Manifold.SpunDomain (Space)
open DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- A framing turned by a continuous family of linear maps of positive determinant. -/
theorem isFraming_trans {X : BordismB.ClosedOrientedManifold 3}
    {F : (y : X.carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) y}
    (hF : Manifold.IsFraming X.orientation F) {G : X.carrier → Space ≃ₗ[ℝ] Space}
    (hG : Continuous fun q : X.carrier × Space => G q.1 q.2)
    (hdet : ∀ y, 0 < LinearMap.det (G y : Space →ₗ[ℝ] Space)) :
    Manifold.IsFraming X.orientation fun y => (G y).trans (F y) := by
  refine ⟨hF.1.comp (continuous_fst.prodMk hG), fun y => ?_⟩
  have h1 : Orientation.map (Fin (finrank ℝ Space)) (G y)
      ((Manifold.Orientation.euclidean 3).toFun 0) = (Manifold.Orientation.euclidean 3).toFun 0 :=
    (Orientation.map_eq_iff_det_pos _ (G y) (by simp)).2 (hdet y)
  exact (Manifold.Orientation.map_trans_apply (G y) (F y) _).trans
    ((congrArg (Orientation.map _ (F y)) h1).trans (hF.2 y))

/-- The linear map of space which acts on the plane of the first two coordinates by `A`, read in the
direction `c`. -/
def planeTurn (c : ℂˣ) (A : ℂ ≃ₗ[ℝ] ℂ) : Space ≃ₗ[ℝ] Space :=
  (spaceCoord.toLinearEquiv.trans
    (((DistribMulAction.toLinearEquiv ℝ ℂ c).trans
      (A.trans (DistribMulAction.toLinearEquiv ℝ ℂ c).symm)).prodCongr (.refl ℝ ℝ))).trans
        spaceCoord.symm.toLinearEquiv

theorem planeTurn_apply (c : ℂˣ) (A : ℂ ≃ₗ[ℝ] ℂ) (v : Space) :
    planeTurn c A v = spaceCoord.symm ((c : ℂ)⁻¹ * A (c * (spaceCoord v).1), v 2) := by
  rw [← Units.val_inv_eq_inv_val]
  rfl

/-- The determinant is that of the map of the plane. -/
theorem det_planeTurn (c : ℂˣ) (A : ℂ ≃ₗ[ℝ] ℂ) :
    LinearMap.det (planeTurn c A : Space →ₗ[ℝ] Space) = LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) := by
  have h1 := LinearMap.det_conj ((((DistribMulAction.toLinearEquiv ℝ ℂ c).trans
    (A.trans (DistribMulAction.toLinearEquiv ℝ ℂ c).symm) : ℂ ≃ₗ[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).prodMap
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) spaceCoord.symm.toLinearEquiv
  have h2 := LinearMap.det_conj (A : ℂ →ₗ[ℝ] ℂ) (DistribMulAction.toLinearEquiv ℝ ℂ c).symm
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h1
  exact h1.trans h2

section Family

variable {Y : BordismB.ClosedOrientedManifold 3} {h : Y.carrier → ℝ} {Q K : Set ℂ} {δ ε : ℝ}
  {κ : Space → Y.carrier}

/-- A family of maps of space which is continuous in a chart of a slab and the identity outside a
compact part of it is continuous. -/
theorem IsSlabChart.continuous_family (H : IsSlabChart Y h Q δ κ) (hK : IsCompact K) (hKQ : K ⊆ Q)
    (hε : ε < δ) {g : Space → Space → Space} (hg : Continuous fun q : Space × Space => g q.1 q.2)
    {G : Y.carrier → Space → Space} (hG : ∀ x ∈ slabBox Q δ, G (κ x) = g x)
    (hG' : ∀ y ∉ κ '' {x | (spaceCoord x).1 ∈ K ∧ |x 2| ≤ ε}, G y = id) :
    Continuous fun q : Y.carrier × Space => G q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨y, v⟩ => ?_
  by_cases he : ∃ x ∈ slabBox Q δ, κ x = y
  · obtain ⟨x, hx, rfl⟩ := he
    have hd := H.isLocalDiffeomorphAt x hx
    have h1 : hd.localInverse (κ x) = x := hd.localInverse_left_inv hd.localInverse_mem_target
    have h2 : ContinuousAt hd.localInverse (κ x) := hd.localInverse_contMDiffAt.continuousAt
    have h3 : ContinuousAt (fun q : Y.carrier × Space => (hd.localInverse q.1, q.2)) (κ x, v) :=
      (ContinuousAt.comp (x := (κ x, v)) (f := Prod.fst) h2 continuousAt_fst).prodMk
        continuousAt_snd
    refine (ContinuousAt.comp (x := (κ x, v)) (f := fun q : Y.carrier × Space =>
      (hd.localInverse q.1, q.2)) hg.continuousAt h3).congr ?_
    have h4 : ∀ᶠ z in 𝓝 (κ x), hd.localInverse z ∈ slabBox Q δ := h2.eventually (by
      rw [h1]
      exact (isOpen_slabBox H.isOpen δ).mem_nhds hx)
    have h5 : ContinuousAt (Prod.fst : Y.carrier × Space → Y.carrier) (κ x, v) := continuousAt_fst
    filter_upwards [h5.eventually h4, h5.eventually hd.localInverse_eventuallyEq_right]
      with q hq hq'
    have h6 : κ (hd.localInverse q.1) = q.1 := hq'
    simp only [Function.comp_apply]
    rw [← hG _ hq, h6]
  · have h1 : y ∉ κ '' {x | (spaceCoord x).1 ∈ K ∧ |x 2| ≤ ε} := by
      rintro ⟨x, hx, rfl⟩
      exact he ⟨x, ⟨hKQ hx.1, hx.2.trans_lt hε⟩, rfl⟩
    refine (continuousAt_snd (p := (y, v))).congr ?_
    have h5 : ContinuousAt (Prod.fst : Y.carrier × Space → Y.carrier) (y, v) := continuousAt_fst
    filter_upwards [h5.eventually ((H.isClosed_image hK hKQ hε).isOpen_compl.mem_nhds h1)]
      with q hq
    rw [hG' _ hq]
    rfl

/-- A continuous family of linear maps in a chart of a slab, the identity outside a compact part,
gives one on the manifold. -/
theorem IsSlabChart.exists_family (H : IsSlabChart Y h Q δ κ) (hK : IsCompact K)
    (hKQ : K ⊆ Q) (hε : ε < δ) {g : Space → Space ≃ₗ[ℝ] Space}
    (hg : Continuous fun q : Space × Space => g q.1 q.2)
    (hg' : Continuous fun q : Space × Space => (g q.1).symm q.2)
    (hoff : ∀ x ∈ slabBox Q δ, ¬ ((spaceCoord x).1 ∈ K ∧ |x 2| ≤ ε) → g x = .refl ℝ Space) :
    ∃ G : Y.carrier → Space ≃ₗ[ℝ] Space, (∀ x ∈ slabBox Q δ, G (κ x) = g x) ∧
      (∀ y ∉ κ '' {x | (spaceCoord x).1 ∈ K ∧ |x 2| ≤ ε}, G y = .refl ℝ Space) ∧
      (Continuous fun q : Y.carrier × Space => G q.1 q.2) ∧
      Continuous fun q : Y.carrier × Space => (G q.1).symm q.2 := by
  classical
  let G : Y.carrier → Space ≃ₗ[ℝ] Space := fun y =>
    if h : ∃ x ∈ slabBox Q δ, κ x = y then g h.choose else .refl ℝ Space
  have hG : ∀ x ∈ slabBox Q δ, G (κ x) = g x := fun x hx => by
    have he : ∃ x' ∈ slabBox Q δ, κ x' = κ x := ⟨x, hx, rfl⟩
    simp only [G, dif_pos he]
    rw [H.injOn he.choose_spec.1 hx he.choose_spec.2]
  have hG' : ∀ y ∉ κ '' {x | (spaceCoord x).1 ∈ K ∧ |x 2| ≤ ε}, G y = .refl ℝ Space :=
      fun y hy => by
    by_cases he : ∃ x ∈ slabBox Q δ, κ x = y
    · obtain ⟨x, hx, rfl⟩ := he
      rw [hG x hx, hoff x hx fun hxK => hy ⟨x, hxK, rfl⟩]
    · simp only [G, dif_neg he]
  exact ⟨G, hG, hG',
    H.continuous_family hK hKQ hε (g := fun x v => g x v) hg (G := fun y v => G y v)
      (fun x hx => by rw [hG x hx]) fun y hy => by rw [hG' y hy]; rfl,
    H.continuous_family hK hKQ hε (g := fun x v => (g x).symm v) hg' (G := fun y v => (G y).symm v)
      (fun x hx => by rw [hG x hx]) fun y hy => by rw [hG' y hy]; rfl⟩

end Family

/-- The differential of a map of an isotopy of the page, as a linear equivalence. -/
def PageIsotopy.turn {n : ℕ} (Ψ : PageIsotopy n) (t : ℝ) (p : ℂ) : ℂ ≃ₗ[ℝ] ℂ :=
  .ofLinearMap (fderiv ℝ (Ψ.toFun t) p : ℂ →ₗ[ℝ] ℂ) (fderiv ℝ (Ψ.inv t) (Ψ.toFun t p) : ℂ →ₗ[ℝ] ℂ)
    (LinearMap.ext fun v => DFunLike.congr_fun (Ψ.fderiv_comp_inv t p) v)
    (LinearMap.ext fun v => DFunLike.congr_fun (Ψ.fderiv_inv_comp t p) v)

theorem PageIsotopy.turn_apply {n : ℕ} (Ψ : PageIsotopy n) (t : ℝ) (p v : ℂ) :
    Ψ.turn t p v = fderiv ℝ (Ψ.toFun t) p v :=
  rfl

/-- The velocity of the image of a vertical line. -/
theorem PageIsotopy.hasDerivAt_line {n : ℕ} (Ψ : PageIsotopy n) (x s : ℝ) :
    HasDerivAt (fun s : ℝ => Ψ.toFun 1 (x + s * Complex.I))
      (Ψ.turn 1 (x + s * Complex.I) Complex.I) s := by
  have h : HasDerivAt (fun s : ℝ => (x + s * Complex.I : ℂ)) Complex.I s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).const_add (x : ℂ)
  exact (((Ψ.contDiff_toFun_apply 1).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ h

theorem PageIsotopy.deriv_line_ne_zero {n : ℕ} (Ψ : PageIsotopy n) (x s : ℝ) :
    deriv (fun s : ℝ => Ψ.toFun 1 (x + s * Complex.I)) s ≠ 0 := by
  rw [(Ψ.hasDerivAt_line x s).deriv]
  exact fun h => Complex.I_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h)

/-- The differentials of the isotopy depend continuously on the time and the point. -/
theorem PageIsotopy.continuous_turn {n : ℕ} (Ψ : PageIsotopy n) :
    Continuous fun z : (ℝ × ℂ) × ℂ => Ψ.turn z.1.1 z.1.2 z.2 := by
  have h : ContDiff ℝ ∞ fun y : ((ℝ × ℂ) × ℂ) × ℂ => Ψ.toFun y.1.1.1 y.2 :=
    Ψ.contDiff_toFun.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)
  exact (ContDiff.fderiv_apply (f := fun z : (ℝ × ℂ) × ℂ => Ψ.toFun z.1.1) (m := 1) (n := 0)
    (h.of_le (WithTop.coe_le_coe.2 le_top)) (contDiff_snd.comp contDiff_fst) contDiff_snd
    (by norm_num)).continuous

/-- The inverse differentials of the isotopy depend continuously on the time and the point. -/
theorem PageIsotopy.continuous_turn_symm {n : ℕ} (Ψ : PageIsotopy n) :
    Continuous fun z : (ℝ × ℂ) × ℂ => (Ψ.turn z.1.1 z.1.2).symm z.2 := by
  have h : ContDiff ℝ ∞ fun y : ((ℝ × ℂ) × ℂ) × ℂ => Ψ.inv y.1.1.1 y.2 :=
    Ψ.contDiff_inv.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)
  have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℂ) × ℂ => Ψ.toFun z.1.1 z.1.2 :=
    Ψ.contDiff_toFun.comp contDiff_fst
  exact (ContDiff.fderiv_apply (f := fun z : (ℝ × ℂ) × ℂ => Ψ.inv z.1.1) (m := 1) (n := 0)
    (h.of_le (WithTop.coe_le_coe.2 le_top)) (h1.of_le (by simp)) contDiff_snd
    (by norm_num)).continuous

theorem PageIsotopy.turn_of_notMem {n : ℕ} (Ψ : PageIsotopy n) (t : ℝ) {p : ℂ}
    (hp : p ∉ movedPart n) : Ψ.turn t p = .refl ℝ ℂ :=
  LinearEquiv.ext fun v => by
    rw [Ψ.turn_apply, Ψ.fderiv_of_notMem t hp]
    rfl

theorem PageIsotopy.turn_zero {n : ℕ} (Ψ : PageIsotopy n) (p : ℂ) : Ψ.turn 0 p = .refl ℝ ℂ :=
  LinearEquiv.ext fun v => by
    rw [Ψ.turn_apply, show Ψ.toFun 0 = id from funext Ψ.toFun_zero, fderiv_id]
    rfl

theorem planeTurn_refl (c : ℂˣ) : planeTurn c (.refl ℝ ℂ) = .refl ℝ Space :=
  LinearEquiv.ext fun v => by
    rw [planeTurn_apply, LinearEquiv.refl_apply, inv_mul_cancel_left₀ c.ne_zero]
    exact spaceCoord.symm_apply_apply v

namespace TrivialBookDiagram

variable {n : ℕ} (D : TrivialBookDiagram n) (Ψ : PageIsotopy n)

theorem spaceCoord_symm_apply (z : ℂ × ℝ) : spaceCoord.symm z = !₂[z.1.re, z.1.im, z.2] :=
  rfl

/-- The frame over the slab reads the directions of the page as vectors of the first two
coordinates. -/
theorem frame_symm_slabChart {x : Space} (hx : x ∈ slabBox (movedPart n) D.height) (w : ℂ) :
    (D.frame (D.slabChart x)).symm (mfderiv (𝓡 3) (𝓡 3) D.slabChart x
      (spaceCoord.symm (D.direction (x 2) * w, 0))) = spaceCoord.symm (w, 0) := by
  rw [LinearEquiv.symm_apply_eq, D.frame_slabChart x hx]
  have h2 : (spaceCoord.symm (w, (0 : ℝ)) : Space) 2 = 0 := rfl
  rw [h2, mul_zero, ContinuousLinearEquiv.apply_symm_apply]

/-- The direction of the first vector of the framing as an invertible number. -/
def unitDirection (t : ℝ) : ℂˣ :=
  .mk0 (D.direction t) (D.direction_ne_zero t)

theorem coe_unitDirection (t : ℝ) : (D.unitDirection t : ℂ) = D.direction t :=
  rfl

/-- The framing of the upper half is turned by the family `G` of linear maps of space: it is
constant outside the part of the slab up to the height `ε`, and near the page `0` it consists of the
inverse differentials of the monodromy. -/
structure IsTurn (ε : ℝ) (G : D.space.carrier → Space ≃ₗ[ℝ] Space) : Prop where
  /-- The family is continuous. -/
  continuous : Continuous fun q : D.space.carrier × Space => G q.1 q.2
  /-- The inverse maps are a continuous family. -/
  continuous_symm : Continuous fun q : D.space.carrier × Space => (G q.1).symm q.2
  /-- The maps preserve the orientation. -/
  det_pos : ∀ y, 0 < LinearMap.det (G y : Space →ₗ[ℝ] Space)
  /-- Outside the slab the framing stays. -/
  eq_refl : ∀ y ∉ D.slabChart '' {x | (spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε},
    G y = .refl ℝ Space
  /-- The maps act on the plane of the first two coordinates. -/
  exists_planeTurn : ∀ y, ∃ c A, G y = (planeTurn c A).symm
  /-- Near the page `0` the maps are the inverse differentials of the monodromy. -/
  apply_slabChart : ∀ x ∈ slabBox D.region D.height, |x 2| ≤ ε / 2 → G (D.slabChart x) =
    (planeTurn (D.unitDirection (x 2)) (Ψ.turn 1 (spaceCoord x).1)).symm

/-- **The framing of the upper half can be turned** within every slab about the page `0`. -/
theorem exists_isTurn {ε : ℝ} (hε : 0 < ε) (hε' : ε < D.height) : ∃ G, D.IsTurn Ψ ε G := by
  let σ : ℝ → ℝ := fun t => cut ((ε / 2) ^ 2) (ε ^ 2) (t ^ 2)
  have hlt : (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
  have hσ : Continuous σ := (Real.smoothTransition.contDiff (n := 0)).continuous.comp (by fun_prop)
  have hσ1 : ∀ t : ℝ, |t| ≤ ε / 2 → σ t = 1 := fun t ht =>
    cut_of_le hlt (sq_le_sq.2 (by rwa [abs_of_pos (half_pos hε)]))
  have hσ0 : ∀ t : ℝ, ε ≤ |t| → σ t = 0 := fun t ht =>
    cut_of_ge hlt (sq_le_sq.2 (by rwa [abs_of_pos hε]))
  let g : Space → Space ≃ₗ[ℝ] Space := fun x =>
    (planeTurn (D.unitDirection (x 2)) (Ψ.turn (σ (x 2)) (spaceCoord x).1)).symm
  have hsymm : ∀ (c : ℂˣ) (A : ℂ ≃ₗ[ℝ] ℂ), (planeTurn c A).symm = planeTurn c A.symm :=
    fun c A => rfl
  have hc : Continuous fun q : Space × Space => D.direction (q.1 2) := D.continuous_direction.comp
    ((continuous_snd.comp spaceCoord.continuous).comp continuous_fst)
  have hz : Continuous fun q : Space × Space => ((σ (q.1 2), (spaceCoord q.1).1),
      D.direction (q.1 2) * (spaceCoord q.2).1) :=
    ((hσ.comp ((continuous_snd.comp spaceCoord.continuous).comp continuous_fst)).prodMk
      ((continuous_fst.comp spaceCoord.continuous).comp continuous_fst)).prodMk
        (hc.mul ((continuous_fst.comp spaceCoord.continuous).comp continuous_snd))
  have hgen : ∀ B : ℝ → ℂ → ℂ ≃ₗ[ℝ] ℂ, (Continuous fun z : (ℝ × ℂ) × ℂ => B z.1.1 z.1.2 z.2) →
      Continuous fun q : Space × Space => planeTurn (D.unitDirection (q.1 2))
        (B (σ (q.1 2)) (spaceCoord q.1).1) q.2 := fun B hB => by
    simp only [planeTurn_apply]
    exact spaceCoord.symm.continuous.comp (((hc.inv₀ fun q => D.direction_ne_zero _).mul
      (hB.comp hz)).prodMk ((continuous_snd.comp spaceCoord.continuous).comp continuous_snd))
  have hg := hgen (fun t p => (Ψ.turn t p).symm) Ψ.continuous_turn_symm
  have hg' := hgen Ψ.turn Ψ.continuous_turn
  have hoff : ∀ x ∈ slabBox D.region D.height,
      ¬ ((spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε) → g x = .refl ℝ Space := fun x hx hxK => by
    simp only [g]
    rw [not_and_or, not_le] at hxK
    rcases hxK with h | h
    · rw [Ψ.turn_of_notMem _ h, planeTurn_refl]
      rfl
    · rw [hσ0 _ h.le, Ψ.turn_zero, planeTurn_refl]
      rfl
  obtain ⟨G, hG, hG', hGc, hGc'⟩ := D.isSlabChart.exists_family (isCompact_movedPart n)
    D.movedPart_subset hε' (g := g) hg hg' hoff
  have hall : ∀ y, ∃ c A, G y = (planeTurn c A).symm ∧ 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) :=
      fun y => by
    by_cases he : ∃ x ∈ slabBox D.region D.height, D.slabChart x = y
    · obtain ⟨x, hx, rfl⟩ := he
      exact ⟨_, _, hG x hx, Ψ.det_fderiv_pos _ _⟩
    · refine ⟨1, .refl ℝ ℂ, ?_, by simp⟩
      rw [planeTurn_refl]
      refine hG' y ?_
      rintro ⟨x, hx, rfl⟩
      exact he ⟨x, ⟨D.movedPart_subset hx.1, hx.2.trans_lt hε'⟩, rfl⟩
  refine ⟨G, hGc, hGc', fun y => ?_, hG', fun y => ?_, fun x hx hxε => ?_⟩
  · obtain ⟨c, A, hy, hA⟩ := hall y
    rw [hy, hsymm, det_planeTurn, LinearEquiv.det_coe_symm]
    exact inv_pos.2 hA
  · obtain ⟨c, A, hy, -⟩ := hall y
    exact ⟨c, A, hy⟩
  · rw [hG x hx]
    simp only [g, hσ1 _ hxε]

/-- The action of the monodromy on the slab. -/
def twist : D.space.carrier → D.space.carrier :=
  slabTwist D.slabChart D.region D.height (Ψ.toFun 1)

variable {D Ψ}

/-- The action of the monodromy carries the turned framing to the framing. -/
theorem IsTurn.mfderiv_twist {G : D.space.carrier → Space ≃ₗ[ℝ] Space} {ε : ℝ} (hG : D.IsTurn Ψ ε G)
    (hε : 0 < ε) (hε' : ε < D.height) {y : D.space.carrier} (hy : |D.level y| ≤ ε / 2) (v : Space) :
    mfderiv (𝓡 3) (𝓡 3) (D.twist Ψ) y (D.frame y (G y v)) = D.frame (D.twist Ψ y) v := by
  have hφ := Ψ.contDiff_toFun_apply 1
  have hoff : ∀ p ∉ movedPart n, Ψ.toFun 1 p = p := fun p hp => Ψ.toFun_one_of_notMem hp
  have hinj : Function.Injective (Ψ.toFun 1) := Function.LeftInverse.injective (Ψ.inv_toFun 1)
  have hh := D.contMDiff_level.continuous
  have hd := (D.isSlabChart.slabTwist_smooth hh (isCompact_movedPart n) D.movedPart_subset hoff hφ
    hinj (Ψ.det_fderiv_pos 1) (y := y) (by linarith)).1
  have hfr : ∀ z z' : D.space.carrier, z = z' → ((D.frame z v : TangentSpace (𝓡 3) z) : Space) =
      (D.frame z' v : TangentSpace (𝓡 3) z') := by
    rintro z _ rfl
    rfl
  by_cases he : y ∈ D.slabChart '' slabBox (movedPart n) D.height
  · obtain ⟨x, hx, rfl⟩ := he
    have hxQ : x ∈ slabBox D.region D.height := ⟨D.movedPart_subset hx.1, hx.2⟩
    have hx2 : |x 2| ≤ ε / 2 := by rwa [D.isSlabChart.apply_eq x hxQ] at hy
    have hxK : planeMap (Ψ.toFun 1) x ∈ slabBox (movedPart n) D.height :=
      ⟨by rw [spaceCoord_planeMap]; exact mem_of_eq_off subset_rfl hinj hoff hx.1, hx.2⟩
    have hxQ' : planeMap (Ψ.toFun 1) x ∈ slabBox D.region D.height :=
      ⟨D.movedPart_subset hxK.1, hxK.2⟩
    have h0 : D.twist Ψ (D.slabChart x) = D.slabChart (planeMap (Ψ.toFun 1) x) :=
      D.isSlabChart.slabTwist_apply _ hxQ
    have h1 : D.twist Ψ ∘ D.slabChart =ᶠ[𝓝 x] D.slabChart ∘ planeMap (Ψ.toFun 1) := by
      filter_upwards [(isOpen_slabBox D.isSlabChart.isOpen D.height).mem_nhds hxQ] with z hz
      exact D.isSlabChart.slabTwist_apply _ hz
    have h2 := mfderiv_comp x (hd.mdifferentiableAt (by simp))
      ((D.isSlabChart.isLocalDiffeomorphAt x hxQ).mdifferentiableAt (by simp))
    have h3 := mfderiv_comp x ((D.isSlabChart.isLocalDiffeomorphAt _ hxQ').mdifferentiableAt
      (by simp)) ((contDiff_planeMap hφ).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    set u := G (D.slabChart x) v with hu
    have h4 : planeTurn (D.unitDirection (x 2)) (Ψ.turn 1 (spaceCoord x).1) u = v := by
      rw [hu, hG.apply_slabChart x hxQ hx2, LinearEquiv.apply_symm_apply]
    rw [planeTurn_apply, ContinuousLinearEquiv.symm_apply_eq, Prod.ext_iff, D.coe_unitDirection]
      at h4
    have h5 : fderiv ℝ (Ψ.toFun 1) (spaceCoord x).1 (D.direction (x 2) * (spaceCoord u).1) =
        D.direction (x 2) * (spaceCoord v).1 := by
      rw [← h4.1, mul_inv_cancel_left₀ (D.direction_ne_zero _)]
      rfl
    have h6 : u 2 = v 2 := h4.2
    refine Eq.trans ?_ (hfr _ _ h0).symm
    rw [D.frame_slabChart _ hxK, planeMap_two, D.frame_slabChart x hx, ← h5, ← h6]
    have h7 := hasFDerivAt_planeMap (x := x) ((hφ.differentiable (by simp)) _)
    have h8 : mfderiv (𝓡 3) (𝓡 3) (planeMap (Ψ.toFun 1)) x
        (spaceCoord.symm (D.direction (x 2) * (spaceCoord u).1, D.length (x 2) * u 2)) =
        spaceCoord.symm (fderiv ℝ (Ψ.toFun 1) (spaceCoord x).1
          (D.direction (x 2) * (spaceCoord u).1), D.length (x 2) * u 2) := by
      rw [mfderiv_eq_fderiv, h7.fderiv]
      rfl
    have h9 := congrArg (fun L : Space →L[ℝ] Space => L (spaceCoord.symm
      (D.direction (x 2) * (spaceCoord u).1, D.length (x 2) * u 2)))
        (h2.symm.trans (h1.mfderiv_eq.trans h3))
    refine h9.trans ?_
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) D.slabChart (planeMap (Ψ.toFun 1) x)) h8
  · have h1 : G y = .refl ℝ Space :=
      hG.eq_refl y fun ⟨x, hx, hxy⟩ => he ⟨x, ⟨hx.1, hx.2.trans_lt hε'⟩, hxy⟩
    have h2 : D.twist Ψ y = y := D.isSlabChart.slabTwist_of_notMem hoff he
    rw [h1]
    have h3 : D.twist Ψ =ᶠ[𝓝 y] id := D.isSlabChart.slabTwist_eventuallyEq hh
      (isCompact_movedPart n) D.movedPart_subset hoff (by linarith) he
    have h4 : (mfderiv (𝓡 3) (𝓡 3) (D.twist Ψ) y : Space →L[ℝ] Space) = .id ℝ Space :=
      h3.mfderiv_eq.trans mfderiv_id
    exact (DFunLike.congr_fun h4 (D.frame y v)).trans (hfr _ _ h2).symm

end TrivialBookDiagram

end FurtherProofs.KuperbergHennings
