/-
Moving the critical values of a function on a smooth curve.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.SimpleCover
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Components
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Lift.Model
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelBase
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.FamilyData
import Canon.Lemmas.StableMappingClass.Moduli.Family.Trivialisation
import Canon.Lemmas.StableMappingClass.Recon.Framed.Family

/-!
# Moving the critical values

Let `f` be a simple cover of the sphere by a smooth curve `C`.  Discs at the critical points are cut
out and others glued in, on which the function is `z ^ 2` with another constant.  This gives a
holomorphic family of smooth curves over a ball, with functions that have the same poles at the
marks, in which the critical values are free.

## Main results

* `GromovWitten.IsSimpleCover.moved`: the function of a glued surface is a simple cover.
* `GromovWitten.IsSimpleCover.exists_family`: the family.
-/

open Set Metric Filter Topology Function
open StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n k : ℕ} {C : StableNodalCurve g n} {μ : Fin n → ℕ} {f : C.carrier → ℂ}
  {c : Fin k → C.carrier}

section Moved

variable {F : CoverDiscs C} {r : ℂ} {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
  (hC : C.nodes = 0) (hr : r ≠ 0)
  (hcrit : ∀ (j : Fin F.crit) (z : ℂ), ‖z‖ ≤ 2 → f ((F.coord (.inl (.inl j))).symm z) =
    f (F.center (.inl (.inl j))) + r ^ 2 * z ^ 2)
include hC hcrit

/-- On a model the function of the glued surface is the model function. -/
theorem coverFun_ofPiece (y : F.pieces w) :
    F.coverFun f r w hw (F.ofPiece w hw y) = F.piecesFun f r w y := by
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  by_cases hy : y ∈ (F.model w hw).V
  · rw [CoverDiscs.ofPiece, (F.model w hw).inr_of_mem hy]
    obtain ⟨p, hp⟩ := hy
    obtain ⟨e₁, e₂, e₃⟩ := to_fromPiece hw hp.1.1 hp.2
    change f (F.gluingInv w hw y : C.carrier) = _
    rw [F.gluingInv_eq w hw hp, CoverDiscs.piecesFun_eq hw hp.1]
    rcases p with j | ⟨k, b⟩
    · set u := (y : ℂ) - F.shift (.inl j)
      set z := fromPiece w (.inl j) u
      have h1 : 1 < ‖z‖ := e₃.symm ▸ hp.2
      rw [show fromSide w (.inl j) u = .inl j from rfl, hcrit j z (e₃.trans_le hp.1.2.le)]
      rw [show u = toPiece w (.inl j) z from e₂.symm]
      simp only [toPiece, CoverDiscs.pieceFun]
      rw [critRoot_sq (norm_crit_lt_sq hw j h1), neg_add_cancel_right]
    · exact isEmptyElim k
  · rw [CoverDiscs.ofPiece, (F.model w hw).inr_of_notMem hy]
    rfl

include hr

/-- **Moved critical values**: the function of the glued surface has the same poles, and its
critical values are moved. -/
theorem IsSimpleCover.moved
    (h : IsSimpleCover C.mark μ f fun j : Fin F.crit => F.center (.inl (.inl j)))
    (hm : w.2.2 = 0) :
    let _ := F.riemannSurface_carrier w hw
    (IsSimpleCover (F.markPoint w hw) μ (F.coverFun f r w hw) fun j =>
      F.specialPoint w hw (.inl j)) ∧
      ∀ j, F.coverFun f r w hw (F.specialPoint w hw (.inl j)) =
        f (F.center (.inl (.inl j))) + r ^ 2 * w.1 j := by
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  let _ := F.riemannSurface_carrier w hw
  obtain ⟨hl, hl'⟩ := F.isLocalDiffeomorph_ofCore_ofPiece w hw
  -- on the core nothing has changed
  have hord : ∀ (a : F.core) (v : ℂ), RiemannSurface.order (fun y => F.coverFun f r w hw y - v)
      (F.ofCore w hw a) = RiemannSurface.order (fun y => f y - v) (a : C.carrier) := fun a v =>
    (order_comp_isLocalDiffeomorphAt (hl a) _).symm.trans (order_comp_isLocalDiffeomorphAt
      (Manifold.isLocalDiffeomorph_subtype_val F.core a) fun y => f y - v)
  have hmark : ∀ i, ∃ a : F.core, (a : C.carrier) = C.mark i ∧
      F.markPoint w hw i = F.ofCore w hw a := fun i =>
    ⟨_, (congrArg (F.coord (.inr i)).symm (congrFun hm i)).trans (F.coord_mark i), rfl⟩
  have hmark' : ∀ a : F.core, (∀ i, F.markPoint w hw i ≠ F.ofCore w hw a) →
      ∀ i, C.mark i ≠ a := fun a ha i hi => by
    obtain ⟨b, hb, hb'⟩ := hmark i
    exact ha i (hb'.trans (congrArg _ (Subtype.ext (hb.trans hi))))
  have hcore : ∀ (a : F.core) j, F.center (.inl (.inl j)) ≠ a := fun a j hj =>
    CoverDiscs.center_notMem_core (.inl j) (hj ▸ a.2)
  -- on the models
  have hval : ∀ (j : Fin F.crit) (y : F.pieces w),
      (y : ℂ) - F.shift (.inl j) ∈ pieceDom w (.inl j) → ∀ᶠ v in 𝓝 (y : ℂ), F.piecesFun f r w v =
        f (F.center (.inl (.inl j))) + r ^ 2 * ((v - F.shift (.inl j)) ^ 2 + w.1 j) := by
    intro j y hy
    filter_upwards [((isOpen_pieceDom w (.inl j)).preimage
      (by fun_prop : Continuous fun v : ℂ => v - F.shift (.inl j))).mem_nhds hy] with v hv
    exact CoverDiscs.piecesFun_eq hw hv
  have hfun : F.coverFun f r w hw ∘ F.ofPiece w hw = F.piecesFun f r w ∘ Subtype.val :=
    funext fun v => coverFun_ofPiece hw hC hcrit v
  have hpiece : ∀ (j : Fin F.crit) (y : F.pieces w),
      (y : ℂ) - F.shift (.inl j) ∈ pieceDom w (.inl j) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F.coverFun f r w hw) (F.ofPiece w hw y) ∧
      ((y : ℂ) = F.shift (.inl j) → RiemannSurface.order (fun v => F.coverFun f r w hw v -
          F.coverFun f r w hw (F.ofPiece w hw y)) (F.ofPiece w hw y) = ((2 : ℤ) : WithTop ℤ) ∧
        F.coverFun f r w hw (F.ofPiece w hw y) = f (F.center (.inl (.inl j))) + r ^ 2 * w.1 j) ∧
      ((y : ℂ) ≠ F.shift (.inl j) → RiemannSurface.order (fun v => F.coverFun f r w hw v -
          F.coverFun f r w hw (F.ofPiece w hw y)) (F.ofPiece w hw y) = ((1 : ℤ) : WithTop ℤ)) := by
    intro j y hp
    have ho : RiemannSurface.order (fun v => F.coverFun f r w hw v - F.coverFun f r w hw
          (F.ofPiece w hw y)) (F.ofPiece w hw y) =
        RiemannSurface.order (fun v => F.piecesFun f r w v - F.piecesFun f r w y) (y : ℂ) := by
      rw [← order_comp_isLocalDiffeomorphAt (hl' y), ← order_comp_isLocalDiffeomorphAt
        (Manifold.isLocalDiffeomorph_subtype_val (F.pieces w) y)]
      refine congrArg (fun h => RiemannSurface.order h y) (funext fun v => ?_)
      simp only [comp_apply, coverFun_ofPiece hw hC hcrit]
    have hy := (hval j y hp).self_of_nhds
    refine ⟨mdifferentiableAt_of_comp (hl' y) (hfun.symm ▸
      (mdifferentiableAt_iff_differentiableAt.2 ?_).comp y
        ((contMDiff_subtype_val (n := ω)).mdifferentiableAt (by simp))), fun hu => ⟨?_, ?_⟩,
        fun hu => ?_⟩
    · refine DifferentiableAt.congr_of_eventuallyEq ?_ (hval j y hp)
      fun_prop
    · rw [ho]
      refine (ramification_eq_of_factor (G := F.piecesFun f r w) (g := fun _ => r ^ 2) (m := 2)
        analyticAt_const (pow_ne_zero 2 hr) ?_).1
      filter_upwards [hval j y hp] with v hv
      rw [hv, hy, hu]
      ring
    · rw [coverFun_ofPiece hw hC hcrit, hy, hu]
      ring
    · rw [ho]
      refine (ramification_eq_of_factor (G := F.piecesFun f r w)
        (g := fun v => r ^ 2 * (v - F.shift (.inl j) + (y - F.shift (.inl j)))) (m := 1)
        (by fun_prop) ?_ ?_).1
      · exact mul_ne_zero (pow_ne_zero 2 hr) (by simpa [← two_mul] using sub_ne_zero.2 hu)
      · filter_upwards [hval j y hp] with v hv
        rw [hv, hy]
        ring
  have hspec (j : Fin F.crit) : (F.specialPiece w hw (.inl j) : ℂ) = F.shift (.inl j) := by
    simp [CoverDiscs.specialPiece, CoverDiscs.specialValue, pieceSource]
  have hcv := fun j => (hpiece j (F.specialPiece w hw (.inl j)) (by
    rw [hspec, sub_self]
    exact (CoverDiscs.specialValue_mem hw (F := F) (.inl j)).1)).2.1 (hspec j)
  refine ⟨⟨h.pos, ?_, ?_, ?_, fun j => (hcv j).1, ?_⟩, fun j => (hcv j).2⟩
  · exact fun j j' hj => Sum.inl_injective (F.specialPoint_injective w hw hj)
  · intro x hx
    obtain ⟨a | y, rfl⟩ := (F.model w hw).surjective_proj x
    · change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) _ (F.ofCore w hw a)
      exact mdifferentiableAt_of_comp (hl a) ((h.mdifferentiableAt _ (hmark' a hx)).comp a
        ((contMDiff_subtype_val (n := ω)).mdifferentiableAt (by simp)))
    · obtain ⟨j | ⟨k, b⟩, hp⟩ := mem_iUnion.1 y.2
      exacts [(hpiece j y hp).1, isEmptyElim k]
  · intro i
    obtain ⟨a, ha, ha'⟩ := hmark i
    have h0 := hord a 0
    simp only [sub_zero] at h0
    rw [ha', h0, ha]
    exact h.order_mark i
  · intro x hx hx'
    obtain ⟨a | y, rfl⟩ := (F.model w hw).surjective_proj x
    · exact (hord a (f a)).trans (h.order_eq_one _ (hmark' a hx) (hcore a))
    · obtain ⟨j | ⟨k, b⟩, hp⟩ := mem_iUnion.1 y.2
      · exact (hpiece j y hp).2.2 fun hy => hx' j
          (congrArg (F.ofPiece w hw) (Subtype.ext ((hspec j).trans hy.symm)))
      · exact isEmptyElim k

end Moved

/-- The parameters that move the critical values alone. -/
def critParam (F : CoverDiscs C) (ε : ℂ) (b : Fin F.crit → ℂ) : Param F.crit C.nodes n :=
  (ε • b, 0, 0)

/-- They are small. -/
theorem norm_critParam_lt (F : CoverDiscs C) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 8) {b : Fin F.crit → ℂ}
    (hb : b ∈ ball (0 : Fin F.crit → ℂ) 1) : ‖critParam F ε b‖ < 1 / 8 := by
  have h1 : ‖critParam F ε b‖ = ‖ε‖ * ‖b‖ := by
    simp [critParam, Prod.norm_def, norm_smul]
    positivity
  rw [h1]
  rcases eq_or_ne ε 0 with rfl | h0
  · simp
  · have := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hb) (norm_pos_iff.2 h0)
    linarith

/-- Near zero the glued surfaces are homeomorphic to the curve. -/
theorem exists_homeomorph_carrier (hC : C.nodes = 0) (F : CoverDiscs C) :
    ∃ δ > (0 : ℝ), ∀ (b : Fin F.crit → ℂ), ‖b‖ < δ → ∀ hw : ‖critParam F (1 / 8) b‖ < 1 / 8,
      Nonempty (F.Carrier (critParam F (1 / 8) b) hw ≃ₜ C.carrier) := by
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  have hw : ∀ b : ball (0 : Fin F.crit → ℂ) 1, ‖critParam F (1 / 8) (b : Fin F.crit → ℂ)‖ < 1 / 8 :=
    fun b => norm_critParam_lt F (by norm_num) b.2
  obtain ⟨E, _, _, _, _, π, i, φ, hπ, hsurj, hK, hi, -⟩ := F.exists_familyData
    (w := critParam F (1 / 8)) (by unfold critParam; fun_prop) (fun _ _ => isEmptyElim) hw
  let X : ball (0 : Fin F.crit → ℂ) 1 → Type := fun b => F.Carrier _ (hw b)
  have _ : ∀ b, RiemannSurface (X b) := fun b => F.riemannSurface_carrier _ (hw b)
  have : ∀ b, CompactSpace (X b) := fun b => F.compactSpace_carrier _ (hw b)
  have : ∀ b, Nonempty (X b) := fun b => ⟨F.ofPiece _ (hw b) (F.somePiece _ (hw b))⟩
  obtain ⟨_, _, _, -, -, -, h⟩ := exists_trivialisation (σ := Empty) (V := Fin (F.crit + 1) → ℂ)
    (B := ball (0 : Fin F.crit → ℂ) 1) (X := X) (i := i) (pt := fun b => (b : Fin F.crit → ℂ))
    (b₀ := 0) (R := 1 / 2) (π := π)
    (s := isEmptyElim) (q := fun _ => isEmptyElim) (by norm_num) hπ (by simp) (fun x _ => hsurj x)
    (hK _ (isCompact_closedBall _ _) (closedBall_subset_ball (by norm_num))) isEmptyElim
    (fun a => a.elim) (fun b => ⟨(hi b).1, (hi b).2.1, (hi b).2.2.1, (hi b).2.2.2.1, isEmptyElim⟩)
    (b₁ := ⟨0, mem_ball_self one_pos⟩) rfl
  obtain ⟨δ, hδ, h⟩ := h 1 one_pos
  refine ⟨min δ 1, lt_min hδ one_pos, fun b hb hb' => ?_⟩
  obtain ⟨e, -⟩ := h ⟨b, mem_ball_zero_iff.2 (hb.trans_le (min_le_right _ _))⟩
    (mem_ball_zero_iff.2 (hb.trans_le (min_le_left _ _)))
  have h0 : critParam F (1 / 8) 0 = 0 := by simp [critParam]
  have key : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), w = 0 →
      Nonempty (F.Carrier w hw ≃ₜ C.carrier) := by
    rintro w hw rfl
    exact ⟨F.baseHomeomorph⟩
  exact (key _ _ h0).map fun e' => e.trans e'


/-- On the fibres the function of the total space is that of the glued surfaces. -/
theorem totalFun_totalIncl {d : ℕ} {F : CoverDiscs C} {r : ℂ}
    {w : (Fin d → ℂ) → Param F.crit C.nodes n} (hw : F.IsSmoothingFamily w) (hC : C.nodes = 0)
    (hcrit : ∀ (j : Fin F.crit) (z : ℂ), ‖z‖ ≤ 2 → f ((F.coord (.inl (.inl j))).symm z) =
      f (F.center (.inl (.inl j))) + r ^ 2 * z ^ 2)
    (b : unitBall d) (p : F.Carrier (w b) (hw.norm_lt _ b.2)) :
    F.totalFun f r hw (F.totalIncl hw b p) = F.coverFun f r (w b) (hw.norm_lt _ b.2) p := by
  obtain ⟨a | y, rfl⟩ := (F.model (w b) (hw.norm_lt _ b.2)).surjective_proj p
  · exact CoverDiscs.totalFun_inl hw (b, a)
  · have h := coverFun_ofPiece (hw.norm_lt _ b.2) hC hcrit y
    show F.totalFun f r hw (F.toTotal hw (F.fibreIncl hw b (F.ofPiece (w b) _ y))) =
      F.coverFun f r (w b) _ (F.ofPiece (w b) _ y)
    by_cases hy : y ∈ (F.model (w b) (hw.norm_lt _ b.2)).V
    · rw [show F.ofPiece (w b) (hw.norm_lt _ b.2) y =
          (F.model (w b) (hw.norm_lt _ b.2)).inl (F.gluingInv (w b) (hw.norm_lt _ b.2) y) from
        (F.model (w b) _).inr_of_mem hy]
      exact CoverDiscs.totalFun_inl hw _
    · rw [h, F.fibreIncl_ofPiece hw b y, CoverDiscs.totalFun, Equiv.symm_apply_apply,
        (F.family hw).inr_of_notMem (y := ⟨(b, (y : ℂ)), y.2⟩) hy]
      rfl

/-- The function of the total space is continuous where the one of the curve is, and in the glued
discs. -/
theorem continuousAt_totalFun {d : ℕ} {F : CoverDiscs C} {r : ℂ}
    {w : (Fin d → ℂ) → Param F.crit C.nodes n} (hw : F.IsSmoothingFamily w) (hC : C.nodes = 0)
    (hcrit : ∀ (j : Fin F.crit) (z : ℂ), ‖z‖ ≤ 2 → f ((F.coord (.inl (.inl j))).symm z) =
      f (F.center (.inl (.inl j))) + r ^ 2 * z ^ 2)
    (b : unitBall d) (p : F.Carrier (w b) (hw.norm_lt _ b.2))
    (hp : ∀ a : F.core, F.ofCore _ _ a = p → ContinuousAt f a) :
    ContinuousAt (F.totalFun f r hw) (F.totalIncl hw b p) := by
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  have hT : IsOpenEmbedding (F.toTotal hw) := (Homeomorph.mk (F.toTotal hw)
    (F.contMDiff_toTotal hw).1.continuous (F.contMDiff_toTotal hw).2.continuous).isOpenEmbedding
  obtain ⟨a | y, rfl⟩ := (F.model (w b) (hw.norm_lt _ b.2)).surjective_proj p
  · refine ((hT.comp (F.family hw).isOpenEmbedding_inl).continuousAt_iff (x := (b, a))).1 ?_
    have hcomp : F.totalFun f r hw ∘ (F.toTotal hw ∘ (F.family hw).inl) = fun p => f p.2 :=
      funext fun p => CoverDiscs.totalFun_inl hw p
    rw [hcomp]
    exact (hp a rfl).comp (f := fun p : unitBall d × F.core => (p.2 : C.carrier))
      (continuous_subtype_val.comp continuous_snd).continuousAt
  · show ContinuousAt _ (F.toTotal hw (F.fibreIncl hw b (F.ofPiece (w b) _ y)))
    rw [F.fibreIncl_ofPiece hw b y]
    refine ((hT.comp (F.family hw).isOpenEmbedding_inr).continuousAt_iff
      (x := ⟨(b, (y : ℂ)), y.2⟩)).1 ?_
    obtain ⟨j | ⟨k, c⟩, hq⟩ := mem_iUnion.1 y.2
    · have hc : Continuous fun z : F.familyPieces hw =>
          ((z.1.1 : Fin d → ℂ), z.1.2 - F.shift (.inl j)) := by fun_prop
      have hwc : ContinuousAt (fun z : F.familyPieces hw => w z.1.1) ⟨(b, (y : ℂ)), y.2⟩ :=
        ContinuousAt.comp (g := w) (hw.analyticAt _ b.2).continuousAt (by fun_prop)
      have hlim : ContinuousAt (fun z : F.familyPieces hw => f (F.center (.inl (.inl j))) +
          r ^ 2 * ((z.1.2 - F.shift (.inl j)) ^ 2 + (w z.1.1).1 j)) ⟨(b, (y : ℂ)), y.2⟩ :=
        (((hc.snd.continuousAt.pow 2).add
          (continuousAt_pi.1 hwc.fst j)).const_mul _).const_add _
      refine hlim.congr ?_
      filter_upwards [hc.continuousAt.eventually (eventually_mem_pieceDom (hw.analyticAt _ b.2)
        (hw.eventually_sameNodes F b.2) (.inl j) hq)] with z hz
      have h := totalFun_totalIncl hw hC hcrit z.1.1 (F.ofPiece _ (hw.norm_lt _ z.1.1.2)
        ⟨z.1.2, z.2⟩)
      rw [CoverDiscs.totalIncl, F.fibreIncl_ofPiece hw, coverFun_ofPiece _ hC hcrit] at h
      exact (h.trans (CoverDiscs.piecesFun_eq (hw.norm_lt _ z.1.1.2) hz)).symm
    · exact isEmptyElim k

/-- At the parameter zero the glued surface is the curve, with its function. -/
theorem exists_biholomorph_base {F : CoverDiscs C} {r : ℂ} (hC : C.nodes = 0)
    (hcrit : ∀ (j : Fin F.crit) (z : ℂ), ‖z‖ ≤ 2 → f ((F.coord (.inl (.inl j))).symm z) =
      f (F.center (.inl (.inl j))) + r ^ 2 * z ^ 2) {w : Param F.crit C.nodes n} (h0 : w = 0)
    (hw : ‖w‖ < 1 / 8) :
    let _ := F.riemannSurface_carrier w hw
    ∃ e : RiemannSurface.Biholomorph C.carrier (F.Carrier w hw),
      (∀ x : F.core, e.toEquiv x = F.ofCore w hw x) ∧
      ∀ x, F.coverFun f r w hw (e.toEquiv x) = f x := by
  subst h0
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  let _ := F.riemannSurface_carrier 0 hw
  obtain ⟨e, he⟩ := exists_biholomorph_of_bijective F.mdifferentiable_baseMap
    F.baseHomeomorph.isOpenEmbedding F.baseHomeomorph.bijective
  have he' : ∀ y, e.toEquiv y = F.baseMap hw y := fun y => congrFun he y
  refine ⟨biholSymm e, fun x => e.toEquiv.symm_apply_eq.2 ?_, fun x => ?_⟩
  · rw [he', F.baseMap_ofCore]
  obtain ⟨y, rfl⟩ := e.toEquiv.surjective x
  refine (congrArg _ (e.toEquiv.symm_apply_apply y)).trans ?_
  rw [he']
  rcases F.exists_patch 0 hw y with ⟨j | ⟨k, b⟩, u, hu, rfl⟩ | ⟨x, hx, -, rfl⟩
  · rw [F.baseMap_piecePatch hu, F.piecePatch_apply 0 hw hu, coverFun_ofPiece hw hC hcrit,
      CoverDiscs.piecesFun_eq hw (p := .inl j) (by simpa using hu), hcrit j u (by
        rw [F.pieceDom_zero] at hu
        exact (mem_ball_zero_iff.1 hu).le)]
    simp [CoverDiscs.pieceFun]
  · exact isEmptyElim k
  · rw [F.corePatch_apply 0 hw hx, F.baseMap_ofCore]
    rfl

/-- **Curves with moved critical values.** -/
theorem IsSimpleCover.exists_family (h : IsSimpleCover C.mark μ f c) (hC : C.nodes = 0)
    (hg : 2 < 2 * g + n) (hk : 0 < k) :
    ∃ (ε : ℂ) (B : BallFamilyData g n k) (G : B.total → ℂ)
      (c' : ∀ b, Fin k → (B.curve b).carrier)
      (e₀ : RiemannSurface.Biholomorph C.carrier (B.curve (ballCentre k)).carrier), ε ≠ 0 ∧
      IsNodalIso C (B.curve (ballCentre k)) e₀ ∧ (∀ x, G (B.incl _ (e₀.toEquiv x)) = f x) ∧
      (∀ x, (∀ j, C.mark j ≠ x) → ContinuousAt G (B.incl _ (e₀.toEquiv x))) ∧
      ∀ b, IsSimpleCover (B.curve b).mark μ (G ∘ B.incl b) (c' b) ∧
        ∀ j, G (B.incl b (c' b j)) = f (c j) + ε * (b : Fin k → ℂ) j := by
  obtain ⟨F, rfl, r, hr, hc, hcrit⟩ := h.exists_discs hC hk
  obtain rfl : c = fun j => F.center (.inl (.inl j)) := funext fun j => (hc j).symm
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  obtain ⟨δ, hδ, hhom⟩ := exists_homeomorph_carrier hC F
  obtain ⟨η, hη, hη1, hηδ⟩ : ∃ η > (0 : ℝ), η ≤ 1 ∧ η ≤ δ :=
    ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, min_le_left _ _⟩
  set w : (Fin F.crit → ℂ) → Param F.crit C.nodes n := fun b => critParam F (1 / 8) ((η : ℂ) • b)
  have hsmall : ∀ b ∈ unitBall F.crit, ‖(η : ℂ) • b‖ < η := fun b hb => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact mul_lt_of_lt_one_right hη (mem_ball_zero_iff.1 hb)
  have hs : F.IsSmoothingFamily w := by
    refine ⟨analyticOnNhd_of_differentiableOn isOpen_ball ?_, fun b hb =>
      norm_critParam_lt F (by norm_num) (mem_ball_zero_iff.2 ((hsmall b hb).trans_le hη1)),
      fun _ _ => isEmptyElim⟩
    simp only [w, critParam]
    fun_prop
  let X : BallBase F.crit → Type := fun b => F.Carrier (w b) (hs.norm_lt _ b.2)
  let _ : ∀ b, RiemannSurface (X b) := fun b => F.riemannSurface_carrier _ (hs.norm_lt _ b.2)
  have hcurve : ∀ b : BallBase F.crit, ∃ (D : StableNodalCurve g n)
      (e : RiemannSurface.Biholomorph (X b) D.carrier), D.nodes = 0 ∧
        ∀ j, D.mark j = e.toEquiv (F.markPoint (w b) (hs.norm_lt _ b.2) j) := fun b => by
    have : CompactSpace (X b) := F.compactSpace_carrier _ (hs.norm_lt _ b.2)
    obtain ⟨φ⟩ := hhom _ ((hsmall b b.2).trans_le hηδ) (hs.norm_lt _ b.2)
    have : ConnectedSpace (X b) := φ.symm.surjective.connectedSpace φ.symm.continuous
    exact exists_smooth_of_connected ((genus_eq_of_homeomorph φ).trans
      (genus_carrier_of_nodes_eq_zero hC)) hg _ (CoverDiscs.markPoint_injective _)
  choose D e hD hmark using hcurve
  have := F.t2Space_family hs
  have hproj : ∀ (b : BallBase F.crit) x,
      F.totalProj hs (F.totalIncl hs b x) = (b : Fin F.crit → ℂ) := fun b x =>
    (F.range_totalIncl hs b).subset (mem_range_self x)
  let B : BallFamilyData g n F.crit :=
    { curve := D
      nodes_eq := hD
      total := F.TotalSpace hs
      isManifold := F.isManifold_totalSpace hs
      proj := F.totalProj hs
      sect := F.markSection hs
      incl := fun b x => F.totalIncl hs b ((e b).toEquiv.symm x)
      range_proj := range_subset_iff.2 fun x => F.familyProj_mem hs _
      mdifferentiable_proj := (F.contMDiff_totalProj hs).mdifferentiable (by simp)
      surjective_mfderiv := F.surjective_mfderiv_totalProj hs
      isCompact_preimage := fun K hK hKb => F.isCompact_totalProj_preimage hs hK hKb
      isSection_sect := fun j => ⟨((F.contMDiffOn_sections hs).2 j).mdifferentiableOn (by simp),
        fun b hb => (congrArg _ (F.markSection_eq hs j ⟨b, hb⟩)).trans (hproj ⟨b, hb⟩ _)⟩
      isFibre_incl := fun b => by
        have hi := (F.contMDiff_totalIncl hs b).mdifferentiable (n := ω) (by simp)
        refine ⟨hi.comp (e b).mdifferentiable_invFun,
          (F.injective_totalIncl hs b).comp (e b).toEquiv.symm.injective, fun x => ?_, ?_,
          fun j => ?_⟩
        · have hx := (hi _).hasMFDerivAt.comp x ((e b).mdifferentiable_invFun x).hasMFDerivAt
          rw [show mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (F.crit + 1) → ℂ)
            (fun x => F.totalIncl hs b ((e b).toEquiv.symm x)) x = _ from hx.mfderiv]
          exact (F.injective_mfderiv_totalIncl hs b _).comp <| injective_mfderiv_of_leftInverse
            ((e b).mdifferentiable_toFun _) ((e b).mdifferentiable_invFun x)
            (Eventually.of_forall (e b).toEquiv.apply_symm_apply)
        · exact ((e b).toEquiv.symm.surjective.range_comp _).trans (F.range_totalIncl hs b)
        · rw [hmark, Equiv.symm_apply_apply, F.markSection_eq hs j b] }
  let z := ballCentre F.crit
  have hw0 : w z = 0 := by simp [w, critParam, z]
  obtain ⟨a, ha, haf⟩ := exists_biholomorph_base hC hcrit hw0 (hs.norm_lt _ z.2)
  have hG : ∀ b x, F.totalFun f r hs (B.incl b x) =
      F.coverFun f r (w b) (hs.norm_lt _ b.2) ((e b).toEquiv.symm x) := fun b x =>
    totalFun_totalIncl hs hC hcrit b _
  have hmem : ∀ j, C.mark j ∈ F.core := fun j => F.coord_mark j ▸
    (F.symm_mem_core_iff (s := .inr j) (z := 0) (by simp)).2 fun h => by simp at h
  have hmk : ∀ b : BallBase F.crit, ∀ j, F.markPoint (w b) (hs.norm_lt _ b.2) j =
      F.ofCore (w b) (hs.norm_lt _ b.2) ⟨C.mark j, hmem j⟩ := fun b j =>
    congrArg (F.ofCore (w b) (hs.norm_lt _ b.2)) (Subtype.ext (F.coord_mark j))
  have hez : ∀ x, B.incl z ((biholTrans a (e z)).toEquiv x) = F.totalIncl hs z (a.toEquiv x) :=
    fun x => congrArg (F.totalIncl hs z) ((e z).toEquiv.symm_apply_apply _)
  refine ⟨r ^ 2 * (η / 8), B, F.totalFun f r hs,
    fun b j => (e b).toEquiv (F.specialPoint _ (hs.norm_lt _ b.2) (.inl j)),
    biholTrans a (e z), ?_, ⟨?_, fun j => ?_⟩, fun x => ?_, fun x hx => ?_, fun b => ?_⟩
  · have : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
    exact mul_ne_zero (pow_ne_zero 2 hr) (by simpa using this)
  · rw [nodePairs_eq_empty hC, nodePairs_eq_empty (hD _), image_empty]
  · exact (hmark z j).trans (congrArg _ ((hmk z j).trans (ha ⟨_, hmem j⟩).symm))
  · rw [hez, totalFun_totalIncl hs hC hcrit z, haf]
  · rw [hez]
    refine continuousAt_totalFun hs hC hcrit z _ fun y hy => (h.mdifferentiableAt y
      fun j hj => hx j ?_).continuousAt
    exact hj.trans (a.toEquiv.injective ((ha y).trans hy))
  · obtain ⟨h1, h2⟩ := h.moved (hs.norm_lt _ b.2) hC hr hcrit rfl
    refine ⟨IsSimpleCover.of_comp (e b) (m := F.markPoint _ (hs.norm_lt _ b.2)) ?_ (hmark b),
      fun j => ?_⟩
    · convert h1 using 1
      exact funext fun x => (hG b _).trans (congrArg _ ((e b).toEquiv.symm_apply_apply x))
    · rw [hG b, Equiv.symm_apply_apply, h2]
      simp only [w, critParam, Pi.smul_apply, smul_eq_mul]
      ring

end GromovWitten
