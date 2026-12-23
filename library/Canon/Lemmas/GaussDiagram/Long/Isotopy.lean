/-
Isotopic long knots have Gauss diagrams joined by Reidemeister moves.
-/
import Canon.Lemmas.GaussDiagram.Formula.DiagramCode
import Canon.Lemmas.GaussDiagram.Long.Perturbation
import Canon.Lemmas.Reidemeister.PlaneLines

/-!
# The Gauss diagrams of isotopic long knots

The double points of the projection of a long knot have their parameters in a bounded interval,
and along an isotopy one interval serves for all times.  Scaled to `[-1, 1]`, the isotopy is one
of curves on a short interval, so the Gauss diagrams of its ends are joined by Reidemeister moves
which avoid the basepoint.

## Main results

* `Knot.LongKnot.HasGaussDiagram.hasCode`: a Gauss diagram is the code of the crossing data.
* `Knot.LongKnot.eqvGen_isReidemeisterMove_of_isotopic`: isotopic regular long knots have Gauss
  diagrams joined by moves.
* `Knot.LongKnot.ofDiagram_eq_of_isotopic`: their long virtual knots are equal.
-/

open Set
open scoped ContDiff
open Diagram (vertProj vertProjL planeDet)

noncomputable section

namespace Knot.LongKnot

open LongLine (shadow crossAt posAt)

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {K : LongKnot} {c u : ℝ}

/-- The shadow of a scaled long knot is the scaled projection. -/
theorem shadow_eq_proj (hF : ∀ t, F u t = K (c * t)) (t : ℝ) : shadow F u t = K.proj (c * t) := by
  simp only [shadow, proj, hF]

/-- Scaling the parameter scales the velocity of the projection. -/
theorem deriv_shadow_eq (hF : ∀ t, F u t = K (c * t)) (t : ℝ) :
    deriv (shadow F u) t = c • deriv K.proj (c * t) := by
  rw [show shadow F u = fun x => K.proj (c * x) from funext (shadow_eq_proj hF),
    deriv_comp_mul_left]

/-- A positive factor does not change whether a crossing is positive. -/
theorem posAt_iff (hF : ∀ t, F u t = K (c * t)) (hc : 0 < c) (s t : ℝ) :
    posAt F u s t ↔ 0 < planeDet (deriv K.proj (c * s)) (deriv K.proj (c * t)) := by
  rw [posAt, deriv_shadow_eq hF, deriv_shadow_eq hF, Reidemeister.planeDet_smul_left,
    Reidemeister.planeDet_smul_right, mul_pos_iff_of_pos_left hc, mul_pos_iff_of_pos_left hc]

/-- The crossings of the scaled curve in an interval which holds all of them are the crossings of
the long knot. -/
theorem crossAt_iff (hF : ∀ t, F u t = K (c * t)) (hc : 0 < c) {a b : ℝ}
    (hdom : ∀ s t, s ≠ t → K.proj s = K.proj t → s / c ∈ Icc a b) (s t : ℝ) :
    crossAt F a b u s t ↔ K.Crossing (c * s) (c * t) := by
  simp only [crossAt, Crossing, shadow_eq_proj hF, hF]
  refine ⟨fun h => h.2.2, fun h => ?_⟩
  have hne : c * s ≠ c * t := Crossing.ne (K := K) h
  have e : ∀ x, c * x / c = x := fun x => mul_div_cancel_left₀ x hc.ne'
  exact ⟨e s ▸ hdom _ _ hne h.1, e t ▸ hdom _ _ hne.symm h.1.symm, h⟩

/-- A Gauss diagram is the code of the crossing data of the scaled curve. -/
theorem HasGaussDiagram.hasCode {G : BasedGaussDiagram} (h : K.HasGaussDiagram G)
    (hF : ∀ t, F u t = K (c * t)) (hc : 0 < c) {a b : ℝ}
    (hdom : ∀ s t, s ≠ t → K.proj s = K.proj t → s / c ∈ Icc a b) :
    G.HasCode (crossAt F a b u) (posAt F u) := by
  obtain ⟨w, ε, hr, hcode⟩ := (hasGaussDiagram_iff.1 h).2
  have hmul : ∀ x, c * (x / c) = x := fun x => mul_div_cancel₀ x hc.ne'
  refine (hcode.of_lt_iff (w' := fun x => w x / c) fun x y hxy =>
    div_lt_div_of_pos_right hxy hc).hasCode ⟨fun x y e => hr.injective ?_, fun k => ?_,
      fun k => ?_, fun s t hst => ?_⟩
  · rw [← hmul (w x), ← hmul (w y)]
    exact congrArg (c * ·) e
  · simpa [crossAt_iff hF hc hdom, hmul] using hr.isCrossing k
  · simpa [posAt_iff hF hc, hmul, Positive] using hr.sign_iff k
  · obtain ⟨k, h1, h2⟩ := hr.exists_eq _ _ ((crossAt_iff hF hc hdom s t).1 hst)
    exact ⟨k, by simp [h1, hc.ne'], by simp [h2, hc.ne']⟩

/-- The shadow of a regular long knot is in general position at a proper scaled time. -/
theorem IsRegular.isRegularTime {a b : ℝ} (hK : K.IsRegular) (hF : ∀ t, F u t = K (c * t))
    (hc : 0 < c) (hp : LongLine.IsProperTime F a b u) : LongLine.IsRegularTime F a b u := by
  refine ⟨hp, fun t _ => ?_, fun s t hst => ?_, fun s _ t _ r _ h1 h2 => ?_⟩
  · rw [deriv_shadow_eq hF]
    exact smul_ne_zero hc.ne' (hK.1 _)
  · rw [deriv_shadow_eq hF, deriv_shadow_eq hF, Reidemeister.planeDet_smul_left,
      Reidemeister.planeDet_smul_right]
    refine mul_ne_zero hc.ne' (mul_ne_zero hc.ne' (Diagram.planeDet_ne_zero_of_linearIndependent ?_))
    refine hK.2.1 _ _ (fun e => hst.ne (mul_left_cancel₀ hc.ne' e)) ?_
    rw [← shadow_eq_proj hF, ← shadow_eq_proj hF]
    exact hst.2.2.1
  · simp only [shadow_eq_proj hF] at h1 h2
    rcases hK.2.2 _ _ _ h1 h2 with h | h | h
    exacts [Or.inl (mul_left_cancel₀ hc.ne' h), Or.inr (Or.inl (mul_left_cancel₀ hc.ne' h)),
      Or.inr (Or.inr (mul_left_cancel₀ hc.ne' h))]

/-- Along an isotopy one bounded interval contains the parameters of all the double points and
all the critical points of the projections. -/
theorem exists_bound {F : ℝ → LongKnot} (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {R : ℝ}
    (hR : ∀ u t, R ≤ |t| → F u t = line t) :
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ s t, s ≠ t → (F u).proj s = (F u).proj t → |s| < M) ∧
        ∀ t, deriv (F u).proj t = 0 → |t| < M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R)
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp hF.continuous).continuousOn)
  have hline : ∀ u t, R ≤ |t| → (F u).proj t 0 = t := fun u t ht => by
    simp [proj, hR u t ht, line, vertProj]
  refine ⟨max (max R B) 0 + 1, by positivity, fun u hu => ⟨fun s t hne heq => ?_, fun t h0 => ?_⟩⟩
  · by_contra hge
    push Not at hge
    have h1 : R < |s| := by linarith [le_max_left (max R B) 0, le_max_left R B]
    have es := hline u s h1.le
    rcases le_or_gt R |t| with ht | ht
    · exact hne (by rw [← es, heq, hline u t ht])
    · have := hB (u, t) ⟨hu, abs_le.1 ht.le⟩
      simp only [Function.comp_apply, Real.norm_eq_abs] at this
      have e : (EuclideanSpace.proj (0 : Fin 3)) (F u t) = s := by
        rw [← es, heq]
        simp [proj, vertProj]
      rw [e] at this
      linarith [le_max_left (max R B) 0, le_max_right R B]
  · by_contra hge
    push Not at hge
    have h1 : R < |t| := by linarith [le_max_left (max R B) 0, le_max_left R B]
    have h2 : (fun x => (F u).proj x 0) =ᶠ[nhds t] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h1] with x hx
      exact hline u x (le_of_lt hx)
    have hd : HasDerivAt (F u).proj (deriv (F u).proj t) t :=
      (((vertProjL.contDiff.comp (F u).contDiff').differentiable (by simp)) t).hasDerivAt
    have h3 : HasDerivAt (fun x => (F u).proj x 0) (deriv (F u).proj t 0) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd
    have h4 := h3.unique ((hasDerivAt_id t).congr_of_eventuallyEq h2)
    rw [h0] at h4
    simp at h4

/-- **Isotopic regular long knots have Gauss diagrams joined by Reidemeister moves.** -/
theorem eqvGen_isReidemeisterMove_of_isotopic {K K' : LongKnot} (h : K.Isotopic K')
    {G G' : BasedGaussDiagram} (hG : K.HasGaussDiagram G) (hG' : K'.HasGaussDiagram G') :
    Relation.EqvGen BasedGaussDiagram.IsReidemeisterMove G G' := by
  obtain ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩ := h
  obtain ⟨M, hM, hbound⟩ := exists_bound hF hR
  let H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => F u (M * t)
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2 :=
    hF.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hder : ∀ u t, deriv (H u) t ≠ 0 := fun u t => by
    rw [show H u = fun x => (F u).toFun (M * x) from rfl, deriv_comp_mul_left]
    exact smul_ne_zero hM.ne' ((F u).deriv_ne_zero' _)
  have hinj : ∀ u, Function.Injective (H u) := fun u s t e =>
    mul_left_cancel₀ hM.ne' ((F u).injective' e)
  have hmem : ∀ {x}, |M * x| < M → x ∈ Ioo (-1 : ℝ) 1 := fun {x} hx => by
    rw [abs_mul, abs_of_pos hM] at hx
    exact abs_lt.1 ((mul_lt_iff_lt_one_right hM).1 hx)
  have hp : ∀ u ∈ Icc (0 : ℝ) 1, LongLine.IsProperTime H (-1) 1 u := fun u hu =>
    ⟨(hinj u).injOn, fun s _ t _ h0 => by
      obtain ⟨hdbl, hcrit⟩ := hbound u hu
      rcases eq_or_ne s t with rfl | hne
      · rw [dslope_same, deriv_shadow_eq (K := F u) (c := M) (fun _ => rfl),
          smul_eq_zero_iff_right hM.ne'] at h0
        exact ⟨hmem (hcrit _ h0), hmem (hcrit _ h0)⟩
      · have heq := (LongLine.dslope_eq_zero_iff_of_ne hne).1 h0
        rw [shadow_eq_proj (K := F u) (c := M) (fun _ => rfl),
          shadow_eq_proj (K := F u) (c := M) (fun _ => rfl)] at heq
        have hne' : M * s ≠ M * t := fun e => hne (mul_left_cancel₀ hM.ne' e)
        exact ⟨hmem (hdbl _ _ hne' heq), hmem (hdbl _ _ hne'.symm heq.symm)⟩⟩
  have hdom : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, s ≠ t → (F u).proj s = (F u).proj t →
      s / M ∈ Icc (-1 : ℝ) 1 := fun u hu s t hne heq =>
    Ioo_subset_Icc_self (hmem (by rw [mul_div_cancel₀ s hM.ne']; exact (hbound u hu).1 s t hne heq))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  exact LongLine.eqvGen_of_isotopy hH hinj hder
    (by linarith [Real.two_le_pi]) hp
    (hG.1.isRegularTime (fun _ => rfl) hM (hp 0 h0))
    (hG'.1.isRegularTime (fun _ => rfl) hM (hp 1 h1))
    (hG.hasCode (fun _ => rfl) hM (hdom 0 h0)) (hG'.hasCode (fun _ => rfl) hM (hdom 1 h1))

/-- **The long virtual knot of a long knot is well defined.**  Isotopic regular long knots have
Gauss diagrams of one long virtual knot. -/
theorem ofDiagram_eq_of_isotopic {K K' : LongKnot} (h : K.Isotopic K') {G G' : BasedGaussDiagram}
    (hG : K.HasGaussDiagram G) (hG' : K'.HasGaussDiagram G') :
    Virtual.VirtualLongKnot.ofDiagram G = Virtual.VirtualLongKnot.ofDiagram G' :=
  Quot.eq.2 (eqvGen_isReidemeisterMove_of_isotopic h hG hG')

end Knot.LongKnot

end
