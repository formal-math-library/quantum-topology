/-
Paths of equations on a cylinder with a moving self-dual form.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.PathOrders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Basic

/-!
# Paths of equations with a moving form

One-forms on the slices of a cylinder, which depend on the time and on a parameter, are added to the
gradient. So the equation of the flow lines is one end of a path of equations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_family_of_forms`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable (D : SliceDatum)

/-- One-forms on the slices are self-dual forms on the cylinder. -/
theorem exists_linearMap_form : ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] PairSpace,
    (∀ a, (L a).fst 0 = 0 ∧ (L a).snd = 0) ∧ ∀ (a : ℝ → D.Slice → Fin 3 → ℝ) (p : ℝ × D.Slice),
      D.pathEquiv (0, fun t => (a t, 0)) p = L (a p.1 p.2) := by
  refine ⟨{ toFun := fun a => WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons 0 fun i => a i / 2), 0)
            map_add' := fun a b => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i =>
              Fin.cases (add_zero 0).symm (fun i => add_div _ _ _) i) (add_zero 0).symm)
            map_smul' := fun c a => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i =>
              Fin.cases (mul_zero c).symm (fun i => mul_div_assoc _ _ _) i) (smul_zero c).symm) },
    fun a => ⟨rfl, rfl⟩, fun a p => ?_⟩
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero p.2
  exact WithLp.ofLp_injective 2 (Prod.ext rfl ((hr _).trans (zero_mul _)))

/-- **Paths of equations with a moving form.** -/
theorem exists_family_of_forms {η : ℝ → ℝ → D.Slice → Fin 3 → ℝ}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × ℝ × D.Slice => η p.1 p.2.1 p.2.2) {R : ℝ} (hR : ∀ l t, R ≤ |t| → η l t = 0)
    (h0 : ∀ᶠ l in 𝓝 (-1 : ℝ), η l = 0) (h1 : ∀ᶠ l in 𝓝 (1 : ℝ), η l = η 1) :
    ∃ (P : D.spinc.Family (Unit × ℝ)) (F : D.spinc.Family Unit), D.isCylinder.IsOn P ∧
      D.isCylinder.IsOn F ∧ (∀ᶠ l in 𝓝 (-1 : ℝ), P.AgreesAt ((), l) (D.family Unit) ()) ∧
      (∀ᶠ l in 𝓝 (1 : ℝ), P.AgreesAt ((), l) F ()) ∧ ∀ l w, IsSmoothFamily w →
        ((P.problem fun _ _ => ()).equation (((), l), D.pathEquiv (0, w)) = 0 ↔ ∀ t,
          timeDeriv 1 w t =
            -(gradient D.isLocalFrameOn D.field D.perturbation (w t) + (η l t, 0))) := by
  obtain ⟨L, hL, hLη⟩ := D.exists_linearMap_form
  have hs (k : D.metric.cylinder.Index) :
      ContMDiffOn (𝓘(ℝ, Unit × ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, PairSpace) ∞
        (fun z : (Unit × ℝ) × ℝ × D.Slice =>
          D.spinc.targets.read k (fun p => L (η z.1.2 p.1 p.2)) z.2)
        (univ ×ˢ D.metric.cylinder.source k) := by
    have h2 (a : Fin 3 → ℝ) : D.spinc.targets.IsSmooth fun _ => L a := by
      have h3 := isSmooth_targets.2 ((isSmooth_pathEquiv (D := D)
        (w := (0, fun _ => (fun _ => a, 0)))).2 (contMDiff_const (c := (0, a, 0))))
      rwa [funext (hLη fun _ _ => a)] at h3
    have h3 : ContMDiff (𝓘(ℝ, Unit × ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun z : (Unit × ℝ) × ℝ × D.Slice => η z.1.2 z.2.1 z.2.2 :=
      hη.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    refine (contMDiffOn_finsetSum (t := Finset.univ) fun i _ =>
      (contMDiff_pi_space.1 h3 i).contMDiffOn.smul ((h2 (fun j => if i = j then 1 else 0) k).comp
        contMDiffOn_snd fun _ hz => hz.2)).congr fun z _ => ?_
    refine (congrArg (D.spinc.targets.turn k z.2) (L.pi_apply_eq_sum_univ _)).trans ?_
    simp only [map_sum, map_smul]
    rfl
  let P : D.spinc.Family (Unit × ℝ) :=
    { D.family (Unit × ℝ) with
      core := Icc (-R) R ×ˢ univ
      isCompact_core := isCompact_Icc.prod isCompact_univ
      metric_eq_one := fun _ _ _ => rfl
      form := fun l p => L (η l.2 p.1 p.2)
      contMDiffOn_form := hs
      isForm := fun l p => hL _
      form_eq_zero := fun l p hp => by
        have h2 : R ≤ |p.1| := by
          by_contra! h
          exact hp ⟨abs_le.1 h.le, mem_univ _⟩
        rw [hR _ _ h2, Pi.zero_apply, map_zero]
      support_subset := fun _ => .inr fun _ _ => rfl }
  have hP : D.isCylinder.IsOn P := by
    refine ⟨fun _ => rfl, fun _ => ⟨(), SpincBundle.Neck.isPerturbation_refl _⟩,
      fun _ => ⟨0, fun _ _ _ => rfl⟩, ?_⟩
    obtain ⟨r, hr⟩ := D.isAdapted_family (Unit × ℝ)
    refine ⟨max r R, fun k l v t y ht => ?_⟩
    refine Eq.trans (congrArg (· + _) ?_) (hr k l v t y ((le_max_left _ _).trans_lt ht))
    have h2 := (le_max_right _ _).trans_lt ht
    refine (congrArg L (congrFun (hR l.2 _ ?_) _)).trans (map_zero L)
    rcases k with k | k
    · have h3 : R < -1 * t := h2
      show R ≤ |t - 1|
      linarith [neg_le_abs (t - 1)]
    · have h3 : R < 1 * t := h2
      show R ≤ |t + 1|
      linarith [le_abs_self (t + 1)]
  refine ⟨P, P.comp (f := fun _ => ((), 1)) contDiff_const, hP, hP.comp contDiff_const, ?_, ?_,
    fun l w hw => ?_⟩
  · filter_upwards [h0] with l hl
    exact ⟨rfl, funext fun v => funext fun p => congrArg (· + _)
      ((congrArg (fun a => L (a p.1 p.2)) hl).trans (map_zero L))⟩
  · filter_upwards [h1] with l hl
    exact ⟨rfl, funext fun v => funext fun p => congrArg (· + _)
      (congrArg (fun a => L (a p.1 p.2)) hl)⟩
  have h2 := D.equation_pathEquiv (fun (_ : Unit × ℝ) _ => ()) ((), l) (c := 0) (z := w)
    (contMDiff_const.prodMk_space (hw.1.prodMk_space hw.2))
  have h3 : (P.problem fun _ _ => ()).equation (((), l), D.pathEquiv (0, w)) =
      D.pathEquiv (0, fun t => timeDeriv 1 w t +
        (gradient D.isLocalFrameOn D.field D.perturbation (w t) + (η l t, 0))) := by
    funext p
    have h4 : (P.problem fun _ _ => ()).equation (((), l), D.pathEquiv (0, w)) p =
        ((D.family (Unit × ℝ)).problem fun _ _ => ()).equation (((), l), D.pathEquiv (0, w)) p +
          D.pathEquiv (0, fun t => (η l t, 0)) p := by
      rw [hLη]
      show _ + (L _ + _) = _ + (0 + _) + L _
      rw [zero_add, add_assoc, add_comm (L _)]
      rfl
    rw [h4, h2]
    refine (toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero _ _ _ _ p).symm.trans
      (congrArg₂ (fun c z => toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero c z p)
        (add_zero 0) (funext fun t => ?_))
    change timeDeriv 1 w t + gradient D.isLocalFrameOn D.field D.perturbation (w t) +
      orbitDirection D.isLocalFrameOn D.field (w t) 0 + (η l t, 0) =
        timeDeriv 1 w t + (gradient D.isLocalFrameOn D.field D.perturbation (w t) + (η l t, 0))
    rw [orbitDirection_zero, add_zero, add_assoc]
  have h4 : D.pathEquiv (0, 0) = 0 := funext fun p => (hLη 0 p).trans (map_zero L)
  rw [h3, ← h4, D.pathEquiv.injective.eq_iff, Prod.mk.injEq, and_iff_right rfl, funext_iff]
  exact forall_congr' fun t => eq_neg_iff_add_eq_zero.symm

end FurtherProofs.MonopoleKnot.SliceDatum
