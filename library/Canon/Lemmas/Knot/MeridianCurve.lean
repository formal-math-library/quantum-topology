/-
The meridian of a tube as a curve on the boundary torus that bounds a disc in the tube.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.TorusGenerators
import Canon.Lemmas.Surface.SimpleLoopTorus
import Mathlib.Analysis.Complex.Isometry

/-!
# Meridians bound discs

A meridian of a knot is a simple closed curve on the boundary of a tubular neighbourhood that does
not contract there but bounds a disc in the neighbourhood.  At each point of the boundary torus of a
tube the classes of these curves are the meridian of the tube and its inverse.

## Main result

* `Knot.IsTube.exists_curve_bounding_disc_iff`
-/

open Metric Set Topology FundamentalGroup unitInterval

namespace Knot.IsTube

variable {M : Type*} [TopologicalSpace M] {K : Set M} {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- A simple closed curve on the boundary of the solid torus that does not contract there but bounds
a disc in the solid torus has the class of a meridian circle or its inverse. -/
theorem class_eq_of_disc {p : Circle × Circle} {γ : Path p p} (hγ : InjOn γ (Ico 0 1))
    (hn : ¬ γ.Homotopic (.refl p)) (D : C(closedBall (0 : ℂ) 1, Circle × closedBall (0 : ℂ) 1))
    (hD : ∀ (t : I) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Circle.exp (2 * Real.pi * t) →
      D z = torusInclusion (γ t)) :
    fromPath (.mk γ) = fromPath (.mk (torusMeridianLoop p)) ∨
      fromPath (.mk γ) = (fromPath (.mk (torusMeridianLoop p)))⁻¹ := by
  obtain ⟨c, hc⟩ := exists_circleMap γ
  obtain rfl : c 1 = p := by simpa using hc 0
  obtain rfl : circleLoop c = γ := Path.ext (funext hc)
  have hci : Function.Injective c := fun z w h => by
    have hex (z : Circle) : ∃ t ∈ Ico (0 : I) 1, Circle.exp (2 * Real.pi * t) = z := by
      obtain ⟨t, ht⟩ := exists_unitInterval_exp_eq z
      rcases eq_or_ne t 1 with rfl | h1
      · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by rw [← ht]; simp⟩
      · exact ⟨t, ⟨t.2.1, lt_of_le_of_ne t.2.2 h1⟩, ht⟩
    obtain ⟨s, hs, rfl⟩ := hex z
    obtain ⟨t, ht, rfl⟩ := hex w
    rw [hγ hs ht h]
  have h0 : Torus.loopClass c 0 = 0 := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    let ι : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩
    rw [Torus.loopClass_zero, Circle.degree_eq_zero_iff_nullhomotopic,
      show ContinuousMap.fst.comp c = (ContinuousMap.fst.comp D).comp ι from ?_]
    · exact ((id_nullhomotopic _).comp_left ι).comp_right _
    · ext1 z
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      exact (congrArg Prod.fst (hD t (ι _) rfl)).symm
  have h1 := Surface.SimpleLoop.isCoprime_loopClass_of_injective c hci fun h =>
    hn ((circleLoop_homotopic_refl_iff c).2 (Torus.loopClass_eq_zero_iff.1 h))
  rw [h0, isCoprime_zero_left, Int.isUnit_iff, Torus.loopClass_one] at h1
  have e := torus_eq_zpow_mul_zpow_torusEquiv (c 1).1 (c 1).2 (torusParallelLoop (c 1))
    (torusMeridianLoop (c 1)) (fun _ => rfl) (fun _ => rfl) (fromPath (.mk (circleLoop c)))
  have e1 : torusEquiv (c 1).1 (c 1).2 (fromPath (.mk (circleLoop c))) =
      (Multiplicative.ofAdd (Circle.degree (ContinuousMap.fst.comp c)),
        Multiplicative.ofAdd (Circle.degree (ContinuousMap.snd.comp c))) :=
    Prod.ext (Circle.fundamentalGroupEquiv_circleClass (ContinuousMap.fst.comp c))
      (Circle.fundamentalGroupEquiv_circleClass (ContinuousMap.snd.comp c))
  rw [e1, ← Torus.loopClass_zero, h0] at e
  rcases h1 with h1 | h1
  · exact .inl (by simpa [h1] using e)
  · exact .inr (by simpa [h1] using e)

/-- A meridian circle meets itself in its end point only. -/
theorem eq_or_of_torusMeridianLoop_eq {p : Circle × Circle} {s t : I}
    (h : torusMeridianLoop p s = torusMeridianLoop p t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  eq_or_of_exp_eq (mul_left_cancel (congrArg Prod.snd h))

/-- A meridian circle does not contract on the torus. -/
theorem not_homotopic_torusMeridianLoop (p : Circle × Circle) :
    ¬ (torusMeridianLoop p).Homotopic (.refl p) := fun h => by
  have e := (torusEquiv_apply_eq_iff (torusMeridianLoop p) ⟨fun _ => Complex.arg p.1, by fun_prop⟩
    ⟨fun t => Complex.arg p.2 + 2 * Real.pi * t, by fun_prop⟩ (fun t => Circle.exp_arg p.1)
    (fun t => (Circle.exp_add _ _).trans (congrArg (· * _) (Circle.exp_arg p.2))) 0 1).2 (by simp)
  rw [show Path.Homotopic.Quotient.mk (torusMeridianLoop p) = .mk (.refl p) from
    Quotient.sound h] at e
  exact absurd (congrArg (fun x => x.2.toAdd) ((map_one (torusEquiv p.1 p.2)).symm.trans e))
    (by simp)

/-- The meridian disc at a point of the core, in coordinates turned or reflected. -/
theorem exists_disc (h : IsTube K ν) (x : Circle) (e : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ D : C(closedBall (0 : ℂ) 1, M), IsEmbedding D ∧ range D ⊆ range ν ∧
      ∀ z w : closedBall (0 : ℂ) 1, (w : ℂ) = e z → D z = ν (x, w) := by
  let E : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := e.toHomeomorph.subtype fun z => by simp
  exact ⟨⟨fun z => ν (x, E z), h.1.continuous.comp (by fun_prop)⟩,
    h.1.comp ((isEmbedding_prodMkRight x).comp E.isEmbedding),
    range_subset_iff.2 fun z => mem_range_self _,
    fun z w hw => congrArg (fun w => ν (x, w)) (Subtype.ext hw.symm)⟩

/-- **The meridians of the source.**  At a point of the boundary torus of a tube the classes of the
simple closed curves on the torus that do not contract there but bound a disc in the tube are the
meridian of the tube and its inverse. -/
theorem exists_curve_bounding_disc_iff (h : IsTube K ν) {p : Circle × Circle}
    {g : FundamentalGroup ↥Kᶜ (h.boundaryTorus p)} :
    (∃ γ : Path p p, InjOn γ (Ico 0 1) ∧ ¬ γ.Homotopic (.refl p) ∧
      (∃ D : C(closedBall (0 : ℂ) 1, M), IsEmbedding D ∧ range D ⊆ range ν ∧
        ∀ (t : I) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Circle.exp (2 * Real.pi * t) →
          D z = h.boundaryTorus (γ t)) ∧
      FundamentalGroup.map h.boundaryTorus p (fromPath (.mk γ)) = g) ↔
      g = h.meridian p ∨ g = (h.meridian p)⁻¹ := by
  constructor
  · rintro ⟨γ, hγ, hn, ⟨D, -, hDν, hD⟩, rfl⟩
    let D' : C(closedBall (0 : ℂ) 1, Circle × closedBall (0 : ℂ) 1) :=
      ⟨fun z => h.1.toHomeomorph.symm ⟨D z, hDν (mem_range_self z)⟩, by fun_prop⟩
    have hD' (z) : ν (D' z) = D z :=
      congrArg Subtype.val (h.1.toHomeomorph.apply_symm_apply ⟨D z, hDν (mem_range_self z)⟩)
    refine (class_eq_of_disc hγ hn D' fun t z hz => h.1.injective ((hD' z).trans (hD t z hz))).imp
      (fun e => congrArg _ e) fun e => ?_
    rw [e, map_inv]
    rfl
  · rintro (rfl | rfl)
    · obtain ⟨D, hD, hDν, hDe⟩ := h.exists_disc p.1 (rotation p.2)
      refine ⟨torusMeridianLoop p, fun s hs t ht hst => ?_, not_homotopic_torusMeridianLoop p,
        ⟨D, hD, hDν, fun t z hz => hDe z _ ?_⟩, rfl⟩
      · rcases eq_or_of_torusMeridianLoop_eq hst with h | ⟨-, h⟩ | ⟨h, -⟩
        exacts [h, (ht.2.ne h).elim, (hs.2.ne h).elim]
      · rw [rotation_apply, hz]
        rfl
    · obtain ⟨D, hD, hDν, hDe⟩ := h.exists_disc p.1 (Complex.conjLIE.trans (rotation p.2))
      refine ⟨(torusMeridianLoop p).symm, fun s hs t ht hst => ?_, fun hn => ?_,
        ⟨D, hD, hDν, fun t z hz => hDe z _ ?_⟩,
        map_inv (FundamentalGroup.map h.boundaryTorus p) (fromPath (.mk (torusMeridianLoop p)))⟩
      · rcases eq_or_of_torusMeridianLoop_eq hst with h | ⟨h, -⟩ | ⟨-, h⟩
        · exact unitInterval.symm_bijective.injective h
        · exact (hs.2.ne (by simpa using h)).elim
        · exact (ht.2.ne (by simpa using h)).elim
      · exact not_homotopic_torusMeridianLoop p (by simpa using hn.symm₂)
      · have e : Circle.exp (2 * Real.pi * (1 - t)) = (Circle.exp (2 * Real.pi * t))⁻¹ := by
          rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]
        rw [LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, hz, ← Circle.coe_inv_eq_conj,
          rotation_apply, ← e]
        rfl

end Knot.IsTube
