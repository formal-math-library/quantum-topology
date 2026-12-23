/-
The limit of tori with large modulus and two near marks.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.CuspPlumbing
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Images
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.PointedTorus
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Presented
import Canon.Lemmas.StableMappingClass.Recon.Pinching.MovingPoint

/-!
# The limit of tori with two near marks

As the imaginary part of the modulus tends to infinity and the third mark to the second, a real
number which is not an integer, the tori with three marks converge.  Without the third mark the
limit is a sphere with a node, which is not glued of two curves.

## Main results

* `GromovWitten.exists_presented_cusp`: the limit curve.
* `GromovWitten.exists_tendsto_mk_isPointedTorus`: convergence.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A sphere with distinct points as marks. -/
theorem exists_presented_sphere {n : ℕ} (hn : 2 < n) {m : Fin n → OnePoint ℂ} (hm : Injective m) :
    ∃ C : StableNodalCurve 0 n, IsPresented C ∅ m := by
  obtain ⟨C, e, hC, hme⟩ := exists_smooth_of_connected (n := n) (X := OnePoint ℂ)
    (genus_eq_zero_of_homeomorph (Homeomorph.refl _)) (by omega) m hm
  exact ⟨C, e, (image_empty _).trans (range_eq_empty_iff.2 ⟨fun k => (Fin.cast hC k).elim0⟩).symm,
    hme⟩

/-- The marks on the two spheres. -/
def cuspMark : Fin 3 → OnePoint ℂ ⊕ OnePoint ℂ :=
  ![Sum.inl ((1 : ℂ) : OnePoint ℂ), Sum.inr ((0 : ℂ) : OnePoint ℂ),
    Sum.inr ((1 : ℂ) : OnePoint ℂ)]

/-- A curve presented by a sphere is not glued of two curves. -/
theorem glueSepMap_ne_of_isPresented {g g₁ n n₁ g₂ n₂ : ℕ} {h : g₁ + g₂ = g} {h' : n₁ + n₂ = n}
    {C : StableNodalCurve g n} {P : Set (Sym2 (OnePoint ℂ))} {m : Fin n → OnePoint ℂ}
    (hC : IsPresented C P m) (p : StableNodalCurve.Moduli g₁ (n₁ + 1) ×
      StableNodalCurve.Moduli g₂ (n₂ + 1)) : glueSepMap h h' p ≠ .mk C := fun hp => by
  obtain ⟨F, a, b, hF, -, ha, hb, -⟩ :=
    hC.isSeparated_iff.1 (isSeparated_of_mk_eq_glueSepMap hp.symm)
  exact Bool.false_ne_true (ha.symm.trans ((PreconnectedSpace.constant inferInstance hF).trans hb))

/-- **The limit curve**, and the curve after forgetting the last mark. -/
theorem exists_presented_cusp {a : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ C : StableNodalCurve 1 3, IsPresented C
      (range fun b : Bool => s((cuspNode a b).1, (cuspNode a b).2)) cuspMark ∧
      ∀ p : StableNodalCurve.Moduli 1 1 × StableNodalCurve.Moduli 0 3,
        glueSepMap (Nat.add_zero 1) rfl p ≠
          forgetClass (show 2 < 2 * 1 + 2 by norm_num) (.mk C) := by
  obtain ⟨A, hA⟩ := exists_presented_sphere (n := 4) (by norm_num)
    (m := ![((1 : ℂ) : OnePoint ℂ), (a : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), OnePoint.infty])
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  obtain ⟨B, hB⟩ := exists_presented_sphere (n := 3) (by norm_num)
    (m := ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty]) (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all)
  obtain ⟨N, -, hN⟩ := exists_presented_glueNonsepMap (n := 2) hA (zero_add 1)
  obtain ⟨C, hCN, e, he, hme⟩ := exists_presented_moduliSection hN hB 1
  refine ⟨C, ⟨e, ?_, fun j => (hme j).trans (congrArg e.toEquiv ?_)⟩, fun p => ?_⟩
  · rw [← he]
    congr 1
    ext w
    simpa [cuspNode, Bool.range_eq] using or_comm
  · fin_cases j
    · simp [cuspMark]
    · simp [cuspMark]
    · simpa [cuspMark] using (Fin.snoc_last (n := 2) (α := fun _ => OnePoint ℂ ⊕ OnePoint ℂ)
        (Sum.inr ((1 : ℂ) : OnePoint ℂ)) _)
  · rw [← hCN, forgetClass_moduliSection]
    exact glueSepMap_ne_of_isPresented hN p

theorem injective_cuspMark : Injective cuspMark := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cuspMark]

/-- **Convergence of tori with two near marks** as the modulus tends to infinity. -/
theorem exists_tendsto_mk_isPointedTorus {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    ∃ L : StableNodalCurve.Moduli 1 3,
      (∀ p : StableNodalCurve.Moduli 1 1 × StableNodalCurve.Moduli 0 3,
        glueSepMap (Nat.add_zero 1) rfl p ≠
          forgetClass (show 2 < 2 * 1 + 2 by norm_num) L) ∧
      ∀ {α : Type*} {l : Filter α} {τ z : α → ℂ}
      {D : α → StableNodalCurve 1 3}, Tendsto (fun k => (τ k).im) l atTop →
        Tendsto z l (𝓝[≠] (x : ℂ)) → (∀ᶠ k in l, IsPointedTorus (τ k) ![0, (x : ℂ), z k] (D k)) →
          Tendsto (fun k => StableNodalCurve.Moduli.mk (D k)) l (𝓝 L) := by
  set a := cexp x
  have ha : ‖a‖ = 1 := by rw [norm_cexp]; simp
  have ha1 : a ≠ 1 := fun h => by
    obtain ⟨m, hm⟩ := cexp_eq_iff.1 (h.trans cexp_zero.symm)
    exact hx m (by simpa using congrArg Complex.re hm)
  obtain ⟨C, hC, hCN⟩ := exists_presented_cusp (cexp_ne_zero x) ha1
  have hδ : 0 < ‖1 - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ha1.symm)
  set c : ℂ := ((4 + 2 / ‖1 - a‖ : ℝ) : ℂ)
  have hcn : ‖c‖ = 4 + 2 / ‖1 - a‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc4 : 4 ≤ ‖c‖ := by
    rw [hcn]
    linarith [div_pos two_pos hδ]
  have hc : c ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨w, hw⟩ := exists_isCoordinateSystem_sumElim (isCoordinateSystem_cuspCoord hc ha hc4)
    injective_cuspMark fun j s hmem => by
      have hcore : cuspMark j ∈ core (cuspCoord a hc) 2 := by
        refine (mem_core_cuspCoord hc two_pos).2 ?_
        fin_cases j
        · refine Or.inl ⟨1, rfl, by norm_num, by norm_num, ?_⟩
          rw [hcn, add_mul, div_mul_cancel₀ _ hδ.ne']
          linarith
        · exact Or.inr ⟨0, rfl, by norm_num⟩
        · exact Or.inr ⟨1, rfl, by norm_num⟩
      exact hcore s (image_mono (closedBall_subset_ball one_lt_two) hmem)
  refine ⟨.mk C, hCN, fun {α l τ z D} hτ hz hD => ?_⟩
  refine (tendsto_mk_of_isPresented (node := cuspNode a) hC ?_ (z := Sum.elim (cuspCoord a hc) w)
    hw (l := l.map D) fun r hr ε hε => ?_).comp tendsto_map
  · rintro (_ | _) (_ | _) h <;> simp_all [cuspNode]
  rw [eventually_map]
  have hq : ∀ᶠ k in l, 64 * ‖cexp (τ k)‖ < r ^ 2 := by
    have h : Tendsto (fun k => 64 * ‖cexp (τ k)‖) l (𝓝 (64 * 0)) := by
      simp only [norm_cexp]
      exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hτ.const_mul_atTop Real.two_pi_pos)).const_mul 64
    exact h.eventually_lt_const (by rw [mul_zero]; exact pow_pos hr.1 2)
  have hd : ∀ᶠ k in l, 8 * ‖c‖ * ‖cexp (z k) - a‖ < r ^ 2 := by
    have h : Tendsto (fun k => 8 * ‖c‖ * ‖cexp (z k) - a‖) l (𝓝 (8 * ‖c‖ * ‖a - a‖)) :=
      (((continuous_cexp.tendsto (x : ℂ)).comp (hz.mono_right nhdsWithin_le_nhds)).sub_const
        a).norm.const_mul _
    exact h.eventually_lt_const (by rw [sub_self, norm_zero, mul_zero]; exact pow_pos hr.1 2)
  have hne : ∀ᶠ k in l, cexp (z k) - a ≠ 0 := by
    filter_upwards [hz.eventually self_mem_nhdsWithin, (hz.mono_right nhdsWithin_le_nhds).eventually
      (ball_mem_nhds (x : ℂ) one_pos)] with k h1 h2 h3
    obtain ⟨m, hm⟩ := cexp_eq_iff.1 (sub_eq_zero.1 h3)
    rw [dist_eq_norm, hm, add_sub_cancel_left, Complex.norm_intCast] at h2
    have h4 : |m| < 1 := by exact_mod_cast h2
    exact h1 (by simp [hm, Int.abs_lt_one_iff.1 h4])
  filter_upwards [hD, hq, hd, hne] with k ⟨hk, p, hp, hm⟩ hqk hdk hnek
  refine ⟨_, (isPlumbedBy_cuspMap hk hp ha hc hc4 hnek hr hqk hdk hε.le ?_ ?_ ?_
    fun j => ?_).isNearlyWithinBy hw hr⟩
  · rw [hm, ← cexp_zero, expMap_cexp hp]
    rfl
  · rw [hm, expMap_cexp hp]
    rfl
  · rw [hm, add_sub_cancel, expMap_cexp hp]
    rfl
  · have h := hw.1 (.inr j)
    exact (congrArg (w j).symm h.2.2.1).symm.trans ((w j).left_inv h.2.1)

end GromovWitten
