import Canon.Lemmas.ConfigurationSpace.Covering
import Canon.Lemmas.FurtherProofs.SeidelSmith.Motions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Traces

/-!
# Deformations of motions in one class

Two smooth motions of distinct points of the plane whose paths of configurations are homotopic are
deformed into each other through smooth motions with fixed ends.

## Main results

* `SeidelSmith.exists_deformation`
-/

open Set Function SymplecticKhovanov UnorderedConfigurationSpace
open scoped ContDiff unitInterval

namespace SeidelSmith

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin m) ℂ} {γ γ' : ℝ → Fin m → ℂ}

/-- Tuples of the same configuration differ by a permutation. -/
theorem exists_perm_of_isConfigurationOf {μ ν : Fin m → ℂ} (hμ : IsConfigurationOf μ x)
    (hν : IsConfigurationOf ν x) : ∃ e : Equiv.Perm (Fin m), μ = ν ∘ e := by
  obtain ⟨h, rfl⟩ := hμ
  obtain ⟨h', h1⟩ := hν
  exact mk_eq_mk_iff.1 h1.symm

/-- The points of a motion may be renumbered. -/
theorem hasTrace_comp_perm {p : Path x y} (hp : HasTrace γ p) (e : Equiv.Perm (Fin m)) :
    HasTrace (fun s => γ s ∘ e) p := fun s => by
  obtain ⟨h, h1⟩ := hp s
  exact ⟨h.comp e.injective, h1.trans (mk_eq_mk_iff.2 ⟨e, rfl⟩)⟩

/-- A continuous motion as a path of tuples. -/
theorem continuous_motion (hc : Continuous γ) (h : ∀ s : I, Injective (γ s)) :
    Continuous fun s : I => (⟨γ s, h s⟩ : TopCat.configurationSpace (Fin m) ℂ) :=
  continuous_tuple fun k => (continuous_apply k).comp (hc.comp continuous_subtype_val)

/-- **Motions in one class are deformed into each other** with fixed ends, up to the numbering of
the points and to translations. -/
theorem exists_deformation (hc : ContDiff ℝ ∞ γ) (hc' : ContDiff ℝ ∞ γ') {p p' : Path x y}
    (hp : HasTrace γ p) (hp' : HasTrace γ' p') (H : p.Homotopic p') :
    ∃ (e : Equiv.Perm (Fin m)) (b : ℝ × ℝ → Fin m → ℂ), ContDiff ℝ ∞ b ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Injective (b (r, s))) ∧
      (∀ r, b (r, 0) = centre (γ r)) ∧ (∀ r, b (r, 1) = centre (γ' r ∘ e)) ∧
      ∀ s, b (0, s) = b (0, 0) ∧ b (1, s) = b (1, 0) := by
  obtain ⟨K⟩ := H
  have cov := isCoveringMap_mk (ι := Fin m) (M := ℂ)
  have h0 := hp 0
  have h0' := hp' 0
  rw [Path.source, Icc.coe_zero] at h0 h0'
  obtain ⟨e, he⟩ := exists_perm_of_isConfigurationOf h0 h0'
  have hpe := hasTrace_comp_perm hp' e
  have hce : ContDiff ℝ ∞ fun s => γ' s ∘ e := contDiff_pi.2 fun k => contDiff_pi.1 hc' (e k)
  let f : C(I, TopCat.configurationSpace (Fin m) ℂ) :=
    ⟨_, continuous_motion hc.continuous fun s => (hp s).1⟩
  let L := cov.liftHomotopy K.toContinuousMap f fun s => (K.apply_zero s).trans (hp s).2
  have hL : ∀ x, mk (L x) = K x := congrFun (cov.liftHomotopy_lifts _ _ _)
  have l0 : ∀ s : I, L (0, s) = f s := cov.liftHomotopy_zero _ _ _
  have l2 : ∀ r : I, L (r, 0) = f 0 := fun r => (cov.const_of_comp (g := fun r => L (r, 0))
    (by fun_prop) (fun r r' => by simp only [hL, K.source]) r 0).trans (l0 0)
  have l3 : ∀ r : I, L (r, 1) = f 1 := fun r => (cov.const_of_comp (g := fun r => L (r, 1))
    (by fun_prop) (fun r r' => by simp only [hL, K.target]) r 0).trans (l0 1)
  have l1 : ∀ s : I, (L (1, s)).1 = γ' s ∘ e := fun s => congrArg Subtype.val (congrFun
    (cov.eq_of_comp_eq (g₁ := fun s => L (1, s)) (by fun_prop)
      (continuous_motion hce.continuous fun s => (hpe s).1)
      (funext fun s => (hL _).trans ((K.apply_one s).trans (hpe s).2)) 0
      ((l2 1).trans (Subtype.ext he))) s)
  let π : ℝ → I := projIcc 0 1 zero_le_one
  have hπ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), π s = ⟨s, hs⟩ := fun s hs => projIcc_of_mem _ hs
  have π0 : π 0 = 0 := projIcc_left _
  have π1 : π 1 = 1 := projIcc_right _
  obtain ⟨Γ, hΓ, g0, g1, ge, hi⟩ := exists_smooth_square (centre.contDiff.comp hc)
    (centre.contDiff.comp hce) (e := fun _ => centre (γ 0)) (e' := fun _ => centre (γ 1))
    contDiff_const contDiff_const (fun _ _ => sum_centre _) (fun _ _ => sum_centre _)
    (fun _ _ => sum_centre _) (fun _ _ => sum_centre _) (H := fun x => centre (L (π x.1, π x.2)).1)
    (centre.continuous.comp ((continuous_induced_dom.comp L.continuous).comp
      ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))))
    (fun r _ s _ => injective_centre_iff.2 (L _).2)
    (fun s hs => by
      simp only [π0, hπ s hs, l0]
      rfl)
    (fun s hs => by
      simp only [π1, hπ s hs, l1]
      rfl)
    (fun r _ => by
      simp only [π0, l2]
      rfl)
    fun r _ => by
      simp only [π1, l3]
      rfl
  exact ⟨e, fun x => Γ x.2 x.1, hΓ.comp (f := fun x : ℝ × ℝ => (x.2, x.1)) (by fun_prop),
    fun r hr s hs => (hi s hs r hr).1, congrFun g0, congrFun g1,
    fun s => ⟨(ge s).1.trans (ge 0).1.symm, (ge s).2.trans (ge 0).2.symm⟩⟩

end SeidelSmith
