/-
The chain map of a second Reidemeister move is the inclusion of a deformation retract.
-/
import Canon.Lemmas.Khovanov.DifferentialComponent
import Canon.Lemmas.Khovanov.ReidemeisterIIDiagram
import Canon.Lemmas.Khovanov.Transverse.SplittingClass
import Canon.Lemmas.Links3.Khovanov.BracketRetract
import Canon.Published3.Khovanov.BigonMap

/-!
# The chain map of a second Reidemeister move as a deformation retract

## Main results

* `Published3.Khovanov.isRetract_bigonMap`: the chain map of a second Reidemeister move is the
  inclusion of a deformation retract.
-/

namespace Published3.Khovanov

open Diagram KhovanovB ReidemeisterII

universe u

variable {R : Type u} [CommRing R]

/-- The signs that alternate with the homological degree cancel when they are taken twice. -/
theorem negOnePow_smul_smul (n : ℤ) (x : R) :
    (n.negOnePow : ℤ) • (n.negOnePow : ℤ) • x = x := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- The differential of a chain with the signs that alternate with the homological degree. -/
theorem negOnePow_smul_differential {D : PD} (o : D.Orientation) (z : EnhancedState D → R)
    (S : EnhancedState D) :
    ((S.homologicalDegree o).negOnePow : ℤ) • differential R D z S =
      -differential R D (fun T => ((T.homologicalDegree o).negOnePow : ℤ) • z T) S := by
  rw [differential_apply, differential_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h0 : incidence D T S = 0
  · rw [h0, Int.cast_zero, mul_zero, mul_zero, smul_zero, neg_zero]
  · have h1 : S.homologicalDegree o = T.homologicalDegree o + 1 := by
      have h2 := (incidence_ne_zero D.isPlanar h0).1
      unfold EnhancedState.height at h2
      unfold EnhancedState.homologicalDegree
      omega
    rw [h1, Int.negOnePow_succ, Units.val_neg, neg_smul, smul_mul_assoc]

variable {D : PD} {a b : D.Dart} {a' : (D.resolve b.1 true).Crossing}

/-- **The chain map of a second Reidemeister move is the inclusion of a deformation retract.** -/
theorem isRetract_bigonMap (h : IsBigon D a b a')
    (o : ((D.resolve b.1 true).resolve a' false).Orientation) :
    IsRetract (differential R ((D.resolve b.1 true).resolve a' false)) (differential R D)
      (bigonMap R h o) := by
  obtain ⟨hab, hba, hoa, hob, hb, ha, ha'⟩ := id h
  have hne : a.1 ≠ b.1 := fun h => by
    have := congrArg Fin.val h
    omega
  have hskip : PD.skip b.1 a' = a.1 :=
    Fin.ext ((skip_val_of_eq_zero b.1 a' hb).trans (by omega))
  obtain ⟨hp, hd, ht, hu⟩ :=
    structure_equations_differential (R := R) D.isPlanar hab hba hoa hob hb ha
  have htt := splitOff_conj_part (R := R) hab hba hoa hob hne
  set p := fun ε δ => (sigmaChains R D).conj (part R a.1 b.1 ε δ) with hpdef
  set t := (sigmaChains R D).conj
    (unitMap R D.circleOf a.1 b.1 {e | e = D.edgeOf a ∨ e = D.edgeOf b})
  let s : Module.End R (EnhancedState ((D.resolve b.1 true).resolve a' false) → R) :=
    LinearMap.pi fun S => ((S.homologicalDegree o).negOnePow : ℤ) • LinearMap.proj S
  let ι : (EnhancedState ((D.resolve b.1 true).resolve a' false) → R) →ₗ[R] EnhancedState D → R :=
    resolveIncl R D b.1 true ∘ₗ resolveIncl R (D.resolve b.1 true) a' false
  have hs : ∀ z, s (s z) = z := fun z => funext fun S => negOnePow_smul_smul _ _
  have hsd : ∀ z, s (differential R _ z) = -differential R _ (s z) := fun z =>
    funext fun S => negOnePow_smul_differential o z S
  have hr : LinearMap.range ι = LinearMap.range (p false true) := range_resolveIncl_comp a.1 hskip
  have hι : ∀ z, p false true (ι z) = ι z := fun z => hp.apply_of_mem_range (hr ▸ ⟨z, rfl⟩)
  have hιd : ∀ z, p false true (differential R D (ι z)) = -ι (differential R _ z) := fun z =>
    part_differential_resolveIncl_comp (isMergeSplit_of_isPlanar D.isPlanar)
      (fun k' => Fin.le_def.2 (by rw [hb]; exact Nat.zero_le _)) a'
      (fun k' => Fin.le_def.2 (by rw [ha']; exact Nat.zero_le _)) a.1 hskip z
  have hpart : ∀ ε δ f S, p ε δ f S ≠ 0 → S.state a.1 = ε ∧ S.state b.1 = δ := fun ε δ f =>
    mem_range_sigmaChains_conj_part.1 ⟨f, rfl⟩
  -- the component of the differential at the crossing of `a`
  have hκ : ∀ z, differentialComponent R D a.1 (ι z) = p true true (differential R D (ι z)) :=
    fun z => differentialComponent_eq_of_differential_eq R
      (fun S hS => (hpart false true (ι z) S (by rwa [hι])).1)
      (fun S hS => (hpart true true _ S hS).1)
      (w := p false true (differential R D (ι z))) (fun S hS => (hpart false true _ S hS).1) (by
        have := hd.d_p01 hp (ι z)
        rw [hι] at this
        rw [add_comm]
        exact this)
  have hv : ∀ z, bigonMap R h o z = ι (s z) - t (p true true (differential R D (ι (s z)))) :=
    fun z => by
      rw [← htt, ← hκ]
      rfl
  have hp0 : ∀ y, p false true (t (p true true y)) = 0 := fun y => by
    rw [← ht.mem]
    exact hp.orth _ _ _ _ _ (by decide)
  have h01 : ∀ z, p false true (bigonMap R h o z) = ι (s z) := fun z => by
    rw [hv, map_sub, hp0, sub_zero, hι]
  have hmem : ∀ z, bigonMap R h o z ∈ X₁ (differential R D) p t := fun z =>
    mem_X₁.2 ⟨ι (s z), by rw [hι, hv]⟩
  have hinj : Function.Injective ι := (resolveIncl_injective R).comp (resolveIncl_injective R)
  obtain ⟨hc, hdB, hB⟩ := isCompl_sup_of_isInternal (d := differential R D)
    (isInternal_of_three _ _ _ (fun x => exists_decomposition hp hu x)
      fun _ ha _ hb _ hc h => decomposition_unique hp ht hu ha hb hc h)
    (fun k => by
      fin_cases k
      exacts [fun x hx => d_mem_X₁ hp hd ht hx, fun x hx => d_mem_X₂ hd hx,
        fun x hx => d_mem_X₃ hp hd ht hx])
    (fun k hk v hv hdv => by
      fin_cases k
      · exact absurd rfl hk
      · exact ⟨_, (d_u_of_mem_X₂ hd hu hv hdv).2, (d_u_of_mem_X₂ hd hu hv hdv).1⟩
      · exact ⟨_, (d_t_of_mem_X₃ hp hd ht hv hdv).2, (d_t_of_mem_X₃ hp hd ht hv hdv).1⟩)
  refine isRetract_of_isCompl (fun z z' hz => ?_) (fun z => ?_) ?_ hdB hB
  · rw [← hs z, ← hs z', hinj ((h01 z).symm.trans ((congrArg _ hz).trans (h01 z')))]
  · have h1 : p false true (differential R D (bigonMap R h o z)) = ι (s (differential R _ z)) := by
      rw [hv, map_sub, ht.d_t, map_sub, map_sub, hd.d_p11 hp (differential R D (ι (s z))), hp0,
        hp.orth _ _ _ _ _ (by decide), sub_zero, sub_zero, hιd, hsd, map_neg]
    rw [eq_of_mem_X₁ hp ht (d_mem_X₁ hp hd ht (hmem z)), h1, hv]
  · convert hc
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, rfl⟩
      exact hmem z
    · obtain ⟨y, rfl⟩ := mem_X₁.1 hx
      obtain ⟨z, hz⟩ : p false true y ∈ LinearMap.range ι := hr ▸ ⟨y, rfl⟩
      exact ⟨s z, by rw [hv, hs, hz]⟩

end Published3.Khovanov
