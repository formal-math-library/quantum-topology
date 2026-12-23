/-
Independence of pairings on pairs of integrable modules of different weights.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.TensorHighestVectors
import Canon.Lemmas.FurtherProofs.AffineModules.Generation
import Canon.Lemmas.FurtherProofs.LevelVacua.Components.Finite
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleTensor

/-!
# Independence of pairings

For each label of a family let a linear map be given on the tensor product of two integrable
modules, and let the loops, acting on either factor, preserve the relations between the values of
these maps.  If the weights of the first modules differ, the values at non-zero tensors are
independent: when their sum vanishes, the maps vanish.  For among the relations there is one
between tensors of highest vectors, and the weights separate its terms.

## Main definitions

* `LevelVacua.killedSpace`: the vectors killed by all products of `n` of given operators.
* `LevelVacua.PreservesRelations`: the condition on the loops.

## Main results

* `LevelVacua.eq_zero_of_sum_pairing`.
-/

noncomputable section

open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

section Killed

variable {k V W O : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (E : O → Module.End k V)

/-- The vectors killed by all products of `n` of the operators `E o`. -/
def killedSpace : ℕ → Submodule k V
  | 0 => ⊥
  | n + 1 => ⨅ o, (killedSpace n).comap (E o)

variable {E}

theorem mem_killedSpace_succ {n : ℕ} {u : V} :
    u ∈ killedSpace E (n + 1) ↔ ∀ o, E o u ∈ killedSpace E n := by
  simp [killedSpace]

theorem killedSpace_mono : Monotone (killedSpace E) :=
  monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact bot_le
    | succ n ih => exact fun u hu => mem_killedSpace_succ.2 fun o => ih (mem_killedSpace_succ.1 hu o)

theorem mem_iSup_killedSpace {u : V} :
    u ∈ ⨆ n, killedSpace E n ↔ ∃ n, u ∈ killedSpace E n :=
  Submodule.mem_iSup_of_directed _ killedSpace_mono.directed_le

/-- Linear maps which intertwine the operators keep the length of the products. -/
theorem apply_mem_killedSpace {T : O → Module.End k W} (g : V →ₗ[k] W)
    (hg : ∀ o u, T o (g u) = g (E o u)) {n : ℕ} {u : V} (hu : u ∈ killedSpace E n) :
    g u ∈ killedSpace T n := by
  induction n generalizing u with
  | zero => simp_all [killedSpace]
  | succ n ih =>
    exact mem_killedSpace_succ.2 fun o => hg o u ▸ ih (mem_killedSpace_succ.1 hu o)

/-- A stable non-zero subspace of vectors killed by long products has a vector killed by all the
operators. -/
theorem exists_ne_zero_forall_apply_eq_zero {U : Submodule k V} (hU : U ≠ ⊥)
    (hst : ∀ o, ∀ u ∈ U, E o u ∈ U) (hnil : ∀ u ∈ U, ∃ n, u ∈ killedSpace E n) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ o, E o u = 0 := by
  classical
  obtain ⟨u₀, hu₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have hex : ∃ n, ∃ u ∈ U, u ≠ 0 ∧ u ∈ killedSpace E n :=
    (hnil u₀ hu₀).imp fun n hn => ⟨u₀, hu₀, h0, hn⟩
  obtain ⟨u, hu, hu0, hn⟩ := Nat.find_spec hex
  obtain ⟨n, hfind⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h =>
    hu0 (by simpa [h, killedSpace] using hn)
  rw [hfind] at hn
  exact ⟨u, hu, hu0, fun o => by_contra fun h => Nat.find_min hex (m := n) (by omega)
    ⟨E o u, hst o u hu, h, mem_killedSpace_succ.1 hn o⟩⟩

theorem iSup_killedSpace_rTensor (h : ⨆ n, killedSpace E n = ⊤) :
    ⨆ n, killedSpace (fun o => (E o).rTensor W) n = ⊤ := by
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨u, w, rfl⟩
  obtain ⟨n, hn⟩ := mem_iSup_killedSpace.1 (h.ge (Submodule.mem_top : u ∈ ⊤))
  exact mem_iSup_killedSpace.2
    ⟨n, apply_mem_killedSpace ((TensorProduct.mk k V W).flip w) (fun _ _ => rfl) hn⟩

theorem iSup_killedSpace_lTensor (h : ⨆ n, killedSpace E n = ⊤) :
    ⨆ n, killedSpace (fun o => (E o).lTensor W) n = ⊤ := by
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨w, u, rfl⟩
  obtain ⟨n, hn⟩ := mem_iSup_killedSpace.1 (h.ge (Submodule.mem_top : u ∈ ⊤))
  exact mem_iSup_killedSpace.2
    ⟨n, apply_mem_killedSpace (TensorProduct.mk k W V w) (fun _ _ => rfl) hn⟩

/-- A family with finitely many entries, each killed by long products, is killed by long
products. -/
theorem exists_mem_killedSpace_piMap {α : Type*} {P : α → Type*} [∀ a, AddCommGroup (P a)]
    [∀ a, Module k (P a)] {E : ∀ a, O → Module.End k (P a)}
    (h : ∀ a, ⨆ n, killedSpace (E a) n = ⊤) {s : Finset α} {u : ∀ a, P a}
    (hu : ∀ a ∉ s, u a = 0) : ∃ n, u ∈ killedSpace (fun o => LinearMap.piMap fun a => E a o) n := by
  choose N hN using fun a => mem_iSup_killedSpace.1 ((h a).ge (Submodule.mem_top : u a ∈ ⊤))
  have hall : ∀ a, u a ∈ killedSpace (E a) (s.sup N) := fun a => by
    by_cases ha : a ∈ s
    · exact killedSpace_mono (Finset.le_sup ha) (hN a)
    · rw [hu a ha]
      exact zero_mem _
  refine ⟨s.sup N, ?_⟩
  clear hu hN
  generalize s.sup N = n at hall
  induction n generalizing u with
  | zero => exact funext fun a => (Submodule.mem_bot k).1 (hall a)
  | succ n ih => exact mem_killedSpace_succ.2 fun o => ih fun a => mem_killedSpace_succ.1 (hall a) o

end Killed

variable {D : LevelData}

/-- Long products of raising generators kill a vector of an integrable module. -/
theorem iSup_killedSpace_raise (w : D.Label) :
    ⨆ n, killedSpace (fun o => (D.rep w).toLieHom (D.datum.e o)) n = ⊤ := by
  have hw := (D.isIntegrable w).toIsHighest
  have key : ∀ (n : ℕ) (c : Option D.index → ℕ), ∑ o, c o < n →
      loweredSpace (D.rep w).toLieHom D.datum.f (D.highestVector w) c ≤
        killedSpace (fun o => (D.rep w).toLieHom (D.datum.e o)) n := fun n => by
    induction n with
    | zero => exact fun c hc => absurd hc (Nat.not_lt_zero _)
    | succ n ih =>
      intro c hc u hu
      refine mem_killedSpace_succ.2 fun o => ?_
      have h := raise_mem_loweredSpace D.datum.isChevalley hw.e_apply
        (a := D.datum.value _ _) (fun o => by rw [AffineDatum.e_lie_f, hw.h_apply]) hu o
      by_cases hco : c o = 0
      · rw [h.1 hco]
        exact zero_mem _
      · have hc' : c = (c - Pi.single o 1) + Pi.single o 1 := by
          refine funext fun p => ?_
          rcases eq_or_ne p o with rfl | hp
          · simp; omega
          · simp [hp]
        refine ih _ ?_ (h.2 _ hc')
        rw [hc'] at hc
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          if_true] at hc
        omega
  rw [eq_top_iff, ← hw.iSup_loweredSpace (D.isIntegrable w).gen]
  exact iSup_le fun c => (key _ c (Nat.lt_succ_self _)).trans (le_iSup _ _)

variable {α V : Type*} [AddCommGroup V] [Module ℂ V] {w w' : α → D.Label}
  (F : ∀ a, D.module (w a) ⊗[ℂ] D.module (w' a) →ₗ[ℂ] V)

/-- Loops acting on one factor preserve the relations between the values of the pairings. -/
def PreservesRelations : Prop :=
  ∀ (s : Finset α) (c : LaurentSeries ℂ) (x : D.algebra)
    (u : ∀ a, D.module (w a) ⊗[ℂ] D.module (w' a)), ∑ a ∈ s, F a (u a) = 0 →
      ∑ a ∈ s, F a (((D.rep (w a)).toLieHom (loop _ _ (c ⊗ₜ x))).rTensor _ (u a)) = 0 ∧
      ∑ a ∈ s, F a (((D.rep (w' a)).toLieHom (loop _ _ (c ⊗ₜ x))).lTensor _ (u a)) = 0

variable {F}

/-- A pairing is zero once it is zero at the two highest vectors. -/
theorem eq_zero_of_pairing_highest (hF : PreservesRelations F) (a : α)
    (h : F a (D.highestVector (w a) ⊗ₜ D.highestVector (w' a)) = 0) : F a = 0 := by
  classical
  have hst := fun c x t (ht : F a t = 0) => by
    have := hF {a} c x (Function.update 0 a t)
    simpa only [Finset.sum_singleton, Function.update_self, ht, true_imp_iff] using this
  have h1 : ∀ m, F a (m ⊗ₜ D.highestVector (w' a)) = 0 := fun m => by
    have := eq_top_of_loop_apply_mem D (w a) (LinearMap.ker (F a ∘ₗ
      (TensorProduct.mk ℂ (D.module (w a)) (D.module (w' a))).flip (D.highestVector (w' a)))) h
      fun c x m hm => (hst c x _ hm).1
    exact this.ge (Submodule.mem_top : m ∈ ⊤)
  refine TensorProduct.ext' fun m m' => ?_
  have := eq_top_of_loop_apply_mem D (w' a)
    (LinearMap.ker (F a ∘ₗ TensorProduct.mk ℂ (D.module (w a)) (D.module (w' a)) m)) (h1 m)
    fun c x m' hm' => (hst c x _ hm').2
  exact this.ge (Submodule.mem_top : m' ∈ ⊤)

/-- Among the relations between the values of the pairings there is one between multiples of
tensors of highest vectors. -/
theorem exists_relation_highest (hF : PreservesRelations F) {s : Finset α}
    {z : ∀ a, D.module (w a) ⊗[ℂ] D.module (w' a)} {b : α} (hb : b ∈ s) (hz : z b ≠ 0)
    (h : ∑ a ∈ s, F a (z a) = 0) :
    ∃ r : α → ℂ, (∃ a ∈ s, r a ≠ 0) ∧
      ∑ a ∈ s, r a • F a (D.highestVector (w a) ⊗ₜ D.highestVector (w' a)) = 0 := by
  classical
  let T := fun o => LinearMap.piMap fun a => ((D.rep (w a)).toLieHom (D.datum.e o)).rTensor
    (D.module (w' a))
  let T' := fun o => LinearMap.piMap fun a => ((D.rep (w' a)).toLieHom (D.datum.e o)).lTensor
    (D.module (w a))
  let U : Submodule ℂ (∀ a, D.module (w a) ⊗[ℂ] D.module (w' a)) :=
    Submodule.pi {a | a ∉ s} (fun _ => ⊥) ⊓ LinearMap.ker (∑ a ∈ s, F a ∘ₗ LinearMap.proj a)
  have hU : ∀ u, u ∈ U ↔ (∀ a ∉ s, u a = 0) ∧ ∑ a ∈ s, F a (u a) = 0 := fun u => by
    simp [U, Submodule.mem_pi, LinearMap.sum_apply]
  have hst : ∀ o, ∀ u ∈ U, T o u ∈ U ∧ T' o u ∈ U := fun o u hu => by
    obtain ⟨h0, hs⟩ := (hU u).1 hu
    obtain ⟨h1, h2⟩ : ∑ a ∈ s, F a (T o u a) = 0 ∧ ∑ a ∈ s, F a (T' o u a) = 0 := by
      cases o <;> exact hF s _ _ u hs
    exact ⟨(hU _).2 ⟨fun a ha => by simp [T, h0 a ha], h1⟩,
      (hU _).2 ⟨fun a ha => by simp [T', h0 a ha], h2⟩⟩
  have hne : U ≠ ⊥ := fun h0 => by
    have hmem : (fun a => if a ∈ s then z a else 0) ∈ U := (hU _).2
      ⟨fun a ha => if_neg ha, (Finset.sum_congr rfl fun a ha => by rw [if_pos ha]).trans h⟩
    rw [h0, Submodule.mem_bot] at hmem
    exact hz (by simpa [hb] using congrFun hmem b)
  obtain ⟨u₁, hu₁, h1, hT₁⟩ := exists_ne_zero_forall_apply_eq_zero hne (fun o u hu => (hst o u hu).1)
    fun u hu => exists_mem_killedSpace_piMap
      (fun a => iSup_killedSpace_rTensor (iSup_killedSpace_raise (w a))) ((hU u).1 hu).1
  have hcomm : ∀ o o' u, T o (T' o' u) = T' o' (T o u) := fun o o' u => funext fun a => by
    have := (LinearMap.rTensor_comp_lTensor _ ((D.rep (w a)).toLieHom (D.datum.e o))
      ((D.rep (w' a)).toLieHom (D.datum.e o'))).trans (LinearMap.lTensor_comp_rTensor ..).symm
    exact LinearMap.congr_fun this (u a)
  obtain ⟨u, ⟨hu, hT⟩, h0, hT'⟩ := exists_ne_zero_forall_apply_eq_zero
    (U := U ⊓ ⨅ o, LinearMap.ker (T o)) (E := T')
    (fun h0 => h1 ((Submodule.eq_bot_iff _).1 h0 u₁ ⟨hu₁, by simpa using hT₁⟩))
    (fun o u hu => ⟨(hst o u hu.1).2, (Submodule.mem_iInf _).2 fun o' => by
      rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hu.2 o'),
        map_zero]⟩)
    fun u hu => exists_mem_killedSpace_piMap
      (fun a => iSup_killedSpace_lTensor (iSup_killedSpace_raise (w' a))) ((hU u).1 hu.1).1
  have hline : ∀ a, ∃ r : ℂ, r • D.highestVector (w a) ⊗ₜ[ℂ] D.highestVector (w' a) = u a :=
    fun a => by
    have hker : u a ∈ (⨅ o, LinearMap.ker (((D.rep (w a)).toLieHom (D.datum.e o)).rTensor
        (D.module (w' a)))) ⊓ ⨅ o, LinearMap.ker (((D.rep (w' a)).toLieHom
          (D.datum.e o)).lTensor (D.module (w a))) :=
      ⟨(Submodule.mem_iInf _).2 fun o => congrFun ((Submodule.mem_iInf _).1 hT o) a,
        (Submodule.mem_iInf _).2 fun o => congrFun (hT' o) a⟩
    rw [TensorProduct.iInf_ker_rTensor_inf_iInf_ker_lTensor] at hker
    obtain ⟨t, ht⟩ := hker
    rw [← ht]
    clear ht
    induction t with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨r', hr'⟩ := hy
      exact ⟨r + r', by rw [add_smul, hr, hr', map_add]⟩
    | tmul m m' =>
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
        (D.mem_span_highestVector (w a) fun o => (Submodule.mem_iInf _).1 m.2 o)
      obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1
        (D.mem_span_highestVector (w' a) fun o => (Submodule.mem_iInf _).1 m'.2 o)
      exact ⟨r * r', by
        rw [TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply, ← hr, ← hr',
          TensorProduct.smul_tmul_smul]⟩
  choose r hr using hline
  obtain ⟨hu0, hsum⟩ := (hU u).1 hu
  refine ⟨r, by_contra fun hall => h0 (funext fun a => ?_), ?_⟩
  · by_cases ha : a ∈ s
    · rw [← hr, not_not.1 fun hra => hall ⟨a, ha, hra⟩, zero_smul, Pi.zero_apply]
    · exact hu0 a ha
  · rw [← hsum]
    exact Finset.sum_congr rfl fun a _ => by rw [← hr, map_smul]

/-- **Independence of pairings.**  When the weights of the first modules differ and the sum of the
pairings at non-zero tensors vanishes, the pairings vanish. -/
theorem eq_zero_of_sum_pairing (hF : PreservesRelations F) (hw : Function.Injective w)
    (s : Finset α) (z : ∀ a, D.module (w a) ⊗[ℂ] D.module (w' a)) (hz : ∀ a ∈ s, z a ≠ 0)
    (h : ∑ a ∈ s, F a (z a) = 0) : ∀ a ∈ s, F a = 0 := by
  classical
  induction s using Finset.strongInduction generalizing z with
  | _ s ih =>
  suffices key : ∀ r : α → ℂ, (∃ a ∈ s, r a ≠ 0) →
      ∑ a ∈ s, r a • F a (D.highestVector (w a) ⊗ₜ D.highestVector (w' a)) = 0 →
        ∃ a ∈ s, F a = 0 by
    intro b hb
    obtain ⟨r, hr, hsum⟩ := exists_relation_highest hF hb (hz b hb) h
    obtain ⟨a, ha, h0⟩ := key r hr hsum
    rcases eq_or_ne b a with rfl | hba
    · exact h0
    · exact ih (s.erase a) (Finset.erase_ssubset ha) z (fun c hc => hz c (Finset.mem_of_mem_erase hc))
        (by rw [← h, ← Finset.add_sum_erase _ _ ha, h0, LinearMap.zero_apply, zero_add]) b
        (Finset.mem_erase.2 ⟨hba, hb⟩)
  rintro r ⟨a, ha, hra⟩ hsum
  refine ⟨a, ha, ?_⟩
  by_cases hone : ∀ b ∈ s, b ≠ a → r b = 0
  · rw [Finset.sum_eq_single a (fun b hb hba => by rw [hone b hb hba, zero_smul])
      fun h => (h ha).elim] at hsum
    exact eq_zero_of_pairing_highest hF a ((smul_eq_zero.1 hsum).resolve_left hra)
  push Not at hone
  obtain ⟨b, hb, hba, hrb⟩ := hone
  -- a coroot separates the two weights, so one term can be removed
  obtain ⟨i, hi⟩ : ∃ i, (w a).1 i ≠ (w b).1 i := by
    by_contra hall
    push Not at hall
    exact hba (hw (Subtype.ext (funext hall))).symm
  let q : α → ℂ := fun c => ((w c).1 i - (w b).1 i) * r c
  have hq : ∑ c ∈ s, F c (q c • D.highestVector (w c) ⊗ₜ D.highestVector (w' c)) = 0 := by
    have h1 := (hF s (HahnSeries.single 0 1) (D.datum.gen.h i)
      (fun c => r c • D.highestVector (w c) ⊗ₜ D.highestVector (w' c))
      (by simpa only [map_smul] using hsum)).1
    have h2 : ∀ c, ((D.rep (w c)).toLieHom (loop _ _ (HahnSeries.single 0 1 ⊗ₜ D.datum.gen.h i)))
        (D.highestVector (w c)) = ((w c).1 i : ℂ) • D.highestVector (w c) := fun c =>
      (D.isIntegrable (w c)).weight i
    have h3 := congrArg (((w b).1 i : ℂ) • ·) hsum
    simp only [smul_zero, Finset.smul_sum] at h3
    simp only [map_smul, LinearMap.rTensor_tmul, h2, ← TensorProduct.smul_tmul'] at h1 ⊢
    have h4 := congrArg₂ (· - ·) h1 h3
    rw [← Finset.sum_sub_distrib, sub_zero] at h4
    refine (Finset.sum_congr rfl fun c _ => ?_).trans h4
    simp only [q, sub_mul, sub_smul, mul_smul, smul_comm (r c)]
  refine ih (s.filter fun c => q c ≠ 0) (Finset.filter_ssubset.2 ⟨b, hb, by simp [q]⟩)
    (fun c => q c • D.highestVector (w c) ⊗ₜ D.highestVector (w' c)) (fun c hc => ?_) ?_ a
    (Finset.mem_filter.2 ⟨ha, mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne hi)) hra⟩)
  · exact smul_ne_zero (Finset.mem_filter.1 hc).2
      (SatakeTheory.tmul_ne_zero (D.isIntegrable (w c)).ne_zero (D.isIntegrable (w' c)).ne_zero)
  · rw [← hq]
    exact Finset.sum_filter_of_ne fun c _ h h0 => h (by rw [h0, zero_smul, map_zero])

end LevelVacua

end
