/-
Loops of configurations of strands, component by component.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Loops of configurations component by component

Strands of different components do not see each other, so a loop of configurations is homotopic to
the product of loops that each move one component only.  Also here: two paths that make up, with a
homotopy whose ends run along a path, a square are homotopic after conjugation.

## Main results

* `Lasagna.Theory.classMap_eq_id_of_components`: the maps of all loops are trivial when those of
  loops that move one component are.
* `Lasagna.classMap_conj`: conjugation of trivial loops.
* `Path.Homotopic.Quotient.eq_conj_of_square`: the square.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter Function

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The configuration with the components in `S` from the first configuration and the others
from the second. -/
def confMix (S : Finset (Fin m)) :
    C(strandConfigurations k × strandConfigurations k, strandConfigurations k) where
  toFun Q := ⟨fun a => if a.1 ∈ S then Q.1.1 a else Q.2.1 a, fun a => by
      show ‖if a.1 ∈ S then Q.1.1 a else Q.2.1 a‖ < 1
      split_ifs
      exacts [Q.1.2.1 a, Q.2.2.1 a],
    fun a b hi h => by
      change (if a.1 ∈ S then Q.1.1 a else Q.2.1 a) =
        if b.1 ∈ S then Q.1.1 b else Q.2.1 b at h
      rw [hi] at h
      split_ifs at h
      exacts [Q.1.2.2 a b hi h, Q.2.2.2 a b hi h]⟩
  continuous_toFun := Continuous.subtype_mk
    (f := fun Q : strandConfigurations k × strandConfigurations k =>
      fun a => if a.1 ∈ S then Q.1.1 a else Q.2.1 a)
    (continuous_pi fun a => by
      by_cases h : a.1 ∈ S
      · simp only [h, if_true]
        exact (continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)
      · simp only [h, if_false]
        exact (continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)) _

theorem confMix_self (S : Finset (Fin m)) (Q : strandConfigurations k) : confMix S (Q, Q) = Q :=
  Subtype.ext (funext fun _ => ite_self _)

/-- A loop with the components outside `S` at rest. -/
def mixLoop (S : Finset (Fin m)) {Q : strandConfigurations k} (p : Path Q Q) : Path Q Q :=
  (((p.prod (Path.refl Q)).map (confMix S).continuous).cast (confMix_self S Q).symm
    (confMix_self S Q).symm)

theorem mixLoop_apply (S : Finset (Fin m)) {Q : strandConfigurations k} (p : Path Q Q) (u : unitInterval)
    (a : Strand k) : (mixLoop S p u).1 a = if a.1 ∈ S then (p u).1 a else Q.1 a :=
  rfl

/-- Taking one more component is a product. -/
theorem mixLoop_insert {S : Finset (Fin m)} {l : Fin m} (hl : l ∉ S)
    {Q : strandConfigurations k} (p : Path Q Q) :
    Path.Homotopic.Quotient.mk (mixLoop (insert l S) p) =
      (Path.Homotopic.Quotient.mk (mixLoop S p)).trans
        (Path.Homotopic.Quotient.mk (mixLoop {l} p)) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine (Path.Homotopic.Quotient.eq.2 ⟨?_⟩).symm
  let F := Path.Homotopy.transRefl p
  let G := (Path.Homotopy.reflTrans p).symm
  let K := (confMix (k := k) S).comp
    ((ContinuousMap.mk fun z : unitInterval × unitInterval => F z).prodMk
      ((confMix {l}).comp ((ContinuousMap.mk fun z : unitInterval × unitInterval => G.symm z).prodMk
        (ContinuousMap.const _ Q))))
  refine
    { toContinuousMap := K
      map_zero_left := fun u => Subtype.ext (funext fun a => ?_)
      map_one_left := fun u => Subtype.ext (funext fun a => ?_)
      prop' := fun s u hu => Subtype.ext (funext fun a => ?_) }
  · show (if a.1 ∈ S then (F (0, u)).1 a else
      if a.1 ∈ ({l} : Finset (Fin m)) then (G.symm (0, u)).1 a else Q.1 a) =
        (((mixLoop S p).trans (mixLoop {l} p)) u).1 a
    simp only [G, F, Path.Homotopy.symm_symm, ContinuousMap.HomotopyWith.apply_zero,
      Path.coe_toContinuousMap, Path.trans_apply]
    by_cases hS : a.1 ∈ S
    · have : a.1 ∉ ({l} : Finset (Fin m)) := by
        rw [Finset.mem_singleton]; rintro e; exact hl (e ▸ hS)
      simp only [hS, if_true]
      split_ifs <;> simp [mixLoop_apply, hS, this]
    · simp only [hS, if_false]
      by_cases hla : a.1 ∈ ({l} : Finset (Fin m))
      · simp only [hla, if_true]
        split_ifs <;> simp [mixLoop_apply, hS, hla]
      · simp only [hla, if_false]
        split_ifs <;> simp [mixLoop_apply, hS, hla]
  · show (if a.1 ∈ S then (F (1, u)).1 a else
      if a.1 ∈ ({l} : Finset (Fin m)) then (G.symm (1, u)).1 a else Q.1 a) =
        (mixLoop (insert l S) p u).1 a
    simp only [G, F, Path.Homotopy.symm_symm, ContinuousMap.HomotopyWith.apply_one,
      Path.coe_toContinuousMap, mixLoop_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hS : a.1 ∈ S <;> by_cases hla : a.1 = l <;> simp [hS, hla]
  · show (if a.1 ∈ S then (F (s, u)).1 a else
      if a.1 ∈ ({l} : Finset (Fin m)) then (G.symm (s, u)).1 a else Q.1 a) =
        (((mixLoop S p).trans (mixLoop {l} p)) u).1 a
    have h1 : F (s, u) = Q ∧ G.symm (s, u) = Q ∧ ((mixLoop S p).trans (mixLoop {l} p)) u = Q := by
      rcases hu with rfl | hu
      · exact ⟨F.source s, G.symm.source s, Path.source _⟩
      · rw [mem_singleton_iff] at hu
        subst hu
        exact ⟨F.target s, G.symm.target s, Path.target _⟩
    rw [h1.1, h1.2.1, h1.2.2]
    split_ifs <;> rfl

theorem confRelabel_one : confRelabel (1 : CablePerm k) = ContinuousMap.id _ :=
  ContinuousMap.ext fun Q => Subtype.ext (funext fun a =>
    congrArg Q.1 (CablePerm.onStrands_one a))

namespace Theory

variable {A : Theory.{v} R N} {T : Knot.Tube L}

/-- Products of loops and paths that start at the given places give composite maps. -/
theorem classMap_loop_trans {σ : CablePerm k}
    (q₁ : Path.Homotopic.Quotient (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (q₂ : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) (d : ℤ × ℤ) :
    A.classMap T (q₁.trans q₂) d = (A.classMap T q₂ d).comp (A.classMap T q₁ d) := by
  have key := classMap_trans (A := A) (T := T) q₁ q₂ d
  induction q₁ using Path.Homotopic.Quotient.ind with
  | mk p₁ =>
  induction q₂ using Path.Homotopic.Quotient.ind with
  | mk p₂ =>
  have gen : ∀ (τ : CablePerm k) (e : τ = σ) (q : Path (1 : CablePerm k).conf τ.conf),
      (∀ u a, (q u).1 a = ((p₁.trans p₂) u).1 a) →
      A.classMap T (Path.Homotopic.Quotient.mk q) d =
        A.classMap T (Path.Homotopic.Quotient.mk (p₁.trans p₂)) d := by
    rintro τ rfl q hq
    congr
    exact Path.ext (funext fun u => Subtype.ext (funext (hq u)))
  refine (gen _ (mul_one σ) (p₁.trans ((p₂.map (confRelabel 1).continuous).cast
    (confRelabel_one_conf 1) (confRelabel_conf 1 σ).symm)) fun u a => ?_).symm.trans key
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  · show (confRelabel 1 (p₂ _)).1 a = _
    rw [confRelabel_one]
    rfl

/-- **Component by component.**  If the loops that move one component act trivially, all loops
do. -/
theorem classMap_eq_id_of_components (d : ℤ × ℤ)
    (h : ∀ (l : Fin m) (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf),
      (∀ u a, a.1 ≠ l → (p u).1 a = (1 : CablePerm k).conf.1 a) →
      A.classMap T (Path.Homotopic.Quotient.mk p) d = LinearMap.id)
    (q : Path.Homotopic.Quotient (1 : CablePerm k).conf (1 : CablePerm k).conf) :
    A.classMap T q d = LinearMap.id := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
  suffices hS : ∀ S : Finset (Fin m),
      A.classMap T (Path.Homotopic.Quotient.mk (mixLoop S p)) d = LinearMap.id by
    convert hS Finset.univ using 3
    exact Path.ext (funext fun u => Subtype.ext (funext fun a => by simp [mixLoop_apply]))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    convert classMap_refl (A := A) (T := T) (k := k) d using 2
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun u => Subtype.ext (funext fun a => by simp [mixLoop_apply])))
  | @insert l S hl ih =>
    rw [mixLoop_insert hl, classMap_loop_trans, ih,
      h l _ fun u a ha => by simp [mixLoop_apply, ha]]
    rfl

/-- A loop that runs along a path, then along a loop that acts by a scalar and back acts by that
scalar, whatever the permutation. -/
theorem classMap_conj_smul {τ : CablePerm k} (hτ : τ * τ = 1) (d : ℤ × ℤ) {s : R}
    (α : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf)
    (c : Path.Homotopic.Quotient (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (hc : A.classMap T c d = s • LinearMap.id) :
    A.classMap T ((α.trans ((c.map (confRelabel τ)).cast (confRelabel_one_conf τ)
      (confRelabel_one_conf τ))).trans α.symm) d = s • LinearMap.id := by
  have e : (1 : CablePerm k).conf = confRelabel τ τ.conf := by rw [confRelabel_conf, hτ]
  let β : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf :=
    ((α.symm).map (confRelabel τ)).cast e (confRelabel_one_conf τ)
  have gen : ∀ (υ : CablePerm k) (hυ : υ = 1)
      (γ : Path.Homotopic.Quotient (1 : CablePerm k).conf υ.conf),
      A.classMap T γ d =
        A.classMap T (γ.cast rfl (congrArg CablePerm.conf hυ).symm) d := by
    rintro υ rfl γ
    induction γ using Path.Homotopic.Quotient.ind with
    | mk g => rfl
  have gen' : ∀ (υ : CablePerm k) (hυ : τ = υ)
      (γ : Path.Homotopic.Quotient (1 : CablePerm k).conf υ.conf),
      A.classMap T γ d =
        A.classMap T (γ.cast rfl (congrArg CablePerm.conf hυ)) d := by
    rintro υ rfl γ
    induction γ using Path.Homotopic.Quotient.ind with
    | mk g => rfl
  have inv : ((β.map (confRelabel τ)).cast (confRelabel_one_conf τ)
      (confRelabel_conf τ τ).symm).cast rfl (congrArg CablePerm.conf hτ).symm = α.symm := by
    induction α using Path.Homotopic.Quotient.ind with
    | mk a =>
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => Subtype.ext
      (funext fun x => ?_)))
    show ((a.symm u).1 (τ.onStrands (τ.onStrands x))) = (a.symm u).1 x
    rw [← CablePerm.onStrands_mul, hτ, CablePerm.onStrands_one]
  have step := classMap_trans (A := A) (T := T) α c d
  rw [gen' _ (one_mul τ).symm, hc, LinearMap.smul_comp, LinearMap.id_comp] at step
  have e1 : (α.trans ((c.map (confRelabel τ)).cast (confRelabel_one_conf τ)
      (confRelabel_conf τ 1).symm)).cast rfl (congrArg CablePerm.conf (one_mul τ).symm) =
      α.trans ((c.map (confRelabel τ)).cast (confRelabel_one_conf τ) (confRelabel_one_conf τ)) := by
    induction α using Path.Homotopic.Quotient.ind with
    | mk a =>
    induction c using Path.Homotopic.Quotient.ind with
    | mk g =>
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
    simp only [Path.cast_coe, Path.trans_apply]
  rw [e1] at step
  have two : ∀ γ : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf,
      A.classMap T (γ.trans α.symm) d = (A.classMap T β d).comp (A.classMap T γ d) := by
    intro γ
    rw [← classMap_trans, gen _ hτ, ← inv]
    congr 1
    induction γ using Path.Homotopic.Quotient.ind with
    | mk g =>
    induction β using Path.Homotopic.Quotient.ind with
    | mk b =>
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
    simp only [Path.cast_coe, Path.trans_apply]
  rw [two, step, LinearMap.comp_smul, ← two, Path.Homotopic.Quotient.trans_symm, classMap_refl]

/-- A loop that runs along a path, then along a trivial loop and back is trivial, whatever the
permutation. -/
theorem classMap_conj {τ : CablePerm k} (hτ : τ * τ = 1) (d : ℤ × ℤ)
    (α : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf)
    (c : Path.Homotopic.Quotient (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (hc : A.classMap T c d = LinearMap.id) :
    A.classMap T ((α.trans ((c.map (confRelabel τ)).cast (confRelabel_one_conf τ)
      (confRelabel_one_conf τ))).trans α.symm) d = LinearMap.id :=
  (classMap_conj_smul (s := 1) hτ d α c (by rw [hc, one_smul])).trans (one_smul R _)

end Theory

end Lasagna

namespace Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] {x₀ y₀ x₁ y₁ : X}

/-- The two ways round a square are homotopic: a homotopy whose ends run along paths is a
homotopy after conjugation. -/
theorem eq_conj_of_square (F₀ : Path x₀ y₀) (F₁ : Path x₁ y₁) (c : Path x₀ x₁) (c' : Path y₀ y₁)
    (H : C(unitInterval × unitInterval, X)) (h0 : ∀ u, H (0, u) = F₀ u) (h1 : ∀ u, H (1, u) = F₁ u)
    (hl : ∀ s, H (s, 0) = c s) (hr : ∀ s, H (s, 1) = c' s) :
    mk F₀ = ((mk c).trans (mk F₁)).trans (mk c').symm := by
  let a : Path ((0, 0) : unitInterval × unitInterval) (1, 0) :=
    ⟨⟨fun u => (u, 0), by fun_prop⟩, rfl, rfl⟩
  let b : Path ((1, 0) : unitInterval × unitInterval) (1, 1) :=
    ⟨⟨fun u => (1, u), by fun_prop⟩, rfl, rfl⟩
  let e : Path ((0, 1) : unitInterval × unitInterval) (1, 1) :=
    ⟨⟨fun u => (u, 1), by fun_prop⟩, rfl, rfl⟩
  let f : Path ((0, 0) : unitInterval × unitInterval) (0, 1) :=
    ⟨⟨fun u => (0, u), by fun_prop⟩, rfl, rfl⟩
  have ea : x₀ = H (0, 0) := ((h0 0).trans F₀.source).symm
  have eb : y₀ = H (0, 1) := ((h0 1).trans F₀.target).symm
  have hA : F₀ = (f.map H.continuous).cast ea eb := Path.ext (funext fun t => (h0 t).symm)
  have hB : ((c.trans F₁).trans c'.symm) =
      (((a.trans b).trans e.symm).map H.continuous).cast ea eb := Path.ext (funext fun t => by
    simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
    split_ifs
    exacts [(hl _).symm, (h1 _).symm, (hr _).symm])
  rw [← mk_symm, ← mk_trans, ← mk_trans, hA, hB]
  refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.pathCast ?_ _ _)
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact (SimplyConnectedSpace.paths_homotopic _ _).map H

end Path.Homotopic.Quotient

end
