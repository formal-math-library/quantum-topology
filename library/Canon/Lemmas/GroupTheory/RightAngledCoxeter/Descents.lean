/-
Descents in right-angled Coxeter groups with any number of generators.
-/
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Retraction
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Descents in right-angled Coxeter groups

A right-angled Coxeter group acts on the pairs of a group element and a sign, a generator
conjugating the element and changing the sign of itself. The sign recognises the right
inversions of an element, and so its descents. It follows that the right descents of an element
are pairwise adjacent vertices, finitely many, and that multiplying by one generator does not
change whether an adjacent one is a descent. The vertex set may be infinite.

## Main results

* `SimpleGraph.adj_of_isRightDescent`: two descents of an element are adjacent.
* `SimpleGraph.isRightDescent_mul_simple_iff_of_adj`: descents at adjacent vertices.
* `SimpleGraph.finite_setOf_isRightDescent`: an element has finitely many descents.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace SimpleGraph

variable {V : Type*} (D : SimpleGraph V)

open Classical in
/-- Whether an element is the generator of `v`. -/
private def isSimpleAt (v : V) (t : D.coxeterMatrix.Group) : Bool := decide (t =
    D.coxeterMatrix.toCoxeterSystem.simple v)

/-- Conjugate by the generator of `v`, changing the sign at that generator. -/
private def flipStep (v : V) (p : D.coxeterMatrix.Group × Bool) : D.coxeterMatrix.Group × Bool :=
  (D.coxeterMatrix.toCoxeterSystem.simple v * p.1 * D.coxeterMatrix.toCoxeterSystem.simple v, p.2
      ^^ isSimpleAt D v p.1)

variable {D}

/-- Conjugation by a generator is an involution. -/
private theorem conj_simple_conj (v : V) (t : D.coxeterMatrix.Group) :
    D.coxeterMatrix.toCoxeterSystem.simple v * (D.coxeterMatrix.toCoxeterSystem.simple v * t *
        D.coxeterMatrix.toCoxeterSystem.simple v) * D.coxeterMatrix.toCoxeterSystem.simple v = t
        := by
  simp [mul_assoc]

/-- A generator is fixed under conjugation by itself and by the adjacent ones. -/
private theorem conj_simple_eq_iff {v w : V} (h : Commute (D.coxeterMatrix.toCoxeterSystem.simple
    v) (D.coxeterMatrix.toCoxeterSystem.simple w))
    (t : D.coxeterMatrix.Group) : D.coxeterMatrix.toCoxeterSystem.simple v * t *
        D.coxeterMatrix.toCoxeterSystem.simple v = D.coxeterMatrix.toCoxeterSystem.simple w ↔ t =
        D.coxeterMatrix.toCoxeterSystem.simple w := by
  constructor <;> intro e
  · rw [← conj_simple_conj v t, e, h.eq, mul_assoc, CoxeterSystem.simple_mul_simple_self,
      mul_one]
  · rw [e, h.eq, mul_assoc, CoxeterSystem.simple_mul_simple_self, mul_one]

private theorem isSimpleAt_iff (v : V) (t : D.coxeterMatrix.Group) : isSimpleAt D v t = true ↔ t =
    D.coxeterMatrix.toCoxeterSystem.simple v := by
  simp [isSimpleAt]

private theorem isSimpleAt_conj {v w : V} (h : Commute (D.coxeterMatrix.toCoxeterSystem.simple v)
    (D.coxeterMatrix.toCoxeterSystem.simple w))
    (t : D.coxeterMatrix.Group) : isSimpleAt D w (D.coxeterMatrix.toCoxeterSystem.simple v * t *
        D.coxeterMatrix.toCoxeterSystem.simple v) = isSimpleAt D w t := by
  rw [Bool.eq_iff_iff, isSimpleAt_iff, isSimpleAt_iff, conj_simple_eq_iff h]

private theorem flipStep_flipStep (v : V) : Function.Involutive (flipStep D v) := by
  rintro ⟨t, b⟩
  simp [flipStep, isSimpleAt_conj (Commute.refl _), conj_simple_conj]

private theorem flipStep_comm {v w : V} (h : D.Adj v w) (p : D.coxeterMatrix.Group × Bool) :
    flipStep D v (flipStep D w p) = flipStep D w (flipStep D v p) := by
  obtain ⟨t, b⟩ := p
  have hc := D.commute_simple h
  simp only [flipStep, isSimpleAt_conj hc, isSimpleAt_conj hc.symm, Prod.mk.injEq]
  refine ⟨?_, by rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_comm (isSimpleAt D w t)]⟩
  simp only [mul_assoc]
  rw [hc.symm.left_comm, hc.eq]

variable (D)

/-- The action of the group on the pairs of an element and a sign. -/
private def flipHom : D.coxeterMatrix.Group →* Equiv.Perm (D.coxeterMatrix.Group × Bool) :=
  D.coxeterLift (fun v => Function.Involutive.toPerm (flipStep D v) (flipStep_flipStep v))
    (fun v => Equiv.ext fun p => flipStep_flipStep v p)
    fun _ _ h => (commute_iff_eq _ _).2 (Equiv.ext fun p => flipStep_comm h p)

/-- `t` changes its sign under `d`. -/
private def Flips (d t : D.coxeterMatrix.Group) : Prop := (flipHom D d (t, false)).2 = true

variable {D}

private theorem flipHom_simple (v : V) (p : D.coxeterMatrix.Group × Bool) :
    flipHom D (D.coxeterMatrix.toCoxeterSystem.simple v) p = flipStep D v p := by
  rw [flipHom, coxeterLift_simple, Function.Involutive.coe_toPerm]

/-- The action conjugates, and changes the sign independently of it. -/
private theorem flipHom_apply (d t : D.coxeterMatrix.Group) (b : Bool) :
    flipHom D d (t, b) = (d * t * d⁻¹, b ^^ (flipHom D d (t, false)).2) := by
  induction d using D.coxeterMatrix.toCoxeterSystem.simple_induction_left generalizing t b with
  | one => simp
  | mul_simple_left d v ih =>
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, ih t false, flipHom_simple,
      flipHom_simple]
    simp only [flipStep, mul_inv_rev, CoxeterSystem.inv_simple, Prod.mk.injEq]
    refine ⟨by simp only [mul_assoc], ?_⟩
    rw [Bool.xor_assoc]

/-- The cocycle condition. -/
private theorem flips_mul_iff (c x t : D.coxeterMatrix.Group) :
    Flips D (c * x) t ↔ ((Flips D x t) ↔ ¬Flips D c (x * t * x⁻¹)) := by
  unfold Flips
  rw [map_mul, Equiv.Perm.mul_apply, flipHom_apply x t false, flipHom_apply c]
  cases (flipHom D x (t, false)).2 <;> cases (flipHom D c (x * t * x⁻¹, false)).2 <;> simp

private theorem not_flips_one (t : D.coxeterMatrix.Group) : ¬Flips D 1 t := by simp [Flips]

private theorem flips_simple_iff (v : V) (t : D.coxeterMatrix.Group) :
    Flips D (D.coxeterMatrix.toCoxeterSystem.simple v) t ↔ t =
        D.coxeterMatrix.toCoxeterSystem.simple v := by
  simp [Flips, flipHom_simple, flipStep, isSimpleAt_iff]

private theorem flips_mul_simple_iff (c : D.coxeterMatrix.Group) (v : V) (t :
    D.coxeterMatrix.Group) :
    Flips D (c * D.coxeterMatrix.toCoxeterSystem.simple v) t ↔
      (t = D.coxeterMatrix.toCoxeterSystem.simple v ↔ ¬Flips D c
          (D.coxeterMatrix.toCoxeterSystem.simple v * t * D.coxeterMatrix.toCoxeterSystem.simple
          v)) := by
  rw [flips_mul_iff, flips_simple_iff, CoxeterSystem.inv_simple]

/-- Only the members of the inversion sequence of a word change their signs. -/
private theorem mem_rightInvSeq_of_flips {ω : List V} :
    ∀ {t : D.coxeterMatrix.Group}, Flips D (D.coxeterMatrix.toCoxeterSystem.wordProd ω) t → t ∈
        D.coxeterMatrix.toCoxeterSystem.rightInvSeq ω := by
  induction ω using List.reverseRecOn with
  | nil => intro t h; exact absurd h (by simpa using not_flips_one t)
  | append_singleton ω v ih =>
    intro t h
    rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
      flips_mul_simple_iff] at h
    rw [← List.concat_eq_append, CoxeterSystem.rightInvSeq_concat, List.concat_eq_append]
    by_cases ht : t = D.coxeterMatrix.toCoxeterSystem.simple v
    · simp [ht]
    · refine List.mem_append_left _
        (List.mem_map.2 ⟨_, ih (of_not_not fun hn => ht (h.2 hn)), ?_⟩)
      simp [MulAut.conj_apply, mul_assoc]

private theorem isRightInversion_of_flips {d t : D.coxeterMatrix.Group} (h : Flips D d t) :
    D.coxeterMatrix.toCoxeterSystem.IsRightInversion d t := by
  obtain ⟨ω, hω, rfl⟩ := D.coxeterMatrix.toCoxeterSystem.exists_isReduced d
  exact D.coxeterMatrix.toCoxeterSystem.isRightInversion_of_mem_rightInvSeq hω
      (mem_rightInvSeq_of_flips h)

/-- The descents are the generators whose sign changes. -/
private theorem isRightDescent_iff_flips (d : D.coxeterMatrix.Group) (v : V) :
    D.coxeterMatrix.toCoxeterSystem.IsRightDescent d v ↔ Flips D d
        (D.coxeterMatrix.toCoxeterSystem.simple v) := by
  constructor
  · intro h
    have hn : ¬Flips D (d * D.coxeterMatrix.toCoxeterSystem.simple v)
        (D.coxeterMatrix.toCoxeterSystem.simple v) := fun hf =>
      D.coxeterMatrix.toCoxeterSystem.isRightDescent_iff_not_isRightDescent_mul.1 h
        ((D.coxeterMatrix.toCoxeterSystem.isRightInversion_simple_iff_isRightDescent _ _).1
            (isRightInversion_of_flips hf))
    rw [flips_mul_simple_iff] at hn
    simpa [mul_assoc] using hn
  · exact fun h =>
      (D.coxeterMatrix.toCoxeterSystem.isRightInversion_simple_iff_isRightDescent _ _).1
          (isRightInversion_of_flips h)

/-- The generators of different vertices differ. -/
private theorem simple_injective_of_coxeterMatrix : Function.Injective
    D.coxeterMatrix.toCoxeterSystem.simple := by
  intro v w h
  by_contra hne
  have e := congrArg (D.coxeterRetraction {v}) h
  rw [coxeterRetraction_simple_of_mem D (Set.mem_singleton v),
    coxeterRetraction_simple_of_notMem D (show w ∉ ({v} : Set V) from Ne.symm hne)] at e
  simpa [e] using D.coxeterMatrix.toCoxeterSystem.length_simple v

/-- Multiplying by the generator of `s` does not change whether an adjacent vertex `u` is a right
descent. -/
theorem isRightDescent_mul_simple_iff_of_adj {d : D.coxeterMatrix.Group} {s u : V} (h : D.Adj s u) :
    D.coxeterMatrix.toCoxeterSystem.IsRightDescent (d * D.coxeterMatrix.toCoxeterSystem.simple s)
        u ↔ D.coxeterMatrix.toCoxeterSystem.IsRightDescent d u := by
  rw [isRightDescent_iff_flips, isRightDescent_iff_flips, flips_mul_simple_iff,
    (conj_simple_eq_iff (D.commute_simple h) _).2 rfl,
    iff_false_left fun e => h.ne (simple_injective_of_coxeterMatrix e).symm, not_not]

/-- An element has finitely many right descents. -/
theorem finite_setOf_isRightDescent (d : D.coxeterMatrix.Group) : {v |
    D.coxeterMatrix.toCoxeterSystem.IsRightDescent d v}.Finite := by
  obtain ⟨ω, -, rfl⟩ := D.coxeterMatrix.toCoxeterSystem.exists_isReduced d
  exact ((List.finite_toSet (D.coxeterMatrix.toCoxeterSystem.rightInvSeq ω)).preimage
    simple_injective_of_coxeterMatrix.injOn).subset fun v hv =>
      mem_rightInvSeq_of_flips ((isRightDescent_iff_flips _ v).1 hv)

/-- The reflection `(u s) ^ k s` of the infinite dihedral group of `s` and `u`. -/
private def dihedralReflection (D : SimpleGraph V) (s u : V) (k : ℤ) :
    D.coxeterMatrix.Group :=
  (D.coxeterMatrix.toCoxeterSystem.simple u * D.coxeterMatrix.toCoxeterSystem.simple s) ^ k *
    D.coxeterMatrix.toCoxeterSystem.simple s

private theorem conj_dihedralReflection_left (s u : V) (k : ℤ) :
    D.coxeterMatrix.toCoxeterSystem.simple s * dihedralReflection D s u k *
        D.coxeterMatrix.toCoxeterSystem.simple s =
      dihedralReflection D s u (-k) := by
  have h : SemiconjBy (D.coxeterMatrix.toCoxeterSystem.simple s)
      (D.coxeterMatrix.toCoxeterSystem.simple u * D.coxeterMatrix.toCoxeterSystem.simple s)
      (D.coxeterMatrix.toCoxeterSystem.simple u * D.coxeterMatrix.toCoxeterSystem.simple s)⁻¹ := by
    simp [SemiconjBy, mul_assoc]
  simp only [dihedralReflection, zpow_neg, ← inv_zpow]
  rw [mul_assoc, mul_assoc, CoxeterSystem.simple_mul_simple_self, mul_one, (h.zpow_right k).eq]

private theorem conj_dihedralReflection_right (s u : V) (k : ℤ) :
    D.coxeterMatrix.toCoxeterSystem.simple u * dihedralReflection D s u k *
        D.coxeterMatrix.toCoxeterSystem.simple u =
      dihedralReflection D s u (2 - k) := by
  have h : SemiconjBy (D.coxeterMatrix.toCoxeterSystem.simple u)
      (D.coxeterMatrix.toCoxeterSystem.simple u * D.coxeterMatrix.toCoxeterSystem.simple s)
      (D.coxeterMatrix.toCoxeterSystem.simple u * D.coxeterMatrix.toCoxeterSystem.simple s)⁻¹ := by
    simp [SemiconjBy, mul_assoc]
  simp only [dihedralReflection]
  rw [show (2 : ℤ) - k = -k + 1 + 1 by omega, zpow_add_one, zpow_add_one, zpow_neg,
    ← inv_zpow, ← mul_assoc, (h.zpow_right k).eq]
  simp [mul_assoc]

private theorem dihedralReflection_injective {s u : V} (hne : s ≠ u) (h : ¬D.Adj s u) :
    Function.Injective (dihedralReflection D s u) := by
  classical
  let f : D.coxeterMatrix.Group →* DihedralGroup 0 := D.coxeterLift
    (fun v => if v = s then .sr 0 else if v = u then .sr (-1) else 1)
    (fun v => by split_ifs <;> simp)
    (fun v w hvw => by
      by_cases hvs : v = s
      · subst hvs
        have hw : w ≠ v := hvw.ne.symm
        have hwu : w ≠ u := fun e => h (e ▸ hvw)
        simp [hw, hwu]
      · by_cases hvu : v = u
        · subst hvu
          have hw : w ≠ v := hvw.ne.symm
          have hws : w ≠ s := fun e => h (e ▸ hvw.symm)
          simp [hw, hws]
        · simp [hvs, hvu])
  have hf : ∀ k, f (dihedralReflection D s u k) = DihedralGroup.sr (-k : ℤ) := by
    intro k
    have hb : f (D.coxeterMatrix.toCoxeterSystem.simple u * D.coxeterMatrix.toCoxeterSystem.simple
        s) = DihedralGroup.r 1 := by
      simp [f, hne.symm]
    rw [dihedralReflection, map_mul, map_zpow, hb, DihedralGroup.r_one_zpow]
    simp [f]
  intro k l e
  have e' := congrArg f e
  rw [hf, hf] at e'
  exact neg_injective (DihedralGroup.sr.inj e')

/-- Two different right descents of an element are adjacent. -/
theorem adj_of_isRightDescent {d : D.coxeterMatrix.Group} {s u : V} (hne : s ≠ u)
    (hs : D.coxeterMatrix.toCoxeterSystem.IsRightDescent d s) (hu :
        D.coxeterMatrix.toCoxeterSystem.IsRightDescent d u) : D.Adj s u := by
  by_contra h
  let H := Subgroup.closure (D.coxeterMatrix.toCoxeterSystem.simple '' {s, u})
  let S : Set D.coxeterMatrix.Group := {c | c⁻¹ * d ∈ H}
  have hS : S.Nonempty := ⟨d, by simp [S, H, one_mem]⟩
  let c := Function.argminOn D.coxeterMatrix.toCoxeterSystem.length S hS
  have hc : c⁻¹ * d ∈ H := Function.argminOn_mem D.coxeterMatrix.toCoxeterSystem.length S hS
  have hmin : ∀ y ∈ H, ¬Flips D c y := fun y hy hf => by
    have hlt := (isRightInversion_of_flips hf).2
    have hle : D.coxeterMatrix.toCoxeterSystem.length c ≤ D.coxeterMatrix.toCoxeterSystem.length
        (c * y) := Function.argminOn_le D.coxeterMatrix.toCoxeterSystem.length S
      (show (c * y)⁻¹ * d ∈ H by rw [mul_inv_rev, mul_assoc]; exact mul_mem (inv_mem hy) hc)
    omega
  have hmem : ∀ v ∈ ({s, u} : Set V), D.coxeterMatrix.toCoxeterSystem.simple v ∈ H := fun v hv =>
    Subgroup.subset_closure (Set.mem_image_of_mem _ hv)
  have hinj := dihedralReflection_injective hne h
  have h0 : dihedralReflection D s u 0 = D.coxeterMatrix.toCoxeterSystem.simple s := by simp
      [dihedralReflection]
  have h1 : dihedralReflection D s u 1 = D.coxeterMatrix.toCoxeterSystem.simple u := by
    simp [dihedralReflection, mul_assoc]
  have key : ∀ x ∈ H, ∃ a : ℤ, ∀ k,
      Flips D x (dihedralReflection D s u k) ↔ (a < k ↔ k ≤ 0) := by
    intro x hx
    induction hx using Subgroup.closure_induction_right with
    | one => exact ⟨0, fun k => iff_of_false (not_flips_one _) (by omega)⟩
    | mul_right x y _ hy ih =>
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨a, ha⟩ := ih
      obtain rfl | rfl := hv
      · refine ⟨-a - 1, fun k => ?_⟩
        rw [flips_mul_simple_iff, conj_dihedralReflection_left, ha, ← h0, hinj.eq_iff]
        omega
      · refine ⟨1 - a, fun k => ?_⟩
        rw [flips_mul_simple_iff, conj_dihedralReflection_right, ha, ← h1, hinj.eq_iff]
        omega
    | mul_inv_cancel x y _ hy ih =>
      obtain ⟨v, hv, rfl⟩ := hy
      rw [CoxeterSystem.inv_simple]
      obtain ⟨a, ha⟩ := ih
      obtain rfl | rfl := hv
      · refine ⟨-a - 1, fun k => ?_⟩
        rw [flips_mul_simple_iff, conj_dihedralReflection_left, ha, ← h0, hinj.eq_iff]
        omega
      · refine ⟨1 - a, fun k => ?_⟩
        rw [flips_mul_simple_iff, conj_dihedralReflection_right, ha, ← h1, hinj.eq_iff]
        omega
  obtain ⟨a, ha⟩ := key _ hc
  have hx : ∀ v ∈ ({s, u} : Set V), D.coxeterMatrix.toCoxeterSystem.IsRightDescent d v →
      Flips D (c⁻¹ * d) (D.coxeterMatrix.toCoxeterSystem.simple v) := by
    intro v hv hd
    rw [isRightDescent_iff_flips, ← mul_inv_cancel_left c d, flips_mul_iff] at hd
    exact hd.2 (hmin _ (mul_mem (mul_mem hc (hmem v hv)) (inv_mem hc)))
  have es := hx s (by simp) hs
  have eu := hx u (by simp) hu
  rw [← h0, ha] at es
  rw [← h1, ha] at eu
  omega

end SimpleGraph

end
