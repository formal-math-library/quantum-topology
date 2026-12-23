/-
Removing the identity morphisms from a sequence of composable morphisms.
-/
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.HomotopyCoherent.Basic
import Mathlib.Topology.Algebra.Algebra

/-!
# Removing identities from sequences of composable morphisms

A homotopy coherent diagram is determined by its maps on the sequences of composable
non-identity morphisms: the map of a sequence `p` is the map of the sequence `red p` without
the identities of `p`, at the parameters `par t p` in which the parameters of `p` between two
consecutive morphisms of `red p` are multiplied together.

This file defines `red p` and `par t p`, proves how they behave when two sequences are
concatenated, and builds a homotopy coherent diagram from maps given on the sequences of
non-identity morphisms.

## Main results

* `HomotopyCoherentDiagram.exists_of_noIdentity`: maps given on the sequences of non-identity
  morphisms, compatible with the composition of maps where a parameter is `0` and with the
  composition of morphisms where a parameter is `1`, extend to a homotopy coherent diagram.

## Main definitions

* `HomotopyCoherentDiagram.IsIdentity f`: the morphism `f` is an identity.
* `HomotopyCoherentDiagram.red p`: the sequence `p` without its identities.
* `HomotopyCoherentDiagram.par t p`: the parameters of `red p` that come from the parameters
  `t` of `p`.
* `HomotopyCoherentDiagram.pend t p`: the product of the parameters of `t` after the last
  non-identity morphism of `p`, up to the parameter that follows `p`.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C]

/-- The morphism `f` is an identity, up to an equality of its source and target. -/
def IsIdentity {y z : C} (f : y ⟶ z) : Prop :=
  ∃ h : y = z, f = eqToHom h

theorem isIdentity_eqToHom {y z : C} (h : y = z) : IsIdentity (eqToHom h) :=
  ⟨h, rfl⟩

theorem not_isIdentity_iff {y z : C} (f : y ⟶ z) : ¬ IsIdentity f ↔ ∀ h, f ≠ eqToHom h :=
  not_exists

open Classical in
/-- The sequence `p` without its identities. -/
noncomputable def red {x : C} : ∀ {y : C}, Quiver.Path x y → Quiver.Path x y
  | _, .nil => .nil
  | _, .cons p f => if h : IsIdentity f then h.choose ▸ red p else (red p).cons f

open Classical in
/-- The product of the parameters of the sequence `t` that follow the last non-identity
morphism of `p`, up to the parameter of index `p.length - 1`, the one after `p`. -/
noncomputable def pend (t : ℕ → unitInterval) {x : C} :
    ∀ {y : C}, Quiver.Path x y → unitInterval
  | _, .nil => 1
  | _, .cons p f => if IsIdentity f then pend t p * t p.length else t p.length

open Classical in
/-- The parameters of `red p` that come from the parameters `t` of `p`: the parameter between
two consecutive morphisms of `red p` is the product of the parameters of `p` between them.
Only the terms of index less than `(red p).length - 1` matter. -/
noncomputable def par (t : ℕ → unitInterval) {x : C} :
    ∀ {y : C}, Quiver.Path x y → ℕ → unitInterval
  | _, .nil => fun _ => 0
  | _, .cons p f =>
    if IsIdentity f then par t p else Function.update (par t p) ((red p).length - 1) (pend t p)

variable {x y z : C}

theorem red_nil : red (Quiver.Path.nil : Quiver.Path x x) = Quiver.Path.nil :=
  rfl

theorem red_cons_eqToHom (p : Quiver.Path x y) (h : y = y) : red (p.cons (eqToHom h)) = red p := by
  rw [red, dif_pos (isIdentity_eqToHom h)]

theorem red_cons_of_not (p : Quiver.Path x y) {f : y ⟶ z} (hf : ¬ IsIdentity f) :
    red (p.cons f) = (red p).cons f := by
  rw [red, dif_neg hf]

theorem pend_cons_eqToHom (t : ℕ → unitInterval) (p : Quiver.Path x y) (h : y = y) :
    pend t (p.cons (eqToHom h)) = pend t p * t p.length := by
  rw [pend, if_pos (isIdentity_eqToHom h)]

theorem pend_cons_of_not (t : ℕ → unitInterval) (p : Quiver.Path x y) {f : y ⟶ z}
    (hf : ¬ IsIdentity f) : pend t (p.cons f) = t p.length := by
  rw [pend, if_neg hf]

theorem par_cons_eqToHom (t : ℕ → unitInterval) (p : Quiver.Path x y) (h : y = y) :
    par t (p.cons (eqToHom h)) = par t p := by
  rw [par, if_pos (isIdentity_eqToHom h)]

theorem par_cons_of_not (t : ℕ → unitInterval) (p : Quiver.Path x y) {f : y ⟶ z}
    (hf : ¬ IsIdentity f) :
    par t (p.cons f) = Function.update (par t p) ((red p).length - 1) (pend t p) := by
  rw [par, if_neg hf]

/-- The sequence `red p` contains no identity. -/
theorem noIdentity_red (p : Quiver.Path x y) : Burnside.NoIdentity (red p) := by
  induction p with
  | nil => exact Burnside.noIdentity_nil x
  | cons p f ih =>
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      rw [red_cons_eqToHom]
      exact ih
    · rw [red_cons_of_not p hf, Burnside.noIdentity_cons]
      exact ⟨ih, (not_isIdentity_iff f).1 hf⟩

/-- Removing the identities does not change the composite. -/
theorem composePath_red (p : Quiver.Path x y) : composePath (red p) = composePath p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      rw [red_cons_eqToHom, ih, composePath_cons, eqToHom_refl, Category.comp_id]
    · rw [red_cons_of_not p hf, composePath_cons, composePath_cons, ih]

/-- Removing the identities commutes with concatenation. -/
theorem red_comp (p : Quiver.Path x y) (q : Quiver.Path y z) :
    red (p.comp q) = (red p).comp (red q) := by
  induction q with
  | nil => rfl
  | cons q f ih =>
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      rw [Quiver.Path.comp_cons, red_cons_eqToHom, red_cons_eqToHom, ih]
    · rw [Quiver.Path.comp_cons, red_cons_of_not _ hf, red_cons_of_not _ hf, ih,
        Quiver.Path.comp_cons]

/-- The pending product of `p` depends only on the first `p.length` parameters. -/
theorem pend_congr {t t' : ℕ → unitInterval} (p : Quiver.Path x y)
    (h : ∀ j, j < p.length → t j = t' j) : pend t p = pend t' p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    have h₁ : ∀ j, j < p.length → t j = t' j := fun j hj =>
      h j (by rw [Quiver.Path.length_cons]; omega)
    have h₂ : t p.length = t' p.length := h _ (by rw [Quiver.Path.length_cons]; omega)
    by_cases hf : IsIdentity f
    · obtain ⟨h', rfl⟩ := hf
      subst h'
      rw [pend_cons_eqToHom, pend_cons_eqToHom, ih h₁, h₂]
    · rw [pend_cons_of_not t p hf, pend_cons_of_not t' p hf, h₂]

/-- The parameters of `red p` depend only on the first `p.length - 1` parameters of `p`. -/
theorem par_congr {t t' : ℕ → unitInterval} (p : Quiver.Path x y)
    (h : ∀ j, j + 1 < p.length → t j = t' j) : par t p = par t' p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    have h₁ : ∀ j, j + 1 < p.length → t j = t' j := fun j hj =>
      h j (by rw [Quiver.Path.length_cons]; omega)
    have h₂ : ∀ j, j < p.length → t j = t' j := fun j hj =>
      h j (by rw [Quiver.Path.length_cons]; omega)
    by_cases hf : IsIdentity f
    · obtain ⟨h', rfl⟩ := hf
      subst h'
      rw [par_cons_eqToHom, par_cons_eqToHom, ih h₁]
    · rw [par_cons_of_not t p hf, par_cons_of_not t' p hf, ih h₁, pend_congr p h₂]

/-- If two sequences `A` and `B` have the same reduced sequence, the same parameters and the
same pending product, and the parameters after them agree, then the same holds for `A` and
`B` followed by any sequence `q`. -/
theorem comp_congr {A B : Quiver.Path x y} {t t' : ℕ → unitInterval} (hred : red A = red B)
    (hpar : ∀ l, l + 1 < (red A).length → par t A l = par t' B l)
    (hpend : 0 < (red A).length → pend t A = pend t' B)
    (htail : ∀ i, t (A.length + i) = t' (B.length + i)) (q : Quiver.Path y z) :
    red (A.comp q) = red (B.comp q) ∧
      (∀ l, l + 1 < (red (A.comp q)).length → par t (A.comp q) l = par t' (B.comp q) l) ∧
      (0 < (red (A.comp q)).length → pend t (A.comp q) = pend t' (B.comp q)) := by
  induction q with
  | nil => exact ⟨hred, hpar, hpend⟩
  | cons q f ih =>
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    have hlen : t (A.comp q).length = t' (B.comp q).length := by
      rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
      exact htail q.length
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      simp only [Quiver.Path.comp_cons, red_cons_eqToHom, par_cons_eqToHom, pend_cons_eqToHom]
      exact ⟨ih₁, ih₂, fun h0 => by rw [ih₃ h0, hlen]⟩
    · simp only [Quiver.Path.comp_cons, red_cons_of_not _ hf, par_cons_of_not _ _ hf,
        pend_cons_of_not _ _ hf, Quiver.Path.length_cons]
      refine ⟨by rw [ih₁], fun l hl => ?_, fun _ => hlen⟩
      rw [← ih₁]
      by_cases hl' : l = (red (A.comp q)).length - 1
      · rw [hl', Function.update_self, Function.update_self]
        exact ih₃ (by omega)
      · rw [Function.update_of_ne hl', Function.update_of_ne hl']
        exact ih₂ l (by omega)

/-- The parameters and the pending product of a concatenation `p.comp q`, in terms of those
of `p` and of `q`. -/
theorem par_pend_comp (t : ℕ → unitInterval) (p : Quiver.Path x y) (q : Quiver.Path y z) :
    (∀ l, l + 1 < (red p).length → par t (p.comp q) l = par t p l) ∧
      (∀ l, l + 1 < (red q).length →
        par t (p.comp q) ((red p).length + l) = par (fun j => t (p.length + j)) q l) ∧
      (0 < (red q).length → pend t (p.comp q) = pend (fun j => t (p.length + j)) q) ∧
      ((red q).length = 0 →
        pend t (p.comp q) = pend t p * pend (fun j => t (p.length + j)) q) ∧
      (0 < (red p).length → 0 < (red q).length → pend t p = 0 →
        par t (p.comp q) ((red p).length - 1) = 0) := by
  induction q with
  | nil =>
    refine ⟨fun l _ => rfl, fun l hl => ?_, fun h => ?_, fun _ => (mul_one _).symm,
      fun _ h => ?_⟩
    · rw [red_nil, Quiver.Path.length_nil] at hl
      omega
    · rw [red_nil, Quiver.Path.length_nil] at h
      omega
    · rw [red_nil, Quiver.Path.length_nil] at h
      omega
  | cons q f ih =>
    obtain ⟨ih₁, ih₂, ih₃, ih₄, ih₅⟩ := ih
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      simp only [Quiver.Path.comp_cons, red_cons_eqToHom, par_cons_eqToHom, pend_cons_eqToHom,
        Quiver.Path.length_comp]
      exact ⟨ih₁, ih₂, fun h0 => by rw [ih₃ h0], fun h0 => by rw [ih₄ h0, mul_assoc],
        ih₅⟩
    · simp only [Quiver.Path.comp_cons, red_cons_of_not _ hf, par_cons_of_not _ _ hf,
        pend_cons_of_not _ _ hf, Quiver.Path.length_cons, red_comp, Quiver.Path.length_comp]
      refine ⟨fun l hl => ?_, fun l hl => ?_, fun _ => trivial, fun h0 => ?_,
        fun hp _ hp0 => ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact ih₁ l hl
      · by_cases hl' : l = (red q).length - 1
        · have hidx : (red p).length + l = (red p).length + (red q).length - 1 := by omega
          rw [hidx, hl', Function.update_self, Function.update_self]
          exact ih₃ (by omega)
        · rw [Function.update_of_ne (by omega), Function.update_of_ne hl']
          exact ih₂ l (by omega)
      · omega
      · by_cases hq0 : (red q).length = 0
        · have hidx : (red p).length - 1 = (red p).length + (red q).length - 1 := by omega
          rw [hidx, Function.update_self, ih₄ hq0, hp0, zero_mul]
        · rw [Function.update_of_ne (by omega)]
          exact ih₅ hp (by omega) hp0

/-- The parameters and the pending product of a sequence in which two consecutive
non-identity morphisms `f` and `g` with parameter `1` between them are composed: the
parameters are those of the original sequence without the parameter between `f` and `g`. -/
theorem par_pend_contract {w z' : C} (t : ℕ → unitInterval) (p : Quiver.Path w x) {f : x ⟶ y}
    {g : y ⟶ z} (hf : ¬ IsIdentity f) (hg : ¬ IsIdentity g) (hfg : ¬ IsIdentity (f ≫ g))
    (ht : t p.length = 1) (q : Quiver.Path z z') :
    (∀ l, l + 1 < (red p).length + 1 + (red q).length →
        par (skip p.length t) ((p.cons (f ≫ g)).comp q) l =
          skip (red p).length (par t (((p.cons f).cons g).comp q)) l) ∧
      par t (((p.cons f).cons g).comp q) (red p).length = 1 ∧
      pend t (((p.cons f).cons g).comp q) = pend (skip p.length t) ((p.cons (f ≫ g)).comp q) := by
  have hskip : ∀ j, p.length ≤ j → skip p.length t j = t (j + 1) := fun j hj =>
    if_neg (not_lt.2 hj)
  have hparp : par (skip p.length t) p = par t p :=
    par_congr p fun j hj => if_pos (by omega)
  have hpendp : pend (skip p.length t) p = pend t p :=
    pend_congr p fun j hj => if_pos hj
  have hlenA : ∀ (c : C) (q : Quiver.Path z c), (red (((p.cons f).cons g).comp q)).length =
      (red p).length + 2 + (red q).length := fun c q => by
    rw [red_comp, red_cons_of_not _ hg, red_cons_of_not _ hf, Quiver.Path.length_comp,
      Quiver.Path.length_cons, Quiver.Path.length_cons]
  have hlenB : ∀ (c : C) (q : Quiver.Path z c), (red ((p.cons (f ≫ g)).comp q)).length =
      (red p).length + 1 + (red q).length := fun c q => by
    rw [red_comp, red_cons_of_not _ hfg, Quiver.Path.length_comp, Quiver.Path.length_cons]
  induction q with
  | nil =>
    refine ⟨fun l hl => ?_, ?_, ?_⟩
    · rw [red_nil, Quiver.Path.length_nil] at hl
      have hl' : l < (red p).length := by omega
      have hne : ∀ (σ : ℕ → unitInterval) (v : unitInterval),
          Function.update σ ((red p).length + 1 - 1) v l = σ l := fun σ v =>
        Function.update_of_ne (by omega) _ _
      rw [Quiver.Path.comp_nil, Quiver.Path.comp_nil, par_cons_of_not _ _ hfg,
        par_cons_of_not _ _ hg, par_cons_of_not _ _ hf, red_cons_of_not _ hf,
        Quiver.Path.length_cons, hparp, hpendp, skip, if_pos hl', hne]
    · rw [Quiver.Path.comp_nil, par_cons_of_not _ _ hg, red_cons_of_not _ hf,
        Quiver.Path.length_cons, Nat.add_sub_cancel, Function.update_self,
        pend_cons_of_not _ _ hf, ht]
    · rw [Quiver.Path.comp_nil, Quiver.Path.comp_nil, pend_cons_of_not _ _ hg,
        pend_cons_of_not _ _ hfg, hskip _ le_rfl, Quiver.Path.length_cons]
  | cons q e ih =>
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    have hlast : t (((p.cons f).cons g).comp q).length =
        skip p.length t ((p.cons (f ≫ g)).comp q).length := by
      rw [hskip _ (by rw [Quiver.Path.length_comp, Quiver.Path.length_cons]; omega)]
      congr 1
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons]
      omega
    by_cases he : IsIdentity e
    · obtain ⟨h, rfl⟩ := he
      subst h
      simp only [Quiver.Path.comp_cons, red_cons_eqToHom, par_cons_eqToHom, pend_cons_eqToHom]
      exact ⟨ih₁, ih₂, by rw [ih₃, hlast]⟩
    · simp only [Quiver.Path.comp_cons, par_cons_of_not _ _ he, pend_cons_of_not _ _ he,
        red_cons_of_not _ he, Quiver.Path.length_cons, hlenA, hlenB]
      refine ⟨fun l hl => ?_, ?_, hlast⟩
      · by_cases hl' : l = (red p).length + (red q).length
        · have hidx : (red p).length + 1 + (red q).length - 1 = l := by omega
          have hidx' : (red p).length + 2 + (red q).length - 1 = l + 1 := by omega
          rw [hidx, hidx', Function.update_self, skip, if_neg (by omega), Function.update_self,
            ih₃]
        · rw [Function.update_of_ne (by omega), ih₁ l (by omega)]
          unfold skip
          by_cases hlr : l < (red p).length
          · rw [if_pos hlr, if_pos hlr, Function.update_of_ne (by omega)]
          · rw [if_neg hlr, if_neg hlr, Function.update_of_ne (by omega)]
      · rw [Function.update_of_ne (by omega)]
        exact ih₂

theorem red_cons_id (p : Quiver.Path x y) : red (p.cons (𝟙 y)) = red p :=
  red_cons_eqToHom p rfl

theorem par_cons_id (t : ℕ → unitInterval) (p : Quiver.Path x y) :
    par t (p.cons (𝟙 y)) = par t p :=
  par_cons_eqToHom t p rfl

theorem pend_cons_id (t : ℕ → unitInterval) (p : Quiver.Path x y) :
    pend t (p.cons (𝟙 y)) = pend t p * t p.length :=
  pend_cons_eqToHom t p rfl

theorem length_red_le (p : Quiver.Path x y) : (red p).length ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons p f ih =>
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      rw [red_cons_eqToHom, Quiver.Path.length_cons]
      omega
    · rw [red_cons_of_not p hf, Quiver.Path.length_cons, Quiver.Path.length_cons]
      omega

/-- The pending product of a nonempty sequence vanishes when the parameter after the sequence
is `0`. -/
theorem pend_eq_zero (t : ℕ → unitInterval) (p : Quiver.Path x y) (hp : 0 < p.length)
    (ht : t (p.length - 1) = 0) : pend t p = 0 := by
  cases p with
  | nil => exact absurd hp (lt_irrefl 0)
  | cons p f =>
    rw [Quiver.Path.length_cons, Nat.add_sub_cancel] at ht
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      rw [pend_cons_eqToHom, ht, mul_zero]
    · rw [pend_cons_of_not t p hf, ht]

/-- Multiplying the parameter after a nonempty sequence into the last parameter multiplies
the pending product. -/
theorem pend_merge (t : ℕ → unitInterval) (p : Quiver.Path x y) (hp : 0 < p.length) :
    pend (merge (p.length - 1) t) p = pend t p * t p.length := by
  cases p with
  | nil => exact absurd hp (lt_irrefl 0)
  | cons p f =>
    rw [Quiver.Path.length_cons, Nat.add_sub_cancel]
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      rw [pend_cons_eqToHom, pend_cons_eqToHom, merge_self,
        pend_congr p (t := merge p.length t) (t' := t) fun j hj => merge_of_lt t hj, mul_assoc]
    · rw [pend_cons_of_not _ p hf, pend_cons_of_not _ p hf, merge_self]

/-- The sequence of parameters that starts with the coordinates of a point of the cube
`[0, 1]^n` and continues with zeros. -/
def extendSeq {n : ℕ} (s : Fin n → unitInterval) (j : ℕ) : unitInterval :=
  if h : j < n then s ⟨j, h⟩ else 0

theorem extendSeq_of_lt {n : ℕ} (s : Fin n → unitInterval) {j : ℕ} (h : j < n) :
    extendSeq s j = s ⟨j, h⟩ :=
  dif_pos h

theorem extendSeq_restrict {n : ℕ} (t : ℕ → unitInterval) {j : ℕ} (h : j < n) :
    extendSeq (fun i : Fin n => t i) j = t j :=
  dif_pos h

theorem continuous_extendSeq {n : ℕ} :
    Continuous (extendSeq : (Fin n → unitInterval) → ℕ → unitInterval) := by
  refine continuous_pi fun j => ?_
  by_cases h : j < n
  · simp only [extendSeq, dif_pos h]
    exact continuous_apply _
  · simp only [extendSeq, dif_neg h]
    exact continuous_const

theorem continuous_pend (p : Quiver.Path x y) :
    Continuous fun t : ℕ → unitInterval => pend t p := by
  induction p with
  | nil => exact continuous_const
  | cons p f ih =>
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      simp only [pend_cons_eqToHom]
      exact ih.mul (continuous_apply _)
    · simp only [pend_cons_of_not _ p hf]
      exact continuous_apply _

theorem continuous_par (p : Quiver.Path x y) :
    Continuous fun t : ℕ → unitInterval => par t p := by
  induction p with
  | nil => exact continuous_const
  | cons p f ih =>
    by_cases hf : IsIdentity f
    · obtain ⟨h, rfl⟩ := hf
      subst h
      simp only [par_cons_eqToHom]
      exact ih
    · simp only [par_cons_of_not _ p hf]
      exact ih.update _ (continuous_pend p)

section Diagram

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  (M : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), Burnside.NoIdentity p →
    C((Fin (p.length - 1) → unitInterval) × X x, X y))

/-- The map of a sequence `p` of composable morphisms, from maps `M` given on the sequences
without identities: the map of `red p` at the parameters `par t p`. -/
noncomputable def ofNoIdentityMap ⦃x y : C⦄ (p : Quiver.Path x y) :
    C((Fin (p.length - 1) → unitInterval) × X x, X y) :=
  (M (red p) (noIdentity_red p)).comp
    ⟨fun q => (fun l : Fin ((red p).length - 1) => par (extendSeq q.1) p l, q.2),
      (continuous_pi fun l : Fin ((red p).length - 1) => (continuous_apply l.1).comp
        ((continuous_par p).comp (continuous_extendSeq.comp continuous_fst))).prodMk
        continuous_snd⟩

theorem ofNoIdentityMap_apply (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    ofNoIdentityMap M p (fun j => t j, a) =
      M (red p) (noIdentity_red p) (fun l => par t p l, a) := by
  change M (red p) _ (fun l => par (extendSeq fun j : Fin (p.length - 1) => t j) p l, a) = _
  rw [par_congr p (t := extendSeq fun j : Fin (p.length - 1) => t j) (t' := t)
    fun j hj => extendSeq_restrict t (by omega)]

/-- The maps of two equal sequences at parameters that agree are equal. -/
theorem map_congr {q q' : Quiver.Path x y} (hq : Burnside.NoIdentity q)
    (hq' : Burnside.NoIdentity q') (h : q = q') (σ σ' : ℕ → unitInterval)
    (hσ : ∀ l, l + 1 < q.length → σ l = σ' l) (a : X x) :
    M q hq (fun l => σ l, a) = M q' hq' (fun l => σ' l, a) := by
  subst h
  have hfun : (fun l : Fin (q.length - 1) => σ l) = fun l : Fin (q.length - 1) => σ' l :=
    funext fun l => hσ l (by have := l.2; omega)
  rw [hfun]

theorem ofNoIdentityMap_id_last (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    ofNoIdentityMap M (p.cons (𝟙 y)) (fun j => t j, a) =
      ofNoIdentityMap M p (fun j => t j, a) := by
  rw [ofNoIdentityMap_apply, ofNoIdentityMap_apply]
  exact map_congr M _ _ (red_cons_id p) _ _ (fun l _ => by rw [par_cons_id]) a

theorem ofNoIdentityMap_id_first (q : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    ofNoIdentityMap M ((𝟙 x : x ⟶ x).toPath.comp q) (fun j => t j, a) =
      ofNoIdentityMap M q (fun j => skip 0 t j, a) := by
  have hred : red (𝟙 x : x ⟶ x).toPath = red (Quiver.Path.nil : Quiver.Path x x) :=
    red_cons_id Quiver.Path.nil
  have hlen : (red (𝟙 x : x ⟶ x).toPath).length = 0 := by
    rw [hred, red_nil, Quiver.Path.length_nil]
  have key := comp_congr (A := (𝟙 x : x ⟶ x).toPath) (B := Quiver.Path.nil) (t := t)
    (t' := skip 0 t) hred (fun l hl => by omega) (fun h => by omega)
    (fun i => by
      rw [skip_of_le t (Nat.zero_le _), Quiver.Path.length_toPath, Quiver.Path.length_nil]
      exact congrArg t (by omega)) q
  rw [Quiver.Path.nil_comp] at key
  rw [ofNoIdentityMap_apply, ofNoIdentityMap_apply M q (skip 0 t)]
  exact map_congr M _ _ key.1 _ _ key.2.1 a

theorem ofNoIdentityMap_id_middle (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : X x) (hp : p.length ≠ 0) :
    ofNoIdentityMap M (p.comp ((𝟙 y : y ⟶ y).toPath.comp q)) (fun j => t j, a) =
      ofNoIdentityMap M (p.comp q) (fun j => merge (p.length - 1) t j, a) := by
  have hpath : p.comp ((𝟙 y : y ⟶ y).toPath.comp q) = (p.cons (𝟙 y)).comp q := by
    rw [← Quiver.Path.comp_assoc]
    rfl
  have key := comp_congr (A := p.cons (𝟙 y)) (B := p) (t := t) (t' := merge (p.length - 1) t)
    (red_cons_id p)
    (fun l _ => by
      rw [par_cons_id, par_congr p (t := t) (t' := merge (p.length - 1) t)
        fun j hj => (merge_of_lt t (by omega)).symm])
    (fun _ => by rw [pend_cons_id, pend_merge t p (by omega)])
    (fun i => by
      rw [merge_of_gt t (by omega), Quiver.Path.length_cons]
      exact congrArg t (by omega)) q
  rw [ofNoIdentityMap_apply, ofNoIdentityMap_apply M (p.comp q) (merge (p.length - 1) t), hpath]
  exact map_congr M _ _ key.1 _ _ key.2.1 a

variable {base : ∀ c, X c}

/-- The map of a sequence of length zero is the identity, if the map of the empty sequence
is. -/
theorem map_of_length_eq_zero
    (hnil : ∀ (x : C) (h : Burnside.NoIdentity (Quiver.Path.nil : Quiver.Path x x))
      (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval) (a : X x),
      M Quiver.Path.nil h (t, a) = a)
    (q : Quiver.Path x x) (hq : Burnside.NoIdentity q) (hlen : q.length = 0)
    (s : Fin (q.length - 1) → unitInterval) (a : X x) : M q hq (s, a) = a := by
  obtain rfl := Quiver.Path.eq_nil_of_length_zero q hlen
  exact hnil x hq s a

theorem ofNoIdentityMap_zero
    (hnil : ∀ (x : C) (h : Burnside.NoIdentity (Quiver.Path.nil : Quiver.Path x x))
      (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval) (a : X x),
      M Quiver.Path.nil h (t, a) = a)
    (hzero : ∀ ⦃x y z : C⦄ (p : Quiver.Path x y) (q : Quiver.Path y z)
      (hp : Burnside.NoIdentity p) (hq : Burnside.NoIdentity q)
      (hpq : Burnside.NoIdentity (p.comp q)) (t : ℕ → unitInterval) (a : X x),
      0 < p.length → 0 < q.length → t (p.length - 1) = 0 →
        M (p.comp q) hpq (fun j => t j, a) =
          M q hq (fun j => t (p.length + j), M p hp (fun j => t j, a)))
    (p : Quiver.Path x y) (q : Quiver.Path y z) (t : ℕ → unitInterval) (a : X x)
    (ht : t (p.length - 1) = 0) :
    ofNoIdentityMap M (p.comp q) (fun j => t j, a) =
      ofNoIdentityMap M q (fun j => t (p.length + j), ofNoIdentityMap M p (fun j => t j, a)) := by
  obtain ⟨c₁, c₂, -, -, c₅⟩ := par_pend_comp t p q
  have hR := ofNoIdentityMap_apply M q (fun j => t (p.length + j))
    (M (red p) (noIdentity_red p) (fun l => par t p l, a))
  rw [ofNoIdentityMap_apply M p t a, ofNoIdentityMap_apply M (p.comp q) t a]
  refine Eq.trans ?_ hR.symm
  by_cases hp0 : (red p).length = 0
  · have hxy := Quiver.Path.eq_of_length_zero (red p) hp0
    subst hxy
    rw [map_of_length_eq_zero M hnil (red p) (noIdentity_red p) hp0]
    have hredpq : red (p.comp q) = red q := by
      rw [red_comp, Quiver.Path.eq_nil_of_length_zero (red p) hp0, Quiver.Path.nil_comp]
    refine map_congr M _ _ hredpq _ _ (fun l hl => ?_) a
    rw [hredpq] at hl
    have h := c₂ l hl
    rwa [hp0, Nat.zero_add] at h
  · by_cases hq0 : (red q).length = 0
    · have hyz := Quiver.Path.eq_of_length_zero (red q) hq0
      subst hyz
      rw [map_of_length_eq_zero M hnil (red q) (noIdentity_red q) hq0]
      have hredpq : red (p.comp q) = red p := by
        rw [red_comp, Quiver.Path.eq_nil_of_length_zero (red q) hq0, Quiver.Path.comp_nil]
      refine map_congr M _ _ hredpq _ _ (fun l hl => ?_) a
      rw [hredpq] at hl
      exact c₁ l hl
    · have hplen : 0 < p.length := lt_of_lt_of_le (by omega) (length_red_le p)
      have hσ0 : par t (p.comp q) ((red p).length - 1) = 0 :=
        c₅ (by omega) (by omega) (pend_eq_zero t p hplen ht)
      have hpq : Burnside.NoIdentity ((red p).comp (red q)) :=
        (Burnside.noIdentity_comp _ _).2 ⟨noIdentity_red p, noIdentity_red q⟩
      have h₁ := map_congr M (noIdentity_red (p.comp q)) hpq (red_comp p q)
        (par t (p.comp q)) (par t (p.comp q)) (fun _ _ => rfl) a
      have h₂ := hzero (red p) (red q) (noIdentity_red p) (noIdentity_red q) hpq
        (par t (p.comp q)) a (by omega) (by omega) hσ0
      have h₃ := map_congr M (noIdentity_red p) (noIdentity_red p) rfl (par t (p.comp q))
        (par t p) c₁ a
      have h₄ := map_congr M (noIdentity_red q) (noIdentity_red q) rfl
        (fun l => par t (p.comp q) ((red p).length + l)) (par (fun j => t (p.length + j)) q) c₂
        (M (red p) (noIdentity_red p) (fun l => par t p l, a))
      rw [h₁, h₂, h₃]
      exact h₄

theorem ofNoIdentityMap_one {m : ℕ} (hC : Burnside.ChainLengthLE C m)
    (hone : ∀ ⦃w x y z z' : C⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
      (q : Quiver.Path z z') (h : Burnside.NoIdentity ((p.cons f).comp (g.toPath.comp q)))
      (h' : Burnside.NoIdentity ((p.cons (f ≫ g)).comp q)) (t : ℕ → unitInterval) (a : X w),
      t p.length = 1 →
        M ((p.cons f).comp (g.toPath.comp q)) h (fun j => t j, a) =
          M ((p.cons (f ≫ g)).comp q) h' (fun j => skip p.length t j, a))
    {w z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z')
    (t : ℕ → unitInterval) (a : X w) (ht : t p.length = 1) :
    ofNoIdentityMap M ((p.cons f).comp (g.toPath.comp q)) (fun j => t j, a) =
      ofNoIdentityMap M ((p.cons (f ≫ g)).comp q) (fun j => skip p.length t j, a) := by
  have hpath : (p.cons f).comp (g.toPath.comp q) = ((p.cons f).cons g).comp q := by
    rw [← Quiver.Path.comp_assoc]
    rfl
  have hparp : par (skip p.length t) p = par t p :=
    par_congr p fun j hj => skip_of_lt t (by omega)
  have hpendp : pend (skip p.length t) p = pend t p :=
    pend_congr p fun j hj => skip_of_lt t hj
  have hsk : skip p.length t p.length = t (p.length + 1) := skip_of_le t le_rfl
  rw [ofNoIdentityMap_apply, ofNoIdentityMap_apply M _ (skip p.length t), hpath]
  by_cases hf : IsIdentity f
  · obtain ⟨h, rfl⟩ := hf
    subst h
    by_cases hg : IsIdentity g
    · obtain ⟨h, rfl⟩ := hg
      subst h
      have key := comp_congr (A := (p.cons (eqToHom rfl)).cons (eqToHom rfl))
        (B := p.cons (eqToHom rfl ≫ eqToHom rfl)) (t := t) (t' := skip p.length t)
        (by rw [eqToHom_trans, red_cons_eqToHom, red_cons_eqToHom])
        (fun l _ => by
          rw [eqToHom_trans, par_cons_eqToHom, par_cons_eqToHom, par_cons_eqToHom, hparp])
        (fun _ => by
          rw [eqToHom_trans, pend_cons_eqToHom, pend_cons_eqToHom, pend_cons_eqToHom, hpendp,
            hsk, ht, mul_one, Quiver.Path.length_cons])
        (fun i => by
          rw [skip_of_le t (by rw [Quiver.Path.length_cons]; omega)]
          exact congrArg t (by simp only [Quiver.Path.length_cons]; omega)) q
      exact map_congr M _ _ key.1 _ _ key.2.1 a
    · have hg' : ¬ IsIdentity (eqToHom rfl ≫ g) := by
        rw [eqToHom_refl, Category.id_comp]
        exact hg
      have key := comp_congr (A := (p.cons (eqToHom rfl)).cons g)
        (B := p.cons (eqToHom rfl ≫ g)) (t := t) (t' := skip p.length t)
        (by
          rw [red_cons_of_not _ hg, red_cons_of_not _ hg', red_cons_eqToHom, eqToHom_refl,
            Category.id_comp])
        (fun l _ => by
          rw [par_cons_of_not _ _ hg, par_cons_of_not _ _ hg', par_cons_eqToHom,
            red_cons_eqToHom, pend_cons_eqToHom, hparp, hpendp, ht, mul_one])
        (fun _ => by
          rw [pend_cons_of_not _ _ hg, pend_cons_of_not _ _ hg', hsk, Quiver.Path.length_cons])
        (fun i => by
          rw [skip_of_le t (by rw [Quiver.Path.length_cons]; omega)]
          exact congrArg t (by simp only [Quiver.Path.length_cons]; omega)) q
      exact map_congr M _ _ key.1 _ _ key.2.1 a
  · by_cases hg : IsIdentity g
    · obtain ⟨h, rfl⟩ := hg
      subst h
      have hf' : ¬ IsIdentity (f ≫ eqToHom rfl) := by
        rw [eqToHom_refl, Category.comp_id]
        exact hf
      have key := comp_congr (A := (p.cons f).cons (eqToHom rfl))
        (B := p.cons (f ≫ eqToHom rfl)) (t := t) (t' := skip p.length t)
        (by
          rw [red_cons_eqToHom, red_cons_of_not _ hf, red_cons_of_not _ hf', eqToHom_refl,
            Category.comp_id])
        (fun l _ => by
          rw [par_cons_eqToHom, par_cons_of_not _ _ hf, par_cons_of_not _ _ hf', hparp, hpendp])
        (fun _ => by
          rw [pend_cons_eqToHom, pend_cons_of_not _ _ hf, pend_cons_of_not _ _ hf', hsk, ht,
            one_mul, Quiver.Path.length_cons])
        (fun i => by
          rw [skip_of_le t (by rw [Quiver.Path.length_cons]; omega)]
          exact congrArg t (by simp only [Quiver.Path.length_cons]; omega)) q
      exact map_congr M _ _ key.1 _ _ key.2.1 a
    · have hfg : ¬ IsIdentity (f ≫ g) :=
        (not_isIdentity_iff _).2 (hC.comp_ne_eqToHom f g ((not_isIdentity_iff f).1 hf)
          ((not_isIdentity_iff g).1 hg))
      obtain ⟨k₁, k₂, -⟩ := par_pend_contract t p hf hg hfg ht q
      have hredA : red (((p.cons f).cons g).comp q) =
          ((red p).cons f).comp (g.toPath.comp (red q)) := by
        rw [red_comp, red_cons_of_not _ hg, red_cons_of_not _ hf, ← Quiver.Path.comp_assoc]
        rfl
      have hredB : red ((p.cons (f ≫ g)).comp q) = ((red p).cons (f ≫ g)).comp (red q) := by
        rw [red_comp, red_cons_of_not _ hfg]
      have hA : Burnside.NoIdentity (((red p).cons f).comp (g.toPath.comp (red q))) :=
        hredA ▸ noIdentity_red _
      have hB : Burnside.NoIdentity (((red p).cons (f ≫ g)).comp (red q)) :=
        hredB ▸ noIdentity_red _
      have h₁ := map_congr M (noIdentity_red _) hA hredA (par t (((p.cons f).cons g).comp q))
        (par t (((p.cons f).cons g).comp q)) (fun _ _ => rfl) a
      have h₂ := hone (red p) f g (red q) hA hB (par t (((p.cons f).cons g).comp q)) a k₂
      have h₃ := map_congr M hB (noIdentity_red _) hredB.symm
        (skip (red p).length (par t (((p.cons f).cons g).comp q)))
        (par (skip p.length t) ((p.cons (f ≫ g)).comp q))
        (fun l hl => by
          rw [Quiver.Path.length_comp, Quiver.Path.length_cons] at hl
          exact (k₁ l hl).symm) a
      rw [h₁, h₂]
      exact h₃

/-- A sequence without identities is left unchanged when its identities are removed. -/
theorem red_of_noIdentity {p : Quiver.Path x y} (hp : Burnside.NoIdentity p) : red p = p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    rw [Burnside.noIdentity_cons] at hp
    rw [red_cons_of_not p ((not_isIdentity_iff f).2 hp.2), ih hp.1]

/-- The parameters of a sequence without identities are left unchanged when its identities are
removed. -/
theorem par_of_noIdentity (t : ℕ → unitInterval) {p : Quiver.Path x y}
    (hp : Burnside.NoIdentity p) {l : ℕ} (hl : l + 1 < p.length) : par t p l = t l := by
  induction p with
  | nil => exact absurd hl (by simp)
  | cons p f ih =>
    rw [Burnside.noIdentity_cons] at hp
    have hf := (not_isIdentity_iff f).2 hp.2
    rw [Quiver.Path.length_cons] at hl
    rw [par_cons_of_not t p hf, red_of_noIdentity hp.1]
    by_cases hlp : l = p.length - 1
    · rw [hlp, Function.update_self]
      cases p with
      | nil => exact absurd hl (by simp)
      | cons p' f' =>
        rw [Burnside.noIdentity_cons] at hp
        rw [pend_cons_of_not t p' ((not_isIdentity_iff f').2 hp.1.2), Quiver.Path.length_cons,
          Nat.add_sub_cancel]
    · rw [Function.update_of_ne hlp]
      exact ih hp.1 (by omega)

/-- **Homotopy coherent diagrams from sequences of non-identity morphisms.** Let the
sequences of composable non-identity morphisms of `C` have bounded length. Maps `M` given on
these sequences, compatible with base points, with the composition of maps where a parameter
is `0` and with the composition in `C` where a parameter is `1`, extend to a homotopy coherent
diagram: the map of a sequence `p` is the map of the sequence `red p` without the identities of
`p`, at the parameters `par t p`, and the map of a sequence `p` without identities is the given
map `M p`. -/
theorem exists_of_noIdentity {m : ℕ} (hC : Burnside.ChainLengthLE C m)
    (hbase : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : Burnside.NoIdentity p)
      (t : Fin (p.length - 1) → unitInterval), M p hp (t, base x) = base y)
    (hnil : ∀ (x : C) (h : Burnside.NoIdentity (Quiver.Path.nil : Quiver.Path x x))
      (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval) (a : X x),
      M Quiver.Path.nil h (t, a) = a)
    (hzero : ∀ ⦃x y z : C⦄ (p : Quiver.Path x y) (q : Quiver.Path y z)
      (hp : Burnside.NoIdentity p) (hq : Burnside.NoIdentity q)
      (hpq : Burnside.NoIdentity (p.comp q)) (t : ℕ → unitInterval) (a : X x),
      0 < p.length → 0 < q.length → t (p.length - 1) = 0 →
        M (p.comp q) hpq (fun j => t j, a) =
          M q hq (fun j => t (p.length + j), M p hp (fun j => t j, a)))
    (hone : ∀ ⦃w x y z z' : C⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
      (q : Quiver.Path z z') (h : Burnside.NoIdentity ((p.cons f).comp (g.toPath.comp q)))
      (h' : Burnside.NoIdentity ((p.cons (f ≫ g)).comp q)) (t : ℕ → unitInterval) (a : X w),
      t p.length = 1 →
        M ((p.cons f).comp (g.toPath.comp q)) h (fun j => t j, a) =
          M ((p.cons (f ≫ g)).comp q) h' (fun j => skip p.length t j, a)) :
    ∃ D : HomotopyCoherentDiagram X base,
      (∀ ⦃x y : C⦄ (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x),
        D.map p (fun j => t j, a) = M (red p) (noIdentity_red p) (fun l => par t p l, a)) ∧
      ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : Burnside.NoIdentity p) (t : ℕ → unitInterval)
        (a : X x), D.map p (fun j => t j, a) = M p hp (fun j => t j, a) :=
  ⟨{ map := fun {_ _} p => ofNoIdentityMap M p
     map_base := fun p _ => hbase (red p) (noIdentity_red p) _
     map_nil := fun x _ a => hnil x (noIdentity_red Quiver.Path.nil) _ a
     map_zero := fun p q t a ht => ofNoIdentityMap_zero M hnil hzero p q t a ht
     map_one := fun p f g q t a ht => ofNoIdentityMap_one M hC hone p f g q t a ht
     map_id_first := fun q t a => ofNoIdentityMap_id_first M q t a
     map_id_middle := fun p q t a hp _ => ofNoIdentityMap_id_middle M p q t a hp
     map_id_last := fun p t a => ofNoIdentityMap_id_last M p t a },
    fun _ _ p t a => ofNoIdentityMap_apply M p t a,
    fun _ _ p hp t a => by
      change ofNoIdentityMap M p (fun j => t j, a) = _
      rw [ofNoIdentityMap_apply]
      exact map_congr M (noIdentity_red p) hp (red_of_noIdentity hp) _ _
        (fun l hl => par_of_noIdentity t hp (by rwa [red_of_noIdentity hp] at hl)) a⟩

/-- **Homotopy coherent diagrams from sequences of non-identity morphisms, with their maps.**
In `exists_of_noIdentity` the diagram may be chosen so that its map on every sequence `p`
without identities is the given map `M p`. -/
theorem exists_of_noIdentity_map_eq {m : ℕ} (hC : Burnside.ChainLengthLE C m)
    (hbase : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : Burnside.NoIdentity p)
      (t : Fin (p.length - 1) → unitInterval), M p hp (t, base x) = base y)
    (hnil : ∀ (x : C) (h : Burnside.NoIdentity (Quiver.Path.nil : Quiver.Path x x))
      (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval) (a : X x),
      M Quiver.Path.nil h (t, a) = a)
    (hzero : ∀ ⦃x y z : C⦄ (p : Quiver.Path x y) (q : Quiver.Path y z)
      (hp : Burnside.NoIdentity p) (hq : Burnside.NoIdentity q)
      (hpq : Burnside.NoIdentity (p.comp q)) (t : ℕ → unitInterval) (a : X x),
      0 < p.length → 0 < q.length → t (p.length - 1) = 0 →
        M (p.comp q) hpq (fun j => t j, a) =
          M q hq (fun j => t (p.length + j), M p hp (fun j => t j, a)))
    (hone : ∀ ⦃w x y z z' : C⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
      (q : Quiver.Path z z') (h : Burnside.NoIdentity ((p.cons f).comp (g.toPath.comp q)))
      (h' : Burnside.NoIdentity ((p.cons (f ≫ g)).comp q)) (t : ℕ → unitInterval) (a : X w),
      t p.length = 1 →
        M ((p.cons f).comp (g.toPath.comp q)) h (fun j => t j, a) =
          M ((p.cons (f ≫ g)).comp q) h' (fun j => skip p.length t j, a)) :
    ∃ D : HomotopyCoherentDiagram X base, ∀ ⦃x y : C⦄ (p : Quiver.Path x y)
      (hp : Burnside.NoIdentity p) (t : ℕ → unitInterval) (a : X x),
      D.map p (fun j => t j, a) = M p hp (fun j => t j, a) :=
  (exists_of_noIdentity M hC hbase hnil hzero hone).imp fun _ h => h.2

end Diagram

end HomotopyCoherentDiagram
