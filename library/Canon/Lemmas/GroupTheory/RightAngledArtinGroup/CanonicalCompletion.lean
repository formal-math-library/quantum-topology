/-
Canonical completion and retraction in a right-angled Artin group.
-/
import Canon.GroupTheory.VirtualRetract
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.Words
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Canonical completion and retraction

Let `H` be a subgroup of a right-angled Artin group and `C` a set of group elements containing
`1`, invariant under left translation by `H` with finitely many orbits, connected in the Cayley
graph and closed under completing the corners of commuting squares (for example a convex set).
Then `H` is a virtual retract.

Right multiplication by a generator `a` is a partial bijection of `C`. It is completed to a
permutation by sending the last element of each maximal `a`-string to its first element; a
string that has a last element has a first one, as there are finitely many orbits. The completed
permutations still commute along the edges of the graph, so the group acts on `C`, commuting with
`H`. The elements that send `1` into `H` form a subgroup of finite index, and reading off that
element of `H` is the retraction. This is the combinatorial form, inside the Artin group, of the
completion of Haglund and Wise.

## Main results

* `SimpleGraph.RightAngledArtinGroup.isVirtualRetract_of_square_closed`
* `Subgroup.IsVirtualRetract.of_map`
-/

open Subgroup

/-- A subgroup whose image under an injective homomorphism is a virtual retract is itself a
virtual retract. -/
theorem Subgroup.IsVirtualRetract.of_map {P A : Type*} [Group P] [Group A] {f : P →* A}
    (hf : Function.Injective f) {H : Subgroup P} (h : (H.map f).IsVirtualRetract) :
    H.IsVirtualRetract := by
  obtain ⟨K, hle, r, hK, hfix⟩ := h
  let e : H ≃* H.map f := H.equivMapOfInjective f hf
  refine ⟨K.comap f, map_le_iff_le_comap.mp hle,
    e.symm.toMonoidHom.comp (r.comp (f.subgroupComap K)), ?_, fun a => ?_⟩
  · refine ⟨?_⟩
    rw [index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (h := hK)).relIndex_ne_zero
  · apply e.injective
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    exact hfix (e a)

namespace SimpleGraph.RightAngledArtinGroup

variable {A : Type*} [Group A] (C : Set A)

open Classical in
/-- The number of steps back along `x` from `g` to the first element of its string in `C`. -/
private noncomputable def backLength (x g : A) : ℕ :=
  if h : ∃ n, g * x⁻¹ ^ (n + 1) ∉ C then Nat.find h else 0

open Classical in
/-- Right multiplication by `x` on `C`, completed by sending the end of a string to its start. -/
private noncomputable def move (x g : A) : A :=
  if g * x ∈ C then g * x else g * x⁻¹ ^ backLength C x g

variable {C}

/-- Every string along `x` that has an end has a start. -/
private def Stops (C : Set A) (x : A) : Prop :=
  ∀ g ∈ C, g * x ∉ C → ∃ n, g * x⁻¹ ^ (n + 1) ∉ C

/-- Completing corners of squares with sides `x` and `y`. -/
private def Square (C : Set A) (x y : A) : Prop :=
  ∀ g ∈ C, g * x ∈ C → g * y ∈ C → g * x * y ∈ C

/-- The elements back to the start of a string stay in `C`. -/
private theorem pow_back_mem {x g : A} (hg : g ∈ C) {i : ℕ} (hi : i ≤ backLength C x g) :
    g * x⁻¹ ^ i ∈ C := by
  classical
  rcases i with - | i
  · simpa using hg
  · simp only [backLength] at hi
    split at hi
    · rename_i h
      exact not_not.mp (Nat.find_min h (Nat.lt_of_succ_le hi))
    · omega

/-- The completed move keeps `C`. -/
private theorem move_mem {x g : A} (hg : g ∈ C) : move C x g ∈ C := by
  unfold move
  split
  · assumption
  · exact pow_back_mem hg le_rfl

/-- One step before the start of a string is outside `C`. -/
private theorem back_succ_notMem {x g : A} (hx : Stops C x) (hg : g ∈ C) (hgx : g * x ∉ C) :
    g * x⁻¹ ^ (backLength C x g + 1) ∉ C := by
  classical
  have h := hx g hg hgx
  rw [backLength, dif_pos h]
  exact Nat.find_spec h

/-- The number of steps back is determined by its two properties. -/
private theorem backLength_eq {x g : A} {k : ℕ} (hk : g * x⁻¹ ^ (k + 1) ∉ C)
    (h : ∀ i < k, g * x⁻¹ ^ (i + 1) ∈ C) : backLength C x g = k := by
  classical
  rw [backLength, dif_pos ⟨k, hk⟩, Nat.find_eq_iff]
  exact ⟨hk, fun i hi hn => hn (h i hi)⟩

/-- The completed moves along `x` and `x⁻¹` are inverse. -/
private theorem move_inv_move {x g : A} (hx : Stops C x) (hg : g ∈ C) :
    move C x⁻¹ (move C x g) = g := by
  by_cases hgx : g * x ∈ C
  · simp [move, hgx, hg]
  · have hlast := back_succ_notMem hx hg hgx
    have hmove : move C x g = g * x⁻¹ ^ backLength C x g := if_neg hgx
    have hout : move C x g * x⁻¹ ∉ C := by rwa [hmove, mul_assoc, ← pow_succ]
    have hk : backLength C x⁻¹ (move C x g) = backLength C x g := by
      refine backLength_eq ?_ fun i hi => ?_
      · rw [hmove, inv_inv, pow_succ, ← mul_assoc, inv_pow, inv_mul_cancel_right]
        exact hgx
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hi
        rw [hmove, inv_inv, hj, show i + j + 1 = j + (i + 1) by omega, pow_add, inv_pow x (i + 1),
          ← mul_assoc, inv_mul_cancel_right]
        exact pow_back_mem hg (by omega)
    rw [move, if_neg hout, hk, hmove, inv_inv, inv_pow, inv_mul_cancel_right]

/-- Left translation by an element preserving `C` commutes with the completed moves. -/
private theorem move_smul {x h : A} (hC : ∀ g, h * g ∈ C ↔ g ∈ C) (g : A) :
    move C x (h * g) = h * move C x g := by
  classical
  have hb : backLength C x (h * g) = backLength C x g := by
    simp only [backLength, mul_assoc, hC]
  by_cases hgx : g * x ∈ C
  · simp [move, mul_assoc, hC, hgx]
  · simp [move, mul_assoc, hC, hgx, hb]

/-- An edge in a commuting direction carries membership of a neighbour to the parallel one. -/
private theorem mul_mem_iff {x y g : A} (hc : Commute x y) (h₁ : Square C x y)
    (h₂ : Square C x y⁻¹) (hg : g ∈ C) (hgy : g * y ∈ C) : g * y * x ∈ C ↔ g * x ∈ C := by
  constructor
  · intro h
    have e : g * y * x * y⁻¹ = g * x := by
      rw [mul_assoc g y x, ← hc.eq]; group
    simpa [e] using h₂ (g * y) hgy h (by simpa using hg)
  · intro h
    have e : g * x * y = g * y * x := by rw [mul_assoc, hc.eq, ← mul_assoc]
    exact e ▸ h₁ g hg h hgy

/-- A completed move commutes with a step in a commuting direction inside `C`. -/
private theorem move_mul {x y g : A} (hc : Commute x y) (hs : Stops C x) (h₁ : Square C x y)
    (h₂ : Square C x y⁻¹) (h₃ : Square C x⁻¹ y) (h₄ : Square C x⁻¹ y⁻¹) (hg : g ∈ C)
    (hgy : g * y ∈ C) : move C x (g * y) = move C x g * y := by
  by_cases hgx : g * x ∈ C
  · rw [move, if_pos ((mul_mem_iff hc h₁ h₂ hg hgy).mpr hgx), move, if_pos hgx, mul_assoc,
      ← hc.eq, ← mul_assoc]
  · have hgyx : g * y * x ∉ C := fun h => hgx ((mul_mem_iff hc h₁ h₂ hg hgy).mp h)
    have hmove : ∀ i, g * y * x⁻¹ ^ i = g * x⁻¹ ^ i * y := fun i => by
      rw [mul_assoc, mul_assoc, ((hc.inv_left).pow_left i).eq]
    have hmem : ∀ i ≤ backLength C x g, g * y * x⁻¹ ^ i ∈ C := by
      intro i hi
      induction i with
      | zero => simpa using hgy
      | succ i ih =>
        have hi' := pow_back_mem (x := x) hg hi
        rw [pow_succ, ← mul_assoc] at hi'
        rw [pow_succ, ← mul_assoc, hmove i]
        exact (mul_mem_iff hc.inv_left h₃ h₄ (pow_back_mem hg (by omega))
          (hmove i ▸ ih (by omega))).mpr hi'
    have hb : backLength C x (g * y) = backLength C x g := by
      refine backLength_eq (fun h => ?_) fun i hi => hmem (i + 1) (by omega)
      rw [pow_succ, ← mul_assoc, hmove] at h
      have := (mul_mem_iff hc.inv_left h₃ h₄ (pow_back_mem hg le_rfl)
        (hmove _ ▸ hmem _ le_rfl)).mp h
      rw [mul_assoc, ← pow_succ] at this
      exact back_succ_notMem hs hg hgx this
    simp only [move, if_neg hgx, if_neg hgyx, hb, hmove]

/-- A completed move commutes with a string of steps in a commuting direction inside `C`. -/
private theorem move_mul_pow {x y g : A} (hc : Commute x y) (hs : Stops C x)
    (h₁ : Square C x y) (h₂ : Square C x y⁻¹) (h₃ : Square C x⁻¹ y) (h₄ : Square C x⁻¹ y⁻¹) :
    ∀ n : ℕ, (∀ i ≤ n, g * y ^ i ∈ C) → move C x (g * y ^ n) = move C x g * y ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hi
    have hlast : g * y ^ n * y ∈ C := by simpa [pow_succ, mul_assoc] using hi (n + 1) le_rfl
    rw [pow_succ, ← mul_assoc, move_mul hc hs h₁ h₂ h₃ h₄ (hi n (by omega)) hlast,
      ih fun i h => hi i (by omega), mul_assoc]

/-- Completed moves in two commuting directions commute. -/
private theorem move_comm {x y : A} (hc : Commute x y) (hsx : Stops C x) (hsy : Stops C y)
    (h₁ : Square C x y) (h₂ : Square C x y⁻¹) (h₃ : Square C x⁻¹ y) (h₄ : Square C x⁻¹ y⁻¹)
    (k₁ : Square C y x) (k₂ : Square C y x⁻¹) (k₃ : Square C y⁻¹ x) (k₄ : Square C y⁻¹ x⁻¹)
    {g : A} (hg : g ∈ C) : move C x (move C y g) = move C y (move C x g) := by
  by_cases hgy : g * y ∈ C <;> by_cases hgx : g * x ∈ C
  · rw [show move C y g = g * y from if_pos hgy, show move C x g = g * x from if_pos hgx,
      move_mul hc hsx h₁ h₂ h₃ h₄ hg hgy, move_mul hc.symm hsy k₁ k₂ k₃ k₄ hg hgx,
      show move C y g = g * y from if_pos hgy, show move C x g = g * x from if_pos hgx,
      mul_assoc, mul_assoc, hc.eq]
  · have ey : move C y g = g * y := if_pos hgy
    have ex : move C x g = g * x⁻¹ ^ backLength C x g := if_neg hgx
    rw [ey, move_mul hc hsx h₁ h₂ h₃ h₄ hg hgy, ex,
      move_mul_pow hc.symm.inv_right hsy k₂ (by simpa using k₁) k₄ (by simpa using k₃) _
        fun i hi => pow_back_mem hg hi, ey, mul_assoc, mul_assoc,
      (hc.inv_left.pow_left _).eq]
  · have ey : move C y g = g * y⁻¹ ^ backLength C y g := if_neg hgy
    have ex : move C x g = g * x := if_pos hgx
    rw [ex, move_mul hc.symm hsy k₁ k₂ k₃ k₄ hg hgx, ey,
      move_mul_pow hc.inv_right hsx h₂ (by simpa using h₁) h₄ (by simpa using h₃) _
        fun i hi => pow_back_mem hg hi, ex, mul_assoc, mul_assoc,
      (hc.inv_right.pow_right _).eq]
  · have ey : move C y g = g * y⁻¹ ^ backLength C y g := if_neg hgy
    have ex : move C x g = g * x⁻¹ ^ backLength C x g := if_neg hgx
    rw [ey, move_mul_pow hc.inv_right hsx h₂ (by simpa using h₁) h₄ (by simpa using h₃) _
        fun i hi => pow_back_mem hg hi, ex,
      move_mul_pow hc.symm.inv_right hsy k₂ (by simpa using k₁) k₄ (by simpa using k₃) _
        fun i hi => pow_back_mem hg hi, ey, mul_assoc, mul_assoc,
      ((hc.inv_left.inv_right.pow_left _).pow_right _).eq]

/-- Finitely many orbits make every string with an end have a start. -/
private theorem stops_of_finite {H : Subgroup A} {F : Set A} (hF : F.Finite)
    (hH : ∀ h ∈ H, ∀ g ∈ C, h * g ∈ C) (hC : ∀ g ∈ C, ∃ h ∈ H, ∃ f ∈ F, g = h * f) (x : A) :
    Stops C x := by
  intro g hg hgx
  by_contra hall
  simp only [not_exists, not_not] at hall
  choose h hh f hf hfeq using fun n : ℕ => hC _ (hall n)
  have := hF.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (⟨f n, hf n⟩ : F)
  have heq' : f i = f j := congrArg Subtype.val heq
  have hmem : ∀ d, g * x⁻¹ ^ d ∈ C := fun d => match d with
    | 0 => by simpa using hg
    | d + 1 => hall d
  have key : ∀ m n, m < n → f m = f n → False := fun m n hmn e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have e₁ : h m * (h (m + d + 1))⁻¹ * (g * x⁻¹ ^ (m + d + 1 + 1)) = g * x⁻¹ ^ (m + 1) := by
      rw [hfeq, hfeq m, e]; group
    rw [show m + d + 1 + 1 = d + 1 + (m + 1) by omega, pow_add, ← mul_assoc g, ← mul_assoc,
      mul_left_inj, pow_succ, ← mul_assoc g, ← mul_assoc, mul_inv_eq_iff_eq_mul] at e₁
    exact hgx (e₁ ▸ hH _ (mul_mem (hh m) (inv_mem (hh _))) _ (hmem d))
  exact (Nat.lt_or_gt_of_ne hij).elim (fun h => key i j h heq') fun h => key j i h heq'.symm

variable {V : Type*} {G : SimpleGraph V}

/-- **Canonical completion and retraction.** A subgroup `H` of a right-angled Artin group is a
virtual retract if some set `C` of elements contains `1`, is invariant under left translation by
`H` with finitely many orbits, is connected by edges of the Cayley graph, and contains with three
corners of a commuting square also the fourth. -/
theorem isVirtualRetract_of_square_closed (H : Subgroup G.RightAngledArtinGroup)
    (C : Set G.RightAngledArtinGroup) (one_mem : 1 ∈ C)
    (mul_mem_left : ∀ h ∈ H, ∀ g ∈ C, h * g ∈ C)
    (finite_orbits : ∃ F : Set G.RightAngledArtinGroup, F.Finite ∧
      ∀ g ∈ C, ∃ h ∈ H, ∃ f ∈ F, g = h * f)
    (square : ∀ u v, G.Adj u v → ∀ x y,
      (x = G.artinGenerator u ∨ x = (G.artinGenerator u)⁻¹) →
      (y = G.artinGenerator v ∨ y = (G.artinGenerator v)⁻¹) →
      ∀ g ∈ C, g * x ∈ C → g * y ∈ C → g * x * y ∈ C)
    (connected : ∀ g ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ ∃ v,
      b = a * G.artinGenerator v ∨ b = a * (G.artinGenerator v)⁻¹) 1 g) :
    H.IsVirtualRetract := by
  obtain ⟨F, hFfin, hF⟩ := finite_orbits
  have stops : ∀ x, Stops C x := stops_of_finite hFfin mul_mem_left hF
  have hiff : ∀ h ∈ H, ∀ g, h * g ∈ C ↔ g ∈ C := fun h hh g =>
    ⟨fun hg => by simpa using mul_mem_left _ (inv_mem hh) _ hg, mul_mem_left h hh g⟩
  -- the permutation of a generator
  let σ : V → Equiv.Perm C := fun v =>
    { toFun := fun g => ⟨move C (G.artinGenerator v)⁻¹ g, move_mem g.2⟩
      invFun := fun g => ⟨move C (G.artinGenerator v) g, move_mem g.2⟩
      left_inv := fun g => Subtype.ext (by
        have e := move_inv_move (stops (G.artinGenerator v)⁻¹) g.2
        rwa [inv_inv] at e)
      right_inv := fun g => Subtype.ext (move_inv_move (stops _) g.2) }
  have hσ : ∀ r ∈ G.edgeCommutators, FreeGroup.lift σ r = 1 := by
    rintro r ⟨u, v, huv, rfl⟩
    have hc := commute_artinGenerator G huv
    have sq := fun x y hx hy => square u v huv x y hx hy
    have sq' := fun x y hx hy => square v u huv.symm x y hx hy
    have e : σ u * σ v = σ v * σ u := Equiv.ext fun g => Subtype.ext <|
      move_comm hc.inv_inv (stops _) (stops _)
        (sq _ _ (Or.inr rfl) (Or.inr rfl)) (sq _ _ (Or.inr rfl) (Or.inl (inv_inv _)))
        (sq _ _ (Or.inl (inv_inv _)) (Or.inr rfl))
        (sq _ _ (Or.inl (inv_inv _)) (Or.inl (inv_inv _)))
        (sq' _ _ (Or.inr rfl) (Or.inr rfl)) (sq' _ _ (Or.inr rfl) (Or.inl (inv_inv _)))
        (sq' _ _ (Or.inl (inv_inv _)) (Or.inr rfl))
        (sq' _ _ (Or.inl (inv_inv _)) (Or.inl (inv_inv _))) g.2
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [e, mul_inv_cancel_right, mul_inv_cancel]
  let φ : G.RightAngledArtinGroup →* Equiv.Perm C := PresentedGroup.toGroup hσ
  have hφ : ∀ v, φ (G.artinGenerator v) = σ v := fun v => PresentedGroup.toGroup.of hσ
  -- the action commutes with left translation by `H`
  have equivariant : ∀ a : G.RightAngledArtinGroup, ∀ h, ∀ hh : h ∈ H, ∀ g : C,
      (φ a ⟨h * g, mul_mem_left h hh g g.2⟩ : G.RightAngledArtinGroup) = h * φ a g := by
    intro a
    have ha : a ∈ Subgroup.closure (Set.range G.artinGenerator) := by
      rw [show Subgroup.closure (Set.range G.artinGenerator) = ⊤ from
        PresentedGroup.closure_range_of _]
      trivial
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      intro h hh g
      rw [hφ]
      exact move_smul (hiff h hh) g
    | one => intro h hh g; simp
    | mul a b _ _ iha ihb =>
      intro h hh g
      simp only [map_mul, Equiv.Perm.mul_apply]
      rw [← iha h hh (φ b g)]
      exact congrArg (fun z : C => (φ a z : G.RightAngledArtinGroup)) (Subtype.ext (ihb h hh g))
    | inv a _ ih =>
      intro h hh g
      have e : (φ a)⁻¹ ⟨h * g, mul_mem_left h hh g g.2⟩ =
          ⟨h * ((φ a)⁻¹ g).1, mul_mem_left h hh _ ((φ a)⁻¹ g).2⟩ := by
        apply (φ a).injective
        refine Subtype.ext ?_
        rw [ih h hh ((φ a)⁻¹ g)]
        simp
      rw [map_inv]
      exact congrArg Subtype.val e
  let p : C := ⟨1, one_mem⟩
  -- reading a path backwards reproduces its end
  have path : ∀ g ∈ C, (φ g⁻¹ p : G.RightAngledArtinGroup) = g := by
    intro g hg
    induction connected g hg with
    | refl => simp [p]
    | @tail a b _ hab ih =>
      obtain ⟨ha, hb, v, hv⟩ := hab
      have hb' : φ a⁻¹ p = ⟨a, ha⟩ := Subtype.ext (ih ha)
      rcases hv with rfl | rfl
      · rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hb', map_inv, hφ]
        exact if_pos hb
      · simp only [mul_inv_rev, inv_inv, map_mul, Equiv.Perm.mul_apply, hb', hφ]
        exact if_pos hb
  have step : ∀ a b, (φ b p).1 ∈ H → (φ (a * b) p).1 = (φ b p).1 * (φ a p).1 := by
    intro a b hb
    rw [← equivariant a _ hb p, map_mul, Equiv.Perm.mul_apply]
    congr 2
    exact Subtype.ext (mul_one _).symm
  have invp : ∀ a, (φ a p).1 ∈ H → (φ a⁻¹ p).1 = (φ a p).1⁻¹ := by
    intro a ha
    have e := equivariant a⁻¹ _ (inv_mem ha) (φ a p)
    rw [map_inv] at e ⊢
    simp only [inv_mul_cancel, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at e ⊢
    simpa [p] using e
  let K : Subgroup G.RightAngledArtinGroup :=
    { carrier := {k | (φ k p).1 ∈ H}
      one_mem' := by simp [p]
      mul_mem' := fun {a b} ha hb => by
        show (φ (a * b) p).1 ∈ H
        rw [step a b hb]
        exact mul_mem hb ha
      inv_mem' := fun {a} ha => by
        show (φ a⁻¹ p).1 ∈ H
        rw [invp a ha]
        exact inv_mem ha }
  have fixed : ∀ h ∈ H, (φ h p).1 = h⁻¹ := fun h hh => by
    simpa using path h⁻¹ (by simpa using mul_mem_left _ (inv_mem hh) 1 one_mem)
  have hle : H ≤ K := fun h hh => by
    show (φ h p).1 ∈ H
    rw [fixed h hh]
    exact inv_mem hh
  let r : K →* H :=
    { toFun := fun k => ⟨(φ k.1 p).1⁻¹, inv_mem k.2⟩
      map_one' := Subtype.ext (by simp [p])
      map_mul' := fun a b => Subtype.ext (by
        show (φ (a.1 * b.1) p).1⁻¹ = (φ a.1 p).1⁻¹ * (φ b.1 p).1⁻¹
        rw [step a.1 b.1 b.2, mul_inv_rev]) }
  refine ⟨K, hle, r, ?_, fun a => Subtype.ext (by simp [r, fixed a.1 a.2])⟩
  -- finitely many orbits give finite index
  choose hh hhmem ff hfmem hfeq using fun q : G.RightAngledArtinGroup ⧸ K =>
    hF _ (φ q.out p).2
  have := hFfin.to_subtype
  have : Finite (G.RightAngledArtinGroup ⧸ K) := by
    refine Finite.of_injective (fun q => (⟨ff q, hfmem q⟩ : F)) fun q q' e => ?_
    rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
    show (φ ((q.out)⁻¹ * q'.out) p).1 ∈ H
    have hshift : (⟨hh q' * (hh q)⁻¹ * (φ q.out p).1,
        mul_mem_left _ (mul_mem (hhmem q') (inv_mem (hhmem q))) _ (φ q.out p).2⟩ : C) =
          φ q'.out p := Subtype.ext (by
      show hh q' * (hh q)⁻¹ * (φ q.out p).1 = (φ q'.out p).1
      rw [hfeq q, hfeq q', show ff q = ff q' from congrArg Subtype.val e]
      group)
    rw [map_mul, Equiv.Perm.mul_apply, ← hshift,
      equivariant _ _ (mul_mem (hhmem q') (inv_mem (hhmem q))) (φ q.out p)]
    simpa [p] using mul_mem (hhmem q') (inv_mem (hhmem q))
  exact Subgroup.finiteIndex_of_finite_quotient

end SimpleGraph.RightAngledArtinGroup
