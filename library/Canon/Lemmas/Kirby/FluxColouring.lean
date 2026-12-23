import Canon.Kirby.TangleCategory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-!
# Flux colourings of Kirby diagrams

Each end of a Kirby diagram carries a flux in `ℤ/4`, counted upwards.  A minimum or maximum joins
opposite fluxes.  There are two colourings, told apart by a Boolean.  In the linking one the total
flux through a disk is zero and a crossing of fluxes `p` over `q` contributes the phase `2 ^ (p q)`
in `ℤ/5`, where `2` has order four.  In the other one there are no phases and no conditions, and a
dotted unknot counts `4`, the inverse of the number of fluxes, so that it sees the dotted unknots
that nothing passes through.  Summing over the fluxes of the pieces gives a matrix for each
diagram, and 2-deformations keep it.
-/

namespace Kirby.KirbyDiagram

/-- Fluxes on `n` ends. -/
abbrev Fluxes (n : ℕ) : Type :=
  Fin n → ZMod 4

/-- The phase of an element of `ℤ/4`, a power of `2` in `ℤ/5`. -/
def phase (a : ZMod 4) : ZMod 5 :=
  2 ^ a.val

/-- The total flux. -/
def totalFlux {n : ℕ} (x : Fluxes n) : ZMod 4 :=
  ∑ i, x i

/-- The coefficient of the linking in the two colourings. -/
def linkCoeff : Bool → ZMod 4
  | true => 1
  | false => 0

/-- The number of a dotted unknot in the two colourings, one over the fluxes allowed through it. -/
def diskWeight : Bool → ZMod 5
  | true => 1
  | false => 4

/-- The coefficient of the linking is idempotent. -/
theorem linkCoeff_mul_self (lk : Bool) : linkCoeff lk * linkCoeff lk = linkCoeff lk := by
  cases lk <;> rfl

/-- The fluxes allowed through a disk have total weight one. -/
theorem sum_diskWeight (lk : Bool) :
    (∑ c : ZMod 4, if linkCoeff lk * c = 0 then diskWeight lk else 0) = 1 := by
  cases lk <;> decide +kernel

/-- The matrix of flux colourings of a diagram, linking or not. -/
def fluxValue (lk : Bool) :
    {a b : ℕ} → KirbyDiagram a b → Matrix (Fluxes a) (Fluxes b) (ZMod 5)
  | _, _, id _ => 1
  | _, _, comp f g => fluxValue lk f * fluxValue lk g
  | _, _, @tensor a b c d f g => fun x y =>
      fluxValue lk f (x ∘ Fin.castAdd c) (y ∘ Fin.castAdd d) *
        fluxValue lk g (x ∘ Fin.natAdd a) (y ∘ Fin.natAdd b)
  | _, _, crossing a b => fun x y =>
      if y = Fin.append (x ∘ Fin.natAdd a) (x ∘ Fin.castAdd b) then
        phase (linkCoeff lk * (totalFlux (x ∘ Fin.castAdd b) * totalFlux (x ∘ Fin.natAdd a)))
      else 0
  | _, _, crossingInv a b => fun x y =>
      if y = Fin.append (x ∘ Fin.natAdd b) (x ∘ Fin.castAdd a) then
        phase (-(linkCoeff lk * (totalFlux (x ∘ Fin.natAdd b) * totalFlux (x ∘ Fin.castAdd a))))
      else 0
  | _, _, cup => fun _ y => if totalFlux y = 0 then 1 else 0
  | _, _, cap => fun x _ => if totalFlux x = 0 then 1 else 0
  | _, _, ring _ => fun x y => if x = y ∧ linkCoeff lk * totalFlux x = 0 then diskWeight lk else 0

variable {a b c d : ℕ} {lk : Bool}

/-- Phases multiply. -/
theorem phase_add (p q : ZMod 4) : phase (p + q) = phase p * phase q := by
  revert p q
  decide

/-- The phase of zero is one. -/
theorem phase_zero : phase 0 = 1 :=
  rfl

/-- The total flux of juxtaposed fluxes. -/
theorem totalFlux_append (x : Fluxes a) (y : Fluxes b) :
    totalFlux (Fin.append x y) = totalFlux x + totalFlux y := by
  simp [totalFlux, Fin.sum_univ_add]

/-- Every colouring of juxtaposed ends is a juxtaposition. -/
theorem exists_append (x : Fluxes (a + b)) : ∃ p q, x = Fin.append p q :=
  ⟨_, _, (Fin.append_castAdd_natAdd (f := x)).symm⟩

/-- The left part of a juxtaposition. -/
theorem append_comp_castAdd (x : Fluxes a) (y : Fluxes b) :
    Fin.append x y ∘ Fin.castAdd b = x :=
  funext fun i => Fin.append_left x y i

/-- The right part of a juxtaposition. -/
theorem append_comp_natAdd (x : Fluxes a) (y : Fluxes b) :
    Fin.append x y ∘ Fin.natAdd a = y :=
  funext fun i => Fin.append_right x y i

/-- Two juxtapositions agree exactly when their parts do. -/
theorem append_inj (x x' : Fluxes a) (y y' : Fluxes b) :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h, h'⟩ => by rw [h, h']⟩
  · simpa [append_comp_castAdd] using congrArg (fun z => z ∘ Fin.castAdd b) h
  · simpa [append_comp_natAdd] using congrArg (fun z => z ∘ Fin.natAdd a) h

/-- A sum over colourings of juxtaposed ends. -/
theorem sum_fluxes_add {M : Type*} [AddCommMonoid M] (F : Fluxes (a + b) → M) :
    ∑ z, F z = ∑ p : Fluxes a, ∑ q : Fluxes b, F (Fin.append p q) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun _ => rfl).symm

/-- The matrix of a juxtaposition. -/
theorem fluxValue_tensor (f : KirbyDiagram a b) (g : KirbyDiagram c d) (x : Fluxes a)
    (x' : Fluxes c) (y : Fluxes b) (y' : Fluxes d) :
    fluxValue lk (f.tensor g) (Fin.append x x') (Fin.append y y') =
      fluxValue lk f x y * fluxValue lk g x' y' := by
  simp only [fluxValue, append_comp_castAdd, append_comp_natAdd]

/-- The matrix of parallel strands. -/
theorem fluxValue_id (x y : Fluxes a) :
    fluxValue lk (KirbyDiagram.id a) x y = if x = y then 1 else 0 :=
  Matrix.one_apply

/-- The matrix of a crossing. -/
theorem fluxValue_crossing (p : Fluxes a) (q : Fluxes b) (r : Fluxes b) (s : Fluxes a) :
    fluxValue lk (crossing a b) (Fin.append p q) (Fin.append r s) =
      if r = q ∧ s = p then phase (linkCoeff lk * (totalFlux p * totalFlux q)) else 0 := by
  simp only [fluxValue, append_comp_castAdd, append_comp_natAdd, append_inj]

/-- The matrix of an inverse crossing. -/
theorem fluxValue_crossingInv (p : Fluxes a) (q : Fluxes b) (r : Fluxes a) (s : Fluxes b) :
    fluxValue lk (crossingInv a b) (Fin.append q p) (Fin.append r s) =
      if r = p ∧ s = q then phase (-(linkCoeff lk * (totalFlux p * totalFlux q))) else 0 := by
  simp only [fluxValue, append_comp_castAdd, append_comp_natAdd, append_inj]

/-- A diagram conserves the total flux. -/
theorem totalFlux_eq_of_fluxValue_ne_zero :
    ∀ {a b : ℕ} (f : KirbyDiagram a b) {x : Fluxes a} {y : Fluxes b},
      fluxValue lk f x y ≠ 0 → totalFlux x = totalFlux y
  | _, _, id _, x, y, h => by
    rw [fluxValue_id] at h
    split_ifs at h with e
    · rw [e]
    · exact absurd rfl h
  | _, _, comp f g, x, y, h => by
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (totalFlux_eq_of_fluxValue_ne_zero f (left_ne_zero_of_mul hz)).trans
      (totalFlux_eq_of_fluxValue_ne_zero g (right_ne_zero_of_mul hz))
  | _, _, tensor f g, x, y, h => by
    obtain ⟨p, p', rfl⟩ := exists_append x
    obtain ⟨q, q', rfl⟩ := exists_append y
    rw [fluxValue_tensor] at h
    rw [totalFlux_append, totalFlux_append,
      totalFlux_eq_of_fluxValue_ne_zero f (left_ne_zero_of_mul h),
      totalFlux_eq_of_fluxValue_ne_zero g (right_ne_zero_of_mul h)]
  | _, _, crossing a b, x, y, h => by
    obtain ⟨p, q, rfl⟩ := exists_append x
    obtain ⟨r, s, rfl⟩ := exists_append y
    rw [fluxValue_crossing] at h
    split_ifs at h with e
    · rw [e.1, e.2, totalFlux_append, totalFlux_append, add_comm]
    · exact absurd rfl h
  | _, _, crossingInv a b, x, y, h => by
    obtain ⟨q, p, rfl⟩ := exists_append x
    obtain ⟨r, s, rfl⟩ := exists_append y
    rw [fluxValue_crossingInv] at h
    split_ifs at h with e
    · rw [e.1, e.2, totalFlux_append, totalFlux_append, add_comm]
    · exact absurd rfl h
  | _, _, cup, x, y, h => by
    simp only [fluxValue] at h
    split_ifs at h with e
    · rw [e]; simp [totalFlux]
    · exact absurd rfl h
  | _, _, cap, x, y, h => by
    simp only [fluxValue] at h
    split_ifs at h with e
    · rw [e]; simp [totalFlux]
    · exact absurd rfl h
  | _, _, ring n, x, y, h => by
    simp only [fluxValue] at h
    split_ifs at h with e
    · rw [e.1]
    · exact absurd rfl h

/-- Strands above a diagram relabel the top. -/
theorem fluxValue_comp_strands (f : KirbyDiagram a b) (h : b = c) (x : Fluxes a) (y : Fluxes c) :
    fluxValue lk (f.comp (strands h)) x y = fluxValue lk f x (y ∘ Fin.cast h) := by
  subst h
  exact congrFun (congrFun (Matrix.mul_one (fluxValue lk f)) x) y

/-- Strands below a diagram relabel the bottom. -/
theorem fluxValue_strands_comp (h : a = b) (f : KirbyDiagram b c) (x : Fluxes a) (y : Fluxes c) :
    fluxValue lk ((strands h).comp f) x y = fluxValue lk f (x ∘ Fin.cast h.symm) y := by
  subst h
  exact congrFun (congrFun (Matrix.one_mul (fluxValue lk f)) x) y

/-- Reading a juxtaposition of three rows with the other bracketing. -/
theorem append_assoc_cast (p : Fluxes a) (q : Fluxes b) (r : Fluxes c) :
    Fin.append p (Fin.append q r) ∘ Fin.cast (Nat.add_assoc a b c) =
      Fin.append (Fin.append p q) r :=
  (Fin.append_assoc p q r).symm

/-- Reading a juxtaposition of three rows with the other bracketing, backwards. -/
theorem append_assoc_cast_symm (p : Fluxes a) (q : Fluxes b) (r : Fluxes c) :
    Fin.append (Fin.append p q) r ∘ Fin.cast (Nat.add_assoc a b c).symm =
      Fin.append p (Fin.append q r) := by
  rw [← append_assoc_cast]
  funext i
  simp [Function.comp]

/-- Juxtaposition is compatible with stacking. -/
theorem fluxValue_tensor_comp {a' b' c' : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c)
    (f' : KirbyDiagram a' b') (g' : KirbyDiagram b' c') :
    fluxValue lk ((f.comp g).tensor (f'.comp g')) =
      fluxValue lk ((f.tensor f').comp (g.tensor g')) := by
  ext x y
  obtain ⟨p, p', rfl⟩ := exists_append x
  obtain ⟨q, q', rfl⟩ := exists_append y
  simp only [fluxValue_tensor]
  change (fluxValue lk f * fluxValue lk g) p q * (fluxValue lk f' * fluxValue lk g') p' q' = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  change _ = (fluxValue lk (f.tensor f') * fluxValue lk (g.tensor g')) _ _
  rw [Matrix.mul_apply, sum_fluxes_add]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [fluxValue_tensor, fluxValue_tensor]
  ring

/-- Juxtaposition of parallel strands is parallel strands. -/
theorem fluxValue_tensor_id (a b : ℕ) :
    fluxValue lk ((KirbyDiagram.id a).tensor (KirbyDiagram.id b)) =
      fluxValue lk (KirbyDiagram.id (a + b)) := by
  ext x y
  obtain ⟨p, p', rfl⟩ := exists_append x
  obtain ⟨q, q', rfl⟩ := exists_append y
  rw [fluxValue_tensor, fluxValue_id, fluxValue_id, fluxValue_id]
  by_cases h : p = q <;> by_cases h' : p' = q' <;> simp [h, h', append_inj]

/-- Juxtaposition is associative. -/
theorem fluxValue_tensor_assoc {a' b' c' : ℕ} (f : KirbyDiagram a a') (g : KirbyDiagram b b')
    (h : KirbyDiagram c c') :
    fluxValue lk (((f.tensor g).tensor h).comp (strands (Nat.add_assoc a' b' c'))) =
      fluxValue lk ((strands (Nat.add_assoc a b c)).comp (f.tensor (g.tensor h))) := by
  ext x y
  obtain ⟨p, r, rfl⟩ := exists_append x
  obtain ⟨p, q, rfl⟩ := exists_append p
  obtain ⟨p', q', rfl⟩ := exists_append y
  obtain ⟨q', r', rfl⟩ := exists_append q'
  rw [fluxValue_comp_strands, fluxValue_strands_comp, append_assoc_cast, append_assoc_cast_symm]
  simp only [fluxValue_tensor]
  ring

/-- The empty diagram is neutral on the left. -/
theorem fluxValue_zero_tensor (f : KirbyDiagram a b) :
    fluxValue lk (((KirbyDiagram.id 0).tensor f).comp (strands (Nat.zero_add b))) =
      fluxValue lk ((strands (Nat.zero_add a)).comp f) := by
  ext x y
  rw [fluxValue_comp_strands, fluxValue_strands_comp]
  obtain ⟨p, q, rfl⟩ := exists_append x
  have e : ∀ {n : ℕ} (u : Fluxes 0) (v : Fluxes n),
      Fin.append u v = v ∘ Fin.cast (Nat.zero_add n) := fun u v => by
    rw [show u = Fin.elim0 from funext fun i => i.elim0, Fin.elim0_append]
  rw [show y ∘ Fin.cast (Nat.zero_add b) = Fin.append p y from (e p y).symm, fluxValue_tensor,
    fluxValue_id, if_pos rfl, one_mul, e p q]
  exact congrFun (congrArg (fluxValue lk f) (funext fun i => by simp [Function.comp])) y

/-- The empty diagram is neutral on the right. -/
theorem fluxValue_tensor_zero (f : KirbyDiagram a b) :
    fluxValue lk (f.tensor (KirbyDiagram.id 0)) = fluxValue lk f := by
  ext x y
  simp only [fluxValue]
  rw [Matrix.one_apply, if_pos (funext fun i => i.elim0), mul_one]
  rfl

/-- A crossing followed by its inverse. -/
theorem fluxValue_crossing_inv (a b : ℕ) :
    fluxValue lk ((crossing a b).comp (crossingInv a b)) =
      fluxValue lk (KirbyDiagram.id (a + b)) := by
  ext x y
  obtain ⟨p, q, rfl⟩ := exists_append x
  obtain ⟨r, s, rfl⟩ := exists_append y
  change (fluxValue lk (crossing a b) * fluxValue lk (crossingInv a b)) _ _ = _
  rw [Matrix.mul_apply, sum_fluxes_add, Finset.sum_eq_single q, Finset.sum_eq_single p]
  · rw [fluxValue_crossing, fluxValue_crossingInv, fluxValue_id, if_pos ⟨rfl, rfl⟩]
    by_cases h : r = p ∧ s = q
    · rw [if_pos h, h.1, h.2, if_pos rfl, ← phase_add, add_neg_cancel, phase_zero]
    · rw [if_neg h, if_neg (fun e => h ⟨((append_inj p r q s).1 e).1.symm,
        ((append_inj p r q s).1 e).2.symm⟩), mul_zero]
  · intro v _ hv
    rw [fluxValue_crossing, if_neg (fun e => hv e.2), zero_mul]
  · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [fluxValue_crossing, if_neg (fun e => hu e.1), zero_mul]
  · simp

/-- An inverse crossing followed by the crossing. -/
theorem fluxValue_inv_crossing (a b : ℕ) :
    fluxValue lk ((crossingInv a b).comp (crossing a b)) =
      fluxValue lk (KirbyDiagram.id (b + a)) := by
  ext x y
  obtain ⟨q, p, rfl⟩ := exists_append x
  obtain ⟨r, s, rfl⟩ := exists_append y
  change (fluxValue lk (crossingInv a b) * fluxValue lk (crossing a b)) _ _ = _
  rw [Matrix.mul_apply, sum_fluxes_add, Finset.sum_eq_single p, Finset.sum_eq_single q]
  · rw [fluxValue_crossing, fluxValue_crossingInv, fluxValue_id, if_pos ⟨rfl, rfl⟩]
    by_cases h : r = q ∧ s = p
    · rw [if_pos h, h.1, h.2, if_pos rfl, ← phase_add, neg_add_cancel, phase_zero]
    · rw [if_neg h, if_neg (fun e => h ⟨((append_inj q r p s).1 e).1.symm,
        ((append_inj q r p s).1 e).2.symm⟩), mul_zero]
  · intro v _ hv
    rw [fluxValue_crossingInv, if_neg (fun e => hv e.2), zero_mul]
  · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [fluxValue_crossingInv, if_neg (fun e => hu e.1), zero_mul]
  · simp

/-- Every diagram slides past a crossing. -/
theorem fluxValue_crossing_natural (f : KirbyDiagram a b) (g : KirbyDiagram c d) :
    fluxValue lk ((f.tensor g).comp (crossing b d)) =
      fluxValue lk ((crossing a c).comp (g.tensor f)) := by
  ext x y
  obtain ⟨p, q, rfl⟩ := exists_append x
  obtain ⟨r, s, rfl⟩ := exists_append y
  change (fluxValue lk (f.tensor g) * fluxValue lk (crossing b d)) _ _ =
    (fluxValue lk (crossing a c) * fluxValue lk (g.tensor f)) _ _
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fluxes_add, sum_fluxes_add,
    Finset.sum_eq_single s, Finset.sum_eq_single r, Finset.sum_eq_single q,
    Finset.sum_eq_single p]
  · rw [fluxValue_crossing, fluxValue_crossing, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩,
      fluxValue_tensor, fluxValue_tensor]
    by_cases hf : fluxValue lk f p s = 0
    · simp [hf]
    by_cases hg : fluxValue lk g q r = 0
    · simp [hg]
    rw [totalFlux_eq_of_fluxValue_ne_zero f hf, totalFlux_eq_of_fluxValue_ne_zero g hg]
    ring
  · intro v _ hv
    rw [fluxValue_crossing, if_neg (fun e => hv e.2), zero_mul]
  · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [fluxValue_crossing, if_neg (fun e => hu e.1), zero_mul]
  · simp
  · intro v _ hv
    rw [fluxValue_crossing, if_neg (fun e => hv e.1.symm), mul_zero]
  · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [fluxValue_crossing, if_neg (fun e => hu e.2.symm), mul_zero]
  · simp

/-- Reading the crossing of a compound bundle after parallel strands on the right. -/
theorem fluxValue_crossing_tensor_id_comp {e f : ℕ} (h : b + a + c = e)
    (g : KirbyDiagram e f) (p : Fluxes a) (q : Fluxes b) (r : Fluxes c) (y : Fluxes f) :
    fluxValue lk (((crossing a b).tensor (KirbyDiagram.id c)).comp ((strands h).comp g))
        (Fin.append (Fin.append p q) r) y =
      phase (linkCoeff lk * (totalFlux p * totalFlux q)) *
        fluxValue lk g (Fin.append (Fin.append q p) r ∘ Fin.cast h.symm) y := by
  change (fluxValue lk ((crossing a b).tensor (KirbyDiagram.id c)) *
    fluxValue lk ((strands h).comp g)) _ _ = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.append (Fin.append q p) r)]
  · rw [fluxValue_tensor, fluxValue_crossing, fluxValue_id, if_pos ⟨rfl, rfl⟩, if_pos rfl,
      mul_one, fluxValue_strands_comp]
  · intro z _ hz
    obtain ⟨u, w, rfl⟩ := exists_append z
    obtain ⟨u, v, rfl⟩ := exists_append u
    rw [fluxValue_tensor, fluxValue_crossing, fluxValue_id]
    by_cases hw : r = w
    · rw [if_neg (fun e => hz (by rw [e.1, e.2, hw])), zero_mul, zero_mul]
    · rw [if_neg hw, mul_zero, zero_mul]
  · simp

/-- Reading the crossing of a compound bundle after parallel strands on the left. -/
theorem fluxValue_id_tensor_crossing_comp {e f : ℕ} (h : a + (c + b) = e)
    (g : KirbyDiagram e f) (p : Fluxes a) (q : Fluxes b) (r : Fluxes c) (y : Fluxes f) :
    fluxValue lk (((KirbyDiagram.id a).tensor (crossing b c)).comp ((strands h).comp g))
        (Fin.append p (Fin.append q r)) y =
      phase (linkCoeff lk * (totalFlux q * totalFlux r)) *
        fluxValue lk g (Fin.append p (Fin.append r q) ∘ Fin.cast h.symm) y := by
  change (fluxValue lk ((KirbyDiagram.id a).tensor (crossing b c)) *
    fluxValue lk ((strands h).comp g)) _ _ = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.append p (Fin.append r q))]
  · rw [fluxValue_tensor, fluxValue_crossing, fluxValue_id, if_pos rfl, if_pos ⟨rfl, rfl⟩,
      one_mul, fluxValue_strands_comp]
  · intro z _ hz
    obtain ⟨u, w, rfl⟩ := exists_append z
    obtain ⟨v, w, rfl⟩ := exists_append w
    rw [fluxValue_tensor, fluxValue_crossing, fluxValue_id]
    by_cases hu : p = u
    · rw [if_pos hu, if_neg (fun e => hz (by rw [e.1, e.2, hu])), mul_zero, zero_mul]
    · rw [if_neg hu, zero_mul, zero_mul]
  · simp

/-- A crossing over a compound bundle is two crossings. -/
theorem fluxValue_crossing_add_right (a b c : ℕ) :
    fluxValue lk (crossing a (b + c)) = fluxValue lk ((strands (Nat.add_assoc a b c).symm).comp
      (((crossing a b).tensor (KirbyDiagram.id c)).comp
        ((strands (Nat.add_assoc b a c)).comp
          (((KirbyDiagram.id b).tensor (crossing a c)).comp
            (strands (Nat.add_assoc b c a).symm))))) := by
  ext x y
  obtain ⟨p, q, rfl⟩ := exists_append x
  obtain ⟨q, r, rfl⟩ := exists_append q
  obtain ⟨u, t, rfl⟩ := exists_append y
  obtain ⟨u, v, rfl⟩ := exists_append u
  rw [fluxValue_strands_comp, append_assoc_cast, fluxValue_crossing_tensor_id_comp,
    append_assoc_cast_symm, fluxValue_comp_strands, append_assoc_cast_symm, fluxValue_tensor,
    fluxValue_crossing, fluxValue_crossing, fluxValue_id]
  by_cases hu : q = u <;> by_cases hv : v = r <;> by_cases ht : t = p <;>
    simp [hu, hv, ht, append_inj, totalFlux_append, mul_add, phase_add, Ne.symm, eq_comm]

/-- A compound bundle over another is two crossings. -/
theorem fluxValue_crossing_add_left (a b c : ℕ) :
    fluxValue lk (crossing (a + b) c) = fluxValue lk ((strands (Nat.add_assoc a b c)).comp
      (((KirbyDiagram.id a).tensor (crossing b c)).comp
        ((strands (Nat.add_assoc a c b).symm).comp
          (((crossing a c).tensor (KirbyDiagram.id b)).comp
            (strands (Nat.add_assoc c a b)))))) := by
  ext x y
  obtain ⟨p, r, rfl⟩ := exists_append x
  obtain ⟨p, q, rfl⟩ := exists_append p
  obtain ⟨t, u, rfl⟩ := exists_append y
  obtain ⟨u, v, rfl⟩ := exists_append u
  rw [fluxValue_strands_comp, append_assoc_cast_symm, fluxValue_id_tensor_crossing_comp,
    append_assoc_cast, fluxValue_comp_strands, append_assoc_cast, fluxValue_tensor,
    fluxValue_crossing, fluxValue_crossing, fluxValue_id]
  by_cases hu : u = p <;> by_cases hv : q = v <;> by_cases ht : t = r <;>
    simp [hu, hv, ht, append_inj, totalFlux_append, add_mul, mul_add, phase_add, mul_comm,
      Ne.symm, eq_comm]

/-- The fluxes seen at the far side of nested turns: reversed in order and in sign. -/
def fluxMirror {n : ℕ} (p : Fluxes n) : Fluxes n :=
  fun i => -p i.rev

/-- The mirror of the mirror is the original. -/
theorem fluxMirror_fluxMirror {n : ℕ} (p : Fluxes n) : fluxMirror (fluxMirror p) = p := by
  funext i
  simp [fluxMirror]

/-- The mirror has the opposite total flux. -/
theorem totalFlux_fluxMirror {n : ℕ} (p : Fluxes n) : totalFlux (fluxMirror p) = -totalFlux p := by
  simp only [totalFlux, fluxMirror, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Equiv.sum_comp Fin.revPerm p)

/-- Mirroring is injective. -/
theorem fluxMirror_inj {n : ℕ} (p q : Fluxes n) : fluxMirror p = fluxMirror q ↔ p = q :=
  ⟨fun h => by rw [← fluxMirror_fluxMirror p, h, fluxMirror_fluxMirror], congrArg fluxMirror⟩

/-- The mirror of one more flux. -/
theorem eq_fluxMirror_succ {n : ℕ} (p q : Fluxes (n + 1)) :
    q = fluxMirror p ↔
      p (Fin.last n) + q 0 = 0 ∧ q ∘ Fin.succ = fluxMirror (p ∘ Fin.castSucc) := by
  constructor
  · rintro rfl
    refine ⟨by simp [fluxMirror], funext fun i => ?_⟩
    simp [fluxMirror, Fin.rev_succ]
  · rintro ⟨h, h'⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [fluxMirror] using eq_neg_of_add_eq_zero_right h
    · simpa [fluxMirror, Fin.rev_succ] using congrFun h' j

/-- Splitting off the two innermost of the ends under nested turns. -/
theorem append_eq_middle {n : ℕ} (p q : Fluxes (n + 1)) (h : n + 2 + n = n + 1 + (n + 1)) :
    Fin.append p q ∘ Fin.cast h =
      Fin.append (Fin.append (p ∘ Fin.castSucc) ![p (Fin.last n), q 0]) (q ∘ Fin.succ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Function.comp_apply]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.append_left,
        show Fin.cast h (Fin.castAdd n (Fin.castAdd 2 l)) = Fin.castAdd (n + 1) l.castSucc from
          Fin.ext (by simp), Fin.append_left]
      rfl
    · rw [Fin.append_right]
      refine Fin.cases ?_ (fun m => ?_) l
      · rw [show Fin.cast h (Fin.castAdd n (Fin.natAdd n (0 : Fin 2))) =
          Fin.castAdd (n + 1) (Fin.last n) from Fin.ext (by simp), Fin.append_left]
        rfl
      · rw [Subsingleton.elim m 0,
          show Fin.cast h (Fin.castAdd n (Fin.natAdd n ((0 : Fin 1).succ))) =
          Fin.natAdd (n + 1) (0 : Fin (n + 1)) from Fin.ext (by simp), Fin.append_right]
        rfl
  · rw [Fin.append_right, Function.comp_apply,
      show Fin.cast h (Fin.natAdd (n + 2) j) = Fin.natAdd (n + 1) j.succ from
        Fin.ext (by simp; omega), Fin.append_right]
    rfl

/-- Nested maxima join mirrored fluxes. -/
theorem fluxValue_nestedCap : ∀ (n : ℕ) (p q : Fluxes n) (y : Fluxes 0),
    fluxValue lk (nestedCap n) (Fin.append p q) y = if q = fluxMirror p then 1 else 0
  | 0, p, q, y => by
    rw [if_pos (funext fun i => i.elim0)]
    exact (fluxValue_id _ _).trans (if_pos (funext fun i => i.elim0))
  | n + 1, p, q, y => by
    rw [nestedCap, fluxValue_strands_comp, append_eq_middle]
    change (fluxValue lk (((KirbyDiagram.id n).tensor cap).tensor (KirbyDiagram.id n)) *
      fluxValue lk (nestedCap n)) _ _ = _
    rw [Matrix.mul_apply, sum_fluxes_add]
    refine (Finset.sum_eq_single (p ∘ Fin.castSucc) ?_ ?_).trans
      ((Finset.sum_eq_single (q ∘ Fin.succ) ?_ ?_).trans ?_)
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [fluxValue_tensor]
      simp only [fluxValue, append_comp_castAdd, Matrix.one_apply]
      rw [if_neg (show ¬ p ∘ Fin.castSucc = u ∘ Fin.castAdd 0 from fun e => hu e.symm), zero_mul, zero_mul,
        zero_mul]
    · simp
    · intro v _ hv
      rw [fluxValue_tensor, fluxValue_id, if_neg (Ne.symm hv), mul_zero, zero_mul]
    · simp
    · rw [fluxValue_nestedCap n, fluxValue_tensor, fluxValue_id, if_pos rfl, mul_one]
      simp only [fluxValue, append_comp_castAdd, append_comp_natAdd, Matrix.one_apply]
      rw [if_pos (show p ∘ Fin.castSucc = (p ∘ Fin.castSucc) ∘ Fin.castAdd 0 from rfl), one_mul,
        if_congr (eq_fluxMirror_succ p q) rfl rfl]
      by_cases h₁ : p (Fin.last n) + q 0 = 0 <;>
        by_cases h₂ : q ∘ Fin.succ = fluxMirror (p ∘ Fin.castSucc) <;>
          simp [h₁, h₂, totalFlux, Fin.sum_univ_two]

/-- Nested minima join mirrored fluxes. -/
theorem fluxValue_nestedCup : ∀ (n : ℕ) (x : Fluxes 0) (p q : Fluxes n),
    fluxValue lk (nestedCup n) x (Fin.append p q) = if q = fluxMirror p then 1 else 0
  | 0, x, p, q => by
    rw [if_pos (funext fun i => i.elim0)]
    exact (fluxValue_id _ _).trans (if_pos (funext fun i => i.elim0))
  | n + 1, x, p, q => by
    rw [nestedCup, fluxValue_comp_strands, append_eq_middle]
    change (fluxValue lk (nestedCup n) *
      fluxValue lk (((KirbyDiagram.id n).tensor cup).tensor (KirbyDiagram.id n))) _ _ = _
    rw [Matrix.mul_apply, sum_fluxes_add]
    refine (Finset.sum_eq_single (p ∘ Fin.castSucc) ?_ ?_).trans
      ((Finset.sum_eq_single (q ∘ Fin.succ) ?_ ?_).trans ?_)
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [fluxValue_tensor]
      simp only [fluxValue, append_comp_castAdd, Matrix.one_apply]
      rw [if_neg (show ¬ u ∘ Fin.castAdd 0 = p ∘ Fin.castSucc from fun e => hu e), zero_mul, zero_mul, mul_zero]
    · simp
    · intro v _ hv
      rw [fluxValue_tensor, fluxValue_id, if_neg hv, mul_zero, mul_zero]
    · simp
    · rw [fluxValue_nestedCup n, fluxValue_tensor, fluxValue_id, if_pos rfl, mul_one]
      simp only [fluxValue, append_comp_castAdd, append_comp_natAdd, Matrix.one_apply]
      rw [if_pos (show (p ∘ Fin.castSucc) ∘ Fin.castAdd 0 = p ∘ Fin.castSucc from rfl), one_mul,
        if_congr (eq_fluxMirror_succ p q) rfl rfl]
      by_cases h₁ : p (Fin.last n) + q 0 = 0 <;>
        by_cases h₂ : q ∘ Fin.succ = fluxMirror (p ∘ Fin.castSucc) <;>
          simp [h₁, h₂, totalFlux, Fin.sum_univ_two]

/-- The exponent sign of a crossing of bundles. -/
theorem fluxValue_bundleCrossing (isOver : Bool) (p : Fluxes a) (q : Fluxes b) (r : Fluxes b)
    (s : Fluxes a) :
    fluxValue lk (bundleCrossing isOver a b) (Fin.append p q) (Fin.append r s) =
      if r = q ∧ s = p then
        phase (if isOver then linkCoeff lk * (totalFlux p * totalFlux q)
          else -(linkCoeff lk * (totalFlux p * totalFlux q)))
      else 0 := by
  cases isOver
  · simp [bundleCrossing, fluxValue_crossingInv, mul_comm]
  · simp [bundleCrossing, fluxValue_crossing]

/-- A curl of a band multiplies by the phase of the squared total flux. -/
theorem fluxValue_bundleKink (positive : Bool) (k : ℕ) (x y : Fluxes k) :
    fluxValue lk (bundleKink positive k) x y = if x = y then
      phase (if positive then linkCoeff lk * (totalFlux x * totalFlux x)
        else -(linkCoeff lk * (totalFlux x * totalFlux x)))
      else 0 := by
  change ((fluxValue lk (((KirbyDiagram.id k).tensor (nestedCup k)).comp
      (strands (show k + (k + k) = k + k + k by omega)))) *
    (fluxValue lk ((bundleCrossing positive k k).tensor (KirbyDiagram.id k)) *
      fluxValue lk ((strands (show k + k + k = k + (k + k) by omega)).comp
        ((KirbyDiagram.id k).tensor (nestedCap k))))) x y = _
  have hz : ∀ {n : ℕ} (u : Fluxes n) (e : Fluxes 0), u = Fin.append u e := fun u e => by
    rw [show e = Fin.elim0 from funext fun i => i.elim0, Fin.append_elim0]
    rfl
  have first : ∀ u w v : Fluxes k,
      fluxValue lk (((KirbyDiagram.id k).tensor (nestedCup k)).comp
          (strands (show k + (k + k) = k + k + k by omega))) x (Fin.append (Fin.append u w) v) =
        if x = u ∧ v = fluxMirror w then 1 else 0 := fun u w v => by
    rw [fluxValue_comp_strands,
      show Fin.append (Fin.append u w) v ∘ Fin.cast _ = Fin.append u (Fin.append w v) from
        append_assoc_cast_symm u w v]
    conv_lhs => rw [hz x Fin.elim0]
    rw [fluxValue_tensor, fluxValue_id, fluxValue_nestedCup]
    by_cases h₁ : x = u <;> simp [h₁]
  have last : ∀ w u v : Fluxes k,
      fluxValue lk ((strands (show k + k + k = k + (k + k) by omega)).comp
          ((KirbyDiagram.id k).tensor (nestedCap k))) (Fin.append (Fin.append w u) v) y =
        if w = y ∧ v = fluxMirror u then 1 else 0 := fun w u v => by
    rw [fluxValue_strands_comp,
      show Fin.append (Fin.append w u) v ∘ Fin.cast _ = Fin.append w (Fin.append u v) from
        append_assoc_cast_symm w u v]
    conv_lhs => rw [hz y Fin.elim0]
    rw [fluxValue_tensor, fluxValue_id, fluxValue_nestedCap]
    by_cases h₁ : w = y <;> simp [h₁]
  simp only [Matrix.mul_apply, sum_fluxes_add, first, last, fluxValue_tensor,
    fluxValue_bundleCrossing, fluxValue_id]
  by_cases h : x = y
  · subst h
    simp [ite_and, fluxMirror_inj, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [ite_and, fluxMirror_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', h, Ne.symm h]

/-- A dotted unknot commutes with every diagram. -/
theorem fluxValue_ring_comp (f : KirbyDiagram a b) :
    fluxValue lk ((ring a).comp f) = fluxValue lk (f.comp (ring b)) := by
  ext x y
  change (fluxValue lk (ring a) * fluxValue lk f) x y = (fluxValue lk f * fluxValue lk (ring b)) x y
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · by_cases h : fluxValue lk f x y = 0
    · simp [h]
    · simp only [fluxValue, true_and, totalFlux_eq_of_fluxValue_ne_zero f h]
      ring
  · intro z _ hz
    simp [fluxValue, hz]
  · simp
  · intro z _ hz
    simp [fluxValue, Ne.symm hz]
  · simp

/-- A dotted unknot slides around nested maxima. -/
theorem fluxValue_ring_turn (n : ℕ) :
    fluxValue lk (((ring n).tensor (KirbyDiagram.id n)).comp (nestedCap n)) =
      fluxValue lk (((KirbyDiagram.id n).tensor (ring n)).comp (nestedCap n)) := by
  ext x y
  obtain ⟨p, q, rfl⟩ := exists_append x
  change (fluxValue lk ((ring n).tensor (KirbyDiagram.id n)) * fluxValue lk (nestedCap n)) _ _ =
    (fluxValue lk ((KirbyDiagram.id n).tensor (ring n)) * fluxValue lk (nestedCap n)) _ _
  simp only [Matrix.mul_apply, sum_fluxes_add, fluxValue_tensor, fluxValue_id,
    fluxValue_nestedCap]
  simp only [fluxValue]
  by_cases h : q = fluxMirror p
  · subst h
    simp [ite_and, fluxMirror_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', totalFlux_fluxMirror]
  · simp [ite_and, Finset.sum_ite_eq']
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : p = x
    · simp [← hx, h]
    · simp [hx]

/-- An entry of the matrix of colourings. -/
def fluxEntry (lk : Bool) (f : KirbyDiagram a b) (x : Fluxes a) (y : Fluxes b) : ZMod 5 :=
  fluxValue lk f x y

/-- A zigzag to the left straightens. -/
theorem fluxValue_zigzag_left :
    fluxValue lk ((cup.tensor (KirbyDiagram.id 1)).comp ((KirbyDiagram.id 1).tensor cap)) =
      fluxValue lk (KirbyDiagram.id 1) := by
  have h : ∀ x y : Fluxes 1, fluxEntry lk
      ((cup.tensor (KirbyDiagram.id 1)).comp ((KirbyDiagram.id 1).tensor cap)) x y =
        fluxEntry lk (KirbyDiagram.id 1) x y := by
    cases lk <;> decide +kernel
  exact funext fun x => funext fun y => h x y

/-- A zigzag to the right straightens. -/
theorem fluxValue_zigzag_right :
    fluxValue lk (((KirbyDiagram.id 1).tensor cup).comp (cap.tensor (KirbyDiagram.id 1))) =
      fluxValue lk (KirbyDiagram.id 1) := by
  have h : ∀ x y : Fluxes 1, fluxEntry lk
      (((KirbyDiagram.id 1).tensor cup).comp (cap.tensor (KirbyDiagram.id 1))) x y =
        fluxEntry lk (KirbyDiagram.id 1) x y := by
    cases lk <;> decide +kernel
  exact funext fun x => funext fun y => h x y

/-- A curl may change sides. -/
theorem fluxValue_kink_side : fluxValue lk (bundleKink true 1) = fluxValue lk kinkLeft := by
  have h : ∀ x y : Fluxes 1, fluxEntry lk kinkLeft x y =
      if x = y then phase (linkCoeff lk * (totalFlux x * totalFlux x)) else 0 := by
    cases lk <;> decide +kernel
  funext x y
  rw [fluxValue_bundleKink, if_pos rfl]
  exact (h x y).symm

/-- Regrouping around a strand bundle and its right neighbour. -/
theorem append_pass_right {l k r : ℕ} (L : Fluxes l) (U : Fluxes k) (R : Fluxes (r + 1))
    (h : l + (k + 1) + r = l + k + (r + 1)) :
    Fin.append (Fin.append L U) R ∘ Fin.cast h =
      Fin.append (Fin.append L (Fin.append U ![R 0])) (R ∘ Fin.succ) := by
  funext x
  simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, Fin.val_castLT,
    Fin.val_subNat, eq_rec_constant, Matrix.cons_val_fin_one]
  split_ifs <;> first | omega | rfl | (congr 1; first | rfl | (ext; simp <;> omega))

/-- Regrouping around a strand bundle and its left neighbour. -/
theorem append_pass_left {l k r : ℕ} (L : Fluxes (l + 1)) (U : Fluxes k) (R : Fluxes r)
    (h : l + (1 + k) + r = l + 1 + k + r) :
    Fin.append (Fin.append L U) R ∘ Fin.cast h =
      Fin.append (Fin.append (L ∘ Fin.castSucc) (Fin.append ![L (Fin.last l)] U)) R := by
  funext x
  simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, Fin.val_castLT,
    Fin.val_subNat, eq_rec_constant, Matrix.cons_val_fin_one]
  split_ifs <;> first | omega | rfl | (congr 1; first | rfl | (ext; simp <;> omega))

/-- Regrouping around a strand bundle and the neighbours that share its disk. -/
theorem append_ring {l i k j r : ℕ} (L : Fluxes l) (I : Fluxes i) (U : Fluxes k) (J : Fluxes j)
    (R : Fluxes r) (h : l + (i + k + j) + r = l + i + k + (j + r)) :
    Fin.append (Fin.append (Fin.append L I) U) (Fin.append J R) ∘ Fin.cast h =
      Fin.append (Fin.append L (Fin.append (Fin.append I U) J)) R := by
  funext x
  simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, Fin.val_castLT,
    Fin.val_subNat, eq_rec_constant]
  split_ifs <;> first | omega | rfl | (congr 1; first | rfl | (ext; simp <;> omega))

/-- In the parallel copies of a distinguished strand only the total flux matters. -/
theorem exists_fluxValue_realize {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    ∃ w : ZMod 4 → Fluxes l → Fluxes r → Fluxes l' → Fluxes r' → ZMod 5,
      ∀ (k : ℕ) (u v : Fluxes k) (L : Fluxes l) (R : Fluxes r) (L' : Fluxes l')
        (R' : Fluxes r'),
        fluxValue lk (T.realize k) (Fin.append (Fin.append L u) R)
            (Fin.append (Fin.append L' v) R') =
          if u = v then w (linkCoeff lk * totalFlux u) L R L' R' else 0 := by
  induction T with
  | side f g =>
    refine ⟨fun _ L R L' R' => fluxValue lk f L L' * fluxValue lk g R R',
      fun k u v L R L' R' => ?_⟩
    rw [MarkedStrand.realize, fluxValue_tensor, fluxValue_tensor, fluxValue_id]
    by_cases h : u = v <;> simp [h]
  | @comp l r l' r' l'' r'' S T hS hT =>
    obtain ⟨p, hp⟩ := hS
    obtain ⟨q, hq⟩ := hT
    refine ⟨fun c L R L' R' => ∑ M, ∑ N, p c L R M N * q c M N L' R',
      fun k u v L R L' R' => ?_⟩
    change (fluxValue lk (S.realize k) * fluxValue lk (T.realize k)) _ _ = _
    simp only [Matrix.mul_apply, sum_fluxes_add, hp, hq]
    by_cases h : u = v
    · subst h
      simp [mul_ite, ite_mul]
    · simp [mul_ite, ite_mul, h]
  | passRight l r isOver =>
    refine ⟨fun c L R L' R' =>
      if L = L' ∘ Fin.castSucc ∧ L' (Fin.last l) = R 0 ∧ R ∘ Fin.succ = R' then
        phase (if isOver then c * R 0 else -(c * R 0)) else 0, fun k u v L R L' R' => ?_⟩
    rw [MarkedStrand.realize, fluxValue_comp_strands, fluxValue_strands_comp, append_pass_right,
      append_pass_left, fluxValue_tensor, fluxValue_tensor, fluxValue_id, fluxValue_id,
      fluxValue_bundleCrossing]
    by_cases h₁ : L = L' ∘ Fin.castSucc <;> by_cases h₂ : L' (Fin.last l) = R 0 <;>
      by_cases h₃ : R ∘ Fin.succ = R' <;> by_cases h : u = v <;>
        simp [h₁, h₂, h₃, h, eq_comm, totalFlux, Matrix.vecCons_inj, mul_assoc]
  | passLeft l r isOver =>
    refine ⟨fun c L R L' R' =>
      if L ∘ Fin.castSucc = L' ∧ L (Fin.last l) = R' 0 ∧ R = R' ∘ Fin.succ then
        phase (if !isOver then L (Fin.last l) * c else -(L (Fin.last l) * c)) else 0,
      fun k u v L R L' R' => ?_⟩
    rw [MarkedStrand.realize, fluxValue_comp_strands, fluxValue_strands_comp, append_pass_left,
      append_pass_right, fluxValue_tensor, fluxValue_tensor, fluxValue_id, fluxValue_id,
      fluxValue_bundleCrossing]
    by_cases h₁ : L ∘ Fin.castSucc = L' <;> by_cases h₂ : L (Fin.last l) = R' 0 <;>
      by_cases h₃ : R = R' ∘ Fin.succ <;> by_cases h : u = v <;>
        simp [h₁, h₂, h₃, h, totalFlux, Matrix.vecCons_inj, mul_left_comm] <;>
          intro e <;> first | exact absurd e.symm h | exact absurd e.symm h₂
  | kink l r positive =>
    refine ⟨fun c L R L' R' =>
      if L = L' ∧ R = R' then phase (if positive then c * c else -(c * c)) else 0,
      fun k u v L R L' R' => ?_⟩
    rw [MarkedStrand.realize, fluxValue_tensor, fluxValue_tensor, fluxValue_id, fluxValue_id,
      fluxValue_bundleKink]
    have e : ∀ c : ZMod 4, linkCoeff lk * (c * c) = linkCoeff lk * c * (linkCoeff lk * c) :=
      fun c => by rw [mul_mul_mul_comm, linkCoeff_mul_self]
    by_cases h₁ : L = L' <;> by_cases h₂ : R = R' <;> by_cases h : u = v <;> simp [h₁, h₂, h, e]
  | ring l i j r =>
    refine ⟨fun c L R L' R' =>
      if L = L' ∧ R = R' ∧ linkCoeff lk * totalFlux (L ∘ Fin.natAdd l) + c +
          linkCoeff lk * totalFlux (R ∘ Fin.castAdd r) = 0 then diskWeight lk else 0,
      fun k u v L R L' R' => ?_⟩
    obtain ⟨L, I, rfl⟩ := exists_append L
    obtain ⟨J, R, rfl⟩ := exists_append R
    obtain ⟨L', I', rfl⟩ := exists_append L'
    obtain ⟨J', R', rfl⟩ := exists_append R'
    rw [MarkedStrand.realize, fluxValue_comp_strands, fluxValue_strands_comp, append_ring,
      append_ring, fluxValue_tensor, fluxValue_tensor, fluxValue_id, fluxValue_id]
    simp only [fluxValue, append_inj, append_comp_castAdd, append_comp_natAdd, totalFlux_append]
    by_cases h₁ : L = L' <;> by_cases h₂ : R = R' <;> by_cases h₃ : I = I' <;>
      by_cases h₄ : J = J' <;> by_cases h : u = v <;> (try subst h₁) <;> (try subst h₂) <;>
        (try subst h₃) <;> (try subst h₄) <;> (try subst h) <;> simp [*, mul_add]

/-- A sum over the colourings of two ends. -/
theorem sum_fluxes_two {M : Type*} [AddCommMonoid M] (F : Fluxes 2 → M) :
    ∑ z, F z = ∑ c : ZMod 4, ∑ d : ZMod 4, F ![c, d] := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finTwoArrowEquiv (ZMod 4)) _ _ fun z =>
    congrArg F (funext fun i => by fin_cases i <;> rfl)

/-- A piece beside strands, below a diagram. -/
theorem fluxValue_id_tensor_comp {l e : ℕ} (f : KirbyDiagram a b)
    (g : KirbyDiagram (l + b) e) (L : Fluxes l) (x : Fluxes a) (y : Fluxes e) :
    fluxValue lk (((KirbyDiagram.id l).tensor f).comp g) (Fin.append L x) y =
      ∑ z, fluxValue lk f x z * fluxValue lk g (Fin.append L z) y := by
  change (fluxValue lk ((KirbyDiagram.id l).tensor f) * fluxValue lk g) _ _ = _
  simp only [Matrix.mul_apply, sum_fluxes_add, fluxValue_tensor, fluxValue_id]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq]

/-- A piece beside strands, above a diagram. -/
theorem fluxValue_comp_id_tensor {l e : ℕ} (f : KirbyDiagram a b)
    (g : KirbyDiagram e (l + a)) (L : Fluxes l) (x : Fluxes e) (y : Fluxes b) :
    fluxValue lk (g.comp ((KirbyDiagram.id l).tensor f)) x (Fin.append L y) =
      ∑ z, fluxValue lk g x (Fin.append L z) * fluxValue lk f z y := by
  change (fluxValue lk g * fluxValue lk ((KirbyDiagram.id l).tensor f)) _ _ = _
  simp only [Matrix.mul_apply, sum_fluxes_add, fluxValue_tensor, fluxValue_id]
  rw [Finset.sum_eq_single L]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

/-- A row with no end on the right. -/
theorem append_empty {n : ℕ} (u : Fluxes n) (e : Fluxes 0) : Fin.append u e = u := by
  rw [show e = Fin.elim0 from funext fun i => i.elim0, Fin.append_elim0]
  rfl

/-- The colourings of a closed component are summed over its flux. -/
theorem fluxValue_closure {l l' : ℕ} (T : MarkedStrand l 0 l' 0)
    (w : ZMod 4 → Fluxes l → Fluxes 0 → Fluxes l' → Fluxes 0 → ZMod 5)
    (hw : ∀ (k : ℕ) (u v : Fluxes k) (L : Fluxes l) (R : Fluxes 0) (L' : Fluxes l')
      (R' : Fluxes 0), fluxValue lk (T.realize k) (Fin.append (Fin.append L u) R)
          (Fin.append (Fin.append L' v) R') =
        if u = v then w (linkCoeff lk * totalFlux u) L R L' R' else 0)
    (L : Fluxes l) (L' : Fluxes l') :
    fluxValue lk T.closure L L' = ∑ c, w (linkCoeff lk * c) L Fin.elim0 L' Fin.elim0 ∧
      fluxValue lk T.ringedClosure L L' = w 0 L Fin.elim0 L' Fin.elim0 ∧
      fluxValue lk (T.realize 0) L L' = w 0 L Fin.elim0 L' Fin.elim0 := by
  have h₁ : ∀ (n : ℕ) (M : Fluxes n) (z : Fluxes 2),
      Fin.append M z = Fin.append (Fin.append (Fin.append M ![z 0]) Fin.elim0) ![z 1] := by
    intro n M z
    rw [append_empty]
    funext x
    simp only [Fin.append, Fin.addCases, Fin.val_castLT, eq_rec_constant,
      Matrix.cons_val_fin_one]
    split_ifs <;> first | omega | rfl | (congr 1; ext; simp <;> omega)
  have h₂ : ∀ (n : ℕ) (M : Fluxes n), Fin.append M (Fin.elim0 : Fluxes 0) = M := fun n M =>
    append_empty M _
  have key : ∀ (f : KirbyDiagram 1 1) (z z' : Fluxes 2),
      fluxValue lk (a := l + 2) (b := l' + 2) ((T.realize 1).tensor f) (Fin.append L z)
          (Fin.append L' z') =
        (if z 0 = z' 0 then w (linkCoeff lk * z 0) L Fin.elim0 L' Fin.elim0 else 0) *
          fluxValue lk f ![z 1] ![z' 1] := fun f z z' => by
    rw [h₁ l L z, h₁ l' L' z']
    refine (fluxValue_tensor _ _ _ _ _ _).trans ?_
    rw [hw]
    simp [totalFlux, Matrix.vecCons_inj]
  have closed : ∀ f : KirbyDiagram 1 1,
      fluxValue lk (((KirbyDiagram.id l).tensor cup).comp (((T.realize 1).tensor f).comp
        ((KirbyDiagram.id l').tensor cap))) L L' =
        ∑ z : Fluxes 2, fluxValue lk cup Fin.elim0 z * ∑ z' : Fluxes 2,
          ((if z 0 = z' 0 then w (linkCoeff lk * z 0) L Fin.elim0 L' Fin.elim0 else 0) *
            fluxValue lk f ![z 1] ![z' 1]) * fluxValue lk cap z' Fin.elim0 := fun f => by
    conv_lhs => rw [← h₂ l L, ← h₂ l' L']
    refine (fluxValue_id_tensor_comp _ _ _ _ _).trans (Finset.sum_congr rfl fun z _ => ?_)
    refine congrArg _ ((fluxValue_comp_id_tensor (l := l') (e := l + 2) KirbyDiagram.cap
      ((T.realize 1).tensor f) L' (Fin.append L z) Fin.elim0).trans
      (Finset.sum_congr rfl fun z' _ => ?_))
    exact congrArg (· * _) (key f z z')
  refine ⟨(closed _).trans ?_, (closed _).trans ?_, ?_⟩
  · simp only [sum_fluxes_two, fluxValue]
    simp [totalFlux, Fin.sum_univ_two, Matrix.one_apply, Matrix.vecCons_inj, mul_ite,
      ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', add_eq_zero_iff_eq_neg']
  · simp only [sum_fluxes_two, fluxValue]
    simp [totalFlux, Fin.sum_univ_two, Matrix.vecCons_inj, ite_and, mul_ite,
      ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', add_eq_zero_iff_eq_neg']
    calc (∑ c, if linkCoeff lk * c = 0 then
          w (linkCoeff lk * c) L Fin.elim0 L' Fin.elim0 * diskWeight lk else 0)
        = ∑ c, w 0 L Fin.elim0 L' Fin.elim0 *
            if linkCoeff lk * c = 0 then diskWeight lk else 0 :=
          Finset.sum_congr rfl fun c _ => by split_ifs with e <;> simp [e]
      _ = w 0 L Fin.elim0 L' Fin.elim0 := by rw [← Finset.mul_sum, sum_diskWeight, mul_one]
  · have h := hw 0 Fin.elim0 Fin.elim0 L Fin.elim0 L' Fin.elim0
    rw [append_empty, append_empty, append_empty, append_empty, if_pos rfl] at h
    exact h.trans (by simp [totalFlux])

/-- The mirror of two fluxes. -/
theorem fluxMirror_pair (c d : ZMod 4) : fluxMirror ![c, d] = ![-d, -c] := by
  funext i
  fin_cases i <;> rfl

/-- A piece between strands, below a diagram. -/
theorem fluxValue_middle_comp {l n e : ℕ} (f : KirbyDiagram a b)
    (g : KirbyDiagram (l + b + n) e) (L : Fluxes l) (x : Fluxes a) (o : Fluxes n) (y : Fluxes e) :
    fluxValue lk ((((KirbyDiagram.id l).tensor f).tensor (KirbyDiagram.id n)).comp g)
        (Fin.append (Fin.append L x) o) y =
      ∑ z, fluxValue lk f x z * fluxValue lk g (Fin.append (Fin.append L z) o) y := by
  change (fluxValue lk (((KirbyDiagram.id l).tensor f).tensor (KirbyDiagram.id n)) *
    fluxValue lk g) _ _ = _
  simp only [Matrix.mul_apply, sum_fluxes_add, fluxValue_tensor, fluxValue_id]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq]

/-- A piece between strands, above a diagram. -/
theorem fluxValue_comp_middle {l n e : ℕ} (f : KirbyDiagram a b)
    (g : KirbyDiagram e (l + a + n)) (L : Fluxes l) (x : Fluxes e) (o : Fluxes n) (y : Fluxes b) :
    fluxValue lk (g.comp (((KirbyDiagram.id l).tensor f).tensor (KirbyDiagram.id n))) x
        (Fin.append (Fin.append L y) o) =
      ∑ z, fluxValue lk g x (Fin.append (Fin.append L z) o) * fluxValue lk f z y := by
  change (fluxValue lk g *
    fluxValue lk (((KirbyDiagram.id l).tensor f).tensor (KirbyDiagram.id n))) _ _ = _
  simp only [Matrix.mul_apply, sum_fluxes_add, fluxValue_tensor, fluxValue_id]
  rw [Finset.sum_eq_single L]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single o]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  · intro u _ hu
    simp [hu]
  · simp

/-- The maximum below and the minimum above of a band. -/
theorem fluxValue_band (q o q' o' : ZMod 4) :
    fluxValue lk (cap.comp cup) ![q, o] ![q', o'] = if q + o = 0 ∧ q' + o' = 0 then 1 else 0 := by
  have h : ∀ q o q' o' : ZMod 4, fluxEntry lk (cap.comp cup) ![q, o] ![q', o'] =
      if q + o = 0 ∧ q' + o' = 0 then 1 else 0 := by
    cases lk <;> decide +kernel
  exact h q o q' o'

/-- A slide keeps the colourings. -/
theorem fluxValue_slide {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    fluxValue lk (T.closure.tensor (KirbyDiagram.id 1)) = fluxValue lk T.slid := by
  obtain ⟨w, hw⟩ := exists_fluxValue_realize T
  ext x y
  obtain ⟨L, o, rfl⟩ := exists_append x
  obtain ⟨L', o', rfl⟩ := exists_append y
  rw [fluxValue_tensor, (fluxValue_closure T w hw L L').1, fluxValue_id]
  conv_rhs =>
    rw [← append_empty L Fin.elim0, ← append_empty L' Fin.elim0]
  rw [MarkedStrand.slid, fluxValue_middle_comp]
  have regroup : ∀ (n : ℕ) (M : Fluxes n) (z : Fluxes (2 + 2)) (t : Fluxes 1)
      (h : n + 2 + (1 + 2) = n + (2 + 2) + 1),
      Fin.append (Fin.append M z) t ∘ Fin.cast h =
        Fin.append (Fin.append (Fin.append M ![z 0, z 1]) Fin.elim0)
          (Fin.append ![z 2] ![z 3, t 0]) := by
    intro n M z t h
    rw [append_empty (Fin.append M _)]
    funext x
    rcases x with ⟨x, hx⟩
    simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_castLT, Fin.val_subNat,
      Fin.val_cast, eq_rec_constant]
    split_ifs with h₁ h₂ h₃ h₄ h₅ <;>
      first
        | omega
        | rfl
        | (obtain rfl | rfl | rfl | rfl | rfl : x = n ∨ x = n + 1 ∨ x = n + 2 ∨ x = n + 3 ∨
            x = n + 4 := by omega
           all_goals first | omega | (simp [Fin.ext_iff]; try congr 1) )
  have key : ∀ z z' : Fluxes (2 + 2),
      fluxValue lk ((strands (show l + (2 + 2) + 1 = l + 2 + (1 + 2) by omega)).comp
          ((T.realize 2).tensor ((KirbyDiagram.id 1).tensor (cap.comp cup))))
          (Fin.append (Fin.append L z) o)
          (Fin.append (Fin.append L' z') o' ∘
            Fin.cast (show l' + 2 + (1 + 2) = l' + (2 + 2) + 1 by omega)) =
        if z 0 = z' 0 ∧ z 1 = z' 1 ∧ z 2 = z' 2 ∧ z 3 + o 0 = 0 ∧ z' 3 + o' 0 = 0 then
          w (linkCoeff lk * (z 0 + z 1)) L Fin.elim0 L' Fin.elim0 else 0 := fun z z' => by
    rw [fluxValue_strands_comp, regroup l L z o, regroup l' L' z' o']
    refine (fluxValue_tensor _ _ _ _ _ _).trans ?_
    rw [hw, fluxValue_tensor, fluxValue_band, fluxValue_id]
    simp [totalFlux, Fin.sum_univ_two, Matrix.vecCons_inj, ite_and, mul_ite]
    by_cases h₀ : z 0 = z' 0 <;> by_cases h₁ : z 1 = z' 1 <;> by_cases h₂ : z 2 = z' 2 <;>
      simp [h₀, h₁, h₂]
  have inner : ∀ z : Fluxes (2 + 2),
      fluxValue lk (((strands (show l + (2 + 2) + 1 = l + 2 + (1 + 2) by omega)).comp
          ((T.realize 2).tensor ((KirbyDiagram.id 1).tensor (cap.comp cup)))).comp
        ((strands (show l' + 2 + (1 + 2) = l' + (2 + 2) + 1 by omega)).comp
          (((KirbyDiagram.id l').tensor (nestedCap 2)).tensor (KirbyDiagram.id 1))))
          (Fin.append (Fin.append L z) o) (Fin.append (Fin.append L' Fin.elim0) o') =
        ∑ z' : Fluxes (2 + 2),
          (if z 0 = z' 0 ∧ z 1 = z' 1 ∧ z 2 = z' 2 ∧ z 3 + o 0 = 0 ∧ z' 3 + o' 0 = 0 then
            w (linkCoeff lk * (z 0 + z 1)) L Fin.elim0 L' Fin.elim0 else 0) *
          fluxValue lk (nestedCap 2) z' Fin.elim0 := fun z => by
    refine Eq.trans ?_ ((fluxValue_comp_middle (lk := lk) (nestedCap 2)
      (((strands (show l + (2 + 2) + 1 = l + 2 + (1 + 2) by omega)).comp
        ((T.realize 2).tensor ((KirbyDiagram.id 1).tensor (cap.comp cup)))).comp
          (strands (show l' + 2 + (1 + 2) = l' + (2 + 2) + 1 by omega)))
      L' (Fin.append (Fin.append L z) o) o' Fin.elim0).trans
      (Finset.sum_congr rfl fun z' _ => ?_))
    · exact (congrFun (congrFun (Matrix.mul_assoc _ _ _) _) _).symm
    · rw [fluxValue_comp_strands, key]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun z _ =>
    congrArg (fluxValue lk (nestedCup 2) Fin.elim0 z * ·) (inner z)).symm
  simp only [sum_fluxes_add, fluxValue_nestedCup, fluxValue_nestedCap, sum_fluxes_two]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Fin.append, Fin.addCases]
  simp [fluxMirror_pair, Matrix.vecCons_inj, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    neg_add_eq_zero]
  have ho : o = o' ↔ o 0 = o' 0 :=
    ⟨fun h => by rw [h], fun h => funext fun i => by rw [Subsingleton.elim i 0, h]⟩
  by_cases h : o 0 = o' 0
  · rw [if_pos (ho.2 h)]
    simp [h]
    exact (Equiv.sum_comp (Equiv.addLeft (o' 0))
      fun c => w (linkCoeff lk * c) L Fin.elim0 L' Fin.elim0).symm
  · rw [if_neg (fun e => h (ho.1 e))]
    simp [h]

/-- A cancelling pair leaves the colourings unchanged. -/
theorem fluxValue_cancel_pair {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    fluxValue lk T.ringedClosure = fluxValue lk (T.realize 0) := by
  obtain ⟨w, hw⟩ := exists_fluxValue_realize T
  funext L L'
  exact ((fluxValue_closure T w hw L L').2.1).trans ((fluxValue_closure T w hw L L').2.2).symm

/-- 2-deformations keep the flux colourings. -/
theorem fluxValue_eq_of_twoDeformation {f g : KirbyDiagram a b} (h : TwoDeformation f g) :
    fluxValue lk f = fluxValue lk g := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' =>
    change fluxValue lk _ * fluxValue lk _ = fluxValue lk _ * fluxValue lk _
    rw [ih, ih']
  | tensor_congr _ _ ih ih' => funext x y; simp only [fluxValue, ih, ih']
  | id_comp f => exact Matrix.one_mul _
  | comp_id f => exact Matrix.mul_one _
  | assoc f g h => exact Matrix.mul_assoc _ _ _
  | tensor_id a b => exact fluxValue_tensor_id a b
  | tensor_comp f g f' g' => exact fluxValue_tensor_comp f g f' g'
  | tensor_assoc f g h => exact fluxValue_tensor_assoc f g h
  | zero_tensor f => exact fluxValue_zero_tensor f
  | tensor_zero f => exact fluxValue_tensor_zero f
  | crossing_inv a b => exact fluxValue_crossing_inv a b
  | inv_crossing a b => exact fluxValue_inv_crossing a b
  | crossing_natural f g => exact fluxValue_crossing_natural f g
  | crossing_add_right a b c => exact fluxValue_crossing_add_right a b c
  | crossing_add_left a b c => exact fluxValue_crossing_add_left a b c
  | zigzag_left => exact fluxValue_zigzag_left
  | zigzag_right => exact fluxValue_zigzag_right
  | kink_side => exact fluxValue_kink_side
  | ring_crossing a b => exact fluxValue_ring_comp _
  | ring_turn n => exact fluxValue_ring_turn n
  | ring_push_cap a b => exact fluxValue_ring_comp _
  | ring_push_cup a b => exact (fluxValue_ring_comp _).symm
  | cancel_pair T => exact fluxValue_cancel_pair T
  | slide T => exact fluxValue_slide T

end Kirby.KirbyDiagram
