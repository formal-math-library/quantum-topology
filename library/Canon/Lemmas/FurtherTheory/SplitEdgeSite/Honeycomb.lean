import Canon.Lemmas.CombinatorialMap.EdgeWord
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The honeycomb lattice on the torus and flows on connected maps

The honeycomb lattice with periods `L` in both directions is given as a combinatorial map. For a
connected map and a finite commutative group `G` the flows, the functions on the edges whose
signed product at every vertex is trivial, are counted: `G` to the power `E - V + 1`.

## Main results

* `FurtherTheory.honeycomb`: the honeycomb lattice on the torus.
* `FurtherTheory.honeycomb_hasGenus`: it is a cell decomposition of the torus.
* `FurtherTheory.card_flows_mul`: the count of flows.
-/

namespace FurtherTheory

open CombinatorialMapB

section Honeycomb

variable (L : ℕ)

/-- The three steps from a vertex of the first kind to its neighbours of the second kind. -/
def honeycombStep : Fin 3 → ZMod L × ZMod L := ![(0, 0), (1, 0), (0, 1)]

/-- The rotation of the honeycomb lattice. The dart `(p, i, false)` leaves the vertex `p` of the
first kind along its `i`-th link and `(p, i, true)` is the other end of that link. -/
def honeycombRot : Equiv.Perm ((ZMod L × ZMod L) × Fin 3 × Bool) where
  toFun d := match d with
    | (p, i, false) => (p, i + 1, false)
    | (p, i, true) => (p + honeycombStep L i - honeycombStep L (i + 1), i + 1, true)
  invFun d := match d with
    | (p, i, false) => (p, i + 2, false)
    | (p, i, true) => (p + honeycombStep L i - honeycombStep L (i + 2), i + 2, true)
  left_inv := by
    rintro ⟨p, i, b⟩
    cases b <;> fin_cases i <;> simp [honeycombStep]
  right_inv := by
    rintro ⟨p, i, b⟩
    cases b <;> fin_cases i <;> simp [honeycombStep]

/-- The other end of a link of the honeycomb lattice. -/
def honeycombFlip : Equiv.Perm ((ZMod L × ZMod L) × Fin 3 × Bool) where
  toFun d := (d.1, d.2.1, !d.2.2)
  invFun d := (d.1, d.2.1, !d.2.2)
  left_inv := by rintro ⟨p, i, b⟩; simp
  right_inv := by rintro ⟨p, i, b⟩; simp

/-- The hexagon on the left of a dart of the honeycomb lattice. -/
def honeycombFace : (ZMod L × ZMod L) × Fin 3 × Bool → ZMod L × ZMod L
  | (p, i, false) => p - honeycombStep L (i + 2)
  | (p, i, true) => p - honeycombStep L (i + 1)

/-- One step along a hexagon from the first kind of vertex to the second. -/
theorem honeycombRot_symm_flip_false (p : ZMod L × ZMod L) (i : Fin 3) :
    (honeycombRot L).symm (honeycombFlip L (p, i, false)) =
      (p + honeycombStep L i - honeycombStep L (i + 2), i + 2, true) :=
  rfl

/-- One step along a hexagon from the second kind of vertex to the first. -/
theorem honeycombRot_symm_flip_true (p : ZMod L × ZMod L) (i : Fin 3) :
    (honeycombRot L).symm (honeycombFlip L (p, i, true)) = (p, i + 2, false) :=
  rfl

/-- The `j`-th dart around the hexagon `f`. -/
def honeycombCorner (f : ZMod L × ZMod L) (j : Fin 6) : (ZMod L × ZMod L) × Fin 3 × Bool :=
  ![(f + honeycombStep L 2, 0, false), (f + honeycombStep L 0, 2, true),
    (f + honeycombStep L 0, 1, false), (f + honeycombStep L 1, 0, true),
    (f + honeycombStep L 1, 2, false), (f + honeycombStep L 2, 1, true)] j

/-- The darts around a hexagon follow each other. -/
theorem honeycombRot_symm_flip_corner (f : ZMod L × ZMod L) (j : Fin 6) :
    (honeycombRot L).symm (honeycombFlip L (honeycombCorner L f j)) =
      honeycombCorner L f (j + 1) := by
  fin_cases j <;>
    simp [honeycombCorner, honeycombRot_symm_flip_false, honeycombRot_symm_flip_true,
      honeycombStep, sub_eq_add_neg, add_assoc]

/-- The darts around a hexagon have it on their left. -/
theorem honeycombFace_corner (f : ZMod L × ZMod L) (j : Fin 6) :
    honeycombFace L (honeycombCorner L f j) = f := by
  fin_cases j <;> simp [honeycombCorner, honeycombFace, honeycombStep]

/-- Every dart is one of those around its hexagon. -/
theorem exists_honeycombCorner_eq (d : (ZMod L × ZMod L) × Fin 3 × Bool) :
    ∃ j, honeycombCorner L (honeycombFace L d) j = d := by
  obtain ⟨p, i, b⟩ := d
  cases b <;> fin_cases i
  · exact ⟨0, by simp [honeycombCorner, honeycombFace, honeycombStep]⟩
  · exact ⟨2, by simp [honeycombCorner, honeycombFace, honeycombStep]⟩
  · exact ⟨4, by simp [honeycombCorner, honeycombFace, honeycombStep]⟩
  · exact ⟨3, by simp [honeycombCorner, honeycombFace, honeycombStep]⟩
  · exact ⟨5, by simp [honeycombCorner, honeycombFace, honeycombStep]⟩
  · exact ⟨1, by simp [honeycombCorner, honeycombFace, honeycombStep]⟩

/-- Iterating the step around a hexagon runs through its darts. -/
theorem honeycombFaceStep_iterate (n : ℕ) (f : ZMod L × ZMod L) (j : Fin 6) :
    (fun d => (honeycombRot L).symm (honeycombFlip L d))^[n] (honeycombCorner L f j) =
      honeycombCorner L f (j + n • 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, succ_nsmul, ← add_assoc]
    exact honeycombRot_symm_flip_corner L f _

/-- The dart at the vertex `(q, b)` on its `i`-th link. -/
def honeycombStar (q : ZMod L × ZMod L) (b : Bool) (i : Fin 3) :
    (ZMod L × ZMod L) × Fin 3 × Bool :=
  (if b = true then q - honeycombStep L i else q, i, b)

/-- The rotation runs through the three links at a vertex. -/
theorem honeycombRot_iterate_star (n : ℕ) (q : ZMod L × ZMod L) (b : Bool) (i : Fin 3) :
    (honeycombRot L)^[n] (honeycombStar L q b i) = honeycombStar L q b (i + n • 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, succ_nsmul, ← add_assoc]
    cases b <;> simp [honeycombStar, honeycombRot]

variable [NeZero L]

/-- The honeycomb lattice on the torus with `L²` hexagons, `2 L²` vertices and `3 L²` links. -/
def honeycomb : CombinatorialMapB ((ZMod L × ZMod L) × Fin 3 × Bool)
    ((ZMod L × ZMod L) × Bool) ((ZMod L × ZMod L) × Fin 3) (ZMod L × ZMod L) :=
  ofTables (honeycombRot L) (honeycombFlip L)
    (fun d => (if d.2.2 = true then d.1 + honeycombStep L d.2.1 else d.1, d.2.2))
    (fun d => (d.1, d.2.1)) (honeycombFace L) 6
    (by rintro ⟨p, i, b⟩; simp [honeycombFlip])
    (by rintro ⟨p, i, b⟩; cases b <;> simp [honeycombFlip])
    (fun v => ⟨honeycombStar L v.1 v.2 0, by obtain ⟨q, b⟩ := v; cases b <;> simp [honeycombStar]⟩)
    (by rintro ⟨p, i⟩; exact ⟨(p, i, false), rfl⟩)
    (fun f => ⟨honeycombCorner L f 0, honeycombFace_corner L f 0⟩)
    (by rintro ⟨p, i, b⟩; cases b <;> simp [honeycombRot])
    (by
      rintro ⟨p, i, b⟩ ⟨p', i', b'⟩ h
      dsimp only at h
      obtain ⟨h₁, rfl⟩ := Prod.mk.injEq .. ▸ h
      obtain ⟨n, hn, hn'⟩ :=
        (by decide : ∀ a c : Fin 3, ∃ n < 6, a + n • 1 = c) i i'
      refine ⟨n, hn, ?_⟩
      have e : ∀ p i, (p, i, b) =
          honeycombStar L (if b = true then p + honeycombStep L i else p) b i := fun p i => by
        cases b <;> simp [honeycombStar]
      rw [e p i, honeycombRot_iterate_star, hn', e p' i']
      exact congrArg (honeycombStar L · b i') h₁)
    (by
      rintro ⟨p, i, b⟩ ⟨p', i', b'⟩
      cases b <;> cases b' <;> simp [honeycombFlip, eq_comm])
    (by
      intro d
      obtain ⟨j, hj⟩ := exists_honeycombCorner_eq L d
      rw [← hj, honeycombRot_symm_flip_corner, honeycombFace_corner, honeycombFace_corner])
    (by
      intro d d' h
      obtain ⟨j, hj⟩ := exists_honeycombCorner_eq L d
      obtain ⟨j', hj'⟩ := exists_honeycombCorner_eq L d'
      obtain ⟨n, hn, hn'⟩ : ∃ n < 6, j + n • 1 = j' :=
        (by decide : ∀ a b : Fin 6, ∃ n < 6, a + n • 1 = b) j j'
      exact ⟨n, hn, by rw [← hj, honeycombFaceStep_iterate, hn', ← hj', h]⟩)

/-- The honeycomb lattice is connected and lies on the torus. -/
theorem honeycomb_hasGenus : (honeycomb L).HasGenus 1 := by
  set H := Subgroup.closure {(honeycomb L).rot, (honeycomb L).flip}
  let R : (ZMod L × ZMod L) × Fin 3 × Bool → (ZMod L × ZMod L) × Fin 3 × Bool → Prop :=
    fun d d' => ∃ s ∈ H, s d = d'
  have refl : ∀ d, R d d := fun d => ⟨1, H.one_mem, rfl⟩
  have symm : ∀ {d d'}, R d d' → R d' d := by
    rintro d d' ⟨s, hs, rfl⟩
    exact ⟨s⁻¹, H.inv_mem hs, s.symm_apply_apply d⟩
  have trans : ∀ {d d' d''}, R d d' → R d' d'' → R d d'' := by
    rintro d d' d'' ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨t * s, H.mul_mem ht hs, rfl⟩
  have hr : ∀ d, R d (honeycombRot L d) := fun d =>
    ⟨_, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
  have hf : ∀ d, R d (honeycombFlip L d) := fun d =>
    ⟨_, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
  -- the dart of a vertex of the first kind and its translates
  have h0 : ∀ p (i : Fin 3) b, R (p, 0, false) (p, i, b) := by
    intro p i b
    have h1 : R (p, 0, false) (p, 1, false) := hr (p, 0, false)
    have h2 : R (p, 0, false) (p, 2, false) := trans h1 (hr (p, 1, false))
    have h : R (p, 0, false) (p, i, false) := by
      fin_cases i
      · exact refl _
      · exact h1
      · exact h2
    cases b
    · exact h
    · exact trans h (hf (p, i, false))
  have hx : ∀ p i, R (p, 0, false) (p + honeycombStep L i - honeycombStep L (i + 1), 0, false) :=
    fun p i => trans (trans (h0 p i true) (hr (p, i, true))) (symm (h0 _ (i + 1) true))
  have hor : R ((0, 0), 0, false) ((0, 0), 0, false) := refl _
  have hcol : ∀ n : ℕ, R ((0, 0), 0, false) (((n : ZMod L), 0), 0, false) := by
    intro n
    induction n with
    | zero => simpa using hor
    | succ n ih =>
      refine trans ih ?_
      have := symm (hx ((((n + 1 : ℕ) : ZMod L)), 0) 0)
      simpa [honeycombStep] using this
  have hrow : ∀ (x : ZMod L) (n : ℕ), R ((0, 0), 0, false) ((x, (n : ZMod L)), 0, false) := by
    intro x n
    induction n with
    | zero => simpa using hcol x.val
    | succ n ih =>
      refine trans ih ?_
      have := hx (x, (n : ZMod L)) 2
      simpa [honeycombStep] using this
  have hall : ∀ d, R ((0, 0), 0, false) d := by
    rintro ⟨⟨x, y⟩, i, b⟩
    refine trans ?_ (h0 (x, y) i b)
    simpa using hrow x y.val
  refine ⟨⟨((0, 0), 0, false)⟩, fun d d' => trans (symm (hall d)) (hall d'), ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_bool,
    Fintype.card_fin]
  push_cast
  ring

end Honeycomb

section Flows

variable {D V E F : Type*} [Fintype D] [Fintype V] [DecidableEq V]
  {G : Type*} [CommGroup G]
  (M : CombinatorialMapB D V E F) (s : D → Bool)

/-- The signed product at every vertex of the values of the edges at it. -/
def outflow : (E → G) →* (V → G) where
  toFun x v := ∏ h : {h : D // M.vert h = v},
    if s h.1 = true then x (M.edge h.1) else (x (M.edge h.1))⁻¹
  map_one' := by funext v; simp
  map_mul' x y := by
    funext v
    simp only [Pi.mul_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h _ => ?_
    split_ifs <;> simp [mul_comm]

variable {M s}

omit [Fintype V] in
/-- The outflow of a value on a single edge is that value at one end and its inverse at the
other. -/
theorem outflow_mulSingle [DecidableEq E] (hs : ∀ d, s (M.flip d) = !s d) (d : D)
    (hd : s d = true) (g : G) :
    outflow M s (Pi.mulSingle (M.edge d) g) =
      Pi.mulSingle (M.vert d) g * Pi.mulSingle (M.vert (M.flip d)) g⁻¹ := by
  funext v
  let f : D → G := fun h => if M.vert h = v then
    (if s h = true then (Pi.mulSingle (M.edge d) g : E → G) (M.edge h)
      else ((Pi.mulSingle (M.edge d) g : E → G) (M.edge h))⁻¹) else 1
  have h1 : outflow M s (Pi.mulSingle (M.edge d) g) v = ∏ h : D, f h := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_subtype (p := fun h => M.vert h = v)]
    · rfl
    · simp
  rw [h1, Finset.prod_eq_mul d (M.flip d) (M.flip_ne d).symm]
  · simp only [f, Pi.mul_apply, M.edge_flip_eq, hs, hd, Bool.not_true,
      if_true, Bool.false_eq_true, if_false, Pi.mulSingle_apply, eq_comm (a := v)]
  · intro h _ hne
    have : M.edge h ≠ M.edge d := fun he => by
      rcases (M.edge_eq_iff d h).1 he.symm with e | e
      · exact hne.1 e
      · exact hne.2 e
    simp [f, this]
  · simp
  · simp

/-- **The number of flows.** On a connected map the functions on the edges with trivial signed
product at every vertex are `|G| ^ (E - V + 1)` in number. -/
theorem card_flows_mul [Fintype E] [DecidableEq E] [Finite G] (hs : ∀ d, s (M.flip d) = !s d)
    (hconn : Nonempty D ∧ ∀ d d' : D, ∃ p ∈ Subgroup.closure {M.rot, M.flip}, p d = d') :
    Nat.card {x : E → G // ∀ v, outflow M s x v = 1} * Nat.card G ^ Fintype.card V =
      Nat.card G ^ (Fintype.card E + 1) := by
  let ψ : (V → G) →* G :=
    { toFun := fun f => ∏ v, f v
      map_one' := by simp
      map_mul' := fun f g => Finset.prod_mul_distrib }
  have hstep : ∀ (d : D) (g : G),
      Pi.mulSingle (M.vert d) g * Pi.mulSingle (M.vert (M.flip d)) g⁻¹ ∈
        (outflow (G := G) M s).range := by
    intro d g
    by_cases hd : s d = true
    · exact ⟨_, outflow_mulSingle hs d hd g⟩
    · refine ⟨_, (outflow_mulSingle hs (M.flip d) (by simp [hs, hd]) g⁻¹).trans ?_⟩
      rw [M.flip_flip, inv_inv, mul_comm]
  have hpath : ∀ p ∈ Subgroup.closure {M.rot, M.flip}, ∀ (d : D) (g : G),
      Pi.mulSingle (M.vert d) g * Pi.mulSingle (M.vert (p d)) g⁻¹ ∈
        (outflow (G := G) M s).range := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem q hq =>
      intro d g
      rcases hq with rfl | rfl
      · have h : M.vert (M.rot d) = M.vert d := ((M.vert_eq_iff d (M.rot d)).2 ⟨1, rfl⟩).symm
        rw [h, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one]
        exact one_mem _
      · exact hstep d g
    | one =>
      intro d g
      rw [Equiv.Perm.one_apply, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one]
      exact one_mem _
    | mul p q _ _ hp hq =>
      intro d g
      have h := mul_mem (hq d g) (hp (q d) g)
      rwa [mul_assoc, ← mul_assoc (Pi.mulSingle (M := fun _ => G) (M.vert (q d)) g⁻¹),
        ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, one_mul] at h
    | inv p _ hp =>
      intro d g
      have h := hp (p⁻¹ d) g⁻¹
      rwa [show p (p⁻¹ d) = d from p.apply_symm_apply d, inv_inv, mul_comm] at h
  obtain ⟨⟨d₀⟩, hconn⟩ := hconn
  have hrange : (outflow (G := G) M s).range = ψ.ker := by
    refine le_antisymm ?_ fun f hf => ?_
    · rintro _ ⟨x, rfl⟩
      rw [← Finset.univ_prod_mulSingle x, map_prod, MonoidHom.mem_ker, map_prod]
      refine Finset.prod_eq_one fun e _ => ?_
      obtain ⟨d, hde, hd⟩ : ∃ d, M.edge d = e ∧ s d = true := by
        obtain ⟨d, rfl⟩ := M.edge_surjective e
        cases hd : s d
        · exact ⟨M.flip d, M.edge_flip_eq d, by simp [hs, hd]⟩
        · exact ⟨d, rfl, hd⟩
      subst hde
      rw [outflow_mulSingle hs d hd, map_mul]
      simp [ψ]
    · have hsum : (∏ v, f v) = 1 := hf
      have h : f = ∏ v, Pi.mulSingle v (f v) * Pi.mulSingle (M.vert d₀) (f v)⁻¹ := by
        rw [Finset.prod_mul_distrib, Finset.univ_prod_mulSingle]
        have h' : ∏ v, Pi.mulSingle (M.vert d₀) (f v)⁻¹ = (1 : V → G) := by
          have := map_prod (MonoidHom.mulSingle (fun _ : V => G) (M.vert d₀))
            (fun v => (f v)⁻¹) Finset.univ
          simp only [MonoidHom.mulSingle_apply] at this
          rw [← this, Finset.prod_inv_distrib, hsum, inv_one, Pi.mulSingle_one]
        rw [h', mul_one]
      rw [h]
      refine Subgroup.prod_mem _ fun v _ => ?_
      obtain ⟨d, rfl⟩ := M.vert_surjective v
      obtain ⟨p, hp, rfl⟩ := hconn d₀ d
      have := hpath p hp d₀ (f (M.vert (p d₀)))⁻¹
      rwa [inv_inv, mul_comm] at this
  have hψ : Function.Surjective ψ := fun g => ⟨Pi.mulSingle (M.vert d₀) g, by simp [ψ]⟩
  have hk : Nat.card ψ.ker * Nat.card G = Nat.card G ^ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card (α := V), ← Nat.card_fun,
      Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv, mul_comm]
  have hflows : Nat.card {x : E → G // ∀ v, outflow M s x v = 1} =
      Nat.card (outflow (G := G) M s).ker :=
    Nat.card_congr
      (Equiv.subtypeEquivRight fun x => (funext_iff (f := outflow M s x) (g := 1)).symm)
  have hE : Nat.card (outflow (G := G) M s).ker * Nat.card ψ.ker = Nat.card G ^ Fintype.card E := by
    rw [← Nat.card_eq_fintype_card (α := E), ← Nat.card_fun,
      Subgroup.card_eq_card_quotient_mul_card_subgroup (outflow (G := G) M s).ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (outflow (G := G) M s)).toEquiv, hrange,
      mul_comm]
  rw [hflows, ← hk, ← mul_assoc, hE, pow_succ]

end Flows

end FurtherTheory
