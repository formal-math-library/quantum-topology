import Canon.Lemmas.Quantum.LocalOpOnApply
import Canon.Quantum.TopologicalOrder
import Canon.Quantum.TorusTopologicalOrder
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Star.StarProjection

/-!
# The toric code on a periodic square lattice

The toric code with the two qubits of the edges leaving a site grouped at that site, four states
a site. The term at a site forbids a flux through the plaquette with that corner and a charge at
the site. Every operator on a square smaller than the torus acts as a scalar on the ground space,
and annihilates the ground space only if it annihilates the states that have neither flux nor
charge near the square.

## Main results

* `LatticeDynamics.ToricCode.isTQO1`: error correction on squares of side less than the torus.
* `LatticeDynamics.ToricCode.isTQO2`: consistency of the local and global ground spaces there.
* `LatticeDynamics.ToricCode.two_le_finrank`: the ground space is degenerate.
-/

open Quantum Finset

namespace LatticeDynamics

namespace ToricCode

variable {L : ℕ}

/-- A field of bits on the edges: the bit at `(v, i)` is that of the edge from `v` along axis `i`. -/
abbrev EdgeField (L : ℕ) : Type := (Fin 2 → ZMod L) → Fin 2 → ZMod 2

/-- The unit step along an axis. -/
def step (i : Fin 2) : Fin 2 → ZMod L := Pi.single i 1

/-- The coboundary of a bit at each site. -/
def grad (g : (Fin 2 → ZMod L) → ZMod 2) : EdgeField L := fun v i => g v + g (v + step i)

/-- The flux through the plaquette with corner `v`. -/
def flux (x : EdgeField L) (v : Fin 2 → ZMod L) : ZMod 2 :=
  x v 0 + x v 1 + x (v + step 1) 0 + x (v + step 0) 1

/-- The four states of a site as the bits of the two edges leaving it. -/
def bits : Fin 4 ≃ (Fin 2 → ZMod 2) := (finFunctionFinEquiv (m := 2) (n := 2)).symm

/-- The bits on the edges of a configuration. -/
def edges (y : (Fin 2 → ZMod L) → Fin 4) : EdgeField L := fun v => bits (y v)

/-- A configuration with some of its edges flipped. -/
def shift (x : EdgeField L) (y : (Fin 2 → ZMod L) → Fin 4) : (Fin 2 → ZMod L) → Fin 4 :=
  fun v => bits.symm (edges y v + x v)

/-- The star flip at `v`. -/
def flipAt (v : Fin 2 → ZMod L) (y : (Fin 2 → ZMod L) → Fin 4) : (Fin 2 → ZMod L) → Fin 4 :=
  shift (grad (Pi.single v 1)) y

/-- Flipping adds the bits. -/
theorem edges_shift (x : EdgeField L) (y : (Fin 2 → ZMod L) → Fin 4) :
    edges (shift x y) = edges y + x := funext fun v => by simp [edges, shift]

/-- A configuration is determined by its bits. -/
theorem edges_injective : Function.Injective (edges (L := L)) := fun _ _ h =>
  funext fun v => bits.injective (congrFun h v)

/-- A field of bits is its own negative. -/
theorem add_self (x : EdgeField L) : x + x = 0 :=
  funext fun _ => funext fun _ => CharTwo.add_self_eq_zero _

/-- Successive flips add. -/
theorem shift_shift (x x' : EdgeField L) (y : (Fin 2 → ZMod L) → Fin 4) :
    shift x (shift x' y) = shift (x' + x) y :=
  edges_injective (by simp only [edges_shift, add_assoc])

/-- A flip undoes itself. -/
theorem shift_shift_self (x : EdgeField L) (y : (Fin 2 → ZMod L) → Fin 4) :
    shift x (shift x y) = y :=
  edges_injective (by rw [edges_shift, edges_shift, add_assoc, add_self, add_zero])

/-- Any configuration is a flip of any other. -/
theorem eq_shift_add (y z : (Fin 2 → ZMod L) → Fin 4) : z = shift (edges y + edges z) y :=
  edges_injective (by rw [edges_shift, ← add_assoc, add_self, zero_add])

/-- The coboundary is additive. -/
theorem grad_add (g g' : (Fin 2 → ZMod L) → ZMod 2) : grad (g + g') = grad g + grad g' :=
  funext fun v => funext fun i => by simp only [grad, Pi.add_apply]; ring

/-- The flux is additive. -/
theorem flux_add (x x' : EdgeField L) (v : Fin 2 → ZMod L) :
    flux (x + x') v = flux x v + flux x' v := by
  simp only [flux, Pi.add_apply]
  ring

/-- A coboundary has no flux. -/
theorem flux_grad (g : (Fin 2 → ZMod L) → ZMod 2) (v : Fin 2 → ZMod L) : flux (grad g) v = 0 := by
  simp only [flux, grad]
  rw [add_right_comm v (step 1) (step 0)]
  linear_combination (g v + g (v + step 0) + g (v + step 1) + g (v + step 0 + step 1)) *
    CharTwo.two_eq_zero (R := ZMod 2)

/-- A star flip keeps the fluxes. -/
theorem flux_flipAt (v w : Fin 2 → ZMod L) (y : (Fin 2 → ZMod L) → Fin 4) :
    flux (edges (flipAt w y)) v = flux (edges y) v := by
  rw [flipAt, edges_shift, flux_add, flux_grad, add_zero]

/-- A star flip is an involution. -/
theorem flipAt_flipAt (v : Fin 2 → ZMod L) (y : (Fin 2 → ZMod L) → Fin 4) :
    flipAt v (flipAt v y) = y :=
  shift_shift_self _ y

/-- Star flips commute. -/
theorem flipAt_comm (v w : Fin 2 → ZMod L) (y : (Fin 2 → ZMod L) → Fin 4) :
    flipAt v (flipAt w y) = flipAt w (flipAt v y) := by
  simp only [flipAt, shift_shift, add_comm]

variable [NeZero L]

/-- The term at a site: one minus the product of the projections onto no flux through its plaquette
and no charge at the site. -/
noncomputable def term (v : Fin 2 → ZMod L) :
    EuclideanSpace ℂ ((Fin 2 → ZMod L) → Fin 4) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → ZMod L) → Fin 4) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun y z =>
    (if z = y then (1 : ℂ) else 0) - if flux (edges y) v = 0 then
      2⁻¹ * ((if z = y then (1 : ℂ) else 0) + if z = flipAt v y then (1 : ℂ) else 0) else 0)

/-- The coordinates of a value of a term. -/
theorem term_apply (v : Fin 2 → ZMod L) (ψ : EuclideanSpace ℂ ((Fin 2 → ZMod L) → Fin 4))
    (y : (Fin 2 → ZMod L) → Fin 4) :
    (term v ψ).ofLp y = ψ.ofLp y -
      if flux (edges y) v = 0 then 2⁻¹ * (ψ.ofLp y + ψ.ofLp (flipAt v y)) else 0 := by
  rw [term, Matrix.ofLp_toEuclideanCLM]
  by_cases h : flux (edges y) v = 0 <;>
    simp [Matrix.mulVec, dotProduct, h, sub_mul, add_mul, mul_add, Finset.sum_add_distrib]

/-- The terms are orthogonal projections. -/
theorem isStarProjection_term (v : Fin 2 → ZMod L) : IsStarProjection (term v) := by
  constructor
  · refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun y => ?_
    rw [mul_apply_eq_comp]
    simp only [term_apply, flux_flipAt, flipAt_flipAt]
    split_ifs <;> ring
  · refine IsSelfAdjoint.map ?_ _
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    ext y z
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sub]
    rcases eq_or_ne y z with rfl | hne
    · split_ifs <;> simp
    by_cases hz : y = flipAt v z
    · subst hz
      simp [flux_flipAt, flipAt_flipAt, hne, hne.symm, apply_ite (star (R := ℂ))]
    · have hy : z ≠ flipAt v y := fun e => hz (by rw [e, flipAt_flipAt])
      simp [hne, hne.symm, hz, hy]

/-- The terms commute. -/
theorem commute_term (v w : Fin 2 → ZMod L) : Commute (term v) (term w) :=
  ContinuousLinearMap.ext fun ψ => PiLp.ext fun y => by
    simp only [mul_apply_eq_comp, term_apply, flux_flipAt, flipAt_comm v w y]
    split_ifs <;> ring

/-- The vectors in a local ground space: no flux and invariance under the stars inside. -/
theorem mem_localGroundSpace_iff (S : Finset (Fin 2 → ZMod L))
    (ψ : EuclideanSpace ℂ ((Fin 2 → ZMod L) → Fin 4)) :
    ψ ∈ localGroundSpace (torusBall · 1) term S ↔ ∀ v, torusBall v 1 ⊆ S → ∀ y,
      (flux (edges y) v ≠ 0 → ψ.ofLp y = 0) ∧ ψ.ofLp (flipAt v y) = ψ.ofLp y := by
  simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, PiLp.ext_iff, term_apply, PiLp.zero_apply]
  refine forall_congr' fun v => imp_congr_right fun _ => ⟨fun h y => ?_, fun h y => ?_⟩
  · have h1 := h y
    have h2 := h (flipAt v y)
    rw [flux_flipAt, flipAt_flipAt] at h2
    by_cases hb : flux (edges y) v = 0
    · rw [if_pos hb] at h1
      exact ⟨fun e => absurd hb e, by linear_combination (-2 : ℂ) * h1⟩
    · rw [if_neg hb, sub_zero] at h1 h2
      exact ⟨fun _ => h1, by rw [h1, h2]⟩
  · obtain ⟨h1, h2⟩ := h y
    by_cases hb : flux (edges y) v = 0
    · rw [if_pos hb, h2]
      ring
    · rw [if_neg hb, h1 hb, sub_zero]

omit [NeZero L] in
/-- A vector invariant under the stars at the sites of a set is invariant under the coboundary of
every bit field that vanishes off the set. -/
theorem apply_shift_grad (F : ((Fin 2 → ZMod L) → Fin 4) → ℂ) (T : Finset (Fin 2 → ZMod L))
    (hF : ∀ v ∈ T, ∀ y, F (flipAt v y) = F y) :
    ∀ g : (Fin 2 → ZMod L) → ZMod 2, (∀ v, v ∉ T → g v = 0) →
      ∀ y, F (shift (grad g) y) = F y := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro g hg y
    have : g = 0 := funext fun v => hg v (Finset.notMem_empty v)
    exact congrArg F (edges_injective (by
      rw [edges_shift, this]
      exact add_eq_left.mpr (funext fun _ => funext fun _ => add_zero 0)))
  | insert a T _ ih =>
    intro g hg y
    have hF' : ∀ v ∈ T, ∀ y, F (flipAt v y) = F y := fun v hv =>
      hF v (Finset.mem_insert_of_mem hv)
    have hg' : ∀ v, v ∉ T → (g + (Pi.single a (g a) : (Fin 2 → ZMod L) → ZMod 2)) v = 0 := fun v hv => by
      rcases eq_or_ne v a with rfl | hva
      · simp [CharTwo.add_self_eq_zero]
      · simp [hva, hg v (by simp [hva, hv])]
    have hg2 : g = Pi.single a (g a) + (g + Pi.single a (g a)) := funext fun v => by
      simp only [Pi.add_apply]
      linear_combination (-(Pi.single a (g a) : (Fin 2 → ZMod L) → ZMod 2) v) *
        CharTwo.two_eq_zero (R := ZMod 2)
    rw [hg2, grad_add, ← shift_shift, ih hF' _ hg']
    have h01 : g a = 0 ∨ g a = 1 := by generalize g a = b; revert b; decide
    rcases h01 with e | e <;> rw [e]
    · exact ih hF' _ (fun v _ => by simp) y
    · exact hF a (Finset.mem_insert_self a T) y

/-- A site of the square with corner `u` by its coordinates. -/
theorem mem_torusCube_iff {u v : Fin 2 → ZMod L} {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    v ∈ torusCube u ℓ ↔ ∀ i, (v i - u i).val < ℓ := by
  simp only [torusCube, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩ i
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    exact (k i).2
  · intro h
    exact ⟨fun i => ⟨(v i - u i).val, h i⟩, funext fun i => by
      simp⟩

/-- Without flux at the sites of a square smaller than the torus, the bits on its edges are a
coboundary. -/
theorem exists_grad_eq {u : Fin 2 → ZMod L} {ℓ : ℕ} (h0 : 1 ≤ ℓ) (hℓ : ℓ < L) {x : EdgeField L}
    (hx : ∀ v ∈ torusCube u ℓ, flux x v = 0) :
    ∃ g, ∀ v ∈ torusCube u ℓ, grad g v = x v := by
  let at' : ℕ → ℕ → Fin 2 → ZMod L := fun a b i => u i + ((![a, b] i : ℕ) : ZMod L)
  let h : ℕ → ℕ → ZMod 2 := fun a b =>
    ∑ k ∈ range a, x (at' k 0) 0 + ∑ k ∈ range b, x (at' a k) 1
  let G : ℕ → ℕ → ZMod 2 := fun a b =>
    if a < ℓ then h a b else h (ℓ - 1) b + x (at' (ℓ - 1) b) 0
  refine ⟨fun v => G (v 0 - u 0).val (v 1 - u 1).val, fun v hv => ?_⟩
  have hv' := (mem_torusCube_iff hℓ.le).1 hv
  obtain ⟨a, ha⟩ : ∃ a, a = (v 0 - u 0).val := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (v 1 - u 1).val := ⟨_, rfl⟩
  have haℓ : a < ℓ := ha ▸ hv' 0
  have hbℓ : b < ℓ := hb ▸ hv' 1
  have e : v = at' a b := funext fun i => by
    fin_cases i <;> simp [at', ha, hb]
  have hval : ∀ (c : ZMod L) (n : ℕ), n < L → (c + (n : ZMod L) - c).val = n := fun c n hn => by
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hn]
  have step0 : ∀ p q, at' p q + step 0 = at' (p + 1) q := fun p q => funext fun i => by
    fin_cases i <;> simp [at', step, add_assoc]
  have step1 : ∀ p q, at' p q + step 1 = at' p (q + 1) := fun p q => funext fun i => by
    fin_cases i <;> simp [at', step, add_assoc]
  have hG : ∀ p q, p < L → q < L → G (at' p q 0 - u 0).val (at' p q 1 - u 1).val = G p q :=
    fun p q hp hq => by
      simp [at', Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]
  have vert : h a (b + 1) = h a b + x (at' a b) 1 := by
    simp only [h, Finset.sum_range_succ, add_assoc]
  have horiz : ∀ q, q < ℓ → a + 1 < ℓ → h (a + 1) q = h a q + x (at' a q) 0 := by
    intro q hq ha1
    induction q with
    | zero => simp [h, Finset.sum_range_succ]
    | succ q ih =>
      have hm : at' a q ∈ torusCube u ℓ := (mem_torusCube_iff hℓ.le).2 fun i => by
        fin_cases i <;> simp [at', ZMod.val_natCast_of_lt (show a < L by omega),
          ZMod.val_natCast_of_lt (show q < L by omega)] <;> omega
      have hf := hx _ hm
      rw [flux, step0, step1] at hf
      have ih' := ih (by omega)
      simp only [h, Finset.sum_range_succ] at ih' ⊢
      linear_combination ih' + hf - (x (at' a q) 1 + x (at' a (q + 1)) 0) *
        CharTwo.two_eq_zero (R := ZMod 2)
  funext i
  rw [e]
  simp only [grad]
  fin_cases i
  · rw [hG a b (by omega) (by omega), Fin.zero_eta, step0, hG (a + 1) b (by omega) (by omega)]
    simp only [G, if_pos haℓ]
    split_ifs with h1
    · rw [horiz b hbℓ h1]
      linear_combination h a b * CharTwo.two_eq_zero (R := ZMod 2)
    · obtain rfl : a = ℓ - 1 := by omega
      linear_combination h (ℓ - 1) b * CharTwo.two_eq_zero (R := ZMod 2)
  · rw [hG a b (by omega) (by omega), Fin.mk_one, step1, hG a (b + 1) (by omega) (by omega)]
    simp only [G, if_pos haℓ, vert]
    linear_combination h a b * CharTwo.two_eq_zero (R := ZMod 2)

/-- A field of bits without flux carried by the edges of a square smaller than the torus is the
coboundary of a bit field carried by the square. -/
theorem exists_grad_eq_of_flux_eq_zero {u : Fin 2 → ZMod L} {ℓ : ℕ} (hℓ : ℓ < L)
    {x : EdgeField L} (hx : ∀ v, v ∉ torusCube u ℓ → x v = 0) (hflux : ∀ v, flux x v = 0) :
    ∃ g, (∀ v, v ∉ torusCube u ℓ → g v = 0) ∧ x = grad g := by
  let at' : ℕ → ℕ → Fin 2 → ZMod L := fun a b i => u i - 1 + ((![a, b] i : ℕ) : ZMod L)
  let s : ℕ → ℕ → ZMod 2 := fun a b => ∑ k ∈ range a, x (at' k b) 0
  let co : (Fin 2 → ZMod L) → Fin 2 → ℕ := fun v i => (v i - u i + 1).val
  have out : ∀ a b, a < L → b < L → (a = 0 ∨ ℓ < a ∨ b = 0 ∨ ℓ < b) →
      x (at' a b) = 0 := fun a b ha hb hab => hx _ fun hm => by
    have hm' : ∀ i, ((![a, b] i : ℕ) : ZMod L).val = (![a, b] i : ℕ) := fun i =>
      ZMod.val_natCast_of_lt (by fin_cases i <;> simpa)
    obtain ⟨k, hk⟩ := Finset.mem_image.1 hm
    have key : ∀ i, (![a, b] i : ℕ) = (k i : ℕ) + 1 := fun i => by
      rw [← hm' i, ← ZMod.val_natCast_of_lt (show (k i : ℕ) + 1 < L by omega)]
      congr 1
      have hki : u i + ((k i : ℕ) : ZMod L) = at' a b i := congrFun hk.2 i
      simp only [at'] at hki
      push_cast
      linear_combination -hki
    have k0 := key 0
    have k1 := key 1
    have l0 := (k 0).2
    have l1 := (k 1).2
    simp at k0 k1
    omega
  have step0 : ∀ p q, at' p q + step 0 = at' (p + 1) q := fun p q => funext fun i => by
    fin_cases i <;> simp [at', step, add_assoc]
  have step1 : ∀ p q, at' p q + step 1 = at' p (q + 1) := fun p q => funext fun i => by
    fin_cases i <;> simp [at', step, add_assoc]
  have rows : ∀ a b, s a (b + 1) = s a b + x (at' 0 b) 1 + x (at' a b) 1 := by
    intro a b
    induction a with
    | zero => simp [s, CharTwo.add_self_eq_zero]
    | succ a ih =>
      have hf := hflux (at' a b)
      rw [flux, step0, step1] at hf
      simp only [s, Finset.sum_range_succ] at ih ⊢
      linear_combination ih + hf - (x (at' a b) 0 + x (at' (a + 1) b) 1) *
        CharTwo.two_eq_zero (R := ZMod 2)
  have wrap : ∀ b, at' L b = at' 0 b := fun b => funext fun i => by
    fin_cases i <;> simp [at']
  have wrap' : ∀ a, at' a L = at' a 0 := fun a => funext fun i => by
    fin_cases i <;> simp [at']
  have row : ∀ b, s L b = 0 := by
    intro b
    induction b with
    | zero =>
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [out k 0 (Finset.mem_range.1 hk) (NeZero.pos L) (by omega)]
      rfl
    | succ b ih =>
      rw [rows, ih, wrap, zero_add]
      exact CharTwo.add_self_eq_zero _
  have coat : ∀ a b, a < L → b < L → co (at' a b) 0 = a ∧ co (at' a b) 1 = b := fun a b ha hb => by
    refine ⟨?_, ?_⟩ <;> simp only [co, at'] <;> rw [show ∀ c n : ZMod L, c - 1 + n - c + 1 = n by
      intros; ring] <;> simp [Nat.mod_eq_of_lt, ha, hb]
  have atco : ∀ v, at' (co v 0) (co v 1) = v := fun v => funext fun i => by
    fin_cases i <;> simp [at', co]
  have hco : ∀ v i, co v i < L := fun v i => ZMod.val_lt _
  let g : (Fin 2 → ZMod L) → ZMod 2 := fun v => s (co v 0) (co v 1)
  have gat : ∀ a b, a < L → b ≤ L → g (at' a b) = s a b := fun a b ha hb => by
    rcases hb.lt_or_eq with hb | hb
    · simp only [g]
      rw [(coat a b ha hb).1, (coat a b ha hb).2]
    · rw [hb, wrap']
      simp only [g]
      rw [(coat a 0 ha (NeZero.pos L)).1, (coat a 0 ha (NeZero.pos L)).2]
      simp only [s, wrap']
  have gat0 : ∀ a b, a ≤ L → b < L → g (at' a b) = s a b := fun a b ha hb => by
    rcases ha.lt_or_eq with ha | ha
    · exact gat a b ha hb.le
    · rw [ha, wrap, gat 0 b (NeZero.pos L) hb.le, row]
      simp [s]
  refine ⟨g, fun v hv => ?_, funext fun v => funext fun i => ?_⟩
  · rw [← atco v] at hv ⊢
    have ha := hco v 0
    have hb := hco v 1
    rw [gat _ _ ha hb.le]
    generalize co v 0 = a at *
    generalize co v 1 = b at *
    have hab : a = 0 ∨ ℓ < a ∨ b = 0 ∨ ℓ < b := by
      by_contra hn
      push Not at hn
      exact hv (Finset.mem_image.2 ⟨![⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩], Finset.mem_univ _,
        funext fun i => by
          fin_cases i <;> simp [at', Nat.cast_sub (show 1 ≤ a by omega),
            Nat.cast_sub (show 1 ≤ b by omega)] <;> ring⟩)
    rcases hab with rfl | hla | hb'
    · simp [s]
    · have h2 := row b
      simp only [s] at h2 ⊢
      rw [← Finset.sum_range_add_sum_Ico _ ha.le] at h2
      rw [← h2, left_eq_add]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [out k b hk.2 hb (by omega)]
      rfl
    · refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [out k b (by omega) hb (by omega)]
      rfl
  · rw [← atco v]
    have ha := hco v 0
    have hb := hco v 1
    generalize co v 0 = a at *
    generalize co v 1 = b at *
    simp only [grad]
    fin_cases i
    · rw [Fin.zero_eta, step0, gat _ _ ha hb.le, gat0 (a + 1) b (by omega) hb]
      simp only [s, Finset.sum_range_succ]
      linear_combination -(∑ k ∈ range a, x (at' k b) 0) * CharTwo.two_eq_zero (R := ZMod 2)
    · rw [Fin.mk_one, step1, gat _ _ ha hb.le, gat a (b + 1) ha (by omega), rows,
        show x (at' 0 b) 1 = 0 from congrFun (out 0 b (NeZero.pos L) hb (by omega)) 1]
      linear_combination -(s a b) * CharTwo.two_eq_zero (R := ZMod 2)

open Classical in
/-- The flux-free fields carried by the edges of a set. -/
noncomputable def cycles (A : Finset (Fin 2 → ZMod L)) : Finset (EdgeField L) :=
  Finset.univ.filter fun x => (∀ v, v ∉ A → x v = 0) ∧ ∀ v, flux x v = 0

/-- The matrix entry at two configurations of an operator on a set. -/
noncomputable def entry (A : Finset (Fin 2 → ZMod L))
    (M : Matrix (A → Fin 4) (A → Fin 4) ℂ) (y z : (Fin 2 → ZMod L) → Fin 4) : ℂ :=
  if ∀ i, i ∉ A → y i = z i then M (fun i => y i) (fun i => z i) else 0

/-- An entry only depends on the bits in the set and on the flipped edges. -/
theorem entry_congr {A : Finset (Fin 2 → ZMod L)} {M : Matrix (A → Fin 4) (A → Fin 4) ℂ}
    {y z y' z' : (Fin 2 → ZMod L) → Fin 4} (hy : ∀ i ∈ A, y i = y' i) (hz : ∀ i ∈ A, z i = z' i)
    (h : (∀ i, i ∉ A → y i = z i) ↔ ∀ i, i ∉ A → y' i = z' i) :
    entry A M y z = entry A M y' z' := by
  rw [entry, entry, if_congr h ?_ rfl]
  congr 1
  · exact funext fun i => hy i i.2
  · exact funext fun i => hz i i.2

/-- Against a flux-free invariant vector, a row of an operator on a square sees one sum over the
flux-free fields on the square. -/
theorem sum_entry_mul {u : Fin 2 → ZMod L} {ℓ : ℕ} (hℓ : ℓ < L)
    (M : Matrix (torusCube u ℓ → Fin 4) (torusCube u ℓ → Fin 4) ℂ)
    {F : ((Fin 2 → ZMod L) → Fin 4) → ℂ}
    (hF : ∀ y, F y ≠ 0 → ∀ v, flux (edges y) v = 0) (hinv : ∀ g y, F (shift (grad g) y) = F y)
    {y y₀ : (Fin 2 → ZMod L) → Fin 4} (hy : ∀ i, i ∉ torusCube u ℓ → y i = y₀ i)
    (h₀ : ∀ v, flux (edges y₀) v = 0) :
    ∑ z, entry _ M y z * F z =
      F y₀ * ∑ x ∈ cycles (torusCube u ℓ), entry _ M y (shift x y₀) := by
  classical
  have hFx : ∀ x ∈ cycles (torusCube u ℓ), F (shift x y₀) = F y₀ := fun x hx => by
    simp only [cycles, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨g, -, rfl⟩ := exists_grad_eq_of_flux_eq_zero hℓ hx.1 hx.2
    exact hinv g y₀
  have e : ∑ x ∈ cycles (torusCube u ℓ), F y₀ * entry _ M y (shift x y₀) =
      ∑ z ∈ (cycles (torusCube u ℓ)).image (fun x => shift x y₀), entry _ M y z * F z := by
    rw [Finset.sum_image fun x _ x' _ e => by simpa [edges_shift] using congrArg edges e]
    exact Finset.sum_congr rfl fun x hx => by rw [hFx x hx, mul_comm]
  rw [Finset.mul_sum, e]
  refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have hag : ∀ i, i ∉ torusCube u ℓ → y i = z i := by
    by_contra hn
    exact h1 (if_neg hn)
  refine hz (Finset.mem_image.2 ⟨edges y₀ + edges z, ?_, (eq_shift_add y₀ z).symm⟩)
  simp only [cycles, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun v hv => ?_, fun v => by rw [flux_add, h₀, hF z h2, add_zero]⟩
  have e : y₀ v = z v := (hy v hv).symm.trans (hag v hv)
  exact funext fun i => by simp [edges, e, CharTwo.add_self_eq_zero]

/-- The vectors of the ground space are flux-free and invariant under coboundaries. -/
theorem mem_groundSpace {ψ : EuclideanSpace ℂ ((Fin 2 → ZMod L) → Fin 4)}
    (hψ : ψ ∈ localGroundSpace (torusBall · 1) term Finset.univ) :
    (∀ y, ψ.ofLp y ≠ 0 → ∀ v, flux (edges y) v = 0) ∧
      ∀ g y, ψ.ofLp (shift (grad g) y) = ψ.ofLp y := by
  rw [mem_localGroundSpace_iff] at hψ
  exact ⟨fun y hy v => by_contra fun h => hy ((hψ v (Finset.subset_univ _) y).1 h),
    fun g => apply_shift_grad _ Finset.univ
      (fun v _ y => (hψ v (Finset.subset_univ _) y).2) g (fun v hv => absurd (mem_univ v) hv)⟩

/-- Error correction on every square smaller than the torus. -/
theorem isTQO1 (u : Fin 2 → ZMod L) {ℓ : ℕ} (h0 : 1 ≤ ℓ) (hℓ : ℓ < L) :
    IsTQO1 (localGroundSpace (torusBall · 1) term Finset.univ) (torusCube u ℓ) := by
  classical
  intro M
  let K : ((Fin 2 → ZMod L) → Fin 4) → ℂ := fun y =>
    ∑ x ∈ cycles (torusCube u ℓ), entry _ M y (shift x y)
  let y₀ : (Fin 2 → ZMod L) → Fin 4 := fun _ => bits.symm 0
  let S := ∑ g : (Fin 2 → ZMod L) → ZMod 2, K (shift (grad g) y₀)
  refine ⟨S / Fintype.card ((Fin 2 → ZMod L) → ZMod 2), fun ψ hψ φ hφ => ?_⟩
  obtain ⟨hψ1, hψ2⟩ := mem_groundSpace hψ
  obtain ⟨hφ1, hφ2⟩ := mem_groundSpace hφ
  let f : ((Fin 2 → ZMod L) → Fin 4) → ℂ := fun y => φ.ofLp y * star (ψ.ofLp y)
  have e1 : inner ℂ ψ φ = ∑ y, f y := by simp [PiLp.inner_apply, f]
  have e2 : inner ℂ ψ (localOpOn (torusCube u ℓ) M φ) = ∑ y, f y * K y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, localOpOn_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : ψ.ofLp y = 0
    · simp [f, hy]
    · change (∑ z, entry _ M y z * φ.ofLp z) * _ = _
      rw [sum_entry_mul hℓ M hφ1 hφ2 (fun _ _ => rfl) (hψ1 y hy)]
      simp only [f, K, starRingEnd_apply]
      ring
  have hf : ∀ g y, f (shift (grad g) y) = f y := fun g y => by
    simp only [f, hψ2, hφ2]
  have hKy : ∀ y, (∀ v, flux (edges y) v = 0) →
      ∑ g, K (shift (grad g) y) = S := fun y hy => by
    obtain ⟨g₀, hg₀⟩ := exists_grad_eq h0 hℓ fun v (_ : v ∈ torusCube u ℓ) => hy v
    refine Fintype.sum_equiv (Equiv.addRight g₀) _ _ fun g => ?_
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [cycles, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have key : ∀ i ∈ torusCube u ℓ, ∀ x : EdgeField L,
        shift x (shift (grad g) y) i = shift x (shift (grad (g + g₀)) y₀) i := fun i hi x => by
      refine bits.injective ?_
      change edges (shift x (shift (grad g) y)) i = edges (shift x (shift (grad (g + g₀)) y₀)) i
      simp only [edges_shift, grad_add, Pi.add_apply, hg₀ i hi]
      simp [edges, y₀, add_comm]
    refine entry_congr (fun i hi => ?_) (fun i hi => key i hi x) ?_
    · simpa [shift_shift] using key i hi 0
    · refine iff_of_true (fun i hi => ?_) fun i hi => ?_ <;>
        simp [shift, hx.1 i hi, edges]
  have hN : (Fintype.card ((Fin 2 → ZMod L) → ZMod 2) : ℂ) ≠ 0 := by simp
  rw [e1, e2, div_mul_eq_mul_div, eq_div_iff hN, mul_comm]
  calc (Fintype.card ((Fin 2 → ZMod L) → ZMod 2) : ℂ) * ∑ y, f y * K y
      = ∑ _g : (Fin 2 → ZMod L) → ZMod 2, ∑ y, f y * K y := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ g, ∑ y, f y * K (shift (grad g) y) := Finset.sum_congr rfl fun g _ =>
        (Fintype.sum_equiv (Function.Involutive.toPerm _ (shift_shift_self (grad g))) _ _
          fun y => by
            change _ = f (shift (grad g) y) * K (shift (grad g) y)
            rw [hf g y]).symm
    _ = ∑ y, S * f y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum]
        by_cases hy : ψ.ofLp y = 0
        · simp [f, hy]
        · rw [hKy y (hψ1 y hy), mul_comm]
    _ = S * ∑ y, f y := (Finset.mul_sum _ _ _).symm

open Classical in
/-- The ground state of no winding: the configurations that are coboundaries. -/
noncomputable def sector (w : EdgeField L) : EuclideanSpace ℂ ((Fin 2 → ZMod L) → Fin 4) :=
  WithLp.toLp 2 fun y => if ∃ g, edges y = w + grad g then 1 else 0

/-- A flux-free field gives a ground state, in every local ground space. -/
theorem sector_mem {w : EdgeField L} (hw : ∀ v, flux w v = 0) (S : Finset (Fin 2 → ZMod L)) :
    sector w ∈ localGroundSpace (torusBall · 1) term S := by
  rw [mem_localGroundSpace_iff]
  intro v _ y
  refine ⟨fun hb => ?_, ?_⟩
  · simp only [sector]
    rw [if_neg]
    rintro ⟨g, hg⟩
    exact hb (by rw [hg, flux_add, hw, flux_grad, add_zero])
  · simp only [sector]
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨g, hg⟩
    · refine ⟨g + Pi.single v 1, ?_⟩
      rw [flipAt, edges_shift] at hg
      rw [grad_add, ← add_assoc, ← hg, add_assoc, add_self, add_zero]
    · exact ⟨g + Pi.single v 1, by rw [flipAt, edges_shift, hg, grad_add, add_assoc]⟩

/-- Consistency of the ground spaces on every square smaller than the torus. -/
theorem isTQO2 (u : Fin 2 → ZMod L) {ℓ : ℕ} (h0 : 1 ≤ ℓ) (hℓ : ℓ < L) :
    IsTQO2 (localGroundSpace (torusBall · 1) term Finset.univ)
      (localGroundSpace (torusBall · 1) term ((torusCube u ℓ).biUnion (torusBall · 1)))
      (torusCube u ℓ) := by
  classical
  intro M
  constructor
  · intro h ψ hψ
    rw [mem_localGroundSpace_iff] at hψ
    have hA : ∀ v ∈ torusCube u ℓ, torusBall v 1 ⊆ (torusCube u ℓ).biUnion (torusBall · 1) :=
      fun v hv => Finset.subset_biUnion_of_mem (torusBall · 1) hv
    have h0' : ∀ y, ∑ z, entry _ M y z * (sector (0 : EdgeField L)).ofLp z = 0 := fun y => by
      have := congrArg (fun v => v.ofLp y)
        (h _ (sector_mem (w := 0) (fun v => by simp [flux]) Finset.univ))
      simp only [localOpOn_apply, PiLp.zero_apply] at this
      exact this
    refine PiLp.ext fun y => ?_
    rw [localOpOn_apply, PiLp.zero_apply]
    change ∑ z, entry _ M y z * ψ.ofLp z = 0
    have hx : ∀ x ∈ cycles (torusCube u ℓ), ∀ z, ψ.ofLp (shift x z) = ψ.ofLp z := fun x hx z => by
      simp only [cycles, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨g, hg, rfl⟩ := exists_grad_eq_of_flux_eq_zero hℓ hx.1 hx.2
      exact apply_shift_grad _ (torusCube u ℓ) (fun v hv z => (hψ v (hA v hv) z).2) g hg z
    have hzero : ∀ z, ψ.ofLp z ≠ 0 →
        ∑ x ∈ cycles (torusCube u ℓ), entry _ M y (shift x z) = 0 := fun z hz => by
      by_cases hag : ∀ i, i ∉ torusCube u ℓ → y i = z i
      · obtain ⟨g, hg⟩ := exists_grad_eq h0 hℓ (x := edges z) fun v hv =>
          by_contra fun hb => hz ((hψ v (hA v hv) z).1 hb)
        set d := grad g + edges z with hd
        have hd0 : ∀ i ∈ torusCube u ℓ, d i = 0 := fun i hi => by
          funext k
          simp [hd, hg i hi, CharTwo.add_self_eq_zero]
        have hz' : edges (shift d z) = grad g := by
          rw [edges_shift, hd, add_comm (grad g), ← add_assoc, add_self, zero_add]
        have hs := sum_entry_mul hℓ M (F := (sector (0 : EdgeField L)).ofLp)
          (y := shift d y) (y₀ := shift d z)
          (fun w hw v => by
            simp only [sector, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hw
            obtain ⟨g', hg'⟩ := hw
            rw [hg', zero_add, flux_grad])
          (fun g' w => by
            simp only [sector]
            refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨k, hk⟩
            · exact ⟨k + g', by
                rw [edges_shift] at hk
                rw [grad_add, ← add_assoc, ← hk, add_assoc, add_self, add_zero]⟩
            · exact ⟨k + g', by rw [edges_shift, hk, grad_add, add_assoc]⟩)
          (fun i hi => by simp [shift, edges, hag i hi])
          (fun v => by rw [hz', flux_grad])
        rw [h0', show (sector (0 : EdgeField L)).ofLp (shift d z) = 1 from
          if_pos ⟨g, by rw [hz', zero_add]⟩, one_mul] at hs
        rw [hs]
        refine Finset.sum_congr rfl fun x _ => entry_congr (fun i hi => ?_) (fun i hi => ?_) ?_
        · simp [shift, edges, hd0 i hi]
        · simp [shift, edges, hd0 i hi]
        · refine forall₂_congr fun i _ => ?_
          simp [shift, edges, ← Equiv.eq_symm_apply, add_right_comm]
      · refine Finset.sum_eq_zero fun x hx => if_neg fun h => hag fun i hi => ?_
        simp only [cycles, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simpa [shift, edges, hx.1 i hi] using h i hi
    have hN : ((cycles (torusCube u ℓ)).card : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.2 <| Finset.card_ne_zero.2 ⟨0, Finset.mem_filter.2
        ⟨Finset.mem_univ _, fun _ _ => rfl, fun _ => by simp [flux]⟩⟩
    refine (mul_eq_zero.1 ?_).resolve_left hN
    calc ((cycles (torusCube u ℓ)).card : ℂ) * ∑ z, entry _ M y z * ψ.ofLp z
        = ∑ _x ∈ cycles (torusCube u ℓ), ∑ z, entry _ M y z * ψ.ofLp z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ cycles (torusCube u ℓ), ∑ z, entry _ M y (shift x z) * ψ.ofLp z :=
          Finset.sum_congr rfl fun x hxm =>
            (Fintype.sum_equiv (Function.Involutive.toPerm _ (shift_shift_self x)) _ _
              fun z => by
              change _ = entry _ M y (shift x z) * ψ.ofLp (shift x z)
              rw [hx x hxm z]).symm
      _ = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [← Finset.sum_mul]
          by_cases hz : ψ.ofLp z = 0
          · rw [hz, mul_zero]
          · rw [hzero z hz, zero_mul]
  · intro h ψ hψ
    refine h ψ ?_
    rw [mem_localGroundSpace_iff] at hψ ⊢
    exact fun v _ => hψ v (Finset.subset_univ _)

/-- A row of edges around the torus. -/
def winding (L : ℕ) : EdgeField L := fun v i => if v 0 = 0 ∧ i = 0 then 1 else 0

omit [NeZero L] in
/-- The winding row has no flux. -/
theorem flux_winding (v : Fin 2 → ZMod L) : flux (winding L) v = 0 := by
  simp [flux, winding, step, CharTwo.add_self_eq_zero]

/-- The winding row is no coboundary. -/
theorem not_exists_winding_eq_grad : ¬ ∃ g, winding L = grad g := by
  rintro ⟨g, hg⟩
  let p : ZMod L → Fin 2 → ZMod L := fun k => ![k, 0]
  have key : ∀ k, (if k = 0 then (1 : ZMod 2) else 0) = g (p k) + g (p (k + 1)) := fun k => by
    have := congrFun (congrFun hg (p k)) 0
    have e : p k + step 0 = p (k + 1) := funext fun i => by fin_cases i <;> simp [p, step]
    simpa [winding, grad, p, e] using this
  have h1 := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod L))) rfl fun k _ => key k
  rw [Finset.sum_ite_eq' _ (0 : ZMod L), if_pos (Finset.mem_univ _), Finset.sum_add_distrib,
    show ∑ k, g (p (k + 1)) = ∑ k, g (p k) from
      Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) fun k => g (p k),
    CharTwo.add_self_eq_zero] at h1
  exact one_ne_zero h1

/-- The ground space has at least two dimensions. -/
theorem two_le_finrank :
    2 ≤ Module.finrank ℂ (localGroundSpace (torusBall (D := 2) (L := L) · 1) term Finset.univ) := by
  classical
  have y0 : ∀ w : EdgeField L, edges (fun v => bits.symm (w v)) = w := fun w =>
    funext fun v => bits.apply_symm_apply _
  have val : ∀ w w' : EdgeField L, (sector w).ofLp (fun v => bits.symm (w' v)) =
      if ∃ g, w' = w + grad g then 1 else 0 := fun w w' => by simp only [sector, y0]
  have hn : ¬ ∃ g, winding L = 0 + grad g := fun ⟨g, hg⟩ =>
    not_exists_winding_eq_grad ⟨g, by rw [hg, zero_add]⟩
  have hn' : ¬ ∃ g, (0 : EdgeField L) = winding L + grad g := fun ⟨g, hg⟩ =>
    not_exists_winding_eq_grad ⟨g, by rw [← add_zero (winding L), ← add_self (grad g),
      ← add_assoc, ← hg, zero_add]⟩
  have hz : grad (0 : (Fin 2 → ZMod L) → ZMod 2) = 0 :=
    funext fun _ => funext fun _ => add_zero _
  have hli : LinearIndependent ℂ ![sector (0 : EdgeField L), sector (winding L)] := by
    refine LinearIndependent.pair_iff.mpr fun s t hst => ⟨?_, ?_⟩
    · have := congrArg (fun v => v.ofLp fun v => bits.symm ((0 : EdgeField L) v)) hst
      simp only [PiLp.add_apply, PiLp.smul_apply, val, PiLp.zero_apply] at this
      rwa [if_pos ⟨0, by rw [hz, add_zero]⟩, if_neg hn', smul_zero, add_zero, smul_eq_mul,
        mul_one] at this
    · have := congrArg (fun v => v.ofLp fun v => bits.symm (winding L v)) hst
      simp only [PiLp.add_apply, PiLp.smul_apply, val, PiLp.zero_apply] at this
      rwa [if_neg hn, if_pos ⟨0, by rw [hz, add_zero]⟩, smul_zero, zero_add, smul_eq_mul,
        mul_one] at this
  have hspan : Submodule.span ℂ (Set.range ![sector (0 : EdgeField L), sector (winding L)]) ≤
      localGroundSpace (torusBall · 1) term Finset.univ := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    exacts [sector_mem (fun v => by simp [flux]) _, sector_mem flux_winding _]
  simpa [finrank_span_eq_card hli] using Submodule.finrank_mono hspan

end ToricCode

end LatticeDynamics
