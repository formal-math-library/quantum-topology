/-
Chains on a killing set of edges bound, in the surface and in its covers.
-/
import Canon.Lemmas.LatticeConjectures.Surface.Kills
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi

/-!
# Filling a graph on which every flat connection has potentials

A flat function `τ` from the darts of a combinatorial map to the permutations of a finite set `Q`
gives a covering surface with sheets `Q`: the lifted dart `(d, q)` starts in the sheet `q` at the
vertex of `d`, and its other end is `(flip d, (τ d)⁻¹ q)`. Let `K` be a killing set of darts:
its closed paths are null-homotopic, so every flat connection has potentials on it. Then
every chain modulo 2 on the lifts of `K` that is even at each lifted vertex is the coboundary of
a function on the lifted faces: it bounds.

The proof is by linear duality: a cocycle on the edges of the cover is a flat connection with
values in the permutations of `Q × ZMod 2`, so it is exact on the lifts of `K`.

## Main results

* `LatticeConjectures.Surface.exists_potential_of_forall_cocycle`: linear duality for boundaries.
* `LatticeConjectures.Surface.exists_cover_fill`: even chains on the lifts of `K` bound in the
  cover.
* `LatticeConjectures.Surface.exists_fill_of_potential`, `LatticeConjectures.Surface.exists_fill`:
  even chains on `K` bound.
-/

open CombinatorialMapB

namespace LatticeConjectures.Surface

/-- A sum along `n` steps of an orbit that closes up after `n` steps vanishes, if the sum along
the least period vanishes. -/
theorem sum_range_iterate_eq_zero {X A : Type*} [AddCommMonoid A] (f : X → X) (g : X → A)
    (x : X) (n : ℕ) (hn : f^[n] x = x)
    (h : ∑ k ∈ Finset.range (Function.minimalPeriod f x), g (f^[k] x) = 0) :
    ∑ k ∈ Finset.range n, g (f^[k] x) = 0 := by
  obtain ⟨q, rfl⟩ := Function.IsPeriodicPt.minimalPeriod_dvd (f := f) hn
  clear hn
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
    rw [add_comm, Function.iterate_add_apply,
      ((Function.isPeriodicPt_minimalPeriod f x).mul_const q).eq]

/-- Duality for a finite set with a permutation `Φ` (whose cycles are the faces) and an
involution `J` (whose pairs are the edges): if every symmetric function `ξ` with zero sum along
each cycle of `Φ` is orthogonal to `y`, then `y + y ∘ J` is the coboundary of a function on the
cycles. -/
theorem exists_potential_of_forall_cocycle {X : Type*} [Fintype X] (Φ J : Equiv.Perm X)
    (hJ : ∀ x, J (J x) = x) (y : X → ZMod 2)
    (h : ∀ ξ : X → ZMod 2, (∀ x, ξ (J x) = ξ x) →
      (∀ x n, Φ^[n] x = x → ∑ k ∈ Finset.range n, ξ (Φ^[k] x) = 0) → ∑ x, ξ x * y x = 0) :
    ∃ z : X → ZMod 2, (∀ x, z (Φ x) = z x) ∧ ∀ x, z x + z (J x) = y x + y (J x) := by
  classical
  let S : Submodule (ZMod 2) (X → ZMod 2) :=
    { carrier := {z | ∀ x, z (Φ x) = z x}
      add_mem' := fun ha hb x => by simp [ha x, hb x]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c _ ha x => by simp [ha x] }
  let δ : (X → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) :=
    LinearMap.id + LinearMap.funLeft (ZMod 2) (ZMod 2) J
  by_contra hne
  have ht : δ y ∉ S.map δ := by
    rintro ⟨z, hz, hzt⟩
    exact hne ⟨z, hz, fun x => congrFun hzt x⟩
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem (p := S.map δ) ht
  let a : X → ZMod 2 := fun x => f (Pi.single x 1)
  have hfz : ∀ z : X → ZMod 2, f z = ∑ x, a x * z x := fun z => by
    conv_lhs => rw [pi_eq_sum_univ' z]
    simp [a, mul_comm]
  let ξ : X → ZMod 2 := fun x => a x + a (J x)
  have hfδ : ∀ z : X → ZMod 2, f (δ z) = ∑ x, ξ x * z x := by
    intro z
    simp only [hfz, δ, LinearMap.add_apply, LinearMap.id_apply, Pi.add_apply,
      LinearMap.funLeft_apply, mul_add, ξ, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [← Equiv.sum_comp J]
    simp [hJ]
  have hξ : ∀ z : X → ZMod 2, (∀ x, z (Φ x) = z x) → ∑ x, ξ x * z x = 0 := fun z hz => by
    rw [← hfδ]
    exact hle ⟨z, hz, rfl⟩
  refine hf ?_
  rw [hfδ]
  refine h ξ (fun x => by simp [ξ, hJ, add_comm]) fun x n hn => ?_
  refine sum_range_iterate_eq_zero Φ ξ x n hn ?_
  let O : Finset X := (Finset.range (Function.minimalPeriod Φ x)).image fun k => Φ^[k] x
  have hO : ∀ w, w ∈ O ↔ Φ.SameCycle x w := by
    intro w
    simp only [O, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, -, rfl⟩
      exact ⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
    · intro hw
      obtain ⟨k, rfl⟩ := hw.exists_nat_pow_eq
      refine ⟨k % Function.minimalPeriod Φ x, Nat.mod_lt _
        (Function.minimalPeriod_pos_of_mem_periodicPts (Φ.injective.mem_periodicPts x)), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]
  have hind := hξ (fun w => if w ∈ O then 1 else 0) fun w => by
    simp only [hO, Equiv.Perm.sameCycle_apply_right]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] at hind
  rwa [Finset.sum_image fun i hi j hj hij => Function.iterate_injOn_Iio_minimalPeriod
    (by simpa using hi) (by simpa using hj) hij] at hind

/-- A fixed-point-free involution of a set has a function to `ZMod 2` that changes at every
step. -/
theorem exists_zmod_two_alternating {X : Type*} (σ : Equiv.Perm X) (h2 : ∀ x, σ (σ x) = x)
    (hne : ∀ x, σ x ≠ x) : ∃ g : X → ZMod 2, ∀ x, g (σ x) = g x + 1 := by
  classical
  let r : Setoid X :=
    { r := fun x w => w = x ∨ w = σ x
      iseqv := ⟨fun _ => Or.inl rfl,
        fun h => by rcases h with rfl | rfl <;> simp [h2],
        fun h h' => by rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [h2]⟩ }
  refine ⟨fun x => if (Quotient.mk r x).out = x then 0 else 1, fun x => ?_⟩
  have hq : Quotient.mk r (σ x) = Quotient.mk r x := Quotient.sound (Or.inr (h2 x).symm)
  have hout : r.r (Quotient.mk r x).out x := Quotient.mk_out x
  rcases hout with h | h
  · simp [hq, ← h, (hne x).symm]
  · have hout' : (Quotient.mk r x).out = σ x := by rw [h, h2, ← h]
    simp [hq, hout', hne x, show (1 : ZMod 2) + 1 = 0 from rfl]

variable {D V E F : Type*} [Fintype D] {M : CombinatorialMapB D V E F} {Q : Type*}

/-- The face steps in the cover with gluings `τ`, read from the iterates of the face step and
the products of `τ` along them. -/
theorem iterate_cover_faceStep (τ : D → Equiv.Perm Q) (Φ : D × Q → D × Q)
    (hΦ : ∀ x, Φ x = ((M.rot⁻¹ * M.flip) x.1, (τ x.1).symm x.2)) :
    ∀ (n : ℕ) (d : D) (q : Q), Φ^[n] (d, q) = (((M.rot⁻¹ * M.flip) ^ n) d,
      (((List.range n).map fun k => τ (((M.rot⁻¹ * M.flip) ^ k) d)).prod)⁻¹ q)
  | 0, d, q => by simp
  | n + 1, d, q => by
    rw [Function.iterate_succ_apply', iterate_cover_faceStep τ Φ hΦ n, hΦ, List.range_succ,
      List.map_append, List.prod_append, pow_succ']
    simp [Equiv.Perm.mul_apply]

/-- The product of the permutations of `Q × A` that add `ξ` along a path in the cover adds the sum
of `ξ` along that path. -/
theorem prod_map_range_apply {A : Type*} [AddCommGroup A] (τ : ℕ → Equiv.Perm Q)
    (c : ℕ → Equiv.Perm (Q × A)) (ξ : ℕ → Q → A)
    (hc : ∀ k q a, c k (q, a) = (τ k q, a + ξ k (τ k q))) :
    ∀ (n : ℕ) (q : Q) (a : A),
      ((List.range n).map c).prod (((List.range n).map τ).prod⁻¹ q, a) =
        (q, a + ∑ k ∈ Finset.range n, ξ k (((List.range k).map τ).prod⁻¹ q))
  | 0, q, a => by simp
  | n + 1, q, a => by
    have ih := prod_map_range_apply τ c ξ hc n
    simp only [Equiv.Perm.coe_inv] at ih
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, Equiv.Perm.mul_apply, hc,
      Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    rw [ih, Finset.sum_range_succ, add_assoc, add_comm (ξ n _) _]

/-- A cocycle on the cover with gluings `τ` gives a flat connection with values in the
permutations of `Q × ZMod 2`. -/
theorem exists_isFlat_of_cocycle {τ : D → Equiv.Perm Q} (hτ : M.IsFlat τ) (ξ : D × Q → ZMod 2)
    (hsym : ∀ d q, ξ (M.flip d, (τ d).symm q) = ξ (d, q))
    (hface : ∀ d q n, ((M.rot⁻¹ * M.flip) ^ n) d = d →
      ∑ k ∈ Finset.range n, ξ (((M.rot⁻¹ * M.flip) ^ k) d,
        (((List.range k).map fun j => τ (((M.rot⁻¹ * M.flip) ^ j) d)).prod)⁻¹ q) = 0) :
    ∃ c : D → Equiv.Perm (Q × ZMod 2), M.IsFlat c ∧
      ∀ d q a, c d (q, a) = (τ d q, a + ξ (d, τ d q)) := by
  let c : D → Equiv.Perm (Q × ZMod 2) := fun d =>
    { toFun := fun x => (τ d x.1, x.2 + ξ (d, τ d x.1))
      invFun := fun x => ((τ d).symm x.1, x.2 - ξ (d, x.1))
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hc : ∀ d q a, c d (q, a) = (τ d q, a + ξ (d, τ d q)) := fun _ _ _ => rfl
  refine ⟨c, ⟨fun d => ?_, fun d n hn => ?_⟩, hc⟩
  · refine eq_inv_of_mul_eq_one_right (Equiv.ext fun ⟨q, a⟩ => ?_)
    have hq : τ (M.flip d) q = (τ d).symm q := by rw [hτ.1 d]; rfl
    rw [Equiv.Perm.mul_apply, hc, hc, hq, Equiv.apply_symm_apply, hsym, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
    rfl
  · refine Equiv.ext fun ⟨q, a⟩ => ?_
    have := prod_map_range_apply (fun k => τ (((M.rot⁻¹ * M.flip) ^ k) d))
      (fun k => c (((M.rot⁻¹ * M.flip) ^ k) d))
      (fun k q => ξ (((M.rot⁻¹ * M.flip) ^ k) d, q)) (fun _ _ _ => hc _ _ _) n q a
    rw [hτ.2 d n hn, inv_one, Equiv.Perm.one_apply, hface d q n hn, add_zero] at this
    rw [this, Equiv.Perm.one_apply]

variable {K : Set D}

/-- The cocycle `ξ` of a flat connection on `Q × ZMod 2` over the gluings `τ` is, on the lifts of
a killing set, the change of a function on the lifted vertices. -/
theorem exists_cover_potential (hKflip : ∀ d ∈ K, M.flip d ∈ K) (hK : Kills M K)
    {τ : D → Equiv.Perm Q} {c : D → Equiv.Perm (Q × ZMod 2)} (hflat : M.IsFlat c)
    {ξ : D × Q → ZMod 2} (hc : ∀ d q a, c d (q, a) = (τ d q, a + ξ (d, τ d q))) :
    ∃ U : V → Q → ZMod 2, ∀ d ∈ K, ∀ q,
      ξ (d, q) = U (M.vert d) q + U (M.vert (M.flip d)) ((τ d).symm q) := by
  classical
  obtain ⟨p, hp⟩ := hK.exists_potential hKflip hflat
  -- the deck transformation of the second coordinate, read in the labels at a vertex
  let σ : Equiv.Perm (Q × ZMod 2) := (Equiv.refl Q).prodCongr (Equiv.addRight 1)
  let σ' : V → Equiv.Perm (Q × ZMod 2) := fun v => p v * σ * (p v)⁻¹
  have halt : ∀ π : Equiv.Perm (Q × ZMod 2), ∃ g : Q × ZMod 2 → ZMod 2,
      (∀ x, π (π x) = x) → (∀ x, π x ≠ x) → ∀ x, g (π x) = g x + 1 := fun π => by
    by_cases hπ : (∀ x, π (π x) = x) ∧ ∀ x, π x ≠ x
    · obtain ⟨g, hg⟩ := exists_zmod_two_alternating π hπ.1 hπ.2
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hπ⟩
  choose g hg using halt
  have hσ2 : ∀ v x, σ' v (σ' v x) = x := fun v x => by
    have h1 : ∀ w, σ (σ w) = w := fun w => by
      simp [σ, Prod.ext_iff, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl]
    simp [σ', Equiv.Perm.mul_apply, h1]
  have hσne : ∀ v x, σ' v x ≠ x := fun v x h => by
    have h1 : σ ((p v)⁻¹ x) = (p v)⁻¹ x := (p v).injective (by simpa [σ'] using h)
    have := congrArg Prod.snd h1
    simp [σ] at this
  let U : V → Q → ZMod 2 := fun v q => g (σ' v) (p v (q, 0))
  have hU : ∀ v q a, g (σ' v) (p v (q, a)) = U v q + a := by
    intro v q a
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    · rw [add_zero]
    · rw [← hg (σ' v) (hσ2 v) (hσne v)]
      simp [σ', σ]
  have hexact : ∀ d ∈ K, ∀ q,
      ξ (d, q) = U (M.vert d) q + U (M.vert (M.flip d)) ((τ d).symm q) := by
    intro d hd q
    have hhead : p (M.vert (M.flip d)) = p (M.vert d) * c d := by
      rw [hp d hd, mul_inv_cancel_left]
    have hcσ : c d * σ * (c d)⁻¹ = σ := by
      refine mul_inv_eq_iff_eq_mul.mpr (Equiv.ext fun ⟨r, a⟩ => ?_)
      simp [σ, hc, add_right_comm]
    have hσ : σ' (M.vert (M.flip d)) = σ' (M.vert d) := by
      simp only [σ', hhead, mul_inv_rev]
      conv_rhs => rw [← hcσ]
      simp only [mul_assoc]
    have h0 : U (M.vert (M.flip d)) ((τ d).symm q) = U (M.vert d) q + ξ (d, q) := by
      rw [← hU]
      simp only [U, hσ, hhead, Equiv.Perm.mul_apply, hc, Equiv.apply_symm_apply, zero_add]
    rw [h0, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  exact ⟨U, hexact⟩

/-- Let `τ : D → Equiv.Perm Q` be flat, and let every cocycle on the cover that it gives be, on the
lifts of a set `K` of darts, the change of a function on the lifted vertices. Then a symmetric
chain `C` on the lifts of `K` that is even at every lifted vertex is the coboundary of a function
`T` that is constant along the boundary of every lifted face. -/
theorem exists_cover_fill_of_potential [Fintype Q] [DecidableEq V] {τ : D → Equiv.Perm Q}
    (hτ : M.IsFlat τ)
    (hpot : ∀ ξ : D × Q → ZMod 2, (∀ d q, ξ (M.flip d, (τ d).symm q) = ξ (d, q)) →
      (∀ d q n, ((M.rot⁻¹ * M.flip) ^ n) d = d →
        ∑ k ∈ Finset.range n, ξ (((M.rot⁻¹ * M.flip) ^ k) d,
          (((List.range k).map fun j => τ (((M.rot⁻¹ * M.flip) ^ j) d)).prod)⁻¹ q) = 0) →
      ∃ U : V → Q → ZMod 2, ∀ d ∈ K, ∀ q,
        ξ (d, q) = U (M.vert d) q + U (M.vert (M.flip d)) ((τ d).symm q))
    (C : D × Q → ZMod 2) (hsym : ∀ d q, C (M.flip d, (τ d).symm q) = C (d, q))
    (hsupp : ∀ d q, C (d, q) ≠ 0 → d ∈ K)
    (heven : ∀ v q, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), C (d, q) = 0) :
    ∃ T : D × Q → ZMod 2,
      (∀ d q, T ((M.rot⁻¹ * M.flip) d, (τ d).symm q) = T (d, q)) ∧
      ∀ d q, T (d, q) + T (M.flip d, (τ d).symm q) = C (d, q) := by
  classical
  let Φ : Equiv.Perm (D × Q) :=
    { toFun := fun x => ((M.rot⁻¹ * M.flip) x.1, (τ x.1).symm x.2)
      invFun := fun x => ((M.rot⁻¹ * M.flip).symm x.1, τ ((M.rot⁻¹ * M.flip).symm x.1) x.2)
      left_inv := fun x => by
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Prod.mk.eta]
      right_inv := fun x => by
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Prod.mk.eta] }
  have hfl : ∀ d q, (τ (M.flip d)).symm ((τ d).symm q) = q := fun d q => by
    rw [hτ.1 d]
    exact (τ d).apply_symm_apply q
  let J : Equiv.Perm (D × Q) :=
    Function.Involutive.toPerm (fun x => (M.flip x.1, (τ x.1).symm x.2))
      (fun x => Prod.ext (M.flip_flip x.1) (hfl x.1 x.2))
  have hJ : ∀ x, J (J x) = x := fun x => Prod.ext (M.flip_flip x.1) (hfl x.1 x.2)
  -- one end of each edge
  let rep : D × Q → ZMod 2 := fun x =>
    if Function.surjInv M.edge_surjective (M.edge x.1) = x.1 then C x else 0
  have hrep : ∀ x, rep x + rep (J x) = C x := by
    rintro ⟨d, q⟩
    change (if _ = d then C (d, q) else 0) +
      (if Function.surjInv _ (M.edge (M.flip d)) = M.flip d then
        C (M.flip d, (τ d).symm q) else 0) = C (d, q)
    rw [hsym, edge_flip_eq]
    rcases (M.edge_eq_iff d _).1 (Function.surjInv_eq M.edge_surjective (M.edge d)).symm with h | h
    · simp [h, (M.flip_ne d).symm]
    · simp [h, M.flip_ne d]
  suffices h : ∀ ξ : D × Q → ZMod 2, (∀ x, ξ (J x) = ξ x) →
      (∀ x n, Φ^[n] x = x → ∑ k ∈ Finset.range n, ξ (Φ^[k] x) = 0) → ∑ x, ξ x * rep x = 0 by
    obtain ⟨z, hz, hz'⟩ := exists_potential_of_forall_cocycle Φ J hJ rep h
    exact ⟨z, fun d q => hz (d, q), fun d q => (hz' (d, q)).trans (hrep (d, q))⟩
  intro ξ hξJ hξΦ
  obtain ⟨U, hexact⟩ := hpot ξ (fun d q => hξJ (d, q)) fun d q n hn => by
      have hclose : Φ^[n] (d, q) = (d, q) := by
        rw [iterate_cover_faceStep τ Φ (fun _ => rfl), hn, hτ.2 d n hn, inv_one,
          Equiv.Perm.one_apply]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hξΦ (d, q) n hclose)
      rw [iterate_cover_faceStep τ Φ (fun _ => rfl)]
  have hterm : ∀ x : D × Q,
      ξ x * rep x = U (M.vert x.1) x.2 * rep x + U (M.vert (J x).1) (J x).2 * rep x := by
    rintro ⟨d, q⟩
    by_cases hC : C (d, q) = 0
    · simp [rep, hC]
    · rw [hexact d (hsupp d q hC), add_mul]
      rfl
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib,
    ← Equiv.sum_comp J (fun x => U (M.vert (J x).1) (J x).2 * rep x), ← Finset.sum_add_distrib]
  simp only [hJ, ← mul_add, hrep]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := M.vert) (t := Finset.univ.image M.vert)
    (fun d hd => Finset.mem_image_of_mem _ hd)]
  refine Finset.sum_eq_zero fun v _ => ?_
  refine Eq.trans (Finset.sum_congr rfl fun d hd => ?_)
    ((Finset.mul_sum _ (fun d => C (d, q)) (U v q)).symm.trans (by rw [heven, mul_zero]))
  rw [(Finset.mem_filter.1 hd).2]

/-- **Fill.** Let `K` be a killing set of darts. In the cover given by a flat
`τ : D → Equiv.Perm Q`, a symmetric chain `C` on the lifts of `K` that is even at every lifted
vertex is the coboundary of a function `T` that is constant along the boundary of every lifted
face. -/
theorem exists_cover_fill [Fintype Q] [DecidableEq V]
    (hKflip : ∀ d ∈ K, M.flip d ∈ K) (hK : Kills M K)
    {τ : D → Equiv.Perm Q} (hτ : M.IsFlat τ) (C : D × Q → ZMod 2)
    (hsym : ∀ d q, C (M.flip d, (τ d).symm q) = C (d, q))
    (hsupp : ∀ d q, C (d, q) ≠ 0 → d ∈ K)
    (heven : ∀ v q, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), C (d, q) = 0) :
    ∃ T : D × Q → ZMod 2,
      (∀ d q, T ((M.rot⁻¹ * M.flip) d, (τ d).symm q) = T (d, q)) ∧
      ∀ d q, T (d, q) + T (M.flip d, (τ d).symm q) = C (d, q) :=
  exists_cover_fill_of_potential hτ (fun ξ hξ hξΦ => by
    obtain ⟨c, hflat, hc⟩ := exists_isFlat_of_cocycle hτ ξ hξ hξΦ
    exact exists_cover_potential hKflip hK hflat hc) C hsym hsupp heven

/-- Let every flat connection with values in `ZMod 2` be, on a set `K` of darts, the coboundary of
a potential on the vertices. Then a symmetric chain modulo 2 on `K` that is even at every vertex
changes exactly where some function on the faces changes. -/
theorem exists_fill_of_potential [DecidableEq V]
    (hpot : ∀ c : D → Multiplicative (ZMod 2), M.IsFlat c → ∃ U : V → Multiplicative (ZMod 2),
      ∀ d ∈ K, c d = (U (M.vert d))⁻¹ * U (M.vert (M.flip d)))
    (C : D → ZMod 2) (hsym : ∀ d, C (M.flip d) = C d) (hsupp : ∀ d, C d ≠ 0 → d ∈ K)
    (heven : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), C d = 0) :
    ∃ T : F → ZMod 2, ∀ d, T (M.face d) + T (M.face (M.flip d)) = C d := by
  have h1 : M.IsFlat fun _ : D => (1 : Equiv.Perm Unit) :=
    ⟨fun _ => inv_one.symm, fun _ _ _ => by simp⟩
  obtain ⟨T, hT, hT'⟩ := exists_cover_fill_of_potential (K := K) h1 (fun ξ hξ hξΦ => by
      obtain ⟨U, hU⟩ := hpot (fun d => Multiplicative.ofAdd (ξ (d, ()))) ⟨fun d => by
          rw [← ofAdd_neg, ZMod.neg_eq_self_mod_two]
          exact congrArg _ (hξ d ()), fun d n hn => by
          rw [← ofAdd_zero, ← hξΦ d () n hn, ofAdd_sum]
          rfl⟩
      exact ⟨fun v _ => (U v).toAdd, fun d hd _ => by
        have := congrArg Multiplicative.toAdd (hU d hd)
        rw [toAdd_ofAdd, toAdd_mul, toAdd_inv, ZMod.neg_eq_self_mod_two] at this
        exact this⟩) (fun x => C x.1) (fun d _ => hsym d) (fun d _ => hsupp d) (fun v _ => heven v)
  have hconst : ∀ d d', M.face d = M.face d' → T (d, ()) = T (d', ()) := fun d d' h =>
    apply_eq_of_sameCycle (g := fun e => T (e, ())) (fun e => hT e ()) ((M.face_eq_iff d d').1 h)
  refine ⟨fun f => T (Function.surjInv M.face_surjective f, ()), fun d => Eq.trans ?_ (hT' d ())⟩
  dsimp only
  rw [hconst _ d (Function.surjInv_eq M.face_surjective _),
    hconst _ (M.flip d) (Function.surjInv_eq M.face_surjective _)]

/-- **Fill in the surface itself.** A symmetric chain modulo 2 on a killing set `K` that is even
at every vertex changes exactly where some function on the faces changes. -/
theorem exists_fill [DecidableEq V] (hKflip : ∀ d ∈ K, M.flip d ∈ K) (hK : Kills M K)
    (C : D → ZMod 2) (hsym : ∀ d, C (M.flip d) = C d) (hsupp : ∀ d, C d ≠ 0 → d ∈ K)
    (heven : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), C d = 0) :
    ∃ T : F → ZMod 2, ∀ d, T (M.face d) + T (M.face (M.flip d)) = C d :=
  exists_fill_of_potential (fun _ hc => hK.exists_potential hKflip hc) C hsym hsupp heven

end LatticeConjectures.Surface
