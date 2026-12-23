/-
Complexes of free abelian groups and their quotients by a lattice of translations.
-/
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.Abel

/-!
# Quotients by a lattice, one generator at a time

An operator `A` *kills* a complex modulo a submodule `N` when it carries cycles modulo `N` to
boundaries modulo `N`.  For a complex on the basis `W × ℤ^b`, on which `ℤ^b` acts by translations,
this condition is carried from the complex to its quotient, a complex on `W`, and back.

## Main definitions and results

* `HeegaardFloer.KillsModulo N D A`: the operator `A` is zero on the homology of `D` modulo `N`.
* `HeegaardFloer.truncationKernel j`: the kernel of the map that forgets the first `j` coordinates.
* `HeegaardFloer.KillsModulo.pow_of_bot`: what kills a complex, kills its quotients, up to a power.
* `HeegaardFloer.KillsModulo.exists_pow`: the converse, when the translations act trivially.
-/

open Finsupp

noncomputable section

namespace HeegaardFloer

section General

variable {M : Type*} [AddCommGroup M] {D A T : Module.End ℤ M} {N N' : Submodule ℤ M}

/-- The operator `A` is zero on the homology of `D` modulo `N`. -/
def KillsModulo (N : Submodule ℤ M) (D A : Module.End ℤ M) : Prop :=
  ∀ x, D x ∈ N → ∃ y, A x - D y ∈ N

/-- Up: `N'` is the sum of `N` and the image of `T`, and `T` is injective modulo `N`. -/
theorem KillsModulo.sq (h : KillsModulo N D A) (hD : ∀ x, D (D x) = 0) (hDT : Commute D T)
    (hDA : Commute D A) (hAT : Commute A T) (hND : ∀ x ∈ N, D x ∈ N) (hNA : ∀ x ∈ N, A x ∈ N)
    (hNT : ∀ x ∈ N, T x ∈ N) (hreg : ∀ x, T x ∈ N → x ∈ N) (hN : N ≤ N')
    (hT : ∀ x, T x ∈ N') (hN' : ∀ x ∈ N', ∃ y, x - T y ∈ N) : KillsModulo N' D (A ^ 2) := by
  have eDT (x : M) : D (T x) = T (D x) := LinearMap.congr_fun hDT x
  have eDA (x : M) : D (A x) = A (D x) := LinearMap.congr_fun hDA x
  have eAT (x : M) : A (T x) = T (A x) := LinearMap.congr_fun hAT x
  intro x hx
  obtain ⟨y, hy⟩ := hN' _ hx
  obtain ⟨w, hw⟩ := h y (hreg _ (by simpa [hD, eDT] using hND _ hy))
  obtain ⟨u, hu⟩ := h (A x - T w) (by
    have := add_mem (hNA _ hy) (hNT _ hw)
    rw [map_sub, eDA, eDT]
    rw [map_sub, map_sub, eAT] at this
    convert this using 1
    abel)
  refine ⟨u, ?_⟩
  have := add_mem (hN hu) (hT (A w))
  rw [map_sub, eAT] at this
  convert this using 1
  rw [pow_two, Module.End.mul_apply]
  abel

/-- Down: if a power of `T` kills the complex modulo `N`, then what kills it modulo `N'` kills it
modulo `N` too, up to this power. -/
theorem KillsModulo.pow (h : KillsModulo N' D A) {n : ℕ} (h' : KillsModulo N D (T ^ n))
    (hD : ∀ x, D (D x) = 0) (hDT : Commute D T) (hDA : Commute D A) (hAT : Commute A T)
    (hND : ∀ x ∈ N, D x ∈ N) (hNA : ∀ x ∈ N, A x ∈ N) (hNT : ∀ x ∈ N, T x ∈ N)
    (hreg : ∀ x, T x ∈ N → x ∈ N) (hN : N ≤ N') (hN' : ∀ x ∈ N', ∃ y, x - T y ∈ N) :
    KillsModulo N D (A ^ n) := by
  have eDT (x : M) : D (T x) = T (D x) := LinearMap.congr_fun hDT x
  have eDA (x : M) : D (A x) = A (D x) := LinearMap.congr_fun hDA x
  have eDTj (j : ℕ) (x : M) : D ((T ^ j) x) = (T ^ j) (D x) :=
    LinearMap.congr_fun (hDT.pow_right j) x
  have eATj (j : ℕ) (x : M) : A ((T ^ j) x) = (T ^ j) (A x) :=
    LinearMap.congr_fun (hAT.pow_right j) x
  have hNTj (j : ℕ) (x : M) (hx : x ∈ N) : (T ^ j) x ∈ N := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hNT _ ih
  have key (j : ℕ) : ∀ x, D x ∈ N → ∃ z y, D z ∈ N ∧ (A ^ j) x - (T ^ j) z - D y ∈ N := by
    induction j with
    | zero => exact fun x hx => ⟨x, 0, hx, by simp⟩
    | succ j ih =>
      intro x hx
      obtain ⟨z, y, hz, hy⟩ := ih x hx
      obtain ⟨w, hw⟩ := h z (hN hz)
      obtain ⟨z', hz'⟩ := hN' _ hw
      refine ⟨z', (T ^ j) w + A y, hreg _ ?_, ?_⟩
      · have := sub_mem (hNA _ hz) (hND _ hz')
        rw [map_sub, map_sub, hD, eDA, eDT] at this
        convert this using 1
        abel
      · have := add_mem (hNA _ hy) (hNTj j _ hz')
        rw [map_sub, map_sub, map_sub, map_sub, eATj, ← eDA, ← eDTj] at this
        convert this using 1
        rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, map_add]
        abel
  intro x hx
  obtain ⟨z, y, hz, hy⟩ := key n x hx
  obtain ⟨w, hw⟩ := h' z hz
  refine ⟨y + w, ?_⟩
  have := add_mem hy hw
  convert this using 1
  rw [map_add]
  abel

end General

section Lattice

variable {W : Type*} {b : ℕ}

variable (W) in
/-- The translation by the generator `i`, less the identity. -/
def difference (i : Fin b) : Module.End ℤ (W × (Fin b → ℤ) →₀ ℤ) :=
  lmapDomain ℤ ℤ (fun p => (p.1, p.2 + Pi.single i 1)) - 1

variable (W b) in
/-- The chains that vanish when the first `j` coordinates are forgotten. -/
def truncationKernel (j : ℕ) : Submodule ℤ (W × (Fin b → ℤ) →₀ ℤ) :=
  LinearMap.ker (lmapDomain ℤ ℤ fun p : W × (Fin b → ℤ) =>
    (p.1, fun i : Fin b => if (i : ℕ) < j then 0 else p.2 i))

theorem truncationKernel_zero : truncationKernel W b 0 = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
  simpa [show (fun p : W × (Fin b → ℤ) => p) = id from rfl] using hx

theorem mem_truncationKernel_last {x : W × (Fin b → ℤ) →₀ ℤ} :
    x ∈ truncationKernel W b b ↔ lmapDomain ℤ ℤ Prod.fst x = 0 := by
  have e : lmapDomain ℤ ℤ (fun p : W × (Fin b → ℤ) =>
      (p.1, fun i : Fin b => if (i : ℕ) < b then 0 else p.2 i)) =
      lmapDomain ℤ ℤ (fun w : W => (w, (0 : Fin b → ℤ))) ∘ₗ lmapDomain ℤ ℤ Prod.fst := by
    refine Finsupp.lhom_ext fun p r => ?_
    simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
    congr 2
    exact funext fun i => if_pos i.2
  rw [truncationKernel, LinearMap.mem_ker, e, LinearMap.comp_apply]
  refine ⟨fun h => mapDomain_injective (fun _ _ h => congrArg Prod.fst h)
    (h.trans mapDomain_zero.symm), fun h => by rw [h, map_zero]⟩

theorem truncationKernel_le_succ (j : ℕ) :
    truncationKernel W b j ≤ truncationKernel W b (j + 1) := by
  intro x hx
  have := congrArg (mapDomain fun p : W × (Fin b → ℤ) =>
    (p.1, fun i : Fin b => if (i : ℕ) < j + 1 then 0 else p.2 i)) (LinearMap.mem_ker.1 hx)
  rw [lmapDomain_apply, ← mapDomain_comp, mapDomain_zero] at this
  rw [truncationKernel, LinearMap.mem_ker, lmapDomain_apply, ← this]
  congr 1
  refine funext fun p => Prod.ext rfl (funext fun i => ?_)
  simp only [Function.comp_apply]
  split_ifs <;> first | rfl | omega

theorem difference_mem (i : Fin b) (x : W × (Fin b → ℤ) →₀ ℤ) :
    difference W i x ∈ truncationKernel W b (i + 1) := by
  rw [truncationKernel, LinearMap.mem_ker, difference, LinearMap.sub_apply, map_sub,
    Module.End.one_apply, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp,
    sub_eq_zero]
  congr 1
  refine funext fun p => Prod.ext rfl (funext fun k => ?_)
  simp only [Function.comp_apply, Pi.add_apply]
  split_ifs with h
  · rfl
  · rw [Pi.single_eq_of_ne (by rintro rfl; omega), add_zero]

/-- The difference is injective. -/
theorem difference_injective {i : Fin b} {x : W × (Fin b → ℤ) →₀ ℤ} (h : difference W i x = 0) :
    x = 0 := by
  have hinj : Function.Injective fun p : W × (Fin b → ℤ) => (p.1, p.2 + Pi.single i (1 : ℤ)) :=
    fun a c h => Prod.ext (congrArg Prod.fst h :)
      (add_right_cancel (congrArg Prod.snd h : a.2 + Pi.single i 1 = c.2 + Pi.single i 1))
  have h1 : ∀ (n : ℕ) (p : W × (Fin b → ℤ)), x (p.1, p.2 + Pi.single i (n : ℤ)) = x p := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      have h2 := DFunLike.congr_fun (sub_eq_zero.1 h)
        ((fun p : W × (Fin b → ℤ) => (p.1, p.2 + Pi.single i 1)) (p.1, p.2 + Pi.single i (n : ℤ)))
      rw [Module.End.one_apply, lmapDomain_apply, mapDomain_apply hinj, ih] at h2
      rw [h2, Nat.cast_succ]
      simp only [Pi.single_add, add_assoc]
  by_contra hx
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 hx
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => (p.1, p.2 + Pi.single i (n : ℤ)))
    fun m n h => ?_) (x.hasFiniteSupport.subset ?_)
  · simpa using congrFun (congrArg Prod.snd h) i
  · rintro _ ⟨n, rfl⟩
    rw [Function.mem_support, h1]
    exact hp

/-- A chain that vanishes without the first `i + 1` coordinates differs by a difference from one
that vanishes without the first `i`. -/
theorem exists_sub_difference_mem {i : Fin b} {x : W × (Fin b → ℤ) →₀ ℤ}
    (h : x ∈ truncationKernel W b (i + 1)) :
    ∃ y, x - difference W i y ∈ truncationKernel W b i := by
  let p : Module.End ℤ (W × (Fin b → ℤ) →₀ ℤ) := lmapDomain ℤ ℤ fun p : W × (Fin b → ℤ) =>
    (p.1, fun k : Fin b => if (k : ℕ) < i then 0 else p.2 k)
  let q : Module.End ℤ (W × (Fin b → ℤ) →₀ ℤ) := lmapDomain ℤ ℤ fun p : W × (Fin b → ℤ) =>
    (p.1, Function.update p.2 i 0)
  have hqp : q (p x) = 0 := by
    rw [← LinearMap.mem_ker.1 h]
    simp only [p, q, lmapDomain_apply]
    rw [← mapDomain_comp]
    congr 1
    refine funext fun p => Prod.ext rfl (funext fun k => ?_)
    simp only [Function.comp_apply, Function.update_apply]
    split_ifs <;> first | rfl | omega
  have hpp : p (x - p x) = 0 := by
    rw [map_sub, sub_eq_zero]
    simp only [p, lmapDomain_apply]
    rw [← mapDomain_comp]
    congr 1
    refine funext fun p => Prod.ext rfl (funext fun k => ?_)
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  have hr (w : W) (n : ℤ) : ∀ (g : Fin b → ℤ) (r : ℤ),
      single (w, g + Pi.single i n) r - single (w, g) r ∈ LinearMap.range (difference W i) := by
    have h1 (g : Fin b → ℤ) (r : ℤ) :
        single (w, g + Pi.single i 1) r - single (w, g) r ∈ LinearMap.range (difference W i) :=
      ⟨single (w, g) r, by
        rw [difference, LinearMap.sub_apply, lmapDomain_apply, mapDomain_single,
          Module.End.one_apply]⟩
    induction n with
    | zero => intro g r; simp
    | succ n ih =>
      intro g r
      have := add_mem (h1 (g + Pi.single i (n : ℤ)) r) (ih g r)
      rwa [sub_add_sub_cancel, add_assoc, ← Pi.single_add] at this
    | pred n ih =>
      intro g r
      have := sub_mem (ih g r) (h1 (g + Pi.single i (-(n : ℤ) - 1)) r)
      rwa [add_assoc, ← Pi.single_add, sub_add_cancel, sub_sub_sub_cancel_left, ← neg_sub,
        neg_mem_iff, ← neg_mem_iff, neg_sub] at this
  have hy (y : W × (Fin b → ℤ) →₀ ℤ) : y - q y ∈ LinearMap.range (difference W i) := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => rw [map_add, add_sub_add_comm]; exact add_mem hy hz
    | single p r =>
      have := hr p.1 (p.2 i) (Function.update p.2 i 0) r
      convert this using 2
      · congr 1
        refine Prod.ext rfl (funext fun k => ?_)
        rcases eq_or_ne k i with rfl | hk <;> simp [*]
      · rw [lmapDomain_apply, mapDomain_single]
  obtain ⟨y, hy⟩ := hy (p x)
  refine ⟨y, ?_⟩
  rw [hqp, sub_zero] at hy
  rw [hy]
  exact hpp

/-- The difference is injective modulo the chains that vanish without earlier coordinates. -/
theorem mem_of_difference_mem {i : Fin b} {x : W × (Fin b → ℤ) →₀ ℤ}
    (h : difference W i x ∈ truncationKernel W b i) : x ∈ truncationKernel W b i := by
  refine difference_injective (i := i) ?_
  rw [← LinearMap.mem_ker.1 h, difference, LinearMap.sub_apply, LinearMap.sub_apply, map_sub,
    Module.End.one_apply, Module.End.one_apply]
  congr 1
  simp only [lmapDomain_apply]
  rw [← mapDomain_comp, ← mapDomain_comp]
  congr 1
  refine funext fun p => Prod.ext rfl (funext fun k => ?_)
  simp only [Function.comp_apply, Pi.add_apply]
  split_ifs with hk
  · rw [Pi.single_eq_of_ne (by rintro rfl; omega), add_zero]
  · rfl

variable {D A : Module.End ℤ (W × (Fin b → ℤ) →₀ ℤ)}

/-- Operators that commute with the differences keep these chains. -/
theorem apply_mem_truncationKernel (hA : ∀ i, Commute A (difference W i)) {j : ℕ} (hj : j ≤ b) :
    ∀ x ∈ truncationKernel W b j, A x ∈ truncationKernel W b j := by
  induction j with
  | zero => simp [truncationKernel_zero]
  | succ j ih =>
    intro x hx
    obtain ⟨y, hy⟩ := exists_sub_difference_mem (i := ⟨j, hj⟩) hx
    have := add_mem (truncationKernel_le_succ j (ih (by omega) _ hy))
      (difference_mem (⟨j, hj⟩ : Fin b) (A y))
    rwa [map_sub, show A (difference W ⟨j, hj⟩ y) = difference W ⟨j, hj⟩ (A y) from
      LinearMap.congr_fun (hA _) y, sub_add_cancel] at this

theorem commute_difference (i k : Fin b) : Commute (difference W i) (difference W k) := by
  have h : Commute (S := Module.End ℤ (W × (Fin b → ℤ) →₀ ℤ))
      (lmapDomain ℤ ℤ fun p => (p.1, p.2 + Pi.single i 1))
      (lmapDomain ℤ ℤ fun p => (p.1, p.2 + Pi.single k 1)) := by
    refine Finsupp.lhom_ext fun p r => ?_
    simp only [Module.End.mul_apply, lmapDomain_apply, mapDomain_single, add_right_comm]
  exact (h.sub_right (Commute.one_right _)).sub_left
    ((Commute.one_left _).sub_right (Commute.one_right _))

variable (hD : ∀ x, D (D x) = 0) (hDt : ∀ i, Commute D (difference W i)) (hDA : Commute D A)
  (hAt : ∀ i, Commute A (difference W i))

include hD hDt hDA hAt

theorem KillsModulo.sq_succ {i : Fin b} (h : KillsModulo (truncationKernel W b i) D A) :
    KillsModulo (truncationKernel W b (i + 1)) D (A ^ 2) :=
  h.sq hD (hDt i) hDA (hAt i) (apply_mem_truncationKernel hDt i.2.le)
    (apply_mem_truncationKernel hAt i.2.le)
    (apply_mem_truncationKernel (commute_difference i) i.2.le)
    (fun _ => mem_of_difference_mem) (truncationKernel_le_succ i) (difference_mem i)
    fun _ => exists_sub_difference_mem

theorem KillsModulo.pow_of_succ {i : Fin b} (h : KillsModulo (truncationKernel W b (i + 1)) D A)
    {n : ℕ} (h' : KillsModulo (truncationKernel W b i) D (difference W i ^ n)) :
    KillsModulo (truncationKernel W b i) D (A ^ n) :=
  h.pow h' hD (hDt i) hDA (hAt i) (apply_mem_truncationKernel hDt i.2.le)
    (apply_mem_truncationKernel hAt i.2.le)
    (apply_mem_truncationKernel (commute_difference i) i.2.le)
    (fun _ => mem_of_difference_mem) (truncationKernel_le_succ i)
    fun _ => exists_sub_difference_mem

/-- What kills a complex kills its quotients by the lattice, up to a power. -/
theorem KillsModulo.pow_of_bot (h : KillsModulo ⊥ D A) {j : ℕ} (hj : j ≤ b) :
    KillsModulo (truncationKernel W b j) D (A ^ 2 ^ j) := by
  induction j with
  | zero => rwa [truncationKernel_zero, pow_zero, pow_one]
  | succ j ih =>
    rw [pow_succ, pow_mul]
    exact KillsModulo.sq_succ (i := ⟨j, hj⟩) hD hDt (hDA.pow_right _) (fun i => (hAt i).pow_left _)
      (ih (by omega))

/-- What kills the quotient by the lattice kills the quotient by the first generators, up to a
power, when the other generators act trivially on the homology of the complex. -/
theorem KillsModulo.exists_pow (h : KillsModulo (truncationKernel W b b) D A) {m : ℕ} (hm : m ≤ b)
    (ht : ∀ i : Fin b, m ≤ i → KillsModulo ⊥ D (difference W i)) :
    ∃ n : ℕ, KillsModulo (truncationKernel W b m) D (A ^ n) := by
  induction hm using Nat.decreasingInduction with
  | self => exact ⟨1, by rwa [pow_one]⟩
  | of_succ j hj ih =>
    obtain ⟨n, hn⟩ := ih fun i hi => ht i (by omega)
    refine ⟨n * 2 ^ j, ?_⟩
    rw [pow_mul]
    exact KillsModulo.pow_of_succ (i := ⟨j, hj⟩) hD hDt (hDA.pow_right _)
      (fun i => (hAt i).pow_left _) hn
      ((ht ⟨j, hj⟩ le_rfl).pow_of_bot hD hDt (hDt _) (commute_difference _) hj.le)

end Lattice

end HeegaardFloer

end
