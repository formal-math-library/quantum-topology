/-
Weight spaces of representations of the general linear Lie algebra.
-/
import Canon.Lemmas.LieSuper.SlTrace.Vandermonde
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Trace

/-!
# Weight spaces for `gl_n`

For a linear map `ρ` from `n × n` matrices to endomorphisms of a finite-dimensional space that
preserves commutators, the weights are written `ν + d` for a fixed `ν` and integer vectors `d`.
A matrix unit shifts weights by a root.  When the space is irreducible and has a vector of weight
`ν` killed by the units below the diagonal, the weights lie in `ν` plus the cone of the negative
roots and `ν` has multiplicity one.  The multiplicities are symmetric in the coordinates.

## Main definitions and results

* `SlTrace.weightSpace`, `SlTrace.lowerCone`
* `SlTrace.eq_zero_of_mem_lowerCone`: the cone is pointed.
* `SlTrace.finrank_weightSpace_le`: the symmetry of the multiplicities.
* `SlTrace.iSup_weightSpace_eq_top`, `SlTrace.weightSpace_zero_eq_span`
-/

noncomputable section

open Finset Module Module.End Matrix

namespace SlTrace

/-- The root `e a - e b` as an integer vector. -/
def root {n : ℕ} (a b : Fin n) : Fin n → ℤ :=
  Pi.single a 1 - Pi.single b 1

/-- The cone of the negative roots. -/
def lowerCone (n : ℕ) : AddSubmonoid (Fin n → ℤ) :=
  AddSubmonoid.closure ((fun p : Fin n × Fin n => root p.1 p.2) '' ↑(orderedPairs n))

variable {n : ℕ}

/-- A negative root is in the cone. -/
theorem root_mem_lowerCone {a b : Fin n} (h : a < b) : root a b ∈ lowerCone n :=
  AddSubmonoid.subset_closure ⟨(a, b), by simp [orderedPairs, h], rfl⟩

/-- The coordinates of a vector in the cone sum to zero. -/
theorem sum_eq_zero_of_mem_lowerCone {d : Fin n → ℤ} (hd : d ∈ lowerCone n) : ∑ i, d i = 0 := by
  induction hd using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨p, -, rfl⟩ := hx
    simp [root, sum_sub_distrib]
  | zero => simp
  | add x y _ _ hx hy => simp [sum_add_distrib, hx, hy]

/-- A strictly increasing vector pairs negatively with the nonzero vectors of the cone. -/
theorem pairing_of_mem_lowerCone {s : Fin n → ℤ} (hs : StrictMono s) {d : Fin n → ℤ}
    (hd : d ∈ lowerCone n) : ∑ i, d i * s i ≤ 0 ∧ (∑ i, d i * s i = 0 → d = 0) := by
  induction hd using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    have h := hs (mem_filter.1 (mem_coe.1 hp)).2
    have e : ∑ i, root p.1 p.2 i * s i = s p.1 - s p.2 := by
      simp [root, sub_mul, sum_sub_distrib, Pi.single_apply]
    rw [e]
    exact ⟨by omega, fun _ => by omega⟩
  | zero => simp
  | add x y _ _ hx hy =>
    have e : ∑ i, (x + y) i * s i = ∑ i, x i * s i + ∑ i, y i * s i := by
      simp [add_mul, sum_add_distrib]
    rw [e]
    exact ⟨by omega, fun h => by rw [hx.2 (by omega), hy.2 (by omega), add_zero]⟩

/-- The cone of the negative roots is pointed. -/
theorem eq_zero_of_mem_lowerCone {d : Fin n → ℤ} (hd : d ∈ lowerCone n)
    (hd' : -d ∈ lowerCone n) : d = 0 := by
  have hs : StrictMono fun i : Fin n => (i : ℤ) := fun a b h => by simpa using h
  have h1 := pairing_of_mem_lowerCone hs hd
  have h2 := (pairing_of_mem_lowerCone hs hd').1
  simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, neg_nonpos] at h2
  exact h1.2 (le_antisymm h1.1 h2)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V) (ν : Fin n → ℂ)

/-- The vectors of weight `ν + d`. -/
def weightSpace (d : Fin n → ℤ) : Submodule ℂ V :=
  ⨅ i, eigenspace (ρ (Matrix.single i i 1)) (ν i + d i)

/-- Membership in a weight space. -/
theorem mem_weightSpace {d : Fin n → ℤ} {w : V} :
    w ∈ weightSpace ρ ν d ↔ ∀ i, ρ (Matrix.single i i 1) w = (ν i + d i) • w := by
  simp [weightSpace]

/-- A diagonal matrix acts on a weight space by the weight. -/
theorem apply_diagonal_of_mem {d : Fin n → ℤ} {w : V} (hw : w ∈ weightSpace ρ ν d)
    (x : Fin n → ℂ) : ρ (Matrix.diagonal x) w = (∑ i, (ν i + d i) * x i) • w := by
  have e : Matrix.diagonal x = ∑ i, x i • Matrix.single i i (1 : ℂ) := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rcases eq_or_ne a b with rfl | h
    · simp
    · rw [Matrix.diagonal_apply_ne _ h, sum_eq_zero fun c _ => if_neg fun e =>
        h (e.1.symm.trans e.2)]
  rw [e, map_sum, LinearMap.sum_apply, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, (mem_weightSpace ρ ν).1 hw i, smul_smul, mul_comm]

variable (hρ : ∀ x y, ρ (x * y - y * x) = ρ x * ρ y - ρ y * ρ x)
include hρ

/-- The commutator of the images of two matrix units. -/
theorem apply_commutator (a b c d : Fin n) (w : V) :
    ρ (Matrix.single a b 1) (ρ (Matrix.single c d 1) w) =
      ρ (Matrix.single c d 1) (ρ (Matrix.single a b 1) w) +
        ((if b = c then ρ (Matrix.single a d 1) w else 0) -
          if d = a then ρ (Matrix.single c b 1) w else 0) := by
  have e : Matrix.single a b (1 : ℂ) * Matrix.single c d 1 -
      Matrix.single c d 1 * Matrix.single a b 1 =
        (if b = c then Matrix.single a d (1 : ℂ) else 0) -
          if d = a then Matrix.single c b (1 : ℂ) else 0 := by
    congr 1 <;> split_ifs with h
    · subst h; simp
    · simp [h]
    · subst h; simp
    · simp [h]
  have h := congrArg (fun f : Module.End ℂ V => f w)
    (hρ (Matrix.single a b 1) (Matrix.single c d 1))
  simp only [e, map_sub, apply_ite ρ, map_zero, LinearMap.sub_apply, Module.End.mul_apply] at h
  rw [eq_comm, sub_eq_iff_eq_add] at h
  rw [h, add_comm]
  congr 1
  split_ifs <;> simp

/-- A matrix unit shifts the weights by its root. -/
theorem apply_single_mem {d : Fin n → ℤ} {w : V} (hw : w ∈ weightSpace ρ ν d) (a b : Fin n) :
    ρ (Matrix.single a b 1) w ∈ weightSpace ρ ν (d + root a b) := by
  rw [mem_weightSpace] at hw ⊢
  intro i
  rw [apply_commutator ρ hρ, hw, map_smul]
  simp only [root, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  push_cast
  rcases eq_or_ne i a with rfl | ha <;> rcases eq_or_ne b i with rfl | hb <;>
    simp_all [eq_comm, add_smul] <;> abel

omit hρ in
/-- The weight spaces are independent. -/
theorem iSupIndep_weightSpace
    (hc : ∀ i j, Commute (ρ (Matrix.single i i 1)) (ρ (Matrix.single j j 1))) :
    iSupIndep (weightSpace ρ ν) := by
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i => ρ (Matrix.single i i 1))
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) φ
  refine (h.comp (f := fun d : Fin n → ℤ => fun i => ν i + (d i : ℂ)) fun d d' e => ?_).mono
    fun d => iInf_mono fun i => ?_
  · funext i
    exact_mod_cast add_left_cancel (congrFun e i)
  · exact Module.End.eigenspace_le_maxGenEigenspace

/-- Diagonal units commute. -/
theorem commute_single (i j : Fin n) :
    Commute (ρ (Matrix.single i i 1)) (ρ (Matrix.single j j 1)) := by
  refine LinearMap.ext fun w => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, apply_commutator ρ hρ]
  rcases eq_or_ne i j with rfl | h <;> simp [*, eq_comm]

variable [FiniteDimensional ℂ V]

/-- There are finitely many weights. -/
theorem finite_setOf_weightSpace_ne_bot : {d | weightSpace ρ ν d ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace ρ ν (commute_single ρ hρ))

omit [FiniteDimensional ℂ V] in
/-- Pushing a raising unit past a power of its opposite. -/
theorem apply_pow_comm {a b : Fin n} (hab : a ≠ b) {d : Fin n → ℤ} {w : V}
    (hw : w ∈ weightSpace ρ ν d) (j : ℕ) :
    ρ (Matrix.single a b 1) ((ρ (Matrix.single b a 1) ^ (j + 1)) w) =
      (ρ (Matrix.single b a 1) ^ (j + 1)) (ρ (Matrix.single a b 1) w) +
        (((j : ℂ) + 1) * (ν a + d a - (ν b + d b) - j)) •
          (ρ (Matrix.single b a 1) ^ j) w := by
  induction j generalizing d w with
  | zero =>
    rw [zero_add, pow_one, pow_zero, Module.End.one_apply, apply_commutator ρ hρ]
    simp only [Nat.cast_zero, zero_add, one_mul, sub_zero, if_true, sub_smul]
    rw [(mem_weightSpace ρ ν).1 hw a, (mem_weightSpace ρ ν).1 hw b]
  | succ j ih =>
    have hw' := apply_single_mem ρ ν hρ hw b a
    rw [pow_succ, Module.End.mul_apply, ih hw', Module.End.mul_apply]
    rw [show ρ (Matrix.single a b 1) (ρ (Matrix.single b a 1) w) =
      ρ (Matrix.single b a 1) (ρ (Matrix.single a b 1) w) +
        (ν a + d a - (ν b + d b)) • w by
      rw [apply_commutator ρ hρ, if_pos rfl, if_pos rfl, (mem_weightSpace ρ ν).1 hw a,
        (mem_weightSpace ρ ν).1 hw b, sub_smul]]
    rw [map_add, map_smul, add_assoc, ← Module.End.mul_apply (ρ (Matrix.single b a 1) ^ j),
      ← pow_succ, ← add_smul]
    congr 2
    simp [root, hab, hab.symm]
    ring

/-- **The symmetry of the multiplicities**: exchanging two coordinates of a weight does not lower
the dimension of its weight space. -/
theorem finrank_weightSpace_le {a b : Fin n} (hab : a ≠ b) (d : Fin n → ℤ) (k : ℕ)
    (hk : ν a + d a - (ν b + d b) = k) :
    finrank ℂ (weightSpace ρ ν d) ≤ finrank ℂ (weightSpace ρ ν (d + k • root b a)) := by
  have hmem : ∀ (j : ℕ) (w : V), w ∈ weightSpace ρ ν d →
      (ρ (Matrix.single b a 1) ^ j) w ∈ weightSpace ρ ν (d + j • root b a) := by
    intro j w hw
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
      exact apply_single_mem ρ ν hρ ih b a
  have key : ∀ (p : ℕ) (d : Fin n → ℤ) (k : ℕ), ν a + d a - (ν b + d b) = k →
      ∀ w ∈ weightSpace ρ ν d, (ρ (Matrix.single a b 1) ^ p) w = 0 →
        (ρ (Matrix.single b a 1) ^ k) w = 0 → w = 0 := by
    intro p
    induction p with
    | zero => intro d k _ w _ h _; simpa using h
    | succ p ih =>
      intro d k hk w hw hp hf
      have he : ρ (Matrix.single a b 1) w = 0 := by
        refine ih _ (k + 2) ?_ _ (apply_single_mem ρ ν hρ hw a b)
          (by rw [← Module.End.mul_apply, ← pow_succ]; exact hp) ?_
        · simp [root, hab, hab.symm]
          linear_combination hk
        · have h := apply_pow_comm ρ ν hρ hab hw (k + 1)
          have h0 : ∀ i : ℕ, (ρ (Matrix.single b a 1) ^ (k + i)) w = 0 := fun i => by
            rw [add_comm, pow_add, Module.End.mul_apply, hf, map_zero]
          rw [h0 2, h0 1, map_zero, smul_zero, add_zero] at h
          exact h.symm
      have hdesc : ∀ j, j ≤ k → (ρ (Matrix.single b a 1) ^ (k - j)) w = 0 := by
        intro j hj
        induction j with
        | zero => simpa using hf
        | succ j ihj =>
          have h := apply_pow_comm ρ ν hρ hab hw (k - (j + 1))
          rw [show k - (j + 1) + 1 = k - j by omega, ihj (by omega), he, map_zero, map_zero,
            zero_add, hk, eq_comm, smul_eq_zero] at h
          refine h.resolve_left (mul_ne_zero (Nat.cast_add_one_ne_zero _) (sub_ne_zero.2 ?_))
          exact_mod_cast (show k ≠ k - (j + 1) by omega)
      simpa using hdesc k le_rfl
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (ρ (Matrix.single b a 1) ^ k).restrict fun w hw => hmem k w hw)
    fun x y hxy => Subtype.ext (sub_eq_zero.1 ?_)
  have hxy' := congrArg Subtype.val hxy
  simp only [LinearMap.restrict_apply] at hxy'
  obtain ⟨p, hp⟩ : ∃ p : ℕ, weightSpace ρ ν (d + p • root a b) = ⊥ := by
    by_contra! hne
    refine Set.infinite_of_injective_forall_mem (f := fun p : ℕ => d + p • root a b)
      (fun p q e => ?_) hne (finite_setOf_weightSpace_ne_bot ρ ν hρ)
    simpa [root, Pi.single_apply, hab, hab.symm] using congrFun (add_left_cancel e) a
  refine key p d k hk _ (sub_mem x.2 y.2) ?_ (by rw [map_sub, hxy', sub_self])
  have hup : ∀ (j : ℕ) (w : V), w ∈ weightSpace ρ ν d →
      (ρ (Matrix.single a b 1) ^ j) w ∈ weightSpace ρ ν (d + j • root a b) := by
    intro j w hw
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
      exact apply_single_mem ρ ν hρ ih a b
  exact (Submodule.mem_bot ℂ).1 (hp ▸ hup p _ (sub_mem x.2 y.2))

variable (hirr : ∀ W : Submodule ℂ V, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤)
  {v : V} (hv : v ≠ 0) (hup : ∀ a b, b < a → ρ (Matrix.single a b 1) v = 0)
  (hwt : v ∈ weightSpace ρ ν 0)

omit hρ [FiniteDimensional ℂ V] in
/-- A subspace preserved by all matrix units is invariant. -/
theorem apply_mem_of_forall_single {W : Submodule ℂ V}
    (h : ∀ a b, ∀ w ∈ W, ρ (Matrix.single a b 1) w ∈ W) (x : Matrix (Fin n) (Fin n) ℂ) :
    ∀ w ∈ W, ρ x w ∈ W := fun w hw => by
  rw [Matrix.matrix_eq_sum_single x, map_sum, LinearMap.sum_apply]
  refine sum_mem fun a _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine sum_mem fun b _ => ?_
  rw [← mul_one (x a b), ← smul_eq_mul, ← Matrix.smul_single, map_smul, LinearMap.smul_apply]
  exact W.smul_mem _ (h a b w hw)

include hirr hv hup hwt

omit [FiniteDimensional ℂ V] in
/-- The highest vector and the weight spaces strictly below it span. -/
theorem span_sup_iSup_weightSpace_eq_top :
    (ℂ ∙ v) ⊔ ⨆ d ∈ {d ∈ lowerCone n | d ≠ 0}, weightSpace ρ ν d = ⊤ := by
  set U := (ℂ ∙ v) ⊔ ⨆ d ∈ {d ∈ lowerCone n | d ≠ 0}, weightSpace ρ ν d
  let T : ℕ → Submodule ℂ V := fun k => k.rec (ℂ ∙ v) fun _ P =>
    P ⊔ ⨆ p ∈ orderedPairs n, P.map (ρ (Matrix.single p.1 p.2 1))
  have hmono : Monotone T := monotone_nat_of_le_succ fun k => le_sup_left
  have hlow : ∀ k {a b : Fin n}, a < b → ∀ w ∈ T k, ρ (Matrix.single a b 1) w ∈ T (k + 1) :=
    fun k a b hab w hw => Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (a, b)
      (Submodule.mem_iSup_of_mem (by simp [orderedPairs, hab]) (Submodule.mem_map_of_mem hw)))
  have hhigh : ∀ k {a b : Fin n}, b ≤ a → ∀ w ∈ T k, ρ (Matrix.single a b 1) w ∈ T k := by
    intro k
    induction k with
    | zero =>
      intro a b hab w hw
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      rcases hab.eq_or_lt with rfl | h
      · rw [(mem_weightSpace ρ ν).1 hwt]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
      · rw [hup a b h]
        exact zero_mem _
    | succ k ih =>
      intro a b hab w hw
      suffices T (k + 1) ≤ (T (k + 1)).comap (ρ (Matrix.single a b 1)) from this hw
      refine sup_le (fun w hw => hmono k.le_succ (ih hab w hw)) (iSup₂_le fun p hp => ?_)
      rintro _ ⟨w, hw, rfl⟩
      have hp' : p.1 < p.2 := (mem_filter.1 hp).2
      have hall : ∀ c e, ρ (Matrix.single c e 1) w ∈ T (k + 1) := fun c e =>
        (lt_or_ge c e).elim (fun h => hlow k h w hw) fun h => hmono k.le_succ (ih h w hw)
      rw [Submodule.mem_comap, apply_commutator ρ hρ]
      refine add_mem (hlow k hp' _ (ih hab w hw)) (sub_mem ?_ ?_) <;> split_ifs
      exacts [hall _ _, zero_mem _, hall _ _, zero_mem _]
  have hinv : ∀ x, ∀ w ∈ ⨆ k, T k, ρ x w ∈ ⨆ k, T k :=
    apply_mem_of_forall_single ρ fun a b w hw => by
      obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 hw
      exact Submodule.mem_iSup_of_mem (k + 1) ((lt_or_ge a b).elim (fun h => hlow k h w hk)
        fun h => hmono k.le_succ (hhigh k h w hk))
  have hne : (⨆ k, T k) ≠ ⊥ := fun h => hv ((Submodule.mem_bot ℂ).1
    (h ▸ Submodule.mem_iSup_of_mem 0 (Submodule.mem_span_singleton_self v)))
  rw [eq_top_iff, ← (hirr _ hinv).resolve_left hne]
  refine iSup_le fun k => ?_
  induction k with
  | zero => exact le_sup_left
  | succ k ih =>
    refine sup_le ih (iSup₂_le fun p hp => (Submodule.map_mono ih).trans ?_)
    have hp' : p.1 < p.2 := (mem_filter.1 hp).2
    have hstep : ∀ d ∈ lowerCone n, weightSpace ρ ν d ≤
        U.comap (ρ (Matrix.single p.1 p.2 1)) := fun d hd w hw => by
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (d + root p.1 p.2)
        (Submodule.mem_iSup_of_mem ⟨add_mem hd (root_mem_lowerCone hp'), fun h => ?_⟩
          (apply_single_mem ρ ν hρ hw p.1 p.2)))
      have h1 := eq_zero_of_mem_lowerCone (root_mem_lowerCone hp')
        ((eq_neg_of_add_eq_zero_left h) ▸ hd)
      simpa [root, Pi.single_apply, hp'.ne] using congrFun h1 p.1
    rw [Submodule.map_le_iff_le_comap]
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      (iSup₂_le fun d hd => hstep d hd.1)
    exact hstep 0 (zero_mem _) hwt

omit [FiniteDimensional ℂ V] in
/-- The weight spaces over the cone span. -/
theorem iSup_weightSpace_eq_top : ⨆ d ∈ lowerCone n, weightSpace ρ ν d = ⊤ := by
  rw [eq_top_iff, ← span_sup_iSup_weightSpace_eq_top ρ ν hρ hirr hv hup hwt]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (zero_mem _) hwt)))
    (iSup₂_le fun d hd => le_iSup₂_of_le d hd.1 le_rfl)

omit [FiniteDimensional ℂ V] in
/-- The weights lie in the cone. -/
theorem mem_lowerCone_of_weightSpace_ne_bot {d : Fin n → ℤ} (hd : weightSpace ρ ν d ≠ ⊥) :
    d ∈ lowerCone n := by
  by_contra h
  refine hd ?_
  have hdisj := (iSupIndep_weightSpace ρ ν (commute_single ρ hρ)) d
  rw [← disjoint_self]
  refine hdisj.mono_right (le_top.trans ?_)
  rw [← iSup_weightSpace_eq_top ρ ν hρ hirr hv hup hwt]
  exact iSup₂_le fun e he => le_iSup₂_of_le e (fun (h' : e = d) => h (h' ▸ he)) le_rfl

omit [FiniteDimensional ℂ V] in
/-- The highest weight has multiplicity one. -/
theorem weightSpace_zero_eq_span : weightSpace ρ ν 0 = ℂ ∙ v := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 hwt)
  intro w hw
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1
    ((span_sup_iSup_weightSpace_eq_top ρ ν hρ hirr hv hup hwt).ge (Submodule.mem_top (x := w)))
  have hy0 : y ∈ weightSpace ρ ν 0 := by
    have hx0 : x ∈ weightSpace ρ ν 0 := (Submodule.span_singleton_le_iff_mem _ _).2 hwt hx
    simpa using sub_mem hw hx0
  have hy1 : y ∈ ⨆ (d : Fin n → ℤ) (_ : d ≠ 0), weightSpace ρ ν d :=
    (iSup₂_le fun d (hd : d ∈ lowerCone n ∧ d ≠ 0) =>
      le_iSup₂_of_le (f := fun d (_ : d ≠ 0) => weightSpace ρ ν d) d hd.2 le_rfl) hy
  rw [Submodule.disjoint_def.1 ((iSupIndep_weightSpace ρ ν (commute_single ρ hρ)) 0) y hy0 hy1,
    add_zero]
  exact hx

end SlTrace

end
