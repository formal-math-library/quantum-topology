import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Span

/-!
# Homology of a differential module from a certificate

For an endomorphism `d` of a module `M` and two submodules `P'`, `P` (the chains of two
consecutive degrees), the homology at `P` is the module of cycles of `d` lying in `P`
modulo those of the form `d w` with `w` in `P'`.

* `KhovanovB.subquotientEquiv`: an abstract certificate (a map `π` to a module `N`,
  representatives `ζ`, a submodule `K` of relations) identifies this homology with `N ⧸ K`.
* `KhovanovB.subquotientEquivOfMatricesCast`: the same for `M = ι → R` with `d` given by an
  integer incidence function, the two pieces spanned by explicitly listed basis elements, and
  the certificate given by integer matrices whose identities hold in the coefficient ring (so
  that coefficients of positive characteristic are allowed).
* `KhovanovB.subquotientEquivOfDegreesCast`: the graded form, for a basis with two integer
  degrees which the incidence numbers respect.
* `KhovanovB.subquotientEquivOfDegrees`: the graded form with the identities of the certificate
  holding over the integers; every hypothesis is then a closed statement about integers.
-/

namespace KhovanovB

open Submodule

section Abstract

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The homology of `d` at `P` (cycles in `P` modulo images of elements of `P'`) is `N ⧸ K`,
given a map `π : M → N`, representatives `ζ : N → M` of the classes, and the relations `K`:
`ζ` takes values in the cycles of `P`, `π` sends boundaries into `K`, `ζ` sends `K` to
boundaries, `π ∘ ζ` is the identity modulo `K` and `ζ ∘ π` is the identity on cycles modulo
boundaries. -/
noncomputable def subquotientEquiv (d : M →ₗ[R] M) (P' P : Submodule R M) (K : Submodule R N)
    (π : M →ₗ[R] N) (ζ : N →ₗ[R] M)
    (hζ : ∀ n, ζ n ∈ LinearMap.ker d ⊓ P)
    (hπ : ∀ x ∈ P', π (d x) ∈ K)
    (hζK : ∀ n ∈ K, ζ n ∈ Submodule.map d P')
    (hπζ : ∀ n, π (ζ n) - n ∈ K)
    (hsplit : ∀ x ∈ LinearMap.ker d ⊓ P, x - ζ (π x) ∈ Submodule.map d P') :
    (↥(LinearMap.ker d ⊓ P) ⧸ (Submodule.map d P').comap (LinearMap.ker d ⊓ P).subtype)
      ≃ₗ[R] N ⧸ K :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ (K.mkQ ∘ₗ π ∘ₗ (LinearMap.ker d ⊓ P).subtype) (by
      intro x hx
      obtain ⟨w, hw, hwx⟩ := hx
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hwx' : d w = (x : M) := hwx
      rw [← hwx']
      exact hπ w hw))
    (Submodule.liftQ K
      (((Submodule.map d P').comap (LinearMap.ker d ⊓ P).subtype).mkQ ∘ₗ
        ζ.codRestrict (LinearMap.ker d ⊓ P) hζ) (by
      intro n hn
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.codRestrict_apply]
      exact hζK n hn))
    (by
      apply Submodule.linearMap_qext
      ext n
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        Submodule.coe_subtype, LinearMap.codRestrict_apply, LinearMap.id_coe, id_eq]
      rw [Submodule.Quotient.eq]
      exact hπζ n)
    (by
      apply Submodule.linearMap_qext
      ext ⟨x, hx⟩
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        Submodule.coe_subtype, LinearMap.id_coe, id_eq]
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      have := hsplit x hx
      have h2 : ζ (π x) - x ∈ Submodule.map d P' := by
        have := Submodule.neg_mem _ this
        simpa using this
      simpa using h2)

/-- The homology of `d` at a piece `P` without nonzero elements is trivial. -/
theorem subsingleton_subquotient (d : M →ₗ[R] M) (P' P : Submodule R M) (h : ∀ f ∈ P, f = 0) :
    Subsingleton
      (↥(LinearMap.ker d ⊓ P) ⧸ (Submodule.map d P').comap (LinearMap.ker d ⊓ P).subtype) := by
  have : Subsingleton ↥(LinearMap.ker d ⊓ P) :=
    ⟨fun a b => Subtype.ext ((h a a.2.2).trans (h b b.2.2).symm)⟩
  exact (Submodule.mkQ_surjective _).subsingleton

/-- The homology of `d` at the piece of the functions supported on the basis elements of a given
bidegree is trivial when no basis element has this bidegree. -/
theorem subsingleton_subquotient_of_degrees {ι : Type*} (d : (ι → R) →ₗ[R] (ι → R))
    (ht qd : ι → ℤ) (i j : ℤ) (P' P : Submodule R (ι → R))
    (hP : ∀ f, f ∈ P ↔ ∀ x, f x ≠ 0 → ht x = i ∧ qd x = j)
    (h : ∀ x, ¬ (ht x = i ∧ qd x = j)) :
    Subsingleton
      (↥(LinearMap.ker d ⊓ P) ⧸ (Submodule.map d P').comap (LinearMap.ker d ⊓ P).subtype) :=
  subsingleton_subquotient d P' P fun f hf =>
    funext fun x => by_contra fun hx => h x ((hP f).1 hf x hx)

end Abstract

section Matrices

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The chain with coefficient `c s` on the listed basis element `g s`. -/
def listChain {b : ℕ} (g : Fin b → ι) : (Fin b → R) →ₗ[R] (ι → R) where
  toFun c y := ∑ s, if g s = y then c s else 0
  map_add' c c' := by
    funext y
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  map_smul' r c := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

/-- The diagonal endomorphism of `Fin k → R` with integer entries `D`. -/
def diagMap (R : Type*) [CommRing R] {k : ℕ} (D : Fin k → ℤ) : (Fin k → R) →ₗ[R] (Fin k → R) where
  toFun f a := (D a : R) * f a
  map_add' f f' := by funext a; simp [mul_add]
  map_smul' r f := by funext a; simp [mul_left_comm]

omit [Fintype ι] in
theorem listChain_apply {b : ℕ} (g : Fin b → ι) (c : Fin b → R) (y : ι) :
    listChain g c y = ∑ s, if g s = y then c s else 0 := rfl

omit [Fintype ι] in
/-- On a listed basis element the chain `listChain g c` has the listed coefficient. -/
theorem listChain_apply_self {b : ℕ} {g : Fin b → ι} (hg : Function.Injective g) (c : Fin b → R)
    (s : Fin b) : listChain g c (g s) = c s := by
  rw [listChain_apply, Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    rw [if_neg (fun h => hs' (hg h))]
  · simp

omit [Fintype ι] in
/-- Off the list the chain `listChain g c` vanishes. -/
theorem listChain_apply_of_forall_ne {b : ℕ} {g : Fin b → ι} (c : Fin b → R) {y : ι}
    (hy : ∀ s, g s ≠ y) : listChain g c y = 0 := by
  rw [listChain_apply]
  exact Finset.sum_eq_zero fun s _ => if_neg (hy s)

/-- A sum over all basis elements of a function supported on an injective list is the sum over
the list. -/
theorem sum_eq_sum_list {b : ℕ} {g : Fin b → ι} (hg : Function.Injective g) (F : ι → R)
    (hF : ∀ y, F y ≠ 0 → ∃ s, g s = y) : ∑ x, F x = ∑ s, F (g s) := by
  rw [← Finset.sum_image (s := Finset.univ) (g := g) (f := F) (fun s _ s' _ h => hg h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro y _ hy
  by_contra h
  obtain ⟨s, hs⟩ := hF y h
  exact hy (Finset.mem_image.2 ⟨s, Finset.mem_univ _, hs⟩)

/-- **Homology from integer matrices, identities in the coefficient ring.** Let `d` be the
endomorphism of `ι → R` with integer incidence numbers `inc x y` (the coefficient of `y` in
`d x`), and let `P'`, `P` be the submodules of chains supported on the basis elements satisfying
`Q'`, `Q`, which are listed without repetition as `g'`, `g`; let `g''` list the basis elements
occurring in `d (g s)`.  Write `A`, `B` for the incidence numbers between the lists. Given
integer matrices `z, p, k₁, k₂, σ, u, v, tt` and integers `D`, `e` such that, in `R`,

* `z B = 0` (the rows of `z` are cycles),
* `A pᵀ = k₁ᵀ D` and `k₂ A = D z` (the functionals `p` are defined modulo `D`, and `D z` bounds),
* `z pᵀ = 1`,
* `1 = σ A + pᵀ z + uᵀ v` and `e u = tt Bᵀ` with every `e j` a non-zero-divisor of `R`,

the homology of `d` at `P` is the cokernel of the diagonal matrix `D` on `Fin k → R`. -/
noncomputable def subquotientEquivOfMatricesCast (inc : ι → ι → ℤ)
    (d : (ι → R) →ₗ[R] (ι → R)) (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R))
    (P' P : Submodule R (ι → R)) (Q' Q : ι → Prop)
    (hP' : ∀ f, f ∈ P' ↔ ∀ x, f x ≠ 0 → Q' x) (hP : ∀ f, f ∈ P ↔ ∀ x, f x ≠ 0 → Q x)
    {a b c k t : ℕ} (g' : Fin a → ι) (g : Fin b → ι) (g'' : Fin c → ι)
    (hg' : ∀ x, Q' x ↔ ∃ r, g' r = x) (hg : ∀ x, Q x ↔ ∃ s, g s = x)
    (hgi' : Function.Injective g') (hgi : Function.Injective g)
    (A : Fin a → Fin b → ℤ) (B : Fin b → Fin c → ℤ)
    (hA : ∀ r s, inc (g' r) (g s) = A r s) (hA0 : ∀ r y, inc (g' r) y ≠ 0 → Q y)
    (hB : ∀ s m, inc (g s) (g'' m) = B s m) (hB0 : ∀ s y, inc (g s) y ≠ 0 → ∃ m, g'' m = y)
    (D : Fin k → ℤ) (z p : Fin k → Fin b → ℤ) (k₁ k₂ : Fin k → Fin a → ℤ)
    (σ : Fin b → Fin a → ℤ) (u v : Fin t → Fin b → ℤ) (e : Fin t → ℤ) (tt : Fin t → Fin c → ℤ)
    (c1 : ∀ i m, ∑ s, (z i s : R) * (B s m : R) = 0)
    (c2 : ∀ i r, ∑ s, (A r s : R) * (p i s : R) = (D i : R) * (k₁ i r : R))
    (c3 : ∀ i s, ∑ r, (k₂ i r : R) * (A r s : R) = (D i : R) * (z i s : R))
    (c4 : ∀ i i', ∑ s, (z i' s : R) * (p i s : R) = if i = i' then 1 else 0)
    (c5 : ∀ s s', (if s = s' then (1 : R) else 0) =
      ∑ r, (σ s r : R) * (A r s' : R) + ∑ i, (p i s : R) * (z i s' : R)
        + ∑ j, (u j s : R) * (v j s' : R))
    (c6 : ∀ j s, (e j : R) * (u j s : R) = ∑ m, (B s m : R) * (tt j m : R))
    (h7 : ∀ j, ∀ x : R, (e j : R) * x = 0 → x = 0) :
    (↥(LinearMap.ker d ⊓ P) ⧸ (Submodule.map d P').comap (LinearMap.ker d ⊓ P).subtype)
      ≃ₗ[R] (Fin k → R) ⧸ LinearMap.range (diagMap R D) := by
  classical
  -- the differential on listed chains
  have hdg : ∀ (c' : Fin b → R) (y : ι), d (listChain g c') y = ∑ s, c' s * (inc (g s) y : R) := by
    intro c' y
    rw [hd, sum_eq_sum_list hgi (fun x => listChain g c' x * (inc x y : R))]
    · exact Finset.sum_congr rfl fun s _ => by rw [listChain_apply_self hgi]
    · intro x hx
      by_contra h
      exact hx (by rw [listChain_apply_of_forall_ne c' (fun s hs => h ⟨s, hs⟩), zero_mul])
  have hdg' : ∀ (c' : Fin a → R) (y : ι),
      d (listChain g' c') y = ∑ r, c' r * (inc (g' r) y : R) := by
    intro c' y
    rw [hd, sum_eq_sum_list hgi' (fun x => listChain g' c' x * (inc x y : R))]
    · exact Finset.sum_congr rfl fun r _ => by rw [listChain_apply_self hgi']
    · intro x hx
      by_contra h
      exact hx (by rw [listChain_apply_of_forall_ne c' (fun r hr => h ⟨r, hr⟩), zero_mul])
  -- membership of listed chains in the pieces
  have hmemP : ∀ c' : Fin b → R, listChain g c' ∈ P := by
    intro c'
    rw [hP]
    intro x hx
    by_contra h
    exact hx (listChain_apply_of_forall_ne c' (fun s hs => h ((hg x).2 ⟨s, hs⟩)))
  have hmemP' : ∀ c' : Fin a → R, listChain g' c' ∈ P' := by
    intro c'
    rw [hP']
    intro x hx
    by_contra h
    exact hx (listChain_apply_of_forall_ne c' (fun r hr => h ((hg' x).2 ⟨r, hr⟩)))
  -- a chain of `P` is the listed chain of its coefficients
  have hPeq : ∀ x ∈ P, x = listChain g (fun s => x (g s)) := by
    intro x hx
    funext y
    by_cases hy : ∃ s, g s = y
    · obtain ⟨s, rfl⟩ := hy
      rw [listChain_apply_self hgi]
    · rw [listChain_apply_of_forall_ne _ (fun s hs => hy ⟨s, hs⟩)]
      by_contra h
      exact hy ((hg y).1 ((hP x).1 hx y h))
  have hP'eq : ∀ x ∈ P', x = listChain g' (fun r => x (g' r)) := by
    intro x hx
    funext y
    by_cases hy : ∃ r, g' r = y
    · obtain ⟨r, rfl⟩ := hy
      rw [listChain_apply_self hgi']
    · rw [listChain_apply_of_forall_ne _ (fun r hr => hy ⟨r, hr⟩)]
      by_contra h
      exact hy ((hg' y).1 ((hP' x).1 hx y h))
  -- the maps of the certificate
  let π : (ι → R) →ₗ[R] (Fin k → R) :=
    { toFun := fun f i => ∑ s, (p i s : R) * f (g s)
      map_add' := fun f f' => by
        funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring }
  let zc : (Fin k → R) →ₗ[R] (Fin b → R) :=
    { toFun := fun n s => ∑ i, n i * (z i s : R)
      map_add' := fun n n' => by
        funext s; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r n => by
        funext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  let ζ : (Fin k → R) →ₗ[R] (ι → R) := (listChain g) ∘ₗ zc
  have hπ_apply : ∀ f i, π f i = ∑ s, (p i s : R) * f (g s) := fun f i => rfl
  have hζ_apply : ∀ n, ζ n = listChain g (fun s => ∑ i, n i * (z i s : R)) := fun n => rfl
  -- `d` vanishes on the representatives
  have hdζ : ∀ n, d (ζ n) = 0 := by
    intro n
    funext y
    rw [hζ_apply, hdg, Pi.zero_apply]
    by_cases hy : ∃ m, g'' m = y
    · obtain ⟨m, rfl⟩ := hy
      simp only [hB, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum, c1, mul_zero]
    · refine Finset.sum_eq_zero fun s _ => ?_
      have : inc (g s) y = 0 := by
        by_contra h
        exact hy (hB0 s y h)
      rw [this, Int.cast_zero, mul_zero]
  -- boundaries of listed chains of `P'`, evaluated on the list of `P`
  have hdg'Q : ∀ (c' : Fin a → R) (y : ι), ¬ Q y → d (listChain g' c') y = 0 := by
    intro c' y hy
    rw [hdg']
    refine Finset.sum_eq_zero fun r _ => ?_
    have : inc (g' r) y = 0 := by
      by_contra h
      exact hy (hA0 r y h)
    rw [this, Int.cast_zero, mul_zero]
  refine subquotientEquiv d P' P (LinearMap.range (diagMap R D)) π ζ ?_ ?_ ?_ ?_ ?_
  · -- representatives are cycles of `P`
    intro n
    exact ⟨LinearMap.mem_ker.2 (hdζ n), hmemP _⟩
  · -- `π` of a boundary is a multiple of `D`
    intro x hx
    refine ⟨fun i => ∑ r, (k₁ i r : R) * x (g' r), ?_⟩
    funext i
    show (D i : R) * ∑ r, (k₁ i r : R) * x (g' r) = π (d x) i
    rw [hπ_apply]
    conv_rhs => rw [hP'eq x hx]
    simp only [hdg', hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := c2 i r
    calc (D i : R) * ((k₁ i r : R) * x (g' r)) = ((D i : R) * (k₁ i r : R)) * x (g' r) := by ring
      _ = (∑ s, (A r s : R) * (p i s : R)) * x (g' r) := by rw [this]
      _ = ∑ s, (p i s : R) * (x (g' r) * (A r s : R)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
  · -- representatives of multiples of `D` are boundaries
    rintro n ⟨f, rfl⟩
    refine ⟨listChain g' (fun r => ∑ i, f i * (k₂ i r : R)), hmemP' _, ?_⟩
    funext y
    by_cases hy : Q y
    · obtain ⟨s, rfl⟩ := (hg y).1 hy
      rw [hdg', hζ_apply, listChain_apply_self hgi]
      simp only [hA, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := c3 i s
      calc ∑ r, f i * (k₂ i r : R) * (A r s : R) = f i * ∑ r, (k₂ i r : R) * (A r s : R) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = diagMap R D f i * (z i s : R) := by
            rw [this]
            show f i * ((D i : R) * (z i s : R)) = (D i : R) * f i * (z i s : R)
            ring
    · rw [hdg'Q _ y hy, hζ_apply,
        listChain_apply_of_forall_ne _ (fun s hs => hy ((hg y).2 ⟨s, hs⟩))]
  · -- `π ∘ ζ = 1`
    intro n
    have : π (ζ n) = n := by
      funext i
      rw [hπ_apply, hζ_apply]
      simp only [listChain_apply_self hgi, Finset.mul_sum]
      rw [Finset.sum_comm]
      have key : ∀ i', ∑ s, (p i s : R) * (n i' * (z i' s : R))
          = n i' * (if i = i' then 1 else 0) := by
        intro i'
        rw [← c4 i i', Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [this, sub_self]
    exact Submodule.zero_mem _
  · -- `ζ ∘ π = 1` on cycles modulo boundaries
    rintro x ⟨hxd, hxP⟩
    have hxd' : d x = 0 := LinearMap.mem_ker.1 hxd
    have hx := hPeq x hxP
    -- the detecting functionals vanish on the cycle `x`
    have hu : ∀ j, ∑ s, (u j s : R) * x (g s) = 0 := by
      intro j
      apply h7 j
      rw [Finset.mul_sum]
      have : ∀ s, (e j : R) * ((u j s : R) * x (g s))
          = ∑ m, (tt j m : R) * (x (g s) * (inc (g s) (g'' m) : R)) := by
        intro s
        rw [← mul_assoc, c6, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by rw [hB]; ring
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [← Finset.mul_sum]
      have h0 : d x (g'' m) = 0 := by rw [hxd']; rfl
      rw [hx, hdg] at h0
      rw [h0, mul_zero]
    refine ⟨listChain g' (fun r => ∑ s, x (g s) * (σ s r : R)), hmemP' _, ?_⟩
    funext y
    by_cases hy : Q y
    · obtain ⟨s', rfl⟩ := (hg y).1 hy
      rw [hdg', Pi.sub_apply, hζ_apply, listChain_apply_self hgi]
      simp only [hπ_apply, hA]
      have key : x (g s') = ∑ s, x (g s) * (if s = s' then (1 : R) else 0) := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [key]
      simp only [c5, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      have e3 : ∑ s, ∑ j, x (g s) * ((u j s : R) * (v j s' : R)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ∑ s, x (g s) * ((u j s : R) * (v j s' : R))
            = (∑ s, (u j s : R) * x (g s)) * (v j s' : R) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [this, hu j, zero_mul]
      rw [e3, add_zero]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
    · rw [hdg'Q _ y hy, Pi.sub_apply, hζ_apply,
        listChain_apply_of_forall_ne _ (fun s hs => hy ((hg y).2 ⟨s, hs⟩)), sub_zero]
      by_contra h
      exact hy ((hP x).1 hxP y (fun h' => h h'.symm))

/-- **Homology from integer matrices, graded form with identities in the coefficient ring.**
The statement of `KhovanovB.subquotientEquivOfMatricesCast` when the basis carries two integer
degrees `ht`, `qd` and the incidence numbers vanish unless the target has height one more and
the same second degree: the pieces are the chains of bidegrees `(i - 1, j)` and `(i, j)`, the
lists `g'`, `g` enumerate the basis elements of these bidegrees without repetition, and `g''`
contains every basis element of bidegree `(i + 1, j)`.  Only the incidence numbers between the
three lists enter. -/
noncomputable def subquotientEquivOfDegreesCast (inc : ι → ι → ℤ)
    (d : (ι → R) →ₗ[R] (ι → R)) (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R))
    (ht qd : ι → ℤ) (hdeg : ∀ x y, inc x y ≠ 0 → ht y = ht x + 1 ∧ qd y = qd x) (i j : ℤ)
    (P' P : Submodule R (ι → R))
    (hP' : ∀ f, f ∈ P' ↔ ∀ x, f x ≠ 0 → ht x = i - 1 ∧ qd x = j)
    (hP : ∀ f, f ∈ P ↔ ∀ x, f x ≠ 0 → ht x = i ∧ qd x = j)
    {a b c k t : ℕ} (g' : Fin a → ι) (g : Fin b → ι) (g'' : Fin c → ι)
    (hg' : ∀ x, ht x = i - 1 ∧ qd x = j ↔ ∃ r, g' r = x)
    (hg : ∀ x, ht x = i ∧ qd x = j ↔ ∃ s, g s = x)
    (hg'' : ∀ x, ht x = i + 1 ∧ qd x = j → ∃ m, g'' m = x)
    (hgi' : Function.Injective g') (hgi : Function.Injective g)
    (A : Fin a → Fin b → ℤ) (B : Fin b → Fin c → ℤ)
    (hA : ∀ r s, inc (g' r) (g s) = A r s) (hB : ∀ s m, inc (g s) (g'' m) = B s m)
    (D : Fin k → ℤ) (z p : Fin k → Fin b → ℤ) (k₁ k₂ : Fin k → Fin a → ℤ)
    (σ : Fin b → Fin a → ℤ) (u v : Fin t → Fin b → ℤ) (e : Fin t → ℤ) (tt : Fin t → Fin c → ℤ)
    (c1 : ∀ i m, ∑ s, (z i s : R) * (B s m : R) = 0)
    (c2 : ∀ i r, ∑ s, (A r s : R) * (p i s : R) = (D i : R) * (k₁ i r : R))
    (c3 : ∀ i s, ∑ r, (k₂ i r : R) * (A r s : R) = (D i : R) * (z i s : R))
    (c4 : ∀ i i', ∑ s, (z i' s : R) * (p i s : R) = if i = i' then 1 else 0)
    (c5 : ∀ s s', (if s = s' then (1 : R) else 0) =
      ∑ r, (σ s r : R) * (A r s' : R) + ∑ i, (p i s : R) * (z i s' : R)
        + ∑ j, (u j s : R) * (v j s' : R))
    (c6 : ∀ j s, (e j : R) * (u j s : R) = ∑ m, (B s m : R) * (tt j m : R))
    (h7 : ∀ j, ∀ x : R, (e j : R) * x = 0 → x = 0) :
    (↥(LinearMap.ker d ⊓ P) ⧸ (Submodule.map d P').comap (LinearMap.ker d ⊓ P).subtype)
      ≃ₗ[R] (Fin k → R) ⧸ LinearMap.range (diagMap R D) :=
  subquotientEquivOfMatricesCast inc d hd P' P (fun x => ht x = i - 1 ∧ qd x = j)
    (fun x => ht x = i ∧ qd x = j) hP' hP g' g g'' hg' hg hgi' hgi A B hA
    (fun r y hy => by
      obtain ⟨h1, h2⟩ := hdeg _ _ hy
      obtain ⟨h3, h4⟩ := (hg' (g' r)).2 ⟨r, rfl⟩
      exact ⟨by rw [h1, h3]; ring, by rw [h2, h4]⟩)
    hB
    (fun s y hy => by
      obtain ⟨h1, h2⟩ := hdeg _ _ hy
      obtain ⟨h3, h4⟩ := (hg (g s)).2 ⟨s, rfl⟩
      exact hg'' y ⟨by rw [h1, h3], by rw [h2, h4]⟩)
    D z p k₁ k₂ σ u v e tt c1 c2 c3 c4 c5 c6 h7

/-- **Homology from integer matrices, graded form.** The statement of
`KhovanovB.subquotientEquivOfDegreesCast` with the identities between the matrices of the
certificate holding over the integers. -/
noncomputable def subquotientEquivOfDegrees (inc : ι → ι → ℤ) (d : (ι → R) →ₗ[R] (ι → R))
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R))
    (ht qd : ι → ℤ) (hdeg : ∀ x y, inc x y ≠ 0 → ht y = ht x + 1 ∧ qd y = qd x) (i j : ℤ)
    (P' P : Submodule R (ι → R))
    (hP' : ∀ f, f ∈ P' ↔ ∀ x, f x ≠ 0 → ht x = i - 1 ∧ qd x = j)
    (hP : ∀ f, f ∈ P ↔ ∀ x, f x ≠ 0 → ht x = i ∧ qd x = j)
    {a b c k t : ℕ} (g' : Fin a → ι) (g : Fin b → ι) (g'' : Fin c → ι)
    (hg' : ∀ x, ht x = i - 1 ∧ qd x = j ↔ ∃ r, g' r = x)
    (hg : ∀ x, ht x = i ∧ qd x = j ↔ ∃ s, g s = x)
    (hg'' : ∀ x, ht x = i + 1 ∧ qd x = j → ∃ m, g'' m = x)
    (hgi' : Function.Injective g') (hgi : Function.Injective g)
    (A : Fin a → Fin b → ℤ) (B : Fin b → Fin c → ℤ)
    (hA : ∀ r s, inc (g' r) (g s) = A r s) (hB : ∀ s m, inc (g s) (g'' m) = B s m)
    (D : Fin k → ℤ) (z p : Fin k → Fin b → ℤ) (k₁ k₂ : Fin k → Fin a → ℤ)
    (σ : Fin b → Fin a → ℤ) (u v : Fin t → Fin b → ℤ) (e : Fin t → ℤ) (tt : Fin t → Fin c → ℤ)
    (h1 : ∀ i m, ∑ s, z i s * B s m = 0)
    (h2 : ∀ i r, ∑ s, A r s * p i s = D i * k₁ i r)
    (h3 : ∀ i s, ∑ r, k₂ i r * A r s = D i * z i s)
    (h4 : ∀ i i', ∑ s, z i' s * p i s = if i = i' then 1 else 0)
    (h5 : ∀ s s', (if s = s' then (1 : ℤ) else 0) =
      ∑ r, σ s r * A r s' + ∑ i, p i s * z i s' + ∑ j, u j s * v j s')
    (h6 : ∀ j s, e j * u j s = ∑ m, B s m * tt j m)
    (h7 : ∀ j, ∀ x : R, (e j : R) * x = 0 → x = 0) :
    (↥(LinearMap.ker d ⊓ P) ⧸ (Submodule.map d P').comap (LinearMap.ker d ⊓ P).subtype)
      ≃ₗ[R] (Fin k → R) ⧸ LinearMap.range (diagMap R D) :=
  subquotientEquivOfDegreesCast inc d hd ht qd hdeg i j P' P hP' hP g' g g'' hg' hg hg''
    hgi' hgi A B hA hB D z p k₁ k₂ σ u v e tt
    (fun i m => by
      have := congrArg (Int.cast : ℤ → R) (h1 i m); push_cast at this; exact this)
    (fun i r => by
      have := congrArg (Int.cast : ℤ → R) (h2 i r); push_cast at this; exact this)
    (fun i s => by
      have := congrArg (Int.cast : ℤ → R) (h3 i s); push_cast at this; exact this)
    (fun i i' => by
      have := congrArg (Int.cast : ℤ → R) (h4 i i'); push_cast at this; exact this)
    (fun s s' => by
      have := congrArg (Int.cast : ℤ → R) (h5 s s'); push_cast at this; exact this)
    (fun j s => by
      have := congrArg (Int.cast : ℤ → R) (h6 j s); push_cast at this; exact this)
    h7

/-- A list of basis elements of a given bidegree, without repetition, whose length is the number
of basis elements of that bidegree, contains all of them.  The bidegrees of all basis elements
are given as one multiset `M`, so that a single enumeration of the basis serves every
bidegree. -/
theorem forall_degree_iff_exists (ht qd : ι → ℤ) (M : Multiset (ℤ × ℤ))
    (hM : (Finset.univ : Finset ι).val.map (fun x => (ht x, qd x)) = M) (i j : ℤ) {b : ℕ}
    (g : Fin b → ι) (hg : Function.Injective g) (hd : ∀ s, ht (g s) = i ∧ qd (g s) = j)
    (hc : M.count (i, j) = b) (x : ι) : ht x = i ∧ qd x = j ↔ ∃ s, g s = x := by
  constructor
  · intro hx
    have hsub : Finset.univ.image g ⊆ Finset.univ.filter fun y => (ht y, qd y) = (i, j) := by
      intro y hy
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext (hd s).1 (hd s).2⟩
    have hcard : (Finset.univ.filter fun y => (ht y, qd y) = (i, j)).card
        ≤ (Finset.univ.image g).card := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin, ← hc, ← hM,
        Multiset.count_map]
      apply le_of_eq
      rw [Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun y _ => eq_comm
    have hmem : x ∈ Finset.univ.image g :=
      Finset.eq_of_subset_of_card_le hsub hcard ▸
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext hx.1 hx.2⟩
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hmem
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    exact hd s

end Matrices

section Cokernel

variable (R : Type*) [CommRing R]

/-- The cokernel of the empty diagonal matrix is trivial. -/
theorem subsingleton_quotient_diagMap (D : Fin 0 → ℤ) :
    Subsingleton ((Fin 0 → R) ⧸ LinearMap.range (diagMap R D)) :=
  inferInstance

/-- The cokernel of the diagonal matrix `(n)` is `R ⧸ (n)`. -/
noncomputable def quotientDiagMapOneEquiv (n : ℤ) :
    ((Fin 1 → R) ⧸ LinearMap.range (diagMap R ![n])) ≃ₗ[R] R ⧸ Ideal.span {(n : R)} :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.funUnique (Fin 1) R R) (by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨f 0, by simp [diagMap, mul_comm]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨fun _ => y, rfl⟩, by simp [diagMap, mul_comm]⟩)

/-- The cokernel of the diagonal matrix `(0)` is `R`. -/
noncomputable def quotientDiagMapZeroEquiv :
    ((Fin 1 → R) ⧸ LinearMap.range (diagMap R ![0])) ≃ₗ[R] R :=
  (quotientDiagMapOneEquiv R 0).trans
    (Submodule.quotEquivOfEqBot _ (by simp))

end Cokernel

end KhovanovB
