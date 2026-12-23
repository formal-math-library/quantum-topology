/-
Pieri systems with one label at each level: the tensor powers are simple or zero.
-/
import Canon.Lemmas.KazhdanWenzl.PieriPath
import Canon.Lemmas.KazhdanWenzl.ScalarHecke

/-!
# Pieri systems with one label at each level

Let `P` be a Pieri system for `X` whose labels of each level form at most one element (for the
Verlinde categories of `SL_n`: the level `1`, where the `m`-th tensor power of the vector object
is invertible). Then there is at most one path to each label, every endomorphism of a tensor
power of `X` is a scalar, and the Hecke algebras act through the sign character.

* `KazhdanWenzl.PieriPath.subsingleton`: at most one path to each label.
* `KazhdanWenzl.PieriSystem.id_lpow_eq_zero_iff`: a tensor power is zero exactly when no label
  of its level has a path (for any Pieri system).
* `KazhdanWenzl.PieriSystem.exists_eq_smul_id_of_subsingleton`: endomorphisms of the tensor
  powers are scalars.
* `KazhdanWenzl.PieriSystem.exists_heckeHom_of_subsingleton`: for two Pieri systems on such
  labels the sign homomorphisms `T_i ↦ -1 = t - (1 + t) e_i` (`e` the identity of the tensor
  square) are onto the endomorphism algebras of the tensor powers, with the same kernels, and
  if the objects of a label of level `n` with a path are unit objects, the unit objects are
  retracts of the `n`-th powers with idempotents the images of `1`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u v' u'

namespace PieriPath

variable {I : ℕ → Type} {edge : ∀ m, I m → I (m + 1) → Prop}

/-- If there is at most one label at each level, there is at most one path to each label. -/
theorem subsingleton [∀ m, Subsingleton (I m)] :
    ∀ (m : ℕ) (i : I m), Subsingleton (PieriPath edge m i)
  | 0, _ => inferInstanceAs (Subsingleton Unit)
  | m + 1, j => by
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, x⟩ : Σ i : {i : I m // edge m i j}, PieriPath edge m i.1 := x
    obtain ⟨b, y⟩ : Σ i : {i : I m // edge m i j}, PieriPath edge m i.1 := y
    obtain rfl : a = b := Subsingleton.elim a b
    have := subsingleton m a.1
    rw [Subsingleton.elim x y]

end PieriPath

namespace PieriSystem

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} {I : ℕ → Type} [∀ m, Fintype (I m)]
  {edge : ∀ m, I m → I (m + 1) → Prop} (P : PieriSystem k X I edge)

include P in
/-- A tensor power of the object of a Pieri system is zero exactly when no label of its level
has a path. -/
theorem id_lpow_eq_zero_iff (m : ℕ) :
    𝟙 (lpow X m) = 0 ↔ IsEmpty (Σ i : I m, PieriPath edge m i) := by
  constructor
  · intro h
    refine ⟨fun ⟨i, p⟩ => P.incl_ne_zero p ?_⟩
    rw [← Category.comp_id (P.incl m i p), h, Limits.comp_zero]
  · intro h
    exact P.hom_ext_incl fun i p => (h.false ⟨i, p⟩).elim

/-- If there is at most one label at each level, the projection along a path followed by the
inclusion along it is the identity of the tensor power. -/
theorem proj_incl_of_subsingleton [∀ m, Subsingleton (I m)] {m : ℕ} {i : I m}
    (p : P.Path m i) : P.proj m i p ≫ P.incl m i p = 𝟙 (lpow X m) := by
  have := PieriPath.subsingleton (edge := edge) m
  rw [← P.sum_proj_incl m,
    Finset.sum_eq_single i (fun j _ hj => absurd (Subsingleton.elim j i) hj)
      (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single p (fun q _ hq => absurd (Subsingleton.elim q p) hq)
      (fun h => absurd (Finset.mem_univ p) h)]

include P in
/-- If there is at most one label at each level, every endomorphism of a tensor power of the
object of a Pieri system is a scalar. -/
theorem exists_eq_smul_id_of_subsingleton [∀ m, Subsingleton (I m)] (m : ℕ)
    (f : lpow X m ⟶ lpow X m) : ∃ c : k, f = c • 𝟙 (lpow X m) := by
  by_cases h : Nonempty (Σ i : I m, PieriPath edge m i)
  · obtain ⟨⟨i, p⟩⟩ := h
    obtain ⟨c, hc⟩ := P.scalar m i (P.incl m i p ≫ f ≫ P.proj m i p)
    refine ⟨c, ?_⟩
    calc f = (P.proj m i p ≫ P.incl m i p) ≫ f ≫ P.proj m i p ≫ P.incl m i p := by
          rw [P.proj_incl_of_subsingleton p, Category.id_comp, Category.comp_id]
      _ = P.proj m i p ≫ (P.incl m i p ≫ f ≫ P.proj m i p) ≫ P.incl m i p := by
          simp only [Category.assoc]
      _ = c • 𝟙 (lpow X m) := by
          rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
            P.proj_incl_of_subsingleton p]
  · refine ⟨0, ?_⟩
    rw [zero_smul, ← Category.comp_id f, (P.id_lpow_eq_zero_iff m).2 (not_nonempty_iff.1 h),
      Limits.comp_zero]

end PieriSystem

section Hecke

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] {I : ℕ → Type} [∀ m, Fintype (I m)]
  {edge : ∀ m, I m → I (m + 1) → Prop}

/-- **The Hecke maps of Pieri systems with one label at each level.** Let `X` and `X'` have
Pieri systems on the same labels, with at most one label at each level, and let `c` be a label
of level `n` with a path whose objects are isomorphic to the unit objects. Then the Hecke
algebras with parameter `t` map onto the endomorphism algebras of the tensor powers of `X` and
of `X'` by `T_i ↦ -1 = t - (1 + t) e_i`, with `e` the identity of the tensor square, with the
same kernels, and the unit objects are retracts of the `n`-th powers with `ν' ≫ ν = φ 1`. -/
theorem PieriSystem.exists_heckeHom_of_subsingleton [∀ m, Subsingleton (I m)] {X : C} {X' : C'}
    (P : PieriSystem k X I edge) (P' : PieriSystem k X' I edge) {n : ℕ} {c : I n}
    (p : PieriPath edge n c) (hdet : Nonempty (P.T n c ≅ 𝟙_ C))
    (hdet' : Nonempty (P'.T n c ≅ 𝟙_ C')) (t : k) :
    ∃ (φ : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X m))
      (φ' : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X' m)),
      (∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (t - 1) t i) =
        t • 𝟙 (lpow X m) - (1 + t) • ePlace (𝟙 (X ⊗ X)) m i) ∧
      (∀ (m : ℕ) (i : Fin (m - 1)), φ' m (HeckeAlgebraB.T (t - 1) t i) =
        t • 𝟙 (lpow X' m) - (1 + t) • ePlace (𝟙 (X' ⊗ X')) m i) ∧
      (∀ m, Function.Surjective (φ m)) ∧ (∀ m, Function.Surjective (φ' m)) ∧
      (∀ m x, φ m x = 0 ↔ φ' m x = 0) ∧
      ∃ (ν : 𝟙_ C ⟶ lpow X n) (ν' : lpow X n ⟶ 𝟙_ C)
        (μ : 𝟙_ C' ⟶ lpow X' n) (μ' : lpow X' n ⟶ 𝟙_ C'),
        ν ≫ ν' = 𝟙 (𝟙_ C) ∧ μ ≫ μ' = 𝟙 (𝟙_ C') ∧ ν' ≫ ν = φ n 1 ∧ μ' ≫ μ = φ' n 1 := by
  obtain ⟨e⟩ := hdet
  obtain ⟨e'⟩ := hdet'
  refine ⟨fun m => HeckeAlgebraB.signHom t (End (lpow X m)) m,
    fun m => HeckeAlgebraB.signHom t (End (lpow X' m)) m,
    signHom_T_eq_ePlace X t, signHom_T_eq_ePlace X' t,
    fun m => signHom_surjective_of_scalar X t m (P.exists_eq_smul_id_of_subsingleton m),
    fun m => signHom_surjective_of_scalar X' t m (P'.exists_eq_smul_id_of_subsingleton m),
    fun m x => by
      rw [signHom_eq_zero_iff, signHom_eq_zero_iff, P.id_lpow_eq_zero_iff, P'.id_lpow_eq_zero_iff],
    e.inv ≫ P.incl n c p, P.proj n c p ≫ e.hom, e'.inv ≫ P'.incl n c p, P'.proj n c p ≫ e'.hom,
    ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (P.incl n c p), P.incl_proj_self, Category.id_comp,
      Iso.inv_hom_id]
  · rw [Category.assoc, ← Category.assoc (P'.incl n c p), P'.incl_proj_self, Category.id_comp,
      Iso.inv_hom_id]
  · rw [Category.assoc, Iso.hom_inv_id_assoc, P.proj_incl_of_subsingleton p, map_one]
    rfl
  · rw [Category.assoc, Iso.hom_inv_id_assoc, P'.proj_incl_of_subsingleton p, map_one]
    rfl

end Hecke

end KazhdanWenzl
