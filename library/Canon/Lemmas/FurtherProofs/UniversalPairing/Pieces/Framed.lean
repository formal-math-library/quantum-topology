/-
Exceptional fibres and framed tori of a group.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Fibres
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Exceptional fibres and framed tori

Let a set of classes of elements up to common powers be given, such as the fibre classes of a group.
An exceptional fibre is an element that belongs to one of the classes and generates its own
centraliser.  A framed torus is a free abelian group of rank two between two of the classes, with a
basis whose first vector is in the first class; the place of the second class is fixed by two
integers.  In the group of a closed three-manifold these are the exceptional fibres of the Seifert
pieces, and the tori between two such pieces, each with a few bases.  Both are stated as markings,
that is, as homomorphisms from `ℤ` and from `ℤ × ℤ`.

## Main definitions

* `UniversalPairing.IsExceptionalMarking C`: the exceptional fibres.
* `UniversalPairing.IsTorusMarking C a b`: the framed tori.

## Main results

* `UniversalPairing.isExceptionalMarking_equiv_comp_iff`,
  `UniversalPairing.isTorusMarking_equiv_comp_iff`: isomorphisms match them.
* `UniversalPairing.IsTorusMarking.eq_or_eq_inv`: the bases of one torus.
* `UniversalPairing.IsTorusMarking.finite`: a torus has finitely many of them.
-/

open MulAction Function

namespace UniversalPairing

variable {G H : Type*} [Group G] [Group H]

section Definitions

variable (C : Set (PowerClass G)) (θ : Multiplicative ℤ →* G)
  (τ : Multiplicative (ℤ × ℤ) →* G) (a b : ℤ)

/-- **A marking of an exceptional fibre**: the image of `1` belongs to one of the classes, and its
centraliser is the group that it generates. -/
structure IsExceptionalMarking : Prop where
  /-- The fibre belongs to one of the classes. -/
  mem : PowerClass.mk (θ (.ofAdd 1)) ∈ C
  /-- The fibre generates its centraliser. -/
  centralizer_eq : Subgroup.centralizer {θ (.ofAdd 1)} = θ.range

/-- **A framed torus** between two of the classes.  The basis has its first vector in the first
class, and its combination with coefficients `a` and `b` is in the second class. -/
structure IsTorusMarking : Prop where
  /-- The group is free abelian of rank two. -/
  injective : Injective τ
  /-- The first class. -/
  left : PowerClass.mk (τ (.ofAdd (1, 0))) ∈ C
  /-- The second class. -/
  right : PowerClass.mk (τ (.ofAdd (a, b))) ∈ C
  /-- The classes are different. -/
  ne : PowerClass.mk (τ (.ofAdd (1, 0))) ≠ PowerClass.mk (τ (.ofAdd (a, b)))
  /-- The torus is the common stabiliser of the two classes. -/
  range_eq : τ.range = stabilizer G (PowerClass.mk (τ (.ofAdd (1, 0)))) ⊓
    stabilizer G (PowerClass.mk (τ (.ofAdd (a, b))))

end Definitions

variable {C : Set (PowerClass H)} {θ : Multiplicative ℤ →* G} {τ : Multiplicative (ℤ × ℤ) →* G}
  {a b : ℤ}

/-- **Isomorphisms match exceptional fibres.** -/
theorem isExceptionalMarking_equiv_comp_iff (e : G ≃* H) :
    IsExceptionalMarking C (e.toMonoidHom.comp θ) ↔
      IsExceptionalMarking (PowerClass.map e.toMonoidHom ⁻¹' C) θ := by
  have h : Subgroup.centralizer {e (θ (.ofAdd 1))} =
      (Subgroup.centralizer {θ (.ofAdd 1)}).map e.toMonoidHom := by
    ext k
    obtain ⟨g, rfl⟩ := e.surjective k
    simp only [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_map_equiv, e.symm_apply_apply,
      ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
  · exact Subgroup.map_injective e.injective (h.symm.trans (h2.trans (MonoidHom.range_comp _ _)))
  · exact h.trans ((congrArg _ h2).trans (MonoidHom.range_comp _ _).symm)

/-- **Isomorphisms match framed tori.** -/
theorem isTorusMarking_equiv_comp_iff (e : G ≃* H) :
    IsTorusMarking C (e.toMonoidHom.comp τ) a b ↔
      IsTorusMarking (PowerClass.map e.toMonoidHom ⁻¹' C) τ a b := by
  have hinj := PowerClass.map_injective (f := e.toMonoidHom) e.injective
  have h : stabilizer H (PowerClass.mk (e (τ (.ofAdd (1, 0))))) ⊓
      stabilizer H (PowerClass.mk (e (τ (.ofAdd (a, b))))) =
      (stabilizer G (PowerClass.mk (τ (.ofAdd (1, 0)))) ⊓
        stabilizer G (PowerClass.mk (τ (.ofAdd (a, b))))).map e.toMonoidHom := by
    rw [Subgroup.map_inf _ _ _ e.injective, ← PowerClass.stabilizer_map_equiv,
      ← PowerClass.stabilizer_map_equiv]
    rfl
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨.of_comp h1, h2, h3,
    fun h' => h4 (congrArg (PowerClass.map e.toMonoidHom) h'), ?_⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨e.injective.comp h1, h2, h3, fun h' => h4 (hinj h'), ?_⟩⟩
  · exact Subgroup.map_injective e.injective ((MonoidHom.range_comp _ _).symm.trans (h5.trans h))
  · exact (MonoidHom.range_comp _ _).trans ((congrArg _ h5).trans h.symm)

namespace IsTorusMarking

variable {C : Set (PowerClass G)} {σ : Multiplicative (ℤ × ℤ) →* G}

/-- The class of the image of a vector determines the line of the vector. -/
theorem mul_eq_of_mk_eq (hτ : Injective τ) {x y : ℤ × ℤ}
    (h : PowerClass.mk (τ (.ofAdd x)) = PowerClass.mk (τ (.ofAdd y))) : x.1 * y.2 = x.2 * y.1 := by
  obtain ⟨m, n, hm, hn, e⟩ := PowerClass.mk_eq_mk.1 h
  rw [← map_zpow τ, ← map_zpow τ, hτ.eq_iff, ← ofAdd_zsmul, ← ofAdd_zsmul,
    Multiplicative.ofAdd.injective.eq_iff, Prod.ext_iff] at e
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  refine mul_left_cancel₀ (mul_ne_zero hm hn) ?_
  linear_combination n * y.2 * e.1 - n * y.1 * e.2

/-- The value at a vector in terms of the basis. -/
theorem map_ofAdd (u v : ℤ) :
    τ (.ofAdd (u, v)) = τ (.ofAdd (1, 0)) ^ u * τ (.ofAdd (0, 1)) ^ v := by
  rw [← map_zpow τ, ← map_zpow τ, ← map_mul, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  simp

/-- **The bases of one torus**: the first vector, and its combination in the second class, are
determined up to inverses. -/
theorem eq_or_eq_inv (hb : b ≠ 0) (hτ : IsTorusMarking C τ a b) (hσ : IsTorusMarking C σ a b)
    (h1 : PowerClass.mk (σ (.ofAdd (1, 0))) = PowerClass.mk (τ (.ofAdd (1, 0))))
    (h2 : PowerClass.mk (σ (.ofAdd (a, b))) = PowerClass.mk (τ (.ofAdd (a, b)))) :
    (σ (.ofAdd (1, 0)) = τ (.ofAdd (1, 0)) ∨ σ (.ofAdd (1, 0)) = (τ (.ofAdd (1, 0)))⁻¹) ∧
      (σ (.ofAdd (a, b)) = τ (.ofAdd (a, b)) ∨ σ (.ofAdd (a, b)) = (τ (.ofAdd (a, b)))⁻¹) := by
  have hr : σ.range = τ.range := by rw [hσ.range_eq, hτ.range_eq, h1, h2]
  have hex : ∀ x : ℤ × ℤ, ∃ y : ℤ × ℤ, τ (.ofAdd y) = σ (.ofAdd x) := fun x => by
    obtain ⟨y, hy⟩ := hr.le ⟨.ofAdd x, rfl⟩
    exact ⟨y.toAdd, hy⟩
  -- the matrix that carries one basis to the other
  obtain ⟨⟨p, p'⟩, hp⟩ := hex (1, 0)
  obtain ⟨⟨k, q⟩, hq⟩ := hex (0, 1)
  obtain rfl : p' = 0 := by
    have := mul_eq_of_mk_eq hτ.injective (x := (p, p')) (y := (1, 0)) (by rw [hp, h1])
    simpa using this.symm
  have key : ∀ u v : ℤ, σ (.ofAdd (u, v)) = τ (.ofAdd (u * p + v * k, v * q)) := fun u v => by
    rw [map_ofAdd, ← hp, ← hq, ← map_zpow τ, ← map_zpow τ, ← map_mul, ← ofAdd_zsmul,
      ← ofAdd_zsmul, ← ofAdd_add]
    simp
  have hinv : ∀ x : ℤ × ℤ, ∃ u v : ℤ, u * p + v * k = x.1 ∧ v * q = x.2 := fun x => by
    obtain ⟨y, hy⟩ := hr.ge ⟨.ofAdd x, rfl⟩
    have := hτ.injective ((key y.toAdd.1 y.toAdd.2).symm.trans hy)
    exact ⟨_, _, Prod.ext_iff.1 (Multiplicative.ofAdd.injective this)⟩
  have hq1 : q = 1 ∨ q = -1 := by
    obtain ⟨u, v, -, h⟩ := hinv (0, 1)
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ h)
  have hp1 : p = 1 ∨ p = -1 := by
    obtain ⟨u, v, h, h'⟩ := hinv (1, 0)
    obtain rfl : v = 0 := by
      rcases hq1 with rfl | rfl <;> simpa using h'
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ (by simpa using h))
  have h3 : a * p + b * k = q * a := by
    have := mul_eq_of_mk_eq hτ.injective (x := (a * p + b * k, b * q)) (y := (a, b))
      (by rw [← key, h2])
    refine mul_right_cancel₀ hb ?_
    linear_combination this
  have hneg : ∀ x : ℤ × ℤ, τ (.ofAdd (-x)) = (τ (.ofAdd x))⁻¹ := fun x => by
    rw [ofAdd_neg, map_inv]
  constructor
  · rw [← hp]
    rcases hp1 with rfl | rfl
    · exact .inl rfl
    · exact .inr (by rw [← hneg]; simp)
  · rw [key, h3]
    rcases hq1 with rfl | rfl
    · exact .inl (by rw [one_mul, mul_one])
    · exact .inr (by rw [← hneg]; simp)

/-- A marking of a torus is determined by the first vector and its combination in the second
class. -/
theorem ext (hb : b ≠ 0) (hτ : IsTorusMarking C τ a b) (hσ : IsTorusMarking C σ a b)
    (h1 : σ (.ofAdd (1, 0)) = τ (.ofAdd (1, 0))) (h2 : σ (.ofAdd (a, b)) = τ (.ofAdd (a, b))) :
    σ = τ := by
  have hr : σ.range = τ.range := by rw [hσ.range_eq, hτ.range_eq, h1, h2]
  obtain ⟨y, hy⟩ := hr.le ⟨.ofAdd (0, 1), rfl⟩
  have h3 : τ (y ^ b) = τ (.ofAdd (0, 1) ^ b) := by
    rw [map_zpow, hy]
    refine mul_left_cancel (a := τ (.ofAdd (1, 0)) ^ a) ?_
    rw [map_zpow, ← map_ofAdd, ← h1, ← map_ofAdd, h2]
  have h4 : y = .ofAdd (0, 1) := by
    have := congrArg Multiplicative.toAdd (hτ.injective h3)
    rw [toAdd_zpow, toAdd_zpow] at this
    exact Multiplicative.toAdd.injective (smul_right_injective _ hb this)
  refine MonoidHom.ext fun x => ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [map_ofAdd, map_ofAdd (τ := τ), h1, ← hy, h4]

/-- **There are finitely many markings** of the torus between two given classes. -/
theorem finite (hb : b ≠ 0) (c c' : PowerClass G) :
    {τ | IsTorusMarking C τ a b ∧ PowerClass.mk (τ (.ofAdd (1, 0))) = c ∧
      PowerClass.mk (τ (.ofAdd (a, b))) = c'}.Finite := by
  rcases Set.eq_empty_or_nonempty {τ | IsTorusMarking C τ a b ∧
    PowerClass.mk (τ (.ofAdd (1, 0))) = c ∧ PowerClass.mk (τ (.ofAdd (a, b))) = c'} with h | ⟨τ, hτ⟩
  · rw [h]
    exact Set.finite_empty
  refine Set.Finite.of_injOn (f := fun σ => (σ (.ofAdd (1, 0)), σ (.ofAdd (a, b))))
    (t := {τ (.ofAdd (1, 0)), (τ (.ofAdd (1, 0)))⁻¹} ×ˢ {τ (.ofAdd (a, b)), (τ (.ofAdd (a, b)))⁻¹})
    (fun σ hσ => ?_) (fun σ hσ σ' hσ' h => ?_) ((Set.toFinite _).prod (Set.toFinite _))
  · exact hτ.1.eq_or_eq_inv hb hσ.1 (hσ.2.1.trans hτ.2.1.symm) (hσ.2.2.trans hτ.2.2.symm)
  · exact hσ'.1.ext hb hσ.1 (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2


end IsTorusMarking

end UniversalPairing
