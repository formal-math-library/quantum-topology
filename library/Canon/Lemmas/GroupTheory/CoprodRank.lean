/-
Generators of free products of groups with non-trivial characters.
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Generators of a free product

A free product of `n` groups, each with a non-trivial character, needs `n` generators.  For every
choice of `n` centres the characters act on the line as homotheties about them; the image of the
origin under a fixed element is linear in the centres, so fewer than `n` elements fix the origin
for some non-zero choice, while the whole group does not.  This is a special case of Grushko's
theorem.

## Main results

* `Monoid.CoprodI.card_le_of_closure_eq_top`: the bound.
* `Monoid.CoprodI.card_le_of_closure_eq_top_of_surjective`: the same for a group above the free
  product.
* `Monoid.CoprodI.card_le_of_surjective_zmod`: free products of finite cyclic groups.
-/

namespace Monoid.CoprodI

variable {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)] {K : Type*} [Field K]

/-- The action on the line by homotheties about given centres. -/
def homothetyHom (χ : ∀ i, A i →* Kˣ) (c : ι → K) : CoprodI A →* K ≃ᵃ[K] K :=
  lift fun i => (AffineEquiv.homothetyUnitsMulHom (c i)).comp (χ i)

/-- A factor acts by homotheties about its centre. -/
theorem homothetyHom_of (χ : ∀ i, A i →* Kˣ) (c : ι → K) (i : ι) (a : A i) (x : K) :
    homothetyHom χ c (of a) x = (χ i a : K) * (x - c i) + c i := by
  simp [homothetyHom, AffineMap.homothety_apply]

/-- The images of a point are linear in the centres and affine in the point, with a factor
that does not depend on the centres. -/
theorem exists_apply_eq (χ : ∀ i, A i →* Kˣ) (g : CoprodI A) :
    ∃ (u : K) (L : (ι → K) →ₗ[K] K), ∀ c x, homothetyHom χ c g x = u * x + L c := by
  induction g using CoprodI.induction_on with
  | one => exact ⟨1, 0, fun c x => by simp⟩
  | of i a =>
    refine ⟨χ i a, (1 - (χ i a : K)) • LinearMap.proj i, fun c x => ?_⟩
    rw [homothetyHom_of]
    simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    ring
  | mul g h hg hh =>
    obtain ⟨u, L, hu⟩ := hg
    obtain ⟨v, L', hv⟩ := hh
    refine ⟨u * v, u • L' + L, fun c x => ?_⟩
    rw [map_mul, AffineEquiv.coe_mul, Function.comp_apply, hv, hu]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- **A free product needs a generator for each factor**, when each has a non-trivial
character. -/
theorem card_le_of_closure_eq_top [Fintype ι] (χ : ∀ i, A i →* Kˣ) (hχ : ∀ i, χ i ≠ 1)
    {S : Finset (CoprodI A)} (hS : Subgroup.closure (S : Set (CoprodI A)) = ⊤) :
    Fintype.card ι ≤ S.card := by
  classical
  choose u L hL using exists_apply_eq χ
  let F : (ι → K) →ₗ[K] (S → K) := LinearMap.pi fun g => L g
  by_contra hlt
  have hker : F.ker ≠ ⊥ := fun h => hlt <| by
    simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h)
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hfix : ∀ g, homothetyHom χ d g 0 = 0 := fun g => by
    refine Subgroup.closure_induction (p := fun g _ => homothetyHom χ d g 0 = 0)
      (fun g hg => ?_) (by simp) (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_)
      (hS ▸ Subgroup.mem_top g)
    · rw [hL, mul_zero, zero_add]
      exact congrFun (LinearMap.mem_ker.1 hd) ⟨g, hg⟩
    · rw [map_mul, AffineEquiv.coe_mul, Function.comp_apply, hy, hx]
    · rw [map_inv, AffineEquiv.inv_def]
      exact (AffineEquiv.symm_apply_eq _).2 hx.symm
  refine hd0 (funext fun i => ?_)
  by_contra hi
  refine hχ i (MonoidHom.ext fun a => Units.ext ?_)
  have h := hfix (of a)
  rw [homothetyHom_of] at h
  refine mul_right_cancel₀ hi ?_
  simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  linear_combination -h

/-- The bound for a group that maps onto the free product. -/
theorem card_le_of_closure_eq_top_of_surjective [Fintype ι] (χ : ∀ i, A i →* Kˣ)
    (hχ : ∀ i, χ i ≠ 1) {G : Type*} [Group G] {f : G →* CoprodI A} (hf : Function.Surjective f)
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) : Fintype.card ι ≤ S.card := by
  classical
  refine (card_le_of_closure_eq_top χ hχ (S := S.image f) ?_).trans Finset.card_image_le
  rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective f hf]

/-- **A group onto a free product of `n` non-trivial finite cyclic groups has no fewer than `n`
generators.** -/
theorem card_le_of_surjective_zmod [Fintype ι] (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 2 ≤ p i) {G : Type*} [Group G]
    {f : G →* CoprodI fun i => Multiplicative (ZMod (p i))} (hf : Function.Surjective f)
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) : Fintype.card ι ≤ S.card := by
  refine card_le_of_closure_eq_top_of_surjective
    (fun i => Circle.toUnits.comp (ZMod.toCircle (N := p i)).toMonoidHom) (fun i h => ?_) hf hS
  have : Fact (1 < p i) := ⟨hp i⟩
  have h1 : ((ZMod.toCircle (1 : ZMod (p i)) : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
    congrArg Units.val (DFunLike.congr_fun h (Multiplicative.ofAdd 1))
  have h0 : ZMod.toCircle (1 : ZMod (p i)) = ZMod.toCircle (0 : ZMod (p i)) := by
    rw [AddChar.map_zero_eq_one]; exact Subtype.ext h1
  exact one_ne_zero (ZMod.injective_toCircle h0)

end Monoid.CoprodI
