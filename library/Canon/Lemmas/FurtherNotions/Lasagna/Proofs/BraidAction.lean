/-
The braid groups act on the homology of a cable.
-/
import Canon.Lemmas.FurtherNotions.SplitCableBraid
import Canon.Models.FurtherNotions.BraidClassMap

/-!
# The braid groups act on the homology of a cable

The braids that braid only similarly directed parallels of a cable represent the elements of the
product of two braid groups for each component. The maps of their cobordisms on the homology of the
cable depend only on these elements, and they make an action of the product.

## Main results

* `FurtherNotions.existsUnique_braidGroup_action`: on the `gl_N` homology.
* `FurtherNotions.IsBraidMap.existsUnique`: each braid, also one that winds parallels of different
  directions about each other, acts by exactly one map.
-/

open scoped Manifold DirectSum
open Metric Lasagna Set Function Braid StatementNotions.BraidClasses

namespace FurtherNotions

open SplitCableBraid

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {R : Type w} [CommRing R] {N : ℕ}
  {A : Theory.{v} R N} {b b' c : CableBraid k}
  {f f' : ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d}

/-- Braids with the same elements of the braid groups of the components act by the same maps. -/
theorem inTheory_iff_of_classValue_eq
    (h : ∀ l, classValue l (braidClass b) = classValue l (braidClass b')) :
    IsBraidMap.InTheory A T b f ↔ IsBraidMap.InTheory A T b' f := by
  have hp : b.perm = b'.perm := placePerm_injective fun l => inv_injective
    ((toPerm_classValue l _).symm.trans ((congrArg _ (h l)).trans (toPerm_classValue l _)))
  obtain ⟨σ, γ, hγ⟩ := b
  obtain ⟨σ', γ', hγ'⟩ := b'
  obtain rfl : σ = σ' := hp
  have e : Path.Homotopic.Quotient.mk hγ.toPath = Path.Homotopic.Quotient.mk hγ'.toPath :=
    class_eq h
  rw [inTheory_iff_classMap, inTheory_iff_classMap]
  dsimp only
  rw [e]

/-- A braid that runs through `b` and then through `b'`, at any speed, acts by the maps of `b`
followed by those of `b'`. -/
theorem inTheory_mul_of_classValue_eq (h : IsBraidMap.InTheory A T b f)
    (h' : IsBraidMap.InTheory A T b' f') (hp : c.perm = b'.perm * b.perm)
    (hc : ∀ l, classValue l (braidClass c) =
      classValue l (braidClass b) * classValue l (braidClass b')) :
    IsBraidMap.InTheory A T c (f' * f) := by
  obtain ⟨σ, γ, hγ⟩ := c
  obtain rfl : σ = b'.perm * b.perm := hp
  have e : Path.Homotopic.Quotient.mk hγ.toPath = stackClass (braidClass b) (braidClass b') :=
    class_eq fun l => (hc l).trans (classValue_stackClass l _ _).symm
  refine inTheory_iff_classMap.2 fun d => ?_
  dsimp only
  rw [e]
  exact (congrArg₂ LinearMap.comp (inTheory_iff_classMap.1 h' d)
    (inTheory_iff_classMap.1 h d)).trans (Theory.classMap_trans _ _ d).symm

/-- The braid groups act on the values of a cable in a lasagna algebra. -/
theorem existsUnique_inTheory_action (A : Theory.{v} R N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    ∃! ρ : (∀ i, BraidGroup (k.1 i) × BraidGroup (k.2 i)) →*
        (∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d)ᵐᵒᵖ,
      ∀ b, IsSplit b → IsBraidMap.InTheory A T b (ρ (elements b)).unop := by
  choose B hB hBe using exists_isSplit_elements_eq (k := k)
  have hE (b : CableBraid k) : ∃! f, IsBraidMap.InTheory A T b f :=
    ⟨fun d => LinearEquiv.ofBijective (A.classMap T _ d) (bijective_classMap _ d),
      inTheory_iff_classMap.2 fun _ => rfl, fun _ h => funext fun d =>
        LinearEquiv.toLinearMap_injective (inTheory_iff_classMap.1 h d)⟩
  choose F hF hFu using hE
  have key (b : CableBraid k) (hb : IsSplit b) : F b = F (B (elements b)) := by
    obtain ⟨H, hH, -⟩ := exists_isHomotopy_of_elements_eq hb (hB _) (hBe (elements b)).symm
    exact hFu _ _ ((inTheory_iff_of_classValue_eq ((classValue_eq_iff _ _).2 ⟨H, hH⟩)).1 (hF b))
  refine ⟨MonoidHom.mk' (fun β => .op (F (B β))) fun β β' => ?_, fun b hb => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨c, θ, hθ, h0, h1, hm, hc⟩ := exists_runPath (B β) (B β')
    have hs : IsSplit c := fun ρ hρ a => by
      have hθρ := hm ρ hρ
      dsimp only
      rw [hc a ρ hρ, runPath]
      split_ifs with h
      · exact hB β (θ ρ) ⟨hθρ.1, h⟩ a
      · rw [← CablePerm.direction_onStrands (B β).perm a]
        exact hB β' (θ ρ - 1 / 2) ⟨by linarith, by linarith [hθρ.2]⟩ _
    have he : elements c = β * β' := by
      rw [elements_of_runPath hθ h0 h1 hm hc, hBe, hBe]
    rw [← MulOpposite.op_mul, ← he, ← key c hs]
    exact congrArg _ (hFu c _ (inTheory_mul_of_classValue_eq (hF _) (hF _)
      (perm_of_runPath h1 fun a => hc a 1 ⟨by norm_num, le_rfl⟩)
      (classValue_of_runPath hθ h0 h1 hm hc))).symm
  · exact (congrArg (IsBraidMap.InTheory A T b) (key b hb)).mp (hF b)
  · refine MonoidHom.ext fun β => MulOpposite.unop_injective (hFu _ _ ?_)
    simpa only [hBe] using hρ (B β) (hB β)

/-- **The braid groups act on the `gl_N` homology of a cable.** For exactly one action of the
product of the braid groups `Br_p × Br_n` of the similarly directed parallels of every component,
all braids that keep parallels of different directions apart act by the values of their elements. -/
theorem existsUnique_braidGroup_action {R : Type} [CommRing R] {N : ℕ}
    (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    ∃! ρ : (∀ i, BraidGroup (k.1 i) × BraidGroup (k.2 i)) →*
        (∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d)ᵐᵒᵖ,
      ∀ b, IsSplit b → IsBraidMap K T b (ρ (elements b)).unop :=
  existsUnique_inTheory_action K.1 T k

/-- **Every braid acts on the `gl_N` homology of a cable** by exactly one automorphism of every
bidegree, also if it winds parallels of different directions about each other. -/
theorem IsBraidMap.existsUnique {R : Type} [CommRing R] {N : ℕ}
    (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L) (b : CableBraid k) :
    ∃! f, IsBraidMap K T b f :=
  ⟨fun d => .ofBijective (K.1.classMap T _ d) (bijective_classMap _ d),
    inTheory_iff_classMap.2 fun _ => rfl, fun _ h => funext fun d =>
      LinearEquiv.toLinearMap_injective (inTheory_iff_classMap.1 h d)⟩

end FurtherNotions
