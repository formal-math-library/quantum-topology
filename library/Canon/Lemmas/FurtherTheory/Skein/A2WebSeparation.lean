/-
Two ways to tell A2 webs apart without the basis webs.
-/
import Canon.Skein.Spider.A2Spider
import Canon.Lemmas.Skein.Spider.A2.ClassicalModel
import Canon.Lemmas.WebCategory.Invariants
import Canon.Lemmas.WebCategory.Vanishing
import Mathlib.Data.ZMod.Basic

/-!
# Telling A2 webs apart

A product of weights on the pieces is a function on the spider over `ℤ/17` at `v = 2`, where
`[3] = 1` and `[2] = 11`.  The classical state sum shows that a web has no loop inside when one of
its coefficients is prime to three.

## Main results

* `FurtherTheory.A2WebSeparation.value_eq_of_homMk_eq`: the product of weights respects the spider.
* `FurtherTheory.A2WebSeparation.not_contains_loop`: a test for the absence of loops.
-/

namespace FurtherTheory.A2WebSeparation

open Skein Skein.A2 CategoryTheory PresentedBicategory PlanarWebSignature QuantumGroup

/-- The parameter `2` of `ℤ/17`. -/
def two : (ZMod 17)ˣ :=
  ⟨2, 9, by decide, by decide⟩

/-- A sink weighs `6` and every other piece `1`. -/
def weight : A2.signature.Piece → ZMod 17
  | .vertex e => if e = 1 then 1 else 6
  | _ => 1

/-- The product of the weights of the pieces. -/
def value : A2.signature.Diagram (ZMod 17) →ₐ[ZMod 17] ZMod 17 :=
  FreeAlgebra.lift (ZMod 17) fun x => weight x.2.1

/-- The value of a list of layers. -/
theorem value_layerProd (d : List A2.signature.Layer) :
    value (layerProd (ZMod 17) d) = (d.map fun x => weight x.2.1).prod := by
  rw [layerProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => by simp [value])

/-- The value of one layer. -/
theorem value_layer (l : List A2.signature.Colour) (p : A2.signature.Piece)
    (r : List A2.signature.Colour) : value (layer (ZMod 17) l p r) = weight p := by
  simp [value, layer]

/-- The product of weights respects isotopy and the three relations. -/
theorem value_eq_of_homMk_eq {s t : Spider two} {m m' : A2.signature.Diagram (ZMod 17)}
    {hm : m ∈ webSpan (ZMod 17) s.word t.word} {hm' : m' ∈ webSpan (ZMod 17) s.word t.word}
    (h : PlanarWebCategory.homMk (s := s) (t := t) m hm = PlanarWebCategory.homMk m' hm') :
    value m = value m' := by
  have hw : ∀ l r x, value (whisk (ZMod 17) l r x) = value x := fun l r x => by
    have : value.comp (whisk (ZMod 17) l r) = value :=
      FreeAlgebra.hom_ext (funext fun y => by simp [value])
    exact DFunLike.congr_fun this x
  refine sub_eq_zero.1 ?_
  rw [← map_sub]
  refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => by simp [ha, hb])
    (fun c a _ ha => by simp [ha]) (Hom₂.mk_eq_mk_iff.1 h)
  rintro x ⟨l, r, x', y', ρ, α, β, hρ, -, -, -, rfl⟩
  rw [map_mul, map_mul, hw]
  suffices value ρ = 0 by rw [this, mul_zero, zero_mul]
  have h₂ : qInt two 2 = 11 := by decide
  have h₃ : qInt two 3 = 1 := by decide
  rcases hρ with (⟨a, b, hab, rfl⟩ | hR) | ⟨p, g, q, g', r, -, -, rfl⟩
  · rw [map_sub, value_layerProd, value_layerProd, sub_eq_zero]
    cases hab <;> simp [weight, mul_comm]
  · cases hR with
    | loop e => simp [value_layerProd, loopLayers, weight, h₃]
    | bigon e =>
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        simp [value_layerProd, bigonLayers, weight, h₂] <;> decide
    | square e =>
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        simp [value_layerProd, value_layer, squareLayers, weight] <;> decide
  · simp [value, mul_comm]

/-- A web whose classical state sum has a coefficient prime to three contains no loop. -/
theorem not_contains_loop {t : List A2.signature.Colour} {d : A2.signature.Web [] t}
    {o : List (Fin 3)}
    (hd : ¬ (3 : ℤ) ∣ stateOp classicalModel.loc (layerProd ℤ d.1) (Finsupp.single [] 1) o)
    (e : ℤˣ) : ¬ Contains d (A2.loop e) := by
  rintro ⟨l, r, below, above, d', hb, -, he, hi⟩
  rw [PlanarWebCategory.stateOp_eq_of_homMk_eq (rel := fun _ _ => (∅ : Set _)) classicalModel
    (fun x y ρ hρ _ τ hτ => hρ.elim (fun h => classicalModel_isotopy h hτ) False.elim)
    (PlanarWebCategory.homMk_eq_of_isotopic (K := ℤ)
      (s := (⟨[]⟩ : PlanarWebCategory A2.signature fun _ _ => (∅ : Set _))) (t := ⟨t⟩) hi)
    (σ := ([] : List (Fin 3))) List.Forall₂.nil] at hd
  let N : Submodule ℤ (List (Fin 3) →₀ ℤ) :=
    LinearMap.range ((3 : ℤ) • LinearMap.id : (List (Fin 3) →₀ ℤ) →ₗ[ℤ] List (Fin 3) →₀ ℤ)
  have hsup : stateOp classicalModel.loc (layerProd ℤ below) (Finsupp.single [] 1) ∈
      Finsupp.supported ℤ ℤ (classicalModel.states (l ++ [] ++ r)) :=
    classicalModel.stateOp_mem (prod_mem_cells hb)
      (Finsupp.single_mem_supported ℤ 1 List.Forall₂.nil)
  have hloop : stateOp classicalModel.loc (layerProd ℤ (loopLayers e))
      (Finsupp.single [] 1) = Finsupp.single [] 3 := by
    have h0 : stateOp classicalModel.loc (layerProd ℤ (loopLayers e) - (3 : ℤ) • 1)
        (Finsupp.single [] 1) = 0 := by
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, loopLayers e), (-3, [])] [] (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      rcases Int.units_eq_one_or e with rfl | rfl <;> decide
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_smul, stateOp_one] at h0
    simpa using h0
  have hmid : stateOp classicalModel.loc (layerProd ℤ (whiskLayers l r (loopLayers e)))
      (stateOp classicalModel.loc (layerProd ℤ below) (Finsupp.single [] 1)) ∈ N :=
    map_mem_of_forall_single _ (fun τ hτ => by
      obtain ⟨pre, mid, post, rfl, h₁, h₂, h₃⟩ := classicalModel.exists_context hτ
      have := LinearMap.congr_fun (stateOp_whisk_comp_embed classicalModel.loc l r
        (classicalModel.length_eq h₁) (classicalModel.length_eq h₃)
        (layerProd ℤ (loopLayers e))) (Finsupp.single mid 1)
      obtain rfl := List.length_eq_zero_iff.1 (classicalModel.length_eq h₂)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, hloop, embed_single,
        show whisk ℤ l r (layerProd ℤ (loopLayers e)) = layerProd ℤ (whiskLayers l r (loopLayers e))
          from whisk_prod l r (loopLayers e)] at this
      exact ⟨Finsupp.single (pre ++ [] ++ post) 1, by simp at this ⊢; exact this.symm⟩) hsup
  obtain ⟨g, hg⟩ := hmid
  refine hd ?_
  rw [he, layerProd, List.map_append, List.map_append, List.prod_append, List.prod_append,
    stateOp_mul, stateOp_mul, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [show (List.map (FreeAlgebra.ι ℤ) (whiskLayers l r (A2.loop e).1)).prod =
    layerProd ℤ (whiskLayers l r (loopLayers e)) from rfl]
  erw [← hg]
  simp

end FurtherTheory.A2WebSeparation
