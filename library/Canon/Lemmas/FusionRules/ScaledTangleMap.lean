import Canon.FusionRules.Cabling
import Canon.FusionRules.TrivialLabel
import Canon.Lemmas.FusionRules.GroupHomSystem
import Canon.Lemmas.FusionRules.TangleWeight

/-!
# Tangles acting by scalars on the lines of a group

Let `χ` be a function of elementary tangles with labels in a commutative group `G`, with values
in a field `k`. A word of elementary tangles from a row `r` to a row `r'` then acts on the lines
`W^x_r` of the Hom system of `G` by the product of the values of `χ` over the word. Each axiom of
a reduced tangle functor for these maps is an equation of scalars: the cabling axiom follows if
a ribbon replaced by parallel copies labelled `l` gives the same scalar as the ribbon labelled by
the product of `l`, the trivial label axiom if the ribbons labelled `1` do not count, and
tensoriality if the scalars of two words side by side multiply.

## Main definitions

* `FusionRules.TangleWord.scalar χ w`: the product of the values of `χ` over a word `w`.
* `FusionRules.scaledTangleMap χ w x`: the map `W^x_r → W^x_{r'}` of the lines of a commutative
  group that multiplies by it.
-/

open scoped DirectSum TensorProduct

namespace FusionRules

universe u u'

variable {k : Type*} [Field k]

namespace TangleWord

variable {M : Type u} {dual : M → M}

/-- The product of the values of a function `χ` of elementary tangles over a word. -/
def scalar (χ : TangleLetter M → k) {r r' : List M} (w : TangleWord dual r r') : k :=
  (w.1.map fun t => χ t.2.1).prod

/-- The scalar of a word is that of its first letter times that of the rest. -/
theorem scalar_cons (χ : TangleLetter M → k) (p : List M) (g : TangleLetter M) (s : List M)
    {r r' r'' : List M} (h : r = p ++ g.bottom dual ++ s) (h' : r' = p ++ g.top dual ++ s)
    (w : TangleWord dual r' r'') : (cons p g s h h' w).scalar χ = χ g * w.scalar χ :=
  List.prod_cons

/-- The scalar of one word above another is the product of the scalars. -/
theorem scalar_comp (χ : TangleLetter M → k) {r r' r'' : List M} (w : TangleWord dual r r')
    (v : TangleWord dual r' r'') : (w.comp v).scalar χ = w.scalar χ * v.scalar χ := by
  change ((w.1 ++ v.1).map _).prod = _
  rw [List.map_append, List.prod_append]
  rfl

/-- Parallel strands beside a word do not change its scalar. -/
theorem scalar_whisker (χ : TangleLetter M → k) (p s : List M) {d c r r' : List M}
    (w : TangleWord dual d c) (h : r = p ++ d ++ s) (h' : r' = p ++ c ++ s) :
    (w.whisker p s h h').scalar χ = w.scalar χ := by
  change ((w.1.map _).map _).prod = _
  rw [List.map_map]
  rfl

/-- The scalar of a word with changed labels. -/
theorem scalar_map {N : Type u'} {dual' : N → N} (χ : TangleLetter N → k) (f : M → N)
    (hf : ∀ a, f (dual a) = dual' (f a)) {r r' : List M} (w : TangleWord dual r r') :
    (w.map f hf).scalar χ = w.scalar fun g => χ (g.map f) := by
  change ((w.1.map _).map _).prod = _
  rw [List.map_map]
  rfl

end TangleWord

namespace SatisfiesCabling

open TangleWord

variable {M : Type u} {N : Type u'} {dual : M → M} {dual' : N → N}

/-- The scalar of a word in which every strand is replaced by a row of parallel strands is the
product over the word of the scalars of the cabled elementary tangles. -/
theorem scalar_cable (χ : TangleLetter N → k) (f : M → List N)
    (hf : ∀ a, f (dual a) = dualRow dual' (f a)) {r r' : List M} (w : TangleWord dual r r') :
    (cable f hf w).scalar χ = w.scalar fun g => (cableLetter f hf g).scalar χ := by
  obtain ⟨l, hl⟩ := w
  change ((l.flatMap fun t => ((cableLetter f hf t.2.1).whisker (t.1.flatMap f)
    (t.2.2.flatMap f) rfl rfl).1).map fun t => χ t.2.1).prod =
      (l.map fun t => (cableLetter f hf t.2.1).scalar χ).prod
  clear hl
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons,
      ← scalar_whisker χ (t.1.flatMap f) (t.2.2.flatMap f) (cableLetter f hf t.2.1) rfl rfl]
    rfl

/-- The element of a perfect pairing `B` of `V` and `V'` that corresponds to the identity of `V` is
the element `c` of `V ⊗ V'` whose contraction with every vector `w` of `V` is `w`. -/
theorem dualElement_eq {V V' : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup V'] [Module k V'] (B : V →ₗ[k] V' →ₗ[k] k) [B.IsPerfPair] (c : V ⊗[k] V')
    (hc : ∀ w, TensorProduct.rid k V (LinearMap.lTensor V (B w) c) = w) : dualElement B = c := by
  have e : ∀ (d : V ⊗[k] Module.Dual k V) (w : V),
      TensorProduct.rid k V (LinearMap.lTensor V (LinearMap.applyₗ w) d) =
        dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V) d) w := fun d w => by
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul v f => simp
    | add a b ha hb => simp [ha, hb]
  have h1 : dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V)
      (LinearMap.lTensor V B.flip.toPerfPair.toLinearMap c)) = LinearMap.id :=
    LinearMap.ext fun w => by
      rw [← e, ← LinearMap.lTensor_comp_apply]
      exact hc w
  have h2 : dualTensorHom k V V (TensorProduct.comm k V (Module.Dual k V) (coevaluation k V 1)) =
      LinearMap.id := LinearMap.ext fun w => by
    rw [coevaluation_apply_one]
    simp only [map_sum, TensorProduct.comm_tmul, LinearMap.sum_apply, dualTensorHom_apply,
      Module.Basis.coord_apply, LinearMap.id_apply]
    exact (Module.Basis.ofVectorSpace k V).sum_repr w
  have h3 : LinearMap.lTensor V B.flip.toPerfPair.toLinearMap c = coevaluation k V 1 :=
    (TensorProduct.comm k V (Module.Dual k V)).injective
      ((dualTensorHomEquiv k V V).injective (h1.trans h2.symm))
  exact (congrArg (LinearEquiv.lTensor V B.flip.toPerfPair.symm) h3).symm.trans
    ((LinearEquiv.lTensor V B.flip.toPerfPair).symm_apply_apply c)

end SatisfiesCabling

/-- The scalar of a word without its marked ribbons is the product over the word of the values at
the elementary tangles without marked strands. -/
theorem DeletesTrivialLabel.scalar_erase {M : Type u} {dual : M → M} (χ : TangleLetter M → k)
    {r r' : List (Option M)} (D : TangleWord (Option.map dual) r r') :
    (erase D).scalar χ = D.scalar fun g => ((eraseLetter g).map χ).getD 1 := by
  obtain ⟨l, hl⟩ := D
  change ((l.filterMap fun t => (eraseLetter t.2.1).map fun g =>
    (t.1.reduceOption, g, t.2.2.reduceOption)).map fun t => χ t.2.1).prod =
      (l.map fun t => ((eraseLetter t.2.1).map χ).getD 1).prod
  clear hl
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    cases h : eraseLetter t.2.1 with
    | none =>
      rw [List.filterMap_cons_none (by simp [h])]
      exact (one_mul _).symm
    | some g =>
      rw [List.filterMap_cons_some (b := (t.1.reduceOption, g, t.2.2.reduceOption)) (by simp [h]),
        List.map_cons, List.prod_cons]
      rfl

section Group

variable {G : Type} [CommGroup G]

/-- The map `W^x_r → W^x_{r'}` between the lines of a commutative group `G` given by a word `w`
of elementary tangles from `r` to `r'` with labels in `G`, where `â = a⁻¹`, and a function `χ` of
elementary tangles: the multiplication by the product of the values of `χ` over `w`. -/
noncomputable def scaledTangleMap (χ : TangleLetter G → k) {r r' : List G}
    (w : TangleWord (fun a : G => a⁻¹) r r') (x : G) : vecSpace k G x r →ₗ[k] vecSpace k G x r' :=
  w.scalar χ • (Line.congr (by rw [w.prod_eq])).toLinearMap

/-- The map `scaledTangleMap χ w x` multiplies the scalar that a vector is by the scalar of `w`. -/
theorem val_scaledTangleMap (χ : TangleLetter G → k) {r r' : List G}
    (w : TangleWord (fun a : G => a⁻¹) r r') (x : G) (v : vecSpace k G x r) :
    Line.val (x = r'.prod) (scaledTangleMap χ w x v) = w.scalar χ * Line.val (x = r.prod) v :=
  rfl

/-- The map `vecTangleMap β w x` is the map for the weights of the elementary tangles. -/
theorem scaledTangleMap_weight (β : G → G → k) {r r' : List G}
    (w : TangleWord (fun a : G => a⁻¹) r r') (x : G) :
    scaledTangleMap (TangleLetter.weight β) w x = vecTangleMap β w x :=
  rfl

namespace SatisfiesCabling

/-- The product of the dual of a row is the inverse of the product of the row. -/
theorem prod_dualRow (l : List G) : (dualRow (fun a : G => a⁻¹) l).prod = l.prod⁻¹ := by
  simp [dualRow, List.prod_reverse, List.prod_inv]

end SatisfiesCabling

namespace DeletesTrivialLabel

/-- The label `1` in place of the mark is compatible with inverses. -/
theorem getD_map_inv (a : Option G) :
    (Option.map (fun a : G => a⁻¹) a).getD 1 = (a.getD 1)⁻¹ := by
  cases a <;> simp

end DeletesTrivialLabel

end Group

end FusionRules
