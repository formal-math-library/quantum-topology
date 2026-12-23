/-
Divided powers at an extremal weight, in the hom category modulo the killed weights.
-/
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.FoamCategories.Invariance.ClosedDegree
import Canon.Lemmas.FoamCategories.Invariance.Extremal
import Canon.Lemmas.FoamCategories.Invariance.KilledWeights

/-!
# Single terms modulo killed weights

A product of divided powers with the multiplicity of `1_λ` in the completed hom category modulo
the killed weights is isomorphic to `1_λ` there, and so in every 2-representation that is zero on
them.

## Main results

* `FoamCat.isTriangular_shiftObj`, `FoamCat.isTriangular_killed`: the shifts of `1_λ` form a
  triangular family in the quotient.
* `FoamCat.id_killed_eq_zero_of_unit`: if `1_λ` is killed, so is every endomorphism 1-morphism.
* `FoamCat.nonempty_killed_iso_of_wordMultiplicity`: the isomorphism.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Idempotents

universe u v w

namespace FoamCat

section Generic

variable {K : Type w} [Field K] {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear K (a ⟶ b)] [Grading B]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : K) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)

/-- The completed categories of shifted 1-morphisms are linear. -/
@[instance_reducible]
noncomputable def completedHomLinear (a b : Shifted B) : Linear K (Karoubi (Mat_ (a ⟶ b))) :=
  letI := Shifted.homLinear hdeg a b
  letI := Mat_.entrywiseLinear (C := a ⟶ b) (k := K)
  Karoubi.linear K

/-- Under a full linear functor the shifts of a 1-morphism without endomorphisms of negative
degree, all of whose endomorphisms of degree zero are scalars, form a triangular family. -/
theorem isTriangular_shiftObj
    {a b : B} {f : a ⟶ b} {D : Type*} [Category D] [Preadditive D] [Linear K D]
    (G : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) ⥤ D) [G.Full] [G.Additive]
    (hG : letI := completedHomLinear hdeg (Shifted.mk a) (Shifted.mk b); G.Linear K)
    (hneg : ∀ n < 0, ∀ x ∈ Grading.deg f f n, x = 0)
    (hscalar : ∀ x ∈ Grading.deg f f 0, ∃ r : K, x = r • 𝟙 f) :
    IsTriangular K fun s : ℤ => G.obj (Shifted.shiftObj f s) := by
  let _ := completedHomLinear hdeg (Shifted.mk a) (Shifted.mk b)
  have := hG
  constructor
  · intro s t hst φ
    obtain ⟨g, rfl⟩ := G.map_surjective φ
    have hg : (g.f PUnit.unit PUnit.unit).1 = 0 :=
      hneg (s - t) (by omega) _ (g.f PUnit.unit PUnit.unit).2
    rw [show g = 0 from Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun _ _ => Subtype.ext hg),
      Functor.map_zero]
  · intro s φ
    obtain ⟨g, rfl⟩ := G.map_surjective φ
    obtain ⟨r, hr⟩ := hscalar _ (Grading.mem_of_eq (sub_self s) (g.f PUnit.unit PUnit.unit).2)
    refine ⟨r, ?_⟩
    rw [show g = r • 𝟙 _ from Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun _ _ => Subtype.ext hr),
      Functor.map_smul, CategoryTheory.Functor.map_id]

end Generic

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}

/-- The completed hom categories of the categorified quantum group are linear. -/
@[instance_reducible]
noncomputable def completedLinear (a b : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Linear k (Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b)))) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  completedHomLinear (B := U k α h Q c)
    (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) _ _

variable (bad : Set X) {lam : X}

/-- If the identity 1-morphism of a weight is killed, so is every endomorphism 1-morphism. -/
theorem id_killed_eq_zero_of_unit :
    letI := U.grading k α h Q c C hα hQ0 hQ
    𝟙 ((killedFunctor (k := k) (α := α) (h := h) (Q := Q) (c := c) bad lam lam).obj
      (Shifted.shiftObj (𝟙 (U.obj k α h Q c lam)) 0)) = 0 →
      ∀ P, 𝟙 ((killedFunctor (k := k) (α := α) (h := h) (Q := Q) (c := c) bad lam lam).obj P) =
        0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro h0 P
  refine id_map_eq_zero_of_isSumRetract (killedFunctor bad lam lam)
    (Shifted.isSumRetract_shiftObj P) fun x => ?_
  let e₀ : karComp (Shifted.shiftObj x.1 x.2) (Shifted.shiftObj (𝟙 (U.obj k α h Q c lam)) 0) ≅
      Shifted.shiftObj (x.1 ≫ 𝟙 (U.obj k α h Q c lam)) (x.2 + 0) :=
    karOfIdemComp _ _ _ _ _ _ ≪≫ karOfIdemIso _ _ (𝟙 _) (𝟙 _)
      (Subtype.ext (show 𝟙 _ ≫ 𝟙 _ = hcomp₂B (𝟙 x.1) (𝟙 (𝟙 (U.obj k α h Q c lam))) by
        rw [hcomp₂_idB, Category.id_comp])) (Category.id_comp _)
  let e := eqToIso (congrArg₂ (fun f t => Shifted.shiftObj f t) (Category.comp_id x.1).symm
    (add_zero x.2).symm) ≪≫ e₀.symm
  refine id_map_eq_zero_of_iso (killedFunctor bad lam lam) e ?_
  have := congrArg (killedWhiskerLeft bad (Shifted.shiftObj x.1 x.2)).map h0
  rwa [CategoryTheory.Functor.map_id, Functor.map_zero] at this

variable (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
include hQsymm ht

/-- The shifts of the identity 1-morphism form a triangular family modulo the killed weights. -/
theorem isTriangular_killed :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam lam
    IsTriangular k fun s : ℤ => (killedFunctor bad lam lam).obj
      (Shifted.shiftObj (𝟙 (U.obj k α h Q c lam)) s) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam lam
  exact isTriangular_shiftObj (B := U k α h Q c)
    (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx) (killedFunctor bad lam lam)
    (inferInstanceAs (Functor.Linear k (objectQuotientFunctor _)))
    (fun n hn x hx => eq_zero_of_mem_deg_id_of_neg C hα hQ0 hQ hQsymm ht hn x hx)
    (fun x hx => exists_smul_id_of_mem_deg_zero C hα hQ0 hQ hQsymm ht x hx)

/-- **Single terms, modulo killed weights.**  To show that the divided powers of `w` become
`1_λ`, it is enough to compute, assuming that `1_λ` is not killed, that the plain sequence of `w`
has the multiplicity `∏ [n]!` over the exponents of `w`. -/
theorem nonempty_killed_iso_of_wordMultiplicity (w : List (ℤˣ × I × ℕ))
    (hw : lam + QuantumGroup.Udot.wtDiv α w = lam)
    (hmult : letI := U.grading k α h Q c C hα hQ0 hQ
      (∀ t, 𝟙 (unitImage (idKaroubi (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c))
        (Shifted.mk (U.obj k α h Q c lam)) ⋙ killedFunctor bad lam lam) t) ≠ 0) →
      WordMultiplicity (idKaroubi (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c))
          (Shifted.mk (U.obj k α h Q c lam)) ⋙ killedFunctor bad lam lam) (plainWord w)
        (w.map fun l => QuantumGroup.qFactorial (colourVar C l.2.1) l.2.2).prod) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty ((killedFunctor bad lam lam).obj
        (U.divPowObj k α h Q c C hα hQ0 hQ w lam lam hw 0) ≅
      (killedFunctor bad lam lam).obj (Shifted.shiftObj (𝟙 (U.obj k α h Q c lam)) 0)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam lam
  have hzero := id_killed_eq_zero_of_unit (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα)
    (hQ0 := hQ0) (hQ := hQ) (lam := lam) bad
  by_cases hz : 𝟙 ((killedFunctor (k := k) (α := α) (h := h) (Q := Q) (c := c) bad lam lam).obj
      (Shifted.shiftObj (𝟙 (U.obj k α h Q c lam)) 0)) = 0
  · exact ⟨⟨0, 0, by simp [hzero hz], by simp [hzero hz]⟩⟩
  refine nonempty_iso_of_wordMultiplicity (killedFunctor bad lam lam)
    (fun a => killedShift (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ) bad lam lam a)
    (fun a s f p hp hd => eqToIso (congrArg (fun t => (killedFunctor bad lam lam).obj
      (Shifted.idemObj f t p hp hd)) (add_comm s a)))
    (isTriangular_killed bad hQsymm ht) w hw (hmult fun t e => hz ?_)
  have e' := congrArg
    (killedShift (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ) bad lam lam (-t)).map e
  rw [CategoryTheory.Functor.map_id, Functor.map_zero] at e'
  exact id_map_eq_zero_of_iso (𝟭 _) (eqToIso (congrArg (fun s => (killedFunctor bad lam lam).obj
    (Shifted.shiftObj (𝟙 (U.obj k α h Q c lam)) s)) (add_neg_cancel t).symm)) e'

end FoamCat
