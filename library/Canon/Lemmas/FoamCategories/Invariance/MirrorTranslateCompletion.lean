/-
The translated mirror image on the completed categories of the Kac–Moody 2-category.
-/
import Canon.Lemmas.FoamCategories.Invariance.MirrorCompletion
import Canon.Lemmas.FoamCategories.Invariance.MirrorTranslateDivided

/-!
# The translated symmetry on the completed categories

For a weight `v` on which the coroots vanish, the mirror image followed by the translation by `v`
gives additive functors on the completed categories of shifted 1-morphisms, from `(λ, μ)` to
`(v - μ, v - λ)`, that turn composites round (`FoamCat.translatedMirrorData`).  A product of
divided powers with a shift goes to the product in the opposite order with the same shift
(`FoamCat.translatedDivPowIso`), and a morphism between two of them to the image of its entry
(`FoamCat.divEntry_translated_conj`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

open scoped Bicategory

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c c' : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] [Fact (IsBubbleCompatible α h Q c')]

/-- The translation of the weights keeps the degree of a generator. -/
theorem deg_translatedMirrorGen (C : QuantumGroup.CartanDatum I) {v : X}
    (hv : ∀ i, h i v = 0) (g : Gen I X (LeftGen I X)) :
    Gen.deg C h (leftDeg C h) (translatedMirrorGen α v g) = Gen.deg C h (leftDeg C h) g := by
  rw [← deg_mirrorGen (α := α) C g, translatedMirrorGen]
  rcases mirrorGen α g with _ | _ | _ | _ | _ | _ <;>
    simp [regionGen, Gen.reg, leftReg, Gen.deg, leftDeg, Gen.dot, Gen.cross, Gen.unit, Gen.counit,
      Gen.lunit, Gen.lcounit, Gen.extra, hv]

variable (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (v : X) (hv : ∀ i, h i v = 0)

include hv hQs in
/-- The generators and relations of `U` have the translated symmetry. -/
theorem isMirror_translated_fact :
    IsMirror k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)
      (relU α h Q c') (fun lam => v - lam) (translatedMirrorGen α v)
      (translatedMirrorSign α c c' v) :=
  isMirror_translated α h Q c c' v hv Fact.out Fact.out hQs

/-- The weight `v - a`, as an object of the translated mirror image. -/
abbrev translatedObj (a : U k α h Q c) : U k α h Q c' :=
  U.obj k α h Q c' (v - a.as)

/-- The 1-morphism of the reversed word between the translated objects. -/
abbrev translatedHom {a b : U k α h Q c} (f : a ⟶ b) :
    (translatedObj v b : U k α h Q c') ⟶ translatedObj v a :=
  reverseHom (act_sub_mirror v) f

/-- The linear map of the translated mirror image on 2-morphisms. -/
def translatedMirror {a b : U k α h Q c} {f g : a ⟶ b} :
    (f ⟶ g) →ₗ[k] ((translatedHom v f : (translatedObj v b : U k α h Q c') ⟶ translatedObj v a) ⟶
      translatedHom v g) :=
  (isMirror_translated_fact hQs v hv).homMap

/-- The translated mirror image keeps degrees. -/
theorem translatedMirror_mem_deg {a b : U k α h Q c} {f g : a ⟶ b} {n : ℤ} {x : f ⟶ g}
    (hx : x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n) :
    translatedMirror (c' := c') hQs v hv x ∈ (U.grading k α h Q c' C hα hQ0 hQ).deg
      (translatedHom v f) (translatedHom v g) n := by
  obtain ⟨m, hm, hmn, rfl⟩ := Hom₂.mem_degree_iff.1 hx
  exact Hom₂.mem_degree_iff.2 ⟨_,
    (isMirror_translated_fact (c := c) (c' := c') hQs v hv).mem_cells_of_eq
      (congrArg (v - ·) f.2) hm,
    mirrorCell_mem_homogeneousPart (deg_translatedMirrorGen C hv) hmn, rfl⟩

/-- The translated mirror image as a map of graded bicategories that reverses horizontal
composition. -/
def translatedMirrorData :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := U.grading k α h Q c' C hα hQ0 hQ
    GradedMirror (U k α h Q c) (U k α h Q c') :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  letI := U.grading k α h Q c' C hα hQ0 hQ
  { obj := translatedObj v
    hom := fun f => translatedHom v f
    hom_comp := fun f g => reverseHom_comp (act_sub_mirror v) f g
    map := (translatedMirror hQs v hv).toAddMonoidHom
    map_id := fun f => (isMirror_translated_fact hQs v hv).homMap_id f
    map_comp := fun x y => (isMirror_translated_fact hQs v hv).homMap_comp x y
    map_whiskerLeft := fun p _ _ x =>
      (isMirror_translated_fact hQs v hv).homMap_whiskerLeft p x
    map_whiskerRight := fun x p =>
      (isMirror_translated_fact hQs v hv).homMap_whiskerRight x p
    map_mem := fun hx => translatedMirror_mem_deg C hα hQ0 hQ hQs v hv hx }

variable (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)

/-- The translated mirror image of the 1-morphism of a sequence. -/
theorem reverseHom_sub_word :
    (reverseHom (act_sub_mirror v) (U.word k α h Q c w lam mu hw) :
      U.obj k α h Q c' (v - mu) ⟶ U.obj k α h Q c' (v - lam)) =
      U.word k α h Q c' w.reverse (v - mu) (v - lam) (sub_add_wtDiv_reverse hw) :=
  Subtype.ext (plainWord_reverse w).symm

/-- The translated mirror image of a product of divided powers with a shift is the product of the
reversed sequence with the same shift. -/
def translatedDivPowIso (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := U.grading k α h Q c' C hα hQ0 hQ
    ((translatedMirrorData C hα hQ0 hQ hQs v hv).completed
        (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c mu))).obj
        (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t) ≅
      U.divPowObj k α h Q c' C hα hQ0 hQ w.reverse (v - mu) (v - lam)
        (sub_add_wtDiv_reverse hw) t :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  letI := U.grading k α h Q c' C hα hQ0 hQ
  (translatedMirrorData C hα hQ0 hQ hQs v hv).completedIdemIso
    (he := U.divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)
    (he' := U.divIdem_comp_self k α h Q c' hQ0 w.reverse (v - mu) (v - lam)
      (sub_add_wtDiv_reverse hw))
    (hd' := U.divIdem_mem_deg k α h Q c' C hα hQ0 hQ w.reverse (v - mu) (v - lam)
      (sub_add_wtDiv_reverse hw))
    (reverseHom_sub_word v w lam mu hw) (by rw [divShift_reverse])
    (homMap_translated_divIdem_absorb (isMirror_translated_fact hQs v hv) hv Fact.out Fact.out
      hQs hQ0 hw rfl).1
    (homMap_translated_divIdem_absorb (isMirror_translated_fact hQs v hv) hv Fact.out Fact.out
      hQs hQ0 hw rfl).2

variable {w lam mu hw} {w' : List (ℤˣ × I × ℕ)} {hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu}
  {t t' : ℤ}

/-- The entry of the translated mirror image of a morphism between products of divided
powers. -/
theorem divEntry_translated_conj
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t') :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := U.grading k α h Q c' C hα hQ0 hQ
    divEntry ((translatedDivPowIso C hα hQ0 hQ hQs v hv w lam mu hw t).inv ≫
        ((translatedMirrorData C hα hQ0 hQ hQs v hv).completed
          (Shifted.mk (U.obj k α h Q c lam)) (Shifted.mk (U.obj k α h Q c mu))).map φ ≫
          (translatedDivPowIso C hα hQ0 hQ hQs v hv w' lam mu hw' t').hom) =
      eqToHom (reverseHom_sub_word (c' := c') v w lam mu hw).symm ≫
        (translatedMirrorData C hα hQ0 hQ hQs v hv).map (divEntry φ) ≫
        eqToHom (reverseHom_sub_word v w' lam mu hw') ≫
          U.divIdem k α h Q c' w'.reverse (v - mu) (v - lam) (sub_add_wtDiv_reverse hw') := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := U.grading k α h Q c' C hα hQ0 hQ
  exact GradedMirror.singleEntry_completedIdemIso_conj _ _ _ _ _ _ _ _ _ φ

end FoamCat

end
