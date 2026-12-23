/-
The action of a quiver Hecke algebra on the thin ladders of two colours.
-/
import Canon.Lemmas.FoamCategories.Bending.HalfAction
import Canon.Lemmas.FoamCategories.Bending.ThinModel
import Canon.Lemmas.FoamCategories.Bending.WebCategory

/-!
# The action on thin ladders

If the quiver Hecke relations hold for the foams of thin ladders of two colours, then the foams
of diagrams give a linear functor on the words with the letters of `ν`, and so `R(ν)` acts on the
formal sum of their ladders.

* `FoamCat.ThinRelationsHold`: the hypothesis.
* `FoamCat.thinModel`: the images of words and arrows; `FoamCat.thinModel_map_mk`.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}

/-- The relations of `B` for `Q` hold for the foams between thin ladders that fit. -/
def ThinRelationsHold (k : Type u) [CommRing k] (n : ℕ) (L R : List ℕ)
    (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k) : Prop :=
  ∀ (a : ℤ × ℤ × ℤ) (x y : List (Fin 2)) (ρ : PreCell k (Fin 2) (HalfGen (Fin 2))),
    ρ ∈ halfRel k Q x y →
    ρ ∈ cells k (fun (_ : Fin 2) (a : Unit) => a) (fun _ => ()) HalfGen.dom HalfGen.cod () x y →
    WordFits n x a → FoamEq k n (thinLabels L R a) (thinWord n L x a) (thinWord n L y a)
      (thinFoam n L R k a (a + wordShift x) ρ) 0

variable {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k} {ν : Multiset (Fin 2)} (a : ℤ × ℤ × ℤ)

/-- Words with the same letters change the uprights alike. -/
theorem wordShift_eq_of_coe_eq {x y : List (Fin 2)} (h : (x : Multiset (Fin 2)) = y) :
    wordShift x = wordShift y :=
  ((Multiset.coe_eq_coe.1 h).map colourShift).sum_eq

/-- The ladder of a word with the letters of `ν`. -/
abbrev thinObj (k : Type u) [CommRing k] (n : ℕ) (L R : List ℕ) (a : ℤ × ℤ × ℤ) (y : WordOf ν) :
    WebsFrom k n (thinLabels L R a) :=
  ⟨thinWord n L y.1 a⟩

/-- The class of the foam of a combination of diagrams. -/
def thinClass (y z : WordOf ν) :
    ↥(cells k (fun (_ : Fin 2) (a : Unit) => a) (fun _ => ()) HalfGen.dom HalfGen.cod ()
      y.1 z.1) →ₗ[k] (thinObj k n L R a y ⟶ thinObj k n L R a z) where
  toFun m := WebsFrom.hom (thinFoam n L R k a (a + wordShift y.1) m.1) (thinFoam_mem m.2 rfl)
  map_add' _ _ := Hom₂.mk_congr (map_add _ _ _)
  map_smul' _ _ := Hom₂.mk_congr (map_smul _ _ _)

variable (hR : ThinRelationsHold k n L R Q)

/-- The images of the words with the letters of `ν` and of the arrows between them. -/
def thinModel (hR : ThinRelationsHold k n L R Q) (ν : Multiset (Fin 2)) :
    HalfModel Q ν (WebsFrom k n (thinLabels L R a)) where
  obj := thinObj k n L R a
  map y z := Submodule.liftQ _ (thinClass a y z) fun m hm =>
    WebsFrom.hom_eq_zero_iff.2 (thinFoam_eq_of_mem_ideal hR hm rfl)
  map_one y := Hom₂.mk_congr (map_one _)
  map_comp {y z t} f g := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk g
    refine Hom₂.mk_congr ((map_mul (thinFoam n L R k a (a + wordShift y.1)) m m').trans
      (congrArg (thinFoam n L R k a (a + wordShift y.1) m * ·) ?_))
    exact congrArg (fun s => thinFoam n L R k a (a + s) m')
      (wordShift_eq_of_coe_eq (z.2.trans y.2.symm)).symm

/-- The image of the class of a combination of diagrams. -/
theorem thinModel_map_mk {y z : WordOf ν} {m : PreCell k (Fin 2) (HalfGen (Fin 2))}
    (hm : m ∈ cells k (fun (_ : Fin 2) (a : Unit) => a) (fun _ => ()) HalfGen.dom HalfGen.cod ()
      y.1 z.1) :
    (thinModel a hR ν).map y z (Hom₂.mk _ m hm) =
      WebsFrom.hom (x := thinObj k n L R a y) (y := thinObj k n L R a z)
        (thinFoam n L R k a (a + wordShift y.1) m) (thinFoam_mem hm rfl) :=
  rfl

end FoamCat
