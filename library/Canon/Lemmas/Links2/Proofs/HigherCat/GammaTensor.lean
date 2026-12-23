/-
The tensor product of arrows in a family of Γ-categories and the official tensor product.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaPoints
import Canon.Lemmas.Links2.Proofs.HigherCat.GammaFibred
import Canon.Published3.HigherCat.GammaTensor

/-!
# The tensor product in a family of Γ-categories

In a family `P` of special Γ-categories over a category `K` the proofs give every finite family
`X` of objects of `P(⟨1⟩, n)` a total, and they give two arrows `f` and `g` between totals a
tensor product `HigherCat.GammaFibred.Fam.tenHom f g`, an arrow between the totals of the
concatenated families.  The total of a concatenation is the official tensor product
`Published3.GammaCategory.tensor` of the two totals, up to an isomorphism, and under these
isomorphisms `tenHom f g` is the official tensor product of the arrows `f` and `g`.

## Main results

* `Published2.Links.GammaFibred.tensorTotalIso`: the isomorphism.
* `Published2.Links.GammaFibred.tensor_map_comp_tensorTotalIso`: the tensor products of arrows
  agree.
-/

universe u

open CategoryTheory CategoryTheory.Prod HigherCat HigherCat.GammaFibred HigherCat.GammaFibred.Fam
open Published3

namespace Published2.Links.GammaFibred

section Push

variable {B : Type} [Category.{0} B] {P : B ⥤ Cat.{u, u}} {c d : B}

/-- A cocartesian arrow is the push along its base followed by an isomorphism of the fibre. -/
theorem exists_push_comp_vert (t : c ⟶ d) {z : P.obj c} {w : P.obj d}
    {p : (⟨c, z⟩ : Grothendieck P) ⟶ ⟨d, w⟩} (hb : p.base = t) (hp : IsCocart p) :
    ∃ v : (P.map t).toFunctor.obj z ≅ w, GammaFibred.push t z ≫ vert v.hom = p := by
  obtain ⟨h, h₁, h₂⟩ := exists_factor (isCocart_push t z) p (𝟙 d)
    (hb.trans (Category.comp_id t).symm)
  obtain ⟨v, rfl⟩ := exists_vert_eq h h₁
  have : IsIso v := (isCocart_vert_iff v).1
    ((isCocart_push t z).of_comp (by rw [h₂]; exact hp))
  exact ⟨asIso v, h₂⟩

end Push

/-- A commutative square with isomorphisms as two of its sides, extended along isomorphisms. -/
theorem comp_trans_symm_hom {C : Type*} [Category* C] {A A' B B' D D' : C} {i : A ≅ B}
    {i' : A' ≅ B'} {a : A ⟶ A'} {b : B ⟶ B'} (h : a ≫ i'.hom = i.hom ≫ b) (m : D ⟶ B) [IsIso m]
    (m' : D' ⟶ B') [IsIso m'] :
    a ≫ (i' ≪≫ (asIso m').symm).hom = (i ≪≫ (asIso m).symm).hom ≫ m ≫ b ≫ inv m' := by
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id_assoc]
  rw [reassoc_of% h]

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P) {n : K}

/-- The two elements of `⟨2⟩` as a decomposition of the fold map. -/
def splitFold : GammaSplit (SegalGamma.segalMorphism 2 0) (SegalGamma.segalMorphism 2 1)
    (SegalGamma.foldMorphism 2) :=
  GammaSplit.ofValues (by decide)

variable (P) in
/-- The Γ-category at `n` of a family of Γ-categories. -/
abbrev fibre (n : K) : SegalGamma ⥤ Cat.{u, u} := Prod.sectL SegalGamma n ⋙ P

include hP in
/-- The Γ-categories of the family are special. -/
theorem segalDiagram (n : K) : SegalDiagram (fibre P n) := fun k => hP k n

variable (x y : P.obj (((1 : ℕ) : SegalGamma), n))

/-- The images of the lift of a pair of objects under the two Segal morphisms are these objects. -/
noncomputable def entryIso (a : Fin 2) :
    (P.map (hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 n))).toFunctor.obj
      ((pair x y).exists_lift hP).choose ≅ (pair x y).obj a :=
  (exists_push_comp_vert (hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 n))
    ((pair x y).proj_base hP a) ((pair x y).isCocart_proj hP a)).choose

/-- The entries of the lift of a pair in the category of elements are the pushes along the Segal
morphisms followed by these isomorphisms. -/
theorem push_entryIso (a : Fin 2) :
    GammaFibred.push (hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 n))
      ((pair x y).exists_lift hP).choose ≫ vert (entryIso hP x y a).hom = (pair x y).proj hP a :=
  (exists_push_comp_vert (hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 n))
    ((pair x y).proj_base hP a) ((pair x y).isCocart_proj hP a)).choose_spec

/-- **The total of a pair** of objects is their official tensor product. -/
noncomputable def pairTotalIso :
    (GammaCategory.tensor (hasSegalEquivalences_iff.1 hP n)).obj (x, y) ≅ (pair x y).total hP :=
  (segalDiagram hP n).foldIso splitFold (entryIso hP x y 0).symm (entryIso hP x y 1).symm

variable {x y} {x' y' : P.obj (((1 : ℕ) : SegalGamma), n)} (f : x ⟶ x') (g : y ⟶ y')

/-- The isomorphism of the total of a pair with the official tensor product is natural: the arrow
of totals of a pair of arrows is their official tensor product. -/
theorem tensor_map_comp_pairTotalIso :
    (GammaCategory.tensor (hasSegalEquivalences_iff.1 hP n)).map (f ×ₘ g) ≫ (pairTotalIso hP x' y').hom =
      (pairTotalIso hP x y).hom ≫ pairHom hP f g := by
  -- the arrow of lifts of the pair of arrows lies in the fibre over `⟨2⟩`
  obtain ⟨φ, hφ⟩ : ∃ φ : ((pair x y).exists_lift hP).choose ⟶
      ((pair x' y').exists_lift hP).choose,
      vert φ = pairArr hP (vert f) (vert g) (vert_base f) (vert_base g) :=
    exists_vert_eq _ (entrywise_base hP (x := (pair x y).obj) (y := (pair x' y').obj) _ _)
  have hpair : pairHom hP f g =
      (gammaPr (fibre P n) (SegalGamma.foldMorphism 2)).map φ := by
    refine vert_injective ?_
    rw [pairHom, vert_totalHom]
    refine (onTotal_unique hP _ rfl ?_).symm
    rw [← hφ]
    exact vert_push _ φ
  -- its images under the two Segal morphisms are the two arrows
  have hentry : ∀ (a : Fin 2) (u : (pair x y).obj a ⟶ (pair x' y').obj a),
      pairEntry (vert f) (vert g) a = vert u →
      (P.map (hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 n))).toFunctor.map φ ≫
        (entryIso hP x' y' a).hom = (entryIso hP x y a).hom ≫ u := by
    intro a u hu
    refine vert_injective (hom_ext_of_isCocart (isCocart_push _ _) rfl ?_)
    rw [vert_comp, vert_comp, ← Category.assoc, ← Category.assoc, vert_push, push_entryIso,
      Category.assoc, push_entryIso, hφ, ← hu]
    exact pairArr_proj hP _ _ _ _ a
  have hinv : ∀ (a : Fin 2) (u : (pair x y).obj a ⟶ (pair x' y').obj a),
      pairEntry (vert f) (vert g) a = vert u →
      u ≫ (entryIso hP x' y' a).inv = (entryIso hP x y a).inv ≫
        (P.map (hom₂ (SegalGamma.segalMorphism 2 a) (𝟙 n))).toFunctor.map φ := by
    intro a u hu
    rw [Iso.comp_inv_eq, Category.assoc, hentry a u hu, Iso.inv_hom_id_assoc]
  rw [hpair]
  refine ((segalDiagram hP n).map_comp_fold splitFold f g _ _).trans
    (Eq.trans ?_ ((segalDiagram hP n).fold_comp_map splitFold _ _ φ).symm)
  exact congrArg₂ ((segalDiagram hP n).fold splitFold) (hinv 0 f rfl) (hinv 1 g rfl)

variable (X Y : GammaFibred.Fam P n) {X' Y' : GammaFibred.Fam P n}

/-- **The total of a concatenation** of two families is the official tensor product of the totals
of the two families. -/
noncomputable def tensorTotalIso :
    (GammaCategory.tensor (hasSegalEquivalences_iff.1 hP n)).obj (X.total hP, Y.total hP) ≅ (X.append Y).total hP :=
  pairTotalIso hP (X.total hP) (Y.total hP) ≪≫ (asIso (mergeHom hP X Y)).symm

variable {X Y}

/-- **The tensor product of two arrows of totals** in the proofs is their official tensor product,
under the isomorphisms of the totals of the concatenations with the official tensor products. -/
theorem tensor_map_comp_tensorTotalIso (f : X.total hP ⟶ X'.total hP)
    (g : Y.total hP ⟶ Y'.total hP) :
    (GammaCategory.tensor (hasSegalEquivalences_iff.1 hP n)).map (f ×ₘ g) ≫ (tensorTotalIso hP X' Y').hom =
      (tensorTotalIso hP X Y).hom ≫ tenHom hP f g :=
  comp_trans_symm_hom (C := P.obj (((1 : ℕ) : SegalGamma), n))
    (tensor_map_comp_pairTotalIso hP f g) (mergeHom hP X Y) (mergeHom hP X' Y')

end Published2.Links.GammaFibred
