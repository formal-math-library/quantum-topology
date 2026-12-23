import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.HigherCat.WeakEquivalence
import Canon.InfinityCat.FibrewisePower.Maps
import Canon.Lemmas.HigherCat.HomotopyClass
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.LeftStraighten.Deformation
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Powers

/-!
# Powers of left fibrations and homotopies over the base

The simplicial category of left fibrations over `S` has powers by simplices, the fibrewise powers,
and so has each full subcategory closed under them.  A map with an inverse over the base up to
homotopies over constant paths gives an invertible edge of the coherent nerve.

## Main definitions and results

* `SSet.LFib.fibrewiseWeakEquivalences S`: weak homotopy equivalences on every fibre.
* `SSet.LFib.powers Q hQ`: the powers in a full subcategory.
* `SSet.LFib.isInvertibleEdge_of_inverse_over`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SimplicialCategory InfinityCat

noncomputable section

namespace SSet.LFib

variable (S : SSet.{u})

/-- The maps of left fibrations over `S` that are weak homotopy equivalences on every fibre. -/
def fibrewiseWeakEquivalences : MorphismProperty (LFib S) := fun X Y f => ∀ b : S _⦋0⦌,
  HigherCat.IsWeakEquivalence (pullback.map X.obj.hom (SSet.const (X := Δ[0]) b) Y.obj.hom
    (SSet.const b) f.hom.left (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Over.w f.hom).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

variable {S}

/-- The power of a left fibration by a simplex. -/
def power (X : LFib S) (m : SimplexCategory) : LFib S :=
  ⟨fibrewisePower (stdSimplex.obj m) X.obj, fibrewisePower.leftFibrations_hom X.property _⟩

/-- The evaluation of a power, as a simplex of maps over the base. -/
def powerEval (X : LFib S) (m : SimplexCategory) :
    (overSHom (power X m).obj X.obj).obj (op m) :=
  overSHomOfMap ((β_ _ _).hom ≫ fibrewisePower.ev (stdSimplex.obj m) X.obj)
    ((Category.assoc _ _ _).trans ((congrArg ((β_ _ _).hom ≫ ·) (fibrewisePower.ev_hom _ _)).trans
      (braiding_hom_snd_assoc _ _ _)))

/-- The map out of a product that a simplex of maps gives stays over the base. -/
theorem braiding_overSHomToMap_comp {T X : Over S} {m : SimplexCategory}
    (a : (overSHom T X).obj (op m)) :
    ((β_ (stdSimplex.obj m) T.left).hom ≫ overSHomToMap a) ≫ X.hom = snd _ _ ≫ T.hom := by
  ext c z
  exact ConcreteCategory.congr_hom (a.2 c (stdSimplex.objEquiv z.1).op) z.2

/-- Every simplex of maps over the base is evaluated from a map into the power. -/
theorem exists_lift_powerEval {T X : Over S} {m : SimplexCategory}
    (a : (overSHom T X).obj (op m)) :
    ∃ f : T ⟶ fibrewisePower (stdSimplex.obj m) X,
      (β_ _ _).hom ≫ stdSimplex.obj m ◁ f.left ≫ fibrewisePower.ev (stdSimplex.obj m) X =
        overSHomToMap a := by
  refine ⟨fibrewisePower.lift _ (braiding_overSHomToMap_comp a), ?_⟩
  rw [fibrewisePower.lift_ev]
  ext c z
  rfl

/-- A simplex of maps over the base is determined by its map out of a product. -/
theorem overSHomToMap_injective {T X : Over S} {n : SimplexCategoryᵒᵖ} :
    Function.Injective (overSHomToMap (X := T) (Y := X) (n := n)) := fun a b h =>
  Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun θ => by
    ext x
    exact ConcreteCategory.congr_hom (congr_app h c)
      ((x, stdSimplex.objEquiv.symm θ.unop) : (T.left ⊗ stdSimplex.obj n.unop).obj c)))

/-- Maps into a power are the simplices of maps. -/
theorem bijective_sComp_powerEval (T X : LFib S) (m : SimplexCategory) :
    Function.Bijective fun f : T ⟶ power X m =>
      CoherentNerve.sComp (CoherentNerve.constSimplex f (op m)) (powerEval X m) := by
  have key : ∀ f : T ⟶ power X m,
      overSHomToMap (X := T.obj) (Y := X.obj) (n := op m)
          (CoherentNerve.sComp (CoherentNerve.constSimplex f (op m)) (powerEval X m)) =
        (β_ _ _).hom ≫ stdSimplex.obj m ◁ f.hom.left ≫
          fibrewisePower.ev (stdSimplex.obj m) X.obj := fun f => by
    ext c z
    rfl
  refine ⟨fun f g h => ObjectProperty.hom_ext _ (fibrewisePower.hom_ext ?_), fun a => ?_⟩
  · refine (cancel_epi (β_ _ _).hom).1 ((key f).symm.trans (Eq.trans ?_ (key g)))
    exact congrArg (overSHomToMap (X := T.obj) (Y := X.obj) (n := op m)) h
  · obtain ⟨f, hf⟩ : ∃ f : T.obj ⟶ fibrewisePower (stdSimplex.obj m) X.obj,
        (β_ _ _).hom ≫ stdSimplex.obj m ◁ f.left ≫ fibrewisePower.ev (stdSimplex.obj m) X.obj =
          overSHomToMap (X := T.obj) (Y := X.obj) (n := op m) a :=
      exists_lift_powerEval (T := T.obj) (X := X.obj) a
    refine ⟨ObjectProperty.homMk f, ?_⟩
    have h := (key _).trans hf
    exact overSHomToMap_injective (T := T.obj) (X := X.obj) (n := op m) h

variable (Q : ObjectProperty (LFib S))

/-- The powers by simplices in a full subcategory closed under them. -/
def powers (hQ : ∀ X m, Q X → Q (power X m)) : CoherentNerve.Powers Q.FullSubcategory where
  pow X m := ⟨power X.obj m, hQ X.obj m X.property⟩
  ev X m := powerEval X.obj m
  bijective T X m := (bijective_sComp_powerEval T.obj X.obj m).comp
    (Q.fullyFaithfulι.homEquiv (X := T) (Y := ⟨power X.obj m, hQ X.obj m X.property⟩)).bijective

variable {Q}

/-- A homotopy over constant paths gives an edge of maps over the base with the same ends. -/
theorem exists_edge_of_homotopy {X Y : LFib S} {f g : X ⟶ Y} (H : X.obj.left ⊗ Δ[1] ⟶ Y.obj.left)
    (h₀ : ι₀ ≫ H = f.hom.left) (h₁ : ι₁ ≫ H = g.hom.left)
    (hH : H ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom) :
    ∃ e : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 e = homEquiv' X Y f ∧ (sHom X Y).δ 0 e = homEquiv' X Y g := by
  refine ⟨overSHomOfMap H hH, Subtype.ext (Functor.functorHom_ext fun c θ => ?_),
    Subtype.ext (Functor.functorHom_ext fun c θ => ?_)⟩
  · ext x
    refine Eq.trans ?_ (congrArg (fun φ : X.obj.left ⟶ Y.obj.left => φ.app c x) h₀)
    exact congrArg (fun t => H.app c (x, t)) (stdSimplex.ext (n := 1) _ _ fun i => by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (θ.unop.toOrderHom i) = (0 : Fin 2)
      generalize θ.unop.toOrderHom i = j
      fin_cases j
      rfl)
  · ext x
    refine Eq.trans ?_ (congrArg (fun φ : X.obj.left ⟶ Y.obj.left => φ.app c x) h₁)
    exact congrArg (fun t => H.app c (x, t)) (stdSimplex.ext (n := 1) _ _ fun i => by
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (θ.unop.toOrderHom i) = (1 : Fin 2)
      generalize θ.unop.toOrderHom i = j
      fin_cases j
      rfl)

/-- **A map with an inverse over the base up to homotopy gives an invertible edge.** -/
theorem isInvertibleEdge_of_inverse_over {X Y : Q.FullSubcategory} (f : X ⟶ Y)
    (g : Y.obj.obj.left ⟶ X.obj.obj.left) (hg : g ≫ X.obj.obj.hom = Y.obj.obj.hom)
    (Φ : X.obj.obj.left ⊗ Δ[1] ⟶ X.obj.obj.left) (hΦ₀ : ι₀ ≫ Φ = f.hom.hom.left ≫ g)
    (hΦ₁ : ι₁ ≫ Φ = 𝟙 _) (hΦ : Φ ≫ X.obj.obj.hom = fst _ _ ≫ X.obj.obj.hom)
    (Ψ : Y.obj.obj.left ⊗ Δ[1] ⟶ Y.obj.obj.left) (hΨ₀ : ι₀ ≫ Ψ = 𝟙 _)
    (hΨ₁ : ι₁ ≫ Ψ = g ≫ f.hom.hom.left) (hΨ : Ψ ≫ Y.obj.obj.hom = fst _ _ ≫ Y.obj.obj.hom) :
    SSet.IsInvertibleEdge (SimplicialNerve Q.FullSubcategory)
      ((CoherentNerve.ofNerve Q.FullSubcategory).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let g' : Y ⟶ X := ObjectProperty.homMk (ObjectProperty.homMk (Over.homMk g hg))
  have : KanComplex (sHom X X) := kanComplex_overSHom X.obj.obj X.obj.obj X.obj.property
  obtain ⟨e, he₁, he₀⟩ := exists_edge_of_homotopy (f := (f ≫ g').hom) (g := (𝟙 X : X ⟶ X).hom)
    Φ hΦ₀ hΦ₁ hΦ
  obtain ⟨e', -, -, -⟩ := InfinityCat.isInvertibleEdge_of_kanComplex
    (Edge.mk (X := sHom X X) (x₀ := homEquiv' X X (f ≫ g')) (x₁ := homEquiv' X X (𝟙 X)) e he₁ he₀)
  obtain ⟨t, ht₁, ht₀⟩ := exists_edge_of_homotopy (f := (𝟙 Y : Y ⟶ Y).hom) (g := (g' ≫ f).hom)
    Ψ hΨ₀ hΨ₁ hΨ
  obtain ⟨c, hc, ⟨I⟩⟩ := CoherentNerve.exists_invStruct_of_homotopies f g' e'.edge
    e'.src_eq e'.tgt_eq t ht₁ ht₀
  exact hc ▸ ⟨I.ofEq rfl⟩

/-- The coherent nerve of a full subcategory of left fibrations is a quasicategory. -/
theorem quasicategory_nerve_fullSubcategory (Q : ObjectProperty (LFib S)) :
    Quasicategory (SimplicialNerve Q.FullSubcategory) :=
  have : ∀ X Y : Q.FullSubcategory, KanComplex (sHom X Y) := fun X Y =>
    kanComplex_overSHom X.obj.obj Y.obj.obj Y.obj.property
  inferInstance


/-- The map of fibres over a vertex. -/
def fibreMap {X Y : LFib S} (f : X ⟶ Y) (b : S _⦋0⦌) :
    pullback X.obj.hom (SSet.const (X := Δ[0]) b) ⟶ pullback Y.obj.hom (SSet.const (X := Δ[0]) b) :=
  pullback.map X.obj.hom (SSet.const (X := Δ[0]) b) Y.obj.hom
    (SSet.const b) f.hom.left (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Over.w f.hom).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The maps of fibres compose. -/
theorem fibreMap_comp {X Y Z : LFib S} (f : X ⟶ Y) (g : Y ⟶ Z) (b : S _⦋0⦌) :
    fibreMap (f ≫ g) b = fibreMap f b ≫ fibreMap g b :=
  pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (fibreMap f b ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)))).symm)
    ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (fibreMap f b ≫ ·) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).trans
        (pullback.lift_snd _ _ _))).symm)

/-- The map of fibres of an identity. -/
theorem fibreMap_id (X : LFib S) (b : S _⦋0⦌) : fibreMap (𝟙 X) b = 𝟙 _ :=
  pullback.hom_ext (by simp [fibreMap, pullback.map]) (by simp [fibreMap, pullback.map])

/-- A map with a section, that is homotopic to the identity over the base followed by the section,
is a weak homotopy equivalence on every fibre. -/
theorem fibrewiseWeakEquivalences_of_section {X Y : LFib S} (f : X ⟶ Y) (g : Y ⟶ X)
    (hgf : g ≫ f = 𝟙 Y) (H : X.obj.left ⊗ Δ[1] ⟶ X.obj.left) (h₀ : ι₀ ≫ H = 𝟙 _)
    (h₁ : ι₁ ≫ H = (f ≫ g).hom.left) (hH : H ≫ X.obj.hom = fst _ _ ≫ X.obj.hom) :
    fibrewiseWeakEquivalences S f := fun b => by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse (fibreMap f b) (fibreMap g b) ?_
    (congrArg HigherCat.HomotopyClass.mk ((fibreMap_comp g f b).symm.trans
      (by rw [hgf, fibreMap_id])))
  refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
    { h := pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ H) (fst _ _ ≫ pullback.snd _ _) (by
        rw [Category.assoc, hH, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
      h₀ := ?_
      h₁ := ?_
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        exact hx.elim }).symm
  · change _ = 𝟙 _
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, h₀, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.id_comp]
  · rw [← fibreMap_comp]
    change _ = fibreMap (f ≫ g) b
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, h₁, fibreMap, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, fibreMap, pullback.lift_snd,
        Category.comp_id]

/-- The projection of a power at a vertex. -/
def powerProj (X : LFib S) (m : SimplexCategory) (t : Fin (m.len + 1)) : power X m ⟶ X :=
  ObjectProperty.homMk (Over.homMk
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm t)) (𝟙 _) ≫
      fibrewisePower.ev (stdSimplex.obj m) X.obj)
    ((Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) (fibrewisePower.ev_hom _ _)).trans
      ((lift_snd_assoc _ _ _).trans (Category.id_comp _)))))

/-- The diagonal of a power. -/
def powerDiag (X : LFib S) (m : SimplexCategory) : X ⟶ power X m :=
  ObjectProperty.homMk (fibrewisePower.const (stdSimplex.obj m) X.obj)

/-- The diagonal is a section of every projection. -/
theorem powerDiag_powerProj (X : LFib S) (m : SimplexCategory) (t : Fin (m.len + 1)) :
    powerDiag X m ≫ powerProj X m t = 𝟙 X := by
  ext c x
  exact ConcreteCategory.congr_hom (congr_app (fibrewisePower.lift_ev
    (K := stdSimplex.obj m) (X := X.obj) (T := X.obj) (snd _ _) rfl) c)
    (((SSet.const (X := X.obj.left) (stdSimplex.obj₀Equiv.symm t)).app c x, x) :
      (stdSimplex.obj m ⊗ X.obj.left).obj c)

/-- A map into the source of a lift, followed by the lift, is known from its evaluation. -/
theorem comp_lift_left {K : SSet.{u}} {X T U : Over S} (Φ : K ⊗ T.left ⟶ X.left)
    (hΦ : Φ ≫ X.hom = snd _ _ ≫ T.hom) (i : U.left ⟶ T.left) (hi : i ≫ T.hom = U.hom)
    (g : U ⟶ fibrewisePower K X)
    (h : K ◁ i ≫ Φ = K ◁ g.left ≫ fibrewisePower.ev K X) :
    i ≫ (fibrewisePower.lift Φ hΦ).left = g.left :=
  congrArg CommaMorphism.left (fibrewisePower.hom_ext
    (f := Over.homMk i hi ≫ fibrewisePower.lift Φ hΦ) (g := g)
    ((whiskerLeft_comp_assoc _ _ _ _).trans
      ((congrArg (K ◁ i ≫ ·) (fibrewisePower.lift_ev Φ hΦ)).trans h)))

/-- The projection of a power at the last vertex is a weak homotopy equivalence on fibres. -/
theorem fibrewiseWeakEquivalences_powerProj_last (X : LFib S) (m : SimplexCategory) :
    fibrewiseWeakEquivalences S (powerProj X m (Fin.last m.len)) := by
  let K : SSet.{u} := stdSimplex.obj m
  let P := fibrewisePower K X.obj
  let T : Over S := Over.mk (fst P.left Δ[1] ≫ P.hom)
  let Φ : K ⊗ T.left ⟶ X.obj.left :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ toLastVertex m.len) (snd _ _ ≫ fst _ _) ≫
      fibrewisePower.ev K X.obj
  have hΦ : Φ ≫ X.obj.hom = snd _ _ ≫ T.hom :=
    (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) (fibrewisePower.ev_hom _ _)).trans
      ((lift_snd_assoc _ _ _).trans (Category.assoc _ _ _)))
  refine fibrewiseWeakEquivalences_of_section _ (powerDiag X m) (powerDiag_powerProj X m _)
    (fibrewisePower.lift Φ hΦ).left ?_ ?_ (Over.w (fibrewisePower.lift Φ hΦ))
  · refine comp_lift_left Φ hΦ ι₀ (ι₀_fst_assoc _ _) (𝟙 P) ?_
    ext c z
    exact congrArg (fun w => (fibrewisePower.ev K X.obj).app c (w, z.2))
      (ConcreteCategory.congr_hom (congr_app (ι₀_toLastVertex m.len) c) z.1)
  · refine comp_lift_left Φ hΦ ι₁ (ι₁_fst_assoc _ _)
      (Over.homMk ((powerProj X m (Fin.last m.len)).hom.left) (Over.w _) ≫
        fibrewisePower.const K X.obj) ?_
    rw [Over.comp_left, whiskerLeft_comp, Category.assoc, fibrewisePower.const,
      fibrewisePower.lift_ev, whiskerLeft_snd]
    ext c z
    refine congrArg (fun w => (fibrewisePower.ev K X.obj).app c (w, z.2))
      (stdSimplex.objEquiv.injective ?_)
    ext l : 3
    exact if_neg (t := stdSimplex.asOrderHom z.1 l) (show ¬((1 : Fin 2) = 0) by decide)

/-- The projections of a power are weak homotopy equivalences on fibres. -/
theorem fibrewiseWeakEquivalences_powerProj (X : LFib S) (m : SimplexCategory)
    (t : Fin (m.len + 1)) : fibrewiseWeakEquivalences S (powerProj X m t) := fun b => by
  have hd : ∀ s, HigherCat.IsWeakEquivalence
      (fibreMap (powerDiag X m) b ≫ fibreMap (powerProj X m s) b) := fun s => by
    rw [← fibreMap_comp, powerDiag_powerProj, fibreMap_id]
    exact HigherCat.isWeakEquivalence_id _
  exact (HigherCat.IsWeakEquivalence.of_comp_right
    (fibrewiseWeakEquivalences_powerProj_last X m b) (hd _)).of_comp_left (hd t)

/-- The projections of the powers of a full subcategory. -/
theorem powers_proj {Q : ObjectProperty (LFib S)} (hQ : ∀ X m, Q X → Q (power X m))
    (X : Q.FullSubcategory) (m : SimplexCategory) (t : Fin (m.len + 1)) :
    ((powers Q hQ).proj X m t).hom = powerProj X.obj m t := by
  ext c x
  rfl

/-- A property invariant under weak homotopy equivalences on fibres is closed under powers. -/
theorem power_mem {Q : ObjectProperty (LFib S)}
    (hQ : ∀ ⦃X Y : LFib S⦄ (f : X ⟶ Y), fibrewiseWeakEquivalences S f → (Q X ↔ Q Y))
    (X : LFib S) (m : SimplexCategory) (hX : Q X) : Q (power X m) :=
  (hQ _ (fibrewiseWeakEquivalences_powerProj_last X m)).2 hX

end SSet.LFib
