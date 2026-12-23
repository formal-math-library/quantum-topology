import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ReadingStripCells
import Canon.Bridge.Proofs.FactorizationHomology.Families.Singles
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardPlanes
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Transport
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitFraming

/-!
# The turn of a disc in itself

The proofs evaluate functors on discs, `DiskFunctor`, at the loop that turns a disc once in itself,
`FactorizationHomology.Bridge.discTwist`. Officially an algebra over oriented disks belongs to a
braided category with a twist if it has certain values, `FactorizationHomology.IsDiskAlgebraOf`, and
its value at this loop is the twist. The two agree: an algebra gives a functor on discs, and there
the turn of a disc in itself is the twist of the category.

## Main results

* `Published2.Links.FactorizationHomology.map_discTwist`: the turn of a disc is the twist.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  _root_.FactorizationHomology _root_.FactorizationHomology.Disk2Op
  _root_.FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.FactorizationHomology

open PrTensor PrTensor.PrOp.Fam

/-- A surface as a family with one member. -/
def singleFamilies : Surface.{w + 1} false ⥤ SurfFam.{w} where
  obj := surfSingle
  map f := Mfld2Op.singleHom f
  map_id := singleHom_id
  map_comp := singleHom_comp

variable {k : Type w} [CommRing k]

/-- The functor on discs of an algebra over oriented disks: it has the values of the algebra at
single discs. -/
abbrev discReading (𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k) :
    DiskFunctor.{w, w + 1} (Surface.continuous_comp.{w + 1} false) (Surface.IsDiskUnion false) :=
  (readFunctor (diskData 𝔸)).comap singleFamilies (fun _ _ => continuous_singleHom)
    fun _ h _ => h

/-- The turn of the plane in itself is the official full turn. -/
theorem singleHom_selfTurn (t : unitInterval) :
    Mfld2Op.singleHom (selfTurn.{w + 1} t) = planesFullTurnPath t :=
  OperadicNerve.Fam.Hom.ofCopies_congr (funext fun _ => Subsingleton.elim _ _) rfl _ _
    (fun _ => Surface.Hom.injective (selfTurn t)) fun i i' h => absurd (Subsingleton.elim i i') h

variable {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- The value of a functor on discs at a loop of embeddings that begins at the identity. -/
def loopValue {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{w, w + 1} hC P) (X : {X : C // P X})
    (γ : Path (𝟙 X.1) (𝟙 X.1)) (x : F.obj X) : x ⟶ x :=
  (F.mapId X).inv.app x ≫ ((F.map X X).map (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩)
    (Path.Homotopic.Quotient.mk γ)).app x ≫ (F.mapId X).hom.app x

/-- Conjugation by an isomorphism after an equality of functors. -/
theorem conj_eqToIso {C D : Type*} [Category C] [Category D] {G H K : C ⥤ D} (a : G = H)
    (i : H ≅ K) (s : G ⟶ G) (t : H ⟶ H) (x : C)
    (h : s.app x = eqToHom (congrArg (fun G => G.obj x) a) ≫ t.app x ≫
      eqToHom (congrArg (fun G => G.obj x) a).symm) :
    (eqToIso a ≪≫ i).inv.app x ≫ s.app x ≫ (eqToIso a ≪≫ i).hom.app x =
      i.inv.app x ≫ t.app x ≫ i.hom.app x := by
  subst a
  simp [h]

/-- A functor on discs that is restricted along `Φ` has at a loop the value at the image of the loop
under `Φ`. -/
theorem loopValue_comap {C C' : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    [Category C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
    {hC' : ContinuousComp C'} {P : C → Prop} {P' : C' → Prop} (F : DiskFunctor.{w, w + 1} hC' P')
    (Φ : C ⥤ C') (hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f)
    (hP : ∀ X, P X → P' (Φ.obj X)) (X : {X : C // P X}) (γ : Path (𝟙 X.1) (𝟙 X.1))
    (γ' : Path (𝟙 (Φ.obj X.1)) (𝟙 _)) (h : ∀ t, Φ.map (γ t) = γ' t)
    (x : (F.comap (hC := hC) Φ hΦ hP).obj X) :
    loopValue (F.comap (hC := hC) Φ hΦ hP) X γ x = loopValue F ⟨Φ.obj X.1, hP _ X.2⟩ γ' x := by
  have := DiskFunctor.map_congr F (X := ⟨Φ.obj X.1, hP _ X.2⟩) (Y := ⟨Φ.obj X.1, hP _ X.2⟩)
    (γ.map (hΦ _ _)) γ' (Φ.map_id _) (Φ.map_id _) h x
  exact conj_eqToIso _ (F.mapId _) _ _ x this

/-- The turn of a disc in itself is the value at the full turn of the plane. -/
theorem discTwist_eq_loopValue {hC : ContinuousComp SurfFam.{w}} {P : SurfFam.{w} → Prop}
    (F : DiskFunctor.{w, w + 1} hC P)
    (hP : ∀ X : Surface.{w + 1} false, X.IsDiskUnion false → P (surfSingle X))
    (x : (F.comap (hC := Surface.continuous_comp.{w + 1} false) singleFamilies
      (fun _ _ => continuous_singleHom) hP).obj planeDisks) :
    discTwist x = loopValue F ⟨surfSingle (Surface.plane false), hP _ planeDisks.2⟩
      planesFullTurnPath x :=
  loopValue_comap F singleFamilies (fun _ _ => continuous_singleHom)
    hP planeDisks selfTurn planesFullTurnPath singleHom_selfTurn x

/-- The value at a loop for a functor on discs that is read from an algebra. -/
theorem loopValue_readFunctor {C : Type (w + 2)} [Category.{w + 1} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
    {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {C' : Type (w + 2)}
    [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {P : NervePart U hC C'}
    (D : CellMap k (P.sub : SSet.{w + 2})) (X : {X : C' // P.mem X}) (γ : Path (𝟙 X.1) (𝟙 X.1))
    (x : (readFunctor D).obj X) : loopValue (readFunctor D) X γ x =
      eqToHom (congrArg (fun t => (Hom.functor t).obj x) (readHom_id D)).symm ≫
        cellApp (readPath D γ) x ≫
          eqToHom (congrArg (fun t => (Hom.functor t).obj x) (readHom_id D)) := by
  unfold loopValue
  rw [readFunctor_mapId]
  exact congrArg₂ (· ≫ ·) (eqToHom_app (functor_readHom_id D X).symm x)
    (congrArg (_ ≫ ·) (eqToHom_app (functor_readHom_id D X) x))

/-- Conjugation by an equality, under a functor. -/
theorem map_conj_eqToHom {C D : Type*} [Category C] [Category D] (S : C ⥤ D) {x y : C} (e : y = x)
    (p : y ⟶ y) (t : S.obj x ⟶ S.obj x)
    (h : S.map p ≫ S.map (eqToHom e) = S.map (eqToHom e) ≫ t) :
    S.map (eqToHom e.symm ≫ p ≫ eqToHom e) = t := by
  subst e
  simpa using h

/-- The value at the full turn of the plane is the twist of the category. -/
theorem map_loopValue (hA : IsDiskAlgebraOf 𝔸 A θ)
    (x : (readFunctor (diskData 𝔸)).obj (planesObj isDiskFamily_planes 1)) :
    (singleCoords (planesReadObj_one hA)).map (loopValue (readFunctor (diskData 𝔸))
      (planesObj isDiskFamily_planes 1) planesFullTurnPath x) =
      θ.hom.app ((singleCoords (planesReadObj_one hA)).obj x) :=
  (congrArg _ (loopValue_readFunctor _ _ _ x)).trans <|
    map_conj_eqToHom _ _ _ _ <| map_cellApp_twist (planesReadObj_one hA) (readHom_id (diskData 𝔸))
    (heq_readPath_homotopySimplex rotationIsotopy _ _ planesFullTurnPath (fun _ => rfl) hA.2.2.1) x

/-- **The turn of a disc in itself is the twist**: let `𝔸` be, officially, the algebra over oriented
disks of the braided category `A` with the twist `θ`. Then the value at a disc is `A`, and the turn
of the disc in itself acts there as `θ`. -/
theorem map_discTwist (hA : IsDiskAlgebraOf 𝔸 A θ) (x : (discReading 𝔸).obj planeDisks) :
    (singleCoords (planesReadObj_one hA)).map (discTwist x) =
      θ.hom.app ((singleCoords (planesReadObj_one hA)).obj x) :=
  (congrArg _ (discTwist_eq_loopValue (readFunctor (diskData 𝔸)) (fun _ h _ => h) x)).trans
    (map_loopValue hA x)

end Published2.Links.FactorizationHomology
