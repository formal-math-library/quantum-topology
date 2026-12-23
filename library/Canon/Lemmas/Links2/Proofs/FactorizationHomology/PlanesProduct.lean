import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProduct

/-!
# Products of planes in coordinates

The proofs on factorization homology read an algebra over oriented disks at families of planes, with
coordinates in a monoidal category, and use isomorphisms of the multiplication of two planes with
the tensor product and of the empty family with the unit.  For the algebra of a braided category
they exist exactly when the coordinates respect the tensor products and the units.
-/

universe w v u vE uE

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve PrTensor.PrOp.Fam
  _root_.FactorizationHomology _root_.FactorizationHomology.Disk2Op
  _root_.FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.FactorizationHomology

section General

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {hP : ∀ n, P (planes.{w} n)}
  {E : Type uE} [Category.{vE} E] [MonoidalCategory E]

/-- The isomorphisms of a `PlanesProduct` are those of the values at the standard embeddings of two
planes and of no plane. -/
theorem nonempty_planesProduct_iff_mulMap (hF : PlanesLaws F hP) (u : F.obj (planesObj hP 1) ⥤ E)
    [u.IsEquivalence] : Nonempty (PlanesProduct hF u) ↔
      Nonempty (planesMap F hP mulMap.toHom ⋙ u ≅ planesCoords u 2 ⋙ tensorPair E) ∧
      Nonempty (planesMap F hP unitMap.toHom ⋙ u ≅ (Functor.const _).obj (𝟙_ E)) := by
  have := hF.isEquivalence_planesCoords u
  refine ⟨fun ⟨Q⟩ => ⟨⟨hF.valueIso u mulMap.toHom Finset.univ PlanesCells.marks_mulMap ≪≫
      Functor.isoWhiskerLeft _ Q.pair⟩,
    ⟨hF.valueIso u unitMap.toHom ∅ PlanesCells.marks_unitMap ≪≫
      Functor.isoWhiskerLeft _ Q.unit⟩⟩, fun ⟨⟨m⟩, ⟨e⟩⟩ => ⟨?_, ?_⟩⟩
  · exact descendIso (planesCoords u 2)
      ((hF.valueIso u mulMap.toHom Finset.univ PlanesCells.marks_mulMap).symm ≪≫ m)
  · exact descendIso (planesCoords u 0)
      ((hF.valueIso u unitMap.toHom ∅ PlanesCells.marks_unitMap).symm ≪≫ e)

end General

variable {k : Type w} [CommRing k]
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]

/-- The value at one plane of the algebra of a braided category is this category. -/
def planeValue (hA : IsDiskAlgebraOf 𝔸 A (Iso.refl _)) :
    (readFunctor (diskData 𝔸)).obj (planesObj isDiskFamily_planes.{w} 1) ⥤ A.carrier :=
  singleCoords (planesReadObj_one hA)

instance (hA : IsDiskAlgebraOf 𝔸 A (Iso.refl _)) : (planeValue hA).IsEquivalence :=
  isEquivalence_singleCoords _

/-- **Products of planes.** Let `𝔸` be, officially, the algebra over oriented disks of a braided
category `A` with trivial twist, and let `G` be an equivalence from `A` to a monoidal category `E`.
The reading of `𝔸` at families of planes, with coordinates in `E`, has a `PlanesProduct` exactly
when `G` takes the tensor product and the unit of `A` to those of `E`. -/
theorem nonempty_planesProduct_iff (hA : IsDiskAlgebraOf 𝔸 A (Iso.refl _)) {E : Type uE}
    [Category.{vE} E] [MonoidalCategory E] (G : A.carrier ⥤ E) [G.IsEquivalence] :
    Nonempty (PlanesProduct (planesLaws_readFunctor hA) (planeValue hA ⋙ G)) ↔
      Nonempty (G.prod G ⋙ tensor E ≅ tensor A.carrier ⋙ G) ∧
      Nonempty (𝟙_ E ≅ G.obj (𝟙_ A.carrier)) := by
  obtain ⟨S⟩ := nonempty_planesCells_readFunctor hA (planesReadObj_one hA)
  have := (planesLaws_readFunctor hA).isEquivalence_planesCoords (planeValue hA)
  rw [nonempty_planesProduct_iff_mulMap]
  let m : _ ≅ planesCoords (planeValue hA) 2 ⋙ tensorPair A.carrier := S.mul
  let p : (Fin 2 → A.carrier) ⥤ A.carrier × A.carrier := (Pi.eval _ 0).prod' (Pi.eval _ 1)
  have hp : p.IsEquivalence :=
    { faithful := ⟨fun h => funext fun i => match i with
        | 0 => congrArg Prod.fst h
        | 1 => congrArg Prod.snd h⟩
      full := ⟨fun f => ⟨fun i => match i with | 0 => f.1 | 1 => f.2, rfl⟩⟩
      essSurj := ⟨fun x => ⟨fun i => match i with | 0 => x.1 | 1 => x.2, ⟨Iso.refl _⟩⟩⟩ }
  refine and_congr ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩ ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · exact ⟨descendIso (planesCoords (planeValue hA) 2 ⋙ p)
      (e.symm ≪≫ Functor.isoWhiskerRight m G)⟩
  · exact ⟨Functor.isoWhiskerRight m G ≪≫
      Functor.isoWhiskerLeft (planesCoords (planeValue hA) 2 ⋙ p) e.symm⟩
  · let z := (planesCoords (planeValue hA) 0).objPreimage Fin.elim0
    exact ⟨(e.app z).symm ≪≫ G.mapIso (S.unit.app z)⟩
  · exact ⟨Functor.isoWhiskerRight S.unit G ≪≫
      NatIso.ofComponents (fun _ => e.symm) (by simp)⟩

end Published2.Links.FactorizationHomology
