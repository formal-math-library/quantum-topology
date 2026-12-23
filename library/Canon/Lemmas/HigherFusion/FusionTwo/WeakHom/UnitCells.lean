import Canon.Lemmas.Bicategory.CompositeUnitSquares
import Canon.Lemmas.Bicategory.SerreNatId
import Canon.Lemmas.Supplements.DrinfeldCentre.OverUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OverComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.TriangleAxiom
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver

/-!
# Cells over endomorphisms of the units along composites

The unit of a monoidal bicategory passes every object through the two unitors.  A monoidal
homomorphism carries this half-braiding to that of the unit, and the squares for a composite are
pasted from those of its factors.  So cells of half-braided endomorphisms of the units that lie over
one another along two homomorphisms do so along the composite.

## Main results

* `FurtherProofs.EmergentFermions.cellsOver_iff_cellAtOver`: natural cells lie over one another
  when they do so at the values of the homomorphism.
* `Supplements.unitBraidSquares_composite`: the squares of the half-braidings of the units.
* `Supplements.cellAtOver_composite`: cells over endomorphisms of the units.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

/-- A square conjugated by contractions of an identity. -/
theorem core_conj_id_right {B : Type*} [Bicategory B] {a b c : B} {W : b ⟶ b} {r : a ⟶ b}
    {t : b ⟶ c} {h : a ⟶ c} (i : W ≅ 𝟙 b) (N : 𝟙 a ≫ r ≅ r ≫ W)
    (hN : N.hom = (λ_ r).hom ≫ (ρ_ r).inv ≫ r ◁ i.inv) (δ : r ≫ t ≅ 𝟙 a ≫ h) (m : W ≫ t ≅ t)
    (hm : m.hom = i.hom ▷ t ≫ (λ_ t).hom) : conjSquare (pasteNat N.symm δ) (ρ_ (𝟙 a)) m = δ := by
  have hN' : N.inv = r ◁ i.hom ≫ (ρ_ r).hom ≫ (λ_ r).inv := by
    rw [← cancel_epi N.hom, N.hom_inv_id, hN]
    simp
  have hm' : m.inv = (λ_ t).inv ≫ i.inv ▷ t := by
    rw [← cancel_epi m.hom, m.hom_inv_id, hm]
    simp
  ext
  simp only [conjSquare, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, hN', hm']
  calc
    _ = 𝟙 _ ⊗≫ r ◁ (i.inv ≫ i.hom) ▷ t ⊗≫ δ.hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

/-- The square of the mate of `δ` along an identity. -/
theorem δSquareAt_id (A : M) : δSquareAt (𝟙 (H.obj A)) = H.δSquare A := by
  have hρ : ρ_ (𝟙 (H.obj A)) = λ_ (𝟙 (H.obj A)) := Iso.ext unitors_equal.symm
  refine core_conj_id_right (MB'.tensorIdIso _ _) _ ?_ _ _ ?_
  · refine ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_whiskerRight _ _).symm)).trans
      ((MB'.rInvNat_id (H.obj A)).trans ?_)
    simp [MonoidalBicategory.FullyDualPair.sqId]
  · rw [hρ]
    exact endMerge_id _ _

end MonoidalHomomorphismData

end CategoryTheory.Bicategory

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {P P' : D} {X X' : B} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  {hA : BraidFamily S X} {hD : BraidFamily S' P} {hA' : BraidFamily S X'} {hD' : BraidFamily S' P'}
  {sq : BraidSquares H e hA hD} {sq' : BraidSquares H e' hA' hD'} {f : P ⟶ P'} {p : X ⟶ X'}
  {nf : f ≫ e' ≅ e ≫ H.map p} {nA : FamilySquares S hA} {nA' : FamilySquares S hA'}
  {nD : FamilySquares S' hD} {nD' : FamilySquares S' hD'}

/-- Natural cells lie over one another when they do so at the values of `H`. -/
theorem cellsOver_iff_cellAtOver (he' : Bicategory.IsEquivalence e') (hn : SquaresNatural sq nA nD)
    (hn' : SquaresNatural sq' nA' nD') {γ : CellOver S hA hA' p} {δ : CellOver S' hD hD' f}
    (hγ : CellNatural nA nA' γ) (hδ : CellNatural nD nD' δ) : CellsOver sq sq' nf γ δ ↔
      ∀ x, CellAtOver sq sq' nf (𝟙 (H.obj x)) (δ (H.obj x)) (γ x) := by
  refine ⟨fun h x => h _ (.id _), fun h z x i hi => ?_⟩
  obtain ⟨c, hc⟩ := exists_cellAtOver sq sq' nf he' hi (γ x)
  have h₁ : CellsCommute nD nD' i c (δ (H.obj x)) :=
    hc.cellsCommute he' hn hn' hi (.id _) (whiskerLeftIso i (H.mapId x).symm) (h x) (hγ (𝟙 x))
  have h₂ := (cancel_epi _).1 ((hδ i).symm.trans h₁)
  have h₃ := (SymBicatGeneral.isEquivalence_tensorHom S' hi (.id P')).whiskerRight_injective h₂
  exact h₃ ▸ hc

end FurtherProofs.EmergentFermions

namespace Supplements

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {MB : MonoidalBicategory M}
  {MB' : MonoidalBicategory M'} {MB'' : MonoidalBicategory M''}
  {J : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  {K : MonoidalHomomorphismData MB'.tensorUnit MB''.tensorUnit}

/-- The squares of the half-braiding of the unit along a composite are pasted. -/
theorem unitBraidSquares_composite (x : M) :
    SquareComm (pasteNat (unitBraidSquares K (𝟙 (K.obj (J.obj x))))
        (K.mapSquare (unitBraidSquares J (𝟙 (J.obj x)))))
      (unitBraidSquares (SymBicatComp.compMonoidal J K) (𝟙 (K.obj (J.obj x))))
      (J.unitEndLeft K x).hom (J.unitEndRight K x).hom := by
  refine Pseudofunctor.compOver_composite (ε' := J.idEndIso K x) ?_ ?_
  · have h := J.compγSquare K x
    rw [← γSquareAt_id, ← γSquareAt_id, ← γSquareAt_id] at h
    exact h
  · have h := J.compδSquare K x
    rw [← δSquareAt_id, ← δSquareAt_id, ← δSquareAt_id] at h
    exact h

/-- Cells over endomorphisms of the units that lie over one another along two homomorphisms do so
along the composite. -/
theorem cellAtOver_composite {f : MB''.tensorUnit.unit ⟶ MB''.tensorUnit.unit}
    {p : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit} {q : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    {nf : f ≫ K.ι.hom ≅ K.ι.hom ≫ K.map p} {np : p ≫ J.ι.hom ≅ J.ι.hom ≫ J.map q} {x : M}
    {c : CellAt (unitBraid MB'').app (unitBraid MB'').app f (K.obj (J.obj x))}
    {c' : CellAt (unitBraid MB').app (unitBraid MB').app p (J.obj x)}
    {c'' : CellAt (unitBraid MB).app (unitBraid MB).app q x}
    (h : CellAtOver (unitBraidSquares K) (unitBraidSquares K) nf (𝟙 _) c c')
    (h' : CellAtOver (unitBraidSquares J) (unitBraidSquares J) np (𝟙 _) c' c'') :
    CellAtOver (unitBraidSquares (SymBicatComp.compMonoidal J K))
      (unitBraidSquares (SymBicatComp.compMonoidal J K)) (pasteNat nf (K.mapSquare np)) (𝟙 _) c
      c'' := by
  have hf : SquareComm (pasteNat nf (K.mapSquare np)) (pasteNat nf (K.mapSquare np))
      (Iso.refl (K.ι.hom ≫ K.map J.ι.hom)).hom (Iso.refl _).hom := SquareComm.refl _
  have hi := Pseudofunctor.idOver_composite (F := J.toPseudofunctor) (G := K.toPseudofunctor)
    (J.idEndIso K x)
  exact .composite
    (Pseudofunctor.compOver_composite (compTensorSquare hf hi) (unitBraidSquares_composite x))
    (Pseudofunctor.compOver_composite (unitBraidSquares_composite x) (compTensorSquare hi hf)) h h'

/-- Let a cell lie over another one along `J`.  A cell that lies over the latter along the composite
of `J` and `K` lies over the former along `K`, and conversely. -/
theorem cellAtOver_composite_iff {f : MB''.tensorUnit.unit ⟶ MB''.tensorUnit.unit}
    {p : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit} {q : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    {nf : f ≫ K.ι.hom ≅ K.ι.hom ≫ K.map p} {np : p ≫ J.ι.hom ≅ J.ι.hom ≫ J.map q}
    {n : f ≫ (SymBicatComp.compMonoidal J K).ι.hom ≅
      (SymBicatComp.compMonoidal J K).ι.hom ≫ (SymBicatComp.compMonoidal J K).map q}
    (hn : n = pasteNat nf (K.mapSquare np)) {x : M}
    {c : CellAt (unitBraid MB'').app (unitBraid MB'').app f (K.obj (J.obj x))}
    {c' : CellAt (unitBraid MB').app (unitBraid MB').app p (J.obj x)}
    {c'' : CellAt (unitBraid MB).app (unitBraid MB).app q x}
    (h : CellAtOver (unitBraidSquares J) (unitBraidSquares J) np (𝟙 _) c' c'') :
    CellAtOver (unitBraidSquares (SymBicatComp.compMonoidal J K))
      (unitBraidSquares (SymBicatComp.compMonoidal J K)) n (𝟙 (K.obj (J.obj x))) c c'' ↔
    CellAtOver (unitBraidSquares K) (unitBraidSquares K) nf (𝟙 _) c c' := by
  subst hn
  refine ⟨fun h' => ?_, fun h' => cellAtOver_composite h' h⟩
  obtain ⟨d, hd⟩ := exists_cellAtOver (unitBraidSquares K) (unitBraidSquares K) nf
    ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩ (.id (K.obj (J.obj x))) c'
  have h₁ : d = c := Iso.ext <| Pseudofunctor.OverCell.unique_under
    (isEquivalence_tensorEnd (H := SymBicatComp.compMonoidal J K) (.id _)
      ⟨_, ⟨(SymBicatComp.compMonoidal J K).ι.unit⟩, ⟨(SymBicatComp.compMonoidal J K).ι.counit⟩⟩)
    (cellAtOver_composite hd h) h' rfl
  exact h₁ ▸ hd

end Supplements
