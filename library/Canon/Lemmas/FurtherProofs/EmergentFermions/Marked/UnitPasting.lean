/-
Cells pasted with a cell at the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingTensor

/-!
# Pasting with a cell at the unit

Tensoring with the unit is an equivalence, so cells over a 1-morphism between two half-braided
objects can be pasted with a cell at the unit in a bijective way. The cells at two ends of an
equivalence determine one another as well.

## Main results

* `FurtherProofs.EmergentFermions.exists_cellsPaste_left` and
  `FurtherProofs.EmergentFermions.exists_cellsPaste_right`: every cell at a tensor product with
  the unit is pasted from a given cell at the unit.
* `FurtherProofs.EmergentFermions.exists_cellsPaste_of_isEquivalence`: the same with another
  object with which tensoring is an equivalence.
* `FurtherProofs.EmergentFermions.CellsPaste.left_unique`: the other cell is unique.
* `FurtherProofs.EmergentFermions.exists_cellsCommute`: cells pass along equivalences.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Tensor

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a b a' b' I : D}

private theorem trans_trans_trans {C : Type*} [Category C] {a b c d e f : C} (p : a ≅ b) (q : b ≅ c)
    (r : c ≅ d) (s : d ≅ e) (t : e ≅ f) :
    p ≪≫ (q ≪≫ r ≪≫ s) ≪≫ t = (p ≪≫ q) ≪≫ r ≪≫ s ≪≫ t := by
  simp

/-- The first of two pasted squares is determined by the pasting, up to whiskering. -/
private theorem whiskerRight_eq_of_pasteNat {B : Type*} [Bicategory B] {p q r p' q' r' : B}
    {x : p ⟶ q} {x' : p' ⟶ q'} {y : q ⟶ r} {y' : q' ⟶ r'} {t : p ⟶ p'} {t' : q ⟶ q'} {t'' : r ⟶ r'}
    {σ σ' : t ≫ x' ≅ x ≫ t'} {τ : t' ≫ y' ≅ y ≫ t''}
    (h : (pasteNat σ τ).hom = (pasteNat σ' τ).hom) : σ.hom ▷ y' = σ'.hom ▷ y' := by
  have h₁ (σ : t ≫ x' ≅ x ≫ t') : σ.hom ▷ y' = (α_ _ _ _).hom ≫ (pasteNat σ τ).hom ≫
      (α_ _ _ _).hom ≫ x ◁ τ.inv ≫ (α_ _ _ _).inv := by
    simp [pasteNat]
  rw [h₁, h, ← h₁]

/-- The second of two pasted squares is determined by the pasting, if its side is an equivalence. -/
private theorem eq_of_pasteNat {B : Type*} [Bicategory B] {p q r p' q' r' : B}
    {x : p ⟶ q} {x' : p' ⟶ q'} {y : q ⟶ r} {y' : q' ⟶ r'} {t : p ⟶ p'} {t' : q ⟶ q'} {t'' : r ⟶ r'}
    {σ : t ≫ x' ≅ x ≫ t'} {τ τ' : t' ≫ y' ≅ y ≫ t''} (hx : IsEquivalence x)
    (h : (pasteNat σ τ).hom = (pasteNat σ τ').hom) : τ.hom = τ'.hom :=
  hx.whiskerLeft_injective (by simpa [pasteNat, cancel_epi, cancel_mono] using h)

/-- **Squares tensored with an identity on the right** are all the squares between the tensored
sides, when tensoring is an equivalence on 1-morphisms. -/
theorem bijective_tensorNat_right {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (hI : ((tensorRightBy S I).mapFunctor a b').IsEquivalence) :
    Function.Bijective fun γ : u ≫ x' ≅ x ≫ u' => S.tensorNat γ (idNat (𝟙 I)) := by
  let F := (tensorRightBy S I).mapFunctor a b'
  let E : (u ≫ x' ≅ x ≫ u') ≃ (F.obj (u ≫ x') ≅ F.obj (x ≫ u')) :=
    F.asEquivalence.fullyFaithfulFunctor.isoEquiv
  let α := tensorator S.tensor u x' (𝟙 I) (𝟙 I) ≪≫ S.tensorHomIso (Iso.refl (u ≫ x')) (ρ_ (𝟙 I))
  let β := S.tensorHomIso (Iso.refl (x ≫ u')) (λ_ (𝟙 I)).symm ≪≫
    (tensorator S.tensor x u' (𝟙 I) (𝟙 I)).symm
  have h : (fun γ : u ≫ x' ≅ x ≫ u' => S.tensorNat γ (idNat (𝟙 I))) =
      E.trans (α.symm.isoCongr β) := funext fun γ => by
    have h₁ : S.tensorHomIso γ (idNat (𝟙 I)) = S.tensorHomIso (Iso.refl (u ≫ x')) (ρ_ (𝟙 I)) ≪≫
        E γ ≪≫ S.tensorHomIso (Iso.refl (x ≫ u')) (λ_ (𝟙 I)).symm := Iso.ext <| by
      refine Eq.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_)) ((S.tensor.map₂_comp
        (𝟙 (u ≫ x') ×ₘ (ρ_ (𝟙 I)).hom) ((γ.hom ×ₘ 𝟙 (𝟙 I)) ≫ (𝟙 (x ≫ u') ×ₘ (λ_ (𝟙 I)).inv))).trans
          (congrArg (_ ≫ ·) (S.tensor.map₂_comp _ _)))
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · exact congrArg (_ ≫ ·) (Category.id_comp _).symm
    exact (congrArg (fun t => _ ≪≫ t ≪≫ _) h₁).trans (trans_trans_trans _ _ _ _ _)
  rw [h]
  exact (E.trans (α.symm.isoCongr β)).bijective

/-- **Squares tensored with an identity on the left** are all the squares between the tensored
sides, when tensoring is an equivalence on 1-morphisms. -/
theorem bijective_tensorNat_left {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (hI : ((tensorLeftBy S I).mapFunctor a b').IsEquivalence) :
    Function.Bijective fun γ : u ≫ x' ≅ x ≫ u' => S.tensorNat (idNat (𝟙 I)) γ := by
  let F := (tensorLeftBy S I).mapFunctor a b'
  let E : (u ≫ x' ≅ x ≫ u') ≃ (F.obj (u ≫ x') ≅ F.obj (x ≫ u')) :=
    F.asEquivalence.fullyFaithfulFunctor.isoEquiv
  let α := tensorator S.tensor (𝟙 I) (𝟙 I) u x' ≪≫ S.tensorHomIso (ρ_ (𝟙 I)) (Iso.refl (u ≫ x'))
  let β := S.tensorHomIso (λ_ (𝟙 I)).symm (Iso.refl (x ≫ u')) ≪≫
    (tensorator S.tensor (𝟙 I) (𝟙 I) x u').symm
  have h : (fun γ : u ≫ x' ≅ x ≫ u' => S.tensorNat (idNat (𝟙 I)) γ) =
      E.trans (α.symm.isoCongr β) := funext fun γ => by
    have h₁ : S.tensorHomIso (idNat (𝟙 I)) γ = S.tensorHomIso (ρ_ (𝟙 I)) (Iso.refl (u ≫ x')) ≪≫
        E γ ≪≫ S.tensorHomIso (λ_ (𝟙 I)).symm (Iso.refl (x ≫ u')) := Iso.ext <| by
      refine Eq.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_)) ((S.tensor.map₂_comp
        ((ρ_ (𝟙 I)).hom ×ₘ 𝟙 (u ≫ x')) ((𝟙 (𝟙 I) ×ₘ γ.hom) ≫ ((λ_ (𝟙 I)).inv ×ₘ 𝟙 (x ≫ u')))).trans
          (congrArg (_ ≫ ·) (S.tensor.map₂_comp _ _)))
      · exact congrArg (_ ≫ ·) (Category.id_comp _).symm
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (fun t => _ ≪≫ t ≪≫ _) h₁).trans (trans_trans_trans _ _ _ _ _)
  rw [h]
  exact (E.trans (α.symm.isoCongr β)).bijective

end Tensor

section Cells

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {X X' : HalfBraided MD}
  {s : X.obj ⟶ X'.obj} {x y : D}

/-- Tensoring with the unit on the right is an equivalence on 1-morphisms. -/
private theorem isEquivalence_right (b c : D) :
    ((tensorRightBy MD.toTensorAssociator MD.tensorUnit.unit).mapFunctor b c).IsEquivalence :=
  have : ((Pseudofunctor.id D).mapFunctor b c).IsEquivalence :=
    inferInstanceAs (𝟭 (b ⟶ c)).IsEquivalence
  FurtherTheory.isEquivalence_mapFunctor_of_equivalence MD.tensorUnit.rightUnitor b c

/-- Tensoring with the unit on the left is an equivalence on 1-morphisms. -/
private theorem isEquivalence_left (b c : D) :
    ((tensorLeftBy MD.toTensorAssociator MD.tensorUnit.unit).mapFunctor b c).IsEquivalence :=
  have : ((Pseudofunctor.id D).mapFunctor b c).IsEquivalence :=
    inferInstanceAs (𝟭 (b ⟶ c)).IsEquivalence
  FurtherTheory.isEquivalence_mapFunctor_of_equivalence MD.tensorUnit.leftUnitor b c

/-- The 1-morphisms of a half-braiding are equivalences. -/
private theorem isEquivalence_braiding (y : D) : Bicategory.IsEquivalence (X.braiding.app y) := by
  obtain ⟨E, hE⟩ := X.braiding.isEquivalence y
  exact (show Bicategory.IsEquivalence (X.braiding.braid.app y) from
    hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)

/-- The rest of the way of a half-braided object past a tensor product is an equivalence. -/
private theorem isEquivalence_rest (x y : D) : Bicategory.IsEquivalence
    (MD.assocApp x X'.obj y ≫ MD.tensorHom (𝟙 x) (X'.braiding.app y)) :=
  (Bicategory.isEquivalence_app MD.associator ((x, X'.obj), y)).comp
    (SymBicatGeneral.isEquivalence_tensorHom _ (.id x) (isEquivalence_braiding y))

/-- A cell at `x ⊗ I` is pasted from a cell at `x` and a given one at the unit `I`. -/
theorem exists_cellsPaste_left
    (δ : CellAt X.braiding.app X'.braiding.app s MD.tensorUnit.unit)
    (ε : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj x MD.tensorUnit.unit)) :
    ∃ γ : CellAt X.braiding.app X'.braiding.app s x,
      CellsPaste X.braiding.monoidality X'.braiding.monoidality γ δ ε := by
  let I := MD.tensorUnit.unit
  let W := whiskerLeftIso (MD.tensorHom (MD.tensorHom s (𝟙 x)) (𝟙 I))
    (X'.braiding.monoidality x I)
  obtain ⟨σ, hσ⟩ := exists_pasteNat_right (isEquivalence_rest x I) (pasteNat
    (MD.assocNat (𝟙 x) s (𝟙 I)) (MD.tensorNat (idNat (𝟙 x)) δ)) (W.symm ≪≫
      pasteNat (MD.assocNat s (𝟙 x) (𝟙 I)) (pasteNat (whiskerRightIso (MD.tensorHomIso (Iso.refl s)
        (MD.tensorIdIso x I)) _ ≪≫ ε ≪≫ whiskerLeftIso _ (MD.tensorHomIso
          (MD.tensorIdIso x I).symm (Iso.refl s))) (MD.assocNat (𝟙 x) (𝟙 I) s)) ≪≫
      whiskerRightIso (X.braiding.monoidality x I) _)
  obtain ⟨γ, rfl⟩ := (bijective_tensorNat_right (isEquivalence_right _ _)).2 σ
  exact ⟨γ, congrArg Iso.hom ((congrArg (W ≪≫ ·) hσ).trans (Iso.self_symm_id_assoc W _))⟩

/-- A cell at `x ⊗ y` is pasted from a given cell at `x` and one at `y`, when tensoring with `x` is
an equivalence on 1-morphisms. -/
theorem exists_cellsPaste_of_isEquivalence
    (hx : ((tensorLeftBy MD.toTensorAssociator x).mapFunctor (MD.tensorObj X.obj y)
      (MD.tensorObj y X'.obj)).IsEquivalence)
    (γ : CellAt X.braiding.app X'.braiding.app s x)
    (ε : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj x y)) :
    ∃ δ : CellAt X.braiding.app X'.braiding.app s y,
      CellsPaste X.braiding.monoidality X'.braiding.monoidality γ δ ε := by
  let W := whiskerLeftIso (MD.tensorHom (MD.tensorHom s (𝟙 x)) (𝟙 y))
    (X'.braiding.monoidality x y)
  have h₁ : Bicategory.IsEquivalence (MD.tensorHom (X.braiding.app x) (𝟙 y)) :=
    SymBicatGeneral.isEquivalence_tensorHom _ (isEquivalence_braiding x) (.id y)
  have h₂ : Bicategory.IsEquivalence (MD.assocApp x X.obj y) :=
    Bicategory.isEquivalence_app MD.associator ((x, X.obj), y)
  obtain ⟨τ, hτ⟩ := exists_pasteNat_left h₁ (MD.tensorNat γ (idNat (𝟙 y))) (W.symm ≪≫
      pasteNat (MD.assocNat s (𝟙 x) (𝟙 y)) (pasteNat (whiskerRightIso (MD.tensorHomIso (Iso.refl s)
        (MD.tensorIdIso x y)) _ ≪≫ ε ≪≫ whiskerLeftIso _ (MD.tensorHomIso
          (MD.tensorIdIso x y).symm (Iso.refl s))) (MD.assocNat (𝟙 x) (𝟙 y) s)) ≪≫
      whiskerRightIso (X.braiding.monoidality x y) _)
  obtain ⟨σ, hσ⟩ := exists_pasteNat_left h₂ (MD.assocNat (𝟙 x) s (𝟙 y)) τ
  obtain ⟨δ, rfl⟩ := (bijective_tensorNat_left hx).2 σ
  subst hσ
  exact ⟨δ, congrArg Iso.hom ((congrArg (W ≪≫ ·) hτ).trans (Iso.self_symm_id_assoc W _))⟩

/-- A cell at `I ⊗ y` is pasted from a given cell at the unit `I` and one at `y`. -/
theorem exists_cellsPaste_right
    (γ : CellAt X.braiding.app X'.braiding.app s MD.tensorUnit.unit)
    (ε : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj MD.tensorUnit.unit y)) :
    ∃ δ : CellAt X.braiding.app X'.braiding.app s y,
      CellsPaste X.braiding.monoidality X'.braiding.monoidality γ δ ε :=
  exists_cellsPaste_of_isEquivalence (isEquivalence_left _ _) γ ε

/-- The cell at `x` is determined by the pasted one at `x ⊗ I`. -/
theorem CellsPaste.left_unique
    {δ : CellAt X.braiding.app X'.braiding.app s MD.tensorUnit.unit}
    {ε : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj x MD.tensorUnit.unit)}
    {γ γ' : CellAt X.braiding.app X'.braiding.app s x}
    (h : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ δ ε)
    (h' : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ' δ ε) : γ = γ' := by
  refine (bijective_tensorNat_right (isEquivalence_right _ _)).1 (Iso.ext
    ((isEquivalence_rest x MD.tensorUnit.unit).whiskerRight_injective ?_))
  exact whiskerRight_eq_of_pasteNat ((cancel_epi _).1 (h.trans h'.symm))

/-- The cell at `y` is determined by the pasted one at `x ⊗ y`, when tensoring with `x` is an
equivalence on 1-morphisms. -/
theorem CellsPaste.right_unique
    (hx : ((tensorLeftBy MD.toTensorAssociator x).mapFunctor (MD.tensorObj X.obj y)
      (MD.tensorObj y X'.obj)).IsEquivalence)
    {γ : CellAt X.braiding.app X'.braiding.app s x}
    {ε : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj x y)}
    {δ δ' : CellAt X.braiding.app X'.braiding.app s y}
    (h : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ δ ε)
    (h' : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ δ' ε) : δ = δ' :=
  (bijective_tensorNat_left hx).1 (Iso.ext
    (eq_of_pasteNat (Bicategory.isEquivalence_app MD.associator ((x, X.obj), y))
      (eq_of_pasteNat (SymBicatGeneral.isEquivalence_tensorHom _ (isEquivalence_braiding x) (.id y))
        ((cancel_epi _).1 (h.trans h'.symm)))))

/-- A 1-morphism isomorphic to one that commutes with cells does. -/
theorem CellsCommute.of_iso {γ : CellAt X.braiding.app X'.braiding.app s x}
    {δ : CellAt X.braiding.app X'.braiding.app s y} {f g : x ⟶ y} (i : f ≅ g)
    (h : CellsCommute X.braiding.squares X'.braiding.squares f γ δ) :
    CellsCommute X.braiding.squares X'.braiding.squares g γ δ :=
  (cellsCommute_iff_naturality _ _ _).2 (Pseudofunctor.StrongTrans.commutes_of_iso
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) i
    ((cellsCommute_iff_naturality _ _ _).1 h))

/-- Every cell at the target of an equivalence commutes with one at its source. -/
theorem exists_cellsCommute (e : Bicategory.Equivalence x y)
    (δ : CellAt X.braiding.app X'.braiding.app s y) :
    ∃ γ, CellsCommute X.braiding.squares X'.braiding.squares e.hom γ δ :=
  (Pseudofunctor.StrongTrans.exists_commutes_source
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) e δ).imp fun _ =>
      (cellsCommute_iff_naturality _ _ _).2

/-- The cell at the source of an equivalence is determined by the one at its target. -/
theorem CellsCommute.source_unique {γ γ' : CellAt X.braiding.app X'.braiding.app s x}
    {δ : CellAt X.braiding.app X'.braiding.app s y} {g : x ⟶ y} (hg : Bicategory.IsEquivalence g)
    (h : CellsCommute X.braiding.squares X'.braiding.squares g γ δ)
    (h' : CellsCommute X.braiding.squares X'.braiding.squares g γ' δ) : γ = γ' :=
  Iso.ext (Pseudofunctor.StrongTrans.eq_of_commutes_source
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) hg
    ((cellsCommute_iff_naturality _ _ _).1 h) ((cellsCommute_iff_naturality _ _ _).1 h'))

/-- If a composite and its first factor, an equivalence, commute with cells then so does the second
factor. -/
theorem CellsCommute.of_comp {z : D} {γ : CellAt X.braiding.app X'.braiding.app s x}
    {δ : CellAt X.braiding.app X'.braiding.app s y} {ε : CellAt X.braiding.app X'.braiding.app s z}
    {f : x ⟶ y} {g : y ⟶ z} (hf : Bicategory.IsEquivalence f)
    (h : CellsCommute X.braiding.squares X'.braiding.squares f γ δ)
    (h' : CellsCommute X.braiding.squares X'.braiding.squares (f ≫ g) γ ε) :
    CellsCommute X.braiding.squares X'.braiding.squares g δ ε := by
  obtain ⟨f', ⟨η⟩, ⟨θ⟩⟩ := hf
  exact ((CellsCommute.inv (e := Bicategory.Equivalence.mkOfAdjointifyCounit η θ) h).comp h').of_iso
    ((α_ f' f g).symm ≪≫ whiskerRightIso θ g ≪≫ λ_ g)

end Cells

end FurtherProofs.EmergentFermions
