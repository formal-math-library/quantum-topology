/-
The associativity axiom for the comparison of tensor products.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.HTA1
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpOmegaNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TripleBraidCocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TripleFrames

/-!
# The associativity axiom for the comparison of tensor products

The comparison of tensor products for half-braided endofunctors of a module 2-category is the
braiding at every object, and its associativity cell compares the two orders in which three
half-braided endofunctors pass each other. The associativity axiom of a monoidal homomorphism is
therefore the cocycle law for these comparisons.

* `FurtherProofs.EmergentFermions.sharpOmega_hta1`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

section

variable {F : P ⥤ᵖ Q}

/-- The inverse of a square over an identity, read along its second side only. -/
theorem core_readsOverInverse {x : P} {z : Q} {e e' T T' : z ⟶ F.obj x} {g : z ⟶ z}
    {F₀ : F.obj x ⟶ F.obj x} {r : T ≅ e} {r' : T' ≅ e'} {i : g ≅ 𝟙 z} {l : F₀ ≅ F.map (𝟙 x)}
    {n : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 x)} {η : g ≫ T' ≅ T ≫ F₀}
    (h : Reads η.hom (readComp (i ≪≫ Iso.refl (𝟙 z)) r') (readComp r l) n.hom) :
    Reads η.inv (readComp r (Iso.refl F₀)) (readComp i r')
      (e ◁ (l ≪≫ F.mapId x).hom ≫ (ρ_ e).hom ≫ (overId F n).symm.hom ≫ (λ_ e').inv ≫
        (Iso.refl (𝟙 z)).inv ▷ e') := by
  rw [Iso.trans_refl] at h
  have h' := Reads.inv (η' := n) h
  have hn : n.inv = e ◁ (F.mapId x).hom ≫ (ρ_ e).hom ≫ (overId F n).symm.hom ≫ (λ_ e').inv := by
    simp [overId]
  unfold Reads at h' ⊢
  rw [h', hn]
  simp [readComp]

/-- The inverse of a cell between identities, read along its sides. -/
theorem core_readsCellInverse {x : P} {y : Q} {c c' T T' E : F.obj x ⟶ y} {g : F.obj x ⟶ F.obj x}
    {f : y ⟶ y} {r : T ≅ c} {r' : T' ≅ c'} {s : c ≅ E} {s' : c' ≅ E} {j : g ≅ F.map (𝟙 x)}
    {i : f ≅ 𝟙 y} {η : g ≫ T' ≅ T ≫ f}
    (h : Reads η.hom (readComp (j ≪≫ F.map₂Iso (Iso.refl (𝟙 x))) (r' ≪≫ s')) (readComp (r ≪≫ s) i)
      ((F.mapId x).hom ▷ E ≫ (λ_ E).hom ≫ (ρ_ E).inv)) :
    Reads η.inv (readComp r (Iso.refl f)) (readComp j r')
      (c ◁ i.hom ≫ (ρ_ c).hom ≫ (s ≪≫ s'.symm).hom ≫ (λ_ c').inv ≫
        (F.map₂Iso (Iso.refl (𝟙 x)) ≪≫ F.mapId x).inv ▷ c') := by
  have hF : F.map₂Iso (Iso.refl (𝟙 x)) ≪≫ F.mapId x = F.mapId x :=
    Iso.ext ((congrArg (· ≫ _) (F.map₂_id (𝟙 x))).trans (Category.id_comp _))
  rw [hF]
  unfold Reads at h ⊢
  rw [Iso.inv_comp_eq]
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    PrelaxFunctor.map₂Iso_hom, F.map₂_id, Category.comp_id, Bicategory.whiskerLeft_id,
    Iso.symm_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at h ⊢
  have e : c ◁ i.hom ≫ (ρ_ c).hom ≫ s.hom = s.hom ▷ f ≫ E ◁ i.hom ≫ (ρ_ E).hom := by
    rw [← whisker_exchange_assoc, ← rightUnitor_naturality]
  rw [reassoc_of% e, reassoc_of% h]
  have e' : F.map (𝟙 x) ◁ s'.hom ≫ (F.mapId x).hom ▷ E ≫ (λ_ E).hom ≫ s'.inv ≫ (λ_ c').inv ≫
      (F.mapId x).inv ▷ c' = 𝟙 _ := by
    rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  rw [Iso.inv_hom_id_assoc, e', Category.comp_id]

/-- The two ways to read a composite of three half-braidings. -/
theorem core_readTriple {x y z : P} {w : Q} {T' : w ⟶ F.obj z} {p : w ⟶ F.obj x} {q : x ⟶ y}
    {d : y ⟶ z} {v : x ⟶ z} {u : w ⟶ F.obj y} (r : T' ≅ u ≫ F.map d) (s : u ≅ p ≫ F.map q)
    (e : v ≅ q ≫ d) :
    (r ≪≫ whiskerRightIso s (F.map d)) ≪≫
        (whiskerLeftIso p (F.map₂Iso e ≪≫ F.mapComp q d) ≪≫ (α_ _ _ _).symm).symm =
      r ≪≫ whiskerRightIso s (F.map d) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso p ((F.mapComp q d).symm ≪≫ F.map₂Iso e.symm) :=
  Iso.trans_assoc _ _ _

end

/-- A reading of a cell between identities, moved along its sides. -/
theorem core_readsMoved {a b : Q} {g g' : a ⟶ a} {T T' E D : a ⟶ b} {f : b ⟶ b} {j : g ≅ g'}
    {i : g' ≅ 𝟙 a} {s : T' ≅ E} {r : T ≅ D} {e : D ≅ E} {l : f ≅ 𝟙 b} {η : g ≫ T' ⟶ T ≫ f}
    (h : Reads η (readComp (j ≪≫ i) s) (readComp (r ≪≫ e) (l ≪≫ Iso.refl (𝟙 b)))
      ((λ_ E).hom ≫ (ρ_ E).inv)) :
    Reads η (readComp j (s ≪≫ e.symm)) (readComp r l) (i.hom ▷ D ≫ (λ_ D).hom ≫ (ρ_ D).inv) := by
  unfold Reads at h ⊢
  rw [← cancel_mono (e.hom ▷ 𝟙 b)]
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    Category.comp_id, Iso.symm_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Category.assoc] at h ⊢
  rw [whisker_exchange, h]
  simp [whisker_exchange_assoc]

/-- The inverse naturality of a transformation, read at another 1-morphism. -/
theorem core_readsNatInverse {F G : P ⥤ᵖ Q} (θ : F ⟶ G) {x y : P} {t t' : x ⟶ y} (e : t ≅ t')
    {T : F.obj x ⟶ G.obj x} {T' : F.obj y ⟶ G.obj y} {N : F.map t ≫ T' ≅ T ≫ G.map t}
    {r : T ≅ θ.app x} {r' : T' ≅ θ.app y} (h : SquareComm N (θ.naturality t) r.hom r'.hom) :
    Reads N.inv (readComp r (G.map₂Iso e)) (readComp (F.map₂Iso e) r')
      (θ.naturality t').symm.hom := by
  unfold SquareComm at h
  unfold Reads
  have hn := θ.naturality_naturality e.hom
  rw [Iso.inv_comp_eq, Iso.symm_hom]
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [← reassoc_of% h, ← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id, whisker_exchange]

/-- Identities around a cell between composites. -/
theorem core_readsStrict {a b c d e : Q} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a ⟶ e}
    {g' : e ⟶ d} (π : f ≫ g ≫ h ⟶ f' ≫ g') :
    Reads ((f ◁ 𝟙 (g ≫ h) ≫ 𝟙 (f ≫ g ≫ h)) ≫ π ≫ 𝟙 (f' ≫ g'))
      (readComp (Iso.refl f) (readComp (Iso.refl g) (Iso.refl h)))
      (readComp (Iso.refl f') (Iso.refl g')) π := by
  simp [Reads, readComp]

/-- An identity beside a cell. -/
theorem core_padUnit {a b c d : Q} (t : a ⟶ b) (j : b ⟶ c) {v : a ⟶ d} {w : d ⟶ c}
    (K : t ≫ j ≅ v ≫ w) {g : a ⟶ c} (l : v ≫ w ⟶ g) : t ◁ (ρ_ j).hom ≫ K.hom ≫ l =
      (whiskerLeftIso t (whiskerLeftIso j (Iso.refl (𝟙 c)) ≪≫ ρ_ j) ≪≫ K).hom ≫ l := by
  simp

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y Z W : HalfBraided (LinearModuleEnd.monoidal k A)) (m : M)

/-- The comparison is natural at an associator in first place: the exchange with the associator. -/
theorem reads_sharpTensorNat_assocRight : Reads (cellApp k (evalModule k A)
      ((sharpTensorNat L (L.tensorAssociator.assocApp X Y Z) (𝟙 W)).inv ≫
        ((OppEnd.monoidal k (evalModule k A)).tensorHomIso (Iso.refl _) (sharp.mapId W)).hom ▷
          (sharpTensor L).app (L.tensor.obj (X, L.tensor.obj (Y, Z)), W)) m)
    (readComp (readSharpTensor L (L.tensor.obj (L.tensor.obj (X, Y), Z)) W m)
      (Iso.refl (OppEnd.mapAt k (evalModule k A) sharp
        (L.tensorAssociator.tensorHom (L.tensorAssociator.assocApp X Y Z) (𝟙 W)) m)))
    (readComp (OppEnd.readRight k (evalModule k A) (sharp.map (L.tensorAssociator.assocApp X Y Z))
        (sharpObj W) m) (readSharpTensor L (L.tensor.obj (X, L.tensor.obj (Y, Z))) W m))
    (sharpApp W (L.tensor.obj (L.tensor.obj (X, Y), Z)).obj m ◁
        (OppEnd.readLeft k A W.obj ((LinearModuleEnd.monoidal k A).assocApp X.obj Y.obj Z.obj) m ≪≫
          W.obj.1.mapId _).hom ≫
      (ρ_ _).hom ≫ (overId W.obj.1.toPseudofunctor (exchangeSquare (sharpFunctor W)
        ((LinearModuleEnd.monoidal k A).assocApp X.obj Y.obj Z.obj) m)).symm.hom ≫ (λ_ _).inv ≫
        (Iso.refl (𝟙 _)).inv ▷ _) := by
  rw [exchangeSquare_sharpFunctor]
  exact core_readsOverInverse (P := M) (Q := M) (F := W.obj.1.toPseudofunctor)
    (η := cellIso k (evalModule k A) (whiskerRightIso
        ((OppEnd.monoidal k (evalModule k A)).tensorHomIso
          (Iso.refl (sharp.map (L.tensorAssociator.assocApp X Y Z))) (sharp.mapId W).symm)
          ((sharpTensor L).app (L.tensor.obj (X, L.tensor.obj (Y, Z)), W)) ≪≫
        sharpTensorNat L (L.tensorAssociator.assocApp X Y Z) (𝟙 W)) m)
    (reads_sharpTensorNat_right L (L.tensorAssociator.assocApp X Y Z) W m)

/-- The cell of an associator compares the two readings of a threefold half-braiding. -/
theorem reads_centreAssociatorCell : Reads
    (cellApp k A (TwoHalfBraiding.Hom.cell (L.tensorAssociator.assocApp Y Z W) X.obj).hom m)
    (readComp (OppEnd.readLeft k A X.obj
        ((LinearModuleEnd.monoidal k A).assocApp Y.obj Z.obj W.obj) m)
      (readTripleBraiding L X Y Z W m))
    (readComp (readTensorBraiding (L.tensor.obj (Y, Z)) W X.obj m) (OppEnd.readRight k A
      ((LinearModuleEnd.monoidal k A).assocApp Y.obj Z.obj W.obj) X.obj m))
    ((X.obj.1.mapId _).hom ▷ _ ≫ (λ_ _).hom ≫ (ρ_ _).inv) :=
  core_reads_congr (core_readsMoved (Q := M) (reads_endAssociatorCell L Y Z W X.obj m))
    (congrArg (readComp _) (core_readTriple (Q := M) (F := W.obj.1.toPseudofunctor) _ _ _)) rfl

/-- The comparison is natural at an associator in second place: it compares the two readings of a
threefold half-braiding. -/
theorem reads_sharpTensorNat_assocLeft : Reads (cellApp k (evalModule k A)
      ((sharpTensorNat L (𝟙 X) (L.tensorAssociator.assocApp Y Z W)).inv ≫
        ((OppEnd.monoidal k (evalModule k A)).tensorHomIso (sharp.mapId X) (Iso.refl _)).hom ▷
          (sharpTensor L).app (X, L.tensor.obj (Y, L.tensor.obj (Z, W)))) m)
    (readComp (readSharpTensor L X (L.tensor.obj (L.tensor.obj (Y, Z), W)) m)
      (Iso.refl (OppEnd.mapAt k (evalModule k A) sharp
        (L.tensorAssociator.tensorHom (𝟙 X) (L.tensorAssociator.assocApp Y Z W)) m)))
    (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X)
        (sharp.map (L.tensorAssociator.assocApp Y Z W)) m)
      (readSharpTensor L X (L.tensor.obj (Y, L.tensor.obj (Z, W))) m))
    (sharpApp (L.tensor.obj (L.tensor.obj (Y, Z), W)) X.obj m ◁ (OppEnd.readRight k A
        ((LinearModuleEnd.monoidal k A).assocApp Y.obj Z.obj W.obj) X.obj m).hom ≫
      (ρ_ _).hom ≫ (readTensorBraiding (L.tensor.obj (Y, Z)) W X.obj m ≪≫
        (readTripleBraiding L X Y Z W m).symm).hom ≫ (λ_ _).inv ≫
          (X.obj.1.map₂Iso (Iso.refl (𝟙 _)) ≪≫ X.obj.1.mapId _).inv ▷ _) := by
  exact core_readsCellInverse (P := M) (Q := M) (F := X.obj.1.toPseudofunctor)
    (η := cellIso k (evalModule k A) (whiskerRightIso
        ((OppEnd.monoidal k (evalModule k A)).tensorHomIso (sharp.mapId X).symm
          (Iso.refl (sharp.map (L.tensorAssociator.assocApp Y Z W))))
          ((sharpTensor L).app (X, L.tensor.obj (Y, L.tensor.obj (Z, W)))) ≪≫
        sharpTensorNat L (𝟙 X) (L.tensorAssociator.assocApp Y Z W)) m)
    (reads_sharpTensorNat_left L X (L.tensorAssociator.assocApp Y Z W) m
      (reads_centreAssociatorCell L X Y Z W m))

/-- The image of the pentagonator of the centre. -/
theorem reads_sharpPentagonator : Reads (cellApp k (evalModule k A)
    ((sharp.mapComp₃ _ _ _).inv ≫ sharp.map₂ (L.monoidal.pentagonator.app X Y Z W).hom ≫
      (sharp.mapComp _ _).hom) m)
    (readComp (Iso.refl _) (readComp (Iso.refl _) (Iso.refl _)))
    (readComp (Iso.refl _) (Iso.refl _))
    (cellApp k A
      ((LinearModuleEnd.monoidal k A).pentagonator.app X.obj Y.obj Z.obj W.obj).hom m) := by
  exact core_readsStrict (Q := M) _

/-- **The associativity axiom for the comparison of tensor products.** -/
theorem sharpOmega_hta1 : TensorComparison.HTA1 (S := L.monoidal.toTensorAssociator)
    (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
    (sharpTensorEquivalence L).hom (sharpOmega L) L.monoidal.pentagonator
    (OppEnd.monoidal k (evalModule k A)).pentagonator := by
  intro X Y Z W
  refine OppEnd.hta1_of_readings k (evalModule k A) (S := L.tensorAssociator) (F := sharp)
    (sharpTensor L) L.monoidal.pentagonator (sharpOmega L) (fun x y n ↦ sharpApp y x.obj n)
    (fun x y n ↦ readSharpTensor L x y n)
    (fun x y z n ↦ whiskerLeftIso _ (whiskerLeftIso _ (Iso.refl (𝟙 _)) ≪≫ ρ_ _) ≪≫
      tripleBraid x y z n)
    (fun x y z n ↦ (reads_sharpOmega L x y z n).of_eq rfl (core_padUnit (Q := M) _ _ _ _)) X Y Z W
    _ (fun m ↦ reads_sharpTensorNat_assocRight L X Y Z W m)
    _ (fun m ↦ reads_sharpTensorNat_assocLeft L X Y Z W m)
    _ (fun m ↦ reads_sharpPentagonator L X Y Z W m)
    (fun m ↦ ((Y.braiding.app X.obj).hom.trans.naturality (sharpApp W Z.obj m)).symm.hom)
    (fun m ↦ core_readsNatInverse (Q := M) (P := M) (Y.braiding.app X.obj).hom.trans
      (readSharpTensor L Z W m) (squareComm_sharpTensor_naturality L X Y _))
    (fun m ↦ ?_)
  exact core_tripleFrames (Q := M) (P := M) (G := X.obj.1.toPseudofunctor) _ _ _ _ _ _ _ _
    (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _))
    (OppEnd.readLeft k A W.obj ((LinearModuleEnd.monoidal k A).assocApp X.obj Y.obj Z.obj) m ≪≫
      W.obj.1.mapId _) (Iso.refl (𝟙 _))
    (OppEnd.readRight k A ((LinearModuleEnd.monoidal k A).assocApp Y.obj Z.obj W.obj) X.obj m)
    (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _))
    (reads_endPentagonator X.obj Y.obj Z.obj W.obj m) (tripleBraid_cocycle L X Y Z W m)

end FurtherProofs.EmergentFermions

end
