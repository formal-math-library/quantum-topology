/-
The cells of the action of endofunctors by evaluation, read along identities.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Cocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationAssociahedron

/-!
# Readings of the cells of the evaluation action

In the evaluation action an endofunctor `G` followed by identities sends `x` to its image under `G`
up to unitors. Along these the cells of the action read as composition constraints of `G` and as
coherence.

* `FurtherProofs.EmergentFermions.reads_actComp`,
  `FurtherProofs.EmergentFermions.reads_actThree`: composites of images.
* `FurtherProofs.EmergentFermions.reads_evalAssocNat`: the naturality of associativity.
* `FurtherProofs.EmergentFermions.reads_evalPentagon`: the pentagonator.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open FarTopology.Fusion.OppEnd (cohThreeTwo reads_of_isTriv' core_readLeft_compVia
  core_readLeft_map₂ core_reads_trans core_via_refl_left core_assocNat_left)

section Plain

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The two trivialisations of the action of an endofunctor at an identity. -/
theorem core_evalTriv (F : R ⥤ᵖ Q) (m : R) :
    trivComp (trivMap F (Iso.refl (𝟙 m))) (Iso.refl (𝟙 (F.obj m))) =
      ρ_ (F.map (𝟙 m)) ≪≫ F.mapId m := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, F.map₂_id]
  simp

/-- The trivialisations of two and of three identities. -/
theorem core_trivUnits (o : Q) : 𝟙 o ◁ (λ_ (𝟙 o)).inv ≫
    (λ_ (𝟙 o ≫ 𝟙 o) ≪≫ λ_ (𝟙 o) ≪≫ Iso.refl (𝟙 o)).hom = (λ_ (𝟙 o) ≪≫ Iso.refl (𝟙 o)).hom := by
  simp only [Iso.trans_hom, Iso.refl_hom, Category.comp_id]
  bicategory

/-- The image of a trivialised 2-morphism between composites of three and of two 1-morphisms. -/
theorem core_readsImagePentagon (F : R ⥤ᵖ Q) {x : R} {f₁ f₂ f₃ g₁ g₂ : x ⟶ x}
    {e₁ : f₁ ≅ 𝟙 x} {e₂ : f₂ ≅ 𝟙 x} {e₃ : f₃ ≅ 𝟙 x} {d₁ : g₁ ≅ 𝟙 x} {d₂ : g₂ ≅ 𝟙 x}
    {π : f₁ ≫ f₂ ≫ f₃ ⟶ g₁ ≫ g₂} (h : IsTriv π (trivComp e₁ (trivComp e₂ e₃)) (trivComp d₁ d₂)) :
    Reads ((F.mapComp₃ f₁ f₂ f₃).inv ≫ F.map₂ π ≫ (F.mapComp g₁ g₂).hom)
      (readComp (trivMap F e₁) (readComp (trivMap F e₂) (trivMap F e₃)))
      (readComp (trivMap F d₁) (trivMap F d₂)) (cohThreeTwo (F.obj x)) :=
  reads_of_isTriv' _ _ _ _ _ ((IsTriv.inv (η := F.mapComp₃ f₁ f₂ f₃)
    ((IsTriv.mapComp_hom F).comp (IsTriv.mapComp_hom F).whiskerLeft)).comp
      ((IsTriv.map₂ F h).comp (IsTriv.mapComp_hom F)))

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- Composites of images under an endofunctor. -/
theorem reads_actComp (G : LinearModuleEnd k A) {g : G ⟶ G} {a b c : M} (x : a ⟶ b) (y : b ⟶ c)
    (e : g.hom.trans.app c ≅ 𝟙 (G.1.obj c)) :
    Reads ((evalData k A).actComp (𝟙 G) g x y).hom
      (readComp (ρ_ (G.1.map x)) (whiskerLeftIso (G.1.map y) e ≪≫ ρ_ _))
      (whiskerLeftIso (G.1.map (x ≫ y)) (λ_ _ ≪≫ e) ≪≫ ρ_ _) (G.1.mapComp x y).inv :=
  (core_reads_trans (Q := M) (Reads.inv (η := (evalData k A).act.mapComp (𝟙 G ×ₘ x) (g ×ₘ y))
    (η' := Iso.refl _) (core_readLeft_compVia (Q := M) e (G.1.mapComp x y)))).of_eq rfl
      (Category.id_comp _)

/-- The image of a 2-morphism between composites of two and three 1-morphisms. -/
theorem reads_actThree (G : LinearModuleEnd k A) {a b c d e : M} {χ : a ⟶ b} {f : b ⟶ e}
    {g : a ⟶ c} {u : c ⟶ d} {r : d ⟶ e} (ω : χ ≫ f ≅ g ≫ u ≫ r) :
    Reads ((evalData k A).actComp (𝟙 G) (𝟙 G) χ f ≪≫
        (evalData k A).actHomIso (whiskerLeftIso (𝟙 G) (λ_ (𝟙 G)).symm) ω ≪≫
        ((evalData k A).actComp (𝟙 G) (𝟙 G ≫ 𝟙 G) g (u ≫ r)).symm ≪≫
        whiskerLeftIso _ ((evalData k A).actComp (𝟙 G) (𝟙 G) u r).symm).hom
      (readComp (ρ_ (G.1.map χ)) (ρ_ (G.1.map f)))
      (readComp (ρ_ (G.1.map g)) (readComp (ρ_ (G.1.map u)) (ρ_ (G.1.map r))))
      ((G.1.mapComp χ f).inv ≫ G.1.map₂ ω.hom ≫ (G.1.mapComp g (u ≫ r)).hom ≫
        G.1.map g ◁ (G.1.mapComp u r).hom) := by
  have h₁ := reads_actComp k A G (g := 𝟙 G) χ f (Iso.refl _)
  have h₂ : Reads ((evalData k A).actHomIso (whiskerLeftIso (𝟙 G) (λ_ (𝟙 G)).symm) ω).hom
      (whiskerLeftIso (G.1.map (χ ≫ f)) (λ_ _ ≪≫ Iso.refl (𝟙 _)) ≪≫ ρ_ _)
      (whiskerLeftIso (G.1.map (g ≫ u ≫ r)) (λ_ _ ≪≫ λ_ _ ≪≫ Iso.refl (𝟙 _)) ≪≫ ρ_ _)
      (G.1.map₂ ω.hom) :=
    core_readLeft_map₂ (Q := M) _ _ _ _ (core_trivUnits (Q := M) _)
  have h₃ := Reads.inv (η := (evalData k A).actComp (𝟙 G) (𝟙 G ≫ 𝟙 G) g (u ≫ r))
    (η' := (G.1.mapComp g (u ≫ r)).symm)
    (reads_actComp k A G (g := 𝟙 G ≫ 𝟙 G) g (u ≫ r) (λ_ _ ≪≫ Iso.refl (𝟙 _)))
  have h₄ := Reads.inv (η := (evalData k A).actComp (𝟙 G) (𝟙 G) u r)
    (η' := (G.1.mapComp u r).symm) (reads_actComp k A G (g := 𝟙 G) u r (Iso.refl _))
  exact core_reads_congr (Q := M)
    (h₁.comp (h₂.comp (h₃.comp (h₄.whiskerLeft (ep := ρ_ (G.1.map g))))))
    (congrArg (readComp _) (core_via_refl_left (Q := M) _))
    (congrArg (readComp _) (congrArg (readComp _) (core_via_refl_left (Q := M) _)))

/-- The naturality of associativity at an image reads as an identity square. -/
theorem reads_evalAssocNat (a b : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    Reads (((evalData k A).actHomIso ((OppEnd.monoidal k A).tensorIdIso a b).symm
          (Iso.refl x)).hom ▷ (evalData k A).assocApp a b m' ≫
        ((evalData k A).assocNat (𝟙 a) (𝟙 b) x).hom)
      (readComp (ρ_ _) (Iso.refl (𝟙 _)))
      (readComp (Iso.refl (𝟙 _)) (ρ_ _ ≪≫ a.1.map₂Iso (ρ_ (b.1.map x))))
      ((ρ_ (a.1.map (b.1.map x))).hom ≫ (λ_ _).inv) := by
  have h : (cellIso k A ((OppEnd.monoidal k A).tensorIdIso a b) m').inv ≫
      (ρ_ (a.1.map (𝟙 (b.1.obj m'))) ≪≫ a.1.mapId (b.1.obj m')).hom = 𝟙 _ :=
    (congrArg (_ ≫ ·) (cellApp_tensorIdIso k A m').symm).trans (Iso.inv_hom_id _)
  refine core_idSquarePre (Q := M) ?_
    (core_assocNat_left (P := M) (Q := M) b.1.toPseudofunctor a.1.toPseudofunctor (g := x))
  exact core_reads_congr (Q := M) ((core_readLeft_map₂ (Q := M) _ _ (Iso.refl (𝟙 _)) _ h).of_eq rfl
    (PrelaxFunctor.map₂_id _ _)) (core_via_refl_left (Q := M) _) rfl

/-- The pentagonator of the action reads as coherence. -/
theorem reads_evalPentagon (a b c : LinearModuleEnd k A) (m : M) :
    Reads (evalPentagon k A a b c m).hom
      (readComp (evalTriv k A ((OppEnd.monoidal k A).tensorObj
          ((OppEnd.monoidal k A).tensorObj a b) c) m)
        (readComp (Iso.refl (𝟙 _)) (evalTriv k A a (b.1.obj (c.1.obj m)))))
      (readComp (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)))
      (cohThreeTwo (Q := M) (a.1.obj (b.1.obj (c.1.obj m)))) :=
  reads_of_isTriv' (Q := M) _ _ _ _ _ (IsTriv.of_iso (Q := M) _ _)

end FurtherProofs.EmergentFermions

end
