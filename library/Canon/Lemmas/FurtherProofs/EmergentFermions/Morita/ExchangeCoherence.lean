/-
Half-braided endofunctors are module 2-functors over the endofunctors: the associativity axiom.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationReading
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeAssociativity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeCocycle

/-!
# The associativity axiom of the exchange with the endofunctors

The exchange of a half-braided endofunctor with the other endofunctors has associativity cells, the
splittings of the half-braiding at composites. They obey the axiom of a module 2-functor, since both
ways to split the half-braiding at a composite of three agree.

* `FurtherProofs.EmergentFermions.core_assocAxiom`: the axiom from readings of its cells.
* `FurtherProofs.EmergentFermions.sharpAssoc_axiom`: the axiom for the exchange.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell overCell_naturality_id)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

open FarTopology.Fusion.OppEnd (cohThreeTwo)

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Squares over identities whose composite is an identity compare in inverse ways. -/
theorem core_overId_comp (F : R ⥤ᵖ Q) {x : R} {z : Q} {e e' : z ⟶ F.obj x}
    {n : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 x)} {n' : 𝟙 z ≫ e ≅ e' ≫ F.map (𝟙 x)}
    (h : F.OverCell (F.compOver n n') (F.idOver e) (λ_ (𝟙 z)).hom (λ_ (𝟙 x)).hom) :
    (overId F n').hom ≫ (overId F n).hom = 𝟙 e := by
  have e₀ {e e' : z ⟶ F.obj x} (n : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 x)) :
      n = λ_ e' ≪≫ overId F n ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e (F.mapId x).symm :=
    Iso.ext (by simp [overId])
  have h₁ := h =≫ (e ◁ (F.mapId x).hom ≫ (ρ_ e).hom)
  rw [e₀ n, e₀ n'] at h₁
  simp only [Pseudofunctor.compOver, Pseudofunctor.idOver, sqVPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, F.map₂_left_unitor,
    Bicategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id,
    Category.comp_id] at h₁
  generalize (overId F n).hom = g at *
  generalize (overId F n').hom = g' at *
  rw [← cancel_epi ((λ_ (𝟙 z)).hom ▷ e ≫ (λ_ e).hom), Category.comp_id]
  refine Eq.trans (Eq.symm ?_) h₁.symm
  calc
    _ = 𝟙 _ ⊗≫ g' ⊗≫ (e' ◁ (F.mapId x).inv ≫ g ▷ F.map (𝟙 x)) ⊗≫
          e ◁ ((F.mapId x).inv ≫ (F.mapId x).hom) ▷ F.map (𝟙 x) ⊗≫ e ◁ (F.mapId x).hom ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g' ⊗≫ g ⊗≫ e ◁ (F.mapId x).inv ⊗≫ e ◁ (F.mapId x).hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ g' ⊗≫ g ⊗≫ e ◁ ((F.mapId x).inv ≫ (F.mapId x).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The inverse of a square over an identity reads as the inverse comparison of its sides. -/
theorem core_reads_overId (F : R ⥤ᵖ Q) {x : R} {z : Q} {e e' : z ⟶ F.obj x} {u u' : z ⟶ z}
    {f : x ⟶ x} {n : u ≫ e' ≅ e ≫ F.map f} {n' : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 x)} {α : u ⟶ u'}
    {s : u' ≅ 𝟙 z} {t : f ≅ 𝟙 x} (h : F.OverCell n n' (α ≫ s.hom) t.hom) :
    Reads (n.inv ≫ α ▷ e') (readComp (Iso.refl e) (trivMap F t)) (readComp s (Iso.refl e'))
      ((ρ_ e).hom ≫ (overId F n').inv ≫ (λ_ e').inv) := by
  have h' : α ▷ e' ≫ s.hom ▷ e' ≫ n'.hom = n.hom ≫ e ◁ F.map₂ t.hom := by
    rw [← comp_whiskerRight_assoc]
    exact h
  have h'' : n.inv ≫ α ▷ e' ≫ s.hom ▷ e' = e ◁ F.map₂ t.hom ≫ n'.inv := by
    rw [Iso.inv_comp_eq, ← cancel_mono n'.hom]
    simp only [Category.assoc, h', Iso.inv_hom_id, Category.comp_id]
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    Category.assoc, h'', Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id, PrelaxFunctor.map₂Iso_hom, Bicategory.whiskerLeft_comp]
  simp [overId]

/-- A square over the square of an identity. -/
theorem core_reads_idOver (F : R ⥤ᵖ Q) {x : R} {z : Q} {e : z ⟶ F.obj x} {u : z ⟶ z}
    {f : x ⟶ x} {n : u ≫ e ≅ e ≫ F.map f} {s : u ≅ 𝟙 z} {t : f ≅ 𝟙 x}
    (h : F.OverCell n (F.idOver e) s.hom t.hom) :
    Reads n.inv (readComp (Iso.refl e) (trivMap F t)) (readComp s (Iso.refl e))
      ((ρ_ e).hom ≫ (λ_ e).inv) :=
  (core_reads_overId F (α := 𝟙 u) (h.of_eq (Category.id_comp _).symm rfl)).of_eq (by simp)
    (by simp [overId, Pseudofunctor.idOver])

/-- An associativity cell reads as the comparison it is padded from. -/
theorem core_readsAssoc (F : R ⥤ᵖ Q) {x : R} {z y : Q} {χ : z ⟶ F.obj x} {u v : z ⟶ y}
    {r : y ⟶ F.obj x} (s : χ ≅ v ≫ r) (i : u ≅ v) :
    Reads (whiskerLeftIso χ (F.mapId x) ≪≫ ρ_ χ ≪≫ s ≪≫ (λ_ _ ≪≫ whiskerRightIso i r).symm).hom
      (readComp (Iso.refl χ) (trivMap F (Iso.refl (𝟙 x))))
      (readComp (Iso.refl (𝟙 z)) (readComp i (Iso.refl r)))
      ((ρ_ χ).hom ≫ s.hom ≫ (λ_ _).inv) := by
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, F.map₂_id]
  simp

/-- The image of an associativity cell. -/
theorem core_readsAssocMap (F : R ⥤ᵖ Q) {x y z : R} {χ : x ⟶ z} {f : z ⟶ z} {u v : x ⟶ y}
    {r : y ⟶ z} (e : f ≅ 𝟙 z) (s : χ ≅ v ≫ r) (i : u ≅ v) :
    Reads ((F.mapComp χ f).inv ≫ F.map₂ (whiskerLeftIso χ e ≪≫ ρ_ χ ≪≫ s ≪≫
          (λ_ _ ≪≫ whiskerRightIso i r).symm).hom ≫ (F.mapComp (𝟙 x) (u ≫ r)).hom ≫
          F.map (𝟙 x) ◁ (F.mapComp u r).hom)
      (readComp (Iso.refl (F.map χ)) (trivMap F e))
      (readComp (F.mapId x) (readComp (F.map₂Iso i) (Iso.refl (F.map r))))
      ((ρ_ _).hom ≫ (F.map₂ s.hom ≫ (F.mapComp v r).hom) ≫ (λ_ _).inv) := by
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, id_whiskerRight,
    Category.id_comp, Category.assoc, PrelaxFunctor.map₂_comp, Bicategory.whiskerLeft_comp]
  have h : F.map₂ (λ_ (u ≫ r)).inv ≫ (F.mapComp (𝟙 x) (u ≫ r)).hom =
      (λ_ (F.map (u ≫ r))).inv ≫ (F.mapId x).inv ▷ F.map (u ≫ r) := by
    rw [F.mapComp_id_left_hom, ← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id, Category.id_comp]
  rw [reassoc_of% h, F.map₂_whisker_left, F.map₂_right_unitor, F.map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h' : (F.mapId x).inv ▷ F.map (u ≫ r) ≫ F.map (𝟙 x) ◁ (F.mapComp u r).hom ≫
      (F.mapId x).hom ▷ (F.map u ≫ F.map r) = 𝟙 (F.obj x) ◁ (F.mapComp u r).hom := by
    rw [← whisker_exchange_assoc, inv_hom_whiskerRight, Category.comp_id]
  rw [reassoc_of% h']
  have h'' : F.map₂ i.inv ▷ F.map r ≫ F.map₂ i.hom ▷ F.map r = 𝟙 _ := by
    rw [← comp_whiskerRight, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id, id_whiskerRight]
  simp [reassoc_of% h'']

/-- The trivialisation through the left unitor. -/
theorem core_evalTriv_left (F : R ⥤ᵖ Q) (m : R) : (F.mapId m).hom ▷ 𝟙 (F.obj m) ≫ (λ_ _).hom =
    (trivComp (trivMap F (Iso.refl (𝟙 m))) (Iso.refl (𝟙 (F.obj m)))).hom := by
  rw [core_evalTriv]
  simp

/-- The trivialisation after the image of a 2-morphism. -/
theorem core_evalTriv_map (F : R ⥤ᵖ Q) {m : R} {f : m ⟶ m} (φ : f ⟶ 𝟙 m) :
    (F.map₂ φ ≫ (F.mapId m).hom) ▷ 𝟙 (F.obj m) ≫ (λ_ (𝟙 (F.obj m))).hom =
      (F.map₂ φ ▷ 𝟙 (F.obj m) ≫ F.map (𝟙 m) ◁ 𝟙 (𝟙 (F.obj m))) ≫
        (trivComp (trivMap F (Iso.refl (𝟙 m))) (Iso.refl (𝟙 (F.obj m)))).hom := by
  rw [core_evalTriv]
  simp

/-- **The associativity axiom from readings of its cells.** -/
theorem core_assocAxiom {o o₁ o₂ o' : Q} {χ₁ χ₂ : o ⟶ o'} {f₁ f₂ f₃ f₄ f₅ : o' ⟶ o'}
    {g₁ g₂ g₃ g₄ g₅ : o ⟶ o} {u u₀ : o ⟶ o₂} {h₁ : o₂ ⟶ o₂} {r : o₂ ⟶ o'} {p p₁ p₂ : o ⟶ o₁}
    {q q₂ : o₁ ⟶ o₂} {v : o₁ ⟶ o'} {j : o₁ ⟶ o₁} {ef₁ : f₁ ≅ 𝟙 o'} {ef₂ : f₂ ≅ 𝟙 o'}
    {ef₃ : f₃ ≅ 𝟙 o'} {ef₄ : f₄ ≅ 𝟙 o'} {ef₅ : f₅ ≅ 𝟙 o'} {eg₁ : g₁ ≅ 𝟙 o} {eg₂ : g₂ ≅ 𝟙 o}
    {eg₃ : g₃ ≅ 𝟙 o} {eg₄ : g₄ ≅ 𝟙 o} {eg₅ : g₅ ≅ 𝟙 o} {ej : j ≅ 𝟙 o₁} {eh : h₁ ≅ 𝟙 o₂}
    {eu : u ≅ u₀} {ep₁ : p₁ ≅ p} {ep₂ : p₂ ≅ p} {eq : q₂ ≅ q}
    {N₁ : χ₁ ≫ f₁ ⟶ g₁ ≫ χ₂} {W₁ : χ₂ ≫ f₂ ⟶ g₂ ≫ u ≫ r} {N₂ : r ≫ f₃ ⟶ h₁ ≫ r}
    {Ψ : u ≫ h₁ ⟶ g₃ ≫ p₂ ≫ q₂} {π : g₁ ≫ g₂ ≫ g₃ ⟶ g₄ ≫ g₅} {ϖ : f₁ ≫ f₂ ≫ f₃ ⟶ f₄ ≫ f₅}
    {W₂ : χ₁ ≫ f₄ ⟶ g₄ ≫ p₁ ≫ v} {W₃ : v ≫ f₅ ⟶ j ≫ q₂ ≫ r} {N₃ : p₁ ≫ j ⟶ g₅ ≫ p₂}
    {R : χ₁ ⟶ χ₂} {s₂ : χ₂ ⟶ u₀ ≫ r} {t : u₀ ⟶ p ≫ q} {s₁ : χ₁ ⟶ p ≫ v} {s₃ : v ⟶ q ≫ r}
    (hN₁ : Reads N₁ (readComp (Iso.refl χ₁) ef₁) (readComp eg₁ (Iso.refl χ₂))
      ((ρ_ χ₁).hom ≫ R ≫ (λ_ χ₂).inv))
    (hW₁ : Reads W₁ (readComp (Iso.refl χ₂) ef₂) (readComp eg₂ (readComp eu (Iso.refl r)))
      ((ρ_ χ₂).hom ≫ s₂ ≫ (λ_ (u₀ ≫ r)).inv))
    (hN₂ : Reads N₂ (readComp (Iso.refl r) ef₃) (readComp eh (Iso.refl r))
      ((ρ_ r).hom ≫ (λ_ r).inv))
    (hΨ : Reads Ψ (readComp eu eh) (readComp eg₃ (readComp ep₂ eq))
      ((ρ_ u₀).hom ≫ t ≫ (λ_ (p ≫ q)).inv))
    (hπ : Reads π (readComp eg₁ (readComp eg₂ eg₃)) (readComp eg₄ eg₅) (cohThreeTwo o))
    (hϖ : Reads ϖ (readComp ef₁ (readComp ef₂ ef₃)) (readComp ef₄ ef₅) (cohThreeTwo o'))
    (hW₂ : Reads W₂ (readComp (Iso.refl χ₁) ef₄) (readComp eg₄ (readComp ep₁ (Iso.refl v)))
      ((ρ_ χ₁).hom ≫ s₁ ≫ (λ_ (p ≫ v)).inv))
    (hW₃ : Reads W₃ (readComp (Iso.refl v) ef₅) (readComp ej (readComp eq (Iso.refl r)))
      ((ρ_ v).hom ≫ s₃ ≫ (λ_ (q ≫ r)).inv))
    (hN₃ : Reads N₃ (readComp ep₁ ej) (readComp eg₅ ep₂) ((ρ_ p).hom ≫ (λ_ p).inv))
    (h : R ≫ s₂ ≫ t ▷ r = s₁ ≫ p ◁ s₃ ≫ (α_ p q r).inv) :
    𝟙 (χ₁ ≫ f₁ ≫ f₂ ≫ f₃) ⊗≫ N₁ ▷ (f₂ ≫ f₃) ⊗≫ g₁ ◁ W₁ ▷ f₃ ⊗≫ (g₁ ≫ g₂ ≫ u) ◁ N₂ ⊗≫
        (g₁ ≫ g₂) ◁ Ψ ▷ r ⊗≫ π ▷ (p₂ ≫ q₂ ≫ r) ⊗≫ 𝟙 (g₄ ≫ g₅ ≫ p₂ ≫ q₂ ≫ r) =
      𝟙 _ ⊗≫ χ₁ ◁ ϖ ⊗≫ W₂ ▷ f₅ ⊗≫ (g₄ ≫ p₁) ◁ W₃ ⊗≫ g₄ ◁ N₃ ▷ (q₂ ≫ r) ⊗≫ 𝟙 _ := by
  refine Reads.eq (ef := readComp (Iso.refl χ₁) (readComp ef₁ (readComp ef₂ ef₃)))
    (eg := readComp eg₄ (readComp eg₅ (readComp ep₂ (readComp eq (Iso.refl r)))))
    (η' := 𝟙 (χ₁ ≫ 𝟙 o' ≫ 𝟙 o' ≫ 𝟙 o') ⊗≫ (R ≫ s₂ ≫ t ▷ r) ⊗≫ 𝟙 (𝟙 o ≫ 𝟙 o ≫ p ≫ q ≫ r))
    (θ' := 𝟙 (χ₁ ≫ 𝟙 o' ≫ 𝟙 o' ≫ 𝟙 o') ⊗≫ (s₁ ≫ p ◁ s₃ ≫ (α_ p q r).inv) ⊗≫
      𝟙 (𝟙 o ≫ 𝟙 o ≫ p ≫ q ≫ r)) ?_ ?_ (by rw [h])
  · simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
      Category.comp_id, id_whiskerRight]
    apply Reads.of_eq (e := rfl)
    case' h =>
      repeat' first
        | exact hN₁
        | exact hW₁
        | exact hN₂
        | exact hΨ
        | exact hπ
        | with_reducible apply Reads.comp
        | with_reducible apply Reads.whiskerLeft
        | with_reducible apply Reads.whiskerRight
        | exact Reads.associator
        | exact Reads.associator_inv
    bicategory
  · simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
      Category.comp_id, id_whiskerRight]
    apply Reads.of_eq (e := rfl)
    case' h =>
      repeat' first
        | exact hϖ
        | exact hW₂
        | exact hW₃
        | exact hN₃
        | with_reducible apply Reads.comp
        | with_reducible apply Reads.whiskerLeft
        | with_reducible apply Reads.whiskerRight
        | exact Reads.associator
        | exact Reads.associator_inv
    bicategory

end Plain

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The image of the splitting under an endofunctor. -/
theorem reads_act_sharpAssoc (a b c : LinearModuleEnd k A) (m : M) :
    Reads ((evalData k A).actComp (𝟙 a) (𝟙 a)
          (sharpApp X ((OppEnd.monoidal k A).tensorObj b c) m)
          (X.obj.1.map (𝟙 (b.1.obj (c.1.obj m)))) ≪≫
        (evalData k A).actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) (sharpAssoc X b c m) ≪≫
        ((evalData k A).actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) (𝟙 (b.1.obj (c.1.obj (X.obj.1.obj m))))
          ((b.1.map (sharpApp X c m) ≫ 𝟙 _) ≫ sharpApp X b (c.1.obj m))).symm ≪≫
        whiskerLeftIso _ ((evalData k A).actComp (𝟙 a) (𝟙 a) (b.1.map (sharpApp X c m) ≫ 𝟙 _)
          (sharpApp X b (c.1.obj m))).symm).hom
      (readComp (ρ_ (a.1.map (sharpApp X ((OppEnd.monoidal k A).tensorObj b c) m)))
        (ρ_ _ ≪≫ trivMap a.1.toPseudofunctor (X.obj.1.mapId (b.1.obj (c.1.obj m)))))
      (readComp (evalTriv k A a _) (readComp (ρ_ _ ≪≫ a.1.map₂Iso (ρ_ _)) (ρ_ _)))
      ((ρ_ _).hom ≫ (a.1.map₂ (sharpSplit X c b m).hom ≫ (a.1.mapComp _ _).hom) ≫
        (λ_ _).inv) := by
  have h := core_reads_congr (Q := M) ((reads_actThree k A a (sharpAssoc X b c m)).trans
    (core_readsAssocMap (R := M) (Q := M) a.1.toPseudofunctor (X.obj.1.mapId _)
      (sharpSplit X c b m) (ρ_ _))) (readComp_trans (Q := M) _ _ _ _).symm
        (readComp₃_trans (Q := M) _ _ _ _ _ _).symm
  exact core_reads_congr (Q := M) h
    (congrArg (readComp · _) (Iso.trans_refl _))
    (congrArg₂ readComp (core_evalTriv (R := M) (Q := M) _ _).symm
      (congrArg (readComp _) (Iso.trans_refl _)))

/-- The half-braiding at an identity reads as an identity square. -/
theorem reads_sharpNat_id (a : LinearModuleEnd k A) (y : M) :
    Reads (sharpNat X (𝟙 a) (𝟙 y)).inv
      (readComp (Iso.refl _) (trivMap X.obj.1.toPseudofunctor (evalTriv k A a y)))
      (readComp (ρ_ _ ≪≫ trivMap a.1.toPseudofunctor (X.obj.1.mapId y)) (Iso.refl _))
      ((ρ_ (sharpApp X a y)).hom ≫ (λ_ _).inv) :=
  core_reads_idOver (R := M) (Q := M) X.obj.1.toPseudofunctor ((sharpNat_id X a y).of_eq rfl
    (congrArg (fun i => X.obj.1.map₂ (Iso.hom i)) (core_evalTriv (R := M) (Q := M) _ _)).symm)

/-- The half-braiding at an associator reads as the comparison of the two bracketings. -/
theorem reads_sharpNat_assoc (a b c : LinearModuleEnd k A) (m : M) :
    Reads ((sharpNat X ((OppEnd.monoidal k A).assocApp a b c) (𝟙 m)).inv ≫
        ((evalData k A).actHomIso (Iso.refl ((OppEnd.monoidal k A).assocApp a b c))
          (X.obj.1.mapId m)).hom ▷ sharpApp X ((OppEnd.monoidal k A).tensorObj a
            ((OppEnd.monoidal k A).tensorObj b c)) m)
      (readComp (Iso.refl _) (trivMap X.obj.1.toPseudofunctor (evalTriv k A
        ((OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj a b) c) m)))
      (readComp (evalTriv k A ((OppEnd.monoidal k A).tensorObj
        ((OppEnd.monoidal k A).tensorObj a b) c) (X.obj.1.obj m)) (Iso.refl _))
      ((ρ_ _).hom ≫ (overId (x := a.1.obj (b.1.obj (c.1.obj m))) X.obj.1.toPseudofunctor
        (sharpSquare X ((OppEnd.monoidal k A).assocApp a b c) m)).inv ≫ (λ_ _).inv) := by
  let T := (OppEnd.monoidal k A).tensorObj ((OppEnd.monoidal k A).tensorObj a b) c
  have h := ((overCell_naturality_id (F := X.obj.1.toPseudofunctor)
    (X.braiding.app T).hom.trans m).whiskerRight
      (sharpSquare X ((OppEnd.monoidal k A).assocApp a b c) m)).comp (OverCell.leftUnitor_hom _)
  refine core_reads_overId (R := M) (Q := M) X.obj.1.toPseudofunctor (h.of_eq ?_ ?_)
  · exact core_evalTriv_map (R := M) (Q := M) T.1.toPseudofunctor (X.obj.1.mapId m).hom
  · exact congrArg X.obj.1.map₂ (core_evalTriv_left (R := M) (Q := M) T.1.toPseudofunctor m)

/-- The squares at two transformations that cancel are pasted to one over an identity. -/
theorem overCell_sharpSquare_inv {G G' : LinearModuleEnd k A} {θ : G ⟶ G'} {θ' : G' ⟶ G}
    (i : θ ≫ θ' ≅ 𝟙 G) (m : M) :
    X.obj.1.toPseudofunctor.OverCell
      (X.obj.1.toPseudofunctor.compOver (sharpSquare X θ m) (sharpSquare X θ' m))
      (X.obj.1.toPseudofunctor.idOver (sharpApp X G m)) (cellApp k A i.hom (X.obj.1.obj m))
      (cellApp k A i.hom m) := by
  rw [← sharpSquare_comp, ← sharpSquare_id]
  exact sharpSquare_map₂ X i.hom m

/-- The squares at the associators of the two orders of composition are inverse. -/
theorem overId_assocApp_inv (a b c : LinearModuleEnd k A) (m : M) :
    (overId (x := a.1.obj (b.1.obj (c.1.obj m))) X.obj.1.toPseudofunctor
      (sharpSquare X ((OppEnd.monoidal k A).assocApp a b c) m)).inv =
      (sharpRegroup X c b a m).hom := by
  have h := core_overId_comp (R := M) (Q := M) X.obj.1.toPseudofunctor
    (overCell_sharpSquare_inv X (θ := (OppEnd.monoidal k A).assocApp a b c)
      (θ' := (LinearModuleEnd.monoidal k A).assocApp c b a)
      (InducedBicategory.isoMk (ModuleTwoFunctor.assocCounitIso c.1 b.1 a.1)) m)
  exact ((Iso.eq_comp_inv _).2 h).trans (Category.id_comp _) |>.symm

/-- **The associativity cells are coherent.** -/
theorem sharpAssoc_axiom : (sharpData X).AssocAxiom (sharpAssoc X) := by
  intro a b c m
  let T := OppEnd.monoidal k A
  let P := X.obj.1.toPseudofunctor
  have h := sharpSplit_cocycle X c b a m
  rw [← overId_assocApp_inv] at h
  exact core_assocAxiom (Q := M) (reads_sharpNat_assoc X a b c m)
    (core_readsAssoc (R := M) (Q := M) P (sharpSplit X (T.tensorObj b c) a m) (ρ_ _))
    (reads_sharpNat_id X a (b.1.obj (c.1.obj m))) (reads_act_sharpAssoc X a b c m)
    (reads_evalPentagon k A a b c (X.obj.1.obj m))
    (core_readsImagePentagon (R := M) (Q := M) P (IsTriv.of_iso (Q := M) _ _))
    (core_readsAssoc (R := M) (Q := M) P (sharpSplit X c (T.tensorObj a b) m) (ρ_ _))
    (core_readsAssoc (R := M) (Q := M) P (sharpSplit X b a (c.1.obj m)) (ρ_ _))
    (reads_evalAssocNat k A a b (sharpApp X c m)) h

end FurtherProofs.EmergentFermions

end
