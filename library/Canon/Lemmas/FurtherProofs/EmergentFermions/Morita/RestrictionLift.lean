/-
Module transformations between restrictions along the identity functor.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Collapse
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitCells.Natural

/-!
# Restriction of module transformations along the identity functor

The endofunctors of a module 2-category act on it by evaluation. Let `J` be a module 2-functor over
this action that is the identity as a 2-functor; its exchange with the endofunctors may be
nontrivial. A module transformation between the restrictions of `P` and `Q` along `J` comes from one
between `P` and `Q`: the squares of the latter are found by division by the exchange of `J`, and
their laws hold because they do after multiplication.

* `FurtherProofs.EmergentFermions.core_exists_divide`,
  `FurtherProofs.EmergentFermions.core_divideNatural`,
  `FurtherProofs.EmergentFermions.core_divideSplit`: division of squares.
* `FurtherProofs.EmergentFermions.exists_transformation_of_restriction`: the module
  transformation.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {E : Type u₁} [Bicategory.{w₁, v₁} E]

/-- The modification law is reflected by pasting with a square that ends in an equivalence. -/
theorem core_squareComm_of_paste {a b c a' b' c' : E} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x y : a ⟶ b} {x' y' : a' ⟶ b'} {z : b ⟶ c} {z' : b' ⟶ c'} {n₁ : u ≫ x' ≅ x ≫ v}
    {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'} {q : v ≫ z' ≅ z ≫ w}
    (hz : IsEquivalence z')
    (h : SquareComm (pasteNat n₁ q) (pasteNat n₂ q) (σ ▷ z) (σ' ▷ z')) :
    SquareComm n₁ n₂ σ σ' := by
  refine hz.whiskerRight_injective ?_
  unfold SquareComm at h
  have h₁ : u ◁ σ' ▷ z' ≫ (α_ u y' z').inv = (α_ u x' z').inv ≫ (u ◁ σ') ▷ z' := by simp
  have h₂ : x ◁ q.hom ≫ (α_ x z w).inv ≫ σ ▷ z ▷ w =
      σ ▷ (v ≫ z') ≫ y ◁ q.hom ≫ (α_ y z w).inv := by
    rw [← whisker_exchange_assoc]; simp
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, reassoc_of% h₁, h₂] at h
  rw [← cancel_epi (α_ u x' z').inv, ← cancel_mono ((α_ y v z').hom ≫ y ◁ q.hom ≫ (α_ y z w).inv)]
  simpa using h

/-- A square is divided by a square that ends in an equivalence. -/
theorem core_exists_divide {a b c a' b' c' : E} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {z : b ⟶ c} {z' : b' ⟶ c'} (hz : IsEquivalence z')
    (ν : v ≫ z' ≅ z ≫ w) (σ : u ≫ x' ≫ z' ≅ (x ≫ z) ≫ w) :
    ∃ τ : u ≫ x' ≅ x ≫ v, pasteNat τ ν = σ := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := hz
  let P := (Equivalence.mkOfAdjointifyCounit i j).postcompEquivalence a
  let T : (u ≫ x') ≫ z' ≅ (x ≫ v) ≫ z' :=
    α_ _ _ _ ≪≫ σ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso x ν.symm ≪≫ (α_ _ _ _).symm
  refine ⟨P.fullyFaithfulFunctor.preimageIso T, Iso.ext ?_⟩
  have hT : (P.fullyFaithfulFunctor.preimageIso T).hom ▷ z' = T.hom :=
    P.fullyFaithfulFunctor.map_preimage T.hom
  simp [pasteNat, hT, T]

/-- Natural squares divided by natural squares are natural. -/
theorem core_divideNatural {A A' B B' C C' C₁ C₁' D D' D₁ D₁' : E} {x₀ : A ⟶ A'} {t₀ : A ⟶ B}
    {t₀' : A' ⟶ B'} {x₁ : B ⟶ B'} {q : B ⟶ D} {q' : B' ⟶ D'} {x₂ : D ⟶ D'} {j : D ⟶ D₁}
    {j' : D' ⟶ D₁'} {y₂ : D₁ ⟶ D₁'} {p : A ⟶ C} {p' : A' ⟶ C'} {x₃ : C ⟶ C'} {i : C ⟶ C₁}
    {i' : C' ⟶ C₁'} {y₃ : C₁ ⟶ C₁'} {t₁ : C ⟶ D} {t₁' : C' ⟶ D'} {t₂ : C₁ ⟶ D₁}
    {t₂' : C₁' ⟶ D₁'} {n₁ : x₀ ≫ t₀' ≅ t₀ ≫ x₁} {n₂ : x₁ ≫ q' ≅ q ≫ x₂} {n₃ : x₂ ≫ j' ≅ j ≫ y₂}
    {p₁ : x₀ ≫ p' ≅ p ≫ x₃} {p₂ : x₃ ≫ t₁' ≅ t₁ ≫ x₂} {p₃ : x₃ ≫ i' ≅ i ≫ y₃}
    {p₄ : y₃ ≫ t₂' ≅ t₂ ≫ y₂} {ν : t₁ ≫ j ≅ i ≫ t₂} {ν' : t₁' ≫ j' ≅ i' ≫ t₂'}
    {τ : t₀ ≫ q ≅ p ≫ t₁} {τ' : t₀' ≫ q' ≅ p' ≫ t₁'} (hj : IsEquivalence j')
    (hν : SquareComm (pasteNat p₂ n₃) (pasteNat p₃ p₄) ν.hom ν'.hom)
    (hσ : SquareComm (pasteNat n₁ (pasteNat n₂ n₃)) (pasteNat (pasteNat p₁ p₃) p₄)
      (pasteNat τ ν).hom (pasteNat τ' ν').hom) :
    SquareComm (pasteNat n₁ n₂) (pasteNat p₁ p₂) τ.hom τ'.hom := by
  have H := (SquareComm.associator_hom n₁ n₂ n₃).comp (hσ.comp
    ((SquareComm.associator_hom p₁ p₃ p₄).comp (((hν.inv ν ν').whiskerLeft p₁).comp
      (SquareComm.associator_inv p₁ p₂ n₃))))
  refine core_squareComm_of_paste hj (q := n₃) ?_
  simpa [pasteNat] using H

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {F F' : D ⥤ᵖ E}

/-- Squares of a composite, divided by the squares of a transformation, are those of the factors
if this holds before the division. -/
theorem core_divideSplit (t : F ⟶ F') {p q p₁ : D} {x : p ⟶ q} {h' : p ⟶ p₁} {g' : p₁ ⟶ q}
    (y : x ≅ h' ≫ g') {o o₁ o₂ r r₁ r₂ : E} {c : o ⟶ F.obj p} {h : o ⟶ o₁} {g : o₁ ⟶ F.obj p}
    {z : c ≅ h ≫ g} {k : o₁ ⟶ o₂} {g₁ : o₂ ⟶ F.obj p₁} {ν : k ≫ g₁ ≅ g ≫ F.map h'} {l : o ⟶ o₂}
    {κ : h ≫ k ≅ l} {d : r ⟶ F'.obj p} {h₂ : r ⟶ r₁} {g₂ : r₁ ⟶ F'.obj p} {z' : d ≅ h₂ ≫ g₂}
    {k₂ : r₁ ⟶ r₂} {g₃ : r₂ ⟶ F'.obj p₁} {ν' : k₂ ≫ g₃ ≅ g₂ ≫ F'.map h'} {l' : r ⟶ r₂}
    {κ' : h₂ ≫ k₂ ≅ l'} {t₀ : o ⟶ r} {t₁ : o₁ ⟶ r₁} {t₂ : o₂ ⟶ r₂} {τ : t₀ ≫ d ≅ c ≫ t.app p}
    {τh : t₀ ≫ h₂ ≅ h ≫ t₁} {τg : t₁ ≫ g₂ ≅ g ≫ t.app p} {τg' : t₂ ≫ g₃ ≅ g₁ ≫ t.app p₁}
    {θ : k ≫ t₂ ≅ t₁ ≫ k₂} {σ : t₀ ≫ l' ≅ l ≫ t₂} (hx : IsEquivalence (F'.map x))
    (hσ : SquareComm (pasteNat τh θ.symm) σ κ.hom κ'.hom)
    (hν : SquareComm (pasteNat θ ν') (pasteNat ν (t.naturality h')) τg.hom τg'.hom)
    (hτ : SquareComm (pasteNat τ (t.naturality x).symm)
      (pasteNat σ (pasteNat τg' (t.naturality g').symm))
      (splitComposite y z ν κ).hom (splitComposite y z' ν' κ').hom) :
    SquareComm τ (pasteNat τh τg) z.hom z'.hom := by
  have e : SquareComm (t.naturality x).symm
      (pasteNat (t.naturality h').symm (t.naturality g').symm)
      (F.map₂Iso y ≪≫ F.mapComp h' g').hom (F'.map₂Iso y ≪≫ F'.mapComp h' g').hom := by
    have h₁ : LegsComm (t.naturality x) (t.naturality (h' ≫ g')) (F.map₂ y.hom) (F'.map₂ y.hom) :=
      t.naturality_naturality y.hom
    rw [← sqVPaste_symm]
    exact SquareComm.of_legsComm (h₁.comp (LegsComm.inv (F.mapComp h' g').symm
      (F'.mapComp h' g').symm (t.naturality_sqVPaste h' g')))
  have hm := SquareComm.transpose _ _ _ _ τg τg' hν
  have H := (e.whiskerLeft (pasteNat τh τg)).comp ((SquareComm.associator_hom τh τg _).comp
    ((((SquareComm.associator_inv τg _ _).comp ((hm.whiskerRight (t.naturality g').symm).comp
      (SquareComm.associator_hom θ.symm τg' _))).whiskerLeft τh).comp
        ((SquareComm.associator_inv τh θ.symm _).comp (hσ.whiskerRight _))))
  let R := whiskerLeftIso (h ≫ g) (F.map₂Iso y ≪≫ F.mapComp h' g') ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso h ((α_ _ _ _).symm ≪≫ whiskerRightIso ν.symm _ ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso κ _
  let R' := whiskerLeftIso (h₂ ≫ g₂) (F'.map₂Iso y ≪≫ F'.mapComp h' g') ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso h₂ ((α_ _ _ _).symm ≪≫ whiskerRightIso ν'.symm _ ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso κ' _
  have H' := hτ.comp (SquareComm.inv R R' H)
  refine core_squareComm_of_paste hx (q := (t.naturality x).symm) ?_
  have e₁ : (splitComposite y z ν κ).hom ≫ R.inv = z.hom ▷ F.map x := by
    rw [Iso.comp_inv_eq]
    rfl
  have e₂ : (splitComposite y z' ν' κ').hom ≫ R'.inv = z'.hom ▷ F'.map x := by
    rw [Iso.comp_inv_eq]
    rfl
  rw [e₁, e₂] at H'
  exact H'

/-- The unit constraint of a restriction along the identity. -/
theorem core_idComp_mapId (F : D ⥤ᵖ E) (a : D) :
    (((Pseudofunctor.id D).comp F).mapId a).hom = (F.mapId a).hom :=
  (congrArg (· ≫ (F.mapId a).hom) (F.map₂_id (𝟙 a))).trans (Category.id_comp _)

/-- The composition constraint of a restriction along the identity. -/
theorem core_idComp_mapComp (F : D ⥤ᵖ E) {a b c : D} (f : a ⟶ b) (g : b ⟶ c) :
    (((Pseudofunctor.id D).comp F).mapComp f g).hom = (F.mapComp f g).hom :=
  (congrArg (· ≫ (F.mapComp f g).hom) (F.map₂_id (f ≫ g))).trans (Category.id_comp _)

/-- A transformation between restrictions along the identity. -/
def transOfIdComp (t : (Pseudofunctor.id D).comp F ⟶ (Pseudofunctor.id D).comp F') : F ⟶ F' where
  app a := t.app a
  naturality f := t.naturality f
  naturality_naturality η := t.naturality_naturality η
  naturality_id a := by
    have h := t.naturality_id a
    rw [core_idComp_mapId, core_idComp_mapId] at h
    exact h
  naturality_comp f g := by
    have h := t.naturality_comp f g
    rw [core_idComp_mapComp, core_idComp_mapComp] at h
    exact h

/-- The image of a square divided by another. -/
theorem core_imageDivide (F : D ⥤ᵖ E) {a b c a' b' c' : D} {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'}
    {x : a ⟶ b} {y : b ⟶ c} {x' : a' ⟶ b'} {y' : b' ⟶ c'} (n : p ≫ x' ≅ x ≫ q)
    (m : y ≫ r ≅ q ≫ y') {s : p ≫ x' ≫ y' ≅ (x ≫ y) ≫ r} (h : pasteNat n m.symm = s) :
    SquareComm (pasteNat (F.mapSquare n) (F.mapSquare m).symm) (F.mapSquare s)
      (F.mapComp x y).symm.hom (F.mapComp x' y').symm.hom := by
  subst h
  rw [← Pseudofunctor.mapSquare_symm]
  exact squareComm_mapSquare_pasteNat F n m.symm

/-- The square of a comparison made from a square. -/
theorem core_comparisonOfSquare {a b c d : E} {s : a ⟶ d} {t' : d ⟶ c} {t : a ⟶ b} {φ : b ⟶ c}
    (τ : s ≫ t' ≅ t ≫ φ) : whiskerRightIso (ρ_ s).symm t' ≪≫
      (τ.symm ≪≫ whiskerRightIso (ρ_ s).symm t').symm = τ := by
  ext
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {J P Q : ModuleTwoFunctor (evalModule k A) (evalModule k A)}

/-- **Module transformations between restrictions along the identity functor**, with any structure
of a module 2-functor, come from module transformations; so do those that are equivalences at all
objects. -/
theorem exists_transformation_of_restriction (hJ : J.toPseudofunctor = Pseudofunctor.id M)
    (ψ : J.comp P ⟶ J.comp Q) (hψ : ∀ m, IsEquivalence (ψ.trans.app m)) :
    ∃ θ : P ⟶ Q, ∀ m, IsEquivalence (θ.trans.app m) := by
  obtain ⟨⟨F, χ, hχ⟩, ω, hω, γ, hγ, ha, hu⟩ := J
  obtain rfl : F = Pseudofunctor.id M := hJ
  let J : ModuleTwoFunctor (evalModule k A) (evalModule k A) :=
    ⟨⟨Pseudofunctor.id M, χ, hχ⟩, ω, hω, γ, hγ, ha, hu⟩
  change J.comp P ⟶ J.comp Q at ψ
  let t : P.toPseudofunctor ⟶ Q.toPseudofunctor :=
    transOfIdComp (F := P.toPseudofunctor) (F' := Q.toPseudofunctor) ψ.trans
  have hJχ (G : LinearModuleEnd k A) (m : M) : IsEquivalence (Q.map (J.χApp G m)) :=
    Bicategory.IsEquivalence.map' Q.toPseudofunctor
      (isEquivalence_χApp J.toModuleTwoFunctorData G m)
  have h₁ (G : LinearModuleEnd k A) (m : M) :
      ∃ τ : G.1.map (t.app m) ≫ Q.χApp G m ≅ P.χApp G m ≫ t.app (G.1.obj m),
        pasteNat τ (t.naturality (J.χApp G m)).symm = actionSquare ψ G m :=
    core_exists_divide (E := M) (hJχ G m) _ _
  choose τ hτ using h₁
  have hn (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
      SquareComm (pasteNat (G.1.toPseudofunctor.mapSquare (t.naturality x)) (exchangeNat Q G x))
        (pasteNat (exchangeNat P G x) (t.naturality (G.1.map x)))
        (τ G m).hom (τ G m').hom := by
    have h := actionSquare_naturality ψ G x
    rw [exchangeNat_composite, exchangeNat_composite, ← hτ, ← hτ] at h
    exact core_divideNatural (E := M)
      (n₁ := G.1.toPseudofunctor.mapSquare (t.naturality x)) (n₂ := exchangeNat Q G x)
      (n₃ := Q.toPseudofunctor.mapSquare (exchangeNat J G x)) (p₁ := exchangeNat P G x)
      (p₂ := t.naturality (G.1.map x)) (p₃ := P.toPseudofunctor.mapSquare (exchangeNat J G x))
      (p₄ := t.naturality (G.1.map x)) (ν := (t.naturality (J.χApp G m)).symm)
      (ν' := (t.naturality (J.χApp G m')).symm) (hJχ G m')
      (t.naturality_inv_squareComm (exchangeNat J G x)) h
  have he {G G' : LinearModuleEnd k A} (η : G ⟶ G') (m : M) :
      SquareComm (pasteNat (η.hom.trans.naturality (t.app m)).symm (exchangeSquare Q η m))
        (pasteNat (exchangeSquare P η m) (t.naturality (η.hom.trans.app m)))
        (τ G m).hom (τ G' m).hom := by
    have h := ((comparisonNatural_iff (t := ψ.trans) ψ.comparison).1 ψ.comparison_naturality).2 η m
    rw [exchangeSquare_composite, exchangeSquare_composite] at h
    have h' : SquareComm (pasteNat (η.hom.trans.naturality (t.app m)).symm
          (pasteNat (exchangeSquare Q η m) (Q.toPseudofunctor.mapSquare (exchangeSquare J η m))))
        (pasteNat (pasteNat (exchangeSquare P η m)
          (P.toPseudofunctor.mapSquare (exchangeSquare J η m))) (t.naturality (η.hom.trans.app m)))
        (actionSquare ψ G m).hom (actionSquare ψ G' m).hom := h
    rw [← hτ, ← hτ] at h'
    exact core_divideNatural (E := M)
      (n₁ := (η.hom.trans.naturality (t.app m)).symm) (n₂ := exchangeSquare Q η m)
      (n₃ := Q.toPseudofunctor.mapSquare (exchangeSquare J η m)) (p₁ := exchangeSquare P η m)
      (p₂ := t.naturality (η.hom.trans.app m))
      (p₃ := P.toPseudofunctor.mapSquare (exchangeSquare J η m))
      (p₄ := t.naturality (η.hom.trans.app m)) (ν := (t.naturality (J.χApp G m)).symm)
      (ν' := (t.naturality (J.χApp G' m)).symm) (hJχ G' m)
      (t.naturality_inv_squareComm (exchangeSquare J η m)) h'
  have ha (G H : LinearModuleEnd k A) (m : M) :
      SquareComm (τ ((OppEnd.monoidal k A).tensorObj G H) m)
        (pasteNat (G.1.toPseudofunctor.mapSquare (τ H m)) (τ G (H.1.obj m)))
        (exchangeSplit P G H m).hom (exchangeSplit Q G H m).hom := by
    have h := actionSquare_split ψ G H m
    rw [exchangeSplit_composite, exchangeSplit_composite, ← hτ, ← hτ G] at h
    refine core_divideSplit (E := M) (D := M) t (exchangeSplit J G H m)
      (θ := G.1.toPseudofunctor.mapSquare (t.naturality (J.χApp H m)))
      (σ := G.1.toPseudofunctor.mapSquare (actionSquare ψ H m)) (hJχ _ m) ?_
      (hn G (J.χApp H m)) h
    exact core_imageDivide (E := M) (D := M) G.1.toPseudofunctor (τ H m)
      (t.naturality (J.χApp H m)) (hτ H m)
  let κ (G : LinearModuleEnd k A) (m : M) : P.χApp G m ≫ t.app ((evalModule k A).actObj G m) ≅
      (evalModule k A).actHom (𝟙 G) (t.app m) ≫ Q.χApp G m :=
    (τ G m).symm ≪≫ whiskerRightIso (ρ_ (G.1.map (t.app m))).symm _
  have hκ (G : LinearModuleEnd k A) (m : M) : comparisonSquare (t := t) κ G m = τ G m :=
    core_comparisonOfSquare (E := M) (τ G m)
  have hN : ComparisonNatural (F := P) (G := Q) (t := t) κ := by
    refine (comparisonNatural_iff κ).2 ⟨fun G m m' x ↦ ?_, fun η m ↦ ?_⟩
    · rw [hκ, hκ]
      exact hn G x
    · rw [hκ, hκ]
      exact he η m
  have hA : ComparisonAssoc (F := P) (G := Q) (t := t) κ := by
    refine (comparisonAssoc_iff κ).2 fun G H m ↦ ?_
    rw [hκ, hκ, hκ]
    exact ha G H m
  exact ⟨transformationOfComparison t κ hN hA, hψ⟩

end FurtherProofs.EmergentFermions
