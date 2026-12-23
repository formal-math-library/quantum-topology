/-
The associativity equation of the comparison of free module 2-functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation.Trans

/-!
# Inverting the associativity equation of a module 2-functor

The associativity equation of `F` at `(a, b, c, x)` says that the pentagonators of the two actions
commute with squares built from `ω`, `χ` and the transformation `χ_{·,x}`. So do their inverse
squares, and this is the associativity equation of the transformation from `free (F x)` to
`free x` followed by `F`.

* `HigherFusion.ModuleTwoFunctor.evalTrans_assoc`: the equation.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u₁} [Bicategory.{w₁, v₁} D]

/-- The image of a square with a reassociated leg. -/
theorem mapSquare_shift (T : B ⥤ᵖ D) {a b c d e : B} {u : a ⟶ b} {q : b ⟶ c} {q' : c ⟶ d}
    {x : a ⟶ e} {v : e ⟶ d} (Z : (u ≫ q) ≫ q' ≅ x ≫ v) :
    T.mapSquare ((α_ u q q').symm ≪≫ Z) =
      whiskerLeftIso (T.map u) (T.mapComp q q') ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (T.mapComp u q).symm (T.map q') ≪≫ T.mapSquare Z := by
  ext
  change (T.mapComp u (q ≫ q')).inv ≫ T.map₂ ((α_ u q q').inv ≫ Z.hom) ≫ (T.mapComp x v).hom =
    T.map u ◁ (T.mapComp q q').hom ≫ (α_ _ _ _).inv ≫ (T.mapComp u q).inv ▷ T.map q' ≫
      (T.mapComp (u ≫ q) q').inv ≫ T.map₂ Z.hom ≫ (T.mapComp x v).hom
  have h : T.map₂ (α_ u q q').inv = (T.mapComp u (q ≫ q')).hom ≫
      T.map u ◁ (T.mapComp q q').hom ≫ (α_ _ _ _).inv ≫ (T.mapComp u q).inv ▷ T.map q' ≫
        (T.mapComp (u ≫ q) q').inv := by
    rw [← cancel_mono (T.map₂ (α_ u q q').hom), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
      T.map₂_associator]
    simp
  simp [h]

/-- The units under two equal composites of pseudofunctors agree. -/
theorem mapUnitIso_comp {E : Type*} [Bicategory E] (S : B ⥤ᵖ D) (T : D ⥤ᵖ E) {a b : B}
    {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 a ≅ l ≫ r) :
    (S.comp T).mapUnitIso η = T.mapUnitIso (S.mapUnitIso η) := by
  ext
  change ((T.mapId _).inv ≫ T.map₂ (S.mapId a).inv) ≫ T.map₂ (S.map₂ η.hom) ≫
      T.map₂ (S.mapComp l r).hom ≫ (T.mapComp _ _).hom =
    (T.mapId _).inv ≫ T.map₂ ((S.mapId a).inv ≫ S.map₂ η.hom ≫ (S.mapComp l r).hom) ≫
      (T.mapComp _ _).hom
  simp

end CategoryTheory.Bicategory

namespace HigherFusion

section Core

variable {D : Type u} [Bicategory.{w, v} D] {o₁ o₂ o₃ o₄ o₅ o₆ p₁ p₂ p₃ p₄ q₁ q₂ q₃ : D}
  {a₁ : o₁ ⟶ o₂} {a₂ : o₂ ⟶ o₃} {a₃ : o₃ ⟶ o₄} {b₁ : o₁ ⟶ o₅} {b₂ : o₅ ⟶ o₄}
  {A₁ : p₁ ⟶ p₂} {A₂ : p₂ ⟶ p₃} {A₃ : p₃ ⟶ p₄} {B₁ : p₁ ⟶ o₆} {B₂ : o₆ ⟶ p₄}

/-- The equation of `ω` as a modification law between the two pentagonators. -/
theorem core_evalAssoc_squareComm {fa : o₁ ⟶ p₁} {fp : o₂ ⟶ p₂} {s₁ : o₃ ⟶ q₁} {s₂ : q₁ ⟶ p₃}
    {r₁ : o₄ ⟶ q₂} {r₂ : q₂ ⟶ q₃} {r₃ : q₃ ⟶ p₄} {t₁ : q₁ ⟶ q₃} {n : D} {c₁ : o₅ ⟶ n}
    {c₂ : n ⟶ o₆} {l : n ⟶ q₂} (πB : a₁ ≫ a₂ ≫ a₃ ≅ b₁ ≫ b₂)
    (πA : A₁ ≫ A₂ ≫ A₃ ≅ B₁ ≫ B₂) (Nu : fa ≫ A₁ ≅ a₁ ≫ fp) (W₁ : fp ≫ A₂ ≅ a₂ ≫ s₁ ≫ s₂)
    (X : s₂ ≫ A₃ ≅ t₁ ≫ r₃) (M : s₁ ≫ t₁ ≅ a₃ ≫ r₁ ≫ r₂) (W₂ : fa ≫ B₁ ≅ b₁ ≫ c₁ ≫ c₂)
    (W₃ : c₂ ≫ B₂ ≅ l ≫ r₂ ≫ r₃) (N : c₁ ≫ l ≅ b₂ ≫ r₁)
    (h : 𝟙 (fa ≫ A₁ ≫ A₂ ≫ A₃) ⊗≫ Nu.hom ▷ (A₂ ≫ A₃) ⊗≫ a₁ ◁ W₁.hom ▷ A₃ ⊗≫
        (a₁ ≫ a₂ ≫ s₁) ◁ X.hom ⊗≫ (a₁ ≫ a₂) ◁ M.hom ▷ r₃ ⊗≫
        πB.hom ▷ (r₁ ≫ r₂ ≫ r₃) ⊗≫ 𝟙 (b₁ ≫ b₂ ≫ r₁ ≫ r₂ ≫ r₃) =
      𝟙 (fa ≫ A₁ ≫ A₂ ≫ A₃) ⊗≫ fa ◁ πA.hom ⊗≫ W₂.hom ▷ B₂ ⊗≫ (b₁ ≫ c₁) ◁ W₃.hom ⊗≫
        b₁ ◁ N.hom ▷ (r₂ ≫ r₃) ⊗≫ 𝟙 (b₁ ≫ b₂ ≫ r₁ ≫ r₂ ≫ r₃)) :
    SquareComm (pasteNat Nu (pasteNat W₁ (sqVPaste M X)))
      (pasteNat W₂ (sqVPaste N W₃ ≪≫ whiskerLeftIso b₂ (α_ r₁ r₂ r₃).symm))
      πB.hom πA.hom := by
  simp only [SquareComm, pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (fa ≫ A₁ ≫ A₂ ≫ A₃) ⊗≫ fa ◁ πA.hom ⊗≫ W₂.hom ▷ B₂ ⊗≫
        (b₁ ≫ c₁) ◁ W₃.hom ⊗≫ b₁ ◁ N.hom ▷ (r₂ ≫ r₃) ⊗≫
        𝟙 (b₁ ≫ b₂ ≫ r₁ ≫ r₂ ≫ r₃)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

/-- A change of the last leg commuted past a composition cell. -/
theorem core_split {a b c : D} {P Q Q₂ Q₃ Q₄ : a ⟶ c} {R : a ⟶ c} {l : a ⟶ b}
    {R₀ R₁ : b ⟶ c} {R₂ : b ⟶ c} (m : P ⟶ Q) (X : Q ⟶ R) (s : Q ⟶ Q₂) (t : Q₂ ⟶ Q₃)
    (r : Q₃ ⟶ Q₄) (Mc : R ≅ l ≫ R₁) (Mc' : Q₄ ⟶ l ≫ R₀) (w₀ : R₀ ⟶ R₁) (mc : R₁ ⟶ R₂)
    {k : Q₄ ⟶ R} (w : k = Mc' ≫ l ◁ w₀ ≫ Mc.inv) (hX : X = s ≫ t ≫ r ≫ k) :
    m ≫ X ≫ Mc.hom ≫ l ◁ mc = ((m ≫ s) ≫ t ≫ r ≫ Mc') ≫ l ◁ (w₀ ≫ mc) := by
  simp [hX, w]

end Core

section Shift

variable {D : Type u} [Bicategory.{w, v} D] {Q O P O₂ P₂ S T Q₂ S₂ R T₂ U W W₂ : D}
  {y : Q ⟶ O} {fa : O ⟶ P} {j : O ⟶ O₂} {J : P ⟶ P₂} {fp : O₂ ⟶ P₂} {p : Q ⟶ S} {g : S ⟶ T}
  {e : T ⟶ P} {l : Q ⟶ Q₂} {l' : S ⟶ S₂} {E : T ⟶ T₂} {r₁ : Q₂ ⟶ S₂} {r₂ : S₂ ⟶ R}
  {r₃ : R ⟶ T₂} {E₂ : T₂ ⟶ U} {E₃ : U ⟶ P₂} {a₂ : Q₂ ⟶ W} {a₃ : W ⟶ O₂} {s₁ : W ⟶ W₂}
  {k : R ⟶ W₂} {s₂ : W₂ ⟶ U} {m : S₂ ⟶ W₂}

/-- The equation for inverse squares, read with the comparisons as squares. -/
theorem core_evalShift (My : (p ≫ g) ≫ e ≅ y ≫ fa) (Nu : fa ≫ J ≅ j ≫ fp)
    (N : p ≫ l' ≅ l ≫ r₁) (Nω : g ≫ E ≅ l' ≫ r₂ ≫ r₃) (Wact : (r₁ ≫ r₂) ≫ k ≅ a₂ ≫ s₁)
    (X : r₃ ≫ E₂ ≅ k ≫ s₂) (W₁ : (s₁ ≫ s₂) ≫ E₃ ≅ a₃ ≫ fp) (mc : m ≅ r₂ ≫ k)
    (ωA : e ≫ J ⟶ E ≫ E₂ ≫ E₃) (ωB : y ≫ j ⟶ l ≫ a₂ ≫ a₃)
    (h : SquareComm (pasteNat My Nu)
      (pasteNat (sqVPaste N Nω ≪≫ whiskerLeftIso l (α_ r₁ r₂ r₃).symm)
        (pasteNat (sqVPaste Wact X) W₁)) ωB ωA) :
    aux2_IsoNat (pasteNat ((α_ p g e).symm ≪≫ My) Nu)
      (pasteNat N (pasteNat (whiskerLeftIso r₁ mc ≪≫ (α_ r₁ r₂ k).symm ≪≫ Wact)
        ((α_ s₁ s₂ E₃).symm ≪≫ W₁)))
      ωB ((α_ g e J).hom ≫ g ◁ ωA ≫ (α_ g E (E₂ ≫ E₃)).inv ≫ Nω.hom ▷ (E₂ ≫ E₃) ≫
        (α_ _ _ _).hom ≫ l' ◁ ((α_ _ _ _).hom ≫
          r₂ ◁ ((α_ _ _ _).inv ≫ X.hom ▷ E₃ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
            mc.inv ▷ (s₂ ≫ E₃))) := by
  unfold SquareComm at h
  unfold aux2_IsoNat
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h ⊢
  rw [← cancel_epi (α_ p (g ≫ e) J).hom]
  calc
    _ = 𝟙 _ ⊗≫ (p ≫ g) ◁ ωA ⊗≫ p ◁ Nω.hom ▷ (E₂ ≫ E₃) ⊗≫
          ((p ≫ l') ◁ (r₂ ◁ X.hom ▷ E₃ ⊗≫ mc.inv ▷ (s₂ ≫ E₃)) ≫ N.hom ▷ (m ≫ s₂ ≫ E₃)) ⊗≫
          l ◁ r₁ ◁ mc.hom ▷ (s₂ ≫ E₃) ⊗≫ l ◁ Wact.hom ▷ (s₂ ≫ E₃) ⊗≫
          (l ≫ a₂) ◁ W₁.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (p ≫ g) ◁ ωA ⊗≫ p ◁ Nω.hom ▷ (E₂ ≫ E₃) ⊗≫
          (N.hom ▷ (r₂ ≫ r₃ ≫ E₂ ≫ E₃)) ⊗≫ (l ≫ r₁ ≫ r₂) ◁ X.hom ▷ E₃ ⊗≫
          (l ≫ r₁) ◁ (mc.inv ≫ mc.hom) ▷ (s₂ ≫ E₃) ⊗≫ l ◁ Wact.hom ▷ (s₂ ≫ E₃) ⊗≫
          (l ≫ a₂) ◁ W₁.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((p ≫ g) ◁ ωA ≫ ((α_ _ _ _).inv ≫
          (((α_ p g E).hom ≫ p ◁ Nω.hom ≫ (α_ _ _ _).inv ≫ N.hom ▷ (r₂ ≫ r₃) ≫ (α_ _ _ _).hom) ≫
            l ◁ (α_ r₁ r₂ r₃).inv) ▷ (E₂ ≫ E₃) ≫ (α_ _ _ _).hom ≫
          l ◁ ((α_ _ _ _).inv ≫ ((α_ (r₁ ≫ r₂) r₃ E₂).hom ≫ (r₁ ≫ r₂) ◁ X.hom ≫
            (α_ _ _ _).inv ≫ Wact.hom ▷ s₂ ≫ (α_ _ _ _).hom) ▷ E₃ ≫ (α_ _ _ _).hom ≫
            a₂ ◁ W₁.hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [h]; bicategory

end Shift

namespace ModuleTwoFunctor

open ActionData ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B) (x : M)
  (a b c : C)

/-- The image of a square with a composite leg, as it occurs in the equation of `ω`. -/
theorem actBy_mapSquare_split {m₀ m₁ m₂ m₃ n : N} {u : m₀ ⟶ m₁} {x' : m₁ ⟶ n} {l : m₀ ⟶ m₂}
    {p : m₂ ⟶ m₃} {q : m₃ ⟶ n} (π : u ≫ x' ≅ l ≫ p ≫ q) :
    B.actComp (𝟙 a) (𝟙 a) u x' ≪≫
        B.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) π ≪≫
        (B.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) l (p ≫ q)).symm ≪≫
        whiskerLeftIso _ (B.actComp (𝟙 a) (𝟙 a) p q).symm =
      (B.actBy a).mapSquare π ≪≫ whiskerLeftIso _ ((B.actBy a).mapComp p q) := by
  have h₁ := congrArg Iso.hom (B.actBy_mapComp a u x')
  have h₂ := congrArg Iso.inv (B.actBy_mapComp a l (p ≫ q))
  have h₃ := congrArg Iso.inv (B.actBy_mapComp a p q)
  simp only [Iso.symm_hom, Iso.symm_inv] at h₁ h₂ h₃
  ext
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  rw [h₁, h₂, h₃, B.actBy_map₂]
  simp [mergeRight, actComp, actHomIso]
  have w := B.act.map₂_whisker_left (𝟙 a ×ₘ l : (a, m₀) ⟶ (a, m₂)) (g := 𝟙 a ×ₘ (p ≫ q))
    (h := (𝟙 a ≫ 𝟙 a) ×ₘ (p ≫ q)) ((ρ_ (𝟙 a)).inv ×ₘ 𝟙 (p ≫ q))
  refine core_split _ _ _ _ _ _ _ _ _ w ?_
  erw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  exact congrArg B.act.map₂ (Prod.ext (by simp) (by simp))

/-- The action by `a` on `χ` as a transformation. -/
def χAt : ((Prod.sectR a M).toPseudofunctor.comp
      (((Pseudofunctor.id C).prod F.toPseudofunctor).comp B.act)) ⟶
    ((Prod.sectR a M).toPseudofunctor.comp (A.act.comp F.toPseudofunctor)) :=
  Pseudofunctor.StrongTrans.preWhisker _ F.χ

/-- The squares of `χ` at `a` on a unit are inverse. -/
theorem isInverseSquare_χNat {m n : M} {l : m ⟶ n} {r : n ⟶ m} (η : 𝟙 m ≅ l ≫ r) :
    IsInverseSquare ((B.actBy a).mapUnitIso (F.toPseudofunctor.mapUnitIso η))
      (F.toPseudofunctor.mapUnitIso ((A.actBy a).mapUnitIso η))
      (F.χNat (𝟙 a) l).symm (F.χNat (𝟙 a) r).symm := by
  have h := isInverseSquare_naturality (F.χAt a) η
  have eS : ((Prod.sectR a M).toPseudofunctor.comp
      (((Pseudofunctor.id C).prod F.toPseudofunctor).comp B.act)).mapUnitIso η =
      (B.actBy a).mapUnitIso (F.toPseudofunctor.mapUnitIso η) := by
    refine (mapUnitIso_comp _ _ η).trans ((mapUnitIso_comp _ _ _).trans
      (Eq.trans ?_ (mapUnitIso_comp (Prod.sectR a N).toPseudofunctor B.act
        (F.toPseudofunctor.mapUnitIso η)).symm))
    congr 1
    refine Iso.ext (Prod.ext ?_ ?_)
    · change 𝟙 (𝟙 a) ≫ (𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) ≫ (ρ_ (𝟙 a)).inv) ≫ 𝟙 (𝟙 a ≫ 𝟙 a) =
        𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) ≫ (ρ_ (𝟙 a)).inv
      simp
    · change (F.mapId m).inv ≫ F.map₂ (𝟙 (𝟙 m) ≫ η.hom ≫ 𝟙 (l ≫ r)) ≫
          (F.mapComp l r).hom =
        𝟙 (𝟙 (F.obj m)) ≫ ((F.mapId m).inv ≫ F.map₂ η.hom ≫ (F.mapComp l r).hom) ≫ 𝟙 _
      simp
  have eT : ((Prod.sectR a M).toPseudofunctor.comp (A.act.comp F.toPseudofunctor)).mapUnitIso η =
      F.toPseudofunctor.mapUnitIso ((A.actBy a).mapUnitIso η) :=
    (mapUnitIso_comp _ _ η).trans ((mapUnitIso_comp _ _ _).trans
      (congrArg F.toPseudofunctor.mapUnitIso (mapUnitIso_comp _ _ η).symm))
  rw [eS, eT] at h
  exact h

/-- The inner square of the target: `ω_{b,c,x}` under `a`, then `χ_a`. -/
def evalInner :=
  sqVPaste ((B.actBy a).mapSquare (F.ω b c x) ≪≫
      whiskerLeftIso _ ((B.actBy a).mapComp (B.actHom (𝟙 b) (F.χApp c x))
        (F.χApp b (A.actObj c x))))
    (F.χNat (𝟙 a) (A.assocApp b c x)).symm

/-- The inverse of the inner square. -/
def evalInnerInv :=
  sqVPaste (whiskerRightIso ((B.actBy a).mapComp (B.actHom (𝟙 b) (F.χApp c x))
        (F.χApp b (A.actObj c x))).symm _ ≪≫ (B.actBy a).mapSquare (F.evalSquare x b c))
    (F.χNat (𝟙 a) (A.assoc.inv.app ((b, c), x))).symm

theorem evalInner_spec :
    IsInverseSquare ((B.actBy a).mapUnitIso (B.assocUnit b c (F.obj x)))
      (F.toPseudofunctor.mapUnitIso ((A.actBy a).mapUnitIso (A.assocUnit b c x)))
      (F.evalInner x a b c) (F.evalInnerInv x a b c) :=
  (((F.evalSquare_spec x b c).map (B.actBy a)).changeLeg _).vPaste
    (F.isInverseSquare_χNat a (A.assocUnit b c x))

/-- The pentagonator of `A` under `F`, between composites. -/
def evalPentagon :=
  conjSquare (F.toPseudofunctor.mapSquare (A.pentagonator a b c x)) (Iso.refl _)
    (F.toPseudofunctor.mapComp (A.assocApp a (MC.tensorObj b c) x)
      (A.actHom (𝟙 a) (A.assocApp b c x)))

/-- Its inverse square. -/
def evalPentagonInv :=
  conjSquare (F.toPseudofunctor.mapSquare (A.freeωSquare x a b c)) (Iso.refl _)
    (F.toPseudofunctor.mapComp ((A.actBy a).map (A.assoc.inv.app ((b, c), x)))
      (A.assoc.inv.app ((a, MC.tensorObj b c), x)))

theorem evalPentagon_spec :
    IsInverseSquare (F.toPseudofunctor.mapUnitIso (A.assocUnit (MC.tensorObj a b) c x))
      (pasteUnit (F.toPseudofunctor.mapUnitIso (A.assocUnit a (MC.tensorObj b c) x))
        (F.toPseudofunctor.mapUnitIso ((A.actBy a).mapUnitIso (A.assocUnit b c x))))
      (F.evalPentagon x a b c) (F.evalPentagonInv x a b c) :=
  ((A.freeωSquare_spec x a b c).map F.toPseudofunctor).conj _ _ _ _ (by simp)
    (mapUnitIso_pasteUnit F.toPseudofunctor _ _)

/-- The square of the outer leg. -/
def evalOuter :=
  sqVPaste (B.assocIdNat a b (F.χApp c x)) (F.ω a b (A.actObj c x)) ≪≫
    whiskerLeftIso (B.assocApp a b (B.actObj c (F.obj x))) (α_ _ _ _).symm

/-- The equation of `ω`, between the pentagonators. -/
theorem evalPentagon_squareComm :
    SquareComm
      (pasteNat (F.evalNat x (MC.assocApp a b c)).symm
        (pasteNat (F.ω a (MC.tensorObj b c) x) (F.evalInner x a b c)))
      (pasteNat (F.ω (MC.tensorObj a b) c x) (F.evalOuter x a b c))
      (B.pentagonator a b c (F.obj x)).hom (F.evalPentagon x a b c).hom := by
  refine core_evalAssoc_squareComm _ _ _ _ _ _ _ _ _ ?_
  have h := F.assoc_axiom a b c x
  rw [ModuleTwoFunctor.actBy_mapSquare_split] at h
  have e : (F.toPseudofunctor.mapComp₃ (A.actHom (MC.assocApp a b c) (𝟙 x))
          (A.assocApp a (MC.tensorObj b c) x) (A.actHom (𝟙 a) (A.assocApp b c x))).inv ≫
        F.map₂ (A.pentagonator a b c x).hom ≫ (F.toPseudofunctor.mapComp _ _).hom =
      (F.evalPentagon x a b c).hom := by
    simp [evalPentagon, conjSquare, Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃]
  rw [e] at h
  exact h

/-- The inverse pentagonators commute with the same squares. -/
theorem evalPentagonInv_squareComm :
    SquareComm
      (pasteNat (F.evalOuter x a b c)
        (pasteNat (F.evalInnerInv x a b c) (F.evalSquare x a (MC.tensorObj b c))))
      (pasteNat (F.evalSquare x (MC.tensorObj a b) c) (F.evalNat x (MC.assocApp a b c)).symm)
      (B.freeωSquare (F.obj x) a b c).hom (F.evalPentagonInv x a b c).hom :=
  IsInverseSquare.cube (B.isEquivalence_assocApp (MC.tensorObj a b) c (F.obj x))
    (B.freeωSquare_spec (F.obj x) a b c) (F.evalPentagon_spec x a b c)
    (F.evalSquare_spec x (MC.tensorObj a b) c)
    (IsInverseSquare.paste (F.evalSquare_spec x a (MC.tensorObj b c)) (F.evalInner_spec x a b c))
    (F.evalPentagon_squareComm x a b c)

/-- The comparisons under `a`, read backwards. -/
theorem actNat_evalComparison_symm :
    (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (F.evalComparison x b c)).symm =
      whiskerLeftIso _ ((B.actBy a).mapComp (F.χApp b (A.actObj c x))
          (F.map (A.assoc.inv.app ((b, c), x)))) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((B.actBy a).mapComp (B.actHom (𝟙 b) (F.χApp c x))
          (F.χApp b (A.actObj c x))).symm _ ≪≫ (B.actBy a).mapSquare (F.evalSquare x b c) := by
  refine (B.toActionData.actNat_symm _ _).trans (Eq.trans ?_
    (mapSquare_shift (B.actBy a) (F.evalSquare x b c)))
  refine Eq.trans ?_ (B.actBy_mapSquare a _).symm
  rw [idNat_id_eq_refl]
  rfl

/-- The associativity equation of the comparison, as a natural 2-cell. -/
theorem evalComparison_isoNat :
    aux2_IsoNat
      (pasteNat (F.evalComparison x (MC.tensorObj a b) c).symm
        ((F.evalTrans x).naturality (MC.assocApp a b c)).symm)
      (pasteNat (B.assocIdNat a b (F.χApp c x))
        (pasteNat (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (F.evalComparison x b c)).symm
          (F.evalComparison x a (MC.tensorObj b c)).symm))
      (B.freeω (F.obj x) a b c).hom (compω (A.freeFunctor x) F a b c).hom := by
  have h := core_evalShift (F.evalSquare x (MC.tensorObj a b) c)
    (F.evalNat x (MC.assocApp a b c)).symm (B.assocIdNat a b (F.χApp c x))
    (F.ω a b (A.actObj c x)) _ (F.χNat (𝟙 a) (A.assoc.inv.app ((b, c), x))).symm
    (F.evalSquare x a (MC.tensorObj b c))
    ((B.actBy a).mapComp (F.χApp b (A.actObj c x)) (F.map (A.assoc.inv.app ((b, c), x))))
    _ _ (SquareComm.inv _ _ (F.evalPentagonInv_squareComm x a b c))
  have e : (compω (A.freeFunctor x) F a b c).hom =
      (α_ _ _ _).hom ≫ F.χApp (MC.tensorObj a b) (A.actObj c x) ◁
        (F.evalPentagonInv x a b c).inv ≫ (α_ _ _ _).inv ≫
        (F.ω a b (A.actObj c x)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        B.assocApp a b (F.obj (A.actObj c x)) ◁ ((α_ _ _ _).hom ≫
          B.actHom (𝟙 a) (F.χApp b (A.actObj c x)) ◁ ((α_ _ _ _).inv ≫
            (F.χNat (𝟙 a) (A.assoc.inv.app ((b, c), x))).inv ▷ _ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫ ((B.actBy a).mapComp (F.χApp b (A.actObj c x))
            (F.map (A.assoc.inv.app ((b, c), x)))).inv ▷ _) := by
    have e₁ : (F.evalPentagonInv x a b c).inv =
        (F.mapComp (A.assoc.inv.app ((MC.tensorObj a b, c), x))
          (A.actHom (MC.assocApp a b c) (𝟙 x))).inv ≫
          F.map₂ (A.freeωSquare x a b c).inv ≫ (F.toPseudofunctor.mapComp₃ _ _ _).hom := by
      simp [evalPentagonInv, conjSquare, Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃]
      rfl
    rw [e₁]
    rw [show ((B.actBy a).mapComp (F.χApp b (A.actObj c x))
        (F.map (A.assoc.inv.app ((b, c), x)))).inv = (B.mergeRight a _ _).hom from
      congrArg Iso.hom (B.actBy_mapComp a _ _)]
    unfold compω
    rfl
  rw [e]
  exact aux2_congr rfl (congrArg (fun t => (pasteNat _ (pasteNat t _)).hom)
    (F.actNat_evalComparison_symm x a b c).symm) h

end ModuleTwoFunctor

end HigherFusion
