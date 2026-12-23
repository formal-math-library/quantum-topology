import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.Lemmas.FurtherTheory.FusionTwo.ProductSplit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension

/-!
# The multiplication of a module endofunctor at the unit

A module endofunctor `G` of the regular module over a monoidal bicategory has 1-morphisms
`c ⊗ G(1) ⟶ G(c)`, natural in `c` and compatible with module transformations.

## Main definitions

* `FurtherTheory.evalMul`: the 1-morphism `c ⊗ G(1) ⟶ G(c)`.
* `FurtherTheory.evalMulNat`: its square at a 1-morphism `c ⟶ c'`.
* `FurtherTheory.evalMulMap`: its square at a module transformation `G ⟶ G'`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherTheory

section Cube

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A cube read on another pair of opposite faces. -/
theorem legsComm_turn {a b c d a' b' c' d' : D} {u : a ⟶ b} {r' : b ⟶ d} {r : a ⟶ c} {v : c ⟶ d}
    {u' : a' ⟶ b'} {s' : b' ⟶ d'} {s : a' ⟶ c'} {v' : c' ⟶ d'} {ta : a ⟶ a'} {tb : b ⟶ b'}
    {tc : c ⟶ c'} {td : d ⟶ d'} {U : u ≫ tb ≅ ta ≫ u'} {R' : r' ≫ td ≅ tb ≫ s'}
    {R : r ≫ tc ≅ ta ≫ s} {V : v ≫ td ≅ tc ≫ v'} {n : u ≫ r' ≅ r ≫ v} {n' : u' ≫ s' ≅ s ≫ v'}
    (h : LegsComm (sqVPaste U R') (sqVPaste R V) n.hom n'.hom) :
    LegsComm (sqVPaste R.symm n') (sqVPaste n R'.symm) U.inv V.inv := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ U.inv ▷ s' ⊗≫ u ◁ R'.inv ⊗≫ n.hom ▷ td ⊗≫ r ◁ (V.hom ≫ V.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ U.inv ▷ s' ⊗≫ u ◁ R'.inv ⊗≫ n.hom ▷ td ⊗≫ r ◁ V.hom ⊗≫
          (R.hom ≫ R.inv) ▷ v' ⊗≫ r ◁ V.inv ⊗≫ 𝟙 _ := by
      rw [R.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ U.inv ▷ s' ⊗≫ u ◁ R'.inv ⊗≫ (n.hom ▷ td ≫ (α_ r v td).hom ≫ r ◁ V.hom ≫
          (α_ r tc v').inv ≫ R.hom ▷ v' ≫ (α_ ta s v').hom) ⊗≫ R.inv ▷ v' ⊗≫ r ◁ V.inv ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ U.inv ▷ s' ⊗≫ u ◁ (R'.inv ≫ R'.hom) ⊗≫ U.hom ▷ s' ⊗≫ ta ◁ n'.hom ⊗≫
          R.inv ▷ v' ⊗≫ r ◁ V.inv ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (U.inv ≫ U.hom) ▷ s' ⊗≫ ta ◁ n'.hom ⊗≫ R.inv ▷ v' ⊗≫ r ◁ V.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

/-- A cube given as the naturality of a 2-morphism between the ends of pasted squares, read between
their legs. -/
theorem legsComm_of_cube {a b c d a' b' c' d' : D} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d}
    {g' : c' ⟶ d'} {χ : a ⟶ c} {χ' : a' ⟶ c'} {ξ : b ⟶ d} {ξ' : b' ⟶ d'} {ta : a ⟶ a'}
    {tb : b ⟶ b'} {tc : c ⟶ c'} {td : d ⟶ d'} {K : f ≫ tb ≅ ta ≫ f'} {N : f ≫ ξ ≅ χ ≫ g}
    {N' : f' ≫ ξ' ≅ χ' ≫ g'} {M : g ≫ td ≅ tc ≫ g'} {p : χ ≫ tc ≅ ta ≫ χ'}
    {p' : ξ ≫ td ≅ tb ≫ ξ'}
    (h : f ◁ p'.hom ≫ (pasteNat K N').hom = (pasteNat N M).hom ≫ p.hom ▷ g') :
    LegsComm (sqVPaste K p') (sqVPaste p M) N.hom N'.hom := by
  simp only [LegsComm, sqVPaste, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ ((α_ f ξ td).inv ≫ N.hom ▷ td ≫ (α_ χ g td).hom ≫ χ ◁ M.hom ≫
          (α_ χ tc g').inv ≫ p.hom ▷ g') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

/-- Changing the legs on two opposite faces of a cube. -/
theorem legsComm_changeLeg {a b c d a' b' c' d' : D} {f f₀ : a ⟶ b} {f' f₀' : a' ⟶ b'} {g : c ⟶ d}
    {g' : c' ⟶ d'} {χ : a ⟶ c} {χ' : a' ⟶ c'} {ξ : b ⟶ d} {ξ' : b' ⟶ d'} {ta : a ⟶ a'}
    {tb : b ⟶ b'} {tc : c ⟶ c'} {td : d ⟶ d'} {N : f ≫ ξ ≅ χ ≫ g} {N' : f' ≫ ξ' ≅ χ' ≫ g'}
    {P : ta ≫ χ' ≅ χ ≫ tc} {P' : tb ≫ ξ' ≅ ξ ≫ td} {s : ta ≫ f' ⟶ f ≫ tb} {t : tc ≫ g' ⟶ g ≫ td}
    (l : f₀ ≅ f) (l' : f₀' ≅ f') (h : LegsComm (sqVPaste P N') (sqVPaste N P') s t) :
    LegsComm (sqVPaste P (whiskerRightIso l' ξ' ≪≫ N')) (sqVPaste (whiskerRightIso l ξ ≪≫ N) P')
      (ta ◁ l'.hom ≫ s ≫ l.inv ▷ tb) t := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ ta ◁ l'.hom ▷ ξ' ⊗≫ s ▷ ξ' ⊗≫ (l.inv ▷ (tb ≫ ξ') ≫ f₀ ◁ P'.hom) ⊗≫
          l.hom ▷ (ξ ≫ td) ⊗≫ N.hom ▷ td ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ta ◁ l'.hom ▷ ξ' ⊗≫ s ▷ ξ' ⊗≫ f ◁ P'.hom ⊗≫
          (l.inv ≫ l.hom) ▷ (ξ ≫ td) ⊗≫ N.hom ▷ td ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ta ◁ l'.hom ▷ ξ' ⊗≫ (s ▷ ξ' ≫ (α_ f tb ξ').hom ≫ f ◁ P'.hom ≫
          (α_ f ξ td).inv ≫ N.hom ▷ td ≫ (α_ χ g td).hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [h]; bicategory

/-- The image under a pseudofunctor of a 2-morphism conjugated on both sides. -/
theorem core_map_conj {E : Type u₁} [Bicategory.{w₁, v₁} E] (T : E ⥤ᵖ D) {a b c d : E} {p : a ⟶ b}
    {f f' : b ⟶ d} {g g' : a ⟶ c} {q : c ⟶ d} (i : f ⟶ f') (κ : p ≫ f' ⟶ g' ≫ q) (j : g' ⟶ g) :
    (T.mapComp p f).inv ≫ T.map₂ (p ◁ i ≫ κ ≫ j ▷ q) ≫ (T.mapComp g q).hom =
      T.map p ◁ T.map₂ i ≫ (((T.mapComp p f').inv ≫ T.map₂ κ) ≫ (T.mapComp g' q).hom) ≫
        T.map₂ j ▷ T.map q := by
  simp [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right]

/-- 2-morphisms between the legs of squares that are pasted side by side. -/
theorem legsComm_pasteNat {a b c a' b' c' : D} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {w w₂ : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {n : u ≫ x' ≅ x ≫ v}
    {n₂ : u₂ ≫ x' ≅ x ≫ v₂} {m : v ≫ y' ≅ y ≫ w} {m₂ : v₂ ≫ y' ≅ y ≫ w₂} {s : u ⟶ u₂}
    {t : v ⟶ v₂} {r : w ⟶ w₂} (h : LegsComm n n₂ s t) (h' : LegsComm m m₂ t r) :
    LegsComm (pasteNat n m) (pasteNat n₂ m₂) s r :=
  sqPaste2_legs h h'

/-- 2-morphisms between the legs of inverse squares. -/
theorem legsComm_symm {a b a' b' : D} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {n : x ≫ v ≅ u ≫ x'} {n₂ : x ≫ v₂ ≅ u₂ ≫ x'} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : x ◁ t ≫ n₂.hom = n.hom ≫ s ▷ x') : LegsComm n.symm n₂.symm s t := by
  unfold LegsComm
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact h.symm

/-- Squares that compose, pasted side by side. -/
theorem legsComm_pasteNat_comp {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : D} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {w₀ : a₀ ⟶ c₀} {w₁ : a₁ ⟶ c₁}
    {w₂ : a₂ ⟶ c₂} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {z₁ : c₀ ⟶ c₁}
    {z₂ : c₁ ⟶ c₂} {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁} {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁}
    {τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂} {υ₁ : w₀ ≫ z₁ ≅ x₁ ≫ w₁} {υ₂ : w₁ ≫ z₂ ≅ x₂ ≫ w₂}
    {s : u₀ ≫ v₀ ⟶ w₀} {t : u₁ ≫ v₁ ⟶ w₁} {r : u₂ ≫ v₂ ⟶ w₂}
    (h : LegsComm (sqVPaste σ₁ τ₁) υ₁ s t) (h' : LegsComm (sqVPaste σ₂ τ₂) υ₂ t r) :
    LegsComm (sqVPaste (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂)) (pasteNat υ₁ υ₂) s r := by
  rw [← pasteNat_sqVPaste]
  exact legsComm_pasteNat h h'

/-- Two faces of pasted cubes. -/
theorem legsComm_pasteNat_cube {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : D} {u₀ : a₀ ⟶ b₀}
    {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {p₀ : a₀ ⟶ d₀}
    {p₁ : a₁ ⟶ d₁} {p₂ : a₂ ⟶ d₂} {q₀ : d₀ ⟶ c₀} {q₁ : d₁ ⟶ c₁} {q₂ : d₂ ⟶ c₂} {x₁ : a₀ ⟶ a₁}
    {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ c₂} {t₁ : d₀ ⟶ d₁}
    {t₂ : d₁ ⟶ d₂} {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁} {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁}
    {τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂} {υ₁ : p₀ ≫ t₁ ≅ x₁ ≫ p₁} {υ₂ : p₁ ≫ t₂ ≅ x₂ ≫ p₂}
    {ω₁ : q₀ ≫ z₁ ≅ t₁ ≫ q₁} {ω₂ : q₁ ≫ z₂ ≅ t₂ ≫ q₂} {s : u₀ ≫ v₀ ⟶ p₀ ≫ q₀}
    {t : u₁ ≫ v₁ ⟶ p₁ ≫ q₁} {r : u₂ ≫ v₂ ⟶ p₂ ≫ q₂}
    (h : LegsComm (sqVPaste σ₁ τ₁) (sqVPaste υ₁ ω₁) s t)
    (h' : LegsComm (sqVPaste σ₂ τ₂) (sqVPaste υ₂ ω₂) t r) :
    LegsComm (sqVPaste (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂))
      (sqVPaste (pasteNat υ₁ υ₂) (pasteNat ω₁ ω₂)) s r := by
  rw [← pasteNat_sqVPaste υ₁]
  exact legsComm_pasteNat_comp h h'

/-- The inverse of a square that is a pasting followed by a 2-morphism between its ends. -/
theorem legsComm_of_pasteNat {a b c a' b' c' : D} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {z : a ⟶ c}
    {σ : u ≫ x' ≅ x ≫ v} {τ : v ≫ y' ≅ y ≫ w} {k : u ≫ x' ≫ y' ≅ z ≫ w} {s : x ≫ y ⟶ z}
    (h : k.hom = (pasteNat σ τ).hom ≫ s ▷ w) :
    LegsComm (sqVPaste σ.symm τ.symm) k.symm s (𝟙 (x' ≫ y')) := by
  have e : sqVPaste σ.symm τ.symm = (pasteNat σ τ).symm :=
    congrArg Iso.symm (sqVPaste_symm σ.symm τ.symm)
  rw [e]
  exact legsComm_symm (by rw [whiskerLeft_id, Category.id_comp, h])

/-- The inverse of a pasting of two squares. -/
theorem legsComm_of_eq_pasteNat {a b c a' b' c' : D} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {σ : u ≫ x' ≅ x ≫ v}
    {τ : v ≫ y' ≅ y ≫ w} {k : u ≫ x' ≫ y' ≅ (x ≫ y) ≫ w} (h : k = pasteNat σ τ) :
    LegsComm (sqVPaste σ.symm τ.symm) k.symm (𝟙 (x ≫ y)) (𝟙 (x' ≫ y')) :=
  legsComm_of_pasteNat (by rw [h, id_whiskerRight, Category.comp_id])

variable {E : Type u₁} [Bicategory.{w₁, v₁} E]

/-- The naturality squares of a transformation at the sides of a square. -/
theorem legsComm_mapSquare {F G : E ⥤ᵖ D} (φ : F ⟶ G) {a b c d : E} {u : a ⟶ b} {r' : b ⟶ d}
    {r : a ⟶ c} {v : c ⟶ d} (n : u ≫ r' ≅ r ≫ v) :
    LegsComm (sqVPaste (φ.naturality r).symm (G.mapSquare n))
      (sqVPaste (F.mapSquare n) (φ.naturality r').symm) (φ.naturality u).inv
      (φ.naturality v).inv := by
  refine legsComm_turn ?_
  have h₁ : LegsComm (φ.naturality (u ≫ r')) (φ.naturality (r ≫ v)) (F.map₂ n.hom)
    (G.map₂ n.hom) := φ.naturality_naturality n.hom
  have h₂ := φ.naturality_sqVPaste u r'
  have h₃ := LegsComm.inv (F.mapComp r v).symm (G.mapComp r v).symm (φ.naturality_sqVPaste r v)
  have h := (LegsComm.comp h₂ h₁).comp h₃
  simpa [Pseudofunctor.mapSquare] using h

end Cube

open HigherFusion HigherFusion.ModuleTwoFunctor ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  (G : ModuleTwoFunctor (regular MC) (regular MC)) {G' G'' : ModuleTwoFunctor (regular MC) (regular MC)}

/-- The transformation `c ⊗ G(1) ⟶ G(c)` of a module endofunctor `G` of the regular module. -/
def evalMulTrans : (regular MC).freePseudofunctor (G.obj MC.tensorUnit.unit) ⟶
    (Pseudofunctor.id C).comp G.toPseudofunctor :=
  G.evalTrans MC.tensorUnit.unit ≫
    Pseudofunctor.StrongTrans.postWhisker MC.tensorUnit.rightUnitor.hom G.toPseudofunctor

/-- The component `c ⊗ G(1) ⟶ G(c)`. -/
def evalMul (c : C) : MC.tensorObj c (G.obj MC.tensorUnit.unit) ⟶ G.obj c :=
  G.χApp c MC.tensorUnit.unit ≫ G.map (MC.tensorUnit.rApp c)

/-- The square of `c ⊗ G(1) ⟶ G(c)` at a 1-morphism of the first variable. -/
def evalMulNat {c c' : C} (x : c ⟶ c') :
    MC.tensorHom x (𝟙 (G.obj MC.tensorUnit.unit)) ≫ evalMul G c' ≅ evalMul G c ≫ G.map x :=
  (evalMulTrans G).naturality x

theorem evalMulNat_eq {c c' : C} (x : c ⟶ c') : evalMulNat G x =
    pasteNat (G.evalNat MC.tensorUnit.unit x) (G.mapSquare (MC.tensorUnit.rNat x)) :=
  naturality_comp_eq_pasteNat _ _ x

variable {G}

/-- The square of `c ⊗ G(1) ⟶ G(c)` at a module transformation. -/
def evalMulMap (φ : G ⟶ G') (c : C) :
    MC.tensorHom (𝟙 c) (φ.trans.app MC.tensorUnit.unit) ≫ evalMul G' c ≅
      evalMul G c ≫ φ.trans.app c :=
  pasteNat (φ.comparison c MC.tensorUnit.unit).symm
    (φ.trans.naturality (MC.tensorUnit.rApp c)).symm

/-- The squares in the first variable are natural. -/
theorem evalMulNat_legsComm {c c' : C} {x y : c ⟶ c'} (η : x ⟶ y) :
    LegsComm (evalMulNat G x) (evalMulNat G y)
      (MC.tensor.map₂ (f := x ×ₘ 𝟙 (G.obj MC.tensorUnit.unit))
        (g := y ×ₘ 𝟙 (G.obj MC.tensorUnit.unit)) (η ×ₘ 𝟙 (𝟙 _))) (G.map₂ η) :=
  (evalMulTrans G).naturality_naturality η

/-- The squares in the first variable compose. -/
theorem evalMulNat_comp {c c' c'' : C} (x : c ⟶ c') (y : c' ⟶ c'') :
    LegsComm (sqVPaste (evalMulNat G x) (evalMulNat G y)) (evalMulNat G (x ≫ y))
      (prodMergeLeft MC.tensor (G.obj MC.tensorUnit.unit) x y).hom (G.mapComp x y).inv := by
  have h := (evalMulTrans G).naturality_sqVPaste x y
  have e₁ : (((regular MC).freePseudofunctor (G.obj MC.tensorUnit.unit)).mapComp x y).inv =
      (prodMergeLeft MC.tensor (G.obj MC.tensorUnit.unit) x y).hom := rfl
  have e₂ : (((Pseudofunctor.id C).comp G.toPseudofunctor).mapComp x y).inv =
      (G.mapComp x y).inv := by
    change (G.mapComp x y).inv ≫ G.map₂ (𝟙 (x ≫ y)) = _
    rw [PrelaxFunctor.map₂_id, Category.comp_id]
  rw [e₁, e₂] at h
  exact h

/-- The squares at module transformations are natural. -/
theorem evalMulMap_legsComm {φ φ' : G ⟶ G'} (Δ : φ ⟶ φ') (c : C) :
    LegsComm (evalMulMap φ c) (evalMulMap φ' c)
      (MC.tensor.map₂ (f := 𝟙 c ×ₘ φ.trans.app MC.tensorUnit.unit)
        (g := 𝟙 c ×ₘ φ'.trans.app MC.tensorUnit.unit)
        (𝟙 (𝟙 c) ×ₘ Δ.1.as.app MC.tensorUnit.unit)) (Δ.1.as.app c) := by
  refine legsComm_pasteNat (t := Δ.1.as.app (MC.tensorObj c MC.tensorUnit.unit)) ?_ ?_
  · exact legsComm_symm (Δ.2 c MC.tensorUnit.unit)
  · exact legsComm_symm (Δ.1.as.naturality (MC.tensorUnit.rApp c))

/-- The squares at module transformations compose. -/
theorem evalMulMap_comp (φ : G ⟶ G') (φ' : G' ⟶ G'') (c : C) :
    LegsComm (sqVPaste (evalMulMap φ c) (evalMulMap φ' c)) (evalMulMap (φ ≫ φ') c)
      (prodMergeRight MC.tensor c (φ.trans.app MC.tensorUnit.unit)
        (φ'.trans.app MC.tensorUnit.unit)).hom (𝟙 _) := by
  exact legsComm_pasteNat_comp
    (legsComm_of_pasteNat (comp_comparison_hom φ φ' c MC.tensorUnit.unit))
    (legsComm_of_eq_pasteNat
      (naturality_comp_eq_pasteNat φ.trans φ'.trans (MC.tensorUnit.rApp c)))

/-- The exchange at an identity 1-morphism moved along a module transformation. -/
theorem prodSwap_eq (φ : G ⟶ G') {c c' : C} (x : c ⟶ c') :
    (prodSwap MC.tensor x (φ.trans.app MC.tensorUnit.unit)).hom =
      MC.tensorHom (𝟙 c) (φ.trans.app MC.tensorUnit.unit) ◁ (G'.evalLeg MC.tensorUnit.unit x).hom ≫
        ((regular MC).actNat (idNat x) (φ.trans.naturality (𝟙 MC.tensorUnit.unit))).inv ≫
        (G.evalLeg MC.tensorUnit.unit x).inv ▷
          MC.tensorHom (𝟙 c') (φ.trans.app MC.tensorUnit.unit) := by
  let I := MC.tensorUnit.unit
  let f := φ.trans.app I
  have e : f ◁ (G'.mapId I).inv ≫ (φ.trans.naturality (𝟙 I)).inv ≫ (G.mapId I).hom ▷ f =
      (ρ_ f).hom ≫ (λ_ f).inv := by
    have h : φ.trans.naturality (𝟙 I) ≪≫ whiskerLeftIso f (G'.mapId I) =
        whiskerRightIso (G.mapId I) f ≪≫ λ_ f ≪≫ (ρ_ f).symm :=
      Iso.ext (φ.trans.naturality_id I)
    have h' := congrArg (fun t => t.inv ≫ (G.mapId I).hom ▷ f) h
    simpa using h'
  let p : (c, G.obj I) ⟶ (c, G'.obj I) := 𝟙 c ×ₘ f
  let q : (c', G.obj I) ⟶ (c', G'.obj I) := 𝟙 c' ×ₘ f
  let i : (x ×ₘ 𝟙 (G'.obj I) : (c, G'.obj I) ⟶ (c', G'.obj I)) ⟶ x ×ₘ G'.map (𝟙 I) :=
    𝟙 x ×ₘ (G'.mapId I).inv
  let j : (x ×ₘ G.map (𝟙 I) : (c, G.obj I) ⟶ (c', G.obj I)) ⟶ x ×ₘ 𝟙 (G.obj I) :=
    𝟙 x ×ₘ (G.mapId I).hom
  let κ : p ≫ (x ×ₘ G'.map (𝟙 I)) ⟶ (x ×ₘ G.map (𝟙 I)) ≫ q :=
    (idNat x).inv ×ₘ (φ.trans.naturality (𝟙 I)).inv
  refine Eq.trans ?_ (core_map_conj MC.tensor i κ j)
  refine congrArg (fun t => (MC.tensor.mapComp p (x ×ₘ 𝟙 (G'.obj I))).inv ≫ MC.tensor.map₂ t ≫
    (MC.tensor.mapComp (x ×ₘ 𝟙 (G.obj I)) q).hom) (Prod.ext ?_ e.symm)
  change (λ_ x).hom ≫ (ρ_ x).inv = 𝟙 c ◁ 𝟙 x ≫ (idNat x).inv ≫ 𝟙 x ▷ 𝟙 c'
  simp [idNat]

/-- The first part of the cube. -/
theorem evalNat_legsComm (φ : G ⟶ G') {c c' : C} (x : c ⟶ c') :
    LegsComm (sqVPaste (φ.comparison c MC.tensorUnit.unit).symm (G'.evalNat MC.tensorUnit.unit x))
      (sqVPaste (G.evalNat MC.tensorUnit.unit x) (φ.comparison c' MC.tensorUnit.unit).symm)
      (prodSwap MC.tensor x (φ.trans.app MC.tensorUnit.unit)).hom
      (φ.trans.naturality (MC.tensorHom x (𝟙 MC.tensorUnit.unit))).inv := by
  have h := legsComm_changeLeg (G.evalLeg MC.tensorUnit.unit x) (G'.evalLeg MC.tensorUnit.unit x)
    (legsComm_turn (legsComm_of_cube (φ.comparison_naturality x (𝟙 MC.tensorUnit.unit))))
  rw [prodSwap_eq]
  exact h

/-- The squares in the first variable and those at a module transformation exchange. -/
theorem evalMulMap_exchange (φ : G ⟶ G') {c c' : C} (x : c ⟶ c') :
    LegsComm (sqVPaste (evalMulMap φ c) (evalMulNat G' x))
      (sqVPaste (evalMulNat G x) (evalMulMap φ c'))
      (prodSwap MC.tensor x (φ.trans.app MC.tensorUnit.unit)).hom (φ.trans.naturality x).inv := by
  rw [evalMulNat_eq, evalMulNat_eq]
  exact legsComm_pasteNat_cube (evalNat_legsComm φ x)
    (legsComm_mapSquare φ.trans (MC.tensorUnit.rNat x))

end FurtherTheory
