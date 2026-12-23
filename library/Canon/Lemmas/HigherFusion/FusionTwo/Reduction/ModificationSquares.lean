/-
Module modifications as squares, and cancelling equivalences in them.
-/
import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.Bicategory.QuasiInverse

/-!
# Modifications against the comparisons of module transformations

For module transformations `θ`, `φ : F ⟶ G` and a family of 2-morphisms `g m : θ_m ⟶ φ_m`, the
condition of a module modification at `(c, m)` moves along a 1-morphism of the module at which
`F` and the action are equivalences, and from `(a ⊗ b, m)` and `(b, m)` to `(a, b ▷ m)`.

* `CategoryTheory.Bicategory.SquareComm.cube`: five faces of a cube give the sixth.
* `HigherFusion.ModuleTwoFunctor.IsModificationAt`: the condition at `(c, m)`.
* `HigherFusion.ModuleTwoFunctor.IsModificationAt.map`: moving along an equivalence.
* `HigherFusion.ModuleTwoFunctor.IsModificationAt.assoc`: moving along the associativity.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Whiskering on the left with an equivalence is faithful. -/
theorem IsEquivalence.whiskerLeft_injective {a b c : B} {f : a ⟶ b} (hf : IsEquivalence f)
    {p q : b ⟶ c} {x y : p ⟶ q} (h : f ◁ x = f ◁ y) : x = y := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ((Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence c).functor.map_injective h

/-- Whiskering on the left with an equivalence is full. -/
theorem IsEquivalence.exists_whiskerLeft_eq {a b c : B} {f : a ⟶ b} (hf : IsEquivalence f)
    {p q : b ⟶ c} (z : f ≫ p ⟶ f ≫ q) : ∃ x : p ⟶ q, f ◁ x = z := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ((Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence c).functor.map_surjective z

/-- A pseudofunctor carries equivalences to equivalences. -/
theorem IsEquivalence.map' {D : Type u₂} [Bicategory.{w₂, v₂} D] (T : B ⥤ᵖ D) {a b : B}
    {f : a ⟶ b} (hf : IsEquivalence f) : IsEquivalence (T.map f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨T.map g, ⟨(T.mapId a).symm ≪≫ T.map₂Iso η ≪≫ T.mapComp f g⟩,
    ⟨(T.mapComp g f).symm ≪≫ T.map₂Iso ε ≪≫ T.mapId b⟩⟩

/-- A cube with five commuting faces: the sixth commutes after whiskering with the leg. -/
theorem SquareComm.cube {a a' b b' c c' d d' : B} {m : a ⟶ a'} {u : c ⟶ c'} {v : b ⟶ b'}
    {k : d ⟶ d'} {P : c ⟶ a} {P' : c' ⟶ a'} {Q Q₂ : a ⟶ b} {Q' Q₂' : a' ⟶ b'}
    {R R₂ : c ⟶ d} {R' R₂' : c' ⟶ d'} {S : d ⟶ b} {S' : d' ⟶ b'}
    {L₁ : u ≫ P' ≅ P ≫ m} {L₂ : m ≫ Q' ≅ Q ≫ v} {L₂₂ : m ≫ Q₂' ≅ Q₂ ≫ v}
    {R₁ : u ≫ R' ≅ R ≫ k} {R₁₂ : u ≫ R₂' ≅ R₂ ≫ k} {T : k ≫ S' ≅ S ≫ v}
    {w : P ≫ Q ≅ R ≫ S} {w' : P' ≫ Q' ≅ R' ≫ S'} {w₂ : P ≫ Q₂ ≅ R₂ ≫ S}
    {w₂' : P' ≫ Q₂' ≅ R₂' ≫ S'} {gQ : Q ⟶ Q₂} {gQ' : Q' ⟶ Q₂'} {gR : R ⟶ R₂}
    {gR' : R' ⟶ R₂'}
    (h₁ : SquareComm (pasteNat L₁ L₂) (pasteNat R₁ T) w.hom w'.hom)
    (h₂ : SquareComm (pasteNat L₁ L₂₂) (pasteNat R₁₂ T) w₂.hom w₂'.hom)
    (hQ : SquareComm L₂ L₂₂ gQ gQ') (hR : SquareComm R₁ R₁₂ gR gR')
    (h : P ◁ gQ ≫ w₂.hom = w.hom ≫ gR ▷ S) :
    u ◁ (P' ◁ gQ' ≫ w₂'.hom) = u ◁ (w'.hom ≫ gR' ▷ S') := by
  have e₁ : SquareComm _ _ (P ◁ gQ ≫ w₂.hom) (P' ◁ gQ' ≫ w₂'.hom) :=
    (hQ.whiskerLeft L₁).comp h₂
  have e₂ : SquareComm _ _ (w.hom ≫ gR ▷ S) (w'.hom ≫ gR' ▷ S') := h₁.comp (hR.whiskerRight T)
  unfold SquareComm at e₁ e₂
  rw [← cancel_mono (pasteNat R₁₂ T).hom, e₁, e₂, h]

/-- The end of a prism: two prisms on the same cells `ω` over commuting families of 2-cells
between their vertical edges, all faces but one commuting, have the last face commute after
whiskering. -/
theorem core_prism_face {P₁ Q₁ R₁ S₁ T₁ P₂ Q₂ R₂ S₂ T₂ : B}
    {a₁ : P₁ ⟶ Q₁} {c₁ : Q₁ ⟶ R₁} {d₁ : R₁ ⟶ T₁} {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁}
    {a₂ : P₂ ⟶ Q₂} {c₂ : Q₂ ⟶ R₂} {d₂ : R₂ ⟶ T₂} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
    {p p' : P₁ ⟶ P₂} {q q' : Q₁ ⟶ Q₂} {r r' : R₁ ⟶ R₂} {s s' : S₁ ⟶ S₂} {t t' : T₁ ⟶ T₂}
    (ω : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω' : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Sd : d₁ ≫ t ≅ r ≫ d₂)
    (Sc : c₁ ≫ r ≅ q ≫ c₂) (Sa : p ≫ a₂ ≅ a₁ ≫ q)
    (N' : h₁ ≫ t' ≅ s' ≫ h₂) (Se' : e₁ ≫ s' ≅ p' ≫ e₂) (Sd' : d₁ ≫ t' ≅ r' ≫ d₂)
    (Sc' : c₁ ≫ r' ≅ q' ≫ c₂) (Sa' : p' ≫ a₂ ≅ a₁ ≫ q')
    (hθ : e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _)
    (hφ : e₁ ◁ N'.inv ⊗≫ ω.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫ a₁ ◁ Sc'.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se'.hom ▷ h₂ ⊗≫ p' ◁ ω'.hom ⊗≫ Sa'.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _)
    {gp : p ⟶ p'} {gq : q ⟶ q'} {gr : r ⟶ r'} {gs : s ⟶ s'} {gt : t ⟶ t'}
    (hN : SquareComm N N' gs gt) (hSe : SquareComm Se Se' gp gs) (hSc : SquareComm Sc Sc' gq gr)
    (hSa : LegsComm Sa Sa' gp gq) :
    a₁ ◁ c₁ ◁ (d₁ ◁ gt ≫ Sd'.hom) = a₁ ◁ c₁ ◁ (Sd.hom ≫ gr ▷ d₂) := by
  have hN' : gs ▷ h₂ ≫ N'.inv = N.inv ≫ h₁ ◁ gt := by
    rw [Iso.comp_inv_eq, Category.assoc, hN]
    simp
  unfold SquareComm at hSe hSc
  unfold LegsComm at hSa
  have key : e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ (d₁ ◁ gt ≫ Sd'.hom) ⊗≫
        a₁ ◁ Sc'.hom ▷ d₂ =
      e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ (Sd.hom ≫ gr ▷ d₂) ⊗≫
        a₁ ◁ Sc'.hom ▷ d₂ := by
    calc
      _ = e₁ ◁ N.inv ⊗≫ (ω.hom ▷ t ≫ (a₁ ≫ c₁ ≫ d₁) ◁ gt) ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫
            a₁ ◁ Sc'.hom ▷ d₂ := by bicategory
      _ = 𝟙 _ ⊗≫ e₁ ◁ (N.inv ≫ h₁ ◁ gt) ⊗≫ ω.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫
            a₁ ◁ Sc'.hom ▷ d₂ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ e₁ ◁ gs ▷ h₂ ⊗≫ (e₁ ◁ N'.inv ⊗≫ ω.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫
            a₁ ◁ Sc'.hom ▷ d₂) := by rw [← hN']; bicategory
      _ = 𝟙 _ ⊗≫ (e₁ ◁ gs ≫ Se'.hom) ▷ h₂ ⊗≫ p' ◁ ω'.hom ⊗≫
            Sa'.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by rw [hφ]; bicategory
      _ = 𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ (gp ▷ (e₂ ≫ h₂) ≫ p' ◁ ω'.hom) ⊗≫
            Sa'.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by rw [hSe]; bicategory
      _ = 𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫
            (gp ▷ a₂ ≫ Sa'.hom) ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = (𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫
            𝟙 (a₁ ≫ (q ≫ c₂) ≫ d₂)) ⊗≫ a₁ ◁ gq ▷ c₂ ▷ d₂ ⊗≫ 𝟙 _ := by rw [hSa]; bicategory
      _ = e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫
            a₁ ◁ (Sc.hom ≫ gq ▷ c₂) ▷ d₂ := by rw [← hθ]; bicategory
      _ = _ := by rw [← hSc]; bicategory
  simp only [bicategoricalComp, cancel_epi, cancel_mono] at key
  simpa [bicategoricalComp] using key

end CategoryTheory.Bicategory

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

namespace ActionData

variable (A : ActionData MC N)

/-- The action next to a fixed square respects commuting 2-morphisms. -/
theorem actNat_squareComm₂ {a a' b b' : C} {p : a ⟶ a'} {p' : b ⟶ b'} {f : a ⟶ b} {f' : a' ⟶ b'}
    (ρ : p ≫ f' ≅ f ≫ p') {x y x' y' : N} {q : x ⟶ x'} {q' : y ⟶ y'} {g g₂ : x ⟶ y}
    {g' g₂' : x' ⟶ y'} {n : q ≫ g' ≅ g ≫ q'} {n₂ : q ≫ g₂' ≅ g₂ ≫ q'} {e : g ⟶ g₂}
    {e' : g' ⟶ g₂'} (h : SquareComm n n₂ e e') :
    SquareComm (A.actNat ρ n) (A.actNat ρ n₂)
      (A.act.map₂ (f := f ×ₘ g) (g := f ×ₘ g₂) (𝟙 f ×ₘ e))
      (A.act.map₂ (f := f' ×ₘ g') (g := f' ×ₘ g₂') (𝟙 f' ×ₘ e')) := by
  let Q : (p ×ₘ q : (a, x) ⟶ (a', x')) ≫ (f' ×ₘ g') ≅ (f ×ₘ g) ≫ (p' ×ₘ q') := Iso.prod ρ n
  let Q₂ : (p ×ₘ q : (a, x) ⟶ (a', x')) ≫ (f' ×ₘ g₂') ≅ (f ×ₘ g₂) ≫ (p' ×ₘ q') :=
    Iso.prod ρ n₂
  have hQ : SquareComm Q Q₂ (𝟙 f ×ₘ e) (𝟙 f' ×ₘ e') := Prod.ext (SquareComm.refl ρ) h
  exact SquareComm.map A.act hQ

/-- The associativity square at two identities is natural. -/
theorem assocIdNat_legsComm (a b : C) {m m' : N} {x x' : m ⟶ m'} (g : x ⟶ x') :
    LegsComm (A.assocIdNat a b x) (A.assocIdNat a b x')
      (A.act.map₂ (f := 𝟙 (MC.tensorObj a b) ×ₘ x) (g := 𝟙 (MC.tensorObj a b) ×ₘ x')
        (𝟙 (𝟙 (MC.tensorObj a b)) ×ₘ g))
      (A.act.map₂ (f := 𝟙 a ×ₘ A.actHom (𝟙 b) x) (g := 𝟙 a ×ₘ A.actHom (𝟙 b) x')
        (𝟙 (𝟙 a) ×ₘ A.act.map₂ (f := 𝟙 b ×ₘ x) (g := 𝟙 b ×ₘ x') (𝟙 (𝟙 b) ×ₘ g))) := by
  have h : A.act.map₂ (f := MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ x)
      (g := MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ x')
      (MC.tensor.map₂ (𝟙 (𝟙 a ×ₘ 𝟙 b : (a, b) ⟶ (a, b))) ×ₘ g) ▷ A.assocApp a b m' ≫
      (A.assocNat (𝟙 a) (𝟙 b) x').hom = (A.assocNat (𝟙 a) (𝟙 b) x).hom ≫
        A.assocApp a b m ◁ A.act.map₂ (f := 𝟙 a ×ₘ A.actHom (𝟙 b) x)
          (g := 𝟙 a ×ₘ A.actHom (𝟙 b) x')
          (𝟙 (𝟙 a) ×ₘ A.act.map₂ (f := 𝟙 b ×ₘ x) (g := 𝟙 b ×ₘ x') (𝟙 (𝟙 b) ×ₘ g)) :=
    A.assoc.hom.naturality_naturality (f := (𝟙 a ×ₘ 𝟙 b) ×ₘ x) (g := (𝟙 a ×ₘ 𝟙 b) ×ₘ x')
      (𝟙 (𝟙 a ×ₘ 𝟙 b) ×ₘ g)
  rw [PrelaxFunctor.map₂_id] at h
  unfold LegsComm assocIdNat
  simp only [Iso.trans_hom, whiskerRightIso_hom, actHomIso, PrelaxFunctor.map₂Iso_hom,
    Category.assoc]
  rw [← comp_whiskerRight_assoc, ← A.act.map₂_comp, ← h, ← comp_whiskerRight_assoc,
    ← A.act.map₂_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end ActionData

namespace ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}
  (θ φ : Transformation F G) (g : ∀ m, θ.trans.app m ⟶ φ.trans.app m)

/-- The condition of a module modification at `(c, m)`. -/
abbrev IsModificationAt (c : C) (m : M) : Prop :=
  F.χApp c m ◁ g (A.actObj c m) ≫ (φ.comparison c m).hom =
    (θ.comparison c m).hom ≫
      B.act.map₂ (f := 𝟙 c ×ₘ θ.trans.app m) (g := 𝟙 c ×ₘ φ.trans.app m)
        (𝟙 (𝟙 c) ×ₘ g m) ▷ G.χApp c m

variable {θ φ g}

/-- A module modification at `(c, m)` moves along a 1-morphism `x : m ⟶ m'` with equivalences
as images. -/
theorem IsModificationAt.map
    (hg : ∀ {m m' : M} (x : m ⟶ m'), SquareComm (θ.trans.naturality x) (φ.trans.naturality x)
      (g m) (g m'))
    {c : C} {m m' : M} (h : IsModificationAt θ φ g c m) (x : m ⟶ m')
    (hx : IsEquivalence (F.map x)) : IsModificationAt θ φ g c m' := by
  have hu : IsEquivalence (B.actHom (𝟙 c) (F.map x)) := by
    obtain ⟨y, ⟨η⟩, ⟨ε⟩⟩ := hx
    refine IsEquivalence.map' B.act (f := (𝟙 c ×ₘ F.map x : (c, F.obj m) ⟶ (c, F.obj m')))
      ⟨(𝟙 c ×ₘ y : (c, F.obj m') ⟶ (c, F.obj m)), ⟨Iso.prod (λ_ (𝟙 c)).symm η⟩,
        ⟨Iso.prod (λ_ (𝟙 c)) ε⟩⟩
  refine hu.whiskerLeft_injective ?_
  exact SquareComm.cube (θ.comparison_naturality (𝟙 c) x) (φ.comparison_naturality (𝟙 c) x)
    (hg (A.actHom (𝟙 c) x)) (B.actNat_squareComm₂ (idNat (𝟙 c)) (hg x)) h

/-- A module modification at `(a ⊗ b, m)` and at `(b, m)` is one at `(a, b ▷ m)`. -/
theorem IsModificationAt.assoc
    (hg : ∀ {m m' : M} (x : m ⟶ m'), SquareComm (θ.trans.naturality x) (φ.trans.naturality x)
      (g m) (g m'))
    {a b : C} {m : M} (hab : IsModificationAt θ φ g (MC.tensorObj a b) m)
    (hb : IsModificationAt θ φ g b m) : IsModificationAt θ φ g a (A.actObj b m) := by
  let ι := Iso.refl (𝟙 a ≫ 𝟙 a)
  have hSc : SquareComm (B.actNat ι (θ.comparison b m)) (B.actNat ι (φ.comparison b m))
      (B.act.map₂ (𝟙 (𝟙 a) ×ₘ B.act.map₂ (f := 𝟙 b ×ₘ θ.trans.app m)
        (g := 𝟙 b ×ₘ φ.trans.app m) (𝟙 (𝟙 b) ×ₘ g m)))
      (B.act.map₂ (f := 𝟙 a ×ₘ θ.trans.app (A.actObj b m))
        (g := 𝟙 a ×ₘ φ.trans.app (A.actObj b m)) (𝟙 (𝟙 a) ×ₘ g (A.actObj b m))) :=
    B.actNat_squareComm₂ ι hb
  have key := core_prism_face (F.ω a b m) (G.ω a b m)
    (θ.trans.naturality (A.assocApp a b m)) (θ.comparison (MC.tensorObj a b) m)
    (θ.comparison a (A.actObj b m)) (B.actNat ι (θ.comparison b m))
    (B.assocIdNat a b (θ.trans.app m))
    (φ.trans.naturality (A.assocApp a b m)) (φ.comparison (MC.tensorObj a b) m)
    (φ.comparison a (A.actObj b m)) (B.actNat ι (φ.comparison b m))
    (B.assocIdNat a b (φ.trans.app m)) (θ.assoc_axiom a b m) (φ.assoc_axiom a b m)
    (hg (A.assocApp a b m)) hab hSc (B.assocIdNat_legsComm a b (g m))
  have hα : IsEquivalence (B.assocApp a b (F.obj m)) :=
    ⟨B.assoc.inv.app ((a, b), F.obj m), ⟨Reduction.modAppIso B.assoc.unit ((a, b), F.obj m)⟩,
      ⟨Reduction.modAppIso B.assoc.counit ((a, b), F.obj m)⟩⟩
  refine IsEquivalence.whiskerLeft_injective ?_ (hα.whiskerLeft_injective key)
  obtain ⟨e, he⟩ := F.χ_isEquivalence (b, m)
  refine IsEquivalence.map' B.act ⟨(𝟙 a ×ₘ e.inv : (a, F.obj (A.actObj b m)) ⟶ _),
    ⟨Iso.prod (λ_ (𝟙 a)).symm (e.unit ≪≫ eqToIso (by rw [he]; rfl))⟩,
    ⟨Iso.prod (λ_ (𝟙 a)) (eqToIso (by rw [he]; rfl) ≪≫ e.counit)⟩⟩

end ModuleTwoFunctor

end HigherFusion
