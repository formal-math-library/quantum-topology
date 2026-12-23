/-
Bimodule endofunctors and balancings multiplied by a character.
-/
import Canon.Lemmas.DefectTQFT.Walls.SmallPointed
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity
import Canon.TensorCat.Balanced
import Canon.TensorCat.DrinfeldCenter
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Twists by a character

A monoidal automorphism of the identity functor of a monoidal category `C` restricts to full
monoidal subcategories, acts on the Drinfeld centre of `C`, and can be multiplied into the balancing
of a `C`-balanced functor.  A non-trivial character of the group of three elements gives such an
automorphism of the small category of vector spaces graded by that group.

## Main definitions

* `Published.TensorCategory.CharacterTwist.act`: the action of a non-trivial character on the graded
  vector spaces.
* `Published.TensorCategory.CharacterTwist.twist`: the identity functor with its left lineator
  multiplied by that action; it is not isomorphic to the identity as a bimodule functor
  (`isEmpty_twist_iso`).
* `Published.TensorCategory.CharacterTwist.centreIso`: the automorphism of a central object.
* `Published.TensorCategory.CharacterTwist.twistBalancing`: a balanced functor with its balancing
  multiplied by an automorphism.
-/

noncomputable section

namespace Published.TensorCategory.CharacterTwist

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open Functor.LaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

section Pullback

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {U : A ⥤ B}
  (hU : U.FullyFaithful) (θ : 𝟭 B ≅ 𝟭 B)

/-- A natural automorphism of the identity functor restricts to a full subcategory. -/
def pullIso : 𝟭 A ≅ 𝟭 A :=
  NatIso.ofComponents (fun X => hU.preimageIso (θ.app (U.obj X))) fun f =>
    hU.map_injective (by simpa using θ.hom.naturality (U.map f))

/-- The restriction is given by the components of the automorphism. -/
theorem map_pullIso (X : A) : U.map ((pullIso hU θ).hom.app X) = θ.hom.app (U.obj X) := by
  simp [pullIso]

variable [MonoidalCategory A] [MonoidalCategory B] [U.Monoidal]

/-- The restriction of a monoidal automorphism respects tensor products. -/
theorem pullIso_tensor (hθ : ∀ a b : B, θ.hom.app (a ⊗ b) = θ.hom.app a ⊗ₘ θ.hom.app b) (a b : A) :
    (pullIso hU θ).hom.app (a ⊗ b) = (pullIso hU θ).hom.app a ⊗ₘ (pullIso hU θ).hom.app b := by
  refine hU.map_injective ?_
  have h := θ.hom.naturality (μ U a b)
  have h2 := μ_natural U ((pullIso hU θ).hom.app a) ((pullIso hU θ).hom.app b)
  rw [map_pullIso, map_pullIso] at h2
  rw [map_pullIso, ← cancel_epi (μ U a b)]
  refine h.trans (Eq.trans ?_ h2)
  exact congrArg (· ≫ μ U a b) (hθ _ _)

/-- The restriction of a monoidal automorphism is the identity at the unit object. -/
theorem pullIso_unit (h1 : θ.hom.app (𝟙_ B) = 𝟙 (𝟙_ B)) :
    (pullIso hU θ).hom.app (𝟙_ A) = 𝟙 (𝟙_ A) := by
  refine hU.map_injective ?_
  have h := θ.hom.naturality (ε U)
  rw [map_pullIso, ← cancel_epi (ε U)]
  refine h.trans ((congrArg (· ≫ ε U) h1).trans ?_)
  simp

end Pullback

section Centre

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism `β` that commutes with the product of two automorphisms and with the second of them
commutes with the first. -/
theorem comm_of_comm_tensor {X U : C} {β : X ⊗ U ⟶ U ⊗ X} {a : X ⟶ X} {b : U ⟶ U} [IsIso b]
    (h : β ≫ (b ⊗ₘ a) = (a ⊗ₘ b) ≫ β) (h2 : X ◁ b ≫ β = β ≫ b ▷ X) : a ▷ U ≫ β = β ≫ U ◁ a := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc, h2,
    ← whisker_exchange] at h
  rw [← cancel_mono (b ▷ X), Category.assoc, Category.assoc, h]

variable (θ : 𝟭 C ≅ 𝟭 C) (hθ : ∀ a b : C, θ.hom.app (a ⊗ b) = θ.hom.app a ⊗ₘ θ.hom.app b)

include hθ in
/-- A monoidal automorphism of the identity functor commutes with every half-braiding. -/
theorem halfBraiding_comm_app (z : DrinfeldCenter C) (U : C) :
    θ.hom.app ((DrinfeldCenter.forget C).obj z) ▷ U ≫ (DrinfeldCenter.halfBraiding z U).hom =
      (DrinfeldCenter.halfBraiding z U).hom ≫
        U ◁ θ.hom.app ((DrinfeldCenter.forget C).obj z) :=
  have : IsIso (show U ⟶ U from θ.hom.app U) := inferInstanceAs (IsIso (θ.app U).hom)
  comm_of_comm_tensor (b := θ.hom.app U)
    ((congrArg (_ ≫ ·) (hθ _ _)).symm.trans
      ((θ.hom.naturality _).trans (congrArg (· ≫ _) (hθ _ _))))
    (DrinfeldCenter.halfBraiding_naturality z (θ.hom.app U))

/-- The automorphism of a central object that a monoidal automorphism of the identity functor
gives. -/
def centreIso (z : DrinfeldCenter C) : z ≅ z :=
  have : IsIso ((DrinfeldCenter.forget C).map
      (DrinfeldCenter.homMk (X := z) (Y := z) _ (halfBraiding_comm_app θ hθ z))) :=
    inferInstanceAs (IsIso (θ.app ((DrinfeldCenter.forget C).obj z)).hom)
  have := isIso_of_reflects_iso
    (DrinfeldCenter.homMk (X := z) (Y := z) _ (halfBraiding_comm_app θ hθ z))
    (DrinfeldCenter.forget C)
  asIso (DrinfeldCenter.homMk _ (halfBraiding_comm_app θ hθ z))

/-- The automorphism of a central object is that of the underlying object. -/
theorem forget_centreIso (z : DrinfeldCenter C) :
    (DrinfeldCenter.forget C).map (centreIso θ hθ z).hom =
      θ.hom.app ((DrinfeldCenter.forget C).obj z) := rfl

/-- The automorphisms of the central objects are natural. -/
theorem centreIso_naturality {z z' : DrinfeldCenter C} (g : z ⟶ z') :
    g ≫ (centreIso θ hθ z').hom = (centreIso θ hθ z).hom ≫ g :=
  DrinfeldCenter.hom_ext (by
    rw [Functor.map_comp, Functor.map_comp, forget_centreIso, forget_centreIso]
    exact θ.hom.naturality _)

/-- The automorphisms of the central objects respect tensor products. -/
theorem centreIso_tensor (a b : DrinfeldCenter C) :
    (centreIso θ hθ (a ⊗ b)).hom = (centreIso θ hθ a).hom ⊗ₘ (centreIso θ hθ b).hom :=
  DrinfeldCenter.hom_ext (hθ _ _)

/-- The automorphism of the unit object of the centre is the identity. -/
theorem centreIso_unit (h1 : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C)) :
    (centreIso θ hθ (𝟙_ (DrinfeldCenter C))).hom = 𝟙 _ :=
  DrinfeldCenter.hom_ext h1

end Centre

section Balancing

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A balanced functor with its balancing multiplied by a monoidal automorphism of the identity
functor. -/
def twistBalancing (B : TensorCat.BalancedFunctor k C M N L) (t : ∀ c : C, c ≅ c)
    (ht : ∀ {c c' : C} (g : c ⟶ c'), g ≫ (t c').hom = (t c).hom ≫ g)
    (hm : ∀ a b : C, (t (a ⊗ b)).hom = (t a).hom ⊗ₘ (t b).hom)
    (h1 : (t (𝟙_ C)).hom = 𝟙 (𝟙_ C)) : TensorCat.BalancedFunctor k C M N L where
  functor := B.functor
  isRightExactBilinear := B.isRightExactBilinear
  balancing m c n := B.balancing m c n ≪≫ (B.functor.obj m).mapIso
    (((MonoidalLeftAction.curriedAction C N).mapIso (t c)).app n)
  balancing_naturality {m m' c c' n n'} f g h := by
    have h2 : ((t c).hom ⊵ₗ n) ≫ (g ⊙ₗₘ h) = (g ⊙ₗₘ h) ≫ ((t c').hom ⊵ₗ n') := by
      rw [← MonoidalLeftAction.actionHom_id, ← MonoidalLeftAction.actionHom_id,
        ← MonoidalLeftAction.actionHom_comp, ← MonoidalLeftAction.actionHom_comp, ht]
      simp
    change _ ≫ _ ≫ (B.balancing m' c' n').hom ≫ (B.functor.obj m').map ((t c').hom ⊵ₗ n') =
      ((B.balancing m c n).hom ≫ (B.functor.obj m).map ((t c).hom ⊵ₗ n)) ≫ _
    rw [reassoc_of% B.balancing_naturality f g h, Category.assoc, NatTrans.naturality_assoc,
      ← Functor.map_comp, ← Functor.map_comp, h2]
  pentagon m c c' n := by
    have h2 := B.balancing_naturality (𝟙 m) (𝟙 c) ((t c').hom ⊵ₗ n)
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalLeftAction.id_actionHom] at h2
    change _ ≫ ((B.balancing (m ⊙ᵣ c) c' n).hom ≫ (B.functor.obj _).map ((t c').hom ⊵ₗ n)) ≫
      (B.balancing m c (c' ⊙ₗ n)).hom ≫ (B.functor.obj m).map ((t c).hom ⊵ₗ (c' ⊙ₗ n)) =
      ((B.balancing m (c ⊗ c') n).hom ≫ (B.functor.obj m).map ((t (c ⊗ c')).hom ⊵ₗ n)) ≫ _
    have h3 : ((t c).hom ⊗ₘ (t c').hom) ⊵ₗ n ≫ (αₗ c c' n).hom =
        (αₗ c c' n).hom ≫ c ⊴ₗ ((t c').hom ⊵ₗ n) ≫ (t c).hom ⊵ₗ (c' ⊙ₗ n) := by
      rw [← MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionAssocIso_hom_naturality,
        MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_def']
    rw [Category.assoc, reassoc_of% h2, reassoc_of% B.pentagon m c c' n, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hm, h3]
  triangle m n := by
    change ((B.balancing m (𝟙_ C) n).hom ≫ (B.functor.obj m).map ((t (𝟙_ C)).hom ⊵ₗ n)) ≫ _ = _
    rw [h1]
    simp [B.triangle]

end Balancing

section Three

open DefectTQFT.SmallPointed

/-- The group of three elements has a non-trivial character. -/
theorem exists_character : ∃ χ : Multiplicative (ZMod 3) →* ℂˣ, χ ≠ 1 := by
  have : NeZero ((Monoid.exponent (Multiplicative (ZMod 3)) : ℕ) : ℂ) :=
    ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (Multiplicative (ZMod 3)) ℂ (a := Multiplicative.ofAdd 1) (by decide)
  exact ⟨χ, fun h => hχ (by rw [h]; rfl)⟩

/-- A non-trivial character of the group of three elements. -/
def character : Multiplicative (ZMod 3) →* ℂˣ := exists_character.choose

/-- The action of the character on the graded vector spaces: its value at `g` in degree `g`. -/
def act : 𝟭 three.carrier ≅ 𝟭 three.carrier :=
  pullIso (fullyFaithfulInducedFunctor obj) (VecG.characterIso _ character)

local instance : (inducedFunctor obj).Monoidal :=
  inferInstanceAs equiv.inverse.Monoidal

/-- The action of the character respects tensor products. -/
theorem act_tensor (a b : three.carrier) :
    act.hom.app (a ⊗ b) = act.hom.app a ⊗ₘ act.hom.app b :=
  pullIso_tensor (fullyFaithfulInducedFunctor obj) _ (VecG.characterIso_hom_app_tensor _ character)
    a b

/-- The action of the character is the identity at the unit object. -/
theorem act_unit : act.hom.app (𝟙_ three.carrier) = 𝟙 (𝟙_ three.carrier) :=
  pullIso_unit (fullyFaithfulInducedFunctor obj) _ (VecG.characterIso_hom_app_unit _ character)

/-- A character that acts trivially on the one-dimensional space of degree `g` is `1` at `g`. -/
theorem apply_eq_one {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G ℂˣ) (χ : G →* ℂˣ)
    (g : G) (h : (VecG.characterIso ω χ).hom.app (VecG.Obj.of ℂ ω (Fin 1) fun _ => g) = 𝟙 _) :
    χ g = 1 := by
  have h2 := congrArg (fun f => VecG.mat f (0 : Fin 1) (0 : Fin 1)) h
  have h4 : VecG.mat (𝟙 (VecG.Obj.of ℂ ω (Fin 1) fun _ => g)) (0 : Fin 1) (0 : Fin 1) = 1 := by
    rw [VecG.mat_id]
    simp
  exact Units.ext (by simpa [VecG.characterIso_hom_app, VecG.mat_mono_apply, h4] using h2)

/-- The action of the character is not the identity. -/
theorem exists_act_ne : ∃ X : three.carrier, act.hom.app X ≠ 𝟙 X := by
  by_contra! h
  refine exists_character.choose_spec (MonoidHom.ext fun g => apply_eq_one
    (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.cyclicThreeComplex) character g ?_)
  exact (map_pullIso (fullyFaithfulInducedFunctor obj) _ _).symm.trans
    ((congrArg (inducedFunctor obj).map (h (⟨1, fun _ => g⟩ :
      Σ n : ℕ, Fin n → Multiplicative (ZMod 3)))).trans (CategoryTheory.Functor.map_id _ _))

/-- The identity functor of the graded vector spaces with its left lineator multiplied by the action
of the character, as an endofunctor of the regular bimodule category. -/
def twist : regular three ⟶ regular three :=
  show BimoduleFunctor ℂ three.carrier three.carrier three.carrier three.carrier from
    BimoduleFunctor.twistedId ℂ act act_tensor act_unit

/-- The twisted identity functor is not isomorphic to the identity functor. -/
theorem isEmpty_twist_iso : IsEmpty (𝟙 (regular three) ≅ twist) := by
  refine ⟨fun η => ?_⟩
  have η' : BimoduleFunctor.id ℂ three.carrier three.carrier three.carrier ≅
      BimoduleFunctor.twistedId ℂ act act_tensor act_unit := η
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := three.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := three.carrier)
  have hend (f : 𝟙_ three.carrier ⟶ 𝟙_ three.carrier) : ∃ r : ℂ, f = r • 𝟙 _ := by
    have h : IsFusion ℂ three.carrier := inferInstance
    obtain ⟨r, hr⟩ := exists_smul_id_eq h.unit_end f
    exact ⟨r, hr.symm⟩
  obtain ⟨X, hX⟩ := exists_act_ne
  exact hX (BimoduleFunctor.app_eq_id_of_iso_twistedId ℂ hend act act_tensor act_unit η' X)

/-- The action of the character is not the identity on some central object. -/
theorem exists_centre_act_ne : ∃ z : DrinfeldCenter three.carrier,
    act.hom.app ((DrinfeldCenter.forget three.carrier).obj z) ≠
      𝟙 ((DrinfeldCenter.forget three.carrier).obj z) := by
  obtain ⟨X, hX⟩ := exists_act_ne
  refine ⟨(CenterTransport.centerFunctor equiv).obj
    ((Center.ofBraided Big).obj (equiv.inverse.obj X)), fun h => hX ?_⟩
  have h2 := act.hom.naturality (equiv.counitIso.hom.app X)
  have h3 := h2.trans ((congrArg (· ≫ equiv.counitIso.hom.app X) h).trans (Category.id_comp _))
  exact (cancel_epi (equiv.counitIso.app X).hom).1 (h3.trans (Category.comp_id _).symm)

end Three

end Published.TensorCategory.CharacterTwist
