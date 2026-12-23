import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.SuperVector

/-!
# Super representations of a finite supergroup

Let `(G, ε)` be a finite supergroup. Take super vector spaces with an action of `G` such that `ε`
fixes the even vectors and negates the odd ones. They form a symmetric category, and this category
is that of the representations of `G`, with the flip signed by `ε`. So it may be put in place of the
latter in the definition of the point particles of a monoidal 2-category.

## Main results

* `HigherFusion.exists_superRepresentations_equivalence`
* `HigherFusion.hasPointParticles_iff`
-/

universe w w' v u

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

namespace HigherFusion

variable (k : Type w) [Field k]

/-- The super representations of the finite supergroup `(G, ε)`: an object is a super vector space
with an action of `G` in which `ε` fixes the even vectors and negates the odd ones. -/
def superRepresentations (S : FiniteSupergroup.{w}) :
    ObjectProperty (Action (SuperVec k).1 S.carrier) :=
  fun X => X.ρ S.parity = (HigherFusion.parity k).toIdInvolution.app X.V

instance (S : FiniteSupergroup.{w}) : (superRepresentations k S).IsMonoidal where
  prop_unit := (HigherFusion.parity k).unit.symm
  prop_tensor X Y hX hY := by
    refine Eq.trans ?_ ((HigherFusion.parity k).tensor X.V Y.V).symm
    rw [← hX, ← hY]
    rfl

variable [IsAlgClosed k] [CharZero k]

/-- **Super representations of a finite supergroup** are the representations of the group, and the
exchange of tensor factors of super vector spaces becomes the flip signed by `ε`. -/
theorem exists_superRepresentations_equivalence (S : FiniteSupergroup.{w}) :
    ∃ (e : (superRepresentations k S).FullSubcategory ≌ FDRep k S.carrier)
      (_ : e.functor.Monoidal), e.functor.Additive ∧ e.functor.Linear k ∧ ∀ X Y,
        μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
          FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X) (e.functor.obj Y) ≫
            μ e.functor Y X := by
  obtain ⟨H, _, _, v, hv, hv2, h1, hH, e, _, hl, he, hp⟩ :=
    FurtherProofs.EmergentFermions.exists_superVec_equivalence k
  let F : (SuperVec k).1 ⥤ FGModuleCat k := e.functor ⋙ Action.forget (FGModuleCat k) H
  let Φ : (superRepresentations k S).FullSubcategory ⥤ FDRep k S.carrier :=
    (superRepresentations k S).ι ⋙ F.mapAction S.carrier
  have hkey (X : (superRepresentations k S).FullSubcategory) :
      Action.ρ (e.functor.obj X.obj.V) v = F.map (X.obj.ρ S.parity) := by
    rw [show X.obj.ρ S.parity = _ from X.property]
    exact (congrArg Action.Hom.hom (hp X.obj.V)).symm
  have : Φ.Faithful := inferInstance
  have : Φ.Full := ⟨fun {X Y} φ => by
    let ψ : e.functor.obj X.obj.V ⟶ e.functor.obj Y.obj.V :=
      { hom := φ.hom
        comm := fun h => by
          obtain rfl | rfl := hH h
          · rw [map_one, map_one]
            exact (Category.id_comp _).trans (Category.comp_id _).symm
          · rw [hkey, hkey]
            exact φ.comm S.parity }
    have hψ : F.map (e.functor.preimage ψ) = φ.hom :=
      congrArg Action.Hom.hom (e.functor.map_preimage ψ)
    refine ⟨ObjectProperty.homMk ⟨e.functor.preimage ψ, fun g => F.map_injective ?_⟩,
      Action.Hom.ext hψ⟩
    rw [F.map_comp, F.map_comp, hψ]
    exact φ.comm g⟩
  have : Φ.EssSurj := ⟨fun M => by
    classical
    let f : H →* S.carrier := MonoidHom.mk' (fun h => if h = 1 then 1 else S.parity) fun a b => by
      obtain rfl | rfl := hH a <;> obtain rfl | rfl := hH b <;> simp [h1, hv2, S.parity_mul_self]
    have hf : f v = S.parity := if_neg h1
    let N : FDRep k H := (Action.res (FGModuleCat k) f).obj M
    let r : S.carrier →* End N :=
      { toFun := fun g => ⟨Action.ρ M g, fun h => by
          have hc : Action.ρ M (f h) * Action.ρ M g = Action.ρ M g * Action.ρ M (f h) := by
            rw [← map_mul, ← map_mul]
            congr 1
            obtain rfl | rfl := hH h
            · rw [map_one, one_mul, mul_one]
            · rw [hf]
              exact (Subgroup.mem_center_iff.1 S.parity_mem_center g).symm
          exact hc.symm⟩
        map_one' := Action.Hom.ext (map_one (Action.ρ M))
        map_mul' := fun a b => Action.Hom.ext (map_mul (Action.ρ M) a b) }
    have hr : r S.parity = FDRep.parity v hv N := Action.Hom.ext (congrArg (Action.ρ M) hf.symm)
    refine ⟨⟨⟨e.inverse.obj N, (e.inverse.mapEnd N).comp r⟩, e.functor.map_injective ?_⟩,
      ⟨Action.mkIso ((Action.forget (FGModuleCat k) H).mapIso (e.counitIso.app N)) fun g => ?_⟩⟩
    · refine (cancel_mono (e.counitIso.hom.app N)).1 ?_
      refine (e.counitIso.hom.naturality (r S.parity)).trans ?_
      rw [hp, hr]
      exact Action.Hom.ext ((e.counitIso.hom.app N).comm v).symm
    · exact congrArg Action.Hom.hom (e.counitIso.hom.naturality (r g))⟩
  have : Φ.IsEquivalence := { }
  let _ : Φ.Monoidal := inferInstance
  have : Φ.Linear k := ⟨fun φ c => Action.Hom.ext (F.map_smul c φ.hom.hom)⟩
  have hμ (X Y : (superRepresentations k S).FullSubcategory) :
      (μ Φ X Y).hom = (μ e.functor X.obj.V Y.obj.V).hom := by
    simp only [comp_μ, ObjectProperty.ι_μ, CategoryTheory.Functor.map_id, Category.comp_id,
      Functor.mapAction_μ_hom, Action.forget_μ, Φ, F]
    exact Category.id_comp _
  have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products e.inverse
  have : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
  have : F.Additive := inferInstance
  have : Φ.Additive := ⟨Action.Hom.ext F.map_add⟩
  refine ⟨Φ.asEquivalence, ‹_›, ‹_›, ‹_›, fun X Y => Action.Hom.ext ?_⟩
  have h := congrArg Action.Hom.hom (he X.obj.V Y.obj.V)
  change (μ Φ X Y).hom ≫ F.map (β_ X.obj.V Y.obj.V).hom =
    (FDRep.superBraiding S.parity S.parity_mem_center (Φ.obj X) (Φ.obj Y)).hom ≫ (μ Φ Y X).hom
  rw [hμ, hμ]
  refine h.trans (congrArg (· ≫ (μ e.functor Y.obj.V X.obj.V).hom) ?_)
  let V := F.obj X.obj.V
  let W := F.obj Y.obj.V
  let B (a : V ⟶ V) (b : W ⟶ W) : V ⊗ W ⟶ W ⊗ V :=
    (2 : k)⁻¹ • ((𝟙 _ + a ▷ W + V ◁ b - a ▷ _ ≫ _ ◁ b) ≫ (β_ _ _).hom)
  exact congrArg₂ B (hkey X) (hkey Y)

omit [IsAlgClosed k] [CharZero k] in
/-- An equivalence that carries a family of exchanges to a braiding, composed with a braided
equivalence. -/
private theorem exists_trans_exchange {D C C' : Type*} [Category D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [Category C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear k C] [Category C'] [MonoidalCategory C'] [BraidedCategory C']
    [Preadditive C'] [Linear k C'] (e : D ≌ C) [e.functor.Monoidal] [e.functor.Linear k]
    (E : C ≌ C') [E.functor.Braided] [E.functor.Linear k] (s : ∀ X Y : D, X ⊗ Y ⟶ Y ⊗ X)
    (h : ∀ X Y, μ e.functor X Y ≫ e.functor.map (s X Y) =
      (β_ (e.functor.obj X) (e.functor.obj Y)).hom ≫ μ e.functor Y X) :
    ∃ (e' : D ≌ C') (_ : e'.functor.Monoidal), e'.functor.Linear k ∧
      ∀ X Y, μ e'.functor X Y ≫ e'.functor.map (s X Y) =
        (β_ (e'.functor.obj X) (e'.functor.obj Y)).hom ≫ μ e'.functor Y X := by
  refine ⟨e.trans E, inferInstanceAs (e.functor ⋙ E.functor).Monoidal,
    inferInstanceAs ((e.functor ⋙ E.functor).Linear k), fun X Y => ?_⟩
  change μ (e.functor ⋙ E.functor) X Y ≫ (e.functor ⋙ E.functor).map (s X Y) =
    (β_ ((e.functor ⋙ E.functor).obj X) ((e.functor ⋙ E.functor).obj Y)).hom ≫
      μ (e.functor ⋙ E.functor) Y X
  rw [comp_μ, comp_μ, Functor.comp_map, Category.assoc, ← E.functor.map_comp, h,
    E.functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (Functor.LaxBraided.braided _ _)

open Bicategory in
/-- **Point particles as super representations**: `B` has the point particles of the finite
supergroup `(G, ε)` exactly if the category of endomorphisms of its unit object, braided by
interchange, is the symmetric category of the super representations of `(G, ε)`. -/
theorem hasPointParticles_iff {B : Type u} [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] (MB : MonoidalBicategory B)
    (S : FiniteSupergroup.{w}) :
    HasPointParticles k MB S ↔
      ∃ θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit,
        ∃ (e : EndMonoidal MB.tensorUnit.unit ≌ (superRepresentations k S).FullSubcategory)
          (_ : e.functor.Monoidal),
          @Functor.Linear k _ (EndMonoidal MB.tensorUnit.unit) _ _ _
            (inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))) _
            (inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))) _ e.functor ∧
          ∀ X Y : EndMonoidal MB.tensorUnit.unit,
            μ e.functor X Y ≫ e.functor.map (MB.tensorUnit.endSwap θ X Y).hom =
              (β_ (e.functor.obj X) (e.functor.obj Y)).hom ≫ μ e.functor Y X := by
  have : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.parity_mem_center⟩
  have : Fact (S.parity ^ 2 = 1) := ⟨(pow_two _).trans S.parity_mul_self⟩
  obtain ⟨E, _, ha, hl, hE⟩ := exists_superRepresentations_equivalence k S
  let E' : (superRepresentations k S).FullSubcategory ≌ FDRep.Super k S.carrier S.parity := E
  let _ : E'.functor.Braided := { toMonoidal := ‹_›, braided := hE }
  have : E'.functor.Additive := ha
  have : E'.functor.Linear k := hl
  let _ : E'.symm.functor.Braided := inverseBraided E'
  have : E'.symm.functor.Linear k := E'.inverseLinear k
  constructor
  · rintro ⟨θ, e, _, hel, he⟩
    let e' : EndMonoidal MB.tensorUnit.unit ≌ FDRep.Super k S.carrier S.parity := e
    let _ : e'.functor.Monoidal := ‹e.functor.Monoidal›
    have : e'.functor.Linear k := hel
    exact ⟨θ, exists_trans_exchange k e' E'.symm _ he⟩
  · rintro ⟨θ, e, _, hel, he⟩
    exact ⟨θ, exists_trans_exchange k e E' _ he⟩

end HigherFusion
