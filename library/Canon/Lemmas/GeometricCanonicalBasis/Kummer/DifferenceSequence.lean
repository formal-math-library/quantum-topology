import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.DifferenceEquation
import Canon.Lemmas.GeometricCanonicalBasis.ShortExactCriterion

/-!
# The difference sequence of a torsor under the `ℓ`-adic integers

Let `f : Y ⟶ X` be a morphism of schemes and `g` an endomorphism of `Y` over `X`. Suppose that `Y`
is locally the product of `X` with the `ℓ`-adic integers, such that `g` adds `1`. Then the constant
sheaf on `X` is the kernel of the difference of `g` and the identity on the direct image of the
constant sheaf on `Y`, and the difference is surjective.

## Main results

* `differenceMap`: the difference of `g` and the identity.
* `shortExact_differenceMap`: the exact sequence.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry StatementNotions

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {f : Y ⟶ X} {g : Y ⟶ Y} (hg : g ≫ f = f)

set_option backward.isDefEq.respectTransparency false in
/-- An endomorphism of a scheme over `X` acts on the base changes. -/
noncomputable def proEtBaseChangeEnd (U : X.ProEt) :
    ((proEtBaseChange f).obj U).left ⟶ ((proEtBaseChange f).obj U).left :=
  pullback.lift (pullback.fst U.hom f) (pullback.snd U.hom f ≫ g)
    (by rw [Category.assoc, hg, pullback.condition])

set_option backward.isDefEq.respectTransparency false in
/-- The action on the base changes is compatible with the projections. -/
theorem proEtBaseChangeEnd_fst (U : X.ProEt) :
    proEtBaseChangeEnd hg U ≫ proEtBaseChangeFst f U = proEtBaseChangeFst f U :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The action on the base changes is compatible with morphisms of weakly étale schemes. -/
theorem proEtBaseChangeEnd_naturality {U V : X.ProEt} (i : U ⟶ V) :
    ((proEtBaseChange f).map i).left ≫ proEtBaseChangeEnd hg V =
      proEtBaseChangeEnd hg U ≫ ((proEtBaseChange f).map i).left := by
  have h₁ (U V : X.ProEt) (i : U ⟶ V) : ((proEtBaseChange f).map i).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ i.left := pullback.lift_fst _ _ _
  have h₂ (U V : X.ProEt) (i : U ⟶ V) : ((proEtBaseChange f).map i).left ≫ pullback.snd V.hom f =
      pullback.snd U.hom f := pullback.lift_snd _ _ _
  unfold proEtBaseChangeEnd
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, h₁, pullback.lift_fst_assoc]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, h₂, pullback.lift_snd, reassoc_of% h₂]

variable (ℓ) in
/-- The endomorphism `s ↦ s ∘ g - s` of the direct image of the constant sheaf along `f`, where `g`
is an endomorphism over `X`. -/
noncomputable def differenceMap : (AdicSheaf.pushforward ℓ f).obj (SheafOfModules.unit _) ⟶
    (AdicSheaf.pushforward ℓ f).obj (SheafOfModules.unit _) where
  val := PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        ((adicFunctionsComp ℓ (proEtBaseChangeEnd hg U.unop).base.hom).toAddMonoidHom -
          AddMonoidHom.id _)
      naturality := fun U V i ↦ by
        ext s
        refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
        have h := congrArg (fun h ↦ h.base.hom x) (proEtBaseChangeEnd_naturality hg i.unop)
        exact congrArg (fun y ↦ s.down.1 y - s.down.1 (((proEtBaseChange f).map i.unop).left x))
          h.symm }
    fun U r m ↦ by
      refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
      have h := congrArg (fun h ↦ h.base.hom x) (proEtBaseChangeEnd_fst hg U.unop)
      refine Eq.trans ?_ (mul_sub (r.down.1 (proEtBaseChangeFst f U.unop x)) (m.down.1 _)
        (m.down.1 x)).symm
      exact congrArg (fun y ↦ r.down.1 y * _ - _) h

variable (ℓ) in
/-- The difference is zero on the constant sheaf on `X`. -/
theorem unitToPushforwardObjUnit_differenceMap :
    SheafOfModules.unitToPushforwardObjUnit (coefficientMap ℓ f) ≫ differenceMap ℓ hg = 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))))
  have h := congrArg (fun h ↦ h.base.hom x) (proEtBaseChangeEnd_fst hg U.unop)
  exact sub_eq_zero.2 (congrArg (fun y ↦ s.down.1 y) h)

/-- **The difference sequence** of a morphism that is locally the projection from a product with the
`ℓ`-adic integers. -/
theorem shortExact_differenceMap (h : ∀ U : X.ProEt, IsAffine U.left →
      HasEtaleSections Γ(U.left, ⊤) → ∃ e : U.left × ℤ_[ℓ] ≃ₜ ((proEtBaseChange f).obj U).left,
        (∀ x z, proEtBaseChangeFst f U (e (x, z)) = x) ∧
          ∀ x z, proEtBaseChangeEnd hg U (e (x, z)) = e (x, z + 1)) :
    (ShortComplex.mk _ _ (unitToPushforwardObjUnit_differenceMap ℓ hg)).ShortExact := by
  refine shortExact_of_forall_hasEtaleSections (fun U hU hU' ↦ ?_) (fun U hU hU' ↦ ?_)
    fun U hU hU' ↦ ?_ <;> obtain ⟨e, h₁, h₂⟩ := h U hU hU'
  · refine (injective_iff_map_eq_zero _).2 fun s hs ↦
      ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
    have h₃ := congrArg (fun s : ULift (adicFunctions ℓ ((proEtBaseChange f).obj U).left) ↦
      s.down.1 (e (x, 0))) hs
    exact (congrArg s.down.1 (h₁ x 0)).symm.trans h₃
  · refine fun (s : ULift (adicFunctions ℓ ((proEtBaseChange f).obj U).left)) ↦ ⟨fun hs ↦ ?_, ?_⟩
    · let s₀ : ULift.{u + 1} (adicFunctions ℓ U.left) :=
        adicFunctionsComp ℓ ⟨fun x ↦ e (x, 0), by fun_prop⟩ s
      refine ⟨s₀, ULift.down_injective (Subtype.ext (ContinuousMap.ext fun y ↦ ?_))⟩
      obtain ⟨⟨x, z⟩, rfl⟩ := e.surjective y
      have h₃ (x) (z) : s.down.1 (e (x, z + 1)) = s.down.1 (e (x, z)) := by
        have := congrArg (fun s : ULift (adicFunctions ℓ ((proEtBaseChange f).obj U).left) ↦
          s.down.1 (e (x, z))) hs
        rw [← h₂]
        exact sub_eq_zero.1 this
      refine (congrArg s₀.down.1 (h₁ x z)).trans ?_
      exact (eq_of_forall_add_one (F := s.down.1.comp ⟨e, e.continuous⟩) h₃ x z).symm
    · rintro ⟨s, rfl⟩
      exact congrArg (fun φ : SheafOfModules.unit (coefficientSheaf ℓ X) ⟶
        (AdicSheaf.pushforward ℓ f).obj (SheafOfModules.unit _) ↦ φ.val.app (op U) s)
          (unitToPushforwardObjUnit_differenceMap ℓ hg)
  · intro (s : ULift (adicFunctions ℓ ((proEtBaseChange f).obj U).left))
    obtain ⟨F, hF, h₃⟩ := exists_sub_eq (comp_mem_adicFunctions s.down.2 ⟨e, e.continuous⟩)
    refine ⟨(adicFunctionsComp ℓ ⟨e.symm, e.symm.continuous⟩ ⟨⟨F, hF⟩⟩ :
      ULift.{u + 1} (adicFunctions ℓ ((proEtBaseChange f).obj U).left)),
      ULift.down_injective (Subtype.ext (ContinuousMap.ext fun y ↦ ?_))⟩
    obtain ⟨⟨x, z⟩, rfl⟩ := e.surjective y
    refine Eq.trans ?_ (h₃ x z)
    have h₄ : e.symm (proEtBaseChangeEnd hg U (e (x, z))) = (x, z + 1) := by
      rw [h₂, e.symm_apply_apply]
    exact congrArg₂ (fun p q ↦ F p - F q) h₄ (e.symm_apply_apply _)

end ComparisonTheorems.GeometricCanonicalBasis
