/-
The unit law of an isomorphism between a lift and the one that an extension determines.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.ComponentIdentification
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Based
import Canon.Lemmas.TensorCat.GradedExtension.Classify.ChartTransport
import Canon.Lemmas.TensorCat.GradedExtension.ComparisonInduced
import Canon.Lemmas.TensorCat.GradedExtension.ToBimodRegular
import Canon.TensorCat.Picard.BrauerPicard

/-!
# The unit law of a realisation

Bimodule functors from the values of a monoidal functor `T` onto the components of an extension that
carry the tensorators of `T` to the tensor product carry the unit of `T` to the identification of
`C` with the trivial component, since objects of a categorical group are invertible.

* `FurtherTheory.GradedExtension.IsUnitEquivalence`: equivalences of the unit object with `C`.
* `FurtherTheory.GradedExtension.nonempty_comparison_of_exists`: comparisons from their laws.
* `FurtherTheory.GradedExtension.exists_unit_of_comparison`: the unit law.
-/

noncomputable section

namespace FurtherTheory.GradedExtension

open TensorCat TensorCat.GradedExtension CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {E : GradedExtension C G}

variable (E) in
/-- The inclusion of `C` is the identification with the trivial component, followed by the
inclusion of this. -/
theorem nonempty_unitMap_iso : Nonempty (E.unitMap ≅ E.inclBimoduleFunctor) := by
  let J : FinBimodCat.regular C ⟶ E.toBimod := E.inclBimoduleFunctor
  let i : intoTotal E.unitMap ≅ intoTotal J := Iso.refl _
  refine ⟨⟨⟨i.hom, fun c a => ?_, fun a c => ?_⟩, ⟨i.inv, fun c a => ?_, fun a c => ?_⟩,
    BimoduleFunctor.hom_ext i.hom_inv_id, BimoduleFunctor.hom_ext i.inv_hom_id⟩⟩
  · exact ((congrArg (leftLineator E.unitMap c a ≫ ·)
      (MonoidalCategory.whiskerLeft_id (C := E.total.carrier) _ _)).trans
        (Category.comp_id _)).trans ((E.leftLineator_unitMap c a).trans (Category.id_comp _).symm)
  · exact ((congrArg (rightLineator E.unitMap a c ≫ ·)
      (MonoidalCategory.id_whiskerRight (C := E.total.carrier) _ _)).trans
        (Category.comp_id _)).trans ((E.rightLineator_unitMap a c).trans (Category.id_comp _).symm)
  · exact ((congrArg (leftLineator J c a ≫ ·)
      (MonoidalCategory.whiskerLeft_id (C := E.total.carrier) _ _)).trans
        (Category.comp_id _)).trans
          ((E.leftLineator_unitMap c a).symm.trans (Category.id_comp _).symm)
  · exact ((congrArg (rightLineator J a c ≫ ·)
      (MonoidalCategory.id_whiskerRight (C := E.total.carrier) _ _)).trans
        (Category.comp_id _)).trans
          ((E.rightLineator_unitMap a c).symm.trans (Category.id_comp _).symm)

/-- Isomorphisms of the values of a composite with the tensor products, natural and compatible with
the balancing and the outer actions, form a comparison. -/
theorem nonempty_comparison_of_exists {M N Q : FinBimodCat k C C} {c : FinBimodCat.Composite M N Q}
    {a : M ⟶ E.toBimod} {b : N ⟶ E.toBimod} {K : Q ⟶ E.toBimod}
    (h : letI : MonoidalCategory E.toBimod.carrier := E.total.monoidal
      ∃ e : ∀ (m : M.carrier) (n : N.carrier),
          K.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅ a.toFunctor.obj m ⊗ b.toFunctor.obj n,
        (∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (f' : n ⟶ n'),
          K.toFunctor.map ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map f') ≫
              (e m' n').hom =
            (e m n).hom ≫ (a.toFunctor.map f ⊗ₘ b.toFunctor.map f')) ∧
        (∀ (m : M.carrier) (β : C.carrier) (n : N.carrier),
          K.toFunctor.map (c.functor.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom ≫
              a.toFunctor.obj m ◁ δₗ b.toFunctor β n =
            (e (m ⊙ᵣ β) n).hom ≫ δᵣ a.toFunctor m β ▷ b.toFunctor.obj n ≫
              (α_ (a.toFunctor.obj m) (E.incl.obj β : E.toBimod.carrier)
                (b.toFunctor.obj n)).hom) ∧
        (∀ (d : C.carrier) (m : M.carrier) (n : N.carrier),
          K.toFunctor.map (δₗ (c.functor.functor.flip.obj n) d m) ≫
              δₗ K.toFunctor d ((c.functor.functor.obj m).obj n) ≫
                (E.incl.obj d : E.toBimod.carrier) ◁ (e m n).hom =
            (e (d ⊙ₗ m) n).hom ≫ δₗ a.toFunctor d m ▷ b.toFunctor.obj n ≫
              (α_ (E.incl.obj d : E.toBimod.carrier) (a.toFunctor.obj m)
                (b.toFunctor.obj n)).hom) ∧
        ∀ (m : M.carrier) (n : N.carrier) (d : C.carrier),
          K.toFunctor.map (δᵣ (c.functor.functor.obj m) n d) ≫
              δᵣ K.toFunctor ((c.functor.functor.obj m).obj n) d ≫
                (e m n).hom ▷ (E.incl.obj d : E.toBimod.carrier) =
            (e m (n ⊙ᵣ d)).hom ≫ a.toFunctor.obj m ◁ δᵣ b.toFunctor n d ≫
              (α_ (a.toFunctor.obj m) (b.toFunctor.obj n)
                (E.incl.obj d : E.toBimod.carrier)).inv) :
    Nonempty (Comparison c a b K) := by
  obtain ⟨e, hn, hb, hl, hr⟩ := h
  exact ⟨{
    iso := e
    naturality_left := fun {u u'} f v => by
      have h := hn f (𝟙 v)
      simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact h.trans (congrArg _ (MonoidalCategory.tensorHom_id (C := E.total.carrier) _ _))
    naturality_right := fun u {v v'} f => by
      have h := hn (𝟙 u) f
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h.trans (congrArg _ (MonoidalCategory.id_tensorHom (C := E.total.carrier) _ _))
    balancing := hb
    left := hl
    right := hr }⟩

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]

/-- The functor `U` is an equivalence of the unit object of the presentation `S` with `C` that
carries the unitor to the multiplication. -/
def IsUnitEquivalence (S : BrauerPicardPresentation k C P)
    (U : (brauerPicardClass k C).toBimod (S.obj (𝟙_ P)) ⟶ FinBimodCat.regular C) : Prop :=
  U.toFunctor.IsEquivalence ∧
    (S.tensor (𝟙_ P) (𝟙_ P)).IsInduced
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) U U (S.map (λ_ (𝟙_ P)).hom ≫ U)

variable {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- The values at equal elements of a family of bimodule functors on the values of a lift. -/
theorem nonempty_map_eqToHom_comp
    (a : ∀ g : G, (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩)) ⟶ E.toBimod) {g h : G}
    (p : g = h) :
    Nonempty (S.map (eqToHom (congrArg (fun j => T.obj ⟨j⟩) p)) ≫ a h ≅ a g) := by
  subst p
  obtain ⟨i⟩ := S.map_id (T.obj ⟨g⟩)
  exact ⟨Bicategory.whiskerRightIso i _ ≪≫ Bicategory.leftUnitor _⟩

/-- The unit law, for bimodule functors compared with the tensorator at the identity. -/
theorem exists_unit_of_comparison
    (a : ∀ g : G, (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩)) ⟶ E.toBimod)
    (hf : (a 1).toFunctor.Full) (hf' : (a 1).toFunctor.Faithful)
    (he : ∀ x, E.grading.component 1 x ↔ (a 1).toFunctor.essImage x)
    (hκ : Nonempty (Comparison (S.tensor (T.obj ⟨1⟩) (T.obj ⟨1⟩)) (a 1) (a 1)
      (S.map (Functor.Monoidal.μIso T.toFunctor ⟨1⟩ ⟨1⟩).hom ≫ a (1 * 1)))) :
    ∃ U, IsUnitEquivalence S U ∧
      Nonempty
        (S.map (Functor.Monoidal.εIso T.toFunctor).hom ≫ a 1 ≅ U ≫ E.inclBimoduleFunctor) := by
  let ε : 𝟙_ P ⟶ T.obj ⟨1⟩ := (Functor.Monoidal.εIso T.toFunctor).hom
  let μ : T.obj ⟨1⟩ ⊗ T.obj ⟨1⟩ ⟶ T.obj ⟨1 * 1⟩ := (Functor.Monoidal.μIso T.toFunctor ⟨1⟩ ⟨1⟩).hom
  have := (S.map_isEquiv ε).2
  have : (intoTotal (S.map ε ≫ a 1)).Full :=
    inferInstanceAs ((S.map ε).toFunctor ⋙ (a 1).toFunctor).Full
  have : (intoTotal (S.map ε ≫ a 1)).Faithful :=
    inferInstanceAs ((S.map ε).toFunctor ⋙ (a 1).toFunctor).Faithful
  obtain ⟨H, hH, ⟨ψ⟩⟩ := exists_equiv_comp_iso (g := 1) (S.map ε ≫ a 1) E.unitMap
    (fun x => (he x).trans ⟨fun ⟨u, ⟨i⟩⟩ => ⟨(S.map ε).toFunctor.objPreimage u,
      ⟨(a 1).toFunctor.mapIso ((S.map ε).toFunctor.objObjPreimageIso u) ≪≫ i⟩⟩,
        fun ⟨u, ⟨i⟩⟩ => ⟨_, ⟨i⟩⟩⟩)
    (componentFunctor_essImage E.ιBimod E.ι_isEquivalence)
  refine ⟨H, ⟨hH, ?_⟩,
    ⟨ψ ≪≫ Bicategory.whiskerLeftIso H (nonempty_unitMap_iso E).some⟩⟩
  obtain ⟨κ⟩ := hκ
  obtain ⟨j, hj⟩ := S.map_tensor ε ε
  have key : Nonempty (S.map (ε ⊗ₘ ε) ≫ S.map μ ≫ a (1 * 1) ≅
      S.map (λ_ (𝟙_ P)).hom ≫ S.map ε ≫ a 1) := by
    let r : T.obj ⟨1 * 1⟩ ⟶ T.obj ⟨1⟩ := eqToHom (congrArg (fun j => T.obj ⟨j⟩) (mul_one (1 : G)))
    have hr : r = T.map (λ_ (⟨1⟩ : Discrete G)).hom :=
      (eqToHom_map T.toFunctor (congrArg Discrete.mk (mul_one (1 : G)))).symm
    have h : (ε ⊗ₘ ε) ≫ μ ≫ r = (λ_ (𝟙_ P)).hom ≫ ε := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc, hr, ← leftUnitor_naturality]
      exact congrArg (_ ≫ ·) (Functor.LaxMonoidal.left_unitality T.toFunctor ⟨1⟩).symm
    obtain ⟨i⟩ := nonempty_map_eqToHom_comp a (mul_one (1 : G))
    obtain ⟨i₁⟩ := S.map_comp μ r
    obtain ⟨i₂⟩ := S.map_comp (ε ⊗ₘ ε) (μ ≫ r)
    obtain ⟨i₃⟩ := S.map_comp (λ_ (𝟙_ P)).hom ε
    exact ⟨Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ i.symm ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso i₁.symm _) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso
          (i₂.symm ≪≫ eqToIso (congrArg S.map h) ≪≫ i₃) _ ≪≫ Bicategory.associator _ _ _⟩
  let κ₀ := (κ.precomp hj).transport ψ ψ (key.some ≪≫ Bicategory.whiskerLeftIso _ ψ ≪≫
    (Bicategory.associator _ _ _).symm)
  exact ⟨fun u v => (intoTotal E.unitMap).preimageIso
      (κ₀.iso u v ≪≫ (E.unitComparison.iso _ _).symm),
    Comparison.isInducedIso_of_comparison E.unitComparison κ₀ fun u v => by
      rw [Functor.preimageIso_hom, Functor.map_preimage]
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (E.unitComparison.iso _ _).inv_hom_id).trans (Category.comp_id _))⟩

end FurtherTheory.GradedExtension

end
