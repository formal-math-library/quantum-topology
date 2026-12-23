import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Right adjoints on the values of a functor, through an adjunction

For an adjunction `F ⊣ G` a functor is a right adjoint of `F` on the values of `T` exactly when it
is naturally equivalent to `T` followed by `G`: the natural arrow and the natural equivalence are
transposes of each other, and an object over `d` is final exactly when its transpose is invertible.

## Main results

* `LanglandsStatement.isRightAdjointOn_iff`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.MapEdge

variable {K D : SSet.{u}} [Quasicategory D]

/-- Components of a composite class of homotopies are the composites of the components. -/
theorem homMk_component_comp {f g j : K ⟶ D} {a b c : K ⊗ Δ[1] ⟶ D}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = j}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = j} (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁)
    (k : K _⦋0⦌) :
    HomotopyCategory.homMk (component a a₀ a₁ k).toTruncated ≫
        HomotopyCategory.homMk (component b b₀ b₁ k).toTruncated =
      HomotopyCategory.homMk (component c c₀ c₁ k).toTruncated :=
  let ⟨_, h₂, h₀, h₁⟩ := (cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  let ⟨s⟩ := nonempty_compStruct_component h₂ h₀ h₁ k
  HomotopyCategory.homMk_comp_homMk s.toTruncated

end InfinityCat.MapEdge

namespace LanglandsStatement

open InfinityCat.MapEdge (cls component homMk_component_comp)

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **A right adjoint on the values of `T` is `T` followed by the right adjoint.** -/
theorem isRightAdjointOn_iff (adj : InfinityCat.Adjunction F G) {X : SSet.{u}} (T : X ⟶ D.obj)
    (R : X ⟶ C.obj) :
    IsRightAdjointOn F.hom T R ↔ AreNaturallyEquivalent R (T ≫ G.hom) := by
  have key : ∀ {a : X ⊗ Δ[1] ⟶ D.obj} {b : X ⊗ Δ[1] ⟶ C.obj} (a₀ : ι₀ ≫ a = R ≫ F.hom)
      (a₁ : ι₁ ≫ a = T) (b₀ : ι₀ ≫ b = R) (b₁ : ι₁ ≫ b = T ≫ G.hom),
      cls (b ≫ F.hom) (by rw [← Category.assoc, b₀] : ι₀ ≫ b ≫ F.hom = R ≫ F.hom)
          (by rw [← Category.assoc, b₁] : ι₁ ≫ b ≫ F.hom = (T ≫ G.hom) ≫ F.hom) ≫
        cls ((T ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit T) (adj.ι₁_whisker_counit T) =
        cls a a₀ a₁ → ∀ x : X _⦋0⦌, adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk (R.app _ x))
          (HomotopyCategory.mk (T.app _ x)) (HomotopyCategory.homMk (component a a₀ a₁ x).toTruncated) =
          HomotopyCategory.homMk (component b b₀ b₁ x).toTruncated := by
    intro a b a₀ a₁ b₀ b₁ h x
    refine adj.homEquiv_eq_homMk (component b b₀ b₁ x) (Eq.trans ?_ (homMk_component_comp h x))
    refine congrArg₂ (fun e e' => HomotopyCategory.homMk e ≫ HomotopyCategory.homMk e')
      (Truncated.Edge.ext ?_) (Truncated.Edge.ext ?_)
    · exact (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ b) F.hom).symm
    · change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
      rw [lift_whiskerRight_assoc, const_comp]
      rfl
  refine ⟨fun ⟨ε, ε₀, ε₁, hε⟩ => ?_, fun ⟨b, b₀, b₁, hb⟩ => ?_⟩
  · obtain ⟨b, b₀, b₁, hb⟩ := MapEdge.exists_cls_eq
      (cls ((R ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit R) (adj.ι₁_whisker_unit R) ≫
        cls (f := (R ≫ F.hom) ≫ G.hom) (g := T ≫ G.hom) (ε ≫ G.hom)
          (by rw [← Category.assoc, ε₀]) (by rw [← Category.assoc, ε₁]))
    refine ⟨b, b₀, b₁, (MapEdge.isInvertibleTransformation_iff b b₀ b₁).2 fun x => ?_⟩
    obtain ⟨v, hv, hbase, hhom⟩ := hε x
    have := quasicategory_overObjects F.hom (T.app _ x)
    have hfin := (isStronglyFinal_iff_isHomTerminal v).2 hv
    let e : Edge (F.hom.app _ (R.app _ x)) (T.app _ x) := component ε ε₀ ε₁ x
    have hv' : v = SSet.yonedaEquiv (overObjects.pointOfEdge e) := by
      refine overObjects.eq_yonedaEquiv_pointOfEdge e hbase ?_
      rw [hhom, lift_whiskerRight_assoc, const_comp]
      refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
      exact congrArg (fun w => lift (SSet.const w) (𝟙 Δ[1]) ≫ ε)
        (InitialVertex.const_app_zero x _)
    rw [hv', adj.isStronglyFinal_pointOfEdge_iff] at hfin
    exact (congrArg (fun m => IsIso m)
      (key ε₀ ε₁ b₀ b₁ (adj.cls_transpose_symm ε₀ ε₁ b₀ b₁ hb.symm) x)).mp hfin
  · obtain ⟨a, a₀, a₁, ha⟩ := MapEdge.exists_cls_eq
      (cls (b ≫ F.hom) (by rw [← Category.assoc, b₀] : ι₀ ≫ b ≫ F.hom = R ≫ F.hom)
          (by rw [← Category.assoc, b₁] : ι₁ ≫ b ≫ F.hom = (T ≫ G.hom) ≫ F.hom) ≫
        cls ((T ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit T) (adj.ι₁_whisker_counit T))
    refine ⟨a, a₀, a₁, fun x => ?_⟩
    let e : Edge (F.hom.app _ (R.app _ x)) (T.app _ x) := component a a₀ a₁ x
    refine ⟨SSet.yonedaEquiv (overObjects.pointOfEdge e), ?_, overObjects.base_app_pointOfEdge e, ?_⟩
    · have := quasicategory_overObjects F.hom (T.app _ x)
      refine (isStronglyFinal_iff_isHomTerminal _).1 ((adj.isStronglyFinal_pointOfEdge_iff e).2 ?_)
      exact (congrArg (fun m => IsIso m) (key a₀ a₁ b₀ b₁ ha.symm x)).mpr
        ((MapEdge.isInvertibleTransformation_iff b b₀ b₁).1 hb x)
    · rw [Equiv.symm_apply_apply, overObjects.homotopy_pointOfEdge]
      refine (congrArg (snd _ _ ≫ ·) (Equiv.symm_apply_apply _ _)).trans ?_
      rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
      exact congrArg (· ≫ a)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp))

end LanglandsStatement

end
