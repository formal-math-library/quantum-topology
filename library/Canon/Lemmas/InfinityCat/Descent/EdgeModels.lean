import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.Descent.SectionFamilies

/-!
# Models of fibres from families of sections

A family `ev : B ⊗ K ⟶ X` of coCartesian sections over `γ : K ⟶ S`, read along an edge of `K`, is
a cylinder with coCartesian components over the image of the edge, from the values at the source
to the values at the target (compare Lurie, *Higher algebra*, proof of Corollary 4.7.5.3).

## Main results

* `InfinityCat.exists_edgeModel`
* `InfinityCat.cylinderEdge_eq_app`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {B K S X : SSet.{u}}

/-- The edge of a cylinder at a vertex, as a value. -/
theorem cylinderEdge_eq_app (H : Δ[1] ⊗ K ⟶ X) (k : K _⦋0⦌) :
    cylinderEdge H k =
      H.app _ ((SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), K.σ 0 k) :
        (Δ[1] ⊗ K : SSet.{u}) _⦋1⦌) := by
  rw [cylinderEdge, SSet.yonedaEquiv_comp]
  exact congrArg (H.app _) (Prod.ext rfl
    (const_app_one (A := (Δ[1] : SSet.{u})) k (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))))

/-- The cylinder of a family of coCartesian sections over an edge of its parameters. -/
theorem exists_edgeModel {p : X ⟶ S} {γ : K ⟶ S} {ev : B ⊗ K ⟶ X}
    (hev : ev ≫ p = snd _ _ ≫ γ)
    (hevc : ∀ (b : B _⦋0⦌) (e : K _⦋1⦌), IsCoCartesianEdge p (ev.app _ (B.σ 0 b, e)))
    {k k' : K _⦋0⦌} (e : Edge k k') :
    ∃ M : Δ[1] ⊗ B ⟶ X, M ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (γ.app _ e.edge) ∧
      (∀ b, IsCoCartesianEdge p (cylinderEdge M b)) ∧
      endIncl 0 B ≫ M = lift (𝟙 B) (SSet.const k) ≫ ev ∧
      endIncl 1 B ≫ M = lift (𝟙 B) (SSet.const k') ≫ ev ∧
      ∀ b, cylinderEdge M b = ev.app _ (B.σ 0 b, e.edge) := by
  let swap : Δ[1] ⊗ B ⟶ B ⊗ K :=
    lift (snd _ _) (fst _ _ ≫ SSet.yonedaEquiv.symm e.edge)
  have hval : ∀ b, cylinderEdge (swap ≫ ev) b = ev.app _ (B.σ 0 b, e.edge) := fun b => by
    rw [cylinderEdge_eq_app]
    refine congrArg (fun z => ev.app _ z) (Prod.ext rfl ?_)
    refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge)
    exact (SSet.yonedaEquiv_comp (𝟙 (Δ[1] : SSet.{u})) (SSet.yonedaEquiv.symm e.edge)).symm.trans
      (by rw [Category.id_comp])
  refine ⟨swap ≫ ev, ?_, fun b => hval b ▸ hevc b e.edge, ?_, ?_, hval⟩
  · simp only [swap, Category.assoc, hev, lift_snd_assoc]
    refine congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rw [← Category.assoc]
    refine congrArg (· ≫ ev) (CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) ?_)
    simp only [swap, Category.assoc, lift_snd, lift_fst_assoc, const_comp,
      yonedaEquiv_symm_app_zero, e.src_eq]
  · rw [← Category.assoc]
    refine congrArg (· ≫ ev) (CartesianMonoidalCategory.hom_ext _ _ (by simp [swap]) ?_)
    simp only [swap, Category.assoc, lift_snd, lift_fst_assoc, const_comp,
      yonedaEquiv_symm_app_one, e.tgt_eq]

end InfinityCat
