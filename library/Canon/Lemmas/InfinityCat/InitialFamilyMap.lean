import Canon.Lemmas.InfinityCat.InitialSectionMap

/-!
# Maps out of families that are pushed forward from an initial object

A family of objects that moves along coCartesian edges from an initial object of the parameters maps
to every other family with the same values there.

## Main results

* `InfinityCat.exists_map_of_isInitial`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {P : Type u} [Category.{0} P] {x₀ : P} {B : Type u} [Category.{0} B] {K V : SSet.{u}}
  {q : V ⟶ nerve B}

/-- **Maps out of a family that is coCartesian in one variable.**  A family that moves along
coCartesian edges from an initial object maps to every other one with the same values there. -/
theorem exists_map_of_isInitial (hq : InnerFibration q) (h₀ : IsInitial x₀)
    {L N : nerve P ⊗ K ⟶ V} (hLN : L ≫ q = N ≫ q)
    (h : lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 K) ≫ L =
      lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 K) ≫ N)
    (hc : ∀ x y, IsCoCartesianEdge q
      (L.app (op ⦋1⦌) ((nerve.edgeMk (h₀.to x)).edge, K.σ 0 y))) :
    ∃ G : (nerve P ⊗ K) ⊗ Δ[1] ⟶ V, ι₀ ≫ G = L ∧ ι₁ ≫ G = N ∧ G ≫ q = fst _ _ ≫ L ≫ q ∧
      IsInvertibleTransformation (lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 K) ▷ Δ[1] ≫ G) := by
  let E : (nerve P ⊗ K) ⊗ Δ[1] ⟶ nerve P ⊗ K :=
    lift (fst _ _ ▷ _ ≫ initialContraction h₀) (fst _ _ ≫ snd _ _)
  have hE₀ : ι₀ ≫ E = snd _ _ ≫ lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 K) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [E])
    rw [Category.assoc, lift_fst, ι₀_comp_assoc, ι₀_initialContraction, Category.assoc, lift_fst]
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  have hE₁ : ι₁ ≫ E = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [E])
    rw [Category.assoc, lift_fst, ι₁_comp_assoc, ι₁_initialContraction, Category.comp_id,
      Category.id_comp]
  have hcomp (x : P) (y : K _⦋0⦌) : SSet.yonedaEquiv (lift (SSet.const
      (show (nerve P ⊗ K : SSet.{u}) _⦋0⦌ from (nerveEquiv.symm x, y))) (𝟙 Δ[1]) ≫ E) =
        ((nerve.edgeMk (h₀.to x)).edge, K.σ 0 y) := by
    refine Prod.ext (Eq.trans ?_ (component_nerveHomotopy
      ({ app := h₀.to, naturality := fun _ _ _ => h₀.hom_ext _ _ } :
        (Functor.const P).obj x₀ ⟶ 𝟭 P) x)) ?_
    · rfl
    · exact InfinityCat.const_app_one y (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  obtain ⟨hσ₀, hσ₁, hσ₂, -⟩ := δ_σ_two.{u}
  obtain ⟨σ, h₂, h₁, hσ⟩ := exists_prism_factor hq (E ≫ L) (E ≫ N) (fun ⟨x, y⟩ => by
      obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (congrArg (fun z => IsCoCartesianEdge q (L.app _ z)) (hcomp x y)).mpr (hc x y))
    (by rw [reassoc_of% hE₀, reassoc_of% hE₀, h]) (_ ◁ stdSimplex.σ 1 ≫ E ≫ L ≫ q)
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, hσ₂, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.assoc])
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, hσ₁, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.assoc, hLN])
  refine ⟨_ ◁ stdSimplex.δ 0 ≫ σ, ?_, ?_, ?_, fun y => ?_⟩
  · rw [← Category.assoc, ι₀_whiskerLeft_δ]
    refine (congrArg (· ≫ σ) (ι₁_whiskerLeft_δ 2).symm).trans ?_
    rw [Category.assoc, h₂, reassoc_of% hE₁]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ]
    refine (congrArg (· ≫ σ) (ι₁_whiskerLeft_δ 1).symm).trans ?_
    rw [Category.assoc, h₁, reassoc_of% hE₁]
  · rw [Category.assoc, hσ, ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₀, whiskerLeft_const_comp]
    exact congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ L ≫ q) hE₁).trans (Category.id_comp _)))
  · let v : (nerve P ⊗ K : SSet.{u}) _⦋0⦌ := (nerveEquiv.symm x₀, y)
    have ht (i : Fin 3) : V.δ i (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ _ ◁ stdSimplex.δ i ≫ σ) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, SSet.comp_const,
        Category.comp_id, ← Category.assoc, lift_whiskerLeft, Category.id_comp]
    have hv (F : nerve P ⊗ K ⟶ V) : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ E ≫ F) =
        V.σ 0 (F.app _ v) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp, hcomp, h₀.hom_ext (h₀.to x₀) (𝟙 x₀),
        nerve.edgeMk_id]
      exact σ_naturality_apply F 0 v
    have h₃ := IsCoCartesianEdge.second_of_triangle hq
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[2]) ≫ σ))
      (by rw [ht, h₂, hv]; exact isCoCartesianEdge_σ_zero hq _)
      (by rw [ht, h₁, hv]; exact isCoCartesianEdge_σ_zero hq _)
    obtain ⟨I⟩ := h₃.invStruct_of_degenerate (s := q.app _ (L.app _ v)) (by
      rw [ht, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hσ,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₀, whiskerLeft_const_comp, lift_fst_assoc]
      refine (congrArg (fun φ => SSet.yonedaEquiv (SSet.const v ≫ φ))
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ L ≫ q) hE₁).trans (Category.id_comp _)))).trans ?_
      rw [SSet.const_comp, ← SSet.comp_const (stdSimplex.σ 0), stdSimplex.yonedaEquiv_σ_comp,
        SSet.yonedaEquiv_const]
      rfl)
    rw [ht] at I
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
