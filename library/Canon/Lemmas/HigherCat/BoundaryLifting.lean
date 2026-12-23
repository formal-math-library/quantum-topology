import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.Filtered.Eventual
import Canon.Lemmas.TangleGeneral.Fibration.Deformation
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# Lifting against the boundaries of the interval and of the square

A Kan fibration lifts against the boundary of the interval exactly when any two points of a fibre
are in one component, and against the boundary of the square when moreover two paths of a fibre
with common ends are homotopic.  Lifting against a given monomorphism composes, is stable under
base change, and cancels trivial fibrations; the two boundaries cancel in triangles.

## Main results

* `HigherCat.hasLiftingProperty_of_comp_rlp`: the second factor of a composite, the first trivial.
* `HigherCat.hasLiftingProperty_of_comp_of_rlp`: the first factor, the second trivial.
* `HigherCat.hasLiftingProperty_boundary_one_of_comp`: cancellation in a triangle.
* `HigherCat.subsingleton_π₀_fibre_of_boundary_one`: connected fibres.
-/

universe u

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat

noncomputable section

namespace HigherCat

variable {A L X Y Z X' Y' : SSet.{u}} {i : A ⟶ L}

/-- A map after a trivial fibration lifts when the composite does. -/
theorem hasLiftingProperty_of_comp_rlp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f) [HasLiftingProperty i (f ≫ g)] :
    HasLiftingProperty i g := by
  refine ⟨fun {u v} sq => ?_⟩
  have := hf (SSet.Subcomplex.isInitialBot.to A : ((⊥ : A.Subcomplex) : SSet.{u}) ⟶ A)
    ((NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun z => z.2.elim)
  have sq₁ : CommSq (SSet.Subcomplex.isInitialBot.to X)
      (SSet.Subcomplex.isInitialBot.to A : ((⊥ : A.Subcomplex) : SSet.{u}) ⟶ A) f u :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have sq₂ : CommSq sq₁.lift i (f ≫ g) v := ⟨by rw [reassoc_of% sq₁.fac_right, sq.w]⟩
  exact ⟨⟨⟨sq₂.lift ≫ f, by rw [reassoc_of% sq₂.fac_left, sq₁.fac_right],
    by rw [Category.assoc, sq₂.fac_right]⟩⟩⟩

/-- A fibration before a trivial fibration lifts when the composite does. -/
theorem hasLiftingProperty_of_comp_of_rlp [Mono i] {f : X ⟶ Y} [Fibration f] {g : Y ⟶ Z}
    (hg : (MorphismProperty.monomorphisms SSet.{u}).rlp g) [HasLiftingProperty i (f ≫ g)] :
    HasLiftingProperty i f := by
  refine ⟨fun {u v} sq => ?_⟩
  have sq₁ : CommSq u i (f ≫ g) (v ≫ g) := ⟨by rw [reassoc_of% sq.w]⟩
  obtain ⟨G, hG₀, hG₁, -, hGi⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms hg i (sq₁.lift ≫ f) v
    (by rw [reassoc_of% sq₁.fac_left, sq.w]) (by rw [Category.assoc, sq₁.fac_right])
  obtain ⟨H, hHi, hH₀, hH⟩ : ∃ H : L ⊗ Δ[1] ⟶ X, (i ▷ Δ[1]) ≫ H = fst _ _ ≫ u ∧
      SSet.ι₀ ≫ H = sq₁.lift ∧ H ≫ f = G := by
    obtain ⟨H, h₁, h₂, h₃⟩ := (leftFibrations_of_fibration f).exists_homotopy_lift i G
      (fst _ _ ≫ u) sq₁.lift (by
        rw [hGi, Category.assoc, reassoc_of% sq₁.fac_left]) hG₀.symm
      (by rw [SSet.ι₀_fst_assoc, sq₁.fac_left])
    exact ⟨H, h₂, h₃, h₁⟩
  refine ⟨⟨⟨SSet.ι₁ ≫ H, ?_, by rw [Category.assoc, hH, hG₁]⟩⟩⟩
  rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hHi, SSet.ι₁_fst_assoc]

/-- Two maps out of the square's boundary agree if they agree on both pairs of sides. -/
theorem boundarySquare_hom_ext
    {a b : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd ∂Δ[1] : SSet.{u}) ⟶ X}
    (h₁ : SSet.Subcomplex.unionProd.ι₁ _ _ ≫ a = SSet.Subcomplex.unionProd.ι₁ _ _ ≫ b)
    (h₂ : SSet.Subcomplex.unionProd.ι₂ _ _ ≫ a = SSet.Subcomplex.unionProd.ι₂ _ _ ≫ b) : a = b :=
  (SSet.Subcomplex.unionProd.isPushout _ _).hom_ext h₁ h₂

/-- **Cancellation in a triangle:** a fibration lifts against the boundary of the interval if
the composite does and the second map lifts against the boundary of the square. -/
theorem hasLiftingProperty_boundary_one_of_comp {f : X ⟶ Y} [Fibration f] {g : Y ⟶ Z}
    [HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (f ≫ g)]
    [HasLiftingProperty
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd ∂Δ[1]).ι g] :
    HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι f := by
  refine ⟨fun {u v} sq => ?_⟩
  let i : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := ∂Δ[1].ι
  have sq₁ : CommSq u i (f ≫ g) (v ≫ g) := ⟨by rw [reassoc_of% sq.w]⟩
  let w := sq₁.lift ≫ f
  let p : Δ[1] ⊗ (∂Δ[1] : SSet.{u}) ⟶ Y :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      Eventual.endsDesc (Z := Δ[0]) (fst _ _ ≫ w) (fst _ _ ≫ v)
  have hend : ∀ ε, Eventual.endIncl Δ[1] ε ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        Eventual.endIncl Δ[1] ε ▷ Δ[0] := fun ε ↦ rfl
  have hp₀ : Eventual.endIncl Δ[1] 0 ≫ p = w := by
    rw [← Category.assoc, hend, Category.assoc, Eventual.endIncl_zero_endsDesc, lift_fst_assoc,
      Category.id_comp]
  have hp₁ : Eventual.endIncl Δ[1] 1 ≫ p = v := by
    rw [← Category.assoc, hend, Category.assoc, Eventual.endIncl_one_endsDesc, lift_fst_assoc,
      Category.id_comp]
  have hiw : i ≫ w = i ≫ v := by rw [reassoc_of% sq₁.fac_left, sq.w]
  have hp : (i ▷ _) ≫ p = ((∂Δ[1] : SSet.{u}) ◁ i) ≫ fst _ _ ≫ i ≫ v := by
    apply Eventual.ends_hom_ext'
    intro ε
    fin_cases ε
    · refine (congrArg (i ≫ ·) hp₀).trans ?_
      rw [hiw]
      rfl
    · exact congrArg (i ≫ ·) hp₁
  let top := (SSet.Subcomplex.unionProd.isPushout _ _).desc p (fst _ _ ≫ i ≫ v) hp
  have sq₂ : CommSq top
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd ∂Δ[1]).ι g (fst _ _ ≫ v ≫ g) := ⟨by
    refine boundarySquare_hom_ext ?_ ?_
    · rw [IsPushout.inl_desc_assoc, SSet.Subcomplex.unionProd.ι₁_ι_assoc]
      apply Eventual.ends_hom_ext'
      intro ε
      fin_cases ε
      · exact (congrArg (· ≫ g) hp₀).trans ((Category.assoc _ _ _).trans sq₁.fac_right)
      · exact congrArg (· ≫ g) hp₁
    · rw [IsPushout.inr_desc_assoc, SSet.Subcomplex.unionProd.ι₂_ι_assoc,
        whiskerRight_fst_assoc, Category.assoc, Category.assoc]⟩
  have hG₁ : (i ▷ Δ[1]) ≫ sq₂.lift = fst _ _ ≫ i ≫ v := by
    rw [← SSet.Subcomplex.unionProd.ι₂_ι, Category.assoc, sq₂.fac_left, IsPushout.inr_desc]
  have hG₂ : (Δ[1] ◁ i) ≫ sq₂.lift = p := by
    rw [← SSet.Subcomplex.unionProd.ι₁_ι, Category.assoc, sq₂.fac_left, IsPushout.inl_desc]
  obtain ⟨H, hH, hHi, hH₀⟩ := (leftFibrations_of_fibration f).exists_homotopy_lift i sq₂.lift
    (fst _ _ ≫ u) sq₁.lift
    (by rw [hG₁, Category.assoc, sq.w])
    (by
      rw [← (Eventual.endIncl_whiskerLeft Δ[1]).1, Category.assoc, hG₂, hp₀])
    (by rw [SSet.ι₀_fst_assoc, sq₁.fac_left])
  refine ⟨⟨⟨SSet.ι₁ ≫ H, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hHi, SSet.ι₁_fst_assoc]
  · rw [Category.assoc, hH, ← (Eventual.endIncl_whiskerLeft Δ[1]).2, Category.assoc, hG₂, hp₁]

/-- **Lifting against the boundary of the interval connects the fibres.** -/
theorem subsingleton_π₀_fibre_of_boundary_one {f : X ⟶ Y}
    [HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι f] (y : Δ[0] ⟶ Y) :
    Subsingleton (SSet.π₀ (pullback f y)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  have hu : boundaryOneDesc a b ≫ pullback.snd f y =
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[1] :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have sq : CommSq (boundaryOneDesc a b ≫ pullback.fst f y)
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι f
      (SSet.stdSimplex.isTerminalObj₀.from _ ≫ y) := ⟨by
    rw [Category.assoc, pullback.condition, reassoc_of% hu]⟩
  let l : Δ[1] ⟶ pullback f y :=
    pullback.lift sq.lift (SSet.stdSimplex.isTerminalObj₀.from _) sq.fac_right
  have hl : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ l = boundaryOneDesc a b :=
    pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, sq.fac_left])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₀ : SSet.boundary.ι (1 : Fin 2) ≫ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ l =
      SSet.const a := by
    rw [hl, boundary_ι_one_comp_boundaryOneDesc]
  have h₁ : SSet.boundary.ι (0 : Fin 2) ≫ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ l =
      SSet.const b := by
    rw [hl, boundary_ι_zero_comp_boundaryOneDesc]
  rw [SSet.boundary.ι_ι_assoc] at h₀ h₁
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv l) ?_ ?_)
  · rw [← SSet.yonedaEquiv_const a, ← h₀, SSet.stdSimplex.yonedaEquiv_δ_comp]
  · rw [← SSet.yonedaEquiv_const b, ← h₁, SSet.stdSimplex.yonedaEquiv_δ_comp]

end HigherCat

end
