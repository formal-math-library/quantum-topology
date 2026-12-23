import Canon.Lemmas.FoundationalLemmas.SiftedComplete.CofinalRestriction
import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.OperadicColimitPrism
import Canon.Lemmas.InfinityCat.SplitAugmented
import Canon.Lemmas.FurtherNotions.GluedExcision.Comparison

/-!
# Split operadic colimits

A cocone on a diagram with a terminal index is an operadic colimit diagram exactly when its edge at
this index is coCartesian, and operadic colimits may be computed on a cofinal index.  So a split
augmented simplicial object in the total space of a symmetric monoidal infinity-category whose
augmentation lies over `⟨1⟩` is an operadic colimit diagram.

## Main results

* `InfinityCat.isOperadicColimit_iff_of_isTerminal`
* `InfinityCat.isOperadicColimit_whiskerRight_iff`
* `InfinityCat.isOperadicColimit_splitAugmented`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section

variable {J : Type u} [Category.{0} J] {t : J} (ht : IsTerminal t)

include ht in
/-- The edge at a terminal index of the cocone of the maps to it is degenerate. -/
theorem component_nerveHomotopy_isTerminal {X : SSet.{u}} (α : 𝟭 J ⟶ (Functor.const J).obj t)
    (D : nerve J ⟶ X) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm t)) (𝟙 _) ≫ nerveHomotopy α ≫ D) =
      X.σ 0 (D.app (op ⦋0⦌) (nerveEquiv.symm t)) := by
  refine (component_comp (nerveHomotopy α) D _).trans ?_
  refine (congrArg (D.app _) ((component_nerveHomotopy α t).trans ?_)).trans
    (σ_naturality_apply D 0 _)
  exact ComposableArrows.ext₁ rfl rfl (ht.hom_ext _ _)

include ht in
/-- A cocone on a diagram with a terminal index is a colimit cocone exactly when its edge at this
index is invertible. -/
theorem isColimitCocone_iff_of_isTerminal {X : SSet.{u}} [SSet.Quasicategory X]
    {h : nerve J ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone h x ↔ X.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm t)) (𝟙 _) ≫ h)) := by
  let α : 𝟭 J ⟶ (Functor.const J).obj t :=
    { app := fun _ => ht.from _
      naturality := fun _ _ _ => ht.hom_ext _ _ }
  have hc := isColimitCocone_nerveHomotopy_of_isTerminal ht α (ι₀ ≫ h)
  have h₀ : ι₀ ≫ h = ι₀ ≫ nerveHomotopy α ≫ ι₀ ≫ h :=
    (Category.id_comp _).symm.trans (ι₀_nerveHomotopy_assoc α (ι₀ ≫ h)).symm
  obtain ⟨u, hu⟩ := FurtherNotions.GluedExcision.exists_isFollowedBy hc h₀ hx
  refine (FurtherNotions.GluedExcision.isColimitCocone_iff_isInvertibleEdge hc h₀ hx hu).trans ?_
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := hu
  let k : (nerve J) _⦋0⦌ := nerveEquiv.symm t
  have face : ∀ (i : Fin 3) {f : nerve J ⊗ Δ[1] ⟶ X}, nerve J ◁ stdSimplex.δ i ≫ σ = f →
      X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ f) := fun i _ hf =>
    (component_whiskerLeft_δ σ k i).symm.trans
      (congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ φ)) hf)
  refine (isInvertibleEdge_iff_edge u).trans (Iff.trans (iff_of_eq (congrArg X.IsInvertibleEdge
    ?_)) ((isInvertibleEdge_δ_zero_iff (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ σ))
      ((congrArg X.IsInvertibleEdge (face 2 hσ₂)).mpr ?_)).trans
        (iff_of_eq (congrArg X.IsInvertibleEdge (face 1 hσ₁)))))
  · exact ((face 0 hσ₀).trans ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (lift_snd _ _)).trans (Category.id_comp _)))).trans
        (Equiv.apply_symm_apply _ _))).symm
  · exact (congrArg X.IsInvertibleEdge (component_nerveHomotopy_isTerminal ht α (ι₀ ≫ h))).mpr
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id ((ι₀ ≫ h).app _ k)))

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]

include ht in
/-- **Operadic colimits with a terminal index.**  A cocone from a diagram with a terminal index to
an object over `⟨1⟩` is an operadic colimit diagram exactly when its edge at this index is
coCartesian. -/
theorem isOperadicColimit_iff_of_isTerminal (F : nerve J ⊗ Δ[1] ⟶ C)
    {y : (underlying q : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ F = SSet.const y.1) :
    IsOperadicColimit (ι₀ ≫ F) F y ↔ IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm t)) (𝟙 _) ≫ F)) := by
  have hq : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨σ, h, rfl, hσ, hσ₀, hh⟩ := exists_coCartesian_prism F hy
  let k : (nerve J) _⦋0⦌ := nerveEquiv.symm t
  rw [component_whiskerLeft_δ σ k 1]
  have h₂ := (congrArg (IsCoCartesianEdge q) (component_lift_δ σ k 2)).mp (hσ k)
  have h₀ : (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ h)).1 =
      C.δ 0 (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ σ)) :=
    ((SSet.yonedaEquiv_comp _ (underlying q).ι).symm.trans (congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hσ₀.symm)))).trans
        (component_whiskerLeft_δ σ k 0)
  refine (isOperadicColimit_prism_iff hσ hσ₀ y).trans ⟨fun hc => ?_, fun hF => ?_⟩
  · obtain ⟨I⟩ := (isColimitCocone_iff_of_isTerminal ht hh).1 hc.1
    exact IsCoCartesianEdge.comp_triangle (D := FinPtd.{u}) hq.1 _ h₂
      ((congrArg (IsCoCartesianEdge q) h₀).mp
        (isCoCartesianEdge_of_invStruct q ⟨(I.map (underlying q).ι).ofEq rfl⟩))
  · obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (p := q)
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ h)))
      ((congrArg (IsCoCartesianEdge q) h₀).mpr (IsCoCartesianEdge.second_of_triangle hq.1 _ h₂ hF))
    refine ⟨(isColimitCocone_iff_of_isTerminal ht hh).2 ⟨I⟩, fun V T _ =>
      (isColimitCocone_iff_of_isTerminal ht ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ T) hh).trans (SSet.const_comp _ _)))).2 ?_⟩
    exact (congrArg (underlying q : SSet.{u}).IsInvertibleEdge (component_comp h T k)).mpr
      ⟨(I.map T).ofEq rfl⟩

end

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]

/-- **Cofinal indices.**  A cocone is an operadic colimit diagram exactly when its restriction to a
cofinal index is one. -/
theorem isOperadicColimit_whiskerRight_iff {K K' : SSet.{u}} {j : K' ⟶ K} (hj : IsCofinal j)
    (F : K ⊗ Δ[1] ⟶ C) {y : (underlying q : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ F = SSet.const y.1) :
    IsOperadicColimit (j ≫ ι₀ ≫ F) (j ▷ Δ[1] ≫ F) y ↔ IsOperadicColimit (ι₀ ≫ F) F y := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨σ, h, rfl, hσ, hσ₀, hh⟩ := exists_coCartesian_prism F hy
  have e : K' ◁ stdSimplex.δ 1 ≫ j ▷ Δ[2] ≫ σ = j ▷ Δ[1] ≫ K ◁ stdSimplex.δ 1 ≫ σ :=
    whisker_exchange_assoc _ _ _
  have hk : ∀ k : K' _⦋0⦌, lift (SSet.const k) (stdSimplex.δ 2) ≫ j ▷ Δ[2] ≫ σ =
      lift (SSet.const (j.app _ k)) (stdSimplex.δ 2) ≫ σ := fun k => by
    rw [lift_whiskerRight_assoc, SSet.const_comp]
  have key := isOperadicColimit_prism_iff (q := q) (σ := j ▷ Δ[2] ≫ σ) (h := j ▷ Δ[1] ≫ h)
    (fun k => (congrArg (fun φ => IsCoCartesianEdge q (SSet.yonedaEquiv φ)) (hk k)).mpr (hσ _))
    ((whisker_exchange_assoc _ _ _).trans ((congrArg (_ ≫ ·) hσ₀).trans
      (Category.assoc _ _ _).symm)) y
  rw [e, ι₀_comp_assoc] at key
  refine key.trans (Iff.trans ?_ (isOperadicColimit_prism_iff hσ hσ₀ y).symm)
  refine and_congr (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal hj hh)
    (forall_congr' fun V => forall_congr' fun T => imp_congr_right fun _ => ?_)
  rw [Category.assoc]
  exact FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal hj
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T) hh).trans (SSet.const_comp _ _)))

open BotDelta in
/-- **Split operadic colimits.**  A split augmented simplicial object whose augmentation lies over
`⟨1⟩` is an operadic colimit diagram. -/
theorem isOperadicColimit_splitAugmented (P : nerve BotDelta.{u}ᵒᵖ ⟶ C)
    (y : (underlying q : SSet.{u}) _⦋0⦌)
    (hy : P.app (op ⦋0⦌) (nerveEquiv.symm (op augmentation)) = y.1) :
    IsOperadicColimit (nerveMap addBot.{u}.op ≫ P)
      (nerveMap addBot.{u}.op ▷ Δ[1] ≫ nerveHomotopy toAugmentation ≫ P) y := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hF₀ : ι₀ ≫ nerveHomotopy toAugmentation ≫ P = P :=
    (ι₀_nerveHomotopy_assoc _ _).trans (Category.id_comp _)
  have hF₁ : ι₁ ≫ nerveHomotopy toAugmentation ≫ P = SSet.const y.1 :=
    (ι₁_nerveHomotopy_assoc _ _).trans ((congrArg (· ≫ P) (nerveMap_const _)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const hy)))
  refine (congrArg (fun p => IsOperadicColimit (_ ≫ p) _ y) hF₀).mp
    ((isOperadicColimit_whiskerRight_iff (isCofinal_nerveMap_of_adjunction adjunction.op) _ hF₁).2
      ((isOperadicColimit_iff_of_isTerminal (terminalOpOfInitial isInitialAugmentation) _
        hF₁).2 ?_))
  exact (congrArg (IsCoCartesianEdge q) (component_nerveHomotopy_isTerminal
    (terminalOpOfInitial isInitialAugmentation) toAugmentation P)).mpr (isCoCartesianEdge_σ
      (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1 _)

end InfinityCat
