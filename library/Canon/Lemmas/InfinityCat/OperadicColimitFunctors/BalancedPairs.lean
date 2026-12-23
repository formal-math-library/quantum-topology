import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.FurtherTheory.RelativeTensor.OneObjectBase

/-!
# Balanced functors on a family of two infinity-categories

Let the two ends of a bar construction be equivalent to the two members of a family.  A balanced
functor preserves colimits in each variable if and only if it does so separately on the product of
the family.

## Main results

* `InfinityCat.isBalancedCocontinuous_iff_separately`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory

noncomputable section

namespace InfinityCat

section Two

variable {ι : Type} {X : ι → SSet.{u}} {i j : ι}

/-- The product of a family of two members is the product of the two. -/
theorem isIso_pair_piSSetProj (hij : i ≠ j) (h : ∀ l, l = i ∨ l = j) :
    IsIso (lift (piSSetProj i) (piSSetProj j) : piSSet X ⟶ X i ⊗ X j) := by
  classical
  refine ⟨piSSetLift fun l => if h' : i = l then fst _ _ ≫ eqToHom (congrArg X h')
    else snd _ _ ≫ eqToHom (congrArg X ((h l).resolve_left (Ne.symm h')).symm), ?_, ?_⟩
  · refine piSSet_hom_ext fun l => ?_
    rw [Category.assoc, piSSetLift_proj, Category.id_comp]
    obtain rfl | rfl := h l
    · rw [dif_pos rfl, eqToHom_refl, Category.comp_id, lift_fst]
    · rw [dif_neg hij, eqToHom_refl, Category.comp_id, lift_snd]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, piSSetLift_proj, dif_pos rfl, eqToHom_refl, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, lift_snd, piSSetLift_proj, dif_neg hij, eqToHom_refl,
        Category.comp_id, Category.id_comp]

variable [DecidableEq ι]

/-- On a family of two members colimits are preserved separately exactly when they are preserved in
each of the two variables. -/
theorem preservesColimitsSeparately_pair_iff (hij : i ≠ j) (h : ∀ l, l = i ∨ l = j) {E : SSet.{u}}
    {H : X i ⊗ X j ⟶ E} : PreservesColimitsSeparately.{w} (lift (piSSetProj i) (piSSetProj j) ≫ H) ↔
      PreservesColimitsInEachVariable.{w} H := by
  have hi : ∀ x : ∀ l, l ≠ i → (X l) _⦋0⦌, piSSetInsert i x ≫
      lift (piSSetProj i) (piSSetProj j) = lift (𝟙 _) (SSet.const (x j hij.symm)) := fun x => by
    rw [comp_lift, piSSetInsert_proj_self, piSSetInsert_proj_of_ne i x hij.symm]
  have hj : ∀ x : ∀ l, l ≠ j → (X l) _⦋0⦌, piSSetInsert j x ≫
      lift (piSSetProj i) (piSSetProj j) = lift (SSet.const (x i hij)) (𝟙 _) := fun x => by
    rw [comp_lift, piSSetInsert_proj_self, piSSetInsert_proj_of_ne j x hij]
  constructor
  · refine fun hH => ⟨fun y => ?_, fun y => ?_⟩
    · have := hH i fun l hl => ((h l).resolve_left hl).symm ▸ y
      rwa [← Category.assoc, hi] at this
    · have := hH j fun l hl => ((h l).resolve_right hl).symm ▸ y
      rwa [← Category.assoc, hj] at this
  · intro hH l x
    obtain rfl | rfl := h l
    · rw [← Category.assoc, hi]
      exact hH.1 _
    · rw [← Category.assoc, hj]
      exact hH.2 _

variable {A M N E : SSet.{u}} [Quasicategory E] {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **Balanced functors preserve colimits separately** on every family of two infinity-categories
equivalent to the two ends of the bar construction. -/
theorem isBalancedCocontinuous_iff_separately (hij : i ≠ j) (h : ∀ l, l = i ∨ l = j)
    {κ : piSSet X ⟶ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})}
    (hκ : IsEquivalence κ) {a : X i ⟶ (tensoredUnderlying p r : SSet.{u})} (ha : IsEquivalence a)
    {b : X j ⟶ (tensoredUnderlying p l : SSet.{u})} (hb : IsEquivalence b)
    (hab : AreNaturallyEquivalent (κ ≫ barEnds p r l)
      (lift (piSSetProj i) (piSSetProj j) ≫ (a ⊗ₘ b))) {G : pullback r l ⟶ E} :
    IsBalancedCocontinuous.{w} p r l G ↔
      (∀ e, IsCoCartesianEdge (barToBase p r l) e → IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
        PreservesColimitsSeparately.{w} (κ ≫ (fibre _ _).ι ≫ G) := by
  obtain ⟨hX, hU, a', ha₁, ha₂⟩ := id ha
  obtain ⟨hY, hV, b', hb₁, hb₂⟩ := id hb
  obtain ⟨hP, hF, κ', hκ₁, hκ₂⟩ := id hκ
  refine and_congr_right fun _ => ⟨fun ⟨H, hH, hG⟩ => ?_, fun hG => ?_⟩
  · have h₁ := (hG.comp_left κ).trans (by rw [← Category.assoc]; exact hab.comp_right H)
    rw [Category.assoc] at h₁
    have h₂ := (preservesColimitsSeparately_pair_iff hij h).2
      (preservesColimitsInEachVariable_tensorHom_comp ha.preservesSmallColimits
        hb.preservesSmallColimits hH)
    exact fun l x => (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (h₁.comp_left _)).2 (h₂ l x)
  · have hπ := isIso_pair_piSSetProj hij h (X := X)
    let π : piSSet X ⟶ X i ⊗ X j := lift (piSSetProj i) (piSSetProj j)
    let H' : X i ⊗ X j ⟶ E := inv π ≫ κ ≫ (fibre _ _).ι ≫ G
    have hH' : PreservesColimitsInEachVariable.{w} H' :=
      (preservesColimitsSeparately_pair_iff hij h).1 (by rwa [IsIso.hom_inv_id_assoc])
    have ha' : IsEquivalence a' := ⟨hU, hX, a, ha₂.symm, ha₁.symm⟩
    have hb' : IsEquivalence b' := ⟨hV, hY, b, hb₂.symm, hb₁.symm⟩
    refine ⟨(a' ⊗ₘ b') ≫ H', preservesColimitsInEachVariable_tensorHom_comp
      ha'.preservesSmallColimits hb'.preservesSmallColimits hH', ?_⟩
    have := InfinityCat.quasicategory_tensorObj (tensoredUnderlying p r : SSet.{u})
      (tensoredUnderlying p l : SSet.{u})
    have := InfinityCat.quasicategory_tensorObj (X i) (X j)
    have e₁ := (hκ₂.comp_right (barEnds p r l)).symm.trans
      (by rw [Category.assoc]; exact hab.comp_left κ')
    have e₂ := (e₁.comp_right ((a' ⊗ₘ b') ≫ H'))
    have e₃ := ((ha₁.tensorHom hb₁).comp_left (κ' ≫ π)).comp_right H'
    have e₄ := hκ₂.comp_right ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)
    have e₅ : κ' ≫ π ≫ H' = κ' ≫ κ ≫ (fibre _ _).ι ≫ G := by rw [IsIso.hom_inv_id_assoc]
    simp only [id_tensorHom_id, Category.assoc, Category.comp_id, Category.id_comp,
      ← tensorHom_comp_tensorHom] at e₂ e₃ e₄
    rw [e₅] at e₃
    exact e₄.symm.trans (e₃.trans e₂.symm)

end Two

end InfinityCat
