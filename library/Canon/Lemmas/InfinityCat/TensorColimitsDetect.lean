import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# Compatibility with colimits is detected by symmetric monoidal functors

If symmetric monoidal functors out of a symmetric monoidal infinity-category carry a cocone to
colimit cocones exactly when it is one, and their targets are compatible with colimits of the
shape, then so is the source (used for Gaitsgory and Rozenblyum, *A study in derived algebraic
geometry*, I.3.1.2).

## Main results

* `InfinityCat.isCompatibleWithColimitsOfShape_of_detects`
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K C : SSet.{u}} {p : C ⟶ NFin.{u}} {ι : Type v} {D : ι → SSet.{u}}
  {q : ∀ y, D y ⟶ NFin.{u}} {F : ∀ y, C ⟶ D y}

/-- A symmetric monoidal infinity-category is compatible with colimits of a shape when it has
them, and symmetric monoidal functors to infinity-categories compatible with them detect and
preserve them on underlying infinity-categories. -/
theorem isCompatibleWithColimitsOfShape_of_detects (hp : IsSymmetricMonoidal p)
    (hq : ∀ y, IsSymmetricMonoidal (q y)) (hF : ∀ y, IsSymMonFunctor p (q y) (F y))
    (hc : HasColimitsOfShape K (underlying p : SSet.{u}))
    (hD : ∀ y, IsCompatibleWithColimitsOfShape K (𝟙 _) (q y))
    (hdet : ∀ (h : K ⊗ Δ[1] ⟶ (underlying p : SSet.{u})) (x : (underlying p : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = const x → (IsColimitCocone h x ↔
        ∀ y, IsColimitCocone (h ≫ fibreMap (F y) (hF y).1 (NFin.pt 1))
          ((fibreMap (F y) (hF y).1 (NFin.pt 1)).app _ x))) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) p := by
  rw [isCompatibleWithColimitsOfShape_id_iff]
  refine ⟨hc, fun n i V G hG h x hh => ?_⟩
  obtain ⟨A, T, L, hA, hT, rfl, hLi, hLj⟩ := hG
  obtain ⟨hx, -⟩ := id hh
  refine (hdet _ _ (ι₁_comp_comp_eq_const (L ≫ T) hx)).2 fun y => ?_
  have := hp.isCoCartesianFibration.1
  have := (hq y).isCoCartesianFibration.1
  let φ := fun m => fibreMap (F y) (hF y).1 (NFin.pt.{u} m)
  have nat : ∀ (m : ℕ) (f : Edge (NFin.pt.{u} m) (NFin.pt 1))
      {a : (fibre p (NFin.pt m) : SSet.{u}) ⟶ underlying p},
      IsAssociatedFunctor p f a → ∀ {b : (fibre (q y) (NFin.pt m) : SSet.{u}) ⟶ underlying (q y)},
      IsAssociatedFunctor (q y) f b → AreNaturallyEquivalent (φ m ≫ b) (a ≫ φ 1) :=
    fun m f _ ha _ hb =>
    IsAssociatedFunctor.areNaturallyEquivalent_fibreMap (hq y).isCoCartesianFibration (F y)
      (hF y).1 (hF y).2 ha hb
  obtain ⟨B, hB, _, _, Binv, hB₁, hB₂⟩ := (hq y).segal n
  obtain ⟨S, hS⟩ := (hq y).isCoCartesianFibration.exists_isAssociatedFunctor (NFin.fold n)
  -- the variable and the fixed values, carried to the target
  let W : Fin n → ((underlying (q y) : SSet.{u}) ⟶ underlying (q y)) := fun j =>
    if hj : j = i then 𝟙 _ else const ((φ 1).app _ (V ⟨j, hj⟩))
  let M := Pi.lift W ≫ Binv
  have hM : ∀ j, AreNaturallyEquivalent (M ≫ B j) (W j) := fun j => by
    simpa only [M, Category.assoc, Category.id_comp, Pi.lift_π] using
      (hB₂.comp_right (Pi.π _ j)).comp_left (Pi.lift W)
  have hS' : PreservesColimitsOfShape K (M ≫ S) := by
    refine ((isCompatibleWithColimitsOfShape_id_iff K (q y)).1 (hD y)).2 n i
      (fun j => (φ 1).app _ (V j)) _ ⟨B, S, M, hB, hS, rfl, ?_, fun j => ?_⟩
    · simpa only [W, dite_true] using hM i
    · simpa only [W, dif_neg j.2] using hM j.1
  -- the variable and the fixed values, in the source
  have hLy : AreNaturallyEquivalent (L ≫ φ n) (φ 1 ≫ M) := by
    have hcoord : AreNaturallyEquivalent ((L ≫ φ n) ≫ Pi.lift B) (φ 1 ≫ Pi.lift W) := by
      refine (show (L ≫ φ n) ≫ Pi.lift B = Pi.lift fun j => (L ≫ φ n) ≫ B j from
        Pi.hom_ext _ _ fun j => by simp) ▸ (show φ 1 ≫ Pi.lift W = Pi.lift fun j => φ 1 ≫ W j from
        Pi.hom_ext _ _ fun j => by simp) ▸ AreNaturallyEquivalent.pi_lift fun j => ?_
      rw [Category.assoc]
      refine ((nat n _ (hA j) (hB j)).comp_left L).trans ?_
      rw [← Category.assoc]
      by_cases hj : j = i
      · subst hj
        simpa only [W, dite_true, Category.id_comp, Category.comp_id] using hLi.comp_right (φ 1)
      · simpa only [W, dif_neg hj, comp_const, const_comp] using
          (hLj ⟨j, hj⟩).comp_right (φ 1)
    have h₁ := hB₁.comp_left (L ≫ φ n)
    rw [Category.comp_id, ← Category.assoc] at h₁
    have h₂ := hcoord.comp_right Binv
    rw [Category.assoc (φ 1)] at h₂
    exact h₁.trans h₂
  have key : AreNaturallyEquivalent (φ 1 ≫ M ≫ S) ((L ≫ T) ≫ φ 1) := by
    refine AreNaturallyEquivalent.symm ?_
    rw [Category.assoc]
    refine ((nat n _ hT hS).symm.comp_left L).trans ?_
    simpa only [Category.assoc] using hLy.comp_right S
  have hy := (hdet h x hx).1 hh y
  have hxy := hS' _ _ hy
  rw [Category.assoc, ← NatTrans.comp_app_apply] at hxy
  have := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent key hx).1 hxy
  rwa [Category.assoc, ← NatTrans.comp_app_apply]

end InfinityCat
