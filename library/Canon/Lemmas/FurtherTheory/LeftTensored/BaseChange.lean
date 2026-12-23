import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.LastVertexEdges
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces

/-!
# Base change of left-tensored infinity-categories

Let `f : A ⟶ B` be a monoidal functor and `s : M ⟶ B` exhibit an infinity-category as left tensored
over `B`.  Then the pullback of `M` along `f` is left tensored over `A`, and its underlying
infinity-category is that of `M`.

## Main results

* `FurtherTheory.LeftTensored.isEquivalence_underlying_of_isPullback`
* `FurtherTheory.LeftTensored.isLeftTensored_of_isPullback`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace FurtherTheory.LeftTensored

variable {A B M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {s : M ⟶ B} {r : N ⟶ A} {t : N ⟶ M}

/-- The fibre over `[0]` of a monoidal infinity-category is a unit for products. -/
theorem isEquivalence_snd_fibre_zero (hp : IsDeltaMonoidal 1 p) (Y : SSet.{u}) [Quasicategory Y] :
    IsEquivalence (snd (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) Y) := by
  obtain ⟨F, -, hF⟩ := hp.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  let E : SSet.{u} := ∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋0⦌) =>
    (fibre p (NDelta.corolla 1) : SSet.{u})
  have hE : ∀ {T : SSet.{u}} (a b : T ⟶ E), a = b := fun a b => Pi.hom_ext _ _ isEmptyElim
  have : IsIso (snd E Y) := ⟨lift (Pi.lift isEmptyElim) (𝟙 Y),
    CartesianMonoidalCategory.hom_ext _ _ (hE _ _) (by simp), lift_snd _ _⟩
  have h := hF.whiskerRight Y
  obtain ⟨_, _, -⟩ := id h
  have h' := h.comp (isEquivalence_of_isIso (snd E Y))
  rwa [whiskerRight_snd] at h'

/-- The projection of a base change to the given infinity-category lies over `N(Δᵒᵖ)`. -/
theorem comp_eq_of_isPullback (hf : f ≫ q = p) (sq : IsPullback t r s f) :
    t ≫ s ≫ q = r ≫ p := by
  rw [← hf, sq.w_assoc]

/-- The components of a coCartesian edge of a base change are coCartesian. -/
theorem isCoCartesianEdge_components (hp : IsCoCartesianFibration p) (hs : IsLeftTensored q s)
    (hf : IsMonoidalFunctor p q f) (sq : IsPullback t r s f) :
    IsCoCartesianFibration (r ≫ p) ∧ ∀ e, IsCoCartesianEdge (r ≫ p) e →
      IsCoCartesianEdge p (r.app _ e) ∧ IsCoCartesianEdge (s ≫ q) (t.app _ e) := by
  have hq := hs.isDeltaMonoidal.isCoCartesianFibration
  have := hq.1
  have := hs.isIsofibration.2.2.1
  have hiso := isIsofibration_fibreMap q s hs.isIsofibration
  have hr := isCoCartesianFibration_fibreProduct (qY := s ≫ q) (qZ := q) sq hf.1 rfl hp
    hs.isCoCartesianFibration hq hf.2 hs.isCoCartesianEdge_map hiso
  have hlift := exists_isCoCartesianEdge_fibreProduct (qY := s ≫ q) (qZ := q) sq hf.1 rfl hp
    hs.isCoCartesianFibration hq hf.2 hs.isCoCartesianEdge_map hiso
  have hc : ∀ e, IsCoCartesianEdge (s ≫ q) (t.app _ e) → IsCoCartesianEdge p (r.app _ e) →
      IsCoCartesianEdge (r ≫ p) e := fun e =>
    isCoCartesianEdge_fibreProduct (qY := s ≫ q) (qZ := q) sq rfl hq.1 hs.isCoCartesianEdge_map
  refine ⟨hr, fun e he => ⟨isCoCartesianEdge_map_of_exists_lift hr.1 hp.1 r (fun x g hg => ?_) he,
    isCoCartesianEdge_map_of_exists_lift hr.1 hs.isCoCartesianFibration.1 t (fun x g hg => ?_) he⟩⟩
  · obtain ⟨a, h₁, h₂, hM, hA⟩ := hlift x g hg
    exact ⟨a, h₁, h₂, hc a hM hA, hA⟩
  · obtain ⟨a, h₁, h₂, hM, hA⟩ := hlift x g hg
    exact ⟨a, h₁, h₂, hc a hM hA, hM⟩

/-- Over `[n]` an object of a base change is a family of `A` and an object of `M` over the empty
family. -/
theorem isEquivalence_lift_of_isPullback (hp : IsDeltaMonoidal 1 p) (hs : IsLeftTensored q s)
    (hf : f ≫ q = p) (sq : IsPullback t r s f) (n : ℕ)
    {G : (fibre (s ≫ q) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying q s}
    (hG : IsAssociatedFunctor (s ≫ q) (NDelta.lastVertexEdge n) G) :
    IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
      (fibreMap t (comp_eq_of_isPullback hf sq) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) ≫ G)) := by
  have := hp.isCoCartesianFibration.1
  have := hs.isDeltaMonoidal.isCoCartesianFibration.1
  have := hs.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying q s : SSet.{u}) := quasicategory_fibre (s ≫ q) _
  have := quasicategory_fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  obtain ⟨F, hF, hE⟩ := hs.segal n
  have h : t ≫ s ≫ q = (r ≫ p) ≫ 𝟙 (NDelta.{u} 1) :=
    (comp_eq_of_isPullback hf sq).trans (Category.comp_id _).symm
  exact IsEquivalence.of_isPullback_lift (isIsofibration_fibreMap q s hs.isIsofibration _)
    (hE.of_areNaturallyEquivalent
      ((IsAssociatedFunctor.areNaturallyEquivalent hs.isCoCartesianFibration rfl hF hG).lift _))
    (isPullback_fibreMapOver sq _ h (hf.trans (Category.comp_id _).symm) _)

/-- **The underlying infinity-category of a base change** is that of the given one. -/
theorem isEquivalence_underlying_of_isPullback (hp : IsDeltaMonoidal 1 p)
    (hs : IsLeftTensored q s) (hf : f ≫ q = p) (sq : IsPullback t r s f) :
    IsEquivalence (fibreMap t (comp_eq_of_isPullback hf sq) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) := by
  have := hs.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying q s : SSet.{u}) := quasicategory_fibre (s ≫ q) _
  obtain ⟨G, hG, -⟩ := hs.segal 0
  have h := (isEquivalence_lift_of_isPullback hp hs hf sq 0 hG).comp
    (isEquivalence_snd_fibre_zero hp _)
  have hid := (IsAssociatedFunctor.areNaturallyEquivalent hs.isCoCartesianFibration
    (lastVertexEdge_zero_edge.trans (Edge.id_edge _).symm) hG
    (isAssociatedFunctor_id hs.isCoCartesianFibration _)).comp_left
      (fibreMap t (comp_eq_of_isPullback hf sq) (NDelta.pt fun _ : Fin 1 => ⦋0⦌))
  rw [lift_snd] at h
  rw [Category.comp_id] at hid
  exact h.of_areNaturallyEquivalent hid

/-- **Base change.**  Through a monoidal functor `f : A ⟶ B` an infinity-category that is left
tensored over `B` is left tensored over `A`. -/
theorem isLeftTensored_of_isPullback (hp : IsDeltaMonoidal 1 p) (hs : IsLeftTensored q s)
    (hf : IsMonoidalFunctor p q f) (sq : IsPullback t r s f) : IsLeftTensored p r := by
  have hA := hp.isCoCartesianFibration
  have hM := hs.isCoCartesianFibration
  obtain ⟨hr, hc⟩ := isCoCartesianEdge_components hA hs hf sq
  have := quasicategory_nDelta_one.{u}
  have := hA.1
  have := hM.1
  have : Quasicategory A := quasicategory_of_innerFibration p
  refine ⟨hp, hs.isIsofibration.of_isPullback sq, hr, fun e he => (hc e he).1, fun n => ?_⟩
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hr
    (NDelta.lastVertexEdge n)
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
    (NDelta.lastVertexEdge n)
  refine ⟨F, hF, (LanglandsTheory.isEquivalence_tensorHom (isEquivalence_of_isIso (𝟙 _))
    (isEquivalence_underlying_of_isPullback hp hs hf.1 sq)).of_comp_right ?_⟩
  rw [lift_map, Category.comp_id]
  refine (isEquivalence_lift_of_isPullback hp hs hf.1 sq n hG).of_areNaturallyEquivalent ?_
  exact (AreNaturallyEquivalent.symm (hF.areNaturallyEquivalent_comp_fibreMap hM t _
    (fun e he => (hc e he).2) hG)).lift _

end FurtherTheory.LeftTensored
