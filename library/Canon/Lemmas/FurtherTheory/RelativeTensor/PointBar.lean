import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitFunctor
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# The bar construction over the point

The point is the monoidal infinity-category `𝟙 : N(Δᵒᵖ) ⟶ N(Δᵒᵖ)`, or any isomorphism
`p : A ⟶ N(Δᵒᵖ)`.  If it acts on `M` from the right and on `N` from the left, all functors between
the fibres of the bar construction `M × N` over `N(Δᵒᵖ)` are equivalences.  So the bar construction
is localised at its coCartesian edges by a functor to its fibre over `[0]`.

## Main results

* `FurtherTheory.PointBar.exists_localization_fibre`: the localisation of a coCartesian fibration
  over `N(Δᵒᵖ)` whose fibres are all equivalent to that over `[0]`.
* `FurtherTheory.PointBar.exists_isEquivalence_firstVertex`: the bar construction is one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.PointBar

/-- The fibres of an isomorphism do not matter in an equivalence with a product. -/
theorem isEquivalence_lift_iff {A B Y Z : SSet.{u}} {p : A ⟶ B} [IsIso p] {x : B _⦋0⦌}
    [Quasicategory Z] {a : Y ⟶ fibre p x} {F : Y ⟶ Z} :
    InfinityCat.IsEquivalence (lift a F) ↔ InfinityCat.IsEquivalence F := by
  let W : SSet.{u} := fibre p x
  let w : W _⦋0⦌ := ⟨(inv p).app _ x, (vertex_mem_fibre_iff _ _ _).2 (app_app_inv p x)⟩
  have : IsIso (snd W Z) := ⟨lift (SSet.const w) (𝟙 Z), CartesianMonoidalCategory.hom_ext _ _
    (fibre_iso_hom_ext p x _ _ _) (by simp), lift_snd _ _⟩
  have : Quasicategory (W ⊗ Z : SSet.{u}) :=
    InfinityCat.quasicategory_of_iso (asIso (snd W Z)).symm
  have h := isEquivalence_of_isIso (snd W Z)
  have e : lift a F ≫ snd W Z = F := lift_snd _ _
  exact ⟨fun hF => e ▸ hF.comp h, fun hF => h.of_comp_right (e.symm ▸ hF)⟩

section Fibration

variable {X : SSet.{u}} {q : X ⟶ NDelta.{u} 1}

/-- A coCartesian fibration over `N(Δᵒᵖ)` for which the inclusions of the first vertex give
equivalences of the fibres is right tensored over the point. -/
theorem isLeftTensored_of_firstVertex (hq : IsCoCartesianFibration q)
    (hs : ∀ n : ℕ, ∃ F : (fibre q (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        fibre q (NDelta.pt fun _ => ⦋0⦌),
      IsAssociatedFunctor q (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) F ∧
        InfinityCat.IsEquivalence F) :
    IsLeftTensored (reversedMonoidal (𝟙 (NDelta.{u} 1))) q := by
  have := quasicategory_nDelta_one.{u}
  have h : q ≫ 𝟙 (NDelta.{u} 1) = q := Category.comp_id q
  refine RightTensored.isLeftTensored_reversedMonoidal (isDeltaMonoidal_of_isIso _)
    (isIsofibration_of_isCoCartesianFibration hq) (h.symm ▸ hq)
    (fun e _ => isCoCartesianEdge_id _) fun n => ?_
  rw [← h] at hs
  obtain ⟨F, hF, hFe⟩ := hs n
  obtain ⟨_, _, -⟩ := id hFe
  exact ⟨F, hF, isEquivalence_lift_iff.2 hFe⟩

/-- The action of the point on itself is the point. -/
theorem isIso_toAlgebra :
    IsIso (leftModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 (NDelta.{u} 1))) := by
  have h : (ihom (Δ[1] : SSet.{u})).map (𝟙 (NDelta.{u} 1)) = 𝟙 _ := (ihom _).map_id _
  have hr : Subcomplex.range NDelta.markedArrow.{u} ≤ selfTensored (𝟙 (NDelta.{u} 1)) := by
    refine selfTensored.range_le _ ?_ fun _ => isCoCartesianEdge_id _
    rw [h, Category.comp_id, Category.comp_id, NDelta.markedArrow_arrowEnd_one, Category.id_comp]
  have : IsIso (selfTensored.toOperad (𝟙 (NDelta.{u} 1))) := by
    refine ⟨Subcomplex.lift _ hr, (cancel_mono (selfTensored (𝟙 (NDelta.{u} 1))).ι).1 ?_, ?_⟩
    · have h' := selfTensored.ι_map (p := 𝟙 (NDelta.{u} 1))
      rw [h, Category.comp_id, selfTensored.toBase, Category.comp_id] at h'
      rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp, h']
    · rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, NDelta.markedArrow_arrowEnd_one]
  exact inferInstanceAs (IsIso (pullback.fst _ _))

/-- **The localisation at the fibre over `[0]`.**  A coCartesian fibration over `N(Δᵒᵖ)` for which
the inclusions of the first vertex give equivalences of the fibres is localised at its coCartesian
edges by a functor to the fibre over `[0]` that is the identity there. -/
theorem exists_localization_fibre (hq : IsCoCartesianFibration q)
    (hs : ∀ n : ℕ, ∃ F : (fibre q (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        fibre q (NDelta.pt fun _ => ⦋0⦌),
      IsAssociatedFunctor q (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) F ∧
        InfinityCat.IsEquivalence F) :
    ∃ μ : X ⟶ fibre q (NDelta.pt fun _ => ⦋0⦌), IsLocalization μ {e | IsCoCartesianEdge q e} ∧
      AreNaturallyEquivalent ((fibre q (NDelta.pt fun _ => ⦋0⦌)).ι ≫ μ) (𝟙 _) := by
  have := quasicategory_nDelta_one.{u}
  have h := isLeftTensored_of_firstVertex hq hs
  rw [← Category.comp_id q] at hq ⊢
  have := hq.1
  have : Quasicategory (fibre (q ≫ 𝟙 _) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) :=
    quasicategory_fibre (q ≫ 𝟙 _) _
  obtain ⟨P, σ, hloc, hσP, hσ, -, -⟩ := UnitBar.exists_unitFunctor h
  have := isIso_toAlgebra.{u}
  let π := pullback.fst q (leftModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 _))
  have : IsIso π := inferInstanceAs (IsIso (pullback.fst _ _))
  have hπ : SSet.trivialFibrations π := fun _ _ _ _ => inferInstance
  refine ⟨trivialFibrationSection hπ ≫ P, UnitBar.isLocalization_section hπ hloc, ?_⟩
  have hs' : π ≫ trivialFibrationSection hπ = 𝟙 _ := by
    rw [← cancel_mono π, Category.assoc, trivialFibrationSection_comp, Category.comp_id,
      Category.id_comp]
  have e := hσ.comp_right ((fibre (q ≫ 𝟙 _) (NDelta.pt fun _ => ⦋0⦌)).ι ≫
    trivialFibrationSection hπ ≫ P)
  have e' : (σ ≫ barEnds (𝟙 (NDelta.{u} 1)) q (leftModuleOfFunctor.toAlgebra (𝟙 _) (𝟙 _)) ≫
      fst _ _) ≫ (fibre (q ≫ 𝟙 _) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ trivialFibrationSection hπ ≫ P =
      σ ≫ (fibre _ _).ι ≫ P := by
    have h₁ := UnitBar.barEnds_fst_ι (𝟙 (NDelta.{u} 1)) q
      (leftModuleOfFunctor.toAlgebra (𝟙 _) (𝟙 _))
    rw [Category.assoc, ← Category.assoc _ (fibre (q ≫ 𝟙 _) _).ι, h₁, Category.assoc,
      reassoc_of% hs']
  rw [e', Category.id_comp] at e
  exact e.symm.trans hσP

end Fibration

/-- A functor whose target has a retraction, transported along a square. -/
theorem areNaturallyEquivalent_of_retraction {K Y Y' Z : SSet.{u}} [Quasicategory Y']
    [Quasicategory Z] {S : K ⟶ Y} {a : Y ⟶ Y'} {b : K ⟶ Z} {S' : Z ⟶ Y'} {R : Y' ⟶ Z}
    (h : AreNaturallyEquivalent (b ≫ S') (S ≫ a)) (h' : AreNaturallyEquivalent (S' ≫ R) (𝟙 Z)) :
    AreNaturallyEquivalent (S ≫ a ≫ R) b := by
  have := (h.symm.comp_right R).trans (by simpa only [Category.assoc] using h'.comp_left b)
  simpa only [Category.assoc, Category.comp_id] using this

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} [IsIso p] {r : M ⟶ A} {l : N ⟶ A}

open StableRelativeTensor FoundationalLemmas.MonoidalTensor in
/-- **The bar construction over the point.**  If the point acts on `M` from the right and on `N`
from the left, the bar construction is a coCartesian fibration for which the inclusions of the
first vertex give equivalences of the fibres. -/
theorem exists_isEquivalence_firstVertex
    (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l) :
    IsCoCartesianFibration (barToBase p r l) ∧
      ∀ n : ℕ, ∃ F : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌),
      IsAssociatedFunctor (barToBase p r l)
          (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) F ∧ InfinityCat.IsEquivalence F := by
  have hrc := RightTensored.isCoCartesianFibration hr
  have hlc := hl.isCoCartesianFibration
  obtain ⟨hbar, hproj⟩ := isCoCartesianFibration_and_components
    hl.isDeltaMonoidal.isCoCartesianFibration hrc hlc (RightTensored.isCoCartesianEdge_map hr)
    hl.isCoCartesianEdge_map hl.isIsofibration
  refine ⟨hbar, fun n => ?_⟩
  have := hrc.1
  have := hlc.1
  have hqr (m : ℕ) : Quasicategory (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hql (m : ℕ) : Quasicategory (fibre (l ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  -- the functors `S` of the degeneracy, and those of the first and the last vertex
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hbar
    (NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))
  obtain ⟨S, hS⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hbar
    (NDelta.edgeOf.{u} (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))
  obtain ⟨S₁, hS₁⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hrc
    (NDelta.edgeOf.{u} (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))
  obtain ⟨S₂, hS₂⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hlc
    (NDelta.edgeOf.{u} (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))
  obtain ⟨R, hR, hRe⟩ := RightTensored.segal hr n
  obtain ⟨L, hL, hLe⟩ := hl.segal n
  have hret (i : Fin (n + 1)) :
      SimplexCategory.const ⦋0⦌ ⦋n⦌ i ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext x : 3
    fin_cases x
    rfl
  -- the first vertex in `M` and the last in `N` are an equivalence, inverse to the degeneracy
  have hΦ : InfinityCat.IsEquivalence
      (lift (rightPart p r l n ≫ R) (leftPart p r l n ≫ L)) := by
    have h := (IsEquivalence.of_isPullback_lift
      (isIsofibration_fibreMap p l hl.isIsofibration (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) hLe
      (isPullback_fibre_bar (p := p) (r := r) (l := l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌))).comp
        ((isEquivalence_lift_iff.1 hRe).whiskerRight _)
    rwa [lift_whiskerRight] at h
  have hSΦ : AreNaturallyEquivalent (S ≫ lift (rightPart p r l n ≫ R)
      (leftPart p r l n ≫ L)) (barEnds p r l) := by
    rw [comp_lift]
    exact InfinityCat.Operators.areNaturallyEquivalent_lift
      (@areNaturallyEquivalent_of_retraction _ _ _ _ (hqr n) (hqr 0) _ _ _ _ _
        (IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hrc (pullback.fst r l) rfl
          (fun e he => (hproj e he).1) hS hS₁)
        (areNaturallyEquivalent_id_of_retraction hrc hS₁ hR (hret 0)))
      (@areNaturallyEquivalent_of_retraction _ _ _ _ (hql n) (hql 0) _ _ _ _ _
        (IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hlc (pullback.snd r l)
          (snd_comp_eq_barToBase _ r l) (fun e he => (hproj e he).2) hS hS₂)
        (areNaturallyEquivalent_id_of_retraction hlc hS₂ hL (hret (Fin.last n))))
  obtain ⟨_, _, -⟩ := id hΦ
  have hSe : InfinityCat.IsEquivalence S := hΦ.of_comp_right
    ((isEquivalence_barEnds_of_isLeftTensored hrc hl).of_areNaturallyEquivalent hSΦ.symm)
  obtain ⟨_, _, -⟩ := id hSe
  exact ⟨F, hF, hSe.of_comp_left ((isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent
    (areNaturallyEquivalent_id_of_retraction hbar hS hF (hret 0)).symm)⟩

end FurtherTheory.PointBar
