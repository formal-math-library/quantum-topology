import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianSectionsBaseChange
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Base changes along naturally equivalent maps

The base changes of a coCartesian fibration along naturally equivalent maps of quasicategories
are equivalent over the new base, compatibly with the maps to the total space up to natural
equivalence.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_isEquivalenceOver_of_areNaturallyEquivalent`;
* `InfinityCat.exists_isEquivalenceOver_of_isPullback_of_areNaturallyEquivalent`: also along an
  equivalence of the families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X B K M₀ M₁ : SSet.{u}} [Quasicategory B] [Quasicategory K] {q : X ⟶ B}
  {c₀ c₁ : K ⟶ B} {θ₀ : M₀ ⟶ X} {p₀ : M₀ ⟶ K} {θ₁ : M₁ ⟶ X} {p₁ : M₁ ⟶ K}

omit [Quasicategory K] in
/-- A natural equivalence of maps to the base carries one base change to the other. -/
theorem IsCoCartesianFibration.exists_baseChange_transport (hq : IsCoCartesianFibration q)
    (hc : AreNaturallyEquivalent c₀ c₁) (sq₀ : IsPullback θ₀ p₀ q c₀)
    (sq₁ : IsPullback θ₁ p₁ q c₁) :
    ∃ e : M₀ ⟶ M₁, e ≫ p₁ = p₀ ∧ AreNaturallyEquivalent (e ≫ θ₁) θ₀ := by
  have := hq.1
  have := quasicategory_of_innerFibration q
  obtain ⟨H, h₀, h₁, hH⟩ := hc
  obtain ⟨L, hL, hL₀, hLc⟩ := hq.exists_coCartesian_homotopy θ₀ (p₀ ▷ Δ[1] ≫ H)
    (by rw [ι₀_comp_assoc, h₀, sq₀.w])
  have hw : (ι₁ ≫ L) ≫ q = p₀ ≫ c₁ := by rw [Category.assoc, hL, ι₁_comp_assoc, h₁]
  refine ⟨sq₁.lift _ _ hw, sq₁.lift_snd _ _ _, ?_⟩
  rw [sq₁.lift_fst]
  refine AreNaturallyEquivalent.symm ⟨L, hL₀, rfl, fun k => (isInvertibleEdge_iff_edge _).2 ?_⟩
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hq.1
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ L))) (hLc k) ?_
  refine (congrArg B.IsInvertibleEdge ?_).mpr
    ((isInvertibleEdge_iff_edge _).1 (hH (p₀.app _ k)))
  change q.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hL, lift_whiskerRight_assoc, const_comp]

/-- **Base changes of a coCartesian fibration along naturally equivalent maps are equivalent.** -/
theorem IsCoCartesianFibration.exists_isEquivalenceOver_of_areNaturallyEquivalent
    (hq : IsCoCartesianFibration q) (hc : AreNaturallyEquivalent c₀ c₁)
    (sq₀ : IsPullback θ₀ p₀ q c₀) (sq₁ : IsPullback θ₁ p₁ q c₁) :
    ∃ e : M₀ ⟶ M₁, IsEquivalenceOver p₀ p₁ e ∧ AreNaturallyEquivalent (e ≫ θ₁) θ₀ := by
  obtain ⟨P, a₀, a₁, r, ha₀, ha₁, hr₀, hr₁, ha⟩ := exists_pathFactor hc
  obtain ⟨-, hP, g₀, hg₀, hg₀'⟩ := id ha₀
  obtain ⟨-, -, g₁, hg₁, hg₁'⟩ := id ha₁
  subst hr₀ hr₁
  let sq := IsPullback.of_hasPullback q r
  have hZ := hq.of_isPullback sq
  have := hq.1
  have := hZ.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration (pullback.snd q r)
  have := (hq.of_isPullback sq₁).1
  have := quasicategory_of_innerFibration p₁
  let t₀ : M₀ ⟶ pullback q r := sq.lift θ₀ (p₀ ≫ a₀) (by rw [sq₀.w, Category.assoc])
  let t₁ : M₁ ⟶ pullback q r := sq.lift θ₁ (p₁ ≫ a₁) (by rw [sq₁.w, Category.assoc])
  have sq₀' : IsPullback t₀ p₀ (pullback.snd q r) a₀ :=
    IsPullback.of_right (by rw [sq.lift_fst]; exact sq₀) (sq.lift_snd _ _ _) sq
  have sq₁' : IsPullback t₁ p₁ (pullback.snd q r) a₁ :=
    IsPullback.of_right (by rw [sq.lift_fst]; exact sq₁) (sq.lift_snd _ _ _) sq
  obtain ⟨e, he, het⟩ := hZ.exists_baseChange_transport ha sq₀' sq₁'
  have ht₀ := (hZ.exists_isEquivalence_lift_of_isPullback sq₀' ha₀ hg₀'.symm).1
  have ht₁ := (hZ.exists_isEquivalence_lift_of_isPullback sq₁' ha₁ hg₁'.symm).1
  have heq : IsEquivalence e :=
    IsEquivalence.of_comp_right ht₁ (ht₀.of_areNaturallyEquivalent het.symm)
  refine ⟨e, heq.isEquivalenceOver (hq.of_isPullback sq₀) (hq.of_isPullback sq₁) he, ?_⟩
  have h := het.comp_right (pullback.fst q r)
  rwa [Category.assoc, sq.lift_fst, sq.lift_fst] at h

/-- **Base changes of equivalent coCartesian fibrations along compatible maps are equivalent.** -/
theorem exists_isEquivalenceOver_of_isPullback_of_areNaturallyEquivalent {S S' Y : SSet.{u}}
    [Quasicategory S] [Quasicategory S'] {r : Y ⟶ S} (hr : IsCoCartesianFibration r) {q' : X ⟶ S'}
    (hq' : IsCoCartesianFibration q') {f : S ⟶ S'} (hf : IsEquivalence f) {j : Y ⟶ X}
    (hj : IsEquivalence j) (w : j ≫ q' = r ≫ f) {a : K ⟶ S} {b : K ⟶ S'}
    (h : AreNaturallyEquivalent (a ≫ f) b) {θ : M₀ ⟶ Y} {p : M₀ ⟶ K} (sq : IsPullback θ p r a)
    {θ' : M₁ ⟶ X} {p' : M₁ ⟶ K} (sq' : IsPullback θ' p' q' b) :
    ∃ e : M₀ ⟶ M₁, IsEquivalenceOver p p' e ∧ AreNaturallyEquivalent (e ≫ θ') (θ ≫ j) := by
  obtain ⟨f', -, h₂⟩ := hf.2.2
  let T := IsPullback.of_hasPullback q' f
  have hT := hq'.of_isPullback T
  have hθ := (hq'.exists_isEquivalence_lift_of_isPullback T hf h₂.symm).1
  have := hr.1
  have := hq'.1
  have := hT.1
  have := quasicategory_of_innerFibration r
  have := quasicategory_of_innerFibration q'
  have := quasicategory_of_innerFibration (pullback.snd q' f)
  let F : Y ⟶ pullback q' f := T.lift j r w
  have hFj : IsEquivalence (F ≫ pullback.fst q' f) := by rwa [T.lift_fst]
  have hF := (IsEquivalence.of_comp_right hθ hFj).isEquivalenceOver hr hT (T.lift_snd _ _ _)
  let T₀ := IsPullback.of_hasPullback (pullback.snd q' f) a
  let F₀ : M₀ ⟶ pullback (pullback.snd q' f) a := T₀.lift (θ ≫ F) p
    (by rw [Category.assoc, T.lift_snd, sq.w])
  have hF₀ := hF.isEquivalence_baseChange sq T₀ (T₀.lift_fst _ _ _) (T₀.lift_snd _ _ _ :
    F₀ ≫ pullback.snd (pullback.snd q' f) a = p)
  obtain ⟨e, he, het⟩ := hq'.exists_isEquivalenceOver_of_areNaturallyEquivalent h
    (T₀.paste_horiz T) sq'
  have := (hq'.of_isPullback sq').1
  have := (hT.of_isPullback T₀).1
  have := quasicategory_of_innerFibration p'
  have := quasicategory_of_innerFibration (pullback.snd (pullback.snd q' f) a)
  refine ⟨F₀ ≫ e, (hF₀.comp he.isEquivalence).isEquivalenceOver (hr.of_isPullback sq)
    (hq'.of_isPullback sq') (by rw [Category.assoc, he.1, T₀.lift_snd]), ?_⟩
  have h := het.comp_left F₀
  rwa [T₀.lift_fst_assoc, Category.assoc θ, T.lift_fst, ← Category.assoc] at h

end InfinityCat
