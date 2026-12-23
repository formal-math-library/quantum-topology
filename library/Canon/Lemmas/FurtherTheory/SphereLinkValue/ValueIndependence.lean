import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutIndependence
import Canon.Lemmas.FurtherTheory.SphereLinkValue.Presenting
import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedCuts

/-!
# The number of a framed link of the sphere

All framed links of space that present one framed link of the sphere, and all their cuts, have the
same number at a point of the coend that the antipode fixes.

## Main results

* `FurtherTheory.exists_turned_cut`: a tangle of a framed link with some components reversed.
* `FurtherTheory.linkNumber_eq_of_presentsSphereLink`: the numbers agree.
-/

universe v u

open Set Lyubashenko CategoryTheory MonoidalCategory TangleB Knot
open scoped ContDiff Manifold

namespace FurtherTheory

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}

/-- An isotopy of framed links with the same components reversed. -/
theorem isotopicB_reorient {K K' : Knot.FramedLink F n} (h : K.IsotopicB K') (ε : Fin n → Bool) :
    (reorient K ε).IsotopicB (reorient K' ε) := by
  obtain ⟨G, h1, h2, rfl, rfl⟩ := h
  have hs : ∀ b : Bool, ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, Link.flip b p.2) := fun b =>
    contDiff_fst.prodMk ((Link.contMDiff_flip b).contDiff.comp contDiff_snd)
  exact ⟨fun u => reorient (G u) ε, fun i => (h1 i).comp (hs (ε i)),
    fun i => (h2 i).comp (hs (ε i)), rfl, rfl⟩

/-- Components are reversed before they are renumbered. -/
theorem reorient_reindex (K : Knot.FramedLink F n) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    reorient (K.reindex σ) ε = (reorient K fun i => ε (σ.symm i)).reindex σ :=
  Knot.FramedLink.ext' (fun i t => by
    show K.toFun (σ i) (Link.flip (ε i) t) = K.toFun (σ i) (Link.flip (ε (σ.symm (σ i))) t)
    rw [σ.symm_apply_apply]) fun i t => by
    show K.framing (σ i) (Link.flip (ε i) t) = K.framing (σ i) (Link.flip (ε (σ.symm (σ i))) t)
    rw [σ.symm_apply_apply]

/-- The flags of the ends. -/
theorem endFlags_eq_map : ∀ (m : ℕ) (δ : Fin m → Bool), endFlags m δ = (endLabels m).map δ
  | 0, _ => rfl
  | m + 1, δ => by
    rw [endFlags, endFlags_eq_map m]
    simp [endLabels, List.finRange_succ, List.flatMap_map, List.map_flatMap]

/-- **A tangle of a framed link with some components reversed.** -/
theorem exists_turned_cut {f : FT.of (cutWord m) ⟶ FT.of []} {K : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    (h : IsCutTangle f K) (δ : Fin m → Bool) :
    ∃ (f' : FramedHom (turnedWord m δ) []) (P : FramedTangleB 0 m),
      IsTurned f (endFlags m δ) [] f' ∧
      (FramedHom.stacking.comp (v := cutWord m) (cutCups m)
        (FramedHom.stacking.comp (turnPairs m δ) f')).IsClassOf P ∧
      P.circleFramedLink.IsotopicB (reorient K δ) := by
  classical
  obtain ⟨⟨_, _, hn⟩, -, a, b, c, d, S, T, P, hS, hT, hP, hE, hL⟩ := h
  obtain ⟨_, _, hc⟩ := noCircles_cutCups m
  obtain ⟨-, rfl⟩ := FramedHom.IsClassOf.components hS hc
  obtain ⟨-, rfl⟩ := FramedHom.IsClassOf.components hT hn
  obtain ⟨κ, hκδ⟩ : ∃ κ : ℝ × ℝ × ℝ → Bool, ∀ j, ∀ p ∈ range (P.circle j), κ p = δ j := by
    refine ⟨fun p => decide (∃ j, δ j = true ∧ p ∈ range (P.circle j)), fun j p hp => ?_⟩
    cases hj : δ j
    · refine decide_eq_false ?_
      rintro ⟨j', hj', s', hs'⟩
      obtain ⟨s, hs⟩ := hp
      have h := hs.trans hs'.symm
      rw [← P.circle_fract j s, ← P.circle_fract j' s'] at h
      obtain rfl := (P.circle_injective j j' _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h).1
      exact Bool.noConfusion (hj.symm.trans hj')
    · exact decide_eq_true ⟨j, hj, hp⟩
  have hκ : P.toTangleB.IsColouring κ := ⟨fun i => i.elim0, fun j t =>
    (hκδ j _ (mem_range_self t)).trans (hκδ j _ (mem_range_self 0)).symm⟩
  have hβ : (S.toTangleB.ptWord κ true).map Prod.fst = endFlags m δ := by
    rw [endFlags_eq_map, TangleB.ptWord, List.map_map, ← List.forall₂_eq_eq_eq,
      List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hE.imp fun e i h => hκδ i _ h
  have hnil : ∀ {a : ℕ} (R : TangleB a 0) (κ : ℝ × ℝ × ℝ → Bool) (top : Bool),
      R.faceWord top = [] → (R.ptWord κ top).map Prod.fst = [] := by
    intro a R κ top h
    rw [← R.ptWord_map_snd κ top, List.map_eq_nil_iff] at h
    rw [h, List.map_nil]
  have hS' := (isTurned_cutCups m δ rfl).isClassOf hS (hP.1.isColouring_lower hκ)
    (hnil _ _ _ hS.1.1) hβ
  have hκ' := hP.1.isColouring_upper hκ
  have hβ' : (T.toTangleB.ptWord (fun p => κ (p + (0, 0, S.height))) false).map Prod.fst =
      endFlags m δ := (congrArg (List.map Prod.fst) (hP.1.ptWord_mid κ)).trans hβ
  have hT' : (turn T fun p => κ (p + (0, 0, S.height))).HasEnds (turnedWord m δ) [] := by
    refine ⟨(faceWord_turn hκ' false).trans ?_, (faceWord_turn hκ' true).trans ?_⟩
    · rw [hβ', ← zipWith_endFlags]
      exact congrArg _ hT.1.1
    · rw [hnil _ _ _ hT.1.2]
      rfl
  refine ⟨FramedHom.mk _ hT', turn P κ, ⟨_, T, _, hT, hκ', hβ', hnil _ _ _ hT.1.2,
    FramedHom.isClassOf_mk _ _⟩, ?_, ?_⟩
  · obtain ⟨D, hD⟩ : ∃ D : FramedHom [] (cutWord m), D = cutCups m := ⟨_, rfl⟩
    rw [← hD, ← FramedHom.stacking.comp_assoc, cutCups_comp_turnPairs m δ hD]
    exact FramedHom.stacking.isClassOf_comp hS' (FramedHom.isClassOf_mk _ hT')
      (isProduct_turn hP hκ)
  · have e : (turn P κ).circleFramedLink = reorient P.circleFramedLink δ := by
      have h : ∀ j t, negParam (κ (P.circle j 0)) (t / (2 * Real.pi)) =
          Link.flip (δ j) t / (2 * Real.pi) := by
        intro j t
        rw [hκδ j _ (mem_range_self 0)]
        cases δ j
        · rfl
        · exact (neg_div _ _).symm
      exact Knot.FramedLink.ext' (fun j t => congrArg (P.circle j) (h j t))
        fun j t => congrArg (P.circleFrame j) (h j t)
    exact e ▸ isotopicB_reorient hL δ

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {γ : F ⟶ F}

/-- **The number of a framed link of the sphere** is the same for all framed links of space that
present it and for all their cuts, at a point of the coend that the antipode fixes. -/
theorem linkNumber_eq_of_presentsSphereLink (hγ : TensorCat.IsDualCoendAntipode (𝟭 C) F i γ)
    {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≫ γ = Λ) {f f' : FT.of (cutWord m) ⟶ FT.of []}
    {K K' : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    {L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hK : K.PresentsSphereLink L) (hK' : K'.PresentsSphereLink L) (h : IsCutTangle f K)
    (h' : IsCutTangle f' K') {Φ Φ' : BraidRep.tensorPow F m ⟶ 𝟙_ C}
    (hΦ : IsInducedMorphism hθ (𝟭 C) hγ.1 h Φ) (hΦ' : IsInducedMorphism hθ (𝟭 C) hγ.1 h' Φ') :
    linkNumber hθ (𝟭 C) hΦ Λ = linkNumber hθ (𝟭 C) hΦ' Λ := by
  obtain ⟨σ, σ', ε, ε', e⟩ := exists_isotopicB_of_presentsSphereLink hK hK'
  obtain ⟨g, P, hg, hP, eP⟩ := exists_turned_cut h fun i => ε (σ.symm i)
  obtain ⟨g', P', hg', hP', eP'⟩ := exists_turned_cut h' fun i => ε' (σ'.symm i)
  have c : IsCut f := ⟨h.1, h.2.1⟩
  have c' : IsCut f' := ⟨h'.1, h'.2.1⟩
  rw [linkNumber_eq_cutNumber hθ hγ.1 h hΦ, linkNumber_eq_cutNumber hθ hγ.1 h' hΦ',
    ← cutNumber_turned hθ hγ hΛ c hg, ← cutNumber_turned hθ hγ hΛ c' hg']
  refine eq_of_cutCups_comp_eq (isExchangeable_cutNumber hθ hγ.1 Λ) (c.turned hg) (c'.turned hg')
    (hP.eq (hP'.of_freeEndIsotopic (freeEndIsotopic_of_equivalent ?_)))
  rw [reorient_reindex, reorient_reindex] at e
  exact eP'.equivalent.trans ((Knot.FramedLink.equivalent_reindex _ σ').trans
    (e.symm.equivalent.trans ((Knot.FramedLink.equivalent_reindex _ σ).symm.trans
      eP.symm.equivalent)))

end FurtherTheory
