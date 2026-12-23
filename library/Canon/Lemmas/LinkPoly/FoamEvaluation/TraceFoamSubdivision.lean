/-
Dual families do not see subdivisions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamWebColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamTransfer

/-!
# Subdivisions and dual families

The straight foams between a web and a subdivision carry the colourings to each other, so one of the
two has dual families as soon as the other has.

* `GlFoam.IsSubdivision.carriesColourings_down`, `GlFoam.IsSubdivision.carriesColourings_up`: the
  two foams.
* `GlFoam.IsSubdivision.hasDualFamilies_iff`, `GlFoam.IsSubdivision.hasIntegralSplitting_iff`: dual
  families and integral splittings.
-/

namespace GlFoam

open Triangulation FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges} {rev : Bool}

/-- A segment whose two ends are vertices of a triangle at an outer level is under its fan. -/
theorem fan_of_ends {t : Fin (subdivisionSize Γ Γ')} {k k' : Fin 3} {x y : ℝ × ℝ} :
    (∀ e : Fin Γ.numEdges, s(x, y) = s(Γ.tail e, Γ.head e) →
      subdivisionVertex Γ Γ' parent rev t k = (x, subdivisionLevel rev 0) →
      subdivisionVertex Γ Γ' parent rev t k' = (y, subdivisionLevel rev 0) →
      ∃ j, t = subdivisionCell Γ Γ' (.inl (e, j))) ∧
    ∀ f : Fin Γ'.numEdges, s(x, y) = s(Γ'.tail f, Γ'.head f) →
      subdivisionVertex Γ Γ' parent rev t k = (x, subdivisionLevel rev 3) →
      subdivisionVertex Γ Γ' parent rev t k' = (y, subdivisionLevel rev 3) →
      ∃ j, t = subdivisionCell Γ Γ' (.inr (.inl (f, j))) := by
  obtain ⟨hinj, hmids⟩ := subdivisionLevel_ne (rev := rev)
  constructor
  · intro e he hk hk'
    obtain ⟨⟨a, j⟩, rfl⟩ := (exists_fan_of_level (l := 0) (congrArg Prod.snd hk)).1 rfl
    have hend : ∀ {l : Fin 3} {z : ℝ × ℝ}, subdivisionVertex Γ Γ' parent rev
        (subdivisionLowerFan Γ Γ' (a, j)) l = (z, subdivisionLevel rev 0) →
        z = Γ.tail a ∨ z = Γ.head a := fun {l z} hl => by
      rw [subdivisionLowerFan, subdivisionVertex_cell] at hl
      obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := (fan_ends Γ rev a).2 <;> fin_cases j <;> fin_cases l <;>
        simp [rimTail, rimHead, cellFan, fanApex, hinj.eq_iff, (hmids 0).1.symm, h₁, h₂] at hl <;>
        simp [hl]
    suffices a = e by exact ⟨j, by rw [← this]; rfl⟩
    have hxy : x ≠ y := fun h => Γ.tail_ne_head e (by
      subst h
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [← h1, ← h2])
    refine Γ.eq_of_ends (Eq.trans ?_ he)
    rw [Sym2.eq_iff]
    rcases hend hk with h1 | h1 <;> rcases hend hk' with h2 | h2
    exacts [absurd (h1.trans h2.symm) hxy, Or.inl ⟨h1.symm, h2.symm⟩, Or.inr ⟨h2.symm, h1.symm⟩,
      absurd (h1.trans h2.symm) hxy]
  · intro e he hk hk'
    obtain ⟨⟨a, j⟩, rfl⟩ := (exists_fan_of_level (l := 3) (congrArg Prod.snd hk)).2 rfl
    have hend : ∀ {l : Fin 3} {z : ℝ × ℝ}, subdivisionVertex Γ Γ' parent rev
        (subdivisionUpperFan Γ Γ' (a, j)) l = (z, subdivisionLevel rev 3) →
        z = Γ'.tail a ∨ z = Γ'.head a := fun {l z} hl => by
      rw [subdivisionUpperFan, subdivisionVertex_cell] at hl
      obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := (fan_ends Γ' rev a).2 <;> fin_cases j <;> fin_cases l <;>
        simp [rimTail, rimHead, cellFan, fanApex, hinj.eq_iff, (hmids 3).2.2.symm, h₁, h₂] at hl <;>
        simp [hl]
    suffices a = e by exact ⟨j, by rw [← this]; rfl⟩
    have hxy : x ≠ y := fun h => Γ'.tail_ne_head e (by
      subst h
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [← h1, ← h2])
    refine Γ'.eq_of_ends (Eq.trans ?_ he)
    rw [Sym2.eq_iff]
    rcases hend hk with h1 | h1 <;> rcases hend hk' with h2 | h2
    exacts [absurd (h1.trans h2.symm) hxy, Or.inl ⟨h1.symm, h2.symm⟩, Or.inr ⟨h2.symm, h1.symm⟩,
      absurd (h1.trans h2.symm) hxy]

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

/-- The pigments of the straight foam from the web over the two webs. -/
theorem downFoam_pigments (c : Colouring N h.downFoam.toFoam) :
    (∀ u, c.pigments (subdivisionCell Γ Γ' u) =
      h.downFoam.bottomPigments c (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u))) ∧
    h.downFoam.topPigments c = h.downFoam.bottomPigments c ∘ parent := by
  have hz : subdivisionLevel false 0 = 0 ∧ subdivisionLevel false 3 = 1 := by
    norm_num [subdivisionLevel]
  have hlow : ∀ e, h.downFoam.bottomPigments c e =
      c.pigments (subdivisionCell Γ Γ' (.inl (e, 0))) := fun e => by
    obtain ⟨t₀, t₁, -⟩ := h.downFoam.bottomSide_spec e
    obtain ⟨j, hj⟩ := (fan_of_ends (parent := parent) (rev := false)
      (k := (h.downFoam.bottomSide e).2) (k' := (h.downFoam.bottomSide e).2 + 1)).1 e Sym2.eq_swap
      (t₀.trans (congrArg _ hz.1.symm)) (t₁.trans (congrArg _ hz.1.symm))
    exact (congrArg c.pigments hj).trans (h.straight_pigments (rev := false) c _)
  have hall : ∀ u, c.pigments (subdivisionCell Γ Γ' u) =
      h.downFoam.bottomPigments c (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u)) := fun u =>
    (h.straight_pigments (rev := false) c u).trans (hlow _).symm
  refine ⟨hall, funext fun f => ?_⟩
  obtain ⟨t₀, t₁, -⟩ := h.downFoam.topSide_spec f
  obtain ⟨j, hj⟩ := (fan_of_ends (parent := parent) (rev := false)
    (k := (h.downFoam.topSide f).2) (k' := (h.downFoam.topSide f).2 + 1)).2 f rfl
    (t₀.trans (congrArg _ hz.2.symm)) (t₁.trans (congrArg _ hz.2.symm))
  exact (congrArg c.pigments hj).trans (hall _)

/-- The pigments of the straight foam back to the web over the two webs. -/
theorem upFoam_pigments (c : Colouring N h.upFoam.toFoam) :
    (∀ u, c.pigments (subdivisionCell Γ Γ' u) =
      h.upFoam.topPigments c (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u))) ∧
    h.upFoam.bottomPigments c = h.upFoam.topPigments c ∘ parent := by
  have hz : subdivisionLevel true 3 = 0 ∧ subdivisionLevel true 0 = 1 := by
    norm_num [subdivisionLevel]
  have hlow : ∀ e, h.upFoam.topPigments c e =
      c.pigments (subdivisionCell Γ Γ' (.inl (e, 0))) := fun e => by
    obtain ⟨t₀, t₁, -⟩ := h.upFoam.topSide_spec e
    obtain ⟨j, hj⟩ := (fan_of_ends (parent := parent) (rev := true)
      (k := (h.upFoam.topSide e).2) (k' := (h.upFoam.topSide e).2 + 1)).1 e rfl
      (t₀.trans (congrArg _ hz.2.symm)) (t₁.trans (congrArg _ hz.2.symm))
    exact (congrArg c.pigments hj).trans (h.straight_pigments (rev := true) c _)
  have hall : ∀ u, c.pigments (subdivisionCell Γ Γ' u) =
      h.upFoam.topPigments c (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u)) := fun u =>
    (h.straight_pigments (rev := true) c u).trans (hlow _).symm
  refine ⟨hall, funext fun f => ?_⟩
  obtain ⟨t₀, t₁, -⟩ := h.upFoam.bottomSide_spec f
  obtain ⟨j, hj⟩ := (fan_of_ends (parent := parent) (rev := true)
    (k := (h.upFoam.bottomSide f).2) (k' := (h.upFoam.bottomSide f).2 + 1)).2 f Sym2.eq_swap
    (t₀.trans (congrArg _ hz.1.symm)) (t₁.trans (congrArg _ hz.1.symm))
  exact (congrArg c.pigments hj).trans (hall _)

omit h in
/-- Colourings with the same pigments on the triangles are equal. -/
theorem colouring_ext {α : Type} [DecidableEq α] {F : Foam α} {c c' : Colouring N F}
    (hc : ∀ t, c.pigments t = c'.pigments t) : c = c' :=
  Subtype.ext (funext fun f => Quot.inductionOn f hc)

/-- The labelling of a subdivision by a colouring of the web is a colouring. -/
theorem isColouring_comp {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) :
    Γ'.IsColouring (γ ∘ parent) := by
  refine ⟨fun f => (hγ.1 _).trans (h.thickness_eq f).symm, fun f g hne e => ?_,
    fun f g hne e => ?_, fun p i => ?_⟩
  · by_cases hp : parent f = parent g
    · exact absurd (h.head_unique hp e) hne
    · have hmem := h.mem_ends_of_parent_ne hp (right_mem_segment ℝ _ _)
        (e ▸ right_mem_segment ℝ (Γ'.tail g) _)
      have hends : Γ.tail (parent f) = Γ'.head f ∨ Γ.head (parent f) = Γ'.head f := by
        rcases hmem.1 with h' | h'
        exacts [Or.inl h'.symm, Or.inr (Set.mem_singleton_iff.1 h').symm]
      exact hγ.2.1 _ _ hp
        (((h.ends_role hends f).2 rfl).trans ((h.ends_role hends g).2 e.symm).symm)
  · by_cases hp : parent f = parent g
    · exact absurd (h.tail_unique hp e) hne
    · have hmem := h.mem_ends_of_parent_ne hp (left_mem_segment ℝ _ _)
        (e ▸ left_mem_segment ℝ _ (Γ'.head g))
      have hends : Γ.tail (parent f) = Γ'.tail f ∨ Γ.head (parent f) = Γ'.tail f := by
        rcases hmem.1 with h' | h'
        exacts [Or.inl h'.symm, Or.inr (Set.mem_singleton_iff.1 h').symm]
      exact hγ.2.2.1 _ _ hp
        (((h.ends_role hends f).1 rfl).trans ((h.ends_role hends g).1 e.symm).symm)
  · constructor <;> rintro ⟨f, hf, hi⟩
    · by_cases he : Γ.head (parent f) = p
      · obtain ⟨e, he', hi'⟩ := (hγ.2.2.2 p i).1 ⟨_, he, hi⟩
        obtain ⟨g, hg, hg'⟩ := h.exists_first e
        exact ⟨g, hg'.trans he', by simpa [hg] using hi'⟩
      · obtain ⟨g, hg, hg'⟩ := h.exists_tail_eq f fun e => he (e.symm.trans hf)
        exact ⟨g, hg'.trans hf, by simpa [hg] using hi⟩
    · by_cases he : Γ.tail (parent f) = p
      · obtain ⟨e, he', hi'⟩ := (hγ.2.2.2 p i).2 ⟨_, he, hi⟩
        obtain ⟨g, hg, hg'⟩ := h.exists_last e
        exact ⟨g, hg'.trans he', by simpa [hg] using hi'⟩
      · obtain ⟨g, hg, hg'⟩ := h.exists_head_eq f fun e => he (e.symm.trans hf)
        exact ⟨g, hg'.trans hf, by simpa [hg] using hi⟩

/-- The straight foam to a subdivision carries the colourings. -/
theorem carriesColourings_down :
    CarriesColourings (N := N) h.downFoam fun γ => γ ∘ parent where
  top_eq c := (h.downFoam_pigments c).2
  eq_of_bottom c c' e := colouring_ext fun t => by
    obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    exact ((h.downFoam_pigments c).1 u).trans
      ((congrFun e _).trans ((h.downFoam_pigments c').1 u).symm)
  exists_bottom γ hγ := by
    obtain ⟨c, hc⟩ := h.exists_straight_colouring (rev := false) hγ (h.isColouring_comp hγ)
    exact ⟨c, funext fun e => ((h.downFoam_pigments c).1 (.inl (e, 0))).symm.trans (hc _)⟩
  eulerChar_eq_zero c i j := by
    have hγ := h.downFoam.isColouring_bottomPigments c
    exact h.eulerChar_straight_bichrome (rev := false) c hγ (h.isColouring_comp hγ)
      (h.downFoam_pigments c).1 i j
  decoration_eq_one _ := rfl

/-- The straight foam back from a subdivision carries the colourings. -/
theorem carriesColourings_up : CarriesColourings (N := N) h.upFoam h.pushforward where
  top_eq c := by
    rw [(h.upFoam_pigments c).2, h.pushforward_pullback]
  eq_of_bottom c c' e := by
    rw [(h.upFoam_pigments c).2, (h.upFoam_pigments c').2] at e
    have ht : h.upFoam.topPigments c = h.upFoam.topPigments c' := by
      rw [← h.pushforward_pullback (h.upFoam.topPigments c), e, h.pushforward_pullback]
    refine colouring_ext fun t => ?_
    obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    exact ((h.upFoam_pigments c).1 u).trans
      ((congrFun ht _).trans ((h.upFoam_pigments c').1 u).symm)
  exists_bottom γ' hγ' := by
    have hγ := h.isColouring_pushforward hγ'
    obtain ⟨c, hc⟩ := h.exists_straight_colouring (rev := true) hγ (h.isColouring_comp hγ)
    refine ⟨c, ?_⟩
    rw [(h.upFoam_pigments c).2, show h.upFoam.topPigments c = h.pushforward γ' from
      funext fun e => ((h.upFoam_pigments c).1 (.inl (e, 0))).symm.trans (hc _)]
    exact h.pullback_pushforward hγ'
  eulerChar_eq_zero c i j := by
    have hγ := h.upFoam.isColouring_topPigments c
    exact h.eulerChar_straight_bichrome (rev := true) c hγ (h.isColouring_comp hγ)
      (h.upFoam_pigments c).1 i j
  decoration_eq_one _ := rfl

/-- **Subdividing a web keeps dual families.** -/
theorem hasDualFamilies_iff (N : ℕ) : HasDualFamilies N Γ ↔ HasDualFamilies N Γ' :=
  h.carriesColourings_down.hasDualFamilies_iff h.carriesColourings_up
    (fun γ _ => h.pushforward_pullback γ) (fun _ hγ' => h.pullback_pushforward hγ')
    fun γ _ => h.colouringDegree_pullback γ

/-- **Subdividing a web keeps integral splittings.** -/
theorem hasIntegralSplitting_iff (N : ℕ) : HasIntegralSplitting N Γ ↔ HasIntegralSplitting N Γ' :=
  h.carriesColourings_down.hasIntegralSplitting_iff h.carriesColourings_up
    (fun γ _ => h.pushforward_pullback γ) (fun _ hγ' => h.pullback_pushforward hγ')
    fun γ _ => h.colouringDegree_pullback γ

end IsSubdivision

end GlFoam
