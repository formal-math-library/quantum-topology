/-
Maps of a third move out of a digon and into one, and to and from three thick edges.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.ReidemeisterUnique
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdChain
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdIntegers
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdLocal

/-!
# Digons and three thick edges in a third move

A digon is two copies of one thick edge, the part of the section and that of the step up, and three
thick edges hold one such copy.  By degree, what goes out of a digon loses the first copy, and what
goes into one misses the other.  Between three thick edges and one, a map is told by that copy:
beyond it, the pigments of all three strands are different, and the degree is too small for them.

* `FoamCat.comp_section_eq_zero`, `FoamCat.retraction_comp_eq_zero`: **digons.**
* `FoamCat.eq_zero_of_triple`, `FoamCat.eq_zero_to_triple`: **three thick edges.**
* `KhovanovStudies.LasagnaBraid.IsThirdDifference.apply_sec`,
  `KhovanovStudies.LasagnaBraid.IsThirdDifference.ret_apply`: the same for differences of two maps of a
  third move.

This file contains lemmas and a helper definition only.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner FloerLinks.ThirdMove
open FloerLinks FloerLinks.Sweep FloerLinks.Locality KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- Two neighbours have one pigment, below or above: the last two or the first two. -/
def Meets {C : Type*} (l : Bool) (w : Fin 13 → C) : Prop :=
  bif l then w 1 = w 2 ∨ w 8 = w 9 else w 0 = w 1 ∨ w 7 = w 8

/-- The rim tells whether two neighbours meet. -/
theorem SameRim.meets {C : Type*} {l : Bool} {w w' : Fin 13 → C} (h : SameRim w w')
    (hw : Meets l w) : Meets l w' := by
  obtain ⟨h₀, h₁, h₂, h₇, h₈, h₉⟩ := h
  cases l <;> simpa only [Meets, cond_true, cond_false, h₀, h₁, h₂, h₇, h₈, h₉] using hw

/-- Where two neighbours have one pigment, the rim tells the strands of three thick edges. -/
theorem Runs.eq_of_sameRim {C : Type*} {l : Bool} {v w w' : Fin 13 → C} (h : Runs l .abc w)
    (h' : Runs l .abc w') (r : SameRim v w) (r' : SameRim v w') (hv : Meets l v) : w = w' := by
  have e : w 3 = w' 3 → w 4 = w' 4 → w 5 = w' 5 → w 6 = w' 6 → w 10 = w' 10 → w 11 = w' 11 →
      w 12 = w' 12 → w = w' := fun h₃ h₄ h₅ h₆ h₁₀ h₁₁ h₁₂ => by
    obtain ⟨h₀, h₁, h₂, h₇, h₈, h₉⟩ := r
    obtain ⟨k₀, k₁, k₂, k₇, k₈, k₉⟩ := r'
    funext i
    fin_cases i <;> first | assumption | simp_all
  have m : ∀ i, BraidCorner.abc.mask i = 1 := by decide
  cases l
  · rw [runs_iff.2] at h h'
    simp only [Crosses, m, one_ne_zero, forall_const, IsEmpty.forall_iff, true_and] at h h'
    obtain ⟨h₀, h₁, h₂, h₇, h₈, h₉⟩ := r
    obtain ⟨k₀, k₁, k₂, k₇, k₈, k₉⟩ := r'
    change v 0 = v 1 ∨ v 7 = v 8 at hv
    apply e <;> grind
  · rw [runs_iff.1] at h h'
    simp only [Crosses, m, one_ne_zero, forall_const, IsEmpty.forall_iff, true_and] at h h'
    obtain ⟨h₀, h₁, h₂, h₇, h₈, h₉⟩ := r
    obtain ⟨k₀, k₁, k₂, k₇, k₈, k₉⟩ := r'
    change v 1 = v 2 ∨ v 8 = v 9 at hv
    apply e <;> grind

variable {P : Placed} {o : Fin P.m → Fin 2} {l l' : Bool} {x y : BraidCorner}

/-- To agree outside is symmetric. -/
theorem _root_.FloerLinks.Locality.SameOuterColours.symm {U : Set (ℝ × ℝ)} {Γ Δ : PlaneWeb}
    {γ : Fin Γ.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    (h : SameOuterColours U γ δ) : SameOuterColours U δ γ := fun e e' he ht hh =>
  (h e' e (by rwa [RootValue.LeavesDisc, ht, hh]) ht.symm hh.symm).symm

/-- Colourings that agree outside agree on the rim. -/
theorem sameRim_of_outside
    {γ : {γ // γ ∈ (P.E.resolution (placedState P l o x)).colourings N}}
    {δ : {γ // γ ∈ (P.E.resolution (placedState P l' o y)).colourings N}}
    (h : SameOuterColours disc γ.1 δ.1) : SameRim (cornerStrands γ) (cornerStrands δ) := by
  have := strands_eq_of_outside (x := ⟨_, γ⟩) (y := ⟨_, δ⟩) h
  simpa [SameRim, cornerStrands] using this

/-- Where two neighbours have one pigment, three thick edges have one colouring at most. -/
theorem eq_of_meets {γ : {γ // γ ∈ (P.E.resolution (placedState P l' o x)).colourings N}}
    {ε ε' : {γ // γ ∈ (P.E.resolution (placedState P l o .abc)).colourings N}}
    (h : SameOuterColours disc γ.1 ε.1) (h' : SameOuterColours disc γ.1 ε'.1)
    (hw : Meets l (cornerStrands γ)) : ε = ε' := by
  have e := eq_of_strands (x := ⟨_, ε⟩) (y := ⟨_, ε'⟩) rfl
    (FurtherTheory.sameOuterColours_trans (agreeOutside_placed P)
      (sameOuter_placedState P l l' o .abc x) h.symm h')
    ((runs_cornerStrands ε).eq_of_sameRim (runs_cornerStrands ε') (sameRim_of_outside h)
      (sameRim_of_outside h') hw)
  exact eq_of_heq (Sigma.mk.inj e).2

/-- Where two neighbours have one pigment, three thick edges are like one, and the ways between have
entries. -/
theorem entries_ne_zero_of_meets
    {γ : {γ // γ ∈ (P.E.resolution (placedState P l o .a)).colourings N}}
    {ε : {γ // γ ∈ (P.E.resolution (placedState P l o .abc)).colourings N}}
    (h : SameOuterColours disc γ.1 ε.1) (hw : Meets l (cornerStrands γ)) :
    mapEntries ((placedCube P N l o).up (show IsDrop 1 .abc .ac by decide) ∘ₗ
        (placedCube P N l o).sec) γ ε ≠ 0 ∧
      mapEntries ((placedCube P N l o).ret ∘ₗ
        (placedCube P N l o).down (show IsDrop 1 .abc .ac by decide)) ε γ ≠ 0 := by
  classical
  have e : ((placedCube P N l o).ret ∘ₗ
      (placedCube P N l o).down (show IsDrop 1 .abc .ac by decide)) ∘ₗ
        ((placedCube P N l o).up (show IsDrop 1 .abc .ac by decide) ∘ₗ (placedCube P N l o).sec) =
      (-1 : ℤ) • LinearMap.id := LinearMap.ext fun p => by
    rw [LinearMap.smul_apply, neg_one_zsmul]
    exact (placedCube P N l o).detour p
  have key := congrFun (congrFun (congrArg mapEntries e) γ) γ
  rw [mapEntries_comp, Matrix.mul_apply, Finset.sum_eq_single ε (fun ε' _ hε' => ?_) (by simp),
    mapEntries_zsmul, mapEntries_id, Matrix.smul_apply, Matrix.one_apply_eq] at key
  · rw [← mul_ne_zero_iff, key]
    simp
  · have t := (hasTerms_up (N := N) l (show IsDrop 1 .abc .ac by decide)).comp
      (hasTerms_middleMaps l).1
    refine mul_eq_zero_of_left (by_contra fun hne => hε' ?_) _
    exact eq_of_meets (sameOuterColours_of_mapEntries_ne_zero t hne) h hw

/-! ### Digons -/

/-- The corners that are not rigid. -/
theorem isRigid_or : ∀ x : BraidCorner, IsRigid x ∨ x = .ac ∨ x = .abc := by
  unfold IsRigid
  decide

/-- The section is lost by what goes out of a digon. -/
theorem comp_section_eq_zero {y : BraidCorner} (hy : y ≠ .abc)
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .ac →ₗ[SymPoly N ℤ] PlacedSpace P N false o y}
    (hφ : IsGradedPart true false (BraidCorner.ac.height - y.height) φ) (P : Placed)
    (o : Fin P.m → Fin 2) : φ P o ∘ₗ (placedCube P N true o).sec = 0 := by
  have g := hφ.comp (isGradedPart_middleMaps (N := N) (l := true)).1
  have ha : IsRigid .a := .inr (by decide)
  rcases isRigid_or y with hy' | rfl | rfl
  · exact g.eq_zero_of_lt ha hy' (by simp only [BraidCorner.height]; omega) P o
  · have r := ((isGradedPart_middleMaps (N := N) (l := false)).2.comp g).eq_zero_of_lt ha ha
      (by decide) P o
    have s := (isGradedPart_step (N := N) (l := false) (show IsDrop 2 .ac .a by decide)).1.comp g
    have t := (isGradedPart_turn (N := N) (l := false)).1.comp s
    have d := firstLast_eq_zero t rfl P o
    refine LinearMap.ext fun p => (placedCube P N false o).eq_zero _ ?_ (LinearMap.congr_fun r p)
    rw [← (placedCube P N false o).turnBack_turn_apply ((placedCube P N false o).down _ _)]
    exact (congrArg _ (LinearMap.congr_fun d p)).trans (map_zero _)
  · exact absurd rfl hy

/-- The retraction leaves nothing of what goes into a digon. -/
theorem retraction_comp_eq_zero {x : BraidCorner} (hx : x ≠ .abc)
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o x →ₗ[SymPoly N ℤ] PlacedSpace P N false o .ac}
    (hφ : IsGradedPart true false (x.height - BraidCorner.ac.height) φ) (P : Placed)
    (o : Fin P.m → Fin 2) : (placedCube P N false o).ret ∘ₗ φ P o = 0 := by
  have g := (isGradedPart_middleMaps (N := N) (l := false)).2.comp hφ
  have ha : IsRigid .a := .inr (by decide)
  rcases isRigid_or x with hx' | rfl | rfl
  · exact g.eq_zero_of_lt hx' ha (by simp only [BraidCorner.height]; omega) P o
  · have s := g.comp (isGradedPart_step (N := N) (l := true) (show IsDrop 2 .ac .a by decide)).2
    have t := (isGradedPart_turn (N := N) (l := false)).1.comp s
    have d := firstLast_eq_zero t rfl P o
    refine (placedCube P N true o).eq_zero_of_up (fun p => ?_) fun p => ?_
    · have e := LinearMap.congr_fun (comp_section_eq_zero hx hφ P o) p
      exact (congrArg (placedCube P N false o).ret e).trans (map_zero _)
    · have e := congrArg (placedCube P N false o).turnBack (LinearMap.congr_fun d p)
      exact ((placedCube P N false o).turnBack_turn_apply _).symm.trans (e.trans (map_zero _))
  · exact absurd rfl hx

/-! ### Three thick edges -/

section Triple

variable {D : DrawnDiagram} {r : D.State}

/-- A map from three thick edges that kills the part with one has no entries where two neighbours
have one pigment. -/
theorem mapEntries_comp_eq_zero_of_meets
    {σ : ∀ (P : Placed) o, PlacedSpace P N l o .a →ₗ[SymPoly N ℤ] PlacedSpace P N l o .abc}
    (hσ : HasTerms fun P o => σ P o)
    {φ : PlacedSpace P N l o .abc →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r)}
    (h : φ ∘ₗ (placedCube P N l o).up (show IsDrop 1 .abc .ac by decide) ∘ₗ
      (placedCube P N l o).sec = 0)
    {γ : {γ // γ ∈ (P.E.resolution (placedState P l o .a)).colourings N}}
    (hw : Meets l (cornerStrands γ)) (δ) : mapEntries (φ ∘ₗ σ P o) γ δ = 0 := by
  classical
  by_contra hne
  rw [mapEntries_comp, Matrix.mul_apply] at hne
  obtain ⟨ε, -, hε⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have ho := sameOuterColours_of_mapEntries_ne_zero hσ (left_ne_zero_of_mul hε)
  have t := (hasTerms_up (N := N) l (show IsDrop 1 .abc .ac by decide)).comp
    (hasTerms_middleMaps l).1
  have e := congrFun (congrFun (congrArg mapEntries h) γ) δ
  rw [mapEntries_comp, mapEntries_zero, Matrix.mul_apply, Finset.sum_eq_single ε
    (fun ε' _ hε' => mul_eq_zero_of_left (by_contra fun hne => hε' (eq_of_meets
      (sameOuterColours_of_mapEntries_ne_zero t hne) ho hw)) _) (by simp)] at e
  exact mul_ne_zero (entries_ne_zero_of_meets ho hw).1 (right_ne_zero_of_mul hε) e

/-- A map to three thick edges that misses the part with one has none either. -/
theorem comp_mapEntries_eq_zero_of_meets
    {σ : ∀ (P : Placed) o, PlacedSpace P N l o .abc →ₗ[SymPoly N ℤ] PlacedSpace P N l o .a}
    (hσ : HasTerms fun P o => σ P o)
    {φ : ∀ (P : Placed) o, PlacedSpace P N l' o x →ₗ[SymPoly N ℤ] PlacedSpace P N l o .abc}
    (hφ : HasTerms fun P o => φ P o)
    (h : ((placedCube P N l o).ret ∘ₗ
      (placedCube P N l o).down (show IsDrop 1 .abc .ac by decide)) ∘ₗ φ P o = 0)
    {γ : {γ // γ ∈ (P.E.resolution (placedState P l' o x)).colourings N}}
    (hw : Meets l (cornerStrands γ)) (δ) : mapEntries (σ P o ∘ₗ φ P o) γ δ = 0 := by
  classical
  by_contra hne
  rw [mapEntries_comp, Matrix.mul_apply] at hne
  obtain ⟨ε, -, hε⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have ho := sameOuterColours_of_mapEntries_ne_zero hφ (left_ne_zero_of_mul hε)
  have e := congrFun (congrFun (congrArg mapEntries h) γ) δ
  rw [mapEntries_comp, mapEntries_zero, Matrix.mul_apply, Finset.sum_eq_single ε
    (fun ε' _ hε' => mul_eq_zero_of_left (by_contra fun hne => hε' (eq_of_meets
      (sameOuterColours_of_mapEntries_ne_zero hφ hne) ho hw)) _) (by simp)] at e
  have hδ := (sameOuterColours_of_mapEntries_ne_zero hσ (right_ne_zero_of_mul hε)).symm
  exact mul_ne_zero (left_ne_zero_of_mul hε) (entries_ne_zero_of_meets hδ
    ((sameRim_of_outside hδ.symm).meets ((sameRim_of_outside ho).meets hw))).2 e

/-- **A map from three thick edges to one** is zero if it kills the part with one. -/
theorem eq_zero_of_triple
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .abc →ₗ[SymPoly N ℤ] PlacedSpace P N false o .b}
    (hφ : IsGradedPart true false (-2) φ)
    (h : ∀ (P : Placed) o p, φ P o ((placedCube P N true o).up (show IsDrop 1 .abc .ac by decide)
      ((placedCube P N true o).sec p)) = 0) (P : Placed) (o : Fin P.m → Fin 2) : φ P o = 0 := by
  have hd : IsDrop 1 BraidCorner.abc BraidCorner.ac := by decide
  have u := (isGradedPart_step (N := N) (l := true) hd).2.comp
    (isGradedPart_step (N := N) (l := true) (show IsDrop 2 .ac .a by decide)).2
  have hk : ∀ (P : Placed) (o : Fin P.m → Fin 2), φ P o ∘ₗ (placedCube P N true o).up hd ∘ₗ
      (placedCube P N true o).sec = 0 := fun P o => LinearMap.ext (h P o)
  have k := hφ.comp u
  have z := first_eq_zero k rfl (fun P o γ δ hne => by
    by_contra hw
    have hw' : Meets true (cornerStrands γ) := by
      unfold Meets
      tauto
    have e := mapEntries_comp_eq_zero_of_meets u.1 (hk P o) hw' δ
    exact hne e) P o
  have hu : φ P o ∘ₗ (placedCube P N true o).up hd = 0 :=
    (placedCube P N true o).eq_zero_of_up (h P o) fun p => by
      have e := LinearMap.congr_fun z p
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at e
      exact e
  refine (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_comp_up hd hu (fun e => ?_) δ
  rw [runs_iff.1] at hγ
  rw [runs_iff.2] at hδ
  exact (hγ.2.1.2 rfl).1 (e.trans (hγ.2.2.2.1.2.symm.trans (hγ.2.2.2.2.2.symm.trans
    (hr.2.2.2.2.2.trans (hδ.2.2.2.2.2.trans ((hδ.2.2.2.1.1 rfl).2.trans
      ((hδ.2.1.1 rfl).2.trans hr.2.2.1.symm)))))))

/-- **A map from one thick edge to three** is zero if it misses the part with one. -/
theorem eq_zero_to_triple
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .b →ₗ[SymPoly N ℤ] PlacedSpace P N false o .abc}
    (hφ : IsGradedPart true false 2 φ)
    (h : ∀ (P : Placed) o p, (placedCube P N false o).ret ((placedCube P N false o).down
      (show IsDrop 1 .abc .ac by decide) (φ P o p)) = 0) (P : Placed) (o : Fin P.m → Fin 2) :
    φ P o = 0 := by
  have hd : IsDrop 1 BraidCorner.abc BraidCorner.ac := by decide
  have hd' : IsDrop 2 BraidCorner.ac BraidCorner.a := by decide
  have u := (isGradedPart_step (N := N) (l := false) hd').1.comp
    (isGradedPart_step (N := N) (l := false) hd).1
  have hr : ∀ (P : Placed) (o : Fin P.m → Fin 2), ((placedCube P N false o).ret ∘ₗ
      (placedCube P N false o).down hd) ∘ₗ φ P o = 0 := fun P o => LinearMap.ext (h P o)
  have k := (isGradedPart_turn (N := N) (l := false)).1.comp (u.comp hφ)
  have z := second_eq_zero k rfl (fun P o γ δ hne => by
    by_contra hw
    have hw' : Meets false (cornerStrands γ) := by
      unfold Meets
      tauto
    have e := comp_mapEntries_eq_zero_of_meets u.1 hφ.1 (hr P o) hw'
    rw [mapEntries_comp, Matrix.mul_apply] at hne
    exact hne (Finset.sum_eq_zero fun ε _ => mul_eq_zero_of_left (e ε) _)) P o
  have z' := eq_zero_of_injective_comp (Function.LeftInverse.injective
    (placedCube P N false o).turnBack_turn_apply) z
  have hu : (placedCube P N false o).down hd ∘ₗ φ P o = 0 := LinearMap.ext fun p =>
    (placedCube P N false o).eq_zero _ (LinearMap.congr_fun z' p) (h P o p)
  refine (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_down_comp hd hu γ fun e => ?_
  rw [runs_iff.1] at hγ
  rw [runs_iff.2] at hδ
  obtain ⟨hne, q | q⟩ := hδ.2.2.1.2 rfl
  · exact hne (e.trans q.2)
  · exact hne (hδ.1.1.trans (hr.1.symm.trans ((hγ.1.1 rfl).1.symm.trans
      ((hγ.2.2.1.1 rfl).1.symm.trans (hr.2.2.2.1.trans q.1)))))

end Triple

end FoamCat

namespace KhovanovStudies.LasagnaBraid.IsThirdDifference

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {w w' : Fin 3 → Bool} {i j : Fin 3}
  {d : ∀ (P : Placed) o x y, PlacedSpace P N true o x →ₗ[SymPoly N ℤ] PlacedSpace P N false o y}
  (h : IsThirdDifference true w w' i j d) (P : Placed) (o : Fin P.m → Fin 2)

include h

/-- **Out of a digon, by the section,** nothing comes. -/
theorem apply_sec (y : BraidCorner) (p) : d P o .ac y ((placedCube P N true o).sec p) = 0 := by
  have hne : ∀ w w' : Fin 3 → Bool, switchedHeight w .ac ≠ switchedHeight w' .abc := by decide
  by_cases hy : y = .abc
  · subst hy
    rw [h.height P o _ _ (hne w w'), LinearMap.zero_apply]
  · exact LinearMap.congr_fun (comp_section_eq_zero hy (h.isGradedPart .ac y) P o) p

/-- **Into a digon, by the retraction,** nothing goes. -/
theorem ret_apply (x : BraidCorner) (p) : (placedCube P N false o).ret (d P o x .ac p) = 0 := by
  have hne : ∀ w w' : Fin 3 → Bool, switchedHeight w .abc ≠ switchedHeight w' .ac := by decide
  by_cases hx : x = .abc
  · subst hx
    rw [h.height P o _ _ (hne w w'), LinearMap.zero_apply, map_zero]
  · exact LinearMap.congr_fun (retraction_comp_eq_zero hx (h.isGradedPart x .ac) P o) p

end KhovanovStudies.LasagnaBraid.IsThirdDifference
