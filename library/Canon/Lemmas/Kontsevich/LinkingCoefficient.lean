/-
The chord between two circles in degree one of the Kontsevich integral and the linking number.
-/
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.Kontsevich.Combinatorial.Assembly
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnLinking
import Canon.Lemmas.StrandChord.HorizontalKZ

/-!
# The linking number in degree one of the Kontsevich integral

The coefficient of a chord between two circles in degree one of the Kontsevich integral of a link
is their linking number: in the combinatorial integral of a diagram every crossing of the two
components gives half of its sign, and deframing and connected sums with series that begin with `1`
keep this coefficient.

## Main definitions

* `ChordDiagram.feetValue g`: the functional `g` of the numbers of feet on the circles.
* `Aarhus.crossValue a b`: the functional of the chords from the circle `a` to the circle `b`.

## Main results

* `Aarhus.feetValue_toFramed_finalIntegral_one`: the linking number in degree one.
-/

open scoped Manifold

noncomputable section

open Jacobi Finset

namespace ChordDiagram

variable {k : ℕ} (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The linear map that sends a chord diagram to the value of `g` at the numbers of feet on its
circles. -/
def feetValue (g : (Fin k → ℕ) → V) : Space R k →ₗ[R] V :=
  LinearMap.liftQOrZero (fourTerm R k)
    (Finsupp.linearCombination R fun D : OnCircles k => D.lift fun w => g fun c => (w c).length)

/-- The value of `feetValue` at a Gauss code. -/
theorem feetValue_ofWords (g : (Fin k → ℕ) → V) {w : Fin k → List ℕ} (hw : IsCode w) :
    feetValue R g (Space.ofWords R w) = g fun c => (w c).length := by
  have hmk : ∀ {w : Fin k → List ℕ} (hw : IsCode w),
      (OnCircles.mk w hw).lift (fun w => g fun c => (w c).length) = g fun c => (w c).length := by
    intro w hw
    exact OnCircles.lift_mk (fun w => g fun c => (w c).length) (fun v r _ => by simp)
      (fun v f _ _ => by simp) hw
  have hins : ∀ (w : Fin k → List ℕ) (d : Fin k) (i : ℕ), i < (w d).length → ∀ b,
      (fun c => (insertAfter w d i b c).length) = fun c => (insertAt w d i b c).length := by
    intro w d i hi b
    funext c
    unfold insertAfter insertAt
    by_cases hc : c = d
    · subst hc
      rw [Function.update_self, Function.update_self,
        List.length_insertIdx_of_le_length (Nat.succ_le_of_lt hi),
        List.length_insertIdx_of_le_length hi.le]
    · rw [Function.update_of_ne hc, Function.update_of_ne hc]
  have hker : fourTerm R k ≤ LinearMap.ker (Finsupp.linearCombination R
      fun D : OnCircles k => D.lift fun w => g fun c => (w c).length) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨v, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    rw [hmk, hmk, hmk, hmk, hins v c₁ i₁ (List.getElem?_eq_some_iff.mp h₁).1,
      hins v c₂ i₂ (List.getElem?_eq_some_iff.mp h₂).1]
    abel
  rw [Space.ofWords_of_isCode R hw]
  have h : feetValue R g (Space.of R (OnCircles.mk w hw))
      = Finsupp.linearCombination R (fun D : OnCircles k => D.lift fun w => g fun c => (w c).length)
          (Finsupp.single (OnCircles.mk w hw) (1 : R)) :=
    LinearMap.liftQOrZero_mk hker _
  rw [h, Finsupp.linearCombination_single, one_smul, hmk]

/-- Deframing does not change the coefficient of a chord between two circles. -/
theorem feetValue_deframe {g : (Fin k → ℕ) → V} (hg : ∀ ν : Fin k → ℕ, (∃ c, 2 ≤ ν c) → g ν = 0)
    (x : Space R k) : feetValue R g (deframe R k x) = feetValue R g x := by
  refine LinearMap.congr_fun (f := (feetValue R g).comp (deframe R k)) ?_ x
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [LinearMap.comp_apply, deframe_of, OnCircles.isolateSum_mk _ hw, map_sum,
    ← Space.ofWords_of_isCode R hw, feetValue_ofWords R g hw]
  by_cases hs : selfLetters w = ∅
  · rw [hs, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul,
      isolate_empty, feetValue_ofWords R g hw]
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hs
    obtain ⟨c, hc⟩ := mem_selfLetters.1 ha
    have h0 : ∀ v : Fin k → List ℕ, (v c).count a = 2 → g (fun c => (v c).length) = 0 := fun v hv =>
      hg _ ⟨c, hv ▸ List.count_le_length⟩
    rw [h0 w hc]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hcount : ∀ c' b, (isolate w S c').count b = (w c').count b := fun c' b =>
      count_isolate (fun x hx _ hc' => count_eq_two_of_mem_selfLetters (hw.count_flat_le x)
        (Finset.mem_powerset.mp hS hx) hc') c' b
    have hS' : IsCode (isolate w S) := hw.of_count_eq hcount
    rw [map_smul, feetValue_ofWords R g hS', h0 _ ((hcount c a).trans hc), smul_zero]

/-- A connected sum with a series that begins with `1` keeps the coefficient of a chord between
two circles. -/
theorem feetValue_connectedSum_one {g : (Fin k → ℕ) → V}
    (hg : ∀ (i : Fin k) (ν : Fin k → ℕ), (∀ c, c ≠ i → ν c = 0) → g ν = 0)
    {a : Space.Completed R 1} {x : Space.Completed R k} (ha : (a 0 : Space R 1) = 1)
    (hx : (x 0 : Space R k) = Space.ofWords R fun _ => []) (i : Fin k) :
    feetValue R g (Space.Completed.connectedSum i a x 1 : Space R k)
      = feetValue R g (x 1 : Space R k) := by
  have hempty : IsCode (fun _ : Fin k => ([] : List ℕ)) := fun _ _ ha => absurd ha List.not_mem_nil
  have h : (feetValue R g).comp
      ((Space.connectedSum i).flip (Space.ofWords R fun _ => [])) = 0 := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨u, hu, rfl⟩ := D.exists_mk
    rw [LinearMap.comp_apply, LinearMap.flip_apply, Space.ofWords_of_isCode R hempty,
      Space.connectedSum_of_mk, feetValue_ofWords R g (hu.sumWords i hempty), LinearMap.zero_apply]
    refine hg i _ fun c hc => ?_
    rw [sumWords, spliceWords, prependAt_of_ne _ hc, List.map_nil, List.length_nil]
  rw [Space.Completed.connectedSum_apply, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_add, ha, Space.one_eq_of,
    Space.connectedSum_of_empty, hx, show feetValue R g (Space.connectedSum i
      (a (0 + 1) : Space R 1) (Space.ofWords R fun _ => [])) = 0 from LinearMap.congr_fun h _,
    add_zero]

/-- Connected sums with series that begin with `1` along the circles of a list keep the
coefficient of a chord between two circles. -/
theorem feetValue_foldr_connectedSum_one {g : (Fin k → ℕ) → V}
    (hg : ∀ (i : Fin k) (ν : Fin k → ℕ), (∀ c, c ≠ i → ν c = 0) → g ν = 0)
    {a : Fin k → Space.Completed R 1} {x : Space.Completed R k}
    (ha : ∀ i, (a i 0 : Space R 1) = 1)
    (hx : (x 0 : Space R k) = Space.ofWords R fun _ => []) (l : List (Fin k)) :
    ((l.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x) 0 : Space R k)
        = Space.ofWords R (fun _ => []) ∧
      feetValue R g ((l.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x) 1 : Space R k)
        = feetValue R g (x 1 : Space R k) := by
  induction l with
  | nil => exact ⟨hx, rfl⟩
  | cons i l ih =>
    refine ⟨Space.Completed.connectedSum_apply_zero_of_one (ha i) ih.1 i, ?_⟩
    rw [List.foldr_cons, feetValue_connectedSum_one R hg (ha i) ih.1 i, ih.2]

end ChordDiagram

namespace Aarhus

open Kontsevich StrandChord StrandChord.CompletedChordAlgebra
open GradedCompletion (component)

variable {m : ℕ}

/-- The functional that is `1` at the numbers of feet of a chord from `a` to `b`. -/
def crossValue (a b : Fin m) (ν : Fin m → ℕ) : ℂ :=
  if ν = TangleSpace.chordFeet a b then 1 else 0

theorem crossValue_eq_zero_of_two_le {a b : Fin m} (hab : a ≠ b) (ν : Fin m → ℕ)
    (h : ∃ c, 2 ≤ ν c) : crossValue a b ν = 0 := by
  obtain ⟨c, hc⟩ := h
  refine if_neg fun e => ?_
  rw [e, TangleSpace.chordFeet] at hc
  split_ifs at hc <;> omega

theorem crossValue_eq_zero_of_only {a b : Fin m} (hab : a ≠ b) (i : Fin m) (ν : Fin m → ℕ)
    (h : ∀ c, c ≠ i → ν c = 0) : crossValue a b ν = 0 := by
  refine if_neg fun e => ?_
  by_cases ha : a = i
  · have := h b fun e' => hab (ha.trans e'.symm)
    rw [e, TangleSpace.chordFeet] at this
    simp at this
  · have := h a ha
    rw [e, TangleSpace.chordFeet] at this
    simp at this

variable {k : ℕ} {D : ParenthesizedDiagram k} {Φ : CompletedChordAlgebra ℂ (Fin 3)}

/-- In degree one the level `j` gives half of its contribution to the crossings of two different
components to the coefficient of a chord between them. -/
theorem feetValue_closures_glue_levelValue
    (h0 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 0 Φ = 1)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0) {a b : Fin k} (hab : a ≠ b)
    (j : Fin D.levels.length) :
    ChordDiagram.feetValue ℂ (crossValue a b)
        (ChordAlgebra.closures ℂ D.componentOf D.strandsAlong
          (ChordAlgebra.glue ℂ (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
            (component (ChordAlgebra.degreePart ℂ D.Strand) 1 (D.levelValue Φ j)))) =
      algebraMap ℚ ℂ ((D.mixedSign a b j D.levels[j] : ℚ) / 2) := by
  rw [ParenthesizedDiagram.levelValue, component_pull]
  suffices key : ∀ l, D.levels[j] = l →
      ChordDiagram.feetValue ℂ (crossValue a b)
          (ChordAlgebra.closures ℂ D.componentOf D.strandsAlong
            (ChordAlgebra.glue ℂ (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
              (ChordAlgebra.pull ℂ (fun s : D.Strand =>
                  if h : s.1.1 = (j : ℕ) ∧ s.1.2 < l.width then some ⟨s.1.2, h.2⟩ else none)
                (component (ChordAlgebra.degreePart ℂ (Fin l.width)) 1 (Level.Shape.value Φ l))))) =
        algebraMap ℚ ℂ ((D.mixedSign a b j l : ℚ) / 2) from key _ rfl
  intro l hl
  cases l with
  | @crossing pos t i hi =>
    obtain ⟨hw, ha, hb⟩ := D.crossing_points hl
    obtain ⟨f, hf⟩ :
        ∃ f : D.Strand → Option (Fin (Level.Shape.crossing pos t i (hi := hi)).width),
          f = fun s : D.Strand =>
            if h : s.1.1 = (j : ℕ) ∧ s.1.2 < (Level.Shape.crossing pos t i (hi := hi)).width then
              some ⟨s.1.2, h.2⟩ else none := ⟨_, rfl⟩
    have hfil : ∀ (q : ℕ) (hq : q < (Level.Shape.crossing pos t i (hi := hi)).width)
        (hmem : ((j : ℕ), q) ∈ Level.cutPoints D.dirs D.levels.length),
        (Finset.univ.filter fun s : D.Strand => f s = some ⟨q, hq⟩) = {⟨((j : ℕ), q), hmem⟩} := by
      intro q hq hmem
      ext s
      rw [Finset.mem_filter, Finset.mem_singleton, hf]
      refine ⟨fun hs => ?_, fun hs => ⟨Finset.mem_univ _, ?_⟩⟩
      · have hs' := hs.2
        dsimp only at hs'
        split_ifs at hs' with h
        exact Subtype.ext (Prod.ext h.1 (Fin.mk.inj (Option.some.inj hs')))
      · subst hs
        dsimp only
        rw [dif_pos ⟨rfl, hq⟩]
    have hne : (⟨i, by omega⟩ : Fin (Level.Shape.crossing pos t i (hi := hi)).width) ≠
        ⟨i + 1, hw⟩ := by simp [Fin.ext_iff]
    have hst : (⟨((j : ℕ), i), ha⟩ : D.Strand) ≠ ⟨((j : ℕ), i + 1), hb⟩ := by
      simp [Subtype.ext_iff]
    have hval : component
        (ChordAlgebra.degreePart ℂ (Fin (Level.Shape.crossing pos t i (hi := hi)).width)) 1
          (Level.Shape.value Φ (.crossing pos t i (hi := hi))) =
          algebraMap ℚ ℂ (if pos then 2⁻¹ else -2⁻¹) •
            ChordAlgebra.of ℂ _ (Diagram.chord ⟨i, by omega⟩ ⟨i + 1, hw⟩) := by
      simp only [Level.Shape.value, dif_pos hw]
      cases pos
      · show component _ 1 (GradedCompletion.exp (-halfChord ℂ _ _)) = _
        rw [GradedCompletion.component_one_exp, map_neg, component_halfChord, if_pos rfl,
          if_neg Bool.false_ne_true, map_neg, neg_smul]
      · exact component_one_rMatrix ℂ _ _
    set s : D.Strand := ⟨((j : ℕ), i), ha⟩
    set s' : D.Strand := ⟨((j : ℕ), i + 1), hb⟩
    have hcode : ChordDiagram.IsCode fun c : Fin k => List.replicate
        ((if D.componentOf s = c then 1 else 0) + if D.componentOf s' = c then 1 else 0) 0 := by
      intro c x hx
      obtain rfl := (List.mem_replicate.1 hx).2
      simp [Finset.sum_add_distrib]
    have hiff : crossValue a b (fun c : Fin k => (List.replicate ((if D.componentOf s = c then 1
          else 0) + if D.componentOf s' = c then 1 else 0) 0).length)
        = if (D.componentOf s = a ∧ D.componentOf s' = b) ∨
            (D.componentOf s = b ∧ D.componentOf s' = a) then 1 else 0 := by
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · have ea := congrFun e a
        have eb := congrFun e b
        simp only [List.length_replicate, TangleSpace.chordFeet, hab, hab.symm, if_true,
          if_false] at ea eb
        split_ifs at ea eb <;> omega
      · funext c
        rw [List.length_replicate, TangleSpace.chordFeet]
        rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 e2 <;> simp only [eq_comm, add_comm]
    rw [← hf, hval, map_smul, map_smul, map_smul, map_smul, ChordAlgebra.pull_of_chord ℂ f hne,
      hfil i (by omega) ha, hfil (i + 1) hw hb, Finset.sum_singleton, Finset.sum_singleton,
      ChordAlgebra.glue_of_chord_keep ℂ _ hst, map_zsmul, map_zsmul,
      ChordAlgebra.closures_of_chord ℂ D.mem_strandsAlong_iff D.nodup_strandsAlong hst,
      ChordDiagram.feetValue_ofWords ℂ _ hcode, hiff]
    simp only [ParenthesizedDiagram.mixedSign, D.componentOf_eq_iff]
    by_cases hc : (((j : ℕ), i) ∈ D.walk a ∧ ((j : ℕ), i + 1) ∈ D.walk b) ∨
        (((j : ℕ), i) ∈ D.walk b ∧ ((j : ℕ), i + 1) ∈ D.walk a)
    · rw [if_pos hc, if_pos hc]
      cases pos <;> by_cases hr : D.isUp ((j : ℕ), i) = D.isUp ((j : ℕ), i + 1) <;>
        simp [s, s', hr, div_eq_mul_inv]
    · rw [if_neg hc, if_neg hc]
      simp
  | @cap t i hi =>
    rw [ParenthesizedDiagram.component_one_value_eq_zero h0 h1 (.cap t i (hi := hi)) (by simp)]
    simp [ParenthesizedDiagram.mixedSign]
  | @cup t i hi =>
    rw [ParenthesizedDiagram.component_one_value_eq_zero h0 h1 (.cup t i (hi := hi)) (by simp)]
    simp [ParenthesizedDiagram.mixedSign]
  | @move rev t i A B C hi =>
    rw [ParenthesizedDiagram.component_one_value_eq_zero h0 h1 (.move rev t i A B C (hi := hi))
      (by simp)]
    simp [ParenthesizedDiagram.mixedSign]

/-- **The linking number in degree one**: the coefficient of a chord between two components in
degree one of the final Kontsevich integral of a link is their linking number. -/
theorem feetValue_toFramed_finalIntegral_one
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) {a b : Fin k} (hab : a ≠ b) :
    ((framedIntegral.toFramed (finalIntegral L.toLink)) 0 : ChordDiagram.Space ℂ k)
        = ChordDiagram.Space.ofWords ℂ (fun _ => []) ∧
      ChordDiagram.feetValue ℂ (crossValue a b)
          ((framedIntegral.toFramed (finalIntegral L.toLink)) 1 : ChordDiagram.Space ℂ k)
        = (L.toLink.linkingNumber a b : ℂ) := by
  obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_presents L
  have hΦ : IsAssociator ℂ kzAssociator := kzAssociator_isAssociator
  have h0 := hΦ.component_zero
  have h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 kzAssociator = 0 := by
    rw [← toCompleted_horizontalKZAssociator, CompletedHorizontalAlgebra.component_toCompleted,
      component_one_horizontalKZAssociator]
  set N := D.normalizedCombinatorialIntegral kzAssociator
  have hlift : ∀ d, ((framedIntegral.toFramed (finalIntegral L.toLink)) d : ChordDiagram.Space ℂ k)
      = ChordDiagram.deframe ℂ k (N d : ChordDiagram.Space ℂ k) := fun d => by
    rw [← hD.toReduced_normalized_eq_finalIntegral hΦ]
    exact ChordDiagram.unframedSection_toReduced ℂ (N d : ChordDiagram.Space ℂ k)
  have hempty : ChordDiagram.IsCode (fun _ : Fin k => ([] : List ℕ)) :=
    fun _ _ ha => absurd ha List.not_mem_nil
  have hν0 : ∀ c, ((Ring.inverse (ParenthesizedDiagram.humpValue kzAssociator) ^ D.numMaxima c) 0
      : ChordDiagram.Space ℂ 1) = 1 := fun c =>
    ChordDiagram.Space.Completed.pow_apply_zero (ChordDiagram.Space.Completed.ringInverse_apply_zero
      (ParenthesizedDiagram.humpValue_apply_zero h0)) _
  obtain ⟨hN0, hN1⟩ := ChordDiagram.feetValue_foldr_connectedSum_one ℂ
    (crossValue_eq_zero_of_only hab) hν0 (D.combinatorialIntegral_apply_zero h0) (List.finRange k)
  constructor
  · rw [hlift, show (N 0 : ChordDiagram.Space ℂ k) = _ from hN0,
      ChordDiagram.Space.ofWords_of_isCode ℂ hempty, ChordDiagram.deframe_of,
      ChordDiagram.OnCircles.isolateSum_mk_of_selfLetters_eq_empty]
    ext x
    simp [ChordDiagram.mem_selfLetters]
  · rw [hlift, ChordDiagram.feetValue_deframe ℂ (crossValue_eq_zero_of_two_le hab),
      show ChordDiagram.feetValue ℂ (crossValue a b) (N 1 : ChordDiagram.Space ℂ k) = _ from hN1]
    show ChordDiagram.feetValue ℂ (crossValue a b)
      (ChordAlgebra.closures ℂ D.componentOf D.strandsAlong _) = _
    rw [ParenthesizedDiagram.composite, component_glue,
      GradedCompletion.component_one_list_prod (D.component_zero_prod_levelValue h0),
      List.map_ofFn, List.sum_ofFn, map_sum, map_sum, map_sum]
    refine (Finset.sum_congr rfl fun j _ => feetValue_closures_glue_levelValue h0 h1 hab j).trans ?_
    rw [← map_sum, ← Finset.sum_div, ← Int.cast_sum, ← List.sum_ofFn]
    change algebraMap ℚ ℂ ((D.mixedWrithe a b : ℚ) / 2) = _
    rw [hD.mixedWrithe_eq_two_mul_linkingNumber hab]
    simp

end Aarhus

end
