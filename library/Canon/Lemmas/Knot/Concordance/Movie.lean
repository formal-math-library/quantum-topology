/-
The movie of a concordance.
-/
import Canon.Lemmas.Knot.Concordance.GenericHeight
import Canon.Lemmas.Knot.Concordance.AnnulusSlicing
import Canon.Lemmas.Knot.Concordance.Birth
import Canon.Lemmas.Knot.Concordance.Death
import Canon.Lemmas.Knot.Concordance.Saddle
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Knot.ConcordanceOffPoint

/-!
# The movie of a concordance

A concordance between two knots of `ℝ³` whose height is a Morse function with distinct critical
values is cut into slabs with at most one critical point each.  Every level has a level link and
a plane diagram of it, and consecutive diagrams differ by a step of a movie of plane diagrams:
Reidemeister moves, a birth, a death or a saddle.

## Main results

* `Knot.IsSlabMap.exists_planeStep`, `Knot.IsConcordance.exists_planeStep`: the step of a slab,
  for a slab map and for a concordance.
* `Knot.Concordant.exists_planeMovie`: concordant knots have plane diagrams joined by a movie
  whose surface is connected and has Euler characteristic zero.
* `Knot.Concordant.exists_planeMovie_sphere`: the same for concordant knots of the 3-sphere.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot

variable {K₀ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}

/-- Two diagrams of isotopic links are related by isotopies of the plane that keep the numbering
of the curves and oriented Reidemeister moves. -/
theorem _root_.Diagram.PlaneDiagram.IsDiagramOf.numberedEquivalent {n : ℕ}
    {D D' : Diagram.PlaneDiagram n}
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsDiagramOf L)
    (hD' : D'.IsDiagramOf L') (h : L.IsotopicB L') : D.NumberedEquivalentWithin Set.univ D' := by
  obtain ⟨M, hM, hDM⟩ := hD
  obtain ⟨M', hM', hDM'⟩ := hD'
  exact Diagram.numberedEquivalent_of_isotopic hDM hDM' ((hM.symm.trans h).trans hM')

/-- A level link of the map `F` at the height `h` together with a plane diagram of it. -/
structure LevelDiagram (F : ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)) × ℝ) (h : ℝ) where
  /-- The number of components. -/
  n : ℕ
  /-- The link. -/
  link : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n
  /-- The lifts of the components to the parameter plane. -/
  lift : Fin n → ℝ → ℝ × ℝ
  /-- The diagram. -/
  diagram : Diagram.PlaneDiagram n
  isLevelLink : IsLevelLink F h link lift
  isDiagramOf : diagram.IsDiagramOf link

open Classical in
/-- **The step of a slab.**  Let the slab `a ≤ height ≤ b` of a slab map, inside its set of
heights, contain exactly one critical point `c` up to deck translations, which is
nondegenerate, or no critical point, and then let `c` be any point which is not critical.
Every level link at `a` with a diagram is joined to a level link at `b` with a diagram by a
step of a movie: a birth at a minimum, a death at a maximum, a saddle at a saddle point and
Reidemeister moves otherwise.  Components related by the step are joined inside the slab, and
every component is related to one of the other level, except a component joined to the maximum
or to the minimum. -/
theorem IsSlabMap.exists_planeStep {S : Set ℝ} (hF : IsSlabMap F S) {a b : ℝ} (hab : a < b)
    (habS : Icc a b ⊆ S) (c : ℝ × ℝ)
    (hcrit : (fderiv ℝ (fun p => (F p).2) c = 0 ∧
        Function.Injective (fderiv ℝ (fderiv ℝ fun p => (F p).2) c) ∧ (F c).2 ∈ Ioo a b ∧
        ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc a b → ∃ k : ℤ, p = c + deck k) ∨
      (fderiv ℝ (fun p => (F p).2) c ≠ 0 ∧
        ∀ p, (F p).2 ∈ Icc a b → fderiv ℝ (fun p => (F p).2) p ≠ 0))
    (X : LevelDiagram F a) :
    ∃ (Y : LevelDiagram F b) (st : Diagram.PlaneStep ⟨X.n, X.diagram⟩ ⟨Y.n, Y.diagram⟩),
      st.euler = (if IsSaddleAt (fun p => (F p).2) c then -1
        else if IsMinAt (fun p => (F p).2) c ∨ IsMaxAt (fun p => (F p).2) c then 1 else 0) ∧
      (∀ i j, st.Rel i j → SlabJoined (fun p => (F p).2) a b (X.lift i 0) (Y.lift j 0)) ∧
      (∀ i, (∃ j, st.Rel i j) ∨ (IsMaxAt (fun p => (F p).2) c ∧
        SlabJoined (fun p => (F p).2) a b c (X.lift i 0))) ∧
      ∀ j, (∃ i, st.Rel i j) ∨ (IsMinAt (fun p => (F p).2) c ∧
        SlabJoined (fun p => (F p).2) a b c (Y.lift j 0)) := by
  obtain ⟨n, L, γ, D₀, hL, hD₀⟩ := X
  rcases hcrit with ⟨hc, hnd, hcab, huniq⟩ | ⟨hcreg, hreg⟩
  · rcases isMinAt_or_isMaxAt_or_isSaddleAt hF.isAnnulusHeight.contDiff hc hnd with
      hmin | hmax | hsad
    · -- a minimum: a birth
      obtain ⟨L', γ', D, D', x, r, hL', hD, hD', hbirth, hj, hjc⟩ :=
        hF.exists_birth habS hmin hcab.1 hcab.2 huniq hL
      refine ⟨⟨n + 1, L', γ', D', hL', hD'⟩, Diagram.PlaneStep.birth (Fin.last n) x r
        (hD₀.numberedEquivalent hD (Link.IsotopicB.refl L)) hbirth
        (Relation.EqvGen.refl _), ?_, ?_, ?_, ?_⟩
      · rw [if_neg fun h : IsSaddleAt _ c => h.not_isMinAt hmin, if_pos (Or.inl hmin)]
        rfl
      · intro i j hij
        change j = (Fin.last n).succAbove i at hij
        subst hij
        rw [Fin.succAbove_last]
        exact hj i
      · intro i
        exact Or.inl ⟨(Fin.last n).succAbove i, rfl⟩
      · intro j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
        · exact Or.inl ⟨i, (Fin.succAbove_last_apply i).symm⟩
        · exact Or.inr ⟨hmin, hjc⟩
    · -- a maximum: a death
      obtain ⟨n', hm, j₀, L', γ', D, D', x, r, hL', hD', hD, hbirth, hj, hjc⟩ :=
        hF.exists_death habS hmax hcab.1 hcab.2 huniq hL
      subst hm
      refine ⟨⟨n', L', γ', D, hL', hD⟩, Diagram.PlaneStep.death j₀ x r
        (hD₀.numberedEquivalent hD' (Link.IsotopicB.refl L)) hbirth
        (Relation.EqvGen.refl _), ?_, ?_, ?_, ?_⟩
      · rw [if_neg fun h : IsSaddleAt _ c => h.not_isMaxAt hmax, if_pos (Or.inr hmax)]
        rfl
      · intro i j hij
        change i = j₀.succAbove j at hij
        subst hij
        exact hj j
      · intro i
        rcases eq_or_ne i j₀ with rfl | hi
        · exact Or.inr ⟨hmax, hjc⟩
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          exact Or.inl ⟨j, rfl⟩
      · intro j
        exact Or.inl ⟨j₀.succAbove j, rfl⟩
    · -- a saddle
      obtain ⟨n', L', γ', D, D', x, r, hL', hD, hD', hsaddle, hj⟩ :=
        hF.exists_saddle habS hsad hnd hcab.1 hcab.2 huniq hL
      refine ⟨⟨n', L', γ', D', hL', hD'⟩, Diagram.PlaneStep.saddle x r
        (hD₀.numberedEquivalent hD (Link.IsotopicB.refl L)) hsaddle
        (Relation.EqvGen.refl _), ?_, ?_, ?_, ?_⟩
      · rw [if_pos hsad]
        rfl
      · intro i j hij
        exact hj i j hij
      · intro i
        rcases hsaddle with h | h
        · exact Or.inl (h.exists_sharesBranchOff_left i)
        · obtain ⟨j, hj'⟩ := h.exists_sharesBranchOff_right i
          exact Or.inl ⟨j, hj'.symm⟩
      · intro j
        rcases hsaddle with h | h
        · exact Or.inl (h.exists_sharesBranchOff_right j)
        · obtain ⟨i, hi⟩ := h.exists_sharesBranchOff_left j
          exact Or.inl ⟨i, hi.symm⟩
  · -- no critical point: Reidemeister moves
    obtain ⟨L', γ', hL', hiso, hpath⟩ :=
      hL.exists_isLevelLink_of_regular hF hab.le habS hreg
    refine ⟨⟨n, L', γ', D₀, hL', hD₀.of_isotopic hiso⟩,
      Diagram.PlaneStep.chain (Relation.EqvGen.refl _), ?_, ?_, ?_, ?_⟩
    · rw [if_neg fun h : IsSaddleAt _ c => hcreg h.1,
        if_neg fun h : IsMinAt _ c ∨ IsMaxAt _ c => h.elim (fun h => hcreg h.1)
          fun h => hcreg h.1]
      rfl
    · intro i j hij
      change i = j at hij
      subst hij
      obtain ⟨δ, hδ, hδab, h0, h1⟩ := hpath i 0
      exact ⟨δ, hδ, hδab, h0, 0, by rw [h1, deck_zero, add_zero]⟩
    · intro i
      exact Or.inl ⟨i, rfl⟩
    · intro j
      exact Or.inl ⟨j, rfl⟩

open Classical in
/-- **The step of a slab.**  Let the slab `a ≤ height ≤ b` of a concordance with Morse height
contain exactly one critical point `c` up to deck translations, or let the height have no
critical point at all.  Every level link at `a` with a diagram is joined to a level link at `b`
with a diagram by a step of a movie: a birth at a minimum, a death at a maximum, a saddle at a
saddle point and Reidemeister moves otherwise.  Components related by the step are joined
inside the slab, and every component is related to one of the other level, except a component
joined to the maximum or to the minimum. -/
theorem IsConcordance.exists_planeStep (hF : IsConcordance K₀ K₁ F)
    (hM : IsMorseHeight fun p => (F p).2) {a b : ℝ} (hab : a < b) (c : ℝ × ℝ)
    (hcrit : (fderiv ℝ (fun p => (F p).2) c = 0 ∧ (F c).2 ∈ Ioo a b ∧
        ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc a b → ∃ k : ℤ, p = c + deck k) ∨
      ∀ p, fderiv ℝ (fun p => (F p).2) p ≠ 0)
    (X : LevelDiagram F a) :
    ∃ (Y : LevelDiagram F b) (st : Diagram.PlaneStep ⟨X.n, X.diagram⟩ ⟨Y.n, Y.diagram⟩),
      st.euler = (if IsSaddleAt (fun p => (F p).2) c then -1
        else if IsMinAt (fun p => (F p).2) c ∨ IsMaxAt (fun p => (F p).2) c then 1 else 0) ∧
      (∀ i j, st.Rel i j → SlabJoined (fun p => (F p).2) a b (X.lift i 0) (Y.lift j 0)) ∧
      (∀ i, (∃ j, st.Rel i j) ∨ (IsMaxAt (fun p => (F p).2) c ∧
        SlabJoined (fun p => (F p).2) a b c (X.lift i 0))) ∧
      ∀ j, (∃ i, st.Rel i j) ∨ (IsMinAt (fun p => (F p).2) c ∧
        SlabJoined (fun p => (F p).2) a b c (Y.lift j 0)) :=
  hF.isSlabMap.exists_planeStep hab (subset_univ _) c
    (hcrit.imp (fun h => ⟨h.1, hM.nondegenerate c h.1, h.2.1, h.2.2⟩)
      fun h => ⟨h c, fun p _ => h p⟩) X

/-- A level link with one component at the height of the top knot is isotopic to the top knot,
so its diagram is a diagram of the top knot. -/
theorem IsConcordance.exists_diagram_top (hF : IsConcordance K₀ K₁ F) {h : ℝ} (hh : h = 1)
    (Y : LevelDiagram F h) :
    ∃ D₁ : Diagram.PlaneDiagram 1, (⟨Y.n, Y.diagram⟩ : Diagram.PlaneLevel) = ⟨1, D₁⟩ ∧
      D₁.IsDiagramOf K₁ := by
  subst hh
  obtain ⟨n, L, γ, D, hL, hD⟩ := Y
  obtain ⟨e, hiso, -⟩ :=
    IsLevelLink.exists_equiv_isotopic hF.isSlabMap (mem_univ _) hL hF.isLevelLink_one
  have hn : n = 1 := by simpa using (Fintype.card_congr e).symm
  subst hn
  refine ⟨D, rfl, hD.of_isotopic ?_⟩
  have he : L.sublink e.toEmbedding = L := by
    ext i t
    have : e i = i := Subsingleton.elim _ _
    simp [Link.sublink, this]
  rwa [he] at hiso

open Classical in
/-- A count: if minima, maxima and saddles exclude each other and the minima and maxima are as
many as the saddles, the signed count of the events vanishes. -/
theorem sum_euler_eq_zero {N : ℕ} {m x s : Fin N → Prop} (hmx : ∀ i, m i → ¬ x i)
    (hsm : ∀ i, s i → ¬ m i) (hsx : ∀ i, s i → ¬ x i)
    (h : Nat.card {i // m i} + Nat.card {i // x i} = Nat.card {i // s i}) :
    ∑ i, (if s i then (-1 : ℤ) else if m i ∨ x i then 1 else 0) = 0 := by
  have h1 : ∀ i, (if s i then (-1 : ℤ) else if m i ∨ x i then 1 else 0) =
      (if m i then 1 else 0) + (if x i then 1 else 0) - (if s i then 1 else 0) := by
    intro i
    by_cases hs : s i
    · simp [hs, hsm i hs, hsx i hs]
    · by_cases hm : m i
      · simp [hs, hm, hmx i hm]
      · by_cases hx : x i <;> simp [hs, hm, hx]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have h2 := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at h2
  linarith

/-- (PZ) **The movie of a concordance.**  Concordant knots of `ℝ³` have plane diagrams which
are the first and the last level of a movie of plane diagrams whose surface has Euler
characteristic zero and is connected. -/
theorem Concordant.exists_planeMovie (h : Concordant K₀ K₁) :
    ∃ (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1),
      M.level 0 = ⟨1, D₀⟩ ∧ M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₀.IsDiagramOf K₀ ∧
      D₁.IsDiagramOf K₁ ∧ M.euler = 0 ∧ M.IsConnected := by
  classical
  obtain ⟨F, hF, hM⟩ := h.exists_isMorseHeight
  obtain ⟨N, t, c, hmono, ht0, htN, -, hcrit, hcount, hG⟩ := hF.exists_slicing hM
  obtain ⟨D₀, hD₀⟩ := K₀.exists_isDiagramOf
  -- the step of every slab
  have hstep : ∀ (i : Fin N) (X : LevelDiagram F (t i.castSucc)),
      ∃ (Y : LevelDiagram F (t i.succ))
        (st : Diagram.PlaneStep ⟨X.n, X.diagram⟩ ⟨Y.n, Y.diagram⟩),
        st.euler = (if IsSaddleAt (fun p => (F p).2) (c i) then -1
          else if IsMinAt (fun p => (F p).2) (c i) ∨ IsMaxAt (fun p => (F p).2) (c i) then 1
          else 0) ∧
        (∀ a b, st.Rel a b → SlabJoined (fun p => (F p).2) (t i.castSucc) (t i.succ)
          (X.lift a 0) (Y.lift b 0)) ∧
        (∀ a, (∃ b, st.Rel a b) ∨ (IsMaxAt (fun p => (F p).2) (c i) ∧
          SlabJoined (fun p => (F p).2) (t i.castSucc) (t i.succ) (c i) (X.lift a 0))) ∧
        ∀ b, (∃ a, st.Rel a b) ∨ (IsMinAt (fun p => (F p).2) (c i) ∧
          SlabJoined (fun p => (F p).2) (t i.castSucc) (t i.succ) (c i) (Y.lift b 0)) := by
    intro i X
    refine hF.exists_planeStep hM (hmono (Fin.castSucc_lt_succ (i := i))) (c i) ?_ X
    rcases hcrit with h | ⟨-, h⟩
    · exact Or.inl (h i)
    · exact Or.inr h
  choose next stp hstp using hstep
  -- the levels, by recursion
  let base : LevelDiagram F (t 0) :=
    ⟨1, K₀, fun _ s => (s, 0), D₀, ht0 ▸ hF.isLevelLink_zero, hD₀⟩
  let seq : ∀ i : Fin (N + 1), LevelDiagram F (t i) :=
    Fin.induction (motive := fun i => LevelDiagram F (t i)) base next
  let M : Diagram.PlaneMovie :=
    ⟨N, fun i => ⟨(seq i).n, (seq i).diagram⟩, fun i => stp i (seq i.castSucc)⟩
  obtain ⟨D₁, hD₁, hD₁K⟩ := hF.exists_diagram_top htN (seq (Fin.last N))
  refine ⟨M, D₀, D₁, rfl, hD₁, hD₀, hD₁K, ?_, ?_⟩
  · -- the Euler characteristic
    have he : ∀ i, (M.step i).euler = (if IsSaddleAt (fun p => (F p).2) (c i) then -1
        else if IsMinAt (fun p => (F p).2) (c i) ∨ IsMaxAt (fun p => (F p).2) (c i) then 1
        else 0) := fun i => (hstp i (seq i.castSucc)).1
    rw [Diagram.PlaneMovie.euler]
    simp only [he]
    exact sum_euler_eq_zero (fun i h => h.not_isMaxAt) (fun i h => h.not_isMinAt)
      (fun i h => h.not_isMaxAt) hcount
  · -- connectedness
    refine Diagram.PlaneMovie.isConnected_of_level_zero rfl fun S hS h0 => ?_
    exact hG (fun i => (seq i).n) (fun i => (seq i).link) (fun i => (seq i).lift)
      (fun i => (seq i).isLevelLink) (fun i => (M.step i).Rel)
      (fun i a b hab => (hstp i (seq i.castSucc)).2.1 a b hab)
      (fun i a => (hstp i (seq i.castSucc)).2.2.1 a)
      (fun i b => (hstp i (seq i.castSucc)).2.2.2 b) S hS h0

/-- **The movie of a concordance in the 3-sphere.**  Concordant knots of the 3-sphere are
isotopic to the images, under the inverse stereographic projection, of two knots of `ℝ³` with
plane diagrams which are the first and the last level of a movie of plane diagrams whose surface
has Euler characteristic zero and is connected. -/
theorem Concordant.exists_planeMovie_sphere
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Concordant K K') :
    ∃ (k k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1),
      K.IsotopicB k.toSphere ∧ K'.IsotopicB k'.toSphere ∧ M.level 0 = ⟨1, D₀⟩ ∧
      M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₀.IsDiagramOf k ∧ D₁.IsDiagramOf k' ∧
      M.euler = 0 ∧ M.IsConnected := by
  obtain ⟨k, k', hk, hk', hc⟩ := h.exists_concordant_toSphere
  obtain ⟨M, D₀, D₁, h0, h1, hD₀, hD₁, he, hconn⟩ := hc.exists_planeMovie
  exact ⟨k, k', M, D₀, D₁, hk, hk', h0, h1, hD₀, hD₁, he, hconn⟩

end Knot
