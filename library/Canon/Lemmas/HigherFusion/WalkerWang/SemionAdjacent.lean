/-
Semion terms of adjacent squares.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.SemionColumn

/-!
# Semion terms of adjacent squares

The loop of the square of the boundary plane at the origin and those of the two squares that stand
on it share nodes, and each is a string that passes the other under or over. Evaluated on the
configuration without strings, the terms give the same in either order.

## Main results

* `HigherFusion.WalkerWang.includeOp_semion_column`: a column in a larger volume.
* `HigherFusion.WalkerWang.semion_adjacent_commute`: the two orders agree.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory Quantum.Lattice

set_option synthInstance.maxSize 2000

variable (P : Plaquette) (Λ : Finset Site)

/-- A flipped labelling differs only on edges of the loop. -/
theorem flipAlong_eq (lab : Edge → ℤˣ) {e : Edge}
    (he : ∀ i, e ≠ endEdge (visit exampleLattice P i).node (visit exampleLattice P i).forth) :
    flipAlong P lab e = lab e := by
  refine if_neg fun h => ?_
  obtain ⟨v, hv, hve⟩ := List.any_eq_true.1 h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
  have key : ∀ S, S = latticeAlong ![1, 2, 3] 1 1 isGoodDirection_example → ∃ i,
      visit S P i = IntVisit.toVisit ((intVisits ![1, 2, 3] P)[j]) := by
    rintro S rfl
    exact ⟨⟨j, hj.trans_eq (loopLength_latticeAlong P).symm⟩, visit_latticeAlong P _ hj⟩
  obtain ⟨i, hi⟩ := key exampleLattice rfl
  refine he i ?_
  rw [hi]
  clear key hi
  -- the visit becomes a variable, or unification would evaluate the list of visits
  generalize (intVisits ![1, 2, 3] P)[j]'hj = w at hve ⊢
  exact (of_decide_eq_true hve).symm

-- unfolding a flipped labelling makes unification evaluate the visits
section

/-- A flipped labelling changes the configuration only at the sites of its plaquette. -/
theorem semionConfig_flipAlong_apply (lab : Edge → ℤˣ) {X : Finset Site} (y : X)
    (hy : (y : Site) ∉ plaquetteSites exampleLattice P) :
    semionConfig (flipAlong P lab) X y = semionConfig lab X y := by
  classical
  obtain ⟨e | x, hyX⟩ := y
  · exact congrArg (Fintype.equivFin (SiteState (signTheory true) (Sum.inl e)))
      (flipAlong_eq P lab fun i hi =>
        hy (by
          change Sum.inl e ∈ _
          rw [hi]
          exact endEdge_mem_plaquetteSites P i (visit_mem_ends (S := exampleLattice) P i).2.1))
  · refine congrArg (Fintype.equivFin (SiteState (signTheory true) (Sum.inr x))) ?_
    change semionState (flipAlong P lab) x = semionState lab x
    obtain ⟨hE, -, -⟩ := orderedEnds_spec (decide (x.1.2.2 = 0))
      ⟨x.2, x.2.isLt.trans_eq (nodeTotal_eq x.1).symm⟩
    have h : ∀ e ∈ exampleLattice.ends x, flipAlong P lab (endEdge x e) = lab (endEdge x e) :=
      fun e he => flipAlong_eq P lab fun i hi => by
        have hn : ∀ i, x ≠ (visit exampleLattice P i).node := fun i hi =>
          hy (by
            change Sum.inr x ∈ _
            rw [hi]
            exact node_mem_plaquetteSites P i)
        rcases eq_visit_of_endEdge_eq P he hi with ⟨hx, -⟩ | ⟨hx, -⟩
        exacts [hn _ hx, hn _ hx]
    rw [ends_exampleLattice, hE] at h
    simp only [semionState, h (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.1 (by simp),
      h (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.2 (by simp)]

open scoped Classical in
/-- A column of a local operator between two configurations in a larger volume, from its column on
its own sites, when the configurations differ only there. -/
theorem includeOp_config_column {X : Finset Site} (hΛ : X ⊆ Λ)
    (A : VolumeOp (localDim (signTheory true)) X) (lab lab₁ : Edge → ℤˣ) (q : ℂ)
    (hlab₁ : ∀ y : Λ, (y : Site) ∉ X → semionConfig lab₁ Λ y = semionConfig lab Λ y)
    (hcol : ∀ a, opMatrix A a (semionConfig lab X) =
      2⁻¹ * ((if a = semionConfig lab X then 1 else 0) +
        q * if a = semionConfig lab₁ X then 1 else 0))
    (a : ∀ y : Λ, Fin (localDim (signTheory true) y)) :
    opMatrix (includeOp hΛ A) a (semionConfig lab Λ) =
      2⁻¹ * ((if a = semionConfig lab Λ then 1 else 0) +
        q * if a = semionConfig lab₁ Λ then 1 else 0) := by
  have hres : ∀ lab', (fun y : X => semionConfig lab' Λ ⟨y, hΛ y.2⟩) = semionConfig lab' X :=
    fun lab' => funext fun _ => rfl
  rw [opMatrix_includeOp, hres]
  by_cases hout : ∀ y : Λ, (y : Site) ∉ X → a y = semionConfig lab Λ y
  · rw [if_pos hout, hcol]
    have key : ∀ lab', (∀ y : Λ, (y : Site) ∉ X → semionConfig lab' Λ y = semionConfig lab Λ y) →
        ((fun y : X => a ⟨y, hΛ y.2⟩) = semionConfig lab' X ↔ a = semionConfig lab' Λ) :=
      fun lab' hlab' => ⟨fun h => funext fun y => by
        by_cases hy : (y : Site) ∈ X
        · exact (congrFun h ⟨y, hy⟩).trans (congrFun (hres lab') ⟨y, hy⟩).symm
        · rw [hout y hy, hlab' y hy],
        fun h => by subst h; exact hres lab'⟩
    rw [if_congr (key lab fun _ _ => rfl) rfl rfl, if_congr (key lab₁ hlab₁) rfl rfl]
  · rw [if_neg hout, if_neg, if_neg]
    · simp
    · rintro rfl; exact hout hlab₁
    · rintro rfl; exact hout fun _ _ => rfl

open scoped Classical in
/-- A column of a semion plaquette term in a larger volume, from its column on its own sites. -/
theorem includeOp_semion_column (hΛ : plaquetteSites exampleLattice P ⊆ Λ) (lab : Edge → ℤˣ)
    (q : ℂ)
    (hcol : ∀ a, opMatrix (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) P) a
        (semionConfig lab _) = 2⁻¹ * ((if a = semionConfig lab _ then 1 else 0) +
          q * if a = semionConfig (flipAlong P lab) _ then 1 else 0))
    (a : ∀ y : Λ, Fin (localDim (signTheory true) y)) :
    opMatrix (includeOp hΛ (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) P))
        a (semionConfig lab Λ) =
      2⁻¹ * ((if a = semionConfig lab Λ then 1 else 0) +
        q * if a = semionConfig (flipAlong P lab) Λ then 1 else 0) :=
  includeOp_config_column Λ hΛ _ lab (flipAlong P lab) q
    (fun y hy => semionConfig_flipAlong_apply P lab y hy) hcol a

end

/-- The square of the boundary plane at the origin. -/
abbrev planeSquare : Plaquette :=
  ((0, 0, 0), 2)

/-- Two squares whose columns multiply to the same phase, with labellings of the loops that
commute, agree on the configuration without strings in either order. -/
theorem commute_on_vacuum {P Q : Plaquette} (hP : plaquetteSites exampleLattice P ⊆ Λ)
    (hQ : plaquetteSites exampleLattice Q ⊆ Λ) (x : ℂ)
    (hflip : flipAlong P (flipAlong Q 1) = flipAlong Q (flipAlong P 1))
    (hP₁ : ∀ a, opMatrix (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) P) a
        (semionConfig 1 _) = 2⁻¹ * ((if a = semionConfig 1 _ then 1 else 0) +
          1 * if a = semionConfig (flipAlong P 1) _ then 1 else 0))
    (hQ₁ : ∀ a, opMatrix (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) Q) a
        (semionConfig 1 _) = 2⁻¹ * ((if a = semionConfig 1 _ then 1 else 0) +
          1 * if a = semionConfig (flipAlong Q 1) _ then 1 else 0))
    (hP₂ : ∀ a, opMatrix (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) P) a
        (semionConfig (flipAlong Q 1) _) = 2⁻¹ *
          ((if a = semionConfig (flipAlong Q 1) _ then 1 else 0) +
          x * if a = semionConfig (flipAlong P (flipAlong Q 1)) _ then 1 else 0))
    (hQ₂ : ∀ a, opMatrix (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) Q) a
        (semionConfig (flipAlong P 1) _) = 2⁻¹ *
          ((if a = semionConfig (flipAlong P 1) _ then 1 else 0) +
          x * if a = semionConfig (flipAlong Q (flipAlong P 1)) _ then 1 else 0))
    (a : ∀ y : Λ, Fin (localDim (signTheory true) y)) :
    let A := opMatrix (includeOp hP
      (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) P))
    let C := opMatrix (includeOp hQ
      (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) Q))
    (A * C) a (semionConfig 1 Λ) = (C * A) a (semionConfig 1 Λ) := by
  classical
  intro A C
  have hA₁ := includeOp_semion_column P Λ hP 1 1 hP₁
  have hA₂ := includeOp_semion_column P Λ hP _ x hP₂
  have hC₁ := includeOp_semion_column Q Λ hQ 1 1 hQ₁
  have hC₂ := includeOp_semion_column Q Λ hQ _ x hQ₂
  simp only [A, C, Matrix.mul_apply, hA₁, hC₁, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hA₂, hC₂, hflip]
  split_ifs <;> ring

/-- The steps and phases, checked by evaluation, of the loops of the square of the boundary plane
and of an upright square of `k` nodes and `n` points on it, on the vacuum and on each other's
loops. -/
theorem adjacent_columns_plane (Q : Plaquette) (x : ℂ) (p : ZMod 4) (hx : iPow (-p) = x)
    (h : ∀ i, ¬(exampleFwd planeSquare 8 ((finRotate 8).symm i) = !exampleFwd planeSquare 8 i ∧
      exampleOut planeSquare 8 i = exampleFwd planeSquare 8 i))
    (hw₀ : IsSemionWalk (exampleOri planeSquare 8) (exampleRoute planeSquare 8)
      (Patch.prismBranching (exampleOri planeSquare 8) (exampleFwd planeSquare 8)
        (exampleOut planeSquare 8) h) 10 0
      (exampleLabels planeSquare 8 1) (exampleLabels planeSquare 8 (flipAlong planeSquare 1)))
    (hw : IsSemionWalk (exampleOri planeSquare 8) (exampleRoute planeSquare 8)
      (Patch.prismBranching (exampleOri planeSquare 8) (exampleFwd planeSquare 8)
        (exampleOut planeSquare 8) h) 10 p
      (exampleLabels planeSquare 8 (flipAlong Q 1))
      (exampleLabels planeSquare 8 (flipAlong planeSquare (flipAlong Q 1))))
    (hc : IsClosedRound planeSquare 8 (flipAlong Q 1) ∧
      IsClosedRound planeSquare 8 (flipAlong planeSquare (flipAlong Q 1))) :
    (∀ a, opMatrix (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) planeSquare)
        a (semionConfig 1 _) = 2⁻¹ * ((if a = semionConfig 1 _ then 1 else 0) +
          1 * if a = semionConfig (flipAlong planeSquare 1) _ then 1 else 0)) ∧
      ∀ a, opMatrix (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) planeSquare)
        a (semionConfig (flipAlong Q 1) _) = 2⁻¹ *
          ((if a = semionConfig (flipAlong Q 1) _ then 1 else 0) +
          x * if a = semionConfig (flipAlong planeSquare (flipAlong Q 1)) _ then 1 else 0) := by
  classical
  refine ⟨fun a => ?_, fun a => ?_⟩
  · simpa only [neg_zero, iPow_values.1] using plaquetteTerm_semion_column planeSquare 8
      (by decide +kernel) (by decide +kernel) h 10 0 1 (by decide +kernel) hw₀ a
  · rw [← hx]
    exact plaquetteTerm_semion_column planeSquare 8 (by decide +kernel) (by decide +kernel) h 10 p
      (flipAlong Q 1) hc hw a

set_option maxHeartbeats 4000000 in
-- kernel evaluation of the walks
/-- For semions the terms of the square of the boundary plane and of either square standing on
it agree in either order on the configuration without strings. -/
theorem semion_adjacent_commute {Q : Plaquette} (hQ : Q = ((0, 0, 0), 1) ∨ Q = ((0, 0, 0), 0))
    (hP' : plaquetteSites exampleLattice planeSquare ⊆ Λ)
    (hQ' : plaquetteSites exampleLattice Q ⊆ Λ)
    (a : ∀ y : Λ, Fin (localDim (signTheory true) y)) :
    let A := opMatrix (includeOp hP'
      (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) planeSquare))
    let C := opMatrix (includeOp hQ'
      (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) Q))
    (A * C) a (semionConfig 1 Λ) = (C * A) a (semionConfig 1 Λ) := by
  classical
  rcases hQ with rfl | rfl
  · obtain ⟨h₁, h₂⟩ := adjacent_columns_plane ((0, 0, 0), 1) (iPow (-3)) 3 rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine commute_on_vacuum Λ hP' hQ' _ ?_ h₁ (fun a => ?_) h₂ (fun a => ?_) a
    · funext e; simp only [flipAlong]; split_ifs <;> simp
    · simpa only [neg_zero, iPow_values.1] using plaquetteTerm_semion_column ((0, 0, 0), 1) 10
        (by decide +kernel) (by decide +kernel) (by decide +kernel) 12 0 1 (by decide +kernel)
        (by decide +kernel) a
    · exact plaquetteTerm_semion_column ((0, 0, 0), 1) 10 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) 12 3 _ (by decide +kernel) (by decide +kernel) a
  · obtain ⟨h₁, h₂⟩ := adjacent_columns_plane ((0, 0, 0), 0) (iPow (-1)) 1 rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine commute_on_vacuum Λ hP' hQ' _ ?_ h₁ (fun a => ?_) h₂ (fun a => ?_) a
    · funext e; simp only [flipAlong]; split_ifs <;> simp
    · simpa only [neg_zero, iPow_values.1] using plaquetteTerm_semion_column ((0, 0, 0), 0) 9
        (by decide +kernel) (by decide +kernel) (by decide +kernel) 11 0 1 (by decide +kernel)
        (by decide +kernel) a
    · exact plaquetteTerm_semion_column ((0, 0, 0), 0) 9 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) 11 1 _ (by decide +kernel) (by decide +kernel) a

end HigherFusion.WalkerWang
