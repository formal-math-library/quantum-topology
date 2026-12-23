import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.Detour

/-!
# Walks of steps

An isotopy step gives the empty walk, a simple step an edge and a disjoint step a detour; any two
walks of this kind with the same ends are homotopic.

## Main results

* `FurtherProofs.DInvariant.Canon.CutVertex.StepWalk.unique`,
  `FurtherProofs.DInvariant.Canon.CutVertex.StepWalk.reverse`
* `FurtherProofs.DInvariant.Canon.CutVertex.exists_stepWalk` -/

noncomputable section

open Set Function Filter Surface SimpleGraph

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Canon.CutVertex

open _root_.Canon _root_.Canon.CutVertex

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}

/-- The walks of steps: empty, an edge, or a detour through a common dual. -/
inductive StepWalk (o : ManifoldOrientation (𝓡 2) F) :
    ∀ {S T : CutSystem F n}, (CutSystem.moveGraph F n).Walk S T → Prop
  /-- An isotopy gives the empty walk. -/
  | same (S : CutSystem F n) : StepWalk o (.nil : (CutSystem.moveGraph F n).Walk S S)
  /-- A simple step gives its edge. -/
  | edge {S T : CutSystem F n} (h : (CutSystem.moveGraph F n).Adj S T) :
      StepWalk o (.cons h .nil)
  /-- A disjoint step gives a detour. -/
  | detour {x : CutVertex n F} {i : Fin n} {b d : SimpleClosedCurve (𝓡 2) F}
      {S R T : CutSystem F n} (hb : b.range ⊆ x.off i) (hab : Disjoint (x.curve i).range b.range)
      (hd : d.range ⊆ x.off i) (hda : d.MeetsOnce (x.curve i)) (hdb : d.MeetsOnce b)
      (hS : x.toCutSystem o = S) (hR : R.curves = insert d.curveClass (x.classesOff i))
      (hT : T.curves = insert b.curveClass (x.classesOff i))
      (h₁ : (CutSystem.moveGraph F n).Adj S R) (h₂ : (CutSystem.moveGraph F n).Adj R T) :
      StepWalk o (.cons h₁ (.cons h₂ .nil))

omit [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] [T2Space F] in
/-- Two sets one class away from a common one determine that class when they differ. -/
theorem eq_of_insert_eq {C : Type*} {S T A A' : Set C} {a b a' b' : C} (hS : S = insert a A)
    (hT : T = insert b A) (hne : S ≠ T) (ha : a ∉ A) (hb : b ∉ A) (hS' : S = insert a' A')
    (hT' : T = insert b' A') (ha' : a' ∉ A') : a' = a ∧ b' = b ∧ A' = A := by
  subst hS hT
  have hab : a ≠ b := fun e => hne (e ▸ rfl)
  have haT : a ∉ insert b A := fun h => h.elim hab ha
  have hbS : b ∉ insert a A := fun h => h.elim (fun e => hab e.symm) hb
  have h₁ : a = a' := (hS'.subset (mem_insert a A)).resolve_right fun h =>
    haT (hT'.symm.subset (mem_insert_of_mem _ h))
  have h₂ : b = b' := (hT'.subset (mem_insert b A)).resolve_right fun h =>
    hbS (hS'.symm.subset (mem_insert_of_mem _ h))
  refine ⟨h₁.symm, h₂.symm, ?_⟩
  rw [← insert_sdiff_self_of_notMem ha', ← hS', h₁.symm, insert_sdiff_self_of_notMem ha]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- The complements of the other places agree when the curves there have the same points. -/
theorem off_congr {x y : CutVertex n F} {i : Fin n}
    (h : ∀ k, k ≠ i → (x.curve k).range = (y.curve k).range) : x.off i = y.off i :=
  congrArg compl <| iUnion₂_congr fun k hk => h k hk

/-- Disjoint and simple steps at one place give a walk of a step. -/
theorem StepWalk.of_steps (o : ManifoldOrientation (𝓡 2) F) {x R y : CutVertex n F} {i : Fin n}
    (hxy : IsDisjointStepAt i x y) (h₁ : IsSimpleStepAt i x R) (h₂ : IsSimpleStepAt i R y) :
    StepWalk o (.cons (adj_of_isSimpleStepAt o h₁) (.cons (adj_of_isSimpleStepAt o h₂) .nil)) := by
  have hR : ∀ k, k ≠ i → (x.curve k).range = (R.curve k).range := h₁.2
  refine .detour (b := y.curve i) (d := R.curve i) ?_ hxy.1 ?_ h₁.1.symm h₂.1 rfl ?_ ?_ _ _
  · exact off_congr hxy.2 ▸ y.range_subset_off i
  · exact off_congr hR ▸ R.range_subset_off i
  · rw [classesOff_congr hR]
    exact R.range_curveClass i
  · rw [classesOff_congr hxy.2]
    exact y.range_curveClass i

/-- The walk of a step backwards is one. -/
theorem StepWalk.reverse (o : ManifoldOrientation (𝓡 2) F) {S T : CutSystem F n}
    {p : (CutSystem.moveGraph F n).Walk S T} (h : StepWalk o p) : StepWalk o p.reverse := by
  cases h with
  | same => exact .same _
  | edge h => exact .edge h.symm
  | @detour x i b d _ R _ hb hab hd hda hdb hS hR hT h₁ h₂ =>
    obtain ⟨y, hyi, hy⟩ := exists_replace o x i hb
      (isPreconnected_off_diff_of_meetsOnce o hb hd hdb.symm)
    have hk : ∀ k, k ≠ i → (y.curve k).range = (x.curve k).range := fun k hk => by rw [hy k hk]
    have hoff : y.classesOff i = x.classesOff i := classesOff_congr hk
    simp only [Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append, Walk.cons_append]
    refine .detour (x := y) (i := i) (b := x.curve i) (d := d) ?_ ?_ ?_ ?_ hda
      (CutSystem.ext ?_) (hoff.symm ▸ hR) ?_ _ _
    · exact off_congr hk ▸ x.range_subset_off i
    · rw [hyi]; exact hab.symm
    · exact off_congr hk ▸ hd
    · rw [hyi]; exact hdb
    · exact (y.range_curveClass i).trans (by rw [hyi, hoff, hT])
    · rw [hoff, ← hS]
      exact x.range_curveClass i

/-- A detour between two adjacent systems does not exist. -/
private theorem false_of_detour_of_adj (o : ManifoldOrientation (𝓡 2) F) {x : CutVertex n F}
    {i : Fin n} {b d : SimpleClosedCurve (𝓡 2) F} {S T : CutSystem F n} (hb : b.range ⊆ x.off i)
    (hab : Disjoint (x.curve i).range b.range) (hd : d.range ⊆ x.off i) (hdb : d.MeetsOnce b)
    (hS : x.toCutSystem o = S) (hT : T.curves = insert b.curveClass (x.classesOff i))
    (hadj : (CutSystem.moveGraph F n).Adj S T) : False := by
  have hne : S.curves ≠ T.curves := fun e => hadj.ne (CutSystem.ext e)
  obtain ⟨A, α, β, hα, -, -, hSA, hTA, h1⟩ := hadj
  obtain ⟨hbA, -, -⟩ := exists_system o hb (isPreconnected_off_diff_of_meetsOnce o hb hd hdb.symm)
  obtain ⟨rfl, rfl, -⟩ := eq_of_insert_eq (hS ▸ x.range_curveClass i) hT hne
    (x.notMem_classesOff o i) hbA hSA hTA hα
  rw [intersection_curveClass_eq_zero hab] at h1
  exact zero_ne_one h1

/-- Two detours with the same ends are homotopic. -/
private theorem detour_unique (o : ManifoldOrientation (𝓡 2) F) {x x' : CutVertex n F}
    {i i' : Fin n} {b b' d d' : SimpleClosedCurve (𝓡 2) F} {S R R' T : CutSystem F n}
    (hb : b.range ⊆ x.off i) (hab : Disjoint (x.curve i).range b.range)
    (hd : d.range ⊆ x.off i) (hda : d.MeetsOnce (x.curve i)) (hdb : d.MeetsOnce b)
    (hS : x.toCutSystem o = S) (hR : R.curves = insert d.curveClass (x.classesOff i))
    (hT : T.curves = insert b.curveClass (x.classesOff i))
    (hb' : b'.range ⊆ x'.off i') (hab' : Disjoint (x'.curve i').range b'.range)
    (hd' : d'.range ⊆ x'.off i') (hda' : d'.MeetsOnce (x'.curve i')) (hdb' : d'.MeetsOnce b')
    (hS' : x'.toCutSystem o = S) (hR' : R'.curves = insert d'.curveClass (x'.classesOff i'))
    (hT' : T.curves = insert b'.curveClass (x'.classesOff i')) (hne : S ≠ T)
    (h₁ : (CutSystem.moveGraph F n).Adj S R) (h₂ : (CutSystem.moveGraph F n).Adj R T)
    (h₁' : (CutSystem.moveGraph F n).Adj S R') (h₂' : (CutSystem.moveGraph F n).Adj R' T) :
    WalkHomotopic (CutSystem.cells F n) (.cons h₁ (.cons h₂ .nil))
      (.cons h₁' (.cons h₂' .nil)) := by
  have hnb := isPreconnected_off_diff_of_meetsOnce o hb hd hdb.symm
  obtain ⟨hbA, -, -⟩ := exists_system o hb hnb
  obtain ⟨-, hnb', -⟩ :=
    exists_system o hb' (isPreconnected_off_diff_of_meetsOnce o hb' hd' hdb'.symm)
  have hSx : S.curves = insert (x.curve i).curveClass (x.classesOff i) :=
    hS ▸ x.range_curveClass i
  obtain ⟨hca, hcb, hA⟩ := eq_of_insert_eq hSx hT (fun e => hne (CutSystem.ext e))
    (x.notMem_classesOff o i) hbA (hS' ▸ x'.range_curveClass i') hT' (x'.notMem_classesOff o i')
  -- the places of the first of the classes of the second
  have hrange : (Set.range fun k => (x'.curve k).curveClass) =
      Set.range fun k => (x.curve k).curveClass :=
    congrArg CutSystem.curves (hS'.trans hS.symm)
  choose σ hσ using fun k => hrange.subset (mem_range_self k)
  have hσinj : Injective σ := fun k l e => x'.injective_curveClass o <|
    (hσ k).symm.trans ((congrArg (fun m => (x.curve m).curveClass) e).trans (hσ l))
  have hσi : σ i' = i := x.injective_curveClass o ((hσ i').trans hca)
  -- carry the second family onto the first
  have hbx : ∀ k, Disjoint b.range (x.curve k).range := fun k => by
    rcases eq_or_ne k i with rfl | hk
    exacts [hab.symm, disjoint_left.2 fun z hz => mem_off.1 (hb hz) k hk]
  have hb'x : ∀ k, Disjoint b'.range (x'.curve k).range := fun k => by
    rcases eq_or_ne k i' with rfl | hk
    exacts [hab'.symm, disjoint_left.2 fun z hz => mem_off.1 (hb' hz) k hk]
  have hbclass : ∀ k, b.curveClass ≠ (x.curve k).curveClass := fun k e => by
    rcases eq_or_ne k i with rfl | hk
    · exact hne (CutSystem.ext (by rw [hSx, hT, e]))
    · exact hbA (e ▸ ⟨k, hk, rfl⟩)
  obtain ⟨h, hh, him⟩ := exists_isCompactlyIsotopicToId_forall_image_eq o
    (x := Fin.cons b' x'.curve) (y := Fin.cons b fun k => x.curve (σ k))
    (by
      intro k l hkl
      cases k using Fin.cases <;> cases l using Fin.cases
      · exact absurd rfl hkl
      · simpa using hb'x _
      · simpa using (hb'x _).symm
      · simpa using x'.isCutSystem.1 fun e => hkl (congrArg Fin.succ e))
    (fun k => by
      cases k using Fin.cases
      · simpa using hnb'
      · simpa using x'.isPreconnected_compl_curve _)
    (by
      intro k l hkl
      cases k using Fin.cases <;> cases l using Fin.cases
      · exact absurd rfl hkl
      · simpa using hbx _
      · simpa using (hbx _).symm
      · simpa using x.isCutSystem.1 fun e => hkl (congrArg Fin.succ (hσinj e)))
    (by
      intro k l hkl
      cases k using Fin.cases <;> cases l using Fin.cases
      · rfl
      · exact absurd (by simpa using hkl) (hbclass _)
      · exact absurd (by simpa using hkl) (hbclass _).symm
      · exact congrArg Fin.succ (hσinj (x.injective_curveClass o (by simpa using hkl))))
    (fun k => by
      cases k using Fin.cases
      · simpa using hcb
      · simpa using (hσ _).symm)
  obtain ⟨φ, rfl⟩ := hh.isIsotopicToIdIn_univ.exists_diffeomorph
  have hφb : (b'.mapDiffeomorph φ).range = b.range := by
    rw [SimpleClosedCurve.range_mapDiffeomorph]; simpa using him 0
  have hφx : ∀ k, ((x'.curve k).mapDiffeomorph φ).range = (x.curve (σ k)).range := fun k => by
    rw [SimpleClosedCurve.range_mapDiffeomorph]; simpa using him k.succ
  have hd'' : (d'.mapDiffeomorph φ).range ⊆ x.off i := by
    intro z hz
    refine mem_off.2 fun k hk hzk => ?_
    obtain ⟨l, rfl⟩ := hσinj.bijective_of_finite.2 k
    rw [← hφx l, SimpleClosedCurve.range_mapDiffeomorph] at hzk
    rw [SimpleClosedCurve.range_mapDiffeomorph] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', hw', e⟩ := hzk
    exact mem_off.1 (hd' hw) l (fun el => hk (el ▸ hσi)) (φ.injective e ▸ hw')
  have hcl : d'.curveClass = (d'.mapDiffeomorph φ).curveClass :=
    SimpleClosedCurve.curveClass_eq_of_image hh (SimpleClosedCurve.range_mapDiffeomorph d' φ).symm
  exact detour_homotopic o hb hab hSx hT hd hda hdb hd''
    ((hda'.mapDiffeomorph φ).symm.of_range_eq (by rw [hφx i', hσi])).symm
    ((hdb'.mapDiffeomorph φ).symm.of_range_eq hφb).symm hR (by rw [← hcl, hR', hA]) h₁ h₂ h₁' h₂'

/-- Two walks of steps with the same ends are homotopic. -/
theorem StepWalk.unique (o : ManifoldOrientation (𝓡 2) F) {S T : CutSystem F n}
    {p q : (CutSystem.moveGraph F n).Walk S T} (hp : StepWalk o p) (hq : StepWalk o q) :
    WalkHomotopic (CutSystem.cells F n) p q := by
  have hback : ∀ {R : CutSystem F n} (h₁ : (CutSystem.moveGraph F n).Adj S R)
      (h₂ : (CutSystem.moveGraph F n).Adj R S),
      WalkHomotopic (CutSystem.cells F n) (.cons h₁ (.cons h₂ .nil)) .nil :=
    fun h₁ _ => WalkHomotopic.step_back h₁
  cases hp with
  | same =>
    cases hq with
    | same => exact .refl _
    | edge h => exact absurd h (SimpleGraph.irrefl _)
    | detour _ _ _ _ _ _ _ _ h₁ h₂ => exact (hback h₁ h₂).symm
  | edge h =>
    cases hq with
    | same => exact absurd h (SimpleGraph.irrefl _)
    | edge => exact .refl _
    | detour hb hab hd _ hdb hS _ hT => exact (false_of_detour_of_adj o hb hab hd hdb hS hT h).elim
  | detour hb hab hd hda hdb hS hR hT h₁ h₂ =>
    cases hq with
    | same => exact hback h₁ h₂
    | edge h => exact (false_of_detour_of_adj o hb hab hd hdb hS hT h).elim
    | detour hb' hab' hd' hda' hdb' hS' hR' hT' h₁' h₂' =>
      by_cases hne : S = T
      · subst hne
        exact (hback h₁ h₂).trans (hback h₁' h₂').symm
      · exact detour_unique o hb hab hd hda hdb hS hR hT hb' hab' hd' hda' hdb' hS' hR' hT' hne
          h₁ h₂ h₁' h₂'

/-- A neutral step is an isotopy step or, after renumbering, a disjoint step. -/
theorem IsNeutralStep.eq_or_exists_disjointStep (o : ManifoldOrientation (𝓡 2) F)
    {x y : CutVertex n F} (h : x.IsNeutralStep y) :
    x.toCutSystem o = y.toCutSystem o ∨ ∃ (y' : CutVertex n F) (i : Fin n),
      y'.toCutSystem o = y.toCutSystem o ∧ y'.ranges = y.ranges ∧ IsDisjointStepAt i x y' := by
  rcases h with h | ⟨i, σ, hd, hk⟩
  · exact .inl (toCutSystem_eq_of_isIsotopyStep o h)
  · obtain ⟨z, hz, hzr⟩ := exists_renumber y σ
    refine .inr ⟨z, i, CutSystem.ext ?_, hzr, by rw [hz]; exact hd,
      fun j hj => by rw [hz]; exact hk j hj⟩
    show (Set.range fun k => (z.curve k).curveClass) = Set.range fun k => (y.curve k).curveClass
    simp only [hz]
    exact σ.surjective.range_comp fun k => (y.curve k).curveClass

/-- A disjoint step has a detour. -/
theorem exists_stepWalk_of_disjointStep (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F}
    {i : Fin n} (h : IsDisjointStepAt i x y) :
    ∃ p : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y.toCutSystem o), StepWalk o p := by
  have hb : (y.curve i).range ⊆ x.off i := off_congr h.2 ▸ y.range_subset_off i
  obtain ⟨d, hd, hda, hdb⟩ := exists_meetsOnce_place o hb h.1
    (off_congr h.2 ▸ y.isPreconnected_off_diff i)
  obtain ⟨R, hRi, hR⟩ := exists_replace o x i hd
    (isPreconnected_off_diff_of_meetsOnce o hd (x.range_subset_off i) hda)
  exact ⟨_, StepWalk.of_steps o h (R := R) ⟨by rw [hRi]; exact hda.symm, fun k hk => by rw [hR k hk]⟩
    ⟨by rw [hRi]; exact hdb, fun k hk => by rw [hR k hk]; exact h.2 k hk⟩⟩

/-- Every step has a walk. -/
theorem exists_stepWalk (o : ManifoldOrientation (𝓡 2) F) {x y : CutVertex n F}
    (h : x.IsStep y) :
    ∃ p : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y.toCutSystem o), StepWalk o p := by
  rcases h with h | ⟨i, h⟩
  · rcases h.eq_or_exists_disjointStep o with e | ⟨y', i, e, -, h'⟩
    · rw [e]; exact ⟨_, .same _⟩
    · rw [← e]; exact exists_stepWalk_of_disjointStep o h'
  · exact ⟨_, .edge (adj_of_isSimpleStepAt o h)⟩

end FurtherProofs.DInvariant.Canon.CutVertex
