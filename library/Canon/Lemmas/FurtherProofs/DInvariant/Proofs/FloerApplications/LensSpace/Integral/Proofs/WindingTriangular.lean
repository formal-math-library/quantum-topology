import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingDiagCount
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FloerAnalysis.SURG.WindingData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.WindingCounts

/-!
# The selected triangles of a middle class

Let the classes that vanish at the test points beside each generator have exactly one triangle.
Then from a generator of a middle class to the generator of the knot's diagram beside it there is
one selected triangle, and a selected triangle between different ones is a step; steps form no
cycle.  So a signed count of the selected triangles is triangular with units on the diagonal.

## Main results

* `FurtherProofs.DInvariant.FarFloer.LensSpace.natCard_selected_diag`: one triangle beside each
  generator.
* `FurtherProofs.DInvariant.FarFloer.LensSpace.joins_of_nonempty_selected`: the other triangles
  are steps.
* `FurtherProofs.DInvariant.FarFloer.LensSpace.not_transGen_joins`: there is no cycle.
-/

noncomputable section

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery

open FloerAnalysis.Surgery.WindingFrame
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.FarFloer.LensSpace

/-- As a map has one class, the points over the map of one of them are one. -/
theorem natCard_trianglePoints_of_map {n : ℕ} {M : MultiDiagram n} {i j k : Fin n}
    {Sel : ∀ x y v, M.TriClass (i := i) (j := j) (l := k) x y v → Prop} {μ : ℤ} {K : M.FamilyOn}
    {x : M.Generator i j} {y : M.Generator j k} {v : M.Generator i k}
    (s : M.TrianglePoints Sel μ (M.ModuliPoints K) x y v) :
    Nat.card (M.TrianglePoints Sel μ
      (fun x y v ψ => {u : M.ModuliPoints K x y v ψ // u.1 = s.2.1}) x y v) = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ⟨⟨s.1, s.2, rfl⟩⟩⟩
  obtain ⟨⟨ψ, hψ⟩, ⟨u, hu⟩, rfl : u = s.2.1⟩ := p
  obtain ⟨⟨ψ', hψ'⟩, ⟨u', hu'⟩, rfl : u' = s.2.1⟩ := q
  obtain rfl : ψ = ψ' := by
    obtain ⟨_, e, -⟩ := hu
    obtain ⟨_, e', -⟩ := hu'
    exact e.symm.trans e'
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {Hb H : Fin d → ℝ → ℝ} {t : ℤ}
  {L : Type*} {lab : (F.tripleW a b).Generator 0 1 → L} {l : L}
  (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃ {x // lab x ∈ ({l} : Set L)})
  (hE : ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
    v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
    t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
    (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
      (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))

include hE in
/-- A generator of the class over `p` is at the turns of the class of `t` over `p`. -/
theorem turns_of_middle_class (x : {x // lab x ∈ ({l} : Set L)}) :
    F.classTurns Hb a b t (E.symm x) ≤ a + b ∧
    (F.classTurns Hb a b t (E.symm x) : ℤ) = a + t - F.coreGrading Hb (E.symm x).1 ∧
    x.1.1 = SymmetricProductSpace.mk (fun j => F.winding a b j (windingTuple (fun _ => id)
      F.μ (1 / 2) (1 / 4) a b F.s₀ (torusParam F.core (E.symm x).1)
      (F.classTurns Hb a b t (E.symm x)) j)) := by
  obtain ⟨σ, k, -, hv, hk, ht, hx⟩ := hE (E.symm x)
  obtain rfl : torusParam F.core (E.symm x).1 = σ :=
    (isClosedEmbedding_mk_curves F.isCurveFamily_core).injective
      ((mk_torusParam (c := F.core) (E.symm x).2.2).trans hv)
  have hA : (k : ℤ) = a + t - F.coreGrading Hb (E.symm x).1 := by rw [coreGrading]; omega
  have hc : F.classTurns Hb a b t (E.symm x) = k := by
    show ((a : ℤ) + t - F.coreGrading Hb (E.symm x).1).toNat = k
    omega
  rw [E.apply_symm_apply] at hx
  exact hc ▸ ⟨hk, hA, hx⟩

variable (Δ : MultiAnalyticData (F.tripleW a b))
  {J : Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {K : (F.tripleW a b).FamilyOn}
  (hfam : IsTriangleFamily (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
    (range ∘ (F.tripleW a b).curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T K)
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)

include hE hfam hW in
/-- **One triangle beside each generator.** -/
theorem natCard_selected_diag (hz : F.zPoint ∈ Δ.marked)
    (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    (hone : ∀ (r : ℝ) (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) (σ : Fin d → Circle) (k : ℕ),
      IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
      ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
      ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
        (v : (F.tripleAt a b hr hr0).Generator 0 2),
        x.1 = SymmetricProductSpace.mk (fun j =>
          F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
        (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 K x.1 y.1 v.1
          (F.diagTestPoints a b σ k hr hr0)).ncard = 1)
    (x : {x // lab x ∈ ({l} : Set L)}) :
    (if F.coreGrading Hb (E.symm x).1 ≤ t then
      Nat.card ((F.tripleW a b).TrianglePoints
        (F.columnSelection a b (fun v => F.coreGrading Hb v.1) t) 0
        ((F.tripleW a b).ModuliPoints K) x.1 (F.thetaGenerator a b) (E.symm x))
    else Nat.card ((F.tripleZ a b).TrianglePoints
        (F.rowSelection a b (fun v => F.coreGrading Hb v.1) t) 0
        ((F.tripleW a b).ModuliPoints K) x.1 (F.thetaGenerator a b) (E.symm x))) = 1 := by
  obtain ⟨hk, he, hx⟩ := turns_of_middle_class E hE x
  have hσ := isCrossingTuple_torusParam (a := a) (b := b) (E.symm x)
  have hv := (mk_torusParam (c := F.core) (E.symm x).2.2).symm
  have hp := F.points_notMem_familySet a b
  split_ifs with hA
  · rw [F.natCard_trianglePoints_diag hσ hk hW (Or.inl ⟨rfl, by omega⟩) hnull Δ hfam hx rfl hv
      (Sel := F.columnSelection a b (fun v => F.coreGrading Hb v.1) t)]
    · exact hone _ _ _ _ _ hσ hk (Or.inl ⟨rfl, by omega⟩) _ _ _ hx rfl hv
    intro ψ hψ nw nz hw hz'
    obtain rfl : nw = 0 := (hψ ⟨0, one_pos⟩ nw).1 hw
    have hu := existsUnique_isTriangleMultiplicity ((F.tripleW a b).notMem_circle hp.2 0)
      ((F.tripleW a b).notMem_circle hp.2 1) ((F.tripleW a b).notMem_circle hp.2 2) ψ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e : nz = t - F.coreGrading Hb (E.symm x).1 := hu.unique hz' h
      omega
    · obtain rfl : nz = t - F.coreGrading Hb (E.symm x).1 := by omega
      exact hz'
  · refine (F.natCard_trianglePoints_diag hσ hk hW (Or.inr ⟨rfl, by omega⟩) hnull (F.zData Δ hz)
      hfam hx rfl hv (Sel := F.rowSelection a b (fun v => F.coreGrading Hb v.1) t) ?_).trans
      (hone _ _ _ _ _ hσ hk (Or.inr ⟨rfl, by omega⟩) _ _ _ hx rfl hv)
    intro ψ hψ nw nz hw hz'
    obtain rfl : nz = 0 := (hψ ⟨0, one_pos⟩ nz).1 hz'
    have hu := existsUnique_isTriangleMultiplicity ((F.tripleZ a b).notMem_circle hp.1 0)
      ((F.tripleZ a b).notMem_circle hp.1 1) ((F.tripleZ a b).notMem_circle hp.1 2) ψ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e : nw = F.coreGrading Hb (E.symm x).1 - t := hu.unique hw h
      omega
    · obtain rfl : nw = F.coreGrading Hb (E.symm x).1 - t := by omega
      exact hw

include hE hfam hW in
/-- **Steps.**  A selected triangle from a generator of the class to another generator of the
knot's diagram is a step of the column or of the row. -/
theorem joins_of_nonempty_selected {x y : {x // lab x ∈ ({l} : Set L)}} (hxy : x ≠ y)
    (h : if F.coreGrading Hb (E.symm y).1 ≤ t then
        Nonempty ((F.tripleW a b).TrianglePoints
          (F.columnSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleW a b).ModuliPoints K) x.1 (F.thetaGenerator a b) (E.symm y))
      else Nonempty ((F.tripleZ a b).TrianglePoints
          (F.rowSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleW a b).ModuliPoints K) x.1 (F.thetaGenerator a b) (E.symm y))) :
    F.JoinsBelow Hb a b t (E.symm x) (E.symm y) ∨
      F.JoinsAbove Hb a b t (E.symm x) (E.symm y) := by
  obtain ⟨hk, he, hx⟩ := turns_of_middle_class E hE x
  have key := fun (w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) =>
    steps_of_natCard_ne_zero hW
      (M := fun x y v φ => {u : (F.tripleW a b).ModuliPoints K x y v φ // u.1 = w})
      (fun x' v φ hn => hasPositiveDomain_of_mem_triangleModuli Δ hfam x' _ v φ
        (hn.map Subtype.val)) (E.symm.injective.ne hxy) (by omega) (by omega)
      ((isClosedEmbedding_mk_curves (F.isCurveFamily_winding a b)).injective
        ((mk_torusParam (c := F.winding a b) x.1.2.2).trans hx))
  split_ifs at h with hA
  · obtain ⟨s⟩ := h
    refine key s.2.1 ?_
    rw [if_pos hA, natCard_trianglePoints_of_map s]
    exact one_ne_zero
  · obtain ⟨s⟩ := h
    refine key s.2.1 ?_
    rw [if_neg hA]
    exact (congrArg Nat.cast (natCard_trianglePoints_of_map s)).trans_ne one_ne_zero

omit hE in
/-- **No cycle.** -/
theorem not_transGen_joins {Q K' : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : HS.IsFarData F.lower F.core Q K' circ lo hi ch q) (hHK : Disjoint F.halfBands K')
    (hwQ : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hzQ : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))} ∧
      IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
    (x : {x // lab x ∈ ({l} : Set L)}) :
    ¬ Relation.TransGen (fun x y => F.JoinsBelow Hb a b t (E.symm x) (E.symm y) ∨
      F.JoinsAbove Hb a b t (E.symm x) (E.symm y)) x x := fun h =>
  not_transGen_self_of_steps hfar hHK hwQ hzQ hadm.1 hadm.2 (E.symm x)
    (Relation.TransGen.lift E.symm (fun _ _ h => h) x x h)

end FurtherProofs.DInvariant.FarFloer.LensSpace

end
