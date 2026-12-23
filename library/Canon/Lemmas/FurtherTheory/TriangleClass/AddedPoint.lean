/-
Triangles with a fixed point added to all tuples, and the classes that this joins.
-/
import Canon.Lemmas.FurtherTheory.TriangleClass.MultiplicitiesDetermine
import Canon.Lemmas.FloerAnalysis.BP.AppendClass
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.ISO.Fingers

/-!
# Classes of triangles with a point added

Adding a fixed point to the tuples carries a class of triangles in `Sym^d` to one in `Sym^(d+1)`.
On a closed surface and for two or more entries it joins exactly the classes with the same
multiplicities.  For three or more entries these are equal already; in genus two it makes the
identification that Ozsváth and Szabó make there.

## Main definitions

* `FurtherTheory.addPoint`: the class with the point added.

## Main results

* `FurtherTheory.addPoint_eq_iff`: which classes become equal.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Manifold Topology

namespace FurtherTheory

section Classes

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b c : Fin d → Set S} {e : S}
  {x y v : SymmetricProductSpace S d}

/-- The family with the point `e` as one more curve. -/
def addCurve (e : S) (a : Fin d → Set S) : Fin (d + 1) → Set S := Fin.cons {e} a

omit [TopologicalSpace S] in
/-- The points off the curves and other than `e` are off the family with `e` added. -/
theorem notMem_addCurve {p : S} (hp : p ≠ e) (ha : ∀ k, p ∉ a k) : ∀ k, p ∉ addCurve e a k :=
  Fin.cases hp ha

/-- The tuple with `e` added lies on the torus of the family with `e` added. -/
theorem appendPoint_mem_torus {t : SymmetricProductSpace S d} (h : t ∈ torus a) :
    appendPoint (t, e) ∈ torus (addCurve e a) := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨Fin.cons e p, Fin.cases rfl hp, (appendPoint_mk p e).symm⟩

/-- A triangle with the constant point `e` added. -/
theorem isWhitneyTriangle_appendDisc {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) :
    IsWhitneyTriangle (torus (addCurve e a)) (torus (addCurve e b)) (torus (addCurve e c))
      (appendPoint (x, e)) (appendPoint (y, e)) (appendPoint (v, e)) (BP.appendDisc u e) :=
  ⟨fun z h => congrArg (fun t => appendPoint (t, e)) (hu.1 z h),
    fun z h => congrArg (fun t => appendPoint (t, e)) (hu.2.1 z h),
    fun z h => congrArg (fun t => appendPoint (t, e)) (hu.2.2.1 z h),
    fun z h h' => appendPoint_mem_torus (hu.2.2.2.1 z h h'),
    fun z h h' h'' => appendPoint_mem_torus (hu.2.2.2.2.1 z h h' h''),
    fun z h h' h'' => appendPoint_mem_torus (hu.2.2.2.2.2 z h h' h'')⟩

/-- The class of the triangles of `ψ` with the fixed point `e` added to all tuples. -/
def addPoint (e : S) (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) :
    TriangleClass (torus (addCurve e a)) (torus (addCurve e b)) (torus (addCurve e c))
      (appendPoint (x, e)) (appendPoint (y, e)) (appendPoint (v, e)) :=
  Quot.map (fun u => ⟨BP.appendDisc u.1 e, isWhitneyTriangle_appendDisc u.2⟩)
    (fun _ _ ⟨H⟩ => ⟨{
      toFun := fun p => appendPoint (H p, e)
      continuous_toFun := continuous_appendPoint.comp (H.continuous.prodMk continuous_const)
      map_zero_left := fun z => congrArg (fun t => appendPoint (t, e)) (H.apply_zero z)
      map_one_left := fun z => congrArg (fun t => appendPoint (t, e)) (H.apply_one z)
      prop' := fun t => isWhitneyTriangle_appendDisc (H.prop' t) }⟩) ψ

end Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {x y v : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- The multiplicities away from `e` stay. -/
theorem isTriangleMultiplicity_addPoint {a b c : Fin d → Set S} {e p : S} (hp : p ≠ e)
    {ψ : TriangleClass (torus a) (torus b) (torus c) x y v} {n : ℤ}
    (h : IsTriangleMultiplicity p ψ n) : IsTriangleMultiplicity p (addPoint e ψ) n := by
  obtain ⟨u, hu, rfl, hn⟩ := h
  exact ⟨BP.appendDisc u e, isWhitneyTriangle_appendDisc hu, rfl,
    BP.hasMultiplicity_appendDisc hp hn⟩

variable {a b c : Fin d → Circle → S}

/-- **The identification of genus two.**  On a closed surface and for two or more entries two
classes of triangles become equal when a fixed point is added to the tuples exactly when they have
the same multiplicities at the points off the curves. -/
theorem addPoint_eq_iff {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hd : 2 ≤ d)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c) (e : S)
    (ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    addPoint e ψ = addPoint e ψ' ↔
      ∀ p, (∀ k, p ∉ range (a k)) → (∀ k, p ∉ range (b k)) → (∀ k, p ∉ range (c k)) →
        ∃ n, IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' n := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quot.exists_rep ψ'
  constructor
  · intro h
    have key : ∀ p, p ≠ e → (∀ k, p ∉ range (a k)) → (∀ k, p ∉ range (b k)) →
        (∀ k, p ∉ range (c k)) → ∀ n m, IsTriangleMultiplicity p (Quot.mk _ ⟨u, hu⟩ :
          TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) n →
          IsTriangleMultiplicity p (Quot.mk _ ⟨u₀, hu₀⟩ :
          TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) m →
          n = m := fun p hp h1 h2 h3 n m hn hm =>
      (existsUnique_isTriangleMultiplicity (notMem_addCurve hp h1) (notMem_addCurve hp h2)
        (notMem_addCurve hp h3) _).unique (isTriangleMultiplicity_addPoint hp hn)
        (h ▸ isTriangleMultiplicity_addPoint hp hm)
    obtain ⟨f, hf, hfc, -⟩ := HS.exists_isTriangleDomain ha hb hc hu
    obtain ⟨f₀, hf₀, hfc₀, -⟩ := HS.exists_isTriangleDomain ha hb hc hu₀
    set C := Manifold3.circleSet a ∪ Manifold3.circleSet b ∪ Manifold3.circleSet c
    have hcl : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → IsClosed (Manifold3.circleSet c) :=
      fun hc => isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed
    have hC : IsClosed C := ((hcl ha).union (hcl hb)).union (hcl hc)
    have hU : (univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b)) \ Manifold3.circleSet c =
        Cᶜ := by rw [Set.sdiff_sdiff, ← compl_eq_univ_sdiff]
    rw [hU] at hfc hfc₀
    have hoff : ∀ p, p ∉ C ↔ (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧
        ∀ k, p ∉ range (c k) := fun p => by simp [C, Manifold3.circleSet, and_assoc]
    intro p h1 h2 h3
    have hp : p ∉ C := (hoff p).2 ⟨h1, h2, h3⟩
    have hn : ∀ q ∉ C, IsTriangleMultiplicity q (Quot.mk _ ⟨u, hu⟩ :
          TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) (f q) ∧
        IsTriangleMultiplicity q (Quot.mk _ ⟨u₀, hu₀⟩ :
          TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) (f₀ q) :=
      fun q hq => by
        obtain ⟨h1, h2, h3⟩ := (hoff q).1 hq
        simp only [C, mem_union, not_or] at hq
        exact ⟨(isTriangleMultiplicity_mk_iff h1 h2 h3 hu).2 (hf q hq.1.1 hq.1.2 hq.2),
          (isTriangleMultiplicity_mk_iff h1 h2 h3 hu₀).2 (hf₀ q hq.1.1 hq.1.2 hq.2)⟩
    obtain ⟨q, hqe, hq, hqf, hqf₀⟩ := (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ)
      (finite_singleton e)).inter_nhds_nonempty (Filter.inter_mem (hC.isOpen_compl.mem_nhds hp)
        ((HS.eventually_eq_of_components hC hfc hp).and
          (HS.eventually_eq_of_components hC hfc₀ hp)))
    obtain ⟨h1, h2, h3⟩ := (hoff q).1 hq
    refine ⟨f p, (hn p hp).1, ?_⟩
    rw [← hqf, key q hqe h1 h2 h3 _ _ (hn q hq).1 (hn q hq).2, hqf₀]
    exact (hn p hp).2
  · intro h
    obtain ⟨u', hu', hbd, h1, h0⟩ := exists_difference ha hb hc hab hbc hac hu hu₀
      fun p h1 h2 h3 => (h p h1 h2 h3).imp fun n hn =>
        ⟨(isTriangleMultiplicity_mk_iff h1 h2 h3 hu).1 hn.1,
          (isTriangleMultiplicity_mk_iff h1 h2 h3 hu₀).1 hn.2⟩
    obtain ⟨w, hw, ha', hb', hc'⟩ := exists_notMem_curves ha hb hc
      ((SymmetricProductSpace.points (u₀ centre)).finite_toSet.insert e)
    have := hS.connectedSpace
    rw [h1]
    refine triangleClass_eq_of_homotopicRel (isWhitneyTriangle_appendDisc hu')
      (isWhitneyTriangle_appendDisc hu₀) ?_
    have hbd' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        BP.appendDisc u' e z = BP.appendDisc u₀ e z := fun z hz =>
      congrArg (fun t => appendPoint (t, e)) (hbd z hz)
    refine homotopicRel_of_differenceDisk (h := hbd') ?_
    have hw' : w ∉ SymmetricProductSpace.points (u₀ centre) := fun h => hw (Or.inr h)
    obtain ⟨v', ⟨H⟩, hv'⟩ := exists_homotopicRel_avoid hd
      (fun z hz => by rwa [differenceDisk_of_norm_eq_one hz]) (h0 w ha' hb' hc' hw')
    have hD : differenceDisk _ _ hbd' = BP.appendDisc (differenceDisk u' u₀ hbd) e :=
      ContinuousMap.ext fun z => by
        simp only [differenceDisk, BP.appendDisc, ContinuousMap.coe_mk]
        split_ifs <;> rfl
    rw [hD]
    refine ContinuousMap.HomotopicRel.trans ⟨H.compContinuousMap
      ⟨fun t => appendPoint (t, e), continuous_appendPoint.comp (by fun_prop)⟩⟩
      (DomainDetermines.homotopicRel_const_of_avoiding w
        (fun f => nullhomotopic_punctured_sym hS w d.succ_pos (Or.inl (by omega)) f)
        (BP.appendDisc v' e) (fun z h => ?_) fun z hz => ?_)
    · rcases Multiset.mem_cons.1 (points_appendPoint (v' z, e) ▸ h) with h | h
      exacts [hw (Or.inl h), hv' z h]
    · exact congrArg (fun t => appendPoint (t, e))
        ((H.fst_eq_snd hz).symm.trans (differenceDisk_of_norm_eq_one hz))

end FurtherTheory
