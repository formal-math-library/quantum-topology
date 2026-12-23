/-
Lemmas only: non-negative discs of a capped left piece of index at most zero are trivial.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.LeftRegular
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Reorder
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain

/-!
# Trivial discs of a capped left piece

For a nice left piece the index of a non-negative class on the left lower and upper circles that is
zero at the basepoint is the sum of three non-negative terms: the Euler measure and the two point
measures.  When it is at most zero the domain vanishes around the first end, so this is also the
last one and the domain has no jump along any circle.  So it is zero.

## Main results

* `FloerTheory.BorderedUniqueness.apply_eq_of_dartValue_eq_zero`: domains zero round a common end.
* `FloerTheory.BorderedUniqueness.trivial_disc_of_leftBased`: the discs.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells BorderedFloer
  BorderedFloer.Gluing FarFloer.Based FloerTheory.BorderedUniqueness.Cap
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A domain from a tuple to itself that is zero at the corners at the points of the tuple takes
one value off the circles. -/
theorem apply_eq_of_dartValue_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [PreconnectedSpace S] {d : ℕ} {Q : CurvePair S d}
    {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    {φ : WhitneyClass (torus (Q.circles false)) (torus (Q.circles true)) x x} {f : S → ℤ}
    (hf : IsDomain (Q.circles false) (Q.circles true) φ f)
    (h0 : ∀ e : Q.Dart, (e.1 : S) ∈ SymmetricProductSpace.points x → Q.dartValue f e = 0)
    {p q : S} (hp : p ∈ Q.off) (hq : q ∈ Q.off) : f p = f q := by
  have hrc := CurvePair.isRegionConstant_of_isDomain hf
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ :=
    exists_boundary_jumps (Q.isCurveFamily false) (Q.isCurveFamily true) hf
  -- no jump near a point of the tuple, hence none at all along its circle
  have key : ∀ (c : Bool) (a b : Fin d → ℝ),
      SymmetricProductSpace.mk (fun k => Q.curve c k (Circle.exp (a k))) = x →
      SymmetricProductSpace.mk (fun k => Q.curve c k (Circle.exp (b k))) = x →
      (∀ k θ, (∀ j, Q.curve c k (Circle.exp θ) ∉ range (Q.curve (!c) j)) →
        HasJump f (Q.curve c k) θ (crossCount θ (a k) (b k))) →
      ∀ k θ, (∀ j, Q.curve c k (Circle.exp θ) ∉ range (Q.curve (!c) j)) →
        HasJump f (Q.curve c k) θ 0 := by
    intro c a b ha hb hj k θ hθ
    have hak : Q.curve c k (Circle.exp (a k)) ∈ SymmetricProductSpace.points x := by
      rw [← ha, SymmetricProductSpace.mem_points_mk]; exact ⟨k, rfl⟩
    have hexp : Circle.exp (a k) = Circle.exp (b k) := by
      rw [← hb, SymmetricProductSpace.mem_points_mk] at hak
      obtain ⟨l, hl⟩ := hak
      obtain rfl : l = k := by
        by_contra hne
        exact disjoint_left.1 ((Q.isCurveFamily c).disjoint hne) ⟨_, hl⟩ ⟨_, rfl⟩
      exact (Q.isCurveFamily c).injective l hl.symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
    have hcount : ∀ u, crossCount u (a k) (b k) = -m := fun u => by
      rw [crossCount, show (a k - u) / (2 * Real.pi) = (b k - u) / (2 * Real.pi) + m by
        rw [hm]; field_simp; ring, Int.floor_add_intCast]
      ring
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa [hcount] using hj k θ hθ
    set e : Q.Dart := (⟨_, CurvePair.mem_crossings_of_mem_points hx hak⟩, if c then 1 else 0)
      with he
    have hfam : Q.family e = c := by cases c <;> rfl
    have hidx : Q.curveIndex e = k := by
      by_contra hne
      refine disjoint_left.1 ((Q.isCurveFamily c).disjoint hne) ?_
        (mem_range_self (Circle.exp (a k)))
      have h := Q.path_angleOf e
      rw [hfam] at h
      exact ⟨_, h⟩
    set g : ℝ → ℝ := fun u => Q.angleOf e + sgn (Q.forward e) * u with hg
    have hne : ∀ᶠ u in 𝓝[>] (0 : ℝ), g u ≠ Q.angleOf e := by
      filter_upwards [self_mem_nhdsWithin] with u hu h
      have : sgn (Q.forward e) * u = 0 := by
        simp only [hg] at h; linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact sgn_ne_zero _ h'
      · exact (ne_of_gt (mem_Ioi.1 hu)) h'
    have hlim : Tendsto g (𝓝[>] 0) (𝓝[≠] Q.angleOf e) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous g).tendsto' 0 _ (by simp [hg])).mono_left
        nhdsWithin_le_nhds, hne⟩
    obtain ⟨u, ⟨h1, h2⟩, h3⟩ := (((hrc.eventually_sidePoint e true).and
      (hrc.eventually_sidePoint e false)).and
        (hlim.eventually (Q.eventually_not_mem_crossings c k (Q.angleOf e)))).exists
    have hz : HasJump f (Q.curve c k) (g u) 0 := by
      filter_upwards [h1, h2] with ε e1 e2
      simp only [hfam, hidx, sgn_true, sgn_false, one_mul, neg_one_mul]
        at e1 e2
      have hD : ∀ b : Bool, Q.dartValue f (if b then e else (e.1, e.2 - 1)) = 0 := fun b => by
        apply h0
        cases b <;> exact hak
      rw [show g u = Q.angleOf e + sgn (Q.forward e) * u from rfl, e1, e2]
      cases Q.forward e <;> simp [h0 e hak, h0 (e.1, e.2 - 1) hak]
    have hoff : ∀ j, Q.curve c k (Circle.exp (g u)) ∉ range (Q.curve (!c) j) := fun j hj' =>
      h3 (Q.path_mem_crossings_iff.2 (mem_iUnion.2 ⟨j, hj'⟩))
    exact absurd ((hcount (g u)).symm.trans ((hj k _ hoff).unique hz)) (by simpa using hm0)
  exact eq_of_forall_hasJump_zero (Q.isCurveFamily false) (Q.isCurveFamily true) Q.crosses
    (fun r hr => hf.eventually_eq (Q.isCurveFamily false) (Q.isCurveFamily true) hr)
    (key false s t hs ht hja) (key true s' t' hs' ht' hjb) hp hq

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {i : Fin 2}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A non-negative domain of a capped nice left piece that is zero at the basepoint and of index at
most zero is zero, and its ends are equal. -/
theorem eq_zero_of_index_nonpos_leftBased (hL : IsNiceBordered L)
    {x y : (leftBased L H i).Generator}
    {ψ : WhitneyClass (torus (range ∘ (leftBased L H i).lower))
      (torus (range ∘ (leftBased L H i).upper)) x.1 y.1}
    {f : GluedSurface L H → ℤ}
    (hdom : IsDomain (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) ψ f)
    (hpos : ∀ q ∈ offCurves (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper),
      0 ≤ f q)
    (hw : f (gluedBasepoint L H) = 0) {μ : ℤ}
    (hind : IsMaslovIndex (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) ψ μ)
    (hμ : μ ≤ 0) :
    x.1 = y.1 ∧
      ∀ q ∈ offCurves (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper),
        f q = 0 := by
  classical
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : ConnectedSpace (GluedSurface L H) := (isOfType_gluedSurface L H).connectedSpace
  set P := Cells.cellPair (gluedDiagram L H hd)
  set Q := FarFloer.Based.Cells.cellPair (leftBased L H i)
  have : Fintype P.Dart := Fintype.ofFinite _
  have : Fintype Q.Dart := Fintype.ofFinite _
  obtain ⟨ι, hι⟩ := exists_leftCurves (L := L) (H := H) hd i
  have hQ : Q.IsRegionConstant f := CurvePair.isRegionConstant_of_isDomain hdom
  have hP := Subfamily.isRegionConstant hι hQ
  have hidx := Subfamily.maslovIndex_eq (P := P) (Q := Q) hι hdom
    (fun c k => by
      cases c
      exacts [(gluedBased L H).contMDiff_lower k, (gluedBased L H).contMDiff_upper k]) x.2 y.2 hind
  have he : (0 : ℚ) ≤ 4 * eulerMeasure (P.circles false) (P.circles true) f := by
    rw [CurvePair.eulerMeasure_eq (isNice_leftMarks hd hL) hP
      fun q hq => apply_eq_zero_of_mem_leftMarks hd hQ hw hq]
    exact Int.cast_nonneg (Finset.sum_nonneg fun e _ =>
      hpos _ (Subfamily.off_subset hι (P.cornerPoint_mem_off e)))
  have hx4 := CurvePair.sum_vertexSet_eq (P := Q) hQ x.2
  have hy4 := CurvePair.sum_vertexSet_eq (P := Q) hQ y.2
  have hx0 : ∀ e : Q.Dart, Q.vertexSet x.1 e → Q.dartValue f e = 0 := by
    have hy0 : (0 : ℚ) ≤ 4 * pointMeasure (Q.circles false) (Q.circles true) f y.1 := by
      rw [← hy4]
      exact Int.cast_nonneg (Finset.sum_nonneg fun e _ => hpos _ (Q.cornerPoint_mem_off e))
    have hμ' : (μ : ℚ) ≤ 0 := by exact_mod_cast hμ
    have hsum : (∑ e with Q.vertexSet x.1 e, Q.dartValue f e) ≤ 0 := by
      have : ((∑ e with Q.vertexSet x.1 e, Q.dartValue f e : ℤ) : ℚ) ≤ 0 := by
        have key : ∀ a b c m : ℚ, m = a + b + c → 0 ≤ 4 * a → 0 ≤ 4 * c → m ≤ 0 → 4 * b ≤ 0 :=
          fun a b c m h1 h2 h3 h4 => by linarith
        exact hx4.trans_le (key _ _ _ _ hidx he hy0 hμ')
      exact_mod_cast this
    intro e hxe
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hpos _ (Q.cornerPoint_mem_off e)).1
      (le_antisymm hsum (Finset.sum_nonneg fun e _ => hpos _ (Q.cornerPoint_mem_off e))) e
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxe⟩)
  have hxy : x.1 = y.1 := by
    refine Sym.coe_injective (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun p => ?_)
      (le_of_eq (y.1.2.trans x.1.2.symm)))
    show (SymmetricProductSpace.points x.1).count p ≤ (SymmetricProductSpace.points y.1).count p
    by_cases hp : p ∈ SymmetricProductSpace.points x.1
    · have hc := CurvePair.mem_crossings_of_mem_points (P := Q) x.2 hp
      have h := CurvePair.dartValue_defect (P := Q) hdom ⟨p, hc⟩
      simp only [fun j => hx0 (⟨p, hc⟩, j) hp] at h
      omega
    · simp [Multiset.count_eq_zero.2 hp]
  refine ⟨hxy, fun q hq => ?_⟩
  obtain ⟨x, hxm⟩ := x
  obtain ⟨y, hym⟩ := y
  obtain rfl : x = y := hxy
  rw [apply_eq_of_dartValue_eq_zero (Q := Q) hxm hdom hx0 hq
    (show gluedBasepoint L H ∈ Q.off from (leftBased L H i).w_notMem ⟨0, Nat.one_pos⟩), hw]

/-- **Trivial discs.**  Non-negative classes of index at most zero on the left lower and upper
circles that are zero at the basepoint are trivial, for a nice left piece. -/
theorem trivial_disc_of_leftBased (hL : IsNiceBordered L)
    {e : Fin L.genus → Circle → GluedSurface L H} (ρ : Equiv.Perm (Fin L.genus))
    (he : ∀ k, range (e k) = range (leftUpper L H (ρ k)))
    (g₁ g₂ : SymmetricProductSpace (GluedSurface L H) L.genus)
    (φ : WhitneyClass (torus (range ∘ leftLower L H i)) (torus (range ∘ e)) g₁ g₂)
    (g : GluedSurface L H → ℤ) (ν : ℤ)
    (hg₁ : g₁ ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ e))
    (hg₂ : g₂ ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ e))
    (hg : IsDomain (range ∘ leftLower L H i) (range ∘ e) φ g)
    (hν : IsMaslovIndex (range ∘ leftLower L H i) (range ∘ e) φ ν)
    (hnn : ∀ q ∈ offCurves (range ∘ leftLower L H i) (range ∘ e), 0 ≤ g q)
    (hw : g (gluedBasepoint L H) = 0) (hν0 : ν ≤ 0) :
    g₁ = g₂ ∧ ν = 0 ∧ ∀ q ∈ offCurves (range ∘ leftLower L H i) (range ∘ e), g q = 0 := by
  have ha : ∀ k, (range ∘ leftLower L H i) k =
      (range ∘ leftLower L H i) (Equiv.refl (Fin L.genus) k) := fun k => rfl
  have hb : ∀ k, (range ∘ e) k = (range ∘ leftUpper L H) (ρ k) := he
  have hb' : ∀ k, (range ∘ leftUpper L H) k = (range ∘ e) (ρ.symm k) := fun k =>
    ((hb (ρ.symm k)).trans (by rw [ρ.apply_symm_apply])).symm
  have hU : torus (range ∘ e) = torus (range ∘ leftUpper L H) := torus_eq_of_perm hb
  have hoff : offCurves (range ∘ leftLower L H i) (range ∘ e) =
      offCurves (range ∘ leftLower L H i) (range ∘ leftUpper L H) := offCurves_eq_of_perm hb
  rw [hoff] at hnn ⊢
  rw [hU] at hg₁ hg₂
  induction φ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu⟩ := u
    have hu' : IsWhitneyDisk (torus (range ∘ leftLower L H i)) (torus (range ∘ leftUpper L H))
        g₁ g₂ u := hU ▸ hu
    have hdom : IsDomain (range ∘ leftLower L H i) (range ∘ leftUpper L H)
        (Quot.mk _ ⟨u, hu'⟩) g := fun p hp n => by
      rw [← hg p (hoff.symm ▸ hp) n]
      exact ⟨isClassMultiplicity_of_perm ha hb hu' hu, isClassMultiplicity_of_perm ha hb' hu hu'⟩
    have hμ := isMaslovIndex_of_perm ha hb' hu hu' hν
    let x₁ : (leftBased L H i).Generator := ⟨g₁, hg₁⟩
    let x₂ : (leftBased L H i).Generator := ⟨g₂, hg₂⟩
    obtain ⟨hxy, h0⟩ :=
      eq_zero_of_index_nonpos_leftBased (x := x₁) (y := x₂) hL hdom hnn hw hμ hν0
    exact ⟨hxy, index_eq_zero_leftBased (x := x₁) (y := x₂) hdom h0 hμ, h0⟩

end FloerTheory.BorderedUniqueness

end
