/-
Points beside the circles of one of several families.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Turns
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.UnitalFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopActions

/-!
# Points beside circles

Two points on the two sides of a circle lie in one region of all other families, and a periodic
domain differs at them by the number of times that its boundary goes round the circle.  So pairs of
points beside some circles of one family weigh the periodic domains of this family and any other by
a given parity of their boundaries in homology, and do not weigh the domains of the other families.

## Main definitions

* `FurtherProofs.FloerNaturality.HasParity μ a b q`: the points `q` weigh the periodic domains of
  `a` and `b` by the parity `μ` of their boundary along `a`.

## Main results

* `FurtherProofs.FloerNaturality.exists_points_beside`: two points beside a circle;
* `FurtherProofs.FloerNaturality.AreFamilies.exists_hasParity`: points for every parity.
-/

open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Bruschlinsky
open FloerTheory.AbsoluteGrading (circleSum)
open FloerAnalysis.Stab (eventually_sidePoint_mem_offCurves)
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d N : ℕ}

/-- The sum of a periodic domain of `a` and `b` at the points `q` has the parity `μ` of its boundary
along `a`. -/
def HasParity {ι : Type*} [Fintype ι] (μ : (H1 S →ₗ[ℤ] ℤ) →+ ZMod 2) (a b : Fin d → Circle → S)
    (q : ι → S) : Prop :=
  ∀ (ha : ∀ k, Continuous (a k)) (g : S → ℤ) (p p' : Fin d → ℤ),
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet b) ∅ g →
      HasTurns a b g p → HasTurns b a g p' → ((∑ c, g (q c) : ℤ) : ZMod 2) = μ (circleSum a ha p)

/-- The points beside a circle depend continuously on a small distance. -/
theorem eventually_continuousAt_sidePoint (γ : Circle → S) (θ : ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ContinuousAt (sidePoint γ θ) ε := by
  set x := γ (Circle.exp θ)
  have h : Continuous fun ε : ℝ =>
      chartAt ℂ x x + (ε : ℂ) * (Complex.I * velocity γ (Circle.exp θ)) := by fun_prop
  filter_upwards [h.continuousAt.preimage_mem_nhds (x := 0)
    ((chartAt ℂ x).open_target.mem_nhds (by simp))] with ε hε
  exact ContinuousAt.comp (g := (chartAt ℂ x).symm) ((chartAt ℂ x).continuousAt_symm hε)
    h.continuousAt

variable [RiemannSurface S]

section Symm

variable [CompactSpace S] {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hab : Crosses a b)
include ha hb hab

/-- **The turns of a periodic domain** along both families have sum zero in homology. -/
theorem circleSum_add_eq_zero_of_isPeriodicDomain {g : S → ℤ} {p p' : Fin d → ℤ}
    (hg : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet b) ∅ g)
    (hp : HasTurns a b g p) (hp' : HasTurns b a g p') :
    circleSum a ha.continuous p + circleSum b hb.continuous p' = 0 := by
  refine hp.circleSum_add_eq_zero ha hb hab (fun w hw => ?_) hp'
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have hO : IsOpen (offCurves (range ∘ a) (range ∘ b)) :=
    ((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range)).isOpen_compl
  filter_upwards [hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hw)] with z hz
  exact DomainBoundary.eq_on_regions_of_isPeriodicDomain hg w hw z hz

/-- **The parity along the other family** is the same. -/
theorem HasParity.symm {ι : Type*} [Fintype ι] {μ : (H1 S →ₗ[ℤ] ℤ) →+ ZMod 2} {q : ι → S}
    (h : HasParity μ a b q) : HasParity μ b a q := fun _ g p p' hg hp hp' => by
  have hg := isPeriodicDomain_swap hg
  rw [h ha.continuous g p' p hg hp' hp, ← CharTwo.add_eq_zero, ← map_add]
  exact (congrArg μ (circleSum_add_eq_zero_of_isPeriodicDomain ha hb hab hg hp' hp)).trans
    (map_zero μ)

end Symm

variable {c : Fin N → Fin d → Circle → S} (hc : ∀ i, IsCurveFamily (c i))
  (hx : ∀ i j, i ≠ j → Crosses (c i) (c j)) {i j₀ : Fin N}
include hc hx

/-- Every circle has an angle off all other families. -/
theorem exists_angle_notMem_families (i : Fin N) (k : Fin d) :
    ∃ θ : ℝ, ∀ j ≠ i, ∀ l, c i k (Circle.exp θ) ∉ range (c j l) := by
  have hF := (finite_iUnion fun j : {j // j ≠ i} => finite_iUnion fun l : Fin d =>
    finite_crossings (hc i) (hc j) (hx i j j.2.symm) k l).image Prod.fst
  obtain ⟨z, ⟨θ, -, rfl⟩, hz⟩ := (((Ioo_infinite (zero_lt_one' ℝ)).image
    ((Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])).mono
      Ioo_subset_Icc_self))).exists_notMem_finite hF
  exact ⟨θ, fun j hj l ⟨t, ht⟩ =>
    hz ⟨(Circle.exp θ, t), mem_iUnion.2 ⟨⟨j, hj⟩, mem_iUnion.2 ⟨l, ht.symm⟩⟩, rfl⟩⟩

/-- **Two points beside a circle.**  They are off all circles and in one region of any other
families, and a function that is constant on the regions differs at them by its jump. -/
theorem exists_points_beside (hj₀ : j₀ ≠ i) (k : Fin d) :
    ∃ q : Bool → S, (∀ x, q x ∉ ⋃ e, familySet c e) ∧
      (∀ j ≠ i, ∀ l ≠ i, ∀ x y,
        q x ∈ connectedComponentIn (offCurves (range ∘ c j) (range ∘ c l)) (q y)) ∧
      ∀ j ≠ i, ∀ (g : S → ℤ) (p : Fin d → ℤ),
        (∀ x ∈ offCurves (range ∘ c i) (range ∘ c j),
          ∀ y ∈ connectedComponentIn (offCurves (range ∘ c i) (range ∘ c j)) x, g y = g x) →
        HasTurns (c i) (c j) g p → g (q true) - g (q false) = p k := by
  obtain ⟨θ, hθ⟩ := exists_angle_notMem_families hc hx i k
  set s := sidePoint (c i k) θ
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j ≠ i, ∀ l, s ε ∉ range (c j l) := by
    refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
      eventually_all.2 fun l => ?_
    exact (tendsto_sidePoint (c i k) θ).eventually
      (((hc j).isClosed_range l).isOpen_compl.mem_nhds (hθ j hj l))
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ≠ i, s ε ∈ offCurves (range ∘ c i) (range ∘ c j) ∧
      s (-ε) ∈ offCurves (range ∘ c i) (range ∘ c j) :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
      eventually_sidePoint_mem_offCurves (hc i) (hc j) (hθ j hj)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1
    ((eventually_continuousAt_sidePoint (c i k) θ).and h2)
  obtain ⟨r', hr', h'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h3
  obtain ⟨ρ, hρ, hρr⟩ := exists_between (lt_min hr hr')
  have hnear := fun ε (hε : ε ∈ Icc (-ρ) ρ) => h (y := ε) (by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 hε).trans_lt (hρr.trans_le (min_le_left _ _)))
  have hcont : ContinuousOn s (Icc (-ρ) ρ) := fun ε hε => (hnear ε hε).1.continuousWithinAt
  have hpos : ∀ ε ∈ Ioc 0 ρ, ∀ j ≠ i, s ε ∈ offCurves (range ∘ c i) (range ∘ c j) ∧
      s (-ε) ∈ offCurves (range ∘ c i) (range ∘ c j) := fun ε hε =>
    h' ⟨hε.1, hε.2.trans_lt (hρr.trans_le (min_le_right _ _))⟩
  have hmem : ∀ x : Bool, (bif x then ρ else -ρ) ∈ Icc (-ρ) ρ := by
    rintro (_ | _) <;> simp [hρ.le]
  have hoff : ∀ x : Bool, ∀ j ≠ i, s (bif x then ρ else -ρ) ∈
      offCurves (range ∘ c i) (range ∘ c j) := by
    rintro (_ | _) j hj
    · exact (hpos ρ ⟨hρ, le_rfl⟩ j hj).2
    · exact (hpos ρ ⟨hρ, le_rfl⟩ j hj).1
  refine ⟨fun x => s (bif x then ρ else -ρ), fun x hx => ?_, fun j hj l hl x y => ?_,
    fun j hj g p hg hp => ?_⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hx
    obtain rfl | h := eq_or_ne e i
    · exact hoff x j₀ hj₀ (.inl he)
    · exact hoff x e h (.inr he)
  · refine (isPreconnected_Icc.image s hcont).subset_connectedComponentIn
      (mem_image_of_mem s (hmem y)) ?_ (mem_image_of_mem s (hmem x))
    rintro _ ⟨ε, hε, rfl⟩ (h0 | h0) <;> obtain ⟨m, hm⟩ := mem_iUnion.1 h0
    · exact (hnear ε hε).2 j hj m hm
    · exact (hnear ε hε).2 l hl m hm
  · obtain ⟨ε, h0, hε⟩ := ((hp k θ (hθ j hj)).and (Ioc_mem_nhdsGT hρ)).exists
    have hIoc : Ioc 0 ρ ⊆ Icc (-ρ) ρ := fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have h1 := hg (s ε) (hpos ε hε j hj).1 (s ρ)
      ((isPreconnected_Ioc.image s (hcont.mono hIoc)).subset_connectedComponentIn
        (mem_image_of_mem s hε) (by rintro _ ⟨t, ht, rfl⟩; exact (hpos t ht j hj).1)
        (mem_image_of_mem s ⟨hρ, le_rfl⟩))
    have h2 := hg (s (-ε)) (hpos ε hε j hj).2 (s (-ρ))
      ((isPreconnected_Ioc.image (fun t => s (-t)) (hcont.comp continuous_neg.continuousOn
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).subset_connectedComponentIn
        (mem_image_of_mem _ hε) (by rintro _ ⟨t, ht, rfl⟩; exact (hpos t ht j hj).2)
        (mem_image_of_mem _ ⟨hρ, le_rfl⟩))
    exact (congrArg₂ (· - ·) h1 h2).trans h0

/-- **Points beside the circles of one family** for every parity. -/
theorem exists_points_hasParity [CompactSpace S] (hj₀ : j₀ ≠ i)
    (μ : (H1 S →ₗ[ℤ] ℤ) →+ ZMod 2) :
    ∃ (n : ℕ) (q : Fin n → S), Even n ∧ (∀ x, q x ∉ ⋃ e, familySet c e) ∧
      (∀ j ≠ i, ∀ l ≠ i, ∃ σ : Fin n → Fin n, Involutive σ ∧ (∀ x, σ x ≠ x) ∧ ∀ x, q (σ x) ∈
        connectedComponentIn (offCurves (range ∘ c j) (range ∘ c l)) (q x)) ∧
      ∀ j ≠ i, HasParity μ (c i) (c j) q ∧ HasParity μ (c j) (c i) q := by
  choose q hq hpair hjump using exists_points_beside hc hx hj₀
  set K := {k : Fin d // μ (degree ⟨c i k, (hc i).continuous k⟩) = 1}
  let e := (Fintype.equivFin (K × Bool)).symm
  have key : ∀ j ≠ i, ∀ {g : S → ℤ} {p : Fin d → ℤ},
      (∀ x ∈ offCurves (range ∘ c i) (range ∘ c j),
        ∀ y ∈ connectedComponentIn (offCurves (range ∘ c i) (range ∘ c j)) x, g y = g x) →
      HasTurns (c i) (c j) g p → ((∑ x, g (q (e x).1 (e x).2) : ℤ) : ZMod 2) =
        μ (circleSum (c i) (hc i).continuous p) := by
    intro j hj g p hg hp
    rw [e.sum_comp fun y => g (q y.1 y.2), Fintype.sum_prod_type, Int.cast_sum]
    have h1 : ∀ k : K, ((∑ x, g (q k x) : ℤ) : ZMod 2) = p k := fun k => by
      rw [Fintype.sum_bool, ← hjump k j hj g p hg hp]
      push_cast
      exact (CharTwo.sub_eq_add _ _).symm
    have h2 : ∀ k, μ (p k • degree ⟨c i k, (hc i).continuous k⟩) =
        if μ (degree ⟨c i k, (hc i).continuous k⟩) = 1 then (p k : ZMod 2) else 0 := fun k => by
      rw [map_zsmul]
      split_ifs with h
      · rw [h, zsmul_one]
      · rw [(by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ h, smul_zero]
    simp only [h1, circleSum, map_sum, h2]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun k => μ (degree ⟨c i k, (hc i).continuous k⟩) = 1) _
      (fun k => Finset.mem_filter_univ k) fun k => (p k : ZMod 2)).symm
  refine ⟨_, fun x => q (e x).1 (e x).2, ?_, fun x => hq _ _, fun j hj l hl =>
    ⟨fun x => e.symm ((e x).1, !(e x).2), fun x => ?_, fun x h => ?_, fun x => ?_⟩, fun j hj => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_bool]
    exact even_two.mul_left _
  · simp
  · have := congrArg (fun y => (e y).2) h
    simp at this
  · simpa using hpair _ j hj l hl _ _
  · have h : HasParity μ (c i) (c j) fun x => q (e x).1 (e x).2 := fun _ g p _ hg hp _ =>
      key j hj (DomainBoundary.eq_on_regions_of_isPeriodicDomain hg) hp
    exact ⟨h, h.symm (hc i) (hc j) (hx i j hj.symm)⟩

omit hc hx [RiemannSurface S] in
/-- **Points for every parity** beside the circles of one family of a multi-diagram. -/
theorem AreFamilies.exists_hasParity {E : PointedDiagram}
    {c : Fin N → Fin E.d → Circle → E.Surface} (hc : AreFamilies E c) (i : Fin N)
    (μ : (H1 E.Surface →ₗ[ℤ] ℤ) →+ ZMod 2) :
    ∃ (n : ℕ) (q : Fin n → E.Surface), Even n ∧ (∀ x, q x ∉ ⋃ e, familySet c e) ∧
      (∀ j l, j ≠ i → l ≠ i → PairOff hc.multi j l q) ∧
      ∀ j ≠ i, HasParity μ (c i) (c j) q ∧ HasParity μ (c j) (c i) q := by
  have := E.isOfType.compactSpace
  have := Fin.nontrivial_iff_two_le.2 hc.two_le
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  obtain ⟨n, q, hn, hq, hpair, hμ⟩ :=
    exists_points_hasParity hc.multi.isCurveFamily_curve hc.crosses hj₀ μ
  exact ⟨n, q, hn, hq, fun j l hj hl => hpair j hj l hl, hμ⟩

end FurtherProofs.FloerNaturality
