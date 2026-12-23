/-
Torsion generators of two systems with one span are joined by classes of discs.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Position
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Twist
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateField
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ArcLifts
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameTriangle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Slide.Proofs.PeriodicDiscs
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Degree.Models
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Degree.MoveDegree

/-!
# Torsion generators of equivalent systems

In a model of a pointed surface the class of a torsion generator of two systems is, up to the span
of the circles, half the difference of the two winding vectors.  When the two systems have one
span, the classes of two torsion generators differ by a combination of the circles of the first
system, which is integral as the circles have dual classes.  So whole turns along these circles
balance arcs from the one generator to the other, and the arcs bound a disc: all torsion
generators are in one `Spin^c` structure.

## Main results

* `FurtherTheory.FloerNaturality.exists_hasDegreeDifference_of_isTorsionAt`: torsion generators are
  joined by a class.
* `FurtherTheory.FloerNaturality.isGradedSet_torsion`: they have exactly one relative degree.
-/

open FurtherProofs.DInvariant
open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherTheory.FloerNaturality

section Turns

variable {S : Type} [TopologicalSpace S] {d : ℕ}

/-- The sum of the turns along the paths of a chain. -/
def turnsSum (u : C(S, Circle)) : Chain S →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (turns u)

/-- Over a cycle it is the class of the cycle. -/
theorem chainClass_mul_eq_turnsSum {P : Chain S} (hP : IsCycle P) (u : C(S, Circle)) :
    (chainClass P (cls u) : ℂ) * (2 * π * Complex.I) = turnsSum u P := by
  rw [chainClass_mul_eq hP, turnsSum, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun γ _ => by rw [Rat.smul_def]

/-- The turns along arcs of the circles are increases of lifts. -/
theorem turnsSum_arcs (u : C(S, Circle)) {g : Fin d → Circle → S} {H : Fin d → ℝ → ℝ}
    (hH : ∀ k, Surgery.IsCircleLift u (g k) (H k)) (p q : Fin d → ℝ) :
    turnsSum u (arcs g p q) = ((∑ k, (H k (q k) - H k (p k)) : ℝ) : ℂ) * Complex.I := by
  simp only [turnsSum, arcs, map_sum, Finsupp.linearCombination_single, one_smul,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [turns_eq_of_lift (γ := arc (g k) (p k) (q k)) (F := fun t => H k (p k + t * (q k - p k)))
    ((hH k).1.comp (by fun_prop)).continuousOn fun t _ => ((hH k).2 _).symm]
  simp

end Turns

section Model

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x y : SymmetricProductSpace M.Surface n} {θ θ' ζ ζ' : Fin n → ℝ}

/-- The difference of the positions of one generator on the two systems is a cycle. -/
theorem isCycle_pair (hs : M.IsGeneral s)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x) :
    IsCycle (position (M.tether fun _ => true) M.circle θ -
      position (M.movedTether s fun _ => true) (M.movedCircle s) θ') := by
  have hbase : s M.base = M.base := hs.mem.2 (mem_of_mem_nhds M.disc_mem)
  have hsingle : ∀ (γ : Fin n → ℝ → M.Surface), (∀ k, Continuous (γ k)) →
      ∀ δ ∈ (∑ k, Finsupp.single (γ k) (1 : ℚ)).support, Continuous δ := by
    classical
    intro γ hγ δ hδ
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hδ)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
    exact hγ k
  refine isCycle_position_sub (z := M.base) M.circle_attaching.isCurveFamily.continuous
    (M.isCurveFamily_movedCircle s).continuous (hsingle _ M.stem_continuous)
    (hsingle _ fun k => s.continuous.comp (M.stem_continuous k)) (fun f => ?_) (fun f => ?_)
    (hx.trans hx'.symm)
  · simp [GradingModel.tether, signAngle, chainBoundary_single, M.stem_of_nonpos,
      M.stem_of_one_le]
  · simp [GradingModel.movedTether, signAngle, chainBoundary_single, M.stem_of_nonpos,
      M.stem_of_one_le, hbase, GradingModel.movedCircle]

/-- The class of a generator has integral values. -/
theorem exists_int_positionClass (hs : M.IsGeneral s)
    (hx : SymmetricProductSpace.mk (fun k => M.circle k (Circle.exp (θ k))) = x)
    (hx' : SymmetricProductSpace.mk (fun k => M.movedCircle s k (Circle.exp (θ' k))) = x)
    (v : H1 M.Surface) : ∃ m : ℤ, M.positionClass s θ θ' v = m := by
  obtain ⟨u, rfl⟩ := cls_surjective v
  rw [GradingModel.positionClass, chainClass_cls (isCycle_pair hs hx hx')]
  have hint : ∀ (γ : Fin n → ℝ → M.Surface),
      chainTurns u (∑ k, Finsupp.single (γ k) 1) = ((∑ k, turnsCount u (γ k) : ℤ) : ℚ) :=
    fun γ => by simp [chainTurns]
  simp only [position, arcs, GradingModel.tether, GradingModel.movedTether, map_add, map_sub, hint,
    ← Int.cast_add, ← Int.cast_sub]
  exact ⟨_, rfl⟩

/-- **Centred generators of two systems with one span are joined** by a class of discs. -/
theorem nonempty_whitneyClass_of_isCentredAt (hn : 0 < n) (hs : M.IsGeneral s)
    (hspan : M.movedSpan s ℚ ≤ M.standardSpan ℚ)
    (hx : x ∈ torus (range ∘ M.circle) ∩ torus (range ∘ M.movedCircle s))
    (hy : y ∈ torus (range ∘ M.circle) ∩ torus (range ∘ M.movedCircle s))
    (hcx : M.IsCentredAt s x) (hcy : M.IsCentredAt s y) :
    Nonempty (WhitneyClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s)) x y) := by
  have hlift : ∀ {c : Fin n → Circle → M.Surface} {p : SymmetricProductSpace M.Surface n},
      p ∈ torus (range ∘ c) →
      ∃ θ : Fin n → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (θ k))) = p := by
    rintro c p ⟨r, hr, hrp⟩
    choose w hw using hr
    choose θ hθ using fun k => Circle.exp_surjective (w k)
    exact ⟨θ, (congrArg _ (funext fun k => by rw [hθ, hw])).trans hrp⟩
  obtain ⟨θ, hθ⟩ := hlift hx.1
  obtain ⟨θ', hθ'⟩ := hlift hx.2
  obtain ⟨ζ, hζ⟩ := hlift hy.1
  obtain ⟨ζ', hζ'⟩ := hlift hy.2
  -- the classes differ by a combination of the circles
  have hmem : M.positionClass s θ θ' - M.positionClass s ζ ζ' ∈ M.standardSpan ℚ := by
    have h₁ := isCentred_iff_mem_sup.1 (hcx θ θ' hθ hθ')
    have h₂ := isCentred_iff_mem_sup.1 (hcy ζ ζ' hζ hζ')
    rw [sup_eq_left.2 hspan] at h₁ h₂
    have h := (M.standardSpan ℚ).smul_mem (2 : ℚ)⁻¹ (sub_mem h₁ h₂)
    convert h using 1
    module
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  obtain ⟨v, hv, -⟩ := M.isDualPair.exists_dual_classes M.circle_attaching M.dual_attaching
  -- which is integral
  have hint : ∀ k, ∃ m : ℤ, r k = m := fun k => by
    obtain ⟨m, hm⟩ := exists_int_positionClass hs hθ hθ' (v k)
    obtain ⟨m', hm'⟩ := exists_int_positionClass hs hζ hζ' (v k)
    have h := LinearMap.congr_fun hr (v k)
    refine ⟨m - m', ?_⟩
    rw [LinearMap.sub_apply, hm, hm', ← Int.cast_sub] at h
    rw [← h]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, circleClass_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)]
    · rw [show degree (M.generatorMap (.inl k)) (v k) = 1 by
        rw [← if_pos (rfl : k = k) (t := (1 : ℤ)) (e := 0)]
        exact hv k k]
      simp
    · rw [show degree (M.generatorMap (.inl j)) (v k) = 0 by
        rw [← if_neg hj (t := (1 : ℤ)) (e := 0)]
        exact hv j k]
      simp
  choose m hm using hint
  have hshift : ∀ (a : ℝ) (k : ℤ), Circle.exp (a + k * (2 * π)) = Circle.exp a := fun a k =>
    Circle.exp_eq_exp.2 ⟨k, rfl⟩
  have hg := M.circle_attaching.isCurveFamily
  have hg' := M.isCurveFamily_movedCircle s
  refine (FloerTheory.TorsionNonvanishing.nonempty_whitneyClass_iff_angles M.isOfType (by omega)
    hg hg').2 ⟨θ, fun k => ζ k + m k * (2 * π), ζ', θ', hθ, by simpa only [hshift] using hζ, hζ',
      hθ', fun u Ha Hb hHa hHb => ?_⟩
  -- the increases of the lifts
  have hpos : ∀ {θ θ' : Fin n → ℝ}, IsCycle (position (M.tether fun _ => true) M.circle θ -
      position (M.movedTether s fun _ => true) (M.movedCircle s) θ') →
      (M.positionClass s θ θ' (cls u) : ℂ) * (2 * π * Complex.I) =
        turnsSum u (M.tether fun _ => true).chain -
            turnsSum u (M.movedTether s fun _ => true).chain +
          ((∑ k, (Ha k (θ k) - Ha k (M.baseAngle k)) -
            ∑ k, (Hb k (θ' k) - Hb k (M.baseAngle k)) : ℝ) : ℂ) * Complex.I := fun {θ θ'} h => by
    rw [GradingModel.positionClass, chainClass_mul_eq_turnsSum h, position, position, map_sub,
      map_add, map_add, turnsSum_arcs u hHa, turnsSum_arcs u hHb]
    simp only [GradingModel.tether, GradingModel.movedTether, signAngle, if_true]
    push_cast
    ring
  have e := LinearMap.congr_fun hr (cls u)
  have e₁ := hpos (isCycle_pair hs hθ hθ')
  have e₂ := hpos (isCycle_pair hs hζ hζ')
  rw [LinearMap.sub_apply] at e
  have e₃ : ((∑ k, m k * Circle.degree (u.comp (M.generatorMap (.inl k))) : ℤ) : ℚ) =
      M.positionClass s θ θ' (cls u) - M.positionClass s ζ ζ' (cls u) := by
    rw [← e]
    simp [hm, LinearMap.sum_apply, degree_cls]
  have hturn : ∀ k, Ha k (ζ k + m k * (2 * π)) =
      Ha k (ζ k) + m k * Circle.degree (u.comp (M.generatorMap (.inl k))) * (2 * π) := fun k =>
    Circle.lift_add_int_mul (f := u.comp (M.generatorMap (.inl k))) (hHa k).1 (hHa k).2 _ _
  simp only [hturn]
  have e₄ : ((∑ k, (Ha k (θ k) - Ha k (ζ k)) - ∑ k, (Hb k (θ' k) - Hb k (ζ' k)) : ℝ) : ℂ) *
      Complex.I = ((∑ k, m k * Circle.degree (u.comp (M.generatorMap (.inl k))) : ℤ) : ℂ) *
        (2 * π * Complex.I) := by
    have := congrArg (fun q : ℚ => (q : ℂ) * (2 * π * Complex.I)) e₃
    simp only [Rat.cast_intCast, Rat.cast_sub, sub_mul, e₁, e₂] at this
    rw [this]
    simp only [Finset.sum_sub_distrib]
    push_cast
    ring
  have e₅ : ∑ k, (Ha k (θ k) - Ha k (ζ k)) - ∑ k, (Hb k (θ' k) - Hb k (ζ' k)) =
      ((∑ k, m k * Circle.degree (u.comp (M.generatorMap (.inl k))) : ℤ) : ℝ) * (2 * π) := by
    rw [← mul_assoc] at e₄
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e₄
  push_cast at e₅
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul] at e₅ ⊢
  linarith

/-- When the moved circles, carried to a surface, have no more windings than the standard ones,
their classes are combinations of those. -/
theorem movedSpan_le_of_windingSpan_le {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (h : windingSpan (range fun k => range (e ∘ M.movedCircle s k)) ≤
      windingSpan (range fun k => range (e ∘ M.circle k))) :
    M.movedSpan s ℚ ≤ M.standardSpan ℚ := by
  classical
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have hc : ∀ k, Topology.IsEmbedding (M.circle k) := fun k => (M.circle_attaching.1 k).isEmbedding
  obtain ⟨q, hq⟩ := FloerTheory.TriangleEdges.exists_combination_of_windingSpan_le
    (a := fun k => ⟨e ∘ M.movedCircle s k, e.continuous.comp (s.continuous.comp (hc k).continuous)⟩)
    (b := fun k => ⟨e ∘ M.circle k, e.continuous.comp (hc k).continuous⟩)
    (fun k => e.toHomeomorph.isEmbedding.comp (s.toHomeomorph.isEmbedding.comp (hc k)))
    (fun k => e.toHomeomorph.isEmbedding.comp (hc k)) h (Pi.single i 1)
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨fun k => -(q k : ℚ), ?_⟩
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := cls_surjective v
  have h₁ := hq (u.comp ⟨e.symm, e.symm.continuous⟩)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
    Pi.single_eq_same, one_mul] at h₁
  have e₁ : (u.comp ⟨e.symm, e.symm.continuous⟩).comp ⟨e ∘ M.movedCircle s i,
      e.continuous.comp (s.continuous.comp (hc i).continuous)⟩ =
      u.comp ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl i))) :=
    ContinuousMap.ext fun t => congrArg u (e.symm_apply_apply _)
  have e₂ : ∀ k, (u.comp ⟨e.symm, e.symm.continuous⟩).comp
      ⟨e ∘ M.circle k, e.continuous.comp (hc k).continuous⟩ = u.comp (M.generatorMap (.inl k)) :=
    fun k => ContinuousMap.ext fun t => congrArg u (e.symm_apply_apply _)
  simp only [e₁, e₂] at h₁
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, circleClass_apply, degree_cls, smul_eq_mul,
    neg_mul, Finset.sum_neg_distrib]
  have h₂ := congrArg (Int.cast : ℤ → ℚ) h₁
  push_cast at h₂
  linarith

end Model

variable {E : PointedDiagram}

/-- **Torsion generators of two systems with one span are joined by a class.** -/
theorem exists_hasDegreeDifference_of_isTorsionAt (hk : E.k = 1)
    (hspan : windingSpan (range (range ∘ E.upper)) ≤ windingSpan (range (range ∘ E.lower)))
    {x y : E.Generator} (hx : IsTorsionAt E x) (hy : IsTorsionAt E y) :
    ∃ m, E.HasDegreeDifference x y m := by
  obtain ⟨Ms, hMs⟩ := exists_isGradingFamily'
  set M := Ms E.d E.d_pos
  obtain ⟨e, s, hf⟩ := exists_isFrame E hk M (hMs E.d E.d_pos).1.exists_round
  set P := M.pairDiagram E.d_pos hf.general
  obtain ⟨g, hg⟩ := exists_equiv_of_isImageSet hf.isPointedDiffeomorphism
    (S := (univ : Set P.Generator)) (S' := (univ : Set E.Generator))
    fun _ _ _ _ _ _ => iff_of_true trivial trivial
  have hpre : ∀ z : E.Generator, ∃ (z' : P.Generator) (q : Fin E.d → M.Surface),
      z'.1 = SymmetricProductSpace.mk q ∧ z.1 = SymmetricProductSpace.mk (e ∘ q) := fun z => by
    obtain ⟨_, q, h₁, h₂⟩ := hg (g.symm ⟨z, trivial⟩)
    rw [g.apply_symm_apply] at h₂
    exact ⟨_, q, h₁, h₂⟩
  obtain ⟨x', q, hx', hxq⟩ := hpre x
  obtain ⟨y', r, hy', hyr⟩ := hpre y
  have hle : M.movedSpan s ℚ ≤ M.standardSpan ℚ := movedSpan_le_of_windingSpan_le e (by
    rw [hf.lower_eq, hf.upper_eq]
    exact hspan)
  obtain ⟨φ⟩ := nonempty_whitneyClass_of_isCentredAt E.d_pos hf.general hle x'.2 y'.2
    (hx' ▸ hf.isCentredAt hxq.symm hx) (hy' ▸ hf.isCentredAt hyr.symm hy)
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex P.isCurveFamily_lower
    P.isCurveFamily_upper P.crosses φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (p := M.base)
    (fun k h => P.w_notMem (0 : Fin 1) (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
    (fun k h => P.w_notMem (0 : Fin 1) (Or.inr (mem_iUnion.2 ⟨k, h⟩))) φ
  exact ⟨_, (hasDegreeDifference_iff_of_isPointedDiffeomorphism hf.isPointedDiffeomorphism rfl hx'
    hxq hy' hyr _).2 ⟨φ, μ, fun _ => n, hμ, fun _ => hn, rfl⟩⟩

/-- **The torsion generators of two systems with one span are a graded set.** -/
theorem isGradedSet_torsion (hk : E.k = 1)
    (hspan : windingSpan (range (range ∘ E.upper)) ≤ windingSpan (range (range ∘ E.lower))) :
    IsGradedSet E {x | IsTorsionAt E x} := fun x hx y hy => by
  obtain ⟨m, hm⟩ := exists_hasDegreeDifference_of_isTorsionAt hk hspan hx hy
  refine ⟨m, hm, fun m' hm' => ?_⟩
  have := hx _ (hm'.trans hm.symm)
  linarith

end FurtherTheory.FloerNaturality

end
