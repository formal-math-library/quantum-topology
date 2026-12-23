/-
Lemmas only: torsion generators of two systems are joined when the windings split off.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.TorsionJoined
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangedLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopTransfer
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Degree.Models
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Degree.MoveDegree

/-!
# Torsion generators in one structure

Two generators with torsion `Spin^c` structure have positions that differ, up to a multiple, by
windings of the circles.  When the span of these windings is pure, as for two complete systems whose
handlebodies make a connected sum of copies of `S¹ × S²`, the positions differ by windings of the
circles themselves, so a class of discs joins the two generators.

## Main definitions

* `FurtherProofs.FloerNaturality.IsPureIn`: a submodule with every element that has a multiple in
  it.

## Main results

* `FurtherProofs.FloerNaturality.hasOneTorsionClass_of_isPureIn`: all torsion generators of two
  families lie in one `Spin^c` structure.
-/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open _root_.FloerTheory.AbsoluteGrading hiding turnsSum
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.FloerNaturality

section Model

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x y : SymmetricProductSpace M.Surface n}

/-- Integral classes in the span of the circles are integral combinations of them. -/
def HasSplitSpan (M : GradingModel n) (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) : Prop :=
  ∀ L : H1 M.Surface →ₗ[ℤ] ℚ, L ∈ M.standardSpan ℚ ⊔ M.movedSpan s ℚ → (∀ v, ∃ m : ℤ, L v = m) →
    ∃ p q : Fin n → ℤ, ∀ u : C(M.Surface, Circle),
      L (cls u) = (∑ k, p k * Circle.degree (u.comp (M.generatorMap (.inl k))) +
        ∑ k, q k * Circle.degree (u.comp ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp
          (M.generatorMap (.inl k)))) : ℤ)

/-- **Centred generators are joined** by a class when the span of the circles splits off. -/
theorem nonempty_whitneyClass_of_hasSplitSpan (hn : 0 < n) (hs : M.IsGeneral s)
    (hspan : HasSplitSpan M s)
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
  have hmem : M.positionClass s θ θ' - M.positionClass s ζ ζ' ∈
      M.standardSpan ℚ ⊔ M.movedSpan s ℚ := by
    have h₁ := isCentred_iff_mem_sup.1 (hcx θ θ' hθ hθ')
    have h₂ := isCentred_iff_mem_sup.1 (hcy ζ ζ' hζ hζ')
    have h := (M.standardSpan ℚ ⊔ M.movedSpan s ℚ).smul_mem (2 : ℚ)⁻¹ (sub_mem h₁ h₂)
    convert h using 1
    module
  obtain ⟨m, m', hm⟩ := hspan _ hmem fun v => by
    obtain ⟨a, ha⟩ := exists_int_positionClass hs hθ hθ' v
    obtain ⟨b, hb⟩ := exists_int_positionClass hs hζ hζ' v
    exact ⟨a - b, by rw [LinearMap.sub_apply, ha, hb, ← Int.cast_sub]⟩
  have hshift : ∀ (a : ℝ) (k : ℤ), Circle.exp (a + k * (2 * π)) = Circle.exp a := fun a k =>
    Circle.exp_eq_exp.2 ⟨k, rfl⟩
  have hg := M.circle_attaching.isCurveFamily
  have hg' := M.isCurveFamily_movedCircle s
  refine (FloerTheory.TorsionNonvanishing.nonempty_whitneyClass_iff_angles M.isOfType (by omega)
    hg hg').2 ⟨θ, fun k => ζ k + m k * (2 * π), fun k => ζ' k - m' k * (2 * π), θ', hθ,
      by simpa only [hshift] using hζ, ?_, hθ', fun u Ha Hb hHa hHb => ?_⟩
  · have hsub : ∀ k, ζ' k - m' k * (2 * π) = ζ' k + ((-m' k : ℤ) : ℝ) * (2 * π) := fun k => by
      push_cast
      ring
    simpa only [hsub, hshift] using hζ'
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
  have e := hm u
  have e₁ := hpos (isCycle_pair hs hθ hθ')
  have e₂ := hpos (isCycle_pair hs hζ hζ')
  rw [LinearMap.sub_apply] at e
  have hturn : ∀ k (r : ℤ), Ha k (ζ k + r * (2 * π)) =
      Ha k (ζ k) + r * Circle.degree (u.comp (M.generatorMap (.inl k))) * (2 * π) := fun k r =>
    Circle.lift_add_int_mul (f := u.comp (M.generatorMap (.inl k))) (hHa k).1 (hHa k).2 _ _
  have hturn' : ∀ k, Hb k (ζ' k - m' k * (2 * π)) =
      Hb k (ζ' k) - m' k * Circle.degree (u.comp ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp
        (M.generatorMap (.inl k)))) * (2 * π) := fun k => by
    have := Circle.lift_add_int_mul (f := u.comp ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp
      (M.generatorMap (.inl k)))) (hHb k).1 (hHb k).2 (ζ' k) (-m' k)
    push_cast at this
    rw [sub_eq_add_neg, ← neg_mul, this]
    ring
  simp only [hturn, hturn']
  have e₄ : ((∑ k, (Ha k (θ k) - Ha k (ζ k)) - ∑ k, (Hb k (θ' k) - Hb k (ζ' k)) : ℝ) : ℂ) *
      Complex.I = ((∑ k, m k * Circle.degree (u.comp (M.generatorMap (.inl k))) +
        ∑ k, m' k * Circle.degree (u.comp ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp
          (M.generatorMap (.inl k)))) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    have := congrArg (fun q : ℚ => (q : ℂ) * (2 * π * Complex.I)) e
    simp only [Rat.cast_intCast, Rat.cast_sub, sub_mul, e₁, e₂] at this
    rw [← this]
    simp only [Finset.sum_sub_distrib]
    push_cast
    ring
  have e₅ : ∑ k, (Ha k (θ k) - Ha k (ζ k)) - ∑ k, (Hb k (θ' k) - Hb k (ζ' k)) =
      ((∑ k, m k * Circle.degree (u.comp (M.generatorMap (.inl k))) +
        ∑ k, m' k * Circle.degree (u.comp ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp
          (M.generatorMap (.inl k)))) : ℤ) : ℝ) * (2 * π) := by
    rw [← mul_assoc] at e₄
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e₄
  push_cast at e₅
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, Finset.sum_mul] at e₅ ⊢
  linarith

end Model

/-- A submodule with every element that has a multiple in it. -/
def IsPureIn {M : Type*} [AddCommGroup M] (W : Submodule ℤ M) : Prop :=
  ∀ (L : M) (n : ℤ), n ≠ 0 → n • L ∈ W → L ∈ W

section Carried

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The span of the circles splits off when it does so on another surface. -/
theorem hasSplitSpan_of_isPureIn (e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (h : IsPureIn (windingSpan (range fun k => range (e ∘ M.circle k)) ⊔
      windingSpan (range fun k => range (e ∘ M.movedCircle s k)))) : HasSplitSpan M s := by
  intro L hL hint
  choose L' hL' using hint
  let Λ : H1 M.Surface →ₗ[ℤ] ℤ := AddMonoidHom.toIntLinearMap ⟨⟨L', by
    have := hL' 0
    rw [map_zero] at this
    exact_mod_cast this.symm⟩, fun v w => by
      have := hL' (v + w)
      rw [map_add, hL', hL'] at this
      exact_mod_cast this.symm⟩
  have hΛ : ∀ v, L v = Λ v := hL'
  obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.1 hL
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hA
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hB
  obtain ⟨⟨N, hN⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim r q)
  choose p hp using hint
  have hc : ∀ k, Topology.IsEmbedding (M.circle k) := fun k =>
    (M.circle_attaching.1 k).isEmbedding
  let a : Fin n → C(Circle, S) := fun k => ⟨e ∘ M.circle k, e.continuous.comp (hc k).continuous⟩
  let b : Fin n → C(Circle, S) := fun k =>
    ⟨e ∘ M.movedCircle s k, e.continuous.comp (s.continuous.comp (hc k).continuous)⟩
  have ha : ∀ k, Topology.IsEmbedding (a k) := fun k => e.toHomeomorph.isEmbedding.comp (hc k)
  have hb : ∀ k, Topology.IsEmbedding (b k) := fun k =>
    e.toHomeomorph.isEmbedding.comp (s.toHomeomorph.isEmbedding.comp (hc k))
  have hmem : N • Λ.comp (pullback (⟨e, e.continuous⟩ : C(M.Surface, S))) ∈
      windingSpan (range fun k => range (a k)) ⊔ windingSpan (range fun k => range (b k)) := by
    have : N • Λ.comp (pullback (⟨e, e.continuous⟩ : C(M.Surface, S))) =
        ∑ k, p (.inl k) • degree (a k) + ∑ k, p (.inr k) • degree (b k) := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨u, rfl⟩ := cls_surjective v
      have e₁ : ∀ k, ((p (.inl k) : ℤ) : ℚ) = N * r k := fun k => by simpa using hp (.inl k)
      have e₂ : ∀ k, ((p (.inr k) : ℤ) : ℚ) = N * q k := fun k => by simpa using hp (.inr k)
      have e₃ := hΛ (cls (u.comp ⟨e, e.continuous⟩))
      rw [← hAB, ← hr, ← hq] at e₃
      refine Int.cast_injective (α := ℚ) ?_
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, pullback_cls, LinearMap.add_apply,
        LinearMap.sum_apply, smul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_sum, e₁, e₂, ← e₃,
        circleClass_apply, degree_cls, mul_add, Finset.mul_sum, mul_assoc]
      rfl
    rw [this]
    exact Submodule.add_mem_sup
      (sum_mem fun k _ => Submodule.smul_mem _ _ (degree_mem_windingSpan (ha k) ⟨k, rfl⟩))
      (sum_mem fun k _ => Submodule.smul_mem _ _ (degree_mem_windingSpan (hb k) ⟨k, rfl⟩))
  obtain ⟨A', hA', B', hB', hAB'⟩ := Submodule.mem_sup.1 (h _ N (nonZeroDivisors.ne_zero hN) hmem)
  obtain ⟨p₁, rfl⟩ := (mem_windingSpan_iff ha).1 hA'
  obtain ⟨p₂, rfl⟩ := (mem_windingSpan_iff hb).1 hB'
  refine ⟨p₁, p₂, fun u => ?_⟩
  have e₀ : (u.comp ⟨e.symm, e.symm.continuous⟩).comp (⟨e, e.continuous⟩ : C(M.Surface, S)) = u :=
    ContinuousMap.ext fun z => congrArg u (e.symm_apply_apply z)
  have e₁ := LinearMap.congr_fun hAB' (cls (u.comp ⟨e.symm, e.symm.continuous⟩))
  rw [LinearMap.add_apply, circleSum_cls, circleSum_cls, LinearMap.comp_apply, pullback_cls,
    e₀] at e₁
  have e₂ : ∀ k, (u.comp ⟨e.symm, e.symm.continuous⟩).comp ⟨a k, (ha k).continuous⟩ =
      u.comp (M.generatorMap (.inl k)) := fun k =>
    ContinuousMap.ext fun t => congrArg u (e.symm_apply_apply _)
  have e₃ : ∀ k, (u.comp ⟨e.symm, e.symm.continuous⟩).comp ⟨b k, (hb k).continuous⟩ =
      u.comp ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl k))) :=
    fun k => ContinuousMap.ext fun t => congrArg u (e.symm_apply_apply _)
  simp only [hΛ, ← e₁, e₂, e₃]

end Carried

/-- **Torsion generators are joined by a class** when the span of the circles splits off. -/
theorem exists_hasDegreeDifference_of_isPureIn {E : PointedDiagram} (hk : E.k = 1)
    (hspan : IsPureIn
      (windingSpan (range (range ∘ E.lower)) ⊔ windingSpan (range (range ∘ E.upper))))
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
  have hsplit : HasSplitSpan M s := hasSplitSpan_of_isPureIn e (by
    rw [hf.lower_eq, hf.upper_eq]
    exact hspan)
  obtain ⟨φ⟩ := nonempty_whitneyClass_of_hasSplitSpan E.d_pos hf.general hsplit x'.2 y'.2
    (hx' ▸ hf.isCentredAt hxq.symm hx) (hy' ▸ hf.isCentredAt hyr.symm hy)
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex P.isCurveFamily_lower
    P.isCurveFamily_upper P.crosses φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (p := M.base)
    (fun k h => P.w_notMem (0 : Fin 1) (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
    (fun k h => P.w_notMem (0 : Fin 1) (Or.inr (mem_iUnion.2 ⟨k, h⟩))) φ
  exact ⟨_, (hasDegreeDifference_iff_of_isPointedDiffeomorphism hf.isPointedDiffeomorphism rfl hx'
    hxq hy' hyr _).2 ⟨φ, μ, fun _ => n, hμ, fun _ => hn, rfl⟩⟩

/-- **The torsion generators of two families are in one structure** when their span splits off. -/
theorem hasOneTorsionClass_of_isPureIn {N : ℕ} {D : MultiDiagram N} {a b : Fin N} (hk : D.k = 1)
    (m : Fin D.k) (hab : a ≠ b) (h : IsPureIn (familySpan D a ⊔ familySpan D b)) :
    HasOneTorsionClass D m a b := fun x y hx hy => by
  obtain ⟨d, φ, μ, n, hμ, hn, -⟩ := exists_hasDegreeDifference_of_isPureIn (E := D.pair a b hab)
    hk h ((isTorsionAt_iff_isTorsionGenerator (E := D.pair a b hab) hk m x).2 hx)
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair a b hab) hk m y).2 hy)
  exact ⟨φ, μ, n m, hμ, hn m⟩

end FurtherProofs.FloerNaturality
