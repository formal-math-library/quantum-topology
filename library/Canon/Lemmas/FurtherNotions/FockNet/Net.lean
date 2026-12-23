/-
The Fock net is a conformal net.
-/
import Canon.Lemmas.ConformalNet.SmoothLimit
import Canon.Lemmas.FurtherNotions.FockNet.HalfDensityLimit
import Canon.Lemmas.FurtherNotions.FockNet.Operators
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The Fock net is conformal

The net of all operators on the Fock spaces of the square-integrable functions on intervals is a
conformal net: it is continuous, and an interval and its mirror image act from both sides on the
operators of a larger interval.

## Main results

* `FurtherNotions.FockNet.isConformal`: it is a conformal net.
-/

open ConformalNet Filter GroupVonNeumann Interval Topology VonNeumannAlgebra
open PairNet (orient)
open SmallNets (reverses)
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.FockNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {I J : Interval}

/-- The action depends continuously on the embedding. -/
theorem eventually_inner_op {f : ℕ → Emb I J} {g : Emb I J} (h : Emb.TendstoSmooth f g)
    (ξ η : Fock (Square J)) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x : Op I, ‖x‖ ≤ 1 →
      ‖⟪ξ, op (f n) x η⟫_ℂ - ⟪ξ, op g x η⟫_ℂ‖ ≤ ε := by
  filter_upwards [h.eventually_isPreserving_iff,
    eventually_inner_quant (tendsto_adjoint_halfDensity h) ξ η ε hε] with n hn hc x hx
  have hr : reverses (f n) = reverses g := by simp [reverses, hn]
  rw [op, op, hr]
  exact hc _ ((PairNet.norm_orient_le _ x).trans hx)

/-- An interval that is cut in two halves by an embedding and a reversing one acts from both
sides. -/
theorem exists_extends {D : Interval} (j : Emb J I) (σ τ : Emb J D) (hj : j.IsPreserving)
    (hσ : σ.IsPreserving) (hτ : ¬ τ.IsPreserving)
    (hd : Disjoint (interior σ.range) (interior τ.range)) (hc : σ.range ∪ τ.range = D.carrier) :
    net.ExtendsToDouble (net.alg I) (net.map j) σ τ := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_doubleHom (halfDensity j) (halfDensity σ) (halfDensity τ)
    (inner_halfDensity σ τ hd) fun l => by
      obtain ⟨g, hg⟩ := exists_halfDensity_eq σ τ hc (rest (halfDensity σ) l) fun ξ =>
        inner_apply_rest _ ξ _
      exact ⟨coproj (halfDensity σ) l, g, hg ▸ apply_coproj_add_rest _ l⟩
  refine ⟨EllTwo.standard (Index (Square I)), Φ.comp (net.alg D).alg.toStarSubalgebra.subtype, h1 _,
    fun x => ?_, fun x => ?_⟩
  · have e1 := op_of_isPreserving hσ x.1
    have e2 := op_of_isPreserving hj x.1
    exact (congrArg Φ e1).trans ((h2 x.1).trans (congrArg _ e2.symm))
  · have e1 := op_of_not_isPreserving hτ x.1
    have e2 := op_of_isPreserving hj x.1
    refine (congrArg Φ e1).trans ((h3 _).trans (congrArg _ ?_))
    exact (quant_transpose _ _).trans (congrArg _ e2.symm)

/-- The vacuum sector axiom at an end: an interval and its mirror image act from both sides. -/
theorem exists_extends_mirror {D : Interval} (j : Emb J I) (σ τ : Emb J D) (c : ℝ)
    (hj : j.IsPreserving) (hσ : ∀ x, (σ x : ℝ) = x) (hτ : ∀ x, (τ x : ℝ) = 2 * c - x)
    (hD : c = J.lo ∧ D = J.doubleLo ∨ c = J.hi ∧ D = J.doubleHi) :
    net.ExtendsToDouble (net.alg I) (net.map j) σ τ := by
  have hrσ : σ.range = Set.Icc J.lo J.hi := Set.ext fun t =>
    ⟨fun ⟨x, hx⟩ => (hσ x).symm.trans hx ▸ x.2, fun ht => ⟨⟨t, ht⟩, hσ _⟩⟩
  have hrτ : τ.range = Set.Icc (2 * c - J.hi) (2 * c - J.lo) := Set.ext fun t => by
    refine ⟨fun ⟨x, hx⟩ => ?_, fun ht => ⟨⟨2 * c - t, ?_, ?_⟩, ?_⟩⟩
    · rw [← (hτ x).symm.trans hx]
      exact ⟨sub_le_sub_left x.2.2 _, sub_le_sub_left x.2.1 _⟩
    · linarith [ht.2]
    · linarith [ht.1]
    · exact (hτ _).trans (sub_sub_cancel _ t)
  refine exists_extends j σ τ hj (fun a b h => ?_) ((Emb.not_isPreserving_iff τ).2 fun a b h => ?_)
    ?_ ?_
  · rw [← Subtype.coe_lt_coe, hσ, hσ]
    exact h
  · rw [← Subtype.coe_lt_coe, hτ, hτ]
    exact sub_lt_sub_left (Subtype.coe_lt_coe.2 h) _
  · rw [hrσ, hrτ, interior_Icc, interior_Icc, Set.Ioo_disjoint_Ioo]
    rcases hD with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (min_le_right _ _).trans (le_max_of_le_left (by linarith))
    · exact (min_le_left _ _).trans (le_max_of_le_right (by linarith))
  · have := J.lt
    rw [hrσ, hrτ, Set.Icc_union_Icc' (by rcases hD with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith)
      (by rcases hD with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith), carrier]
    rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [doubleLo]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · simp only [doubleHi]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]

instance (I : Interval) : TopologicalSpace.SeparableSpace (Square I) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- **The Fock net is a conformal net.** -/
theorem isConformal : net.IsConformal where
  continuous f g h ξ η ε hε := (eventually_inner_op h ξ η ε hε).mono fun _ hn x hx => hn x.1 hx
  locality f g h x y := Subtype.ext (quant_commute _ _ (inner_halfDensity f g h) _ _)
  strongAdditivity := isGeneratedBy
  split := exists_splitHom
  innerCovariance {I} f hr hfix := exists_unitary f hr <| by
    obtain ⟨ε, hε, hfix⟩ := hfix
    refine f.isPreserving_or_strictAnti.resolve_right fun ha => ?_
    have h := ha (Emb.lo_lt_hi I)
    rw [hfix ⟨I.lo, I.lo_mem⟩ (Or.inl (lt_add_of_pos_right _ hε)),
      hfix ⟨I.hi, I.hi_mem⟩ (Or.inr (sub_lt_self _ hε))] at h
    exact lt_asymm h (Emb.lo_lt_hi I)
  vacuumSectorLo I m h h' := exists_extends_mirror _ _ _ I.lo (fun _ _ hab => hab) (fun _ => rfl)
    (fun _ => rfl) (Or.inl ⟨rfl, rfl⟩)
  vacuumSectorHi I m h h' := exists_extends_mirror _ _ _ I.hi (fun _ _ hab => hab) (fun _ => rfl)
    (fun _ => rfl) (Or.inr ⟨rfl, rfl⟩)
  separable I := inferInstanceAs (TopologicalSpace.SeparableSpace (Fock (Square I)))

end FurtherNotions.FockNet
