/-
The whole turns of a class of discs from a common point to itself along the circles of one family.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.MINUS.Spanned
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel

/-!
# Turns of loops

The boundary of a class of discs from a common point of two tori to itself goes a whole number of
times round each circle of the two families.  These are the numbers by which the domain of the class
jumps across the circles.  As the domain is bounded by the turns along both families, these have sum
zero in homology.

## Main definitions

* `FurtherProofs.FloerNaturality.HasTurns`: a function that jumps by given numbers.

## Main results

* `FurtherProofs.FloerNaturality.exists_hasTurns`: the turns of a loop;
* `FurtherProofs.FloerNaturality.HasTurns.circleSum_add_eq_zero`: turns along both families.
-/

open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.DomainDetermines FloerAnalysis.Surgery Bruschlinsky
open FloerTheory.AbsoluteGrading (circleSum circleSum_cls)
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.FloerNaturality

section Span

variable {S : Type} [TopologicalSpace S] {d : ℕ} {a : Fin d → Circle → S}
  (ha : ∀ k, Topology.IsEmbedding (a k))
include ha

/-- The turns round the circles lie in their span. -/
theorem circleSum_mem_windingSpan (p : Fin d → ℤ) :
    circleSum a (fun k => (ha k).continuous) p ∈ windingSpan (range (range ∘ a)) :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (degree_mem_windingSpan (γ := ⟨a k, (ha k).continuous⟩) (ha k) ⟨k, rfl⟩)

/-- The span consists of the turns round the circles. -/
theorem exists_circleSum_eq {L : H1 S →ₗ[ℤ] ℤ} (hL : L ∈ windingSpan (range (range ∘ a))) :
    ∃ p, circleSum a (fun k => (ha k).continuous) p = L := by
  have hle : windingSpan (range (range ∘ a)) ≤
      Submodule.span ℤ (range fun k => degree ⟨a k, (ha k).continuous⟩) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨γ, hγ, ⟨k, hk⟩, rfl⟩
    obtain ⟨ε, hε⟩ := exists_degree_eq_smul (γ' := ⟨a k, (ha k).continuous⟩) hγ (ha k) hk.symm
    exact hε ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hle hL)

end Span

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Circle → S}
  {f f' : S → ℤ} {p p' q : Fin d → ℤ}

/-- Off the circles of `b` the function `f` jumps by `p k` across the circle `a k`. -/
def HasTurns (a b : Fin d → Circle → S) (f : S → ℤ) (p : Fin d → ℤ) : Prop :=
  ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump f (a k) t (p k)

/-- Jumps are added. -/
theorem HasTurns.add (h : HasTurns a b f p) (h' : HasTurns a b f' p') :
    HasTurns a b (f + f') (p + p') :=
  fun k t ht => (h k t ht).add (h' k t ht)

/-- Jumps are subtracted. -/
theorem HasTurns.sub (h : HasTurns a b f p) (h' : HasTurns a b f' p') :
    HasTurns a b (f - f') (p - p') :=
  fun k t ht => (h k t ht).sub (h' k t ht)

variable [RiemannSurface S] [Nonempty S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hab : Crosses a b)
include ha hb

omit [Nonempty S] in
include hab in
/-- The jumps are unique. -/
theorem HasTurns.unique (h : HasTurns a b f p) (h' : HasTurns a b f p') : p = p' :=
  funext fun k => by
    obtain ⟨t, ht⟩ := exists_angle_notMem ha hb hab k
    exact (h k t ht).unique (h' k t ht)

/-- **The turns of a loop** along both families. -/
theorem exists_hasTurns {x : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) :
    ∃ p q, HasTurns a b f p ∧ HasTurns b a f q := by
  have key : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → ∀ {s t : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) =
        SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) →
      ∃ n : Fin d → ℤ, ∀ k, t k = s k + n k * (2 * π) := fun {c} hc {s t} h => by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    suffices ∀ k, ∃ n : ℤ, t k = s k + n * (2 * π) from Classical.skolem.1 this
    intro k
    have e : c k (Circle.exp (t k)) = c (σ k) (Circle.exp (s (σ k))) := congrFun hσ k
    have hk : σ k = k := by
      by_contra h'
      exact disjoint_left.1 (hc.disjoint h') ⟨_, rfl⟩ ⟨_, e⟩
    rw [hk] at e
    exact Circle.exp_eq_exp.1 (hc.injective k e)
  obtain ⟨s, t, s', t', hs, ht, hs', ht', h, h'⟩ := exists_boundary_jumps ha hb hf
  obtain ⟨p, hp⟩ := key ha (hs.trans ht.symm)
  obtain ⟨q, hq⟩ := key hb (hs'.trans ht'.symm)
  refine ⟨p, q, fun k θ hθ => ?_, fun k θ hθ => ?_⟩
  · have := h k θ hθ
    rwa [hp k, crossCount_add_int_mul] at this
  · have := h' k θ hθ
    rwa [hq k, crossCount_add_int_mul] at this

omit [Nonempty S] in
include hab in
/-- **The turns along both families** of a domain have sum zero in homology. -/
theorem HasTurns.circleSum_add_eq_zero [CompactSpace S]
    (hf : ∀ w ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 w, f z = f w)
    (hp : HasTurns a b f p) (hq : HasTurns b a f q) :
    circleSum a ha.continuous p + circleSum b hb.continuous q = 0 := by
  refine LinearMap.ext fun κ => ?_
  obtain ⟨u, rfl⟩ := cls_surjective κ
  have hC : ∀ i : Fin 2, IsCurveFamily ((![a, b] : Fin 2 → Fin d → Circle → S) i) := fun i => by
    fin_cases i <;> assumption
  choose H hH using fun i k => exists_isCircleLift u ((hC i).continuous k)
  have hfin : ∀ k l, (range (a k) ∩ range (b l)).Finite := fun k l =>
    (finite_curves_inter ha hb hab).subset (inter_subset_inter
      (subset_iUnion (fun k => range (a k)) k) (subset_iUnion (fun k => range (b k)) l))
  have key := sum_jump_mul_degree_eq_zero hC (f := f) (A := ![p, q]) (u := u) (H := H) ?_ ?_ ?_ hH
    (n := fun i k => Circle.degree (u.comp ⟨_, (hC i).continuous k⟩))
    (fun i k θ => Circle.lift_add_two_pi (f := u.comp ⟨_, (hC i).continuous k⟩) (hH i k).1
      (hH i k).2 θ)
  · rw [Fin.sum_univ_two] at key
    simpa [circleSum_cls] using key
  · intro i j hij k l
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hfin k l
      | (rw [inter_comm]; exact hfin l k)
  · intro w hw
    refine hf w fun h => hw ?_
    rcases h with h | h
    · exact mem_iUnion.2 ⟨0, h⟩
    · exact mem_iUnion.2 ⟨1, h⟩
  · intro i k θ h
    fin_cases i
    · exact hp k θ fun j hj => h (mem_iUnion₂.2 ⟨1, by decide, mem_iUnion.2 ⟨j, hj⟩⟩)
    · exact hq k θ fun j hj => h (mem_iUnion₂.2 ⟨0, by decide, mem_iUnion.2 ⟨j, hj⟩⟩)

end FurtherProofs.FloerNaturality
