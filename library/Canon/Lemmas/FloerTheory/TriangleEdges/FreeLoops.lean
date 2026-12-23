/-
Loops at a common point of two equivalent families of circles with all jumps across one of them.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.FloerAnalysis.MINUS.Spanned
import Canon.Lemmas.FloerAnalysis.MOV.Systems

/-!
# Loops of classes between equivalent families

Isotopies and handleslides keep the span of the windings along the circles.  So when two families
are equivalent, going any numbers of times along the circles of one of them can be undone along
those of the other, and every common point of their tori has a class to itself whose domain jumps
by any given numbers across the circles of either family: these are the periodic classes of the
pair of a triangle map (Ozsváth and Szabó, proof of Theorem 9.5).

## Main results

* `FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies`: equal spans.
* `FloerTheory.TriangleEdges.exists_loop_jumps_first`,
  `FloerTheory.TriangleEdges.exists_loop_jumps_second`: the classes.
-/

open Set Metric Function Topology Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FloerTheory.TriangleEdges

section Span

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {A : Set S} {z : S}
  {n m : ℕ} {d : ℕ}

omit [T2Space S] in
/-- An isotopy keeps the span of the windings. -/
theorem windingSpan_le_of_isotopy {f : Fin n → Circle → S} {f' : Fin m → Circle → S}
    (h : IsSmoothCircleIsotopy A f f') :
    windingSpan (range (range ∘ f)) ≤ windingSpan (range (range ∘ f')) :=
  Submodule.span_le.2 fun _ ⟨_, h₁, h₂, h₃⟩ => h₃ ▸ h.degree_mem_windingSpan h₁ h₂

/-- A handleslide keeps the span of the windings. -/
theorem windingSpan_le_of_handleslide {f : Fin n → Circle → S} {f' : Fin m → Circle → S}
    (h : IsSmoothHandleslide A f f') :
    windingSpan (range (range ∘ f)) ≤ windingSpan (range (range ∘ f')) :=
  Submodule.span_le.2 fun _ ⟨_, h₁, h₂, h₃⟩ => h₃ ▸ h.degree_mem_windingSpan h₁ h₂

/-- Equivalent families span the same windings. -/
theorem windingSpan_eq_of_areEquivalentFamilies {γ γ' : Fin d → Circle → S}
    (h : AreEquivalentFamilies z γ γ') :
    windingSpan (range (range ∘ γ)) = windingSpan (range (range ∘ γ')) := by
  induction h with
  | refl => rfl
  | tail _ hm ih =>
    refine ih.trans ?_
    rcases hm with hi | ⟨δ, hs, hi⟩
    · exact (windingSpan_le_of_isotopy hi).antisymm
        (windingSpan_le_of_isotopy (MOV.isSmoothCircleIsotopy_symm hi))
    · exact ((windingSpan_le_of_handleslide hs).trans (windingSpan_le_of_isotopy hi)).antisymm
        ((windingSpan_le_of_isotopy (MOV.isSmoothCircleIsotopy_symm hi)).trans
          (windingSpan_le_of_handleslide (MOV.isSmoothHandleslide_symm hs)))

omit [T2Space S] [ChartedSpace ℂ S] in
/-- A combination of the windings along circles of a family with larger span is one of those along
the larger family. -/
theorem exists_combination_of_windingSpan_le {a b : Fin d → C(Circle, S)}
    (ha : ∀ k, IsEmbedding (a k)) (hb : ∀ k, IsEmbedding (b k))
    (h : windingSpan (range fun k => range (a k)) ≤ windingSpan (range fun k => range (b k)))
    (p : Fin d → ℤ) :
    ∃ q : Fin d → ℤ, ∀ u : C(S, Circle),
      ∑ k, p k * Circle.degree (u.comp (a k)) + ∑ k, q k * Circle.degree (u.comp (b k)) = 0 := by
  have hle : windingSpan (range fun k => range (b k)) ≤
      Submodule.span ℤ (range fun k => degree (b k)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨γ, hγ, ⟨k, hk⟩, rfl⟩
    obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (hb k) hk.symm
    exact hε ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hmem : ∑ k, p k • degree (a k) ∈ Submodule.span ℤ (range fun k => degree (b k)) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (hle (h (degree_mem_windingSpan (ha k) ⟨k, rfl⟩)))
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  refine ⟨-q, fun u => ?_⟩
  have := LinearMap.congr_fun hq (cls u)
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, degree_cls,
    smul_eq_mul] at this
  simp [this]

end Span

/-- Whole turns pass every angle that often. -/
theorem crossCount_add_int_mul (θ s : ℝ) (n : ℤ) : crossCount θ s (s + n * (2 * π)) = n := by
  have e : (s + n * (2 * π) - θ) / (2 * π) = (s - θ) / (2 * π) + n := by
    field_simp
    exact add_sub_right_comm _ _ _
  rw [crossCount, e, Int.floor_add_intCast]
  exact add_sub_cancel_left _ _

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g d : ℕ} {a b : Fin d → Circle → S} {θ : SymmetricProductSpace S d}

/-- **A class with given jumps.**  When going `p k` times along the circles of one family and
`q k` times along those of the other turns no map to the circle, some class from a common point
of the two tori to itself jumps by these numbers across the two families. -/
theorem exists_loop_of_combination (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hθ : θ ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {p q : Fin d → ℤ}
    (hpq : ∀ u : C(S, Circle), ∑ k, p k * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) +
      ∑ k, q k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) = 0) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) θ θ,
      ∀ f, IsDomain (range ∘ a) (range ∘ b) φ f →
        (∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump f (a k) t (p k)) ∧
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump f (b k) t (q k) := by
  have := hS.pathConnectedSpace
  have hlift : ∀ {c : Fin d → Circle → S}, θ ∈ torus (range ∘ c) →
      ∃ ϑ : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (ϑ k))) = θ := by
    rintro c ⟨r, hr, hrθ⟩
    choose w hw using hr
    choose ϑ hϑ using fun k => Circle.exp_surjective (w k)
    exact ⟨ϑ, (congrArg _ (funext fun k => by rw [hϑ, hw])).trans hrθ⟩
  obtain ⟨s, hs⟩ := hlift hθ.1
  obtain ⟨s', hs'⟩ := hlift hθ.2
  have hshift : ∀ (r : ℝ) (k : ℤ), Circle.exp (r + k * (2 * π)) = Circle.exp r := fun r k =>
    Circle.exp_eq_exp.2 ⟨k, rfl⟩
  set P := fun k => curvePath (a k) (ha.continuous k) (s k) (s k + p k * (2 * π))
  set Q := fun k => curvePath (b k) (hb.continuous k) (s' k) (s' k + q k * (2 * π))
  obtain ⟨u, hu, hbd⟩ := Surgery.exists_isWhitneyDisk_of_turns hS hd
    (((Path.pi P).map SymmetricProductSpace.mk.continuous).cast hs.symm
      ((congrArg _ (funext fun k => congrArg _ (hshift _ _))).trans hs).symm)
    (((Path.pi Q).map SymmetricProductSpace.mk.continuous).cast hs'.symm
      ((congrArg _ (funext fun k => congrArg _ (hshift _ _))).trans hs').symm).symm
    (Tα := torus (range ∘ a)) (Tβ := torus (range ∘ b))
    (fun r => ⟨fun k => P k r, fun k => ⟨_, rfl⟩, rfl⟩)
    (fun r => ⟨fun k => Q k (σ r), fun k => ⟨_, rfl⟩, rfl⟩) fun v => by
      rw [Circle.displacement_symm, Joined.displacement_productMap,
        Joined.displacement_productMap, eq_neg_iff_add_eq_zero]
      have turn : ∀ (c : C(Circle, S)) (r : ℝ) (k : ℤ), Circle.displacement v
          (curvePath c c.continuous r (r + k * (2 * π))) = k * Circle.degree (v.comp c) :=
        fun c r k => by
          rw [Joined.displacement_curvePath_add, add_eq_right]
          obtain ⟨H, hH⟩ := Circle.exists_lift (v.comp c)
          rw [Circle.displacement_eq v _ ⟨fun t : I => H r, by fun_prop⟩ fun t => by
            show Circle.exp (H r) = v (c (Circle.exp ((1 - (t : ℝ)) * r + t * r)))
            rw [hH r, show (1 - (t : ℝ)) * r + t * r = r by ring]
            rfl]
          simp
      calc
        _ = ((∑ k, p k * Circle.degree (v.comp ⟨a k, ha.continuous k⟩) +
            ∑ k, q k * Circle.degree (v.comp ⟨b k, hb.continuous k⟩) : ℤ) : ℝ) := by
          push_cast
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun k _ => turn ⟨a k, ha.continuous k⟩ _ _)
            (Finset.sum_congr rfl fun k _ => turn ⟨b k, hb.continuous k⟩ _ _)
        _ = 0 := by rw [hpq v, Int.cast_zero]
  have hva : IsBoundaryLift a u (-(π / 2)) (π / 2)
      (fun k τ => s k + (τ / π + 1 / 2) * (p k * (2 * π))) := by
    refine ⟨fun k => by fun_prop, fun τ hτ => ?_⟩
    have h1 : τ / π + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, div_add_div _ _ Real.pi_ne_zero two_ne_zero, le_div_iff₀ (by positivity),
        div_le_one (by positivity)]
      constructor <;> nlinarith [hτ.1, hτ.2, Real.pi_pos]
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 1) : ℂ) := by
      rw [coe_strip_right]
      congr 3
      field_simp
      exact eq_sub_iff_add_eq.2 rfl
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).1]
    refine congrArg _ (funext fun k => congrArg (a k) (congrArg Circle.exp ?_))
    ring
  have hvb : IsBoundaryLift b u (π / 2) (3 * π / 2)
      (fun k τ => s' k + (τ / π - 1 / 2) * (q k * (2 * π))) := by
    refine ⟨fun k => by fun_prop, fun τ hτ => ?_⟩
    have h1 : 3 / 2 - τ / π ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, sub_nonneg, div_le_iff₀ Real.pi_pos, sub_le_iff_le_add, ← sub_le_iff_le_add',
        le_div_iff₀ Real.pi_pos]
      constructor <;> linarith [hτ.1, hτ.2]
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 0) : ℂ) := by
      rw [coe_strip_left]
      congr 3
      field_simp
      exact eq_sub_iff_add_eq.2 (add_sub_cancel _ _)
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).2]
    refine congrArg _ (funext fun k => congrArg (b k) (congrArg Circle.exp ?_))
    simp only [unitInterval.coe_symm_eq]
    ring
  refine ⟨Quot.mk _ ⟨u, hu⟩, fun f hf => ⟨fun k t hk => ?_, fun k t hk => ?_⟩⟩
  · have h := hasJump_lower ha hb hu hva
      (fun w h₁ h₂ => hasWindingAt_of_isDomain hu hf h₁ h₂) k t hk
    rw [show -(π / 2) / π + 1 / 2 = 0 by field_simp; ring,
      show π / 2 / π + 1 / 2 = 1 by field_simp; ring, zero_mul, one_mul, add_zero,
      crossCount_add_int_mul] at h
    exact h
  · have h := hasJump_upper ha hb hu hvb
      (fun w h₁ h₂ => hasWindingAt_of_isDomain hu hf h₁ h₂) k t hk
    rw [show π / 2 / π - 1 / 2 = 0 by field_simp; ring,
      show 3 * π / 2 / π - 1 / 2 = 1 by field_simp; ring, zero_mul, one_mul, add_zero,
      crossCount_add_int_mul] at h
    exact h

/-- **Loops with all jumps across the first of two families with one span**, as equivalent
families are. -/
theorem exists_loop_jumps_first (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hae : ∀ k, IsEmbedding (a k)) (hbe : ∀ k, IsEmbedding (b k))
    (hθ : θ ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (h : windingSpan (range (range ∘ a)) = windingSpan (range (range ∘ b))) (p : Fin d → ℤ) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) θ θ,
      ∀ f, IsDomain (range ∘ a) (range ∘ b) φ f →
        ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump f (a k) t (p k) := by
  obtain ⟨q, hq⟩ := exists_combination_of_windingSpan_le
    (a := fun k => ⟨a k, ha.continuous k⟩) (b := fun k => ⟨b k, hb.continuous k⟩) hae hbe
    h.le p
  obtain ⟨φ, hφ⟩ := exists_loop_of_combination hS hd ha hb hθ hq
  exact ⟨φ, fun f hf => (hφ f hf).1⟩

/-- **Loops with all jumps across the second of two families with one span**, as equivalent
families are. -/
theorem exists_loop_jumps_second (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hae : ∀ k, IsEmbedding (a k)) (hbe : ∀ k, IsEmbedding (b k))
    (hθ : θ ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (h : windingSpan (range (range ∘ a)) = windingSpan (range (range ∘ b))) (q : Fin d → ℤ) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) θ θ,
      ∀ f, IsDomain (range ∘ a) (range ∘ b) φ f →
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump f (b k) t (q k) := by
  obtain ⟨p, hp⟩ := exists_combination_of_windingSpan_le
    (a := fun k => ⟨b k, hb.continuous k⟩) (b := fun k => ⟨a k, ha.continuous k⟩) hbe hae
    h.ge q
  obtain ⟨φ, hφ⟩ := exists_loop_of_combination hS hd ha hb hθ
    fun u => (add_comm _ _).trans (hp u)
  exact ⟨φ, fun f hf => (hφ f hf).2⟩

end FloerTheory.TriangleEdges

end
