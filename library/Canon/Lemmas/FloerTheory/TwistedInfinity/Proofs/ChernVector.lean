/-
The first Chern class of the diagrams on one surface with different upper circles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Jumps
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ClassDegrees
import Canon.Lemmas.FloerTheory.TwistedInfinity.Overlay
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.TorsorAlgebra

/-!
# The first Chern class read in the jumps across the lower circles

Let two diagrams of a manifold share the Heegaard surface and the lower circles.  A map to the
circle is dual to a periodic domain of each of them.  Near a point of a lower circle off the upper
circles of both diagrams these domains differ by a constant, so they have the same jumps across the
lower circles; and the first Chern class pairs equally with both, as it depends on the dual map
only.  So on all these diagrams one vector gives the pairing from the jumps.

## Main definition

* `FloerTheory.TwistedInfinity.IsChernVector D s v`: the vector `v` gives the pairing.

## Main results

* `FloerTheory.TwistedInfinity.hasChernPairing_of_isDual`: domains with one dual map have one pairing.
* `FloerTheory.TwistedInfinity.eventually_eq_add_of_isDual`: they differ locally by constants.
* `FloerTheory.TwistedInfinity.exists_chernVector`: the vector.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.HasChernPairing Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {Y : Type} [TopologicalSpace Y] {H₁ H₂ : Set Y} {g g' : ℕ} {α β : Fin g → Circle → Y}
  {α' β' : Fin g' → Circle → Y} {φ φ' : Y → ℤ} {θ : Y → ℂ}

/-- Two domains dual to one map, with the same lower circles, differ by a constant near each point
off the upper circles. -/
theorem eventually_eq_add_of_isDual (h : IsDual H₁ H₂ α β φ θ) (h' : IsDual H₁ H₂ α' β' φ' θ)
    (hα : circleSet α' = circleSet α) (hc : IsPreconnected ((H₁ ∩ H₂) \ circleSet α))
    (hβ : IsClosed (circleSet β ∪ circleSet β')) {y : Y}
    (hy : y ∈ (H₁ ∩ H₂) \ (circleSet β ∪ circleSet β')) :
    ∃ n : ℤ, ∀ᶠ q in 𝓝 y, q ∈ (H₁ ∩ H₂) \ circleSet α → φ' q = φ q + n := by
  obtain ⟨f₁, f₂, hf₁, hf₂, e₁, e₂, ej⟩ := SpinAdmissible.exists_surface_lifts h
  obtain ⟨p₁, p₂, hp₁, hp₂, q₁, q₂, qj⟩ := SpinAdmissible.exists_surface_lifts h'
  rw [hα] at hp₁ q₁ qj
  -- above the surface the lifts differ by a locally constant integer
  set O := (H₁ ∩ H₂) \ (circleSet β ∪ circleSet β') with hO
  have hint : ∀ q ∈ O, ∃ m : ℤ, p₂ q - f₂ q = m := fun q hq => SpinAdmissible.exists_int_of_exp_eq
    ((q₂ q ⟨hq.1, fun h => hq.2 (.inr h)⟩).symm.trans (e₂ q ⟨hq.1, fun h => hq.2 (.inl h)⟩))
  have hcont : ContinuousWithinAt (fun q => p₂ q - f₂ q) O y :=
    ((hp₂.mono fun q hq => ⟨hq.1, fun h => hq.2 (.inr h)⟩).sub
      (hf₂.mono fun q hq => ⟨hq.1, fun h => hq.2 (.inl h)⟩)) y hy
  have hloc : ∀ᶠ q in 𝓝 y, q ∈ H₁ ∩ H₂ → q ∈ O ∧ p₂ q - f₂ q = p₂ y - f₂ y := by
    filter_upwards [hβ.isOpen_compl.mem_nhds hy.2,
      eventually_nhdsWithin_iff.1 (hcont.eventually (Metric.ball_mem_nhds _ one_pos))]
      with q hq hd hqS
    refine ⟨⟨hqS, hq⟩, ?_⟩
    obtain ⟨m, hm⟩ := hint q ⟨hqS, hq⟩
    obtain ⟨m', hm'⟩ := hint y hy
    have := hd ⟨hqS, hq⟩
    simp only [hm, hm', Int.dist_cast_real, Int.dist_eq] at this
    rw [hm, hm', Int.cast_inj]
    have h1 : |m - m'| < 1 := by exact_mod_cast this
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)
  -- below it they differ by one integer
  rcases ((H₁ ∩ H₂) \ circleSet α).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨0, Eventually.of_forall fun q hq => absurd hq (he ▸ notMem_empty q)⟩
  obtain ⟨m, hm⟩ := SpinAdmissible.exists_int_of_exp_eq ((q₁ x₀ hx₀).symm.trans (e₁ x₀ hx₀))
  obtain ⟨m', hm'⟩ := hint y hy
  refine ⟨m - m', hloc.mono fun q hq hqα => ?_⟩
  obtain ⟨hqO, hq₂⟩ := hq hqα.1
  have hq₁ : p₁ q - f₁ q = p₁ x₀ - f₁ x₀ := SpinAdmissible.eq_of_isPreconnected_of_intValued
    (f := fun q => p₁ q - f₁ q) hc (hp₁.sub hf₁)
    (fun x hx => SpinAdmissible.exists_int_of_exp_eq ((q₁ x hx).symm.trans (e₁ x hx))) hqα hx₀
  have h1 := ej q ⟨hqα.1, fun h => h.elim hqα.2 fun h => hqO.2 (.inl h)⟩
  have h2 := qj q ⟨hqα.1, fun h => h.elim hqα.2 fun h => hqO.2 (.inr h)⟩
  have : (φ' q : ℝ) = φ q + (m - m') := by linarith
  exact_mod_cast this

variable [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **Domains with one dual map have one pairing** with the first Chern class, also on different
diagrams with the same handlebodies. -/
theorem hasChernPairing_of_isDual {n k : ℕ} {α β : Fin (n + k - 1) → Circle → Y} {w : Fin k → Y}
    (hD : IsPointedHeegaardDiagram n k H₁ H₂ α β w) (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (h : IsDual H₁ H₂ α β φ θ) (h' : IsDual H₁ H₂ α' β' φ' θ)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {m : ℤ} (hs : HasChernPairing o H₁ H₂ α β φ s m) :
    HasChernPairing o H₁ H₂ α' β' φ' s m := by
  obtain ⟨e, he, u, hu, η, ho, hus, huc, hη, hη1, hd, hm⟩ := hs
  obtain ⟨f, hf, hfη⟩ := SpinAdmissible.exists_lift_of_isDual hD hη.continuous hθ hη1 hθ1 hd h
  refine ⟨e, he, u, hu, η, ho, hus, huc, hη, hη1, ?_, hm⟩
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, ed⟩ := h'
  have key {y : Y} {r : ℝ} (hr : θ y = Circle.exp (2 * π * r)) :
      η y = Circle.exp (2 * π * (r + f y)) := by
    rw [hfη, hr, mul_add, Circle.exp_add, Circle.coe_mul, Circle.coe_exp (2 * π * f y)]
    push_cast
    rfl
  exact ⟨F₁, F₂, fun y => f₁ y + f y, fun y => f₂ y + f y, hF₁, hF₂, hc₁.add hf.continuousOn,
    hc₂.add hf.continuousOn, fun y hy => key (e₁ y hy), fun y hy => key (e₂ y hy),
    fun y hy => (add_sub_add_right_eq_sub _ _ _).trans (ed y hy)⟩

/-- The combination `v` of the jumps across the lower circles is half the pairing of the first Chern
class of `s` with the periodic domains of each diagram with the handlebodies and the lower circles
of `D`. -/
def IsChernVector (D : AnalyticDiagram o) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (v : Fin (D.genus + 1 - 1) → ℤ) : Prop :=
  ∀ (b : Fin (D.genus + 1 - 1) → Circle → D.Surface) (z : D.Surface) (E : AnalyticDiagram o)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface), IsOverlay D b z E e →
    ∀ (P : D.Surface → ℤ) (x : Fin (D.genus + 1 - 1) → ℤ),
      IsPeriodicDomain univ (circleSet D.lower) (circleSet b) {z} P →
      (∀ i θ, D.lower i (Circle.exp θ) ∉ circleSet b → HasJump P (D.lower i) θ (x i)) →
      HasChernPairing o E.lowerBody E.upperBody (fun i => E.inclusion ∘ E.lower i)
        (fun i => E.inclusion ∘ E.upper i) (extend D.inclusion P 0) s (2 * (x ⬝ᵥ v))

/-- **One vector gives the pairings of a class** with the periodic domains of all diagrams with the
handlebodies and the lower circles of a given one. -/
theorem exists_chernVector (D : AnalyticDiagram o) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ v, IsChernVector D s v := by
  obtain ⟨v, -, hv⟩ := TorsionNonvanishing.exists_classDegrees D
  refine ⟨v s, fun b z E e hE P x hP hx => ?_⟩
  have hι := D.isDiagram.complexStructure
  have hemb := hι.isEmbedding
  have hcl : circleSet (fun i => E.inclusion ∘ E.lower i) =
      circleSet fun i => D.inclusion ∘ D.lower i := by
    rw [circleSet_comp, circleSet_comp, Transport.circleSet_eq_image hE.range_lower, image_image]
    exact image_congr fun p _ => hE.inclusion_apply p
  have hcu : circleSet (fun i => E.inclusion ∘ E.upper i) = D.inclusion '' circleSet b := by
    rw [circleSet_comp, Transport.circleSet_eq_image hE.range_upper, image_image]
    exact image_congr fun p _ => hE.inclusion_apply p
  -- a map dual to the domain, and the domain of the first diagram dual to it
  have hφ := Diag.isPeriodicDomain_image hemb (φ := extend D.inclusion P 0)
    (by rwa [show extend D.inclusion P 0 ∘ D.inclusion = P from
      funext fun p => hemb.injective.extend_apply P 0 p])
  rw [image_univ, hι.range_eq, ← circleSet_comp, ← hcl, ← hcu, ← hE.lowerBody_eq,
    ← hE.upperBody_eq] at hφ
  obtain ⟨η, hη⟩ := Orientation.exists_isDual_of_isPeriodicDomain o E.isDiagram.isPointed hφ
  obtain ⟨φ', hφ', hη'⟩ := Orientation.exists_isPeriodicDomain_isDual o D.isDiagram.isPointed η
  have hP' := Orientation.isPeriodicDomain_comp_inclusion D hφ'
  obtain ⟨hS, hla, hub, hab⟩ := GradingAgreement.isAttachingFamily_diagram D
  have := hS.compactSpace
  obtain ⟨x', -, -, hx', -, -⟩ := TorsionNonvanishing.exists_null_jumps hS hla hub hab hP'
  rw [hE.lowerBody_eq, hE.upperBody_eq] at hη ⊢
  -- they have the same jumps
  have hxx : x = x' := funext fun i => by
    obtain ⟨-, hla', hub', hab'⟩ := GradingAgreement.isAttachingFamily_diagram E
    have : Nontrivial Circle := ⟨1, Circle.exp Real.pi, fun h => by
      have h' := congrArg (fun w : Circle => (w : ℂ)) h
      norm_num at h'⟩
    have : Infinite Circle := PreconnectedSpace.infinite
    obtain ⟨_, ⟨u, rfl⟩, hu'⟩ :=
      (infinite_range_of_injective (hla.isCurveFamily.injective i)).exists_notMem_finset
        ((finite_curves_inter hla.isCurveFamily hub.isCurveFamily hab.crosses).union
          ((finite_curves_inter hla'.isCurveFamily hub'.isCurveFamily hab'.crosses).preimage
            e.injective.injOn)).toFinset
    have hu : D.lower i u ∉ circleSet D.upper ∪ circleSet b := fun hp => hu' <| by
      have hpl : D.lower i u ∈ circleSet D.lower := mem_iUnion.2 ⟨i, mem_range_self u⟩
      exact Finite.mem_toFinset _ |>.2 <| hp.imp (fun h => ⟨hpl, h⟩) fun h =>
        ⟨(Transport.circleSet_eq_image hE.range_lower).ge (mem_image_of_mem e hpl),
          (Transport.circleSet_eq_image hE.range_upper).ge (mem_image_of_mem e h)⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [mem_union, not_or] at hu
    have hnot {q : D.Surface} {C : Set D.Surface} (h : q ∉ C) : D.inclusion q ∉ D.inclusion '' C :=
      fun h' => h ((hemb.injective.mem_set_image).1 h')
    obtain ⟨n, hn⟩ := eventually_eq_add_of_isDual hη hη' hcl.symm
      (hcl ▸ D.isDiagram.isPointed.isHeegaardDiagram.lower_connected.isPreconnected)
      (y := D.inclusion (D.lower i (Circle.exp t)))
      (by
        have hc {G : AnalyticDiagram o} : IsClosed (circleSet fun i => G.inclusion ∘ G.upper i) :=
          isClosed_iUnion_of_finite fun j =>
            (isCompact_range (G.isDiagram.isPointed.upper_isEmbedding j).continuous).isClosed
        exact hc.union hc)
      ⟨hι.range_eq.le (mem_range_self _), by
        rw [hcu, circleSet_comp]
        exact fun h => h.elim (hnot hu.2) (hnot hu.1)⟩
    obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 (hemb.continuous.continuousAt.eventually hn)
    refine (hx i t hu.2).unique ?_
    filter_upwards [hx' i t hu.1, AbsoluteGrading.eventually_sidePoint_mem hUo htU,
      Stab.eventually_sidePoint_mem_offCurves hla.isCurveFamily hub.isCurveFamily
        fun j h => hu.1 (mem_iUnion.2 ⟨j, h⟩)] with ε h₁ h₂ h₃
    have key {q : D.Surface} (hq : q ∈ U)
        (hq' : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
        φ' (D.inclusion q) = P q + n := by
      rw [hU q hq ⟨hι.range_eq.le (mem_range_self _), by
        rw [hcl, circleSet_comp]
        exact hnot fun h => hq' (.inl h)⟩, hemb.injective.extend_apply]
    rw [comp_apply, comp_apply, key h₂.1 h₃.1, key h₂.2 h₃.2] at h₁
    rwa [add_sub_add_right_eq_sub] at h₁
  rw [hxx]
  refine hasChernPairing_of_isDual D.isDiagram.isPointed
    (continuous_subtype_val.comp η.continuous) (fun y => Circle.norm_coe _)
    (Orientation.isDual_congr hη' fun y hy => ?_) hη
    (hv s _ x' hP' fun i θ h => hx' i θ fun h' => (mem_iUnion.1 h').elim h)
  obtain ⟨p, rfl⟩ := hι.range_eq.ge hy.1
  exact hemb.injective.extend_apply _ 0 p

end FloerTheory.TwistedInfinity

end
