/-
Entries of the map of chains read off from the ends, and values of the map of a foam.
-/
import Canon.Lemmas.GaugeAnalysis.WebChainMapValues

/-!
# Values of the map of a foam and of the entries of the map of chains

An entry of the map of chains sees only the instantons whose limits lie in its two classes, and
sees isomorphic ones once.  The map of a foam is zero when nothing is counted and is not zero when
the map of chains is a chain map and some cycle goes to a cycle that is no boundary.

## Main results

* `GaugeAnalysis.WebsExamples.chainMap_apply_eq_zero_of_ends`: no instanton with these limits, entry
  zero.
* `GaugeAnalysis.WebsExamples.chainMap_eq_single_of_ends`: one isomorphism class, entry one.
* `GaugeAnalysis.WebsExamples.foamMap_apply`, `GaugeAnalysis.WebsExamples.foamMap_iff_eq_zero`,
  `GaugeAnalysis.WebsExamples.foamMap_ne_zero`: values of the map of a foam.
-/

open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.WebsExamples

open InstantonWeb

section Chains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)

/-- An entry is zero when no instanton of index zero has its limits in the two classes, whatever
goes on between other classes. -/
theorem chainMap_apply_eq_zero_of_ends {x : a.CriticalClass} {y : b.CriticalClass}
    (h : ∀ T : X.Triple, ∀ hT : X.IsInstanton T, X.HasIndex T 0 →
      Quot.mk _ ⟨T.2.1, hT.1⟩ = x → Quot.mk _ ⟨T.2.2, hT.2.1⟩ ≠ y) :
    X.chainMap (Finsupp.single x 1) y = 0 := by
  have he : IsEmpty (X.ZeroInstanton x y) :=
    ⟨fun T => T.2.elim fun hT e => h T.1 hT e.1 e.2.1 e.2.2⟩
  by_cases hf : {z | ((Nat.card (X.ModuliSpace x z) : ℕ) : ZMod 2) ≠ 0}.Finite
  · rw [X.chainMap_single_apply_of_finite hf, X.card_moduliSpace_eq_zero he, Nat.cast_zero]
  · rw [X.chainMap_single_eq_zero_of_infinite hf, Finsupp.coe_zero, Pi.zero_apply]

/-- A class goes to the class at the other end of an instanton of index zero, if the instantons
of index zero out of the class all end in that class and are isomorphic to one another: isomorphic
instantons count once. -/
theorem chainMap_eq_single_of_ends {T₀ : X.Triple} (h₀ : X.IsInstanton T₀) (hi : X.HasIndex T₀ 0)
    (hend : ∀ T : X.Triple, ∀ hT : X.IsInstanton T, X.HasIndex T 0 →
      Quot.mk (fun c c' : a.CriticalPoint => ∃ τ, c.1.IsIso c'.1 τ) ⟨T.2.1, hT.1⟩ =
          Quot.mk _ ⟨T₀.2.1, h₀.1⟩ →
        Quot.mk (fun c c' : b.CriticalPoint => ∃ τ, c.1.IsIso c'.1 τ) ⟨T.2.2, hT.2.1⟩ =
          Quot.mk _ ⟨T₀.2.2, h₀.2.1⟩)
    (hiso : ∀ T T' : X.Triple, ∀ hT : X.IsInstanton T, ∀ hT' : X.IsInstanton T',
      X.HasIndex T 0 → X.HasIndex T' 0 →
      Quot.mk (fun c c' : a.CriticalPoint => ∃ τ, c.1.IsIso c'.1 τ) ⟨T.2.1, hT.1⟩ =
          Quot.mk _ ⟨T₀.2.1, h₀.1⟩ →
      Quot.mk (fun c c' : a.CriticalPoint => ∃ τ, c.1.IsIso c'.1 τ) ⟨T'.2.1, hT'.1⟩ =
          Quot.mk _ ⟨T₀.2.1, h₀.1⟩ → ∃ τ, T.1.IsIso T'.1 τ) :
    X.chainMap (Finsupp.single (Quot.mk _ ⟨T₀.2.1, h₀.1⟩) 1) =
      Finsupp.single (Quot.mk _ ⟨T₀.2.2, h₀.2.1⟩) 1 := by
  refine X.chainMap_single_eq_single ⟨T₀, h₀, hi, rfl, rfl⟩ (fun T T' => ?_) fun z hz => ?_
  · obtain ⟨hT, e, ex, -⟩ := T.2
    obtain ⟨hT', e', ex', -⟩ := T'.2
    exact hiso T.1 T'.1 hT hT' e e' ex ex'
  · refine ⟨fun T => ?_⟩
    obtain ⟨hT, e, ex, ey⟩ := T.2
    exact hz (ey.symm.trans (hend T.1 hT e ex))

end Chains

section Foams

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁}
  (D : CobordismData F a b) {f : a.homology →ₗ[ZMod 2] b.homology}

/-- If the map of chains is a chain map, the map of a foam takes the class of a cycle to that of
its image. -/
theorem foamMap_apply (hf : D.InducesMap f) (h : D.cobordism.chainMap ∘ₗ a.data.differential =
      b.data.differential ∘ₗ D.cobordism.chainMap) (z : a.data.cycles) (y : b.data.cycles)
    (hy : D.cobordism.chainMap z.1 = y.1) :
    f (Submodule.Quotient.mk z) = Submodule.Quotient.mk y :=
  CylinderCobordism.InducesMap.apply_mk hf h z y hy

/-- Foam data without instantons of index zero induce the zero map and no other: they are good,
being data. -/
theorem foamMap_iff_eq_zero
    (h : ∀ T, D.cobordism.IsInstanton T → ¬ D.cobordism.HasIndex T 0) :
    D.InducesMap f ↔ f = 0 :=
  CylinderCobordism.inducesMap_iff_eq_zero D.goodCobordism.2.1 h

/-- If the map of chains is a chain map and takes a cycle to one that is no boundary, the map of the
foam is not zero. -/
theorem foamMap_ne_zero (hf : D.InducesMap f) (h : D.cobordism.chainMap ∘ₗ
      a.data.differential = b.data.differential ∘ₗ D.cobordism.chainMap) {z : a.data.cycles}
    {y : b.data.cycles} (hy : D.cobordism.chainMap z.1 = y.1) (hb : y ∉ b.data.boundaries) :
    f ≠ 0 := by
  rintro rfl
  exact hb ((Submodule.Quotient.mk_eq_zero _).1 (foamMap_apply D hf h z y hy).symm)

end Foams

end GaugeAnalysis.WebsExamples

end
