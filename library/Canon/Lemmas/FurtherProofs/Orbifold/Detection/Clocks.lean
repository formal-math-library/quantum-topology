/-
Functions on the connections over a closed three-orbifold which detect one-forms and tell the
generators of the instanton complex apart.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SliceClock
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.CylinderTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detects

/-!
# Countably many terms which detect one-forms, and clocks

Cylinder functions over a part of a closed three-orbifold detect the coclosed one-forms at the
connections without parallel sections, and they tell the connections apart.  They are functions of
smooth slice terms.  So countably many slice terms detect the coclosed one-forms, and for each
generator of the instanton complex there is a function which is zero near it and one near all
others.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_detects_range`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_countable_detects`: the countably many
  slice terms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_isClock`: the functions of the
  generators.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form nonempty_cylinderData)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

namespace QuaternionBundle.IsPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U}

/-- **Countably many cylinder functions** detect the coclosed one-forms at the connections without
parallel sections. -/
theorem exists_detects_range (h : F.IsPart e A₀) :
    ∃ (D : ℕ → CylinderData U) (P : ℕ → SliceTerm F), (∀ i, (P i).IsSmoothTerm ∧
      ∀ a, F.IsConnection a → (P i).function a = (D i).eval e (A₀ + onPart U a)) ∧
        SliceTerm.Detects (range P) := by
  obtain ⟨𝓣, hs, h𝓣, h1⟩ := SliceTerm.exists_countable (F := F)
    (𝓢 := {S | S.IsSmoothTerm ∧ ∃ D : CylinderData U, ∀ a, F.IsConnection a →
      S.function a = D.eval e (A₀ + onPart U a)})
    (C := {z | F.IsConnection z.1 ∧ F.IsConnection z.2 ∧
      (∀ ψ, F.IsTest ψ → F.covForm z.1 ψ = 0 → ψ = 0) ∧
      (∀ y, F.divergence z.2 y + ∑ i, ⁅z.1 y i, z.2 y i⁆ = 0) ∧ z.2 ≠ 0})
    fun ⟨a, b⟩ ⟨ha, hb, hirr, hco, h0⟩ => ⟨ha, hb, h.exists_integral_inner_ne_zero ha
      (fun f hf hr h1 => hirr f ⟨hf, .of_compactSpace _, hr⟩ h1) hb (funext hco) h0⟩
  obtain ⟨D₀⟩ := nonempty_cylinderData (M := U)
  obtain ⟨P₀, ⟨hP₀, -⟩, hD₀⟩ := h.exists_sliceTerm D₀
  obtain ⟨P, hP⟩ := (h𝓣.insert P₀).exists_eq_range (insert_nonempty _ _)
  have h2 (i : ℕ) : (P i).IsSmoothTerm ∧ ∃ D : CylinderData U, ∀ a, F.IsConnection a →
      (P i).function a = D.eval e (A₀ + onPart U a) := by
    rcases mem_insert_iff.1 (hP.symm.subset (mem_range_self i)) with h | h
    exacts [h ▸ ⟨hP₀, D₀, hD₀⟩, hs h]
  choose h2 D hD using h2
  refine ⟨D, P, fun i => ⟨h2 i, hD i⟩, fun a ha hirr b hb hco hT => by_contra fun h0 => ?_⟩
  obtain ⟨S, hS, hS0⟩ := h1 (a, b) ⟨ha, hb, hirr, hco, h0⟩
  exact hS0 (hT S (hP ▸ mem_insert_of_mem _ hS))

/-- **Countably many smooth slice terms** detect the coclosed one-forms at the connections without
parallel sections. -/
theorem exists_countable_detects (h : F.IsPart e A₀) :
    ∃ 𝓣 : Set (SliceTerm F), 𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧
      ∀ a b, F.IsConnection a → F.IsConnection b → (∀ ψ, F.IsTest ψ → F.covForm a ψ = 0 → ψ = 0) →
        (∀ y, F.divergence b y + ∑ i, ⁅a y i, b y i⁆ = 0) →
          (∀ S ∈ 𝓣, ∫ y, ⟪S.toFun a y, b y⟫ ∂T.volume = 0) → b = 0 :=
  let ⟨_, P, h1, h2⟩ := h.exists_detects_range
  ⟨range P, countable_range P, forall_mem_range.2 fun i => (h1 i).1,
    fun a b ha hb hi => h2 a ha hi b hb⟩

end QuaternionBundle.IsPart

/-- **Clocks exist**: for each class of critical connections of a regular perturbation there is a
smooth slice term whose function is zero near it and one near all other classes. -/
theorem QuaternionBundle.IsPart.exists_isClock {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    [IsNearlyDouble (𝓡 3) N.Slice] {U : Opens (RegularPart (𝓡 3) N.Slice)}
    {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {A₀ : Form U}
    (h : N.bundle.IsPart e A₀) (hN : N.term.IsRegular) (s : N.CriticalClass) :
    ∃ S : SliceTerm N.bundle, S.IsSmoothTerm ∧ N.IsClock S s := by
  have := N.term.finite_criticalClass hN
  obtain ⟨D, ε, hε, hD⟩ := h.exists_eval_separating s.out.2.1
    (fun f hf hr h1 => hN.eq_zero_of_covForm s.out.2 ⟨hf, .of_compactSpace _, hr⟩ h1)
    (Γ := (fun t : N.CriticalClass => t.out.1) '' {s}ᶜ) (toFinite _) (by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t.out.2.1, fun h1 => ht ?_⟩
      rw [mem_singleton_iff, ← Quotient.out_eq s, ← Quotient.out_eq t]
      exact (Quotient.sound h1).symm)
  obtain ⟨S, ⟨hS, -⟩, hSD⟩ := h.exists_sliceTerm D
  refine ⟨S, hS, ε, hε, fun A hA => ⟨fun h1 => ?_, fun t ht h1 => ?_⟩⟩ <;>
    obtain ⟨u, hu, h2⟩ := h1.exists_gaugeTransform (Quotient.out_eq _) <;>
    rw [← S.function_gaugeTransform hA hu, hSD _ (hA.gaugeTransform hu)]
  · exact (hD _ (hA.gaugeTransform hu)).1 h2
  · exact (hD _ (hA.gaugeTransform hu)).2 _ ⟨t, ht, rfl⟩ h2

end FurtherProofs.Orbifold
