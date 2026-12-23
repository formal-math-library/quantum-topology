/-
Solutions over a cobordism of links are solutions over an orbifold.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherProofs.SingularCobordism.Limits
import Canon.Lemmas.FurtherProofs.SingularCobordism.SmoothForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.Solutions
import Canon.Lemmas.FurtherProofs.SingularForms.CriticalPoints

/-!
# Solutions over a cobordism as solutions over an orbifold

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  The
solutions over a cobordism of links are solutions of the perturbed equation of anti-self-duality
over this orbifold, with limits on the two ends.

## Main results

* `FurtherProofs.Orbifold.isSmoothOver_between`: connections between those of the ends.
* `FurtherProofs.Orbifold.IsStructureOf.exists_mem_near`: connections with critical limits.
* `SingularInstanton.CobordismData.IsInstanton.exists_isSolution`: solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Smooth

variable {V : ℝ → Set ℍ[ℝ]} (hV : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ V q.1})
include hV

/-- Sections over a slice, times functions of the time which vanish where the slice is another. -/
private theorem isSmoothOver_smul {V' : Set ℍ[ℝ]} {ε c : ℝ} (hε : ε * ε = 1)
    (h : ∀ t, 0 < ε * (t - c) → V t = V') {f : ℍ[ℝ] → ℍ[ℝ]}
    (hf : ContDiffOn ℝ ∞ (fun x => f (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V'}) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, ε * (t - c) ≤ 0 → φ t = 0) :
    IsSmoothOver V fun t x => φ t • f x := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge (ε * (p.1 - c)) 0 with h2 | h2
  · refine contDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
    have h3 : ContinuousAt (fun q : ℝ × ℍ[ℝ] => ε * (q.1 - c)) p := by fun_prop
    filter_upwards [h3.eventually_lt_const h2] with q hq
    rw [h0 _ hq.le, zero_smul]
  · have h3 : ContinuousAt (fun s : ℝ => (p.1 + s * ε, p.2)) 0 := by fun_prop
    have h4 := h3.eventually (hV.mem_nhds (by simpa using hp))
    obtain ⟨s, hs, hs'⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h5 : 0 < ε * (p.1 + s * ε - c) := by
      have h6 : ε * (p.1 + s * ε - c) = ε * (p.1 - c) + s * (ε * ε) := by ring
      rw [h6, hε, mul_one]
      exact add_pos_of_nonneg_of_pos h2 hs'
    have h7 : {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V'} ∈ 𝓝 p.2 := by
      have h8 := (Continuous.prodMk_right (p.1 + s * ε)).continuousAt.preimage_mem_nhds
        (hV.mem_nhds hs)
      rwa [← h _ h5]
    exact (hφ.contDiffAt.comp p contDiffAt_fst).smul
      ((hf.contDiffAt h7).comp p contDiffAt_snd)

variable {A₀ A B : PairPath} {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ : Gram} {M₁ M₀ β₁ β₀ : Form} {c₁ c₀ : ℝ}
  (hβ₁ : β₁ ∈ configurationSpace V₁ G₁ M₁) (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀)
  (hB : ∀ t, B t = A₀ t + (0, Real.smoothTransition (c₁ - t) • (β₁ - M₁) +
    Real.smoothTransition (t - c₀) • (β₀ - M₀)))
include hβ₁ hβ₀ hB

/-- **A connection between two connections of the ends** is smooth. -/
theorem isSmoothOver_between (h₁ : ∀ t < c₁, V t = V₁) (h₀ : ∀ t > c₀, V t = V₀) (μ : Fin 4) :
    IsSmoothOver V (component (B - A₀) μ) := by
  refine μ.cases ((contDiffOn_const (c := (0 : ℍ[ℝ]))).congr fun p hp => ?_) fun k => ?_
  · simp [component, hB]
  · refine ((isSmoothOver_smul hV (ε := -1) (c := c₁) (by norm_num) (fun t ht => h₁ t (by linarith))
      (f := (β₁ - M₁) k) (hβ₁.2.1 k) (φ := fun t => Real.smoothTransition (c₁ - t))
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)) fun t ht =>
        Real.smoothTransition.zero_of_nonpos (by linarith)).add
      (isSmoothOver_smul hV (ε := 1) (c := c₀) (one_mul 1) (fun t ht => h₀ t (by linarith))
        (f := (β₀ - M₀) k) (hβ₀.2.1 k) (φ := fun t => Real.smoothTransition (t - c₀))
        (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)) fun t ht =>
          Real.smoothTransition.zero_of_nonpos (by linarith))).congr fun p hp => ?_
    simp [component, hB]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4} {R₁ R₀ : Gram}
  {r : X → ℝ × ℍ[ℝ]} {N₁ N₀ : SliceDatum (𝓡 3)} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}

/-- A connection which differs by a smooth section from a connection between two connections of the
ends is smooth. -/
theorem QuaternionBundle.Ends.IsReadAt.isSmoothOver_sub
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ c₁)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ c₀)
    (hs : IsSmoothSection V fun t => restrict (V t) (A t - B t)) (μ : Fin 4) :
    IsSmoothOver V (component (A - A₀) μ) := by
  have h1 (μ : Fin 4) : IsSmoothOver V (component (fun t => restrict (V t) (A t - B t)) μ) :=
    μ.cases hs.1 hs.2.1
  have h2 := isSmoothOver_between hV hβ₁ hβ₀ hB
    (fun t ht => (congrArg V (sub_add_cancel t c₁).symm).trans
      (hk₁.slice_eq (t - c₁) (show 0 < -1 * (t - c₁) by linarith)))
    (fun t ht => (congrArg V (sub_add_cancel t c₀).symm).trans
      (hk₀.slice_eq (t - c₀) (show 0 < 1 * (t - c₀) by linarith))) μ
  refine ((h1 μ).add h2).congr fun p (hp : ‖p.2‖⁻¹ • p.2 ∈ V p.1) => ?_
  refine μ.cases ?_ fun k => ?_ <;>
  · refine Eq.trans ?_ (congrArg (· + _) (indicator_of_mem hp _).symm)
    exact (sub_add_sub_cancel _ _ _).symm

end Smooth

section Cobordism

variable {S : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ A B : PairPath} [MeasurableSpace (ConeManifold D)]
  [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {V₁ V₀ : Set ℍ[ℝ]}
  {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ β₁ β₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}
  {c₁ c₀ : ℝ}

/-- **Smooth connections over a cobordism which tend to critical connections of its ends** are
connections over the orbifold with these limits. -/
theorem IsStructureOf.exists_mem_near (hD : IsStructureOf D S G)
    (h : IsCobordism V G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hV : ∀ t, ∀ x ∈ V t, (t, x) ∉ S)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) V₁ R₁ r₁ c₁)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) V₀ R₀ r₀ c₀)
    (hm₁ : ∀ t < c₁, ∀ x ∈ V₁, (A₀ t).1 x = 0 ∧ ∀ i, (A₀ t).2 i x = M₁ i x)
    (hm₀ : ∀ t > c₀, ∀ x ∈ V₀, (A₀ t).1 x = 0 ∧ ∀ i, (A₀ t).2 i x = M₀ i x) (hc : c₁ ≤ c₀)
    (hβ₁ : β₁ ∈ configurationSpace V₁ G₁ M₁) (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀)
    (hc₁ : N₁.term.IsCritical (toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁)))
    (hc₀ : N₀.term.IsCritical (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀)))
    (hB : ∀ t, B t = A₀ t + (0, Real.smoothTransition (c₁ - t) • (β₁ - M₁) +
      Real.smoothTransition (t - c₀) • (β₀ - M₀)))
    (hu : IsOrbifoldForm S V G A₀ (A - A₀))
    (hs : IsSmoothSection V fun t => restrict (V t) (A t - B t))
    (hd : IsDecaying V (formNorm G) fun t => restrict (V t) (A t - B t)) :
    ∃ a, F.theory.IsField a ∧ (∀ q : ConeManifold D, toQuaternion q.2 ∈ V q.1 →
        a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A - A₀) q) ∧
      a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => ⟨_, hc₁⟩ | .inr _ => ⟨_, hc₀⟩) := by
  obtain ⟨a, ha, hA⟩ := hD.exists_isConnection h hV hu
    (hk₁.isSmoothOver_sub h.isReading.isOpen hβ₁ hβ₀ hB hk₀ hs)
  have e₁ (t : ℝ) (ht : t < c₁ - 1) (x : ℍ[ℝ]) (hx : x ∈ V₁) :
      (B t).1 x = 0 ∧ ∀ i, (B t).2 i x = β₁ i x := by
    obtain ⟨h1, h2⟩ := hm₁ t (by linarith) x hx
    simp [hB, h1, h2, Real.smoothTransition.one_of_one_le (show 1 ≤ c₁ - t by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - c₀ ≤ 0 by linarith)]
  have e₀ (t : ℝ) (ht : t > c₀ + 1) (x : ℍ[ℝ]) (hx : x ∈ V₀) :
      (B t).1 x = 0 ∧ ∀ i, (B t).2 i x = β₀ i x := by
    obtain ⟨h1, h2⟩ := hm₀ t (by linarith) x hx
    simp [hB, h1, h2, Real.smoothTransition.one_of_one_le (show 1 ≤ t - c₀ by linarith),
      Real.smoothTransition.zero_of_nonpos (show c₁ - t ≤ 0 by linarith)]
  obtain ⟨h1, h2⟩ := h.mem_near_of_isDecaying hk₁ hk₀ hm₁ hm₀ ha hA hc₁ hc₀ e₁ e₀ hd
  exact ⟨a, h1, hA, h2⟩

variable [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}

/-- **Solutions over a cobordism** are solutions over the orbifold with the same limits. -/
theorem _root_.SingularInstanton.CobordismData.IsInstanton.exists_isSolution
    (hA : c.IsInstanton β₁ β₀ A) (hD : IsStructureOf D S c.metric)
    (h : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₁.complement R₁ r₁ 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₀.complement R₀ r₀ 1)
    (hf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation N₁.term)
    (hf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation N₀.term)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    ∃ a, F.theory.IsField a ∧ (∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 →
        a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A - c.model) q) ∧
      (∀ Q, IsPathTermOf F c.complement R c.model
        (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation Q →
          F.values.IsSmooth (Q a) → F.IsSolution Q a) ∧
      ∃ (X₁ : {B // N₁.term.IsCritical B}) (X₀ : {B // N₀.term.IsCritical B}),
        X₁.1 = toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁) ∧
        X₀.1 = toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀) ∧
        a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀) := by
  have hc₁ := (h₁.isCritical_toForm_iff hf₁ hβ₁.1).2 hβ₁.2
  have hc₀ := (h₀.isCritical_toForm_iff hf₀ hβ₀.1).2 hβ₀.2
  have hB (t : ℝ) : reference c.model M₁ M₀ β₁ β₀ t = c.model t +
      (0, Real.smoothTransition (0 - t) • (β₁ - M₁) +
        Real.smoothTransition (t - 1) • (β₀ - M₀)) := by
    rw [reference, zero_sub]
  obtain ⟨a, ha, hA', h1⟩ := hD.exists_mem_near h (fun t x hx => hx.2.1) hk₁ hk₀
    (fun t ht => c.model_ends.1 t ht.le) (fun t ht => c.model_ends.2 t (le_of_lt ht)) zero_le_one
    hβ₁.1 hβ₀.1 hc₁ hc₀ hB hA.1 hA.2.1.1 hA.2.1.2.1
  exact ⟨a, ha, hA', fun Q hQ hs => (h.isSolution_iff ha.1 hA' (hk₁.isSmoothOver_sub
    h.isReading.isOpen hβ₁.1 hβ₀.1 hB hk₀ hA.2.1.1) hQ hs).2 hA.2.2, ⟨_, hc₁⟩, ⟨_, hc₀⟩, rfl, rfl,
      h1⟩

end Cobordism

end FurtherProofs.Orbifold
