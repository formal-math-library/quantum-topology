/-
Families of equations over orbifolds in the frames of a metric, and in the given frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.RelativeOne
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One

/-!
# Families of equations in the former frames over orbifolds

A bundle over an orbifold is given with the frames of one metric and with those of another one,
which is changed on a compact set.  Each family of equations in the frames of the second metric is
one in the given frames.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.stretch_relative_one`: the given frames are those of a
  metric with respect to the second one.
* `FurtherProofs.Orbifold.Family.exists_former`: **the family in the given frames**.
-/

open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {K : Set M}

/-- Bundles over an orbifold are equal if those over the manifold are. -/
private theorem sigma_eq {n : ℕ} {T T' : MetricFrame I M n} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} (h : (⟨_, F'.onCover⟩ : Σ T : InstantonKnot.MetricFrame I (Cover I M)
      n, InstantonKnot.QuaternionBundle T) = ⟨_, F.onCover⟩) (hc : HEq T'.carry T.carry) :
    (⟨_, F'⟩ : Σ T : MetricFrame I M n, QuaternionBundle T) = ⟨_, F⟩ := by
  obtain ⟨C, c, _, _, _⟩ := T
  obtain ⟨C', c', _, _, _⟩ := T'
  obtain ⟨⟨D, _, _⟩, _, _⟩ := F
  obtain ⟨⟨D', _, _⟩, _, _⟩ := F'
  cases h
  cases hc
  rfl

variable [I.Boundaryless]

/-- The bundle in the frames of the metric `G`, and back in the given ones. -/
theorem QuaternionBundle.stretch_relative_one {n : ℕ} {T : MetricFrame I M n}
    (F : QuaternionBundle T) (G : T.Stretch) : (⟨_, (F.stretch G).stretch (G.relative 1)⟩ :
      Σ T : MetricFrame I M n, QuaternionBundle T) = ⟨T, F⟩ :=
  sigma_eq (F.onCover.stretch_relative_one G.cover) HEq.rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {G : T.Stretch}

/-- Terms which only depend on the connection on the fibres, for another metric. -/
theorem Perturbation.IsLocalOver.stretch [T2Space M] {P : Perturbation F} {π : M → ℝ}
    (hP : P.IsLocalOver π) (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) :
    (P.stretch hK h).IsLocalOver π :=
  fun f g x hfg => congrArg (_ * · : ENNReal → ENNReal) (hP f g x hfg)

/-- Terms which lie in a set, for another metric. -/
theorem Perturbation.IsWithin.stretch [T2Space M] {P : Perturbation F} {C : Set M}
    (hP : P.IsWithin C) (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) :
    (P.stretch hK h).IsWithin C where
  support_subset := hP.support_subset
  eqOn hfg x hx := by
    have h1 := hP.eqOn hfg hx
    exact congrArg (_ * · : ENNReal → ENNReal) h1

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

omit [I.Boundaryless] in
/-- A family over a bundle which is equal to the given one. -/
private theorem Family.exists_of_eq {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
    (h : (⟨_, F⟩ : Σ T : MetricFrame I M 4, QuaternionBundle T) = ⟨_, F'⟩) (P : Family F Λ) :
    ∃ P' : Family F' Λ, P'.core = P.core ∧ (∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x) ∧
      P'.term = P.term ∧ P'.fixedTerm.toFun = P.fixedTerm.toFun ∧
        P'.fixedTerm.support = P.fixedTerm.support ∧ (∀ π,
          (P.fixedTerm.IsLocalOver π → P'.fixedTerm.IsLocalOver π) ∧
            ((∀ m, (P.localTerm m).IsLocalOver π) → ∀ m, (P'.localTerm m).IsLocalOver π)) ∧
              ∀ C, P.IsWithin C → P'.IsWithin C := by
  cases h
  exact ⟨P, rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ => ⟨id, id⟩, fun _ => id⟩

variable [T2Space M]

/-- **The family in the given frames.** -/
theorem Family.exists_former (P : Family (F.stretch G) Λ) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : ∃ P' : Family F Λ, P'.core = P.core ∪ K ∧
      (∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x * G.toFun x) ∧
      (∀ l A, P'.term l A = P.term l (G.components A)) ∧
      (∀ A, P'.fixedTerm.toFun A = P.fixedTerm.toFun (G.components A)) ∧
        P'.fixedTerm.support = P.fixedTerm.support ∧ (∀ π,
          (P.fixedTerm.IsLocalOver π → P'.fixedTerm.IsLocalOver π) ∧
            ((∀ m, (P.localTerm m).IsLocalOver π) → ∀ m, (P'.localTerm m).IsLocalOver π)) ∧
              ∀ C, P.IsWithin C → P'.IsWithin C := by
  have h' (x) (hx : x ∉ K) : (G.relative 1).toFun x = 1 := G.relative_toFun_eq_one _ (h x hx).symm
  obtain ⟨P', h1, h2, h3, h4, h5, h6, h8⟩ :=
    exists_of_eq (F.stretch_relative_one G) (P.stretch hK h')
  have h7 (A : M → FormSpace) : (G.relative 1).components (G.components A) = A := by
    rw [G.relative_components]
    exact funext fun x => MetricFrame.Stretch.components_of_eq_one _ A rfl
  refine ⟨P', h1, fun l x => (h2 l x).trans ?_, fun l A => ?_, fun A => ?_, h5, fun π =>
    ⟨fun h => (h6 π).1 (h.stretch hK h'), fun h => (h6 π).2 fun m => (h m).stretch hK h'⟩,
      fun C hC => h8 C ⟨hC.fixedTerm.stretch hK h', fun m => (hC.localTerm m).stretch hK h'⟩⟩
  · show (P.metric l).toFun x * (1 * (G.toFun x)⁻¹)⁻¹ = _
    rw [one_mul, Matrix.nonsing_inv_nonsing_inv _ (G.det_pos x).ne'.isUnit]
  · rw [h3, ← P.term_stretch hK h', h7]
  · rw [h4]
    exact (congrArg _ (h7 A).symm).trans (P.fixedTerm.stretch_toFun hK h' (G.components A))

end FurtherProofs.Orbifold
