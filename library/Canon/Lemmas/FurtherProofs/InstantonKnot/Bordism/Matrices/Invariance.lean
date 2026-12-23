/-
The matrix of a bordism is determined up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Homotopic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Laws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CylindricalFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Models
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Regular

/-!
# The matrix of a bordism

The numbers of solutions on two isomorphic bordisms are compared: data which live late on the ends
are carried from the one to the other, and on each bordism they give the same numbers as all other
data, up to homotopy.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsIsomorphism.exists_isCount`: common numbers of solutions.
* `FurtherProofs.InstantonKnot.Bordism.exists_isCount`: bordisms have numbers of solutions.
* `FurtherProofs.InstantonKnot.Bordism.exists_isMatrix`: bordisms have matrices.
* `FurtherProofs.InstantonKnot.Bordism.IsIsomorphism.isHomotopic`: **isomorphic bordisms** have
  homotopic numbers of solutions.
* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.isNullHomotopic_sub`: **the matrix of a bordism is
  determined** up to homotopy and a factor.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ} {X X' : Bordism N N'} {j U}

/-- **Isomorphic bordisms** have common numbers of solutions. -/
theorem IsIsomorphism.exists_isCount [Finite ι] [Finite κ] (h : X.IsIsomorphism X' j U)
    (m : X.Model) (m' : X'.Model)
    (hσ : ∀ Q : Perturbation m'.bundle, Nonempty (SignSystem m'.ends Q o₀ r r')) :
    ∃ c, m.IsCount m.ends.slicedData o₀ r r' c ∧ m'.IsCount m'.ends.slicedData o₀ r r' c := by
  obtain ⟨ρ, hρ, hj, hE⟩ := h.exists_isEquivalence m m'
  have hj' k t y (ht : ρ + 1 < endSign ι κ k * t) := hj k t y ((lt_add_one ρ).trans ht)
  obtain ⟨P, -, hPw, hPs, hP⟩ := m'.exists_isRegularOver (R := ρ + 2) (by linarith)
  have hC : IsClosed {x | ρ + 2 ≤ m'.ends.time x} :=
    isClosed_le continuous_const m'.ends.isEndSystem.contMDiff.continuous
  have hK (x) (hx : m.ends.time x ≤ ρ) : ¬ρ + 2 ≤ m'.ends.time (j x) := fun h1 => by
    have h2 := hE.max_time_eq hj le_rfl hρ x
    rw [max_eq_left hx, max_eq_right (by linarith)] at h2
    linarith
  have h1 := hP.isCylindrical.carry hPw hE hC hK hj
  have h2 := Family.IsSliced.carry hE hj' (fun x hx => hx.trans (lt_add_one ρ).le) (by linarith)
    (by linarith) (fun y hy => hy) hPw hC hK (hPs.isSliced (by linarith) (by linarith))
  have h3 := Family.isImage_carry hPw hE hC hK hP.isCylindrical.posDef (c := fun _ _ => ())
    (c' := fun _ _ => ()) fun _ _ => rfl
  have h4 (x) : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m'.ends.withLimits x} 0 :=
    (hP.isRegularTo x).mono fun z hz => ⟨hz, subset_closure trivial⟩
  have h5 (x) := (h3.isRegularTo_iff (fun _ => continuous_of_discreteTopology)
    (fun _ => continuous_of_discreteTopology) hj).2 (h4 x)
  obtain ⟨o, ho⟩ := m'.exists_isCoherent hσ hP.isCylindrical
  obtain ⟨o', ho', h6⟩ := h3.exists_isCoherent hj (fun _ _ _ => rfl) ho
  exact ⟨_, ⟨_, o', h1, ⟨_, h2.mem_slicedData⟩, h5, ho', rfl⟩, P, o, hP.isCylindrical,
    ⟨1, (hPs.isSliced (by linarith) one_pos).mem_slicedData⟩, h4, ho,
    funext₂ fun x y => congrArg Int.cast (h6 _ _)⟩

/-- **Bordisms have numbers of solutions.** -/
theorem exists_isCount [Finite ι] [Finite κ] (X : Bordism N N') (hr : Injective r)
    (hr' : Injective r') (hσ : ∀ (m : X.Model) (Q : Perturbation m.bundle),
      Nonempty (SignSystem m.ends Q o₀ r r')) : ∃ c, IsCount o₀ X r r' c := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨P, h1, -, hs, hP⟩ := m.exists_isRegularOver one_pos
  obtain ⟨o, ho⟩ := m.exists_isCoherent (hσ m) hP.isCylindrical
  exact ⟨_, hr, hr', m, P, o, h1, ⟨1, one_pos, hs⟩, hP, ho, rfl⟩

/-- **Bordisms have matrices.** -/
theorem exists_isMatrix [Finite ι] [Finite κ] (X : Bordism N N') (hr : Injective r)
    (hr' : Injective r') (hσ : ∀ (m : X.Model) (Q : Perturbation m.bundle),
      Nonempty (SignSystem m.ends Q o₀ r r')) : ∃ c, IsMatrix o₀ X r r' c :=
  (exists_isCount X hr hr' hσ).imp fun c h => ⟨1, one_ne_zero, c, h, (one_smul ℂ c).symm⟩

theorem IsMatrix.injective {c : Entries N N'} (hc : IsMatrix o₀ X r r' c) :
    Injective r ∧ Injective r' := by
  obtain ⟨-, -, c, hc, -⟩ := hc
  exact ⟨hc.1, hc.2.1⟩

/-- The numbers of solutions on a bordism are those on a model. -/
theorem IsCount.exists_model {c : Entries N N'} (hc : IsCount o₀ X r r' c) :
    ∃ m : X.Model, m.IsCount m.ends.slicedData o₀ r r' c := by
  obtain ⟨-, -, m, P, o, -, ⟨R, hR, hs⟩, hP, ho, rfl⟩ := hc
  exact ⟨m, P, o, hP.isCylindrical, ⟨R, (hs.isSliced hR hR).mem_slicedData⟩, fun x =>
    (hP.isRegularTo x).mono fun z hz => ⟨hz, subset_closure trivial⟩, ho, rfl⟩

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {c c' : Entries N N'}

/-- Numbers of solutions for two data in a class are homotopic, up to a sign. -/
theorem Model.IsCount.isHomotopic {m : X.Model}
    {𝒟 : ℝ → Set (m.frame.Stretch × ((X.Space → FormSpace) → X.Space → FormSpace))}
    (h : m.IsCount 𝒟 o₀ r r' c) (h' : m.IsCount 𝒟 o₀ r r' c') (hD : Monotone 𝒟)
    (hD' : ∀ {R G τ τ'}, (G, τ) ∈ 𝒟 R → (∀ A, m.bundle.IsConnection A → τ' A = τ A) →
      (G, τ') ∈ 𝒟 R)
    (hσ : ∀ Q : Perturbation m.bundle, Nonempty (SignSystem m.ends Q o₀ r r'))
    (hC : ∀ {R : ℝ} {Q : Perturbation m.bundle}, m.ends.IsLate Q.toFun R →
      ∀ σ : SignSystem m.ends Q o₀ r r', ComparisonLaws σ (𝒟 R)) :
    Entries.IsHomotopic r r' c c' := by
  obtain ⟨e, K, h1⟩ := Model.IsCount.exists_sub_eq (c := Bool.rec c c') (Bool.rec h h') hD hD'
    hσ hC
  refine ⟨e, K, funext₂ fun x y => (h1 x y).symm.trans ?_⟩
  simp [Units.smul_def]

variable (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
  (hσ : ∀ {X : Bordism N N'} (m : X.Model) (Q : Perturbation m.bundle),
    Nonempty (SignSystem m.ends Q o₀ r r'))
  (h : X.IsIsomorphism X' j U)
include ho₀ hσ h

/-- **The numbers of solutions on isomorphic bordisms** are homotopic, up to a sign. -/
theorem IsIsomorphism.isHomotopic {m : X.Model} {m' : X'.Model}
    (hc : m.IsCount m.ends.slicedData o₀ r r' c) (hc' : m'.IsCount m'.ends.slicedData o₀ r r' c') :
    Entries.IsHomotopic r r' c c' := by
  obtain ⟨c₀, h1, h1'⟩ := h.exists_isCount m m' (hσ m')
  exact (hc.isHomotopic h1 (fun _ _ => QuaternionBundle.Ends.slicedData_mono)
    QuaternionBundle.Ends.mem_slicedData_congr (hσ m) (Model.comparisonLaws ho₀)).trans
      (h1'.isHomotopic hc' (fun _ _ => QuaternionBundle.Ends.slicedData_mono)
        QuaternionBundle.Ends.mem_slicedData_congr (hσ m') (Model.comparisonLaws ho₀))

/-- **The matrix of a bordism is determined** up to homotopy and a factor, also for isomorphic
bordisms. -/
theorem IsMatrix.isNullHomotopic_sub (hc : IsMatrix o₀ X r r' c) (hc' : IsMatrix o₀ X' r r' c') :
    ∃ a : ℂ, a ≠ 0 ∧ Entries.IsNullHomotopic r r' (c' - a • c) := by
  obtain ⟨a, ha, c, hc, rfl⟩ := hc
  obtain ⟨a', ha', c', hc', rfl⟩ := hc'
  obtain ⟨m, hm⟩ := hc.exists_model
  obtain ⟨m', hm'⟩ := hc'.exists_model
  exact (h.isHomotopic ho₀ hσ hm hm').exists_isNullHomotopic ha ha'

end FurtherProofs.InstantonKnot.Bordism
