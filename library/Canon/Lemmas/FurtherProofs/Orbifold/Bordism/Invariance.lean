/-
The numbers of solutions on a bordism over orbifolds are determined up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Laws
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CylindricalFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Models
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Regular

/-!
# Numbers of solutions on isomorphic bordisms over orbifolds

The numbers of solutions on two isomorphic bordisms are compared: data which live late on the ends
are carried from the one to the other, and on each bordism they give the same numbers as all other
data, up to homotopy.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.exists_isCount`: common numbers of solutions.
* `FurtherProofs.Orbifold.Bordism.exists_isCount`: bordisms have numbers of solutions.
* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.isHomotopic`: **isomorphic bordisms** have
  homotopic numbers of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {r : ι → ℕ} {r' : κ → ℕ} {X X' : Bordism N N'} {j U}

/-- **Isomorphic bordisms** have common numbers of solutions. -/
theorem IsIsomorphism.exists_isCount [Finite ι] [Finite κ] (h : X.IsIsomorphism X' j U)
    (m : X.Model) (m' : X'.Model) (hr : Injective r) (hr' : Injective r') :
    ∃ c, m.IsCount m.ends.slicedData r r' c ∧ m'.IsCount m'.ends.slicedData r r' c := by
  obtain ⟨ρ, hρ, hj, hE⟩ := h.exists_isEquivalence m m'
  have hj' k t y (ht : ρ + 1 < endSign ι κ k * t) := hj k t y ((lt_add_one ρ).trans ht)
  obtain ⟨P, h0, hPw, hPs, hP⟩ := m'.exists_isRegularOver (R := ρ + 2) (by linarith)
  have hG (l x) : ((P.metric l).toFun x).PosDef := by
    have h1 : ((P.metric l).toFun x) = 1 := congrArg (fun G => G.toFun x) h0
    exact h1 ▸ Matrix.PosDef.one
  have hC : IsClosed {x | ρ + 2 ≤ m'.ends.time x} :=
    isClosed_le continuous_const m'.ends.isEndSystem.contMDiff.continuous
  have hK (x) (hx : m.ends.time x ≤ ρ) : ¬ρ + 2 ≤ m'.ends.time (j x) := fun h1 => by
    have h2 := hE.max_time_eq hj le_rfl hρ x
    rw [max_eq_left hx, max_eq_right (by linarith)] at h2
    linarith
  have h1 := hP.isCylindrical.carry hPw hE hC hK hj
  have h2 := Family.IsSliced.carry hE hj' (fun x hx => hx.trans (lt_add_one ρ).le) (by linarith)
    (by linarith) (fun y hy => hy) hPw hC hK (hPs.isSliced (by linarith) (by linarith))
  have h3 := Family.isImage_carry hPw hE hC hK hG (c := fun _ _ => ())
    (c' := fun _ _ => ()) fun _ _ => rfl
  have h4 (x) : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m'.ends.withLimits x} 0 :=
    (hP.isRegularTo x).mono fun z hz => ⟨hz, subset_closure trivial⟩
  have h5 (x) := (h3.isRegularTo_iff (fun _ => continuous_of_discreteTopology)
    (fun _ => continuous_of_discreteTopology) hj).2 (h4 x)
  obtain ⟨o, ho⟩ := exists_isCoherent hr hr' hP.isCylindrical
  obtain ⟨o', ho', h6⟩ := h3.exists_isCoherent hj (fun _ _ _ _ => rfl) ho
  exact ⟨_, ⟨_, o', h1, ⟨_, h2.mem_slicedData⟩, h5, ho', rfl⟩, P, o, hP.isCylindrical,
    ⟨1, (hPs.isSliced (by linarith) one_pos).mem_slicedData⟩, h4, ho,
    funext₂ fun x y => h6 _ _⟩

/-- **Bordisms have numbers of solutions.** -/
theorem exists_isCount [Finite ι] [Finite κ] (X : Bordism N N') (hr : Injective r)
    (hr' : Injective r') : ∃ c, IsCount X r r' c := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨P, h1, -, hs, hP⟩ := m.exists_isRegularOver one_pos
  obtain ⟨o, ho⟩ := exists_isCoherent hr hr' hP.isCylindrical
  exact ⟨_, hr, hr', m, P, o, h1, ⟨1, one_pos, hs⟩, hP, ho, rfl⟩

/-- The numbers of solutions on a bordism are those on a model. -/
theorem IsCount.exists_model {c : Entries N N'} (hc : IsCount X r r' c) :
    ∃ m : X.Model, m.IsCount m.ends.slicedData r r' c := by
  obtain ⟨-, -, m, P, o, -, ⟨R, hR, hs⟩, hP, ho, rfl⟩ := hc
  exact ⟨m, P, o, hP.isCylindrical, ⟨R, (hs.isSliced hR hR).mem_slicedData⟩, fun x =>
    (hP.isRegularTo x).mono fun z hz => ⟨hz, subset_closure trivial⟩, ho, rfl⟩

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {c c' : Entries N N'}

/-- The numbers of solutions on models of isomorphic bordisms are homotopic, up to a sign. -/
theorem IsIsomorphism.isHomotopic_of_model (h : X.IsIsomorphism X' j U) (hr : Injective r)
    (hr' : Injective r') {m : X.Model} {m' : X'.Model} (hc : m.IsCount m.ends.slicedData r r' c)
    (hc' : m'.IsCount m'.ends.slicedData r r' c') : Entries.IsHomotopic r r' c c' := by
  obtain ⟨c₀, h1, h1'⟩ := h.exists_isCount m m' hr hr'
  have key {X : Bordism N N'} {m : X.Model} {c c' : Entries N N'}
      (h : m.IsCount m.ends.slicedData r r' c) (h' : m.IsCount m.ends.slicedData r r' c') :
      Entries.IsHomotopic r r' c c' :=
    Model.IsCount.isHomotopic (c := Bool.rec c c') (Bool.rec h h')
      (fun _ _ => QuaternionBundle.Ends.slicedData_mono)
      QuaternionBundle.Ends.mem_slicedData_congr hr hr' Model.comparisonLaws
  exact (key hc h1).trans (key h1' hc')

/-- **The numbers of solutions on isomorphic bordisms** are homotopic, up to a sign. -/
theorem IsIsomorphism.isHomotopic (h : X.IsIsomorphism X' j U) (hc : IsCount X r r' c)
    (hc' : IsCount X' r r' c') : Entries.IsHomotopic r r' c c' := by
  obtain ⟨m, hm⟩ := hc.exists_model
  obtain ⟨m', hm'⟩ := hc'.exists_model
  exact h.isHomotopic_of_model hc.1 hc.2.1 hm hm'

end FurtherProofs.Orbifold.Bordism
