/-
Tubes of links built component by component: a component appended, the solid tori cut down
to discs.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SurgeryMapDisc

/-!
# Tubes with a component appended

## Main results

* `Knot.Tube.exists_snoc`: the tube of a link followed by a disjoint tube of a knot.
* `Knot.Tube.exists_univBall`: the solid tori cut down to discs by the radial diffeomorphisms.
* `Knot.Tube.exists_pos_forall_mem_of_isOpen`: a thin solid torus lies in a neighbourhood of the
  component.
-/

open scoped Manifold ContDiff
open Manifold3 (stdOrientationRealComplex)

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A tube of a link and a tube of a knot whose solid tori are disjoint form the tube of the link
with the knot appended. -/
theorem exists_snoc {L : Link (𝓡 3) M n} {K : Link (𝓡 3) M 1} (T : Tube L) (U : Tube K)
    (h : ∀ i x y, T i x ≠ U 0 y) :
    ∃ (L' : Link (𝓡 3) M (n + 1)) (T' : Tube L'),
      (∀ (i : Fin n) x, T' i.castSucc x = T i x) ∧ (∀ x, T' (Fin.last n) x = U 0 x) ∧
      (∀ (i : Fin n) t, L' i.castSucc t = L i t) ∧ ∀ t, L' (Fin.last n) t = K 0 t := by
  have hc : ∀ i t s, L i t ≠ K 0 s := fun i t s e => h i (t, 0) (s, 0) (by rw [T.core, U.core, e])
  let L' : Link (𝓡 3) M (n + 1) :=
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := Fin.lastCases (K 0) fun a => L a
      contMDiff' := Fin.lastCases (by rw [Fin.lastCases_last]; exact K.contMDiff 0)
        fun a => by rw [Fin.lastCases_castSucc]; exact L.contMDiff a
      periodic' := Fin.lastCases (by rw [Fin.lastCases_last]; exact K.periodic 0)
        fun a => by rw [Fin.lastCases_castSucc]; exact L.periodic a
      mfderiv_ne_zero' := Fin.lastCases (fun t => by
          rw [Fin.lastCases_last]; exact K.mfderiv_ne_zero 0 t)
        fun a t => by rw [Fin.lastCases_castSucc]; exact L.mfderiv_ne_zero a t
      injective' := fun a b s t e => by
        induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
        · exact ⟨rfl, (K.injective e).2⟩
        · exact absurd e.symm (hc _ _ _)
        · exact absurd e (hc _ _ _)
        · exact ⟨congrArg _ (L.injective e).1, (L.injective e).2⟩ }
  have hL0 : ∀ (i : Fin n) t, L' i.castSucc t = L i t := fun i t =>
    congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ → M) i) t
  have hL1 : ∀ t, L' (Fin.last n) t = K 0 t := fun t =>
    congrFun (Fin.lastCases_last (motive := fun _ => ℝ → M)) t
  let T' : Tube L' :=
    { toFun := Fin.lastCases (U 0) fun a => T a
      contMDiff' := Fin.lastCases (by rw [Fin.lastCases_last]; exact U.contMDiff 0)
        fun a => by rw [Fin.lastCases_castSucc]; exact T.contMDiff a
      periodic' := Fin.lastCases (by rw [Fin.lastCases_last]; exact U.periodic 0)
        fun a => by rw [Fin.lastCases_castSucc]; exact T.periodic a
      mfderiv_injective' := Fin.lastCases (fun p => by
          rw [Fin.lastCases_last]; exact U.mfderiv_injective 0 p)
        fun a p => by rw [Fin.lastCases_castSucc]; exact T.mfderiv_injective a p
      injective' := fun a b s t w w' e => by
        induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
        · exact ⟨rfl, (U.injective e).2⟩
        · exact absurd e.symm (h _ _ _)
        · exact absurd e (h _ _ _)
        · exact ⟨congrArg _ (T.injective e).1, (T.injective e).2⟩
      core' := Fin.lastCases (fun t => by rw [Fin.lastCases_last, hL1]; exact U.core 0 t)
        fun a t => by rw [Fin.lastCases_castSucc, hL0]; exact T.core a t }
  exact ⟨L', T', fun i x => congrFun (Fin.lastCases_castSucc (motive := fun _ => ℝ × ℂ → M) i) x,
    fun x => congrFun (Fin.lastCases_last (motive := fun _ => ℝ × ℂ → M)) x, hL0, hL1⟩

/-- The solid tori of an oriented tube cut down to the discs of given radii by the radial
diffeomorphisms form an oriented tube of the same link. -/
theorem exists_univBall [IsManifold (𝓡 3) ∞ M] {L : Link (𝓡 3) M n} (T : Tube L)
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o) {R : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) :
    ∃ T' : Tube L, T'.PreservesOrientation o ∧
      ∀ i x, T' i x = T i (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) (R i) x.2) := by
  set D : Fin n → ℝ × ℂ → ℝ × ℂ := fun i x =>
    (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) (R i) x.2) with hDdef
  have hD : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (D i) := fun i =>
    (contDiff_fst.prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contMDiff
  have hp : ∀ i z, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      o (T i ∘ D i) z := fun i z =>
    (hT i (D i z)).comp (Manifold3.preservesAt_univBall (hR i) z)
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) ((hD i).mdifferentiableAt (by simp))
  refine ⟨{
    toFun := fun i => T i ∘ D i
    contMDiff' := fun i => by
      have h := (T.contMDiff_self i).comp (hD i)
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    periodic' := fun i t w => T.periodic i t _
    mfderiv_injective' := fun i p => by
      have h := (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hp i p)).1
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    injective' := fun i j s t w w' e => by
      obtain ⟨rfl, hw, hk⟩ := T.injective e
      exact ⟨rfl, ThinTube.injective_univBall hw, hk⟩
    core' := fun i t => ?_ }, hp, fun _ _ => rfl⟩
  simp [hDdef, OpenPartialHomeomorph.univBall_apply_zero, T.core]

/-- A thin enough solid torus lies in a given neighbourhood of the component. -/
theorem exists_pos_forall_mem_of_isOpen {L : Link (𝓡 3) M n} (T : Tube L) (i : Fin n) {U : Set M}
    (hU : IsOpen U) (h : ∀ t, L i t ∈ U) :
    ∃ ρ > 0, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ ρ → T i (t, w) ∈ U := by
  by_contra hcon
  push Not at hcon
  have hbad : ∀ ε > 0, ∃ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ x y : ℂ, ‖x‖ < ε ∧ ‖y‖ < ε ∧ T i (s, x) ∉ U := by
    intro ε hε
    obtain ⟨t, w, hw, hne⟩ := hcon (ε / 2) (by positivity)
    obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    refine ⟨t', ht', t', ht', w, w, by linarith, by linarith, ?_⟩
    rw [← T.apply_add_int_mul i t' m w]
    exact hne
  obtain ⟨s₀, t₀, u, hu, hR⟩ := ThinTube.exists_seq_tendsto (fun p _ => T i p ∉ U) hbad
  have h1 : Filter.Tendsto (fun k => T i (u k).1) Filter.atTop (nhds (T i (s₀, 0))) :=
    (((T.continuous i).comp continuous_fst).tendsto _).comp hu
  obtain ⟨k, hk⟩ := (h1.eventually (hU.mem_nhds (by rw [T.core]; exact h s₀))).exists
  exact hR k hk

end Knot.Tube
