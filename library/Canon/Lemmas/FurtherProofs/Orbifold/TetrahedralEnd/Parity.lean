/-
The numbers of trajectories over quotients by three signs are even.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.UniformGroup

/-!
# Trajectories over quotients by three signs

Let the bundle over a slice be that over the quotient of a simply connected manifold by three signs,
and let the critical connections be the flat ones.  An involution of the bundle acts on the
trajectories from a given flat connection to a class.  Up to translation it moves each of them.  So
their number is even.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.even_ncard_orbits`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

namespace QuaternionBundle.IsEightfold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {m : ℤˣ × ℤˣ × ℤˣ → Move I X} {t : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v w : Cover I X}
  (h : F.IsEightfold m t v w)
include h

/-- **There are involutions** which keep a flat connection but no other class of flat connections
pointwise. -/
private theorem exists_isTurn [CompactSpace X] [T2Space X] {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) (hA0 : ∀ i j x, F.curvature A i j x = 0) : ∃ U b,
      ∃ hU : F.IsTurn F U b, Function.Involutive hU.carry ∧ hU.carry A = A ∧ ∀ B,
        F.IsConnection B → (∀ i j x, F.curvature B i j x = 0) → hU.carry B = B →
          F.IsGaugeEquivalent A B := by
  obtain ⟨U, b, hb, hbb, h0, hb1⟩ := h.exists_involution
  obtain ⟨V, -, c, hc, hcA⟩ := h.exists_carry_eq isConnection_zero h.curvature_zero hA hA0
  obtain ⟨d, hd, hd1⟩ := hc.symm.exists_mul hb
  obtain ⟨e, he, he1⟩ := hd.exists_mul hc
  have h1 (B) : hc.symm.carry (hc.carry B) = B := hc.carry.injective hc.carry_symm_carry
  simp only [hd1] at he1
  refine ⟨_, e, he, fun B => ?_, ?_, fun B hB hB0 heB => ?_⟩
  · rw [he1, he1, h1, hbb, hc.carry_symm_carry]
  · rw [he1, ← hcA, h1, h0]
  · rw [he1] at heB
    have h2 := hc.symm.isConnection_carry.2 hB
    have h3 := hb1 _ h2 (fun i j x => ?_)
      (hc.carry.injective (heB.trans hc.carry_symm_carry.symm))
    · rw [← hc.isGaugeEquivalent_carry, hcA, hc.carry_symm_carry] at h3
      exact h3
    · rw [hc.symm.curvature_carry (hB.1.isDiffAt x), hB0, map_zero]

end QuaternionBundle.IsEightfold

namespace SliceDatum

variable {N : SliceDatum (𝓡 3)} {m : ℤˣ × ℤˣ × ℤˣ → Move (𝓡 3) N.Slice}
  {t : Cover (𝓡 3) N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v w : Cover (𝓡 3) N.Slice}
  (h : N.bundle.IsEightfold m t v w) (hN : N.term = 0) (hr : N.IsRegularModTwo)
include h hN hr

/-- **The numbers of trajectories are even.** -/
theorem even_ncard_orbits (X : {b // N.term.IsCritical b}) (s : N.CriticalClass) :
    ((N.orbits X s).ncard : ZMod 2) = 0 := by
  have hflat {A} : N.term.IsCritical A ↔ N.bundle.IsConnection A ∧
      ∀ i j x, N.bundle.curvature A i j x = 0 := by
    rw [hN]
    exact SliceTerm.isCritical_zero_iff
  have hG := isUniformGroup_of_isEightfold h hN
  obtain ⟨U, b, hU, hUU, hUX, hU1⟩ := h.exists_isTurn (hflat.1 X.2).1 (hflat.1 X.2).2
  have hUG : U ∈ N.bundle.automorphisms := ⟨b, hU.isBundleMap⟩
  have hu := hG.keeps hU hUG
  have hT := (hr.finite_orbits X s).1
  let φ (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (r : ℝ) := hU.carry (a r)
  have hφ (a) : φ (φ a) = a := funext fun r => hUU (a r)
  rw [Set.ncard_eq_toFinset_card _ hT, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution (fun S _ => φ '' S) (fun _ _ => by decide) (fun S hS _ hS' => ?_)
    (fun S hS => ?_) fun S _ => ?_
  · obtain ⟨a, ha, rfl⟩ := hT.mem_toFinset.1 hS
    obtain ⟨c, hc⟩ := hS'.subset ⟨a, ⟨0, by simp⟩, rfl⟩
    obtain ⟨-, Y, hY, haY⟩ := id ha
    have h1 : hU.carry Y.1 = Y.1 := funext fun x =>
      tendsto_nhds_unique ((isTrajectory_carry hu haY).tendsto_atTop x)
        (((haY.tendsto_atTop x).comp (tendsto_atTop_add_const_right _ c tendsto_id)).congr fun r =>
          congrFun (congrFun hc r) x)
    have h2 := hU1 _ (hflat.1 Y.2).1 (hflat.1 Y.2).2 h1
    have h3 : s = ⟦X⟧ := hY.symm.trans (Quotient.sound h2.symm)
    subst h3
    exact (hr.orbits_self X).subset ⟨a, ha, rfl⟩
  · obtain ⟨a, ⟨ha, Y, hY, haY⟩, rfl⟩ := hT.mem_toFinset.1 hS
    have := hr.connectedSpace
    have h1 := isTrajectory_carry hu haY
    have h0 : N.bundle.IsGaugeEquivalent (hU.carry X.1) X.1 := by
      rw [hUX]
      exact .refl _
    rw [hUX] at h1
    have h2 : N.term.IsCritical (hU.carry Y.1) := by
      rw [hflat, hU.isConnection_carry]
      refine ⟨(hflat.1 Y.2).1, fun i j x => ?_⟩
      rw [hU.curvature_carry ((hflat.1 Y.2).1.1.isDiffAt x), (hflat.1 Y.2).2, map_zero]
    exact hT.mem_toFinset.2 ⟨φ a, ⟨(index_operator_carry hu (by simp) hr.isRegular haY).trans ha,
      ⟨_, h2⟩, (Quotient.sound (hG.isGaugeEquivalent_carry hU hUG X.2 Y.2 h0)).trans
        hY, h1⟩, range_comp φ fun c r => a (r + c)⟩
  · simp only [image_image, hφ, image_id']

end SliceDatum

end FurtherProofs.Orbifold
