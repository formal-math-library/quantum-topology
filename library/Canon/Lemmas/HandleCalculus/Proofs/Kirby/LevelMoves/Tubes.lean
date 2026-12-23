/-
The tubes of a node as tubes in a copy of its level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.InnerTube
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Level

/-!
# Tubes in a copy of a level

The tubes of a regular node are tubes in every copy of its level, and tubes in the copy give
nodes with the same cut.  Tubes that are joined in the copy, or differ by parameters, give nodes
with the same handles.

## Main results

* `HandleCalculus.IsLevelCopy.exists_tubeLift`: the tubes lift.
* `HandleCalculus.IsLevelCopy.isTubeSystem`: tubes of the copy are tubes in the level.
* `HandleCalculus.IsLevelCopy.haveSameHandles_of_isGermJoined`: germs joined in the copy.
* `HandleCalculus.IsLevelCopy.haveSameHandles_reparam`: parameters changed.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
  {Y : ClosedOrientedManifold 3} {j : Y.carrier → M} {m : ℕ}

/-- Tubes in a copy of the level are tubes in the level. -/
theorem IsLevelCopy.isTubeSystem (hj : IsLevelCopy N o Y j)
    {S : Fin m → ℝ × ℂ → Y.carrier} (hS : Cerf.IsTubes S) :
    Cerf.IsTubeSystem N.level fun i p => j (S i p) where
  contMDiff i := hj.1.comp (hS.contMDiff i)
  periodic i t w := congrArg j (hS.periodic i t w)
  mfderiv_injective i p := by
    rw [show (fun q => j (S i q)) = j ∘ S i from rfl, mfderiv_comp p
      (hj.1.mdifferentiableAt (by simp)) ((hS.contMDiff i).mdifferentiableAt (by simp))]
    exact (hj.2.2.2.1 _).comp (hS.mfderiv_bijective i p).1
  injective i l s t w w' e := hS.injective i l s t w w' (hj.2.1.injective e)
  mem i p := hj.2.2.1 ▸ mem_range_self _

/-- Maps into a copy which give tubes in the level are tubes in the copy. -/
theorem IsLevelCopy.isTubes (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    {S : Fin m → ℝ × ℂ → Y.carrier}
    (hS : Cerf.IsTubeSystem N.level fun i p => j (S i p)) : Cerf.IsTubes S := by
  have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (S i) := fun i => by
    obtain ⟨g, hg, hgj⟩ := hj.exists_lift hN (hS.contMDiff i) (hS.mem i)
    rwa [show S i = g from funext fun p => hj.2.1.injective (hgj p).symm]
  refine ⟨hs, fun i t w => hj.2.1.injective (hS.periodic i t w), fun i p => ?_,
    fun i l s t w w' e => hS.injective i l s t w w' (congrArg j e)⟩
  exact hj.bijective_mfderiv (by simp [Module.finrank_prod, Complex.finrank_real_complex])
    ((hs i).mdifferentiableAt (by simp)) Filter.EventuallyEq.rfl (hS.mfderiv_injective i p)

/-- The tubes of a regular node lift to tubes of every copy of its level. -/
theorem IsLevelCopy.exists_tubeLift (hN : N.IsRegular) (hj : IsLevelCopy N o Y j) :
    ∃ S : Fin N.count → ℝ × ℂ → Y.carrier,
      Cerf.IsTubes S ∧ (fun i p => j (S i p)) = N.tube := by
  choose S _ hjS using fun i =>
    hj.exists_lift hN (hN.isTubeSystem.contMDiff i) (hN.isTubeSystem.mem i)
  have e : (fun i p => j (S i p)) = N.tube := funext fun i => funext fun p => hjS i p
  exact ⟨S, hj.isTubes hN (e ▸ hN.isTubeSystem), e⟩

/-- Tubes joined in the copy give nodes with the same handles. -/
theorem IsLevelCopy.haveSameHandles_of_isJoinedOff (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    {τ : Fin 0 → ℝ × ℂ → Y.carrier} {S S' : Fin N.count → ℝ × ℂ → Y.carrier}
    (h : Cerf.IsJoinedOff τ S S') :
    HaveSameHandles (N.withTube fun i p => j (S i p)) (N.withTube fun i p => j (S' i p)) := by
  induction h with
  | rel S S' hst =>
    obtain ⟨hS, hS', -, -, ⟨H, hH, hHt, -, h0, h1⟩ | ⟨-, a, -⟩⟩ := hst
    · exact .rel _ _ ⟨hN.withTube (hj.isTubeSystem hS), hN.withTube (hj.isTubeSystem hS'),
        .inl ⟨rfl, rfl, Equiv.refl _, fun u i p => j (H u i p), fun i => hj.1.comp (hH i),
          fun u => hj.isTubeSystem (hHt u), congrArg (fun T i p => j (T i p)) h0,
          fun i => congrArg (fun T p => j (T i p)) h1⟩⟩
    · exact a.elim0
  | refl S => exact .refl _
  | symm S S' _ ih => exact .symm _ _ ih
  | trans S S' S'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Tubes with germs joined in the copy give nodes with the same handles. -/
theorem IsLevelCopy.haveSameHandles_of_isGermJoined (hN : N.IsRegular)
    (hj : IsLevelCopy N o Y j) {τ : Fin 0 → ℝ × ℂ → Y.carrier}
    {S S' : Fin N.count → ℝ × ℂ → Y.carrier} (hS : Cerf.IsTubes S) (hS' : Cerf.IsTubes S')
    (h : Cerf.IsGermJoined τ S S') :
    HaveSameHandles (N.withTube fun i p => j (S i p)) (N.withTube fun i p => j (S' i p)) :=
  hj.haveSameHandles_of_isJoinedOff hN
    (h.isJoinedOff hS hS' (fun _ a => a.elim0) fun _ a => a.elim0)

/-- Rotations and reflections of the parameters of tubes of the copy give tubes, and nodes with
the same handles. -/
theorem IsLevelCopy.haveSameHandles_reparam (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    {S : Fin N.count → ℝ × ℂ → Y.carrier} (hS : Cerf.IsTubes S) (a : Fin N.count → ℝ)
    {ε : Fin N.count → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {σ : Fin N.count → ℂ → ℂ}
    (hσ : ∀ i, σ i = id ∨ σ i = starRingEnd ℂ) :
    Cerf.IsTubes (fun i (p : ℝ × ℂ) => S i (a i + ε i * p.1, σ i p.2)) ∧
      HaveSameHandles (N.withTube fun i p => j (S i p))
        (N.withTube fun i p => j (S i (a i + ε i * p.1, σ i p.2))) := by
  have hlin : ∀ i, ∃ L : ℂ ≃L[ℝ] ℂ, σ i = ⇑L := fun i => by
    rcases hσ i with h | h
    · exact ⟨.refl ℝ ℂ, h⟩
    · exact ⟨Complex.conjCLE, h.trans (funext fun z => rfl)⟩
  choose L hL using hlin
  have hsys := (hj.isTubeSystem hS).comp_normals a hε (g := σ)
    (fun i => by rw [hL i]; exact (L i).contDiff) (fun i => by rw [hL i]; exact (L i).injective)
    fun i w => by rw [hL i, (L i).fderiv]; exact (L i).injective
  refine ⟨hj.isTubes hN hsys, .rel _ _ ⟨hN.withTube (hj.isTubeSystem hS), hN.withTube hsys,
    .inr ⟨rfl, rfl, Equiv.refl _, fun i => ?_⟩⟩⟩
  exact ⟨a i, ε i, σ i, hε i, hσ i, fun s w => rfl⟩

end HandleCalculus

end
