/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lie.CompactForm
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Handle
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.TorusConnection
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.FrameProduct

/-!
# The degrees of a handle

Frames over the connections of a surface in a torus have for the two loops of a handle the
monodromy of the twisting as their degree, as the outgoing holonomy is the inverse of a commutator.

## Main results

* `KTheory.ConjugationTwisting.hasFrameDegree_handle`: the degree.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle LieAlgebra.IsKilling

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {g m d : ℕ} {L : Type} [LieRing L]
  [LieAlgebra ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H P Q₀ Q' : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {T : PowerSystem τ d}
  [TopologicalSpace Q₀] [MulAction (Fin (m + 1) → G) Q₀]
  [TopologicalSpace Q'] [MulAction (Fin (m + 1) → G) Q']
  {σ₀ : CompactOperatorBundle (Fin (m + 1) → G)
    (WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) H Q₀}
  {τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) H Q'}
  {F : SurfaceConnection G g 0 m → Q'} {π : (Fin (m + 1) → G) →* unitary (H →L[ℂ] H)}
  {a : (ι → ℝ) → G} {B : Matrix ι ι ℤ}

/-- **The degrees of a handle**: for its two loops. -/
theorem hasFrameDegree_handle (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hH : ¬ FiniteDimensional ℂ H)
    (ν : Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst) (hF : ConnectionFrames τ' F π)
    (ha : Continuous a) (hadd : ∀ y y', a (y + y') = a y * a y')
    (hint : ∀ z : ι → ℤ, a (fun i => (z i : ℝ)) = 1)
    (hB : ∀ i, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single i s)))
      fun i' => (B i i' : ℝ)) (i : Fin g) (q q' : ι) :
    τ'.HasFrameDegree (fun s t => F (torusConnection a (Pi.single (.inl i, q) s)
      (Pi.single (.inl i, q') t))) (-B q q') := by
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have := locallyPathConnectedSpace_group (G := G)
  obtain ⟨M, D, hM, hMp, hMa⟩ := FurtherProofs.PushForward.exists_frameProduct hH T ν
  have ha0 : a 0 = 1 := by simpa using hadd 0 0
  simp only [torusConnection_single_inl ha0]
  refine hasFrameDegree_commutator hM (c := fun h i =>
    ((Fin.cons (Conjugation.mk h) fun _ => Conjugation.mk 1 : Fin (m + 1) → Conjugation G) i,
      WithTrivialAction.mk 0)) hMp
    (l := D.hom.comp (MonoidHom.inl _ _)) (r := D.hom.comp (MonoidHom.inr _ _)) (fun p q u => ?_)
    (fun p q u => ?_) (fun u v => (MonoidHom.commute_inl_inr u v).map D.hom) (fun w hw v => ?_)
    (fun u z hu => ?_) (F := fun x y => F (handleConnection m i x y)) ?_ (fun x y => ?_) ha hadd
    hint q q' (hB q) rfl
  · have h := hMa p q u 1
    rwa [τ.act_one] at h
  · have h := hMa p q 1 u
    rwa [τ.act_one] at h
  · exact continuousOn_univ.1 (D.map_strong w (fun _ => 1) Set.univ (fun v => (hw v).continuousOn)
      (isStrongOn_const 1 _) v)
  · obtain ⟨e, he⟩ := exists_toCircle_eq (Circle.norm_coe z)
    have hue : u = phase e * 1 := Subtype.ext (by rw [coe_phase_mul, he, hu]; rfl)
    change (D.hom (u, 1)).1 = _
    rw [hue, D.hom_phase_mul, Prod.mk_one_one, map_one, coe_phase_mul, he]
    rfl
  · refine hF.continuous_frame.comp ((continuous_pi fun j => ?_).prodMk continuous_const)
    obtain (j | j) | j := j
    · exact (continuous_apply j).comp
        ((continuous_mulSingle (A := fun _ : Fin g => G) i).comp continuous_fst)
    · exact (continuous_apply j).comp
        ((continuous_mulSingle (A := fun _ : Fin g => G) i).comp continuous_snd)
    · exact continuous_const
  · refine (hF.proj_frame _).trans ?_
    rw [← headHolonomy_handleConnection (m := m) i x y]
    rfl

end KTheory.ConjugationTwisting
