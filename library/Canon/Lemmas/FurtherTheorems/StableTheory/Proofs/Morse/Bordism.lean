/-
The steps given by a bordism over a space.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Adapted
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.ConnectedBordism
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Exchange
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.Chain
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.Ends

/-!
# The steps of a bordism

Two connected closed four-manifolds which are bordant over a path connected space become the same
over it after surgeries on pairs of points, followed by surgeries on circles.

## Main definitions

* `FurtherTheorems.StableTheory.PointChain`, `FurtherTheorems.StableTheory.CircleChain`: chains of
  surgeries.

## Main results

* `FurtherTheorems.StableTheory.exists_steps`: the steps.
-/

open Set Function Filter BordismB Relation
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {K : Type*} [TopologicalSpace K] {M N : ClosedOrientedManifold 4}

/-- A chain of surgeries on pairs of points. -/
def PointChain : FourOver K → FourOver K → Prop :=
  ReflTransGen fun A B => A.Equiv B ∨ IsPointStep A B

/-- A chain of surgeries on circles. -/
def CircleChain : FourOver K → FourOver K → Prop :=
  ReflTransGen fun A B => A.Equiv B ∨ IsCircleStep A B

/-- Moving a map along a collar. -/
theorem homotopic_collar {X : Type} [TopologicalSpace X] {L : ClosedOrientedManifold 4}
    {c : EuclideanHalfSpace 1 × L.carrier → X} (hc : Continuous c) (G : C(X, K))
    {e e' : C(L.carrier, X)} {a : ℝ} (he : ∀ y, e y = c (Manifold.halfLineMk 0, y))
    (he' : ∀ y, e' y = c (Manifold.halfLineMk a, y)) : (G.comp e).Homotopic (G.comp e') := by
  refine ⟨⟨⟨fun p => G (c (Manifold.halfLineMk (p.1 * a), p.2)), ?_⟩, fun y => ?_, fun y => ?_⟩⟩
  · exact G.continuous.comp (hc.comp ((Manifold.continuous_halfLineMk.comp
      ((continuous_subtype_val.comp continuous_fst).mul_const a)).prodMk continuous_snd))
  · show G (c (Manifold.halfLineMk (((0 : unitInterval) : ℝ) * a), y)) = G (e y)
    rw [he, Set.Icc.coe_zero, zero_mul]
  · show G (c (Manifold.halfLineMk (((1 : unitInterval) : ℝ) * a), y)) = G (e' y)
    rw [he', Set.Icc.coe_one, one_mul]

/-- **The steps of a connected bordism.** -/
theorem exists_steps_of_connected (W : BordismB M N) [ConnectedSpace W.carrier]
    [Nonempty M.carrier] [Nonempty N.carrier] (G : C(W.carrier, K)) :
    ∃ A L B : FourOver K, PointChain (FourOver.ofClosed M (G.comp W.inEnd)) A ∧ CircleChain A L ∧
      PointChain (FourOver.ofClosed N (G.comp W.outEnd)) B ∧ CircleChain B L := by
  obtain ⟨F, δ, t, hh, ht, hδ1, ht5, hcr⟩ := exists_adaptedMorseFunction_no_extremum (by norm_num) W
  have hδ := hh.pos
  have hd2 : δ / 2 < δ := half_lt_self hδ
  have hM := isLevel_inCollar hh (half_pos hδ) hd2
  have hN := isLevel_outCollar hh (half_pos hδ) hd2
  have hF := F.contMDiff_toFun
  have hfin := BordismPresentation.finite_setOf_isCriticalPoint hF F.nondegenerate
  have hint : ∀ x, F.toFun x ∈ Icc (δ / 2) (1 - δ / 2) → (𝓡∂ (4 + 1)).IsInteriorPoint x :=
    fun x hx => hh.isInteriorPoint ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the critical points between two levels
  have hidx : ∀ {a b : ℝ} (j : ℕ), (∀ i, 1 ≤ i → i ≤ 4 → t i < b → a < t (i + 1) → i = j) →
      ∀ x, F.toFun x ∈ Icc a b → Manifold.IsCriticalPoint (𝓡∂ (4 + 1)) F.toFun x →
        HasMorseChart 4 F.toFun j x := fun {a b} j hj x hx hx' => by
    obtain ⟨i, h1, h2, h3, h4⟩ := hcr x hx'
    rw [← hj i h1 h2 (h3.1.trans_le hx.2) (hx.1.trans_lt h3.2)]
    exact h4
  have h12 := ht (show 1 < 2 by norm_num)
  have h23 := ht (show 2 < 3 by norm_num)
  have h34 := ht (show 3 < 4 by norm_num)
  have h45 := ht (show 4 < 4 + 1 by norm_num)
  have hlev : ∀ j, δ / 2 < t j → t j < 1 - δ / 2 →
      ∃ (C : ClosedOrientedManifold 4) (γ : ℝ × C.carrier → W.carrier) (η : ℝ),
        IsLevel W.orientation (fun x => F.toFun x - t j) C γ η := fun j h1 h2 =>
    exists_isLevel_of_mem_Ioo hF ⟨h1, h2⟩ hint fun x hx hx' => by
      obtain ⟨i, -, -, h3, -⟩ := hcr x hx'
      rw [hx, mem_Ioo, ht.lt_iff_lt, ht.lt_iff_lt] at h3
      omega
  obtain ⟨A, α, ηa, hA⟩ := hlev 2 (by linarith) (by linarith)
  obtain ⟨L, l, ηl, hL⟩ := hlev 3 (by linarith) (by linarith)
  obtain ⟨B, β, ηb, hB⟩ := hlev 4 (by linarith) (by linarith)
  have c1 := hA.exists_chain (p := 0) (q := 3) rfl hF hfin F.injOn G (by linarith)
    (fun x hx => hint x ⟨hx.1, by linarith [hx.2]⟩)
    (hidx 1 fun i h1 _ h2 _ => by rw [ht.lt_iff_lt] at h2; omega) hM
  have c2 := hL.exists_chain (p := 1) (q := 2) rfl hF hfin F.injOn G (by linarith)
    (fun x hx => hint x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (hidx 2 fun i _ _ h2 h3 => by rw [ht.lt_iff_lt] at h2 h3; omega) hA
  have c3 := hB.exists_chain (p := 2) (q := 1) rfl hF hfin F.injOn G (by linarith)
    (fun x hx => hint x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (hidx 3 fun i _ _ h2 h3 => by rw [ht.lt_iff_lt] at h2 h3; omega) hL
  have c4 := hN.exists_chain (p := 3) (q := 0) rfl hF hfin F.injOn G (by linarith)
    (fun x hx => hint x ⟨by linarith [hx.1], hx.2⟩)
    (hidx 4 fun i _ h1 _ h3 => by rw [ht.lt_iff_lt] at h3; omega) hB
  -- the chain read backwards
  have hrev : ∀ {p q : ℕ} {U V : FourOver K},
      ReflTransGen (fun U V : FourOver K => U.Equiv V ∨ IsTubeStep p q U V) U V →
        ReflTransGen (fun U V : FourOver K => U.Equiv V ∨ IsTubeStep q p U V) V U := fun h =>
    ReflTransGen.mono (fun _ _ h => Or.imp FourOver.Equiv.symm IsTubeStep.symm h) _ _
      (reflTransGen_swap.2 h)
  refine ⟨_, _, _, ReflTransGen.head (Or.inl (equiv_ofClosed (Diffeomorph.refl _ _ _)
    (fun z => Manifold.Orientation.preservesAt_id _ z)
    (homotopic_collar (a := δ / 2 + 0) W.continuous_inCollar G (fun _ => rfl) fun _ => rfl))) c1,
    ReflTransGen.mono (fun _ _ h => Or.imp_right IsTubeStep.isCircleStep h) _ _ c2,
    ReflTransGen.head (Or.inl (equiv_ofClosed (Diffeomorph.refl _ _ _)
    (fun z => Manifold.Orientation.preservesAt_id _ z)
    (homotopic_collar (a := δ / 2 + -0) W.continuous_outCollar G (fun _ => rfl) fun _ => rfl)))
      (hrev c4),
    ReflTransGen.mono (fun _ _ h => Or.imp_right IsTubeStep.isCircleStep h) _ _ (hrev c3)⟩

/-- **The steps of a bordism.**  Connected closed four-manifolds which are bordant over a path
connected space become the same after surgeries on pairs of points and on circles. -/
theorem exists_steps [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] [PathConnectedSpace K]
    {f : C(M.carrier, K)} {g : C(N.carrier, K)} (h : IsBordantMap f g) :
    ∃ A L B : FourOver K, PointChain (FourOver.ofClosed M f) A ∧ CircleChain A L ∧
      PointChain (FourOver.ofClosed N g) B ∧ CircleChain B L := by
  obtain ⟨W, G, hW, rfl, rfl⟩ := isConnectedBordant (by norm_num) h
  exact exists_steps_of_connected W G

end FurtherTheorems.StableTheory
