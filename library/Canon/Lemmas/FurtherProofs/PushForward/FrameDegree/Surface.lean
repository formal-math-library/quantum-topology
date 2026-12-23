/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.FurtherProofs.PushForward.ConnectionFrames
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Annulus
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.SurfaceHandle
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Torus
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Trivial
import Canon.Lemmas.Topology.AngleCocycle.Group.LineBundles

/-!
# The theta functions of a surface

The outgoing holonomies of a connection in a torus do not depend on the transports `a_i` and `δ_k`.
So frames over these connections have theta functions, which the degrees on the single handles and
outgoing circles determine: while `b_i` or `d_k` is one, `a_i` or `δ_k` may leave the torus, and the
other degrees vanish because the group is simply connected.

## Main results

* `KTheory.ConjugationTwisting.exists_connectionTheta`: the theta functions.
-/

noncomputable section

open Topology AngleCocycle LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

section connection

variable {G ι : Type*} {g m : ℕ}

/-- The connection without incoming circles with the transports `w` for `a_i` and `δ_k`, and `z` for
`b_i` and `d_k`. -/
def pairConnection (w z : Fin g ⊕ Fin m → G) : SurfaceConnection G g 0 m :=
  (Sum.elim (Sum.elim (fun i => w (.inl i)) fun i => z (.inl i))
    (Sum.elim (fun i => i.elim0) fun k => w (.inr k)), fun k => z (.inr k))

/-- The connections in a torus are of this form. -/
theorem torusConnection_eq (a : (ι → ℝ) → G) (x y : (Fin g ⊕ Fin m) × ι → ℝ) :
    torusConnection a x y =
      pairConnection (fun s => a fun q => x (s, q)) fun s => a fun q => y (s, q) :=
  rfl

/-- These connections depend continuously on the transports. -/
theorem continuous_pairConnection [TopologicalSpace G] {X : Type*} [TopologicalSpace X]
    {w z : X → Fin g ⊕ Fin m → G} (hw : ∀ s, Continuous fun x => w x s)
    (hz : ∀ s, Continuous fun x => z x s) : Continuous fun x => pairConnection (w x) (z x) := by
  refine Continuous.prodMk (continuous_pi ?_) (continuous_pi fun k => hz (.inr k))
  rintro ((i | i) | i | k)
  · exact hw (.inl i)
  · exact hz (.inl i)
  · exact i.elim0
  · exact hw (.inr k)

variable [Group G]

/-- A connection in a torus with the transport `a_i` or `δ_k` multiplied by `u`. -/
def shiftedConnection (a : (ι → ℝ) → G) (s : Fin g ⊕ Fin m) (u : G)
    (x y : (Fin g ⊕ Fin m) × ι → ℝ) : SurfaceConnection G g 0 m :=
  pairConnection (fun s' => (Pi.mulSingle s u : Fin g ⊕ Fin m → G) s' * a fun q => x (s', q))
    fun s' => a fun q => y (s', q)

/-- Multiplication with an element of the torus changes a coordinate. -/
theorem shiftedConnection_single [DecidableEq ι] {a : (ι → ℝ) → G}
    (hadd : ∀ y y', a (y + y') = a y * a y') (hzero : a 0 = 1) (i : (Fin g ⊕ Fin m) × ι) (r : ℝ)
    (x y : (Fin g ⊕ Fin m) × ι → ℝ) : shiftedConnection a i.1 (a (Pi.single i.2 r)) x y =
      torusConnection a (Pi.single i r + x) y := by
  rw [torusConnection_eq, shiftedConnection]
  refine congrArg (pairConnection · fun s' => a fun q => y (s', q)) (funext fun s' => ?_)
  have h : (fun q => (Pi.single i r + x : (Fin g ⊕ Fin m) × ι → ℝ) (s', q)) =
      (fun q => (Pi.single i r : (Fin g ⊕ Fin m) × ι → ℝ) (s', q)) + fun q => x (s', q) := rfl
  rw [h, hadd]
  refine congrArg (· * a fun q => x (s', q)) ?_
  rcases eq_or_ne s' i.1 with rfl | hs
  · rw [Pi.mulSingle_eq_same]
    refine congrArg a (funext fun q => ?_)
    rcases eq_or_ne q i.2 with rfl | hq
    · simp
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne fun h => hq (congrArg Prod.snd h)]
  · rw [Pi.mulSingle_eq_of_ne hs, ← hzero]
    refine congrArg a (funext fun q => ?_)
    rw [Pi.single_eq_of_ne fun h => hs (congrArg Prod.fst h), Pi.zero_apply]

/-- Coordinates of the torus may change by integers. -/
theorem apply_add_int {a : (ι → ℝ) → G} (hadd : ∀ y y', a (y + y') = a y * a y')
    (hint : ∀ z : ι → ℤ, a (fun i => (z i : ℝ)) = 1) (x : (Fin g ⊕ Fin m) × ι → ℝ)
    (z : (Fin g ⊕ Fin m) × ι → ℤ) (s : Fin g ⊕ Fin m) :
    a (fun q => (x + fun i => (z i : ℝ)) (s, q)) = a fun q => x (s, q) :=
  (hadd (fun q => x (s, q)) _).trans (by rw [hint fun q => z (s, q), mul_one])

omit [Group G] in
/-- The connections in a torus depend continuously on the coordinates. -/
theorem continuous_torusConnection [TopologicalSpace G] {a : (ι → ℝ) → G} (ha : Continuous a) :
    Continuous fun q : ((Fin g ⊕ Fin m) × ι → ℝ) × ((Fin g ⊕ Fin m) × ι → ℝ) =>
      torusConnection a q.1 q.2 :=
  continuous_pairConnection (X := ((Fin g ⊕ Fin m) × ι → ℝ) × ((Fin g ⊕ Fin m) × ι → ℝ))
    (w := fun q s => a fun j => q.1 (s, j)) (z := fun q s => a fun j => q.2 (s, j))
    (fun _ => by fun_prop) fun _ => by fun_prop

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The shifted connections depend continuously on the data. -/
theorem continuous_shiftedConnection {X : Type*} [TopologicalSpace X] {a : (ι → ℝ) → G}
    (ha : Continuous a) (s : Fin g ⊕ Fin m) {u : X → G} (hu : Continuous u)
    {x y : X → (Fin g ⊕ Fin m) × ι → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun p => shiftedConnection a s (u p) (x p) (y p) := by
  refine continuous_pairConnection (fun s' => Continuous.mul ?_ (by fun_prop)) (by fun_prop)
  exact (continuous_apply s').comp ((continuous_mulSingle s).comp hu)

/-- The outgoing holonomies when `a_i` commutes with `b_i`, and `δ_k` with `d_k`. -/
theorem outMap_pairConnection {w w' z : Fin g ⊕ Fin m → G} (h : ∀ s, Commute (w s) (z s))
    (h' : ∀ s, Commute (w' s) (z s)) :
    (SurfaceConnection.outMap _ _ _ _).1 (pairConnection w z) =
      (SurfaceConnection.outMap _ _ _ _).1 (pairConnection w' z) := by
  have key : ∀ w : Fin g ⊕ Fin m → G, (∀ s, Commute (w s) (z s)) →
      (pairConnection w z).headHolonomy = ((List.ofFn fun k => z (.inr k)).prod)⁻¹ := by
    intro w h
    have h1 : ∀ i, w (.inl i) * z (.inl i) * (w (.inl i))⁻¹ * (z (.inl i))⁻¹ = 1 := fun i => by
      rw [(h _).eq, mul_inv_cancel_right, mul_inv_cancel]
    have h2 : ∀ k, w (.inr k) * z (.inr k) * (w (.inr k))⁻¹ = z (.inr k) := fun k => by
      rw [(h _).eq, mul_inv_cancel_right]
    simp [SurfaceConnection.headHolonomy, pairConnection, SurfaceConnection.transport,
      SurfaceConnection.tailHolonomy, h1, h2]
  refine funext fun i => ?_
  induction i using Fin.cases with
  | zero => exact congrArg Conjugation.mk ((key w h).trans (key w' h').symm)
  | succ k => rfl

/-- While `b_i` or `d_k` is one, the outgoing holonomies do not depend on `a_i` or `δ_k`. -/
theorem outMap_shiftedConnection {a : (ι → ℝ) → G} (hadd : ∀ y y', a (y + y') = a y * a y')
    (hzero : a 0 = 1) {s : Fin g ⊕ Fin m} {x y : (Fin g ⊕ Fin m) × ι → ℝ}
    (hy : ∀ q, y (s, q) = 0) (u u' : G) :
    (SurfaceConnection.outMap _ _ _ _).1 (shiftedConnection a s u x y) =
      (SurfaceConnection.outMap _ _ _ _).1 (shiftedConnection a s u' x y) := by
  have h : ∀ (u : G) s', Commute ((Pi.mulSingle s u : Fin g ⊕ Fin m → G) s' *
      a fun q => x (s', q)) (a fun q => y (s', q)) := fun u s' => by
    rcases eq_or_ne s' s with rfl | hs
    · rw [show (fun q => y (s', q)) = 0 from funext hy, hzero]
      exact Commute.one_right _
    · rw [Pi.mulSingle_eq_of_ne hs, one_mul, Commute, SemiconjBy, ← hadd, ← hadd, add_comm]
  exact outMap_pairConnection (h u) (h u')

/-- In a torus, the outgoing holonomies do not depend on the `a_i` and `δ_k`. -/
theorem outMap_torusConnection {a : (ι → ℝ) → G} (hadd : ∀ y y', a (y + y') = a y * a y')
    (x x' y : (Fin g ⊕ Fin m) × ι → ℝ) :
    (SurfaceConnection.outMap _ _ _ _).1 (torusConnection a x y) =
      (SurfaceConnection.outMap _ _ _ _).1 (torusConnection a x' y) := by
  have h : ∀ (x : (Fin g ⊕ Fin m) × ι → ℝ) s,
      Commute (a fun q => x (s, q)) (a fun q => y (s, q)) := fun x s => by
    rw [Commute, SemiconjBy, ← hadd, ← hadd, add_comm]
  rw [torusConnection_eq, torusConnection_eq]
  exact outMap_pairConnection (h x) (h x')

end connection

namespace ConnectionFrames

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {g m d : ℕ} {ι H Q : Type} [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q]
  [MulAction (Fin (m + 1) → G) Q]
  {τ : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) H Q}
  {F : SurfaceConnection G g 0 m → Q} {π : (Fin (m + 1) → G) →* unitary (H →L[ℂ] H)}
  {a : (ι → ℝ) → G}

/-- Frames have degree zero in a transport `a_i` or `δ_k` and any loop along which `b_i` or `d_k` is
one. -/
theorem hasFrameDegree_zero (hG : SimplyConnectedSpace G) (hF : ConnectionFrames τ F π)
    (ha : Continuous a) (hadd : ∀ y y', a (y + y') = a y * a y')
    (hint : ∀ z : ι → ℤ, a (fun i => (z i : ℝ)) = 1) (i : (Fin g ⊕ Fin m) × ι)
    {x y : ℝ → (Fin g ⊕ Fin m) × ι → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hx1 : ∀ t, ∃ z : (Fin g ⊕ Fin m) × ι → ℤ, x (t + 1) = x t + fun i => (z i : ℝ))
    (hy1 : ∀ t, ∃ z : (Fin g ⊕ Fin m) × ι → ℤ, y (t + 1) = y t + fun i => (z i : ℝ))
    (hyi : ∀ t q, y t (i.1, q) = 0) :
    τ.HasFrameDegree (fun s t => F (torusConnection a (Pi.single i s + x t) (y t))) 0 := by
  have : LocallyPathConnectedSpace G := locallyPathConnectedSpace_group
  have hzero : a 0 = 1 := (congrArg a (funext fun _ => Int.cast_zero.symm)).trans (hint 0)
  have h := CompactOperatorBundle.hasFrameDegree_zero_of_extends (τ := τ)
    (f := fun (u : G) t => F (shiftedConnection a i.1 u (x t) (y t))) hasTrivialLineBundles_group
    (hF.continuous_frame.comp (continuous_shiftedConnection ha i.1 continuous_fst
      (hx.comp continuous_snd) (hy.comp continuous_snd)))
    (fun u t => ?_) (fun u u' t => ?_) (c := fun s => a (Pi.single i.2 s))
    (ha.comp (continuous_single (A := fun _ : ι => ℝ) i.2)) fun s => ?_
  · simpa only [shiftedConnection_single hadd hzero] using h
  · obtain ⟨z, hz⟩ := hx1 t
    obtain ⟨z', hz'⟩ := hy1 t
    simp only [hz, hz', shiftedConnection, apply_add_int hadd hint]
  · rw [hF.proj_frame, hF.proj_frame, outMap_shiftedConnection hadd hzero (hyi t) u u']
  · have h1 : (Pi.single i.2 1 : ι → ℝ) = fun j => ((Pi.single i.2 1 : ι → ℤ) j : ℝ) := by
      funext j
      rcases eq_or_ne j i.2 with rfl | hj <;> simp [*]
    rw [Pi.single_add, hadd, h1, hint, mul_one]

/-- **The theta functions of frames over the connections in a torus**, from the degrees on single
handles and outgoing circles. -/
theorem exists_theta [Fintype ι] (hG : SimplyConnectedSpace G) (hF : ConnectionFrames τ F π)
    (ha : Continuous a) (hadd : ∀ y y', a (y + y') = a y * a y')
    (hint : ∀ z : ι → ℤ, a (fun i => (z i : ℝ)) = 1) {B : Matrix ι ι ℤ}
    (hhandle : ∀ (i : Fin g) (q q' : ι), τ.HasFrameDegree (fun s t => F (torusConnection a
      (Pi.single (.inl i, q) s) (Pi.single (.inl i, q') t))) (-B q q'))
    (hcircle : ∀ (k : Fin m) (q q' : ι), τ.HasFrameDegree (fun s t => F (torusConnection a
      (Pi.single (.inr k, q) s) (Pi.single (.inr k, q') t))) (-B q' q)) :
    ∃ θ : ((Fin g ⊕ Fin m) × ι → ℝ) → ((Fin g ⊕ Fin m) × ι → ℝ) → unitary (H →L[ℂ] H),
      (∀ v, Continuous fun q : ((Fin g ⊕ Fin m) × ι → ℝ) × ((Fin g ⊕ Fin m) × ι → ℝ) =>
        (θ q.1 q.2 : H →L[ℂ] H) v) ∧
      (∀ x y, F (torusConnection a x y) = τ.act (F (torusConnection a 0 y)) (θ x y)) ∧
      (∀ y, θ 0 y = 1) ∧
      ∀ x y (z z' : (Fin g ⊕ Fin m) × ι → ℤ),
        (θ (x + fun i => (z i : ℝ)) (y + fun i => (z' i : ℝ)) : H →L[ℂ] H) =
          (Circle.exp (2 * Real.pi * ∑ i, ∑ j, x i * surfaceDegrees g m B i j * z' j) : ℂ) •
            (θ x y : H →L[ℂ] H) := by
  have hone : ∀ (j : (Fin g ⊕ Fin m) × ι) (t : ℝ), ∃ z : (Fin g ⊕ Fin m) × ι → ℤ,
      (Pi.single j (t + 1) : (Fin g ⊕ Fin m) × ι → ℝ) = Pi.single j t + fun i => (z i : ℝ) :=
    fun j t => ⟨Pi.single j 1, by
      rw [Pi.single_add]
      congr 1
      funext i
      rcases eq_or_ne i j with rfl | h <;> simp [*]⟩
  have hzero : ∀ t : ℝ, ∃ z : (Fin g ⊕ Fin m) × ι → ℤ,
      (0 : (Fin g ⊕ Fin m) × ι → ℝ) = 0 + fun i => (z i : ℝ) :=
    fun t => ⟨0, by simp [← Pi.zero_def]⟩
  have hsingle : ∀ j : (Fin g ⊕ Fin m) × ι,
      Continuous fun t : ℝ => (Pi.single j t : (Fin g ⊕ Fin m) × ι → ℝ) := fun j =>
    continuous_single (A := fun _ => ℝ) j
  refine CompactOperatorBundle.exists_thetaFamily (F := fun x y => F (torusConnection a x y))
    (hF.continuous_frame.comp (continuous_torusConnection ha)) (fun x y z z' => ?_) (fun x y => ?_)
    (surfaceDegrees g m B) (fun i j => ?_) fun i j hij => ?_
  · simp only [torusConnection_eq, apply_add_int hadd hint]
  · rw [hF.proj_frame, hF.proj_frame, outMap_torusConnection hadd x 0]
  · obtain ⟨s, q⟩ := i
    obtain ⟨s', q'⟩ := j
    rcases eq_or_ne s s' with rfl | hs
    · rw [show surfaceDegrees g m B (s, q) (s, q') =
        Sum.elim (fun _ : Fin g => -B) (fun _ : Fin m => -B.transpose) s q q' from
          Matrix.blockDiagonal_apply_eq _ _ _ _]
      cases s with
      | inl i => exact hhandle i q q'
      | inr k => exact hcircle k q q'
    · rw [show surfaceDegrees g m B (s, q) (s', q') = 0 from Matrix.blockDiagonal_apply_ne _ _ _ hs]
      have h := hF.hasFrameDegree_zero hG ha hadd hint (s, q) (x := fun _ => 0)
        (y := fun t => Pi.single (s', q') t) continuous_const (hsingle _) hzero (hone _)
        fun t r => by simp [hs]
      simpa only [add_zero] using h
  · exact hF.hasFrameDegree_zero hG ha hadd hint i (x := fun t => Pi.single j t) (y := fun _ => 0)
      (hsingle j) continuous_const (hone j) hzero fun _ _ => rfl

end ConnectionFrames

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

/-- **The theta functions of frames over the connections in a torus**, for a power of a twisting
with the monodromies `B`. -/
theorem exists_connectionTheta (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hH : ¬ FiniteDimensional ℂ H)
    (ν : CompactOperatorBundle.Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst)
    (hF : ConnectionFrames τ' F π) (ha : Continuous a) (hadd : ∀ y y', a (y + y') = a y * a y')
    (hint : ∀ z : ι → ℤ, a (fun i => (z i : ℝ)) = 1)
    (hB : ∀ i, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single i s)))
      fun i' => (B i i' : ℝ)) :
    ∃ θ : ((Fin g ⊕ Fin m) × ι → ℝ) → ((Fin g ⊕ Fin m) × ι → ℝ) → unitary (H →L[ℂ] H),
      (∀ v, Continuous fun q : ((Fin g ⊕ Fin m) × ι → ℝ) × ((Fin g ⊕ Fin m) × ι → ℝ) =>
        (θ q.1 q.2 : H →L[ℂ] H) v) ∧
      (∀ x y, F (torusConnection a x y) = τ'.act (F (torusConnection a 0 y)) (θ x y)) ∧
      (∀ y, θ 0 y = 1) ∧
      ∀ x y (z z' : (Fin g ⊕ Fin m) × ι → ℤ),
        (θ (x + fun i => (z i : ℝ)) (y + fun i => (z' i : ℝ)) : H →L[ℂ] H) =
          (Circle.exp (2 * Real.pi * ∑ i, ∑ j, x i * surfaceDegrees g m B i j * z' j) : ℂ) •
            (θ x y : H →L[ℂ] H) :=
  hF.exists_theta (simplyConnectedSpace_group hG.simplyConnectedSpace) ha hadd hint
    (hasFrameDegree_handle hG hH ν hF ha hadd hint hB)
    (hasFrameDegree_annulus hG ν hF ha hadd hint hB)

end KTheory.ConjugationTwisting
