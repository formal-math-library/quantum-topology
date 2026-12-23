/-
Numbers of solutions modulo two on four-orbifolds with a static part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Diagonal
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.LowestNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OneGenerator
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.SignedTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidConnected
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticContinuation
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.SwitchedLowest

/-!
# Numbers of solutions on four-orbifolds with a static part

A four-orbifold with one incoming end contains a part of its slice for all times, and elsewhere flat
connections are rigid.  The outgoing slices have no vertices, or one critical connection.  Then a
small change of the equation makes the solutions regular, and there is an odd number of them with
the limits of a regular solution which does not depend on the time.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.exists_endFunction_of_hasStaticPart`
-/

open scoped Manifold
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open Bordism (endSign)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace ModTwoSlice

/-- The ends may have their slices given in another way. -/
private theorem exists_cycle_of_eq {κ : Type} [Fintype κ] {L : κ → ModTwoSlice}
    {D : κ → SliceDatum (𝓡 3)} (hD : (fun k => (L k).datum) = D) {ε : κ → ℝ} {W : F.Ends D ε}
    {Q : Perturbation F} {R : ℝ} {ν : ℕ}
    {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {P : Family F Unit}
    (h𝒟 : W.IsContinuationClass 𝒟 R) (hM : HasIndexStep ν I M)
    (hν : 1 < ν) (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsIn W Q 𝒟) {e : ℝ} {x : ∀ k, (D k).CriticalClass}
    (h : W.HasLowestAt (P.problem fun _ _ => ()) e x) :
    ∃ f : EndFunction L, EndFunction.boundary ε f = 0 ∧ ∃ y, (∀ k, HEq (y k) (x k)) ∧ f y = 1 := by
  subst hD
  exact (exists_cycle_of_hasLowestAt h𝒟 hM hν hW hP h).imp fun f hf =>
    ⟨hf.1, x, fun _ => .rfl, hf.2⟩

variable {κ : Type} [Fintype κ] {A : ModTwoSlice} {N : κ → SliceDatum (𝓡 3)}
  [∀ k, ConnectedSpace (N k).Slice]
  {W : F.Ends (Sum.elim (fun _ : Unit => A.datum) N) (endSign Unit κ)} {P : Perturbation F}
  {j : OpenPartialHomeomorph (ℝ × A.datum.Slice) M} {O K : Set A.datum.Slice} {e : Bool → Unit ⊕ κ}
  {i : ∀ b, A.datum.Slice → (Sum.elim (fun _ : Unit => A.datum) N (e b)).Slice}

/-- **A cycle of numbers** which is not zero at the limits of a regular solution without energy.
The squares of the differentials are zero at the outgoing ends. -/
theorem exists_endFunction_of_hasStaticPart (h : W.HasStaticPart P.toFun A.datum j O K e i)
    {μ : Type*} {Z : μ → Set M} (hZ : W.HasRigidParts j K (e true) Z)
    (hP : (P.family Unit).IsCylindrical W)
    (hNs : ∀ k, (N k).term.IsSmoothTerm) (hNr : ∀ k, (N k).term.IsRegular)
    (hN : ∀ k, IsLocallyDouble (𝓡 3) (N k).Slice ∨ Subsingleton (N k).CriticalClass)
    (hM : HasIndexStep 2 I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {B : M → FormSpace} (hB : F.theory.IsField B) (hBs : F.IsSolution P.toFun B)
    (hB0 : ∀ z, ∀ l : Fin 3, F.curvature B 0 l.succ z = 0) (hr : P.problem.IsRegular ((), B))
    {x : ∀ k, (Sum.elim (fun _ : Unit => A.datum) N k).CriticalClass} (hx : B ∈ W.withLimits x) :
    ∃ (L : κ → ModTwoSlice) (f : EndFunction (Sum.elim (fun _ : Unit => A) L)),
      EndFunction.boundary (endSign Unit κ) f = 0 ∧
        (∀ k, (L k).differential * (L k).differential = 0) ∧
          ∃ y, y (.inl ()) = x (.inl ()) ∧ f y ≠ 0 := by
  have (k : Unit ⊕ κ) : ConnectedSpace (Sum.elim (fun _ : Unit => A.datum) N k).Slice := by
    rcases k with k | k
    exacts [A.connectedSpace, ‹∀ k, ConnectedSpace (N k).Slice› k]
  have hr' (k) : (Sum.elim (fun _ : Unit => A.datum) N k).term.IsRegular := by
    rcases k with k | k
    exacts [A.isRegular, hNr k]
  have h0 := h.hasLowestAt hZ hr' (fun k => hP.isAdapted.imp fun _ h => h k) hB hBs hB0 hr hx
  -- the perturbations of the outgoing ends
  choose V hVs hVf hVc hVi hV hV2 using fun k => SliceDatum.exists_isRegularModTwo_add
    ((N k).frame.isSlight_compl_regular (by simp)) (hNs k) (hNr k) abs_one
  let S (k) : SliceTerm (Sum.elim (fun _ : Unit => A.datum) N k).bundle :=
    Sum.rec (motive := fun k => SliceTerm (Sum.elim (fun _ : Unit => A.datum) N k).bundle)
      (fun _ => A.datum.term) (fun k => (N k).term + V k) k
  let L (k) : ModTwoSlice := (hV k).slice
  have hL (k) : (L k).differential * (L k).differential = 0 := by
    rcases hN k with h1 | h1
    · exact (L k).differential_mul_self_of_isLocallyDouble h1 (hV2 k)
    · have : Subsingleton (L k).Generator := by
        refine ⟨fun a b => ?_⟩
        induction a using Quotient.inductionOn with | _ a
        induction b using Quotient.inductionOn with | _ b
        have h2 : (N k).bundle.IsGaugeEquivalent a.1 b.1 := Quotient.exact
          (h1.elim (⟦⟨a.1, (hVi k _).1 a.2⟩⟧ : (N k).CriticalClass) ⟦⟨b.1, (hVi k _).1 b.2⟩⟧)
        exact Quotient.sound h2
      rw [differential_eq_zero, mul_zero]
  have hS (k) : (S k).AgreesAtCritical (Sum.elim (fun _ : Unit => A.datum) N k).term := by
    rcases k with k | k
    · exact .refl A.datum.term
    · exact ⟨hVi k _, fun ha => (congrArg (_ + ·) (hVc k _ ha).1).trans (add_zero _),
        fun ha hb => (congrArg (_ + ·) ((hVc k _ ha).2.2 _ hb)).trans (add_zero _)⟩
  have hD : (fun k => (Sum.elim (fun _ : Unit => A) L k).datum) =
      fun k => ({ Sum.elim (fun _ : Unit => A.datum) N k with term := S k } : SliceDatum (𝓡 3)) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  -- the equation has unique continuation
  have h1 : ((1 : T.Stretch), P.toFun) ∈ W.continuationData 1 := by
    have h2 (p) (hp : p ∈ univ ×ˢ K) : p ∈ j.source := h.mem_source (h.subset hp.2)
    exact h.mem_continuationData (fun z hz => hZ.exists_mem_connectedComponentIn h2
      (fun U hU => hW U (isClopenOnStrata hU)) (fun m => h.isFlatOver hBs hB0
        (hZ.iUnion_eq ▸ subset_iUnion Z m)) hz) ⟨0, le_rfl, one_pos, fun _ _ => rfl⟩
  have h2 : (P.family Unit).IsIn W P (W.continuationData 1) :=
    { hP with
      fixedTerm_eq := rfl
      eventually_eq_one := fun _ _ _ => .of_forall fun _ => rfl
      mem := fun _ => (P.family_term ()).symm ▸ h1 }
  -- the limits
  have hx' : ∀ k, ∃ y, (hS k).criticalClass y = x k := fun k => by
    induction x k using Quotient.inductionOn with | _ b
    exact ⟨⟦⟨b.1, (hS k).isCritical_iff.2 b.2⟩⟧, rfl⟩
  choose x' hx' using hx'
  obtain ⟨Q, hQ, h3⟩ := QuaternionBundle.Ends.HasLowestAt.exists_withTerm hS (x := x')
    (by rwa [funext hx']) h2 (fun B R hB hR hs => h.energy_nonneg hB hR hs) hr'
    (Sum.rec (fun _ => A.isRegular) fun k => (hV k).isRegular) (by
      rintro (k | k) a ha
      · exact le_rfl
      · show 1 * ((N k).term.function a + (V k).function a) ≤ 1 * (N k).term.function a
        linarith [hVf k a ha])
  obtain ⟨f, hf, y, hy, hfy⟩ := exists_cycle_of_eq hD
    QuaternionBundle.Ends.isContinuationClass_continuationData hM (by norm_num) hW hQ h3
  refine ⟨L, f, hf, hL, y, ?_, hfy.trans_ne one_ne_zero⟩
  have h4 (z : A.datum.CriticalClass) : (hS (.inl ())).criticalClass z = z :=
    Quotient.inductionOn z fun _ => rfl
  exact (eq_of_heq (hy (.inl ()))).trans ((h4 _).symm.trans (hx' (.inl ())))

end ModTwoSlice

end FurtherProofs.Orbifold
