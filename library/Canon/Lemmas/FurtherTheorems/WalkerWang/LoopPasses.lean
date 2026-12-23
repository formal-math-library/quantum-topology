/-
The strings of the two-cells as networks in a larger family of curves.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.RegularSystems
import Canon.Lemmas.FurtherTheorems.WalkerWang.TrackExchange
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.Subsystem

/-!
# The strings of two-cells in a larger family of curves

The plaquette operators lay strings along the curves of the two-cells. In a family of disjoint
curves that contains these, each such string is a network of tensors at the vertices that it passes.

## Main results

* `FurtherTheorems.WalkerWang.visitMatrix_mapPoint`: a string does the same on a visit.
* `FurtherTheorems.WalkerWang.isPass_loopTensor`: the string along the curve of a two-cell passes its
  vertices.
* `FurtherTheorems.WalkerWang.exists_loopOp_eq_tensorNetwork`: the string along the curve of a two-cell
  as a network.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.RegularModel
  FurtherNotions.WalkerWang

universe u

section Subsystem

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P Q : Type*} {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q}
  {f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)}
  (hchord : ∀ x, mapPoint f (L.chord x) = K.chord (mapPoint f x))
  (hjoin : ∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x))
include hchord hjoin

/-- The visits are as long as in the smaller family. -/
theorem visitLength_mapPoint (x : Γ.SidePoint L.mid L.corner) :
    K.visitLength (mapPoint f x) = L.visitLength x := by
  have h := semiconj_mapPoint hchord hjoin
  unfold PlaquetteCurves.visitLength
  refine congrArg sInf (Set.ext fun r => ?_)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← (h.iterate_right r).eq]
  rfl

/-- The visits go out at the same points. -/
theorem exitPoint_mapPoint (x : Γ.SidePoint L.mid L.corner) :
    K.exitPoint (mapPoint f x) = mapPoint f (L.exitPoint x) := by
  have h := semiconj_mapPoint hchord hjoin
  rw [PlaquetteCurves.exitPoint, PlaquetteCurves.exitPoint, visitLength_mapPoint hchord hjoin,
    hchord, (h.iterate_right _).eq]

/-- A string does the same on a visit. -/
theorem visitMatrix_mapPoint {M : Type u} [Fintype M] [DecidableEq M] [DecidableEq V]
    (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) (s : M)
    (x : Γ.SidePoint L.mid L.corner) :
    K.visitMatrix T B b s (mapPoint f x) = L.visitMatrix T B b s x := by
  have h := semiconj_mapPoint hchord hjoin
  have hs : K.visitSteps b (mapPoint f x) = L.visitSteps b x := by
    rw [PlaquetteCurves.visitSteps, PlaquetteCurves.visitSteps, PlaquetteCurves.visitPoints,
      PlaquetteCurves.visitPoints, visitLength_mapPoint hchord hjoin]
    have hi : ∀ n x, List.iterate K.next (mapPoint f x) n =
        (List.iterate L.next x n).map (mapPoint f) := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun x => congrArg (_ :: ·) (by rw [← h.eq, ih])
    rw [hi, List.flatMap_map]
    exact List.flatMap_congr fun x _ => chordSteps_mapPoint hchord b x
  rw [PlaquetteCurves.visitMatrix, PlaquetteCurves.visitMatrix, hs]

end Subsystem

section Regular

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (S : Γ.PlaquetteSystem P)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

omit [DecidableEq V] in
/-- A visit of a curve that runs along no edge twice has no turns. -/
theorem visitMatrix_ofSystem (s : M) {p : P} {x : Γ.SidePoint S.mid S.corner} (hx : x ∈ S.loop p) :
    (ofSystem S).visitMatrix T B b s x = T.visitMatrix B Γ b S s x := by
  have hs : (ofSystem S).visitSteps b x = (FusionTheory.visitSteps Γ b S x).map Sum.inl := by
    rw [FusionTheory.visitSteps, List.map_flatMap]
    refine List.flatMap_congr fun y hy => ?_
    obtain ⟨n, -, rfl⟩ := List.mem_iterate.1 hy
    exact chordSteps_ofSystem S b p ((ofSystem S).iterate_next_mem_loop hx n)
  refine (congrArg (fun l => ((l.map (PlaquetteCurves.localStep (Γ := Γ) T B b s)).reverse).prod)
    hs).trans ?_
  rw [FusionTheory.visitMatrix, List.map_map]
  refine congrArg List.prod (congrArg List.reverse (List.map_congr_left fun σ _ => ?_))
  obtain d | ⟨d, top, back⟩ := σ <;> rfl

variable {S T B b} {Q : Type*} {K : PlaquetteCurves Γ Q}
  {f : ∀ d c top, Fin (Γ.sidePoints (ofSystem S).mid (ofSystem S).corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)} {i : P → Q}

/-- The string along the curve of a two-cell passes the vertices of the curve, as a string in the
larger family. -/
theorem isPass_loopTensor [Fintype V]
    (hchord : ∀ x, mapPoint f ((ofSystem S).chord x) = K.chord (mapPoint f x))
    (hjoin : ∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x))
    (hstart : ∀ p, mapPoint f ((ofSystem S).start p) = K.start (i p)) (s : M) {p : P}
    {x : Γ.SidePoint (ofSystem S).mid (ofSystem S).corner} (hx : x ∈ (ofSystem S).loop p)
    (hx0 : x.2.1 = false) : IsPass b B (track {x | x ∈ K.loop (i p)}) s (Γ.vert x.1)
      (T.loopTensor B Γ b S p s _) (mapPoint f x) := by
  have hx' : mapPoint f x ∈ K.loop (i p) := by
    rw [loop_subsystem hchord hjoin hstart]
    exact List.mem_map_of_mem hx
  have he := exitPoint_mapPoint hchord hjoin x
  refine ⟨⟨hx0, hx'⟩, ⟨K.exitPoint_side hx0, ?_⟩, ?_, rfl, ?_⟩
  · have h := K.joinPoint_exitPoint (x := mapPoint f x) hx0
    exact (congrArg (· ∈ K.loop (i p)) h).mpr (K.iterate_next_mem_loop hx' _)
  · rw [he]
    exact (S.dart_ne_exitPoint_dart hx hx hx0 hx0).symm
  · funext ℓ' ℓ g
    rw [he, visitMatrix_mapPoint hchord hjoin, visitMatrix_ofSystem S T B b s hx]
    exact loopTensor_eq_visitTensor S.trivalent hx hx0 s ℓ' ℓ g

end Regular

section Pass

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P Q : Type*} {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q}
  {f : ∀ d c top, Fin (Γ.sidePoints L.mid L.corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)} {i : P → Q}
  (hchord : ∀ x, mapPoint f (L.chord x) = K.chord (mapPoint f x))
  (hjoin : ∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x))
  (hstart : ∀ p, mapPoint f (L.start p) = K.start (i p))
  (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
    Γ.edge x.1 = Γ.edge y.1 → x = y)
include hchord hjoin hstart once

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The curve of a two-cell has a track in the larger family. -/
theorem isTrack_loop (p : P) : IsTrack (track {x | x ∈ K.loop (i p)}) := by
  refine isTrack_track ?_
  simp only [Set.mem_ofPred_eq, loop_subsystem hchord hjoin hstart, List.forall_mem_map]
  exact fun x hx y hy h₁ h₂ h₃ => congrArg _ (once p x hx y hy h₁ h₂ h₃)

/-- **The string along the curve of a two-cell** is a network in which it passes the vertices of the
curve, as a string in the larger family. -/
theorem exists_loopOp_eq_tensorNetwork (T : FusionTheory M) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir}) (p : P) (s : M) :
    ∃ τ : ∀ v, T.LocalConfig Γ v → T.LocalConfig Γ v →
        ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ,
      L.loopOp T B b p s = tensorNetwork Γ b τ ∧ DeterminesLabels Γ b τ ∧
        (∀ v, v ∉ L.plaquetteVertices p → ∀ ℓ' ℓ g,
          τ v ℓ' ℓ g = if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0) ∧
        ∀ v ∈ L.plaquetteVertices p,
          ∃ x, IsPass b B (track {x | x ∈ K.loop (i p)}) s v (τ v) x := by
  obtain ⟨S, rfl⟩ : ∃ S : Γ.PlaquetteSystem P, ofSystem S = L := ⟨{ L with
    once := fun p m n h₁ h₂ h₃ => once p _ (L.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
      (L.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩
  refine ⟨T.loopTensor B Γ b S p s, (loopOp_ofSystem S T B b p s).trans
      (walkerWangLoopOp_eq_tensorNetwork S.trivalent p s),
    determinesLabels_loopTensor S.trivalent p s, fun v hv ℓ' ℓ g => if_neg hv, fun v hv => ?_⟩
  obtain ⟨n, -, rfl⟩ := (ofSystem S).mem_plaquetteVertices_iff_exists_entryPoint.1 hv
  exact ⟨_, isPass_loopTensor hchord hjoin hstart s ((ofSystem S).entryPoint_mem_loop p n)
    ((ofSystem S).entryPoint_side p n)⟩

end Pass

end FurtherTheorems.WalkerWang
