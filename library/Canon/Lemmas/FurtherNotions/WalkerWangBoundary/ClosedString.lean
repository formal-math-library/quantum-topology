/-
Closed strings on the surface.
-/
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SmoothBoundary
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SurfaceString
import Canon.Lemmas.FusionTheory.WalkerWang.LoopTensor
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.RegularSystems
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.EssentialLoop
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.Subsystem
import Mathlib.Data.List.TakeWhile

/-!
# Closed strings on the surface

A surface string that ends where it starts runs once round its curve, and its operator is that of
the closed curve in the plaquette operators: the first junction carries the label of the string and
the labels of its edge, as the first and the last step show. A closed curve on a boundary torus does
not separate it exactly when the manifold closes up with a disc on the curve and a ball; then its
strings move one ground state to an orthonormal basis of the ground space.

## Main results

* `FurtherNotions.WalkerWang.SurfaceString.op_eq_loopOp`
* `FurtherNotions.WalkerWang.SurfaceString.op_mul_op`: closed strings multiply by the fusion rules.
* `FurtherNotions.WalkerWang.SurfaceString.star_op`: their adjoints carry the dual labels.
* `FurtherNotions.WalkerWang.SurfaceString.isNonseparating_iff_isCellulation`
* `FurtherNotions.WalkerWang.SurfaceString.exists_orthonormalBasis_op`
-/

set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.RegularModel

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (T : FusionTheory M) (B : T.Braiding)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*}

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Between states of two configurations the first junction of a closed string may be any one. -/
theorem sum_transferMatrix (S : Γ.PlaquetteSystem P) (p : P) (s : M)
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {X' X : plaquetteVertices Γ S p → Σ a b c, T.V a b c}
    (h : ∀ (w : plaquetteVertices Γ S p) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
      T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w)) :
    (∑ ψ : Σ a b c, T.V a b c, T.transferMatrix B Γ b S p s (X', ψ) (X, ψ)) =
      let e := Γ.edge (S.start p).1
      let old := T.dartLabel Γ c (b.1 e)
      let new := T.dartLabel Γ c' (b.1 e)
      let out : Bool := decide (b.1 e = (S.start p).1)
      ∑ ψ : T.V s (bif out then new else old) (bif out then old else new),
        T.transferMatrix B Γ b S p s (X', ⟨s, _, _, ψ⟩) (X, ⟨s, _, _, ψ⟩) := by
  have hΓ := S.trivalent
  obtain ⟨n, hn⟩ : ∃ n, S.visitCount p = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (S.visitCount_pos p)).symm⟩
  refine Eq.trans ?_ (sum_transferMatrix_diag hΓ hn rfl rfl rfl X' X
    ((forall_isStateAt_iff hΓ hn c' X').1 (fun u r h1 h2 => (h u r h1 h2).1) 0)
    ((forall_isStateAt_iff hΓ hn c X).1 (fun u r h1 h2 => (h u r h1 h2).2) 0)).symm
  exact (congrArg (fun A => ∑ j, A (X', j) (X, j))
    (transferMatrix_eq_prod_visitMatrix (B := B) (b := b) p s hn)).trans
      (sum_prod_liftAt_diag _ (bijective_vert_entryPoint hΓ hn) _ X' X)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A closed surface string runs once round its curve. -/
theorem SurfaceString.points_eq_loop {L : PlaquetteCurves Γ P}
    (C : SurfaceString L) (hC : C.stop = C.curves.start none) :
    C.points = C.curves.loop none := by
  have hn := C.curves.nodup_loop none
  obtain ⟨l, hl⟩ : ∃ l, C.curves.loop none = C.curves.start none :: l := by
    have h := C.stop_mem
    rw [PlaquetteCurves.loop] at h ⊢
    generalize Function.minimalPeriod C.curves.next (C.curves.start none) = n at h
    rcases n with _ | n
    · exact absurd h List.not_mem_nil
    · exact ⟨_, rfl⟩
  rw [points, hC]
  rw [hl] at hn ⊢
  rw [List.tail_cons, List.takeWhile_eq_self_iff.2]
  intro x hx
  simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  rintro rfl
  exact (List.nodup_cons.1 hn).1 hx

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The curves of a surface string run along each edge at most once. -/
theorem SurfaceString.exists_ofSystem_eq {L : PlaquetteCurves Γ P} (C : SurfaceString L) :
    ∃ S : Γ.PlaquetteSystem (Option P), ofSystem S = C.curves :=
  ⟨{ C.curves with
    once := fun p m n h₁ h₂ h₃ => C.once p _ (C.curves.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
      (C.curves.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩

/-- **A closed surface string is the string of its curve in the plaquette operators.** -/
theorem SurfaceString.op_eq_loopOp {L : PlaquetteCurves Γ P} (C : SurfaceString L)
    (hC : C.stop = C.curves.start none) (s : M) :
    C.op T B b s = C.curves.loopOp T B b none s := by
  have hp := C.points_eq_loop hC
  have hmem : ∀ e, (∀ x ∈ C.curves.start none :: C.points, x.2.1 = false → Γ.edge x.1 ≠ e) ↔
      ∀ x ∈ C.curves.loop none, x.2.1 = false → Γ.edge x.1 ≠ e := fun e => by
    rw [hp, List.forall_mem_cons, and_iff_right_iff_imp]
    exact fun h => h _ (hC ▸ C.stop_mem)
  have hv : C.vertices = C.curves.plaquetteVertices none := by
    rw [vertices, hp]
    rfl
  have hS := C.exists_ofSystem_eq
  unfold op stepMatrix
  simp only [hC, forall_const, hmem]
  rw [hp, hv]
  generalize C.curves = K at hS ⊢
  obtain ⟨S, rfl⟩ := hS
  rw [loopOp_ofSystem, walkerWangLoopOp]
  refine congrArg _ (Matrix.ext fun c' c => ?_)
  simp only [Matrix.of_apply]
  refine if_congr Iff.rfl ?_ rfl
  refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => ?_
  by_cases h : ∀ (w : plaquetteVertices Γ S none) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
      T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w)
  · refine (if_pos h).trans ?_
    simp only [if_pos h]
    refine Eq.trans ?_ (sum_transferMatrix T B b S none s h)
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [FusionTheory.transferMatrix]
    have hl : (((ofSystem S).loop none).flatMap fun x =>
        (ofSystem S).chordSteps b x ((ofSystem S).chord x)) =
        ((S.loop none).flatMap fun x =>
          FusionTheory.chordSteps Γ b S x (S.chord x)).map Sum.inl := by
      rw [List.map_flatMap]
      exact List.flatMap_congr fun x hx => chordSteps_ofSystem S b none hx
    rw [hl, List.map_map]
    refine congrArg (fun l : List (Matrix _ _ ℂ) => l.reverse.prod (X', ψ) (X, ψ))
      (List.map_congr_left fun σ _ => ?_)
    obtain d | ⟨d, top, back⟩ := σ <;> rfl
  · exact (if_neg h).trans (Finset.sum_eq_zero fun ψ _ => if_neg h).symm

/-- **Fusion of closed strings.** Strings along one closed path multiply by the fusion rules. -/
theorem SurfaceString.op_mul_op {L : PlaquetteCurves Γ P} (C : SurfaceString L)
    (hC : C.stop = C.curves.start none) (s t : M) :
    C.op T B b s * C.op T B b t = ∑ u, (Fintype.card (T.V s t u) : ℂ) • C.op T B b u := by
  simp only [C.op_eq_loopOp T B b hC]
  obtain ⟨S, hS⟩ := C.exists_ofSystem_eq
  rw [← hS]
  exact loopOp_mul_loopOp B S b none s t

/-- The adjoint of a closed string is the string with the dual label. -/
theorem SurfaceString.star_op {L : PlaquetteCurves Γ P} (C : SurfaceString L)
    (hC : C.stop = C.curves.start none) (s : M) :
    star (C.op T B b s) = C.op T B b (T.dual s) := by
  simp only [C.op_eq_loopOp T B b hC]
  obtain ⟨S, hS⟩ := C.exists_ofSystem_eq
  rw [← hS]
  exact star_loopOp B S b none s

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A leg with a passage of a two-cell has one when the curve of the string is added. -/
theorem SurfaceString.hasPassage {L : PlaquetteCurves Γ P} (C : SurfaceString L) {d : D}
    (h : L.HasPassage d) : C.curves.HasPassage d := by
  obtain ⟨f, hchord, hjoin, -⟩ := C.isSubsystem
  obtain ⟨x, n, h₀, h₁, h₂, h₃, h₄⟩ := h
  have hit : ∀ k, C.curves.chord (C.curves.next^[k] (mapPoint f x)) =
      mapPoint f (L.chord (L.next^[k] x)) := fun k =>
    (congrArg _ ((semiconj_mapPoint hchord hjoin).iterate_right k x).symm).trans (hchord _).symm
  exact ⟨mapPoint f x, n, h₀, h₁, fun k hk => by rw [hit]; exact h₂ k hk, by rw [hit]; exact h₃,
    by rw [hit]; exact h₄⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **A closed curve on a boundary torus does not separate it exactly when the manifold closes up**
with a disc on this curve and a ball. -/
theorem SurfaceString.isNonseparating_iff_isCellulation [Finite P] {L : PlaquetteCurves Γ P}
    (hL : IsBoundedCellulation L 1) (C : SurfaceString L) :
    C.IsNonseparating ↔ C.stop = C.curves.start none ∧ C.curves.IsCellulation := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun d => C.hasPassage (hL.1 d), ?_⟩, fun h => ?_⟩
  · rw [Finite.card_option, h, ← add_assoc, hL.2]
  · have h' := h.2
    rw [Finite.card_option, ← add_assoc, hL.2] at h'
    exact (Nat.add_left_cancel h').symm

/-- **The strings on an essential curve of a solid torus** move one ground state to an orthonormal
basis of the ground space. -/
theorem SurfaceString.exists_orthonormalBasis_op [Fintype P] (hB : B.IsNondegenerate)
    {L : PlaquetteCurves Γ P} (hL : IsBoundedCellulation L 1) (C : SurfaceString L)
    (hC : C.IsNonseparating) :
    ∃ e : OrthonormalBasis M ℂ (L.groundSpace T B b), ∀ s, C.op T B b s (e T.one) = e s := by
  obtain ⟨hstop, hK⟩ := (C.isNonseparating_iff_isCellulation hL).1 hC
  obtain ⟨f, hchord, hjoin, hstart⟩ := C.isSubsystem
  simp only [C.op_eq_loopOp T B b hstop]
  exact exists_orthonormalBasis_loopOp B b hB hL.2 hK.2 C.exists_ofSystem_eq
    fun p => plaquetteOp_subsystem hchord hjoin hstart T B b p

end FurtherNotions.WalkerWang
