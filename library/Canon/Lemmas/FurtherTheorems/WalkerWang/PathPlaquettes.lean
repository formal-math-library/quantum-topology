/-
Strings just above the surface commute with the plaquette operators away from their ends.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.LoopPasses
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathTensor
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# Strings just above the surface and the plaquette operators

A path just above the surface and the curves of the two-cells are disjoint curves of one family.
Where a string along the path and the string of a plaquette operator pass the same vertex, they
exchange, so they commute unless the two-cell passes an end of the path.

## Main results

* `FurtherNotions.BoundaryStrings.SurfacePath.exists_isPass`: a string passes the vertices of its path.
* `FurtherNotions.BoundaryStrings.SurfacePath.commute_op_plaquetteOp`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherNotions.WalkerWang

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {Q : Type*} {K : PlaquetteCurves Γ Q}

/-- The tracks of strings on different curves are disjoint. -/
theorem ne_of_mem_track {q q' : Q} (h : q ≠ q') {A A' : Set (Γ.SidePoint K.mid K.corner)}
    (hA : ∀ x ∈ A, x ∈ K.loop q) (hA' : ∀ x ∈ A', x ∈ K.loop q') :
    ∀ p ∈ track A, ∀ p' ∈ track A', p.2 ≠ p'.2 := by
  have key : ∀ {q : Q} {A : Set (Γ.SidePoint K.mid K.corner)}, (∀ x ∈ A, x ∈ K.loop q) →
      ∀ p ∈ track A, ∃ n, K.next^[n] (K.start q) = p.2 ∨ K.next^[n] (K.start q) = K.chord p.2 := by
    rintro q A hA ⟨_ | _, x⟩ ⟨-, hx⟩
    · obtain ⟨n, hn⟩ := K.mem_loop_iff_iterate.1 (hA _ hx)
      dsimp only [cond_false] at hn ⊢
      obtain ⟨m, hm⟩ : ∃ m, K.next^[m + 1] (K.start q) = joinPoint x := by
        refine ⟨n + Function.minimalPeriod K.next (K.start q) - 1, ?_⟩
        have := K.minimalPeriod_next_pos (K.start q)
        rw [Nat.sub_add_cancel (by omega), Function.iterate_add_apply,
          Function.iterate_minimalPeriod, hn]
      refine ⟨m, Or.inr ?_⟩
      rw [Function.iterate_succ_apply', PlaquetteCurves.next] at hm
      rw [← joinPoint_joinPoint x, ← hm, joinPoint_joinPoint, K.chord_chord]
    · obtain ⟨n, hn⟩ := K.mem_loop_iff_iterate.1 (hA _ hx)
      exact ⟨n, Or.inl hn⟩
  intro p hp p' hp' he
  exact h ((K.cover p.2).unique (key hA p hp) (he ▸ key hA' p' hp'))

end FurtherTheorems.WalkerWang

open FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.SurfacePath

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P Q : Type*} {L : PlaquetteCurves Γ P}
  {Y : Type*} [TopologicalSpace Y] {S : LatticeIn L Y} {K : PlaquetteCurves Γ Q} {i : P → Q} {q : Q}
  (C : SurfacePath S K i q)

/-- The points of a path up to its last hexagon follow its curve. -/
theorem cons_inner_eq_iterate :
    C.start :: C.inner = List.iterate K.next C.start (C.inner.length + 1) := by
  have h := congrArg (List.take (C.inner.length + 1)) C.follows
  rwa [List.take_iterate, min_eq_left (Nat.le_succ _), List.take_succ_cons, List.take_left] at h

/-- A path ends on its curve. -/
theorem iterate_eq_stop : K.next^[C.inner.length + 1] C.start = C.stop := by
  have h := congrArg (fun l => l[C.inner.length + 1]?) C.follows
  rw [List.getElem?_iterate _ _ _ _ (Nat.lt_succ_self _)] at h
  simpa using h.symm

/-- The points of a path lie on its curve. -/
theorem mem_loop {x : Γ.SidePoint K.mid K.corner} (hx : x ∈ C.stop :: C.start :: C.inner) :
    x ∈ K.loop q := by
  rw [K.mem_loop_iff_iterate, ← C.start_eq]
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨_, C.iterate_eq_stop⟩
  · rw [C.cons_inner_eq_iterate, List.mem_iterate] at hx
    exact hx.imp fun n h => h.2.symm

/-- A path goes on with the next visit of its curve. -/
theorem nextEntry_mem {x : Γ.SidePoint K.mid K.corner} (hx : x ∈ C.start :: C.inner) :
    K.nextEntry x ∈ C.stop :: C.start :: C.inner := by
  rw [C.cons_inner_eq_iterate] at hx ⊢
  obtain ⟨n, hn, rfl⟩ := List.mem_iterate.1 hx
  have hs : K.next^[C.inner.length + 1 - n] (K.next^[n] C.start) = C.stop := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn.le, C.iterate_eq_stop]
  have hle : K.visitLength (K.next^[n] C.start) ≤ C.inner.length + 1 - n :=
    Nat.sInf_le ⟨by omega, hs ▸ C.ends_mid.2⟩
  rw [PlaquetteCurves.nextEntry]
  rcases hle.eq_or_lt with h | h
  · rw [h, hs]
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_iterate.2
      ⟨_, by omega, (Function.iterate_add_apply K.next _ n C.start).symm⟩)

/-- A path has a track. -/
theorem isTrack : IsTrack (track {x | x ∈ C.stop :: C.start :: C.inner}) := by
  refine isTrack_track fun x hx y hy h₁ h₂ h₃ => ?_
  have : Std.Symm fun x y : Γ.SidePoint K.mid K.corner =>
      x.2.1 = false → y.2.1 = false → Γ.edge x.1 ≠ Γ.edge y.1 :=
    ⟨fun _ _ h h₁ h₂ => (h h₂ h₁).symm⟩
  have key : ∀ x ∈ C.start :: C.inner, ∀ y ∈ C.start :: C.inner, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y :=
    fun x hx y hy h₁ h₂ h₃ => by_contra fun h => C.once.forall hx hy h h₁ h₂ h₃
  have hs : ∀ x ∈ C.start :: C.inner, x.2.1 = false → Γ.edge x.1 = Γ.edge C.stop.1 →
      x = C.stop := by
    intro x hx h₁ h₂
    rcases C.closed_or_open with hC | hC
    · rw [hC] at h₂ ⊢
      exact key x hx _ List.mem_cons_self h₁ C.ends_mid.1 h₂
    · exact absurd h₂ ((hC x hx).1 h₁)
  rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
  · rfl
  · exact (hs y hy h₂ h₃.symm).symm
  · exact hs x hx h₁ h₃
  · exact key x hx y hy h₁ h₂ h₃

section Operators

variable {M : Type u} [Fintype M] [DecidableEq M] [Fintype V] [Fintype E] [DecidableEq E]
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A string passes the vertices of its path. -/
theorem exists_isPass (s : M) (A : D → (Σ a b c, T.V a b c) → Prop) {v : V}
    (hv : v ∈ C.vertices) : ∃ x, IsPass b B (track {x | x ∈ C.stop :: C.start :: C.inner}) s v
      (C.tensor T B b s A v) x := by
  obtain ⟨n, hn, rfl⟩ := C.mem_vertices_iff.1 hv
  have hx := C.entryPoint_mem hn
  have hx0 := C.entryPoint_side n
  refine ⟨C.entryPoint n, ⟨hx0, List.mem_cons_of_mem _ hx⟩, ⟨K.exitPoint_side hx0, ?_⟩,
    C.exitPoint_dart_ne hn hn, rfl, ?_⟩
  · exact (congrArg (· ∈ C.stop :: C.start :: C.inner) (K.joinPoint_exitPoint hx0)).mpr
      (C.nextEntry_mem hx)
  · funext ℓ' ℓ g
    exact StringPath.tensor_vert_entryPoint hn s A ℓ' ℓ g

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A string is absent at the vertices off its path and its ends. -/
theorem tensor_eq_ite (s : M) (A : D → (Σ a b c, T.V a b c) → Prop) {v : V} (hv : v ∉ C.vertices)
    (hs : v ≠ C.source) (ht : v ≠ C.target) (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) :
    C.tensor T B b s A v ℓ' ℓ g = if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0 := by
  classical
  have h : ∀ d : {d // Γ.vert d = v}, ¬(d.1 = C.stop.1 ∨ d.1 = Γ.flip C.start.1) := by
    rintro ⟨d, rfl⟩ (rfl | rfl)
    exacts [ht C.target_eq.symm, hs C.source_eq.symm]
  rw [StringPath.tensor, if_neg hv]
  refine if_congr ?_ rfl rfl
  simp only [h, if_false]
  exact ⟨fun hh => ⟨Prod.ext (funext fun d => (hh.2 d).2) hh.1, fun d => (hh.2 d).1⟩,
    fun hh => ⟨congrArg Prod.snd hh.1, fun d => ⟨hh.2 d, by rw [hh.1]⟩⟩⟩

variable {C}
  (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
    Γ.edge x.1 = Γ.edge y.1 → x = y)
include once

/-- **A string just above the surface commutes with the plaquette operators** of the two-cells that
pass none of its ends. -/
theorem commute_op_plaquetteOp (s : M) {p : P} (hp : p ∉ C.sourceCells) (hp' : p ∉ C.targetCells) :
    Commute (C.op T B b s) (L.plaquetteOp T B b p) := by
  rw [C.mem_sourceCells] at hp
  rw [C.mem_targetCells] at hp'
  obtain ⟨f, ⟨hchord, hjoin, hstart⟩, -⟩ := C.isAbove
  refine commute_smul_right (Commute.sum_right _ _ _ fun t _ => commute_smul_right ?_ _) _
  obtain ⟨σ, hσ, hdet, hoff, hon⟩ :=
    exists_loopOp_eq_tensorNetwork hchord hjoin hstart once T B b p t
  rw [hσ, C.op_eq_tensorNetwork]
  refine commute_tensorNetwork (B := B) (s := s) (t := t) C.isTrack
    (isTrack_loop hchord hjoin hstart once p)
    (ne_of_mem_track (C.ne_curve p).symm (fun x hx => C.mem_loop hx) fun x hx => hx)
    (StringPath.determinesLabels_tensor s _) hdet fun v => ?_
  by_cases hvp : v ∈ L.plaquetteVertices p
  · by_cases hv : v ∈ C.vertices
    · obtain ⟨x, hx⟩ := C.exists_isPass T B b s (fun _ _ => True) hv
      obtain ⟨x', hx'⟩ := hon v hvp
      exact Or.inr (Or.inr ⟨x, x', hx, hx'⟩)
    · exact Or.inl (C.tensor_eq_ite T B b s _ hv (fun h => hp (h ▸ hvp)) fun h => hp' (h ▸ hvp))
  · exact Or.inr (Or.inl (hoff v hvp))

end Operators

end FurtherNotions.BoundaryStrings.SurfacePath
