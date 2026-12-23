/-
Strings in the bulk and on the surface, drawn with a numbered family of curves.
-/
import Canon.Lemmas.AdditionalLemmas.WalkerWang.FiniteFamily
import Canon.FurtherTheorems.WalkerWang
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# Strings drawn with a numbered family of curves

A string in the bulk or just above the surface stays one if the curves with whose help it is drawn
are numbered. Its ends and its operators stay the same.

## Main results

* `FurtherTheorems.WalkerWang.BulkPath.exists_fin`
* `FurtherNotions.BoundaryStrings.SurfacePath.exists_fin`
-/

open LatticeConjectures FurtherTheorems.WalkerWang FurtherNotions.BoundaryStrings

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P Q : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The curves of a family can be numbered. -/
theorem LatticeConjectures.PlaquetteCurves.exists_equiv_fin (K : PlaquetteCurves Γ Q)
    (L : PlaquetteCurves Γ P) (i : P → Q) : ∃ (n : ℕ) (e : Q ≃ Fin n), ∀ f, IsSubsystem i L K f →
      IsSubsystem (e ∘ i) L (K.reindex e.symm) f := by
  have : Finite Q := Finite.of_injective K.start fun p q h =>
    (K.cover (K.start p)).unique ⟨0, .inl rfl⟩ ⟨0, .inl h.symm⟩
  exact ⟨_, Finite.equivFin Q, fun f h => ⟨h.1, h.2.1, fun p =>
    (h.2.2 p).trans (congrArg K.start ((Finite.equivFin Q).symm_apply_apply (i p)).symm)⟩⟩

/-- A string in the bulk is one that is drawn with a numbered family of curves. -/
theorem FurtherTheorems.WalkerWang.BulkPath.exists_fin (C : BulkPath L K i) :
    ∃ (n : ℕ) (K' : PlaquetteCurves Γ (Fin n)) (i' : P → Fin n) (C' : BulkPath L K' i'),
      C'.source = C.source ∧ C'.target = C.target ∧ (C'.stop = C'.start ↔ C.stop = C.start) ∧
      ∀ {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}} {s : M},
        C'.op T B b s = C.op T B b s := by
  obtain ⟨n, e, he⟩ := K.exists_equiv_fin L i
  have hL (p : P) : (K.reindex e.symm).loop (e (i p)) = K.loop (i p) :=
    congrArg K.loop (e.symm_apply_apply (i p))
  exact ⟨n, K.reindex e.symm, e ∘ i, { C with
    isSubsystem := C.isSubsystem.imp he
    isGuided := fun x hx p => by
      simp only [Function.comp, hL]
      exact C.isGuided x hx p
    mem_threaded := fun p => by
      simp only [Function.comp, hL]
      exact C.mem_threaded p }, rfl, rfl, Iff.rfl, rfl⟩

/-- A string just above the surface is one that is drawn with a numbered family of curves. -/
theorem FurtherNotions.BoundaryStrings.SurfacePath.exists_fin {X : Type*} [TopologicalSpace X]
    {S : LatticeIn L X} {q : Q} (C : SurfacePath S K i q) :
    ∃ (n : ℕ) (K' : PlaquetteCurves Γ (Fin n)) (i' : P → Fin n) (q' : Fin n)
      (C' : SurfacePath S K' i' q'),
      C'.source = C.source ∧ C'.target = C.target ∧ (C'.stop = C'.start ↔ C.stop = C.start) ∧
      ∀ {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}} {s : M},
        C'.op T B b s = C.op T B b s := by
  obtain ⟨n, e, he⟩ := K.exists_equiv_fin L i
  exact ⟨n, K.reindex e.symm, e ∘ i, e q, { C with
    ne_curve := fun p => e.injective.ne (C.ne_curve p)
    start_eq := C.start_eq.trans (congrArg K.start (e.symm_apply_apply q).symm)
    isAbove := C.isAbove.imp fun f h => ⟨he f h.1, h.2⟩ }, rfl, rfl, Iff.rfl, rfl⟩
