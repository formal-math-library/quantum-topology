/-
Two strings fuse at a visit of a family of curves.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.VertexIdentities
import Canon.Lemmas.FurtherTheorems.WalkerWang.VisitExchange

/-!
# Two strings fuse at a visit

Two strings that pass a vertex in the same way are a sum over their channels of one string. This is
known for the visits of closed curves, and a visit of any family of curves is one of these.

## Main results

* `FurtherTheorems.WalkerWang.sum_visitMatrix_mul_eq_fuse`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures HigherFusion.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {Q : Type*} {K : PlaquetteCurves Γ Q}

/-- **Two strings on one visit**, the second `s` and the first `t`, are a sum over their channels of
one string. -/
theorem sum_visitMatrix_mul_eq_fuse (B : T.Braiding) (s t : M)
    {x : Γ.SidePoint K.mid K.corner} (hx : x.2.1 = false) (hz : (K.exitPoint x).1 ≠ x.1)
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', K.visitMatrix T B b s x (y'', j') (y', j) * K.visitMatrix T B b t x (y', k') (y, k) =
      ∑ i : Σ u, T.V t s u, ∑ l', ∑ l,
        star (bondGauge B s t (runsAlong Γ b false (K.exitPoint x).1) (K.exitPoint x).2.2.1
          (j', k') (i, l')) * bondGauge B s t (runsAlong Γ b true x.1) x.2.2.1 (j, k) (i, l) *
          K.visitMatrix T B b i.1 x (y'', l') (y, l) := by
  have hx' : ∀ _ : Unit, x.2.1 = false := fun _ => hx
  have hz' : ∀ _ : Unit, (K.exitPoint x).1 ≠ x.1 := fun _ => hz
  have : Fintype (ClosurePoint fun _ : Unit => x) := Fintype.ofFinite _
  have h := fusesAtVisits B (b := doubledBranching b ∅ K.trivalent)
    (doubled_isTrivalent K.trivalent) (closure b hx' hz' fun _ _ _ _ _ => rfl).numbered ()
    _ (PlaquetteSystem.start_mem_loop _ _) (PlaquetteSystem.start_mid _ _) s t y'' y j' j k' k
  simp only [visitMatrix_closure] at h
  have hs : ((closure b hx' hz' fun _ _ _ _ _ => rfl).numbered.start ()).1 = (x.1, false) := rfl
  have h₁ : entryAlong (doubled b ∅ K.trivalent) (doubledBranching b ∅ K.trivalent)
      (closure b hx' hz' fun _ _ _ _ _ => rfl).numbered
      ((closure b hx' hz' fun _ _ _ _ _ => rfl).numbered.start ()) = runsAlong Γ b true x.1 := by
    simp [entryAlong, runsAlong, hs, doubledBranching_front_iff]
  have h₂ : exitAlong (doubled b ∅ K.trivalent) (doubledBranching b ∅ K.trivalent)
      (closure b hx' hz' fun _ _ _ _ _ => rfl).numbered
      ((closure b hx' hz' fun _ _ _ _ _ => rfl).numbered.start ()) =
        runsAlong Γ b false (K.exitPoint x).1 := by
    simp [exitAlong, runsAlong, dart_exitPoint_start, doubledBranching_front_iff]
  have h₃ : ((closure b hx' hz' fun _ _ _ _ _ => rfl).numbered.exitPoint
      ((closure b hx' hz' fun _ _ _ _ _ => rfl).numbered.start ())).2.2.1 =
        (K.exitPoint x).2.2.1 := by
    obtain ⟨y, hy, he⟩ := exists_exitPoint_start (b := b) hx' hz' (fun _ _ _ _ _ => rfl) ()
    rw [he]
    exact congrArg (fun z => z.1.2.2.1) hy
  rw [h₁, h₂, h₃] at h
  exact h

end FurtherTheorems.WalkerWang
