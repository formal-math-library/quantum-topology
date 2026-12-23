import Canon.HigherFusion.GappedBoundary.BarShape

/-!
# Forgetting that a letter is a module letter

Sending an outer object of the walking monad with two modules to the middle one, and its module
letter to a letter of the monad, is a map of shapes. Along it a monad is a module over itself and
a module on one side extends by the regular module on the other.

## Main definitions

* `FurtherTheory.GappedBoundary.relabel`: the map of shapes given by a map of objects.
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherFusion

namespace FurtherTheory.GappedBoundary

/-- A cell with its objects changed by a monotone map that fixes each object or sends it to the
middle one. -/
def relabelCell {a b : ℕ} (f : Fin 3 → Fin 3) (hf : Monotone f) (h : ∀ o, f o = o ∨ f o = 1)
    (w : MonadModulesCell a b) : MonadModulesCell a b where
  obj i := f (w.obj i)
  obj_monotone := hf.comp w.obj_monotone
  len := w.len
  map := w.map
  len_add := w.len_add
  map_refl := w.map_refl
  map_trans := w.map_trans
  map_fst := w.map_fst
  map_snd := w.map_snd
  first_pos r i j hij hi hj := by
    have : w.obj i = 0 := by rcases h (w.obj i) with e | e <;> simp_all
    refine w.first_pos r i j hij this fun e => hj ?_
    exact (congrArg f (e.trans this.symm)).trans hi
  map_first r s hrs i j hij x hi hj := by
    have : w.obj i = 0 := by rcases h (w.obj i) with e | e <;> simp_all
    refine w.map_first r s hrs i j hij x this fun e => hj ?_
    exact (congrArg f (e.trans this.symm)).trans hi
  last_pos r i j hij hi hj := by
    have : w.obj j = 2 := by rcases h (w.obj j) with e | e <;> simp_all
    refine w.last_pos r i j hij (fun e => hi ?_) this
    exact (congrArg f (e.trans this.symm)).trans hj
  map_last r s hrs i j hij x hi hj := by
    have : w.obj j = 2 := by rcases h (w.obj j) with e | e <;> simp_all
    refine w.map_last r s hrs i j hij x (fun e => hi ?_) this
    exact (congrArg f (e.trans this.symm)).trans hj
  two_le r i j hij hi hj := by
    have hi' : w.obj i = 0 := by rcases h (w.obj i) with e | e <;> simp_all
    have hj' : w.obj j = 2 := by rcases h (w.obj j) with e | e <;> simp_all
    exact w.two_le r i j hij hi' hj'
  len_idle r i j hij hi e := by
    have hi' : f (w.obj i) = w.obj i := (h _).resolve_right hi
    have hj' : f (w.obj j) = w.obj j := (h _).resolve_right (e ▸ hi)
    exact w.len_idle r i j hij (hi' ▸ hi) (hi'.symm.trans (e.trans hj'))

variable {S S' T T' : Set (Fin 3)} (f : Fin 3 → Fin 3) (hf : Monotone f)
  (h : ∀ o, f o = o ∨ f o = 1)

/-- The map of shapes that changes the objects of every cell by `f`. -/
def relabel (hS : ∀ o ∈ S, f o ∈ T) : moduleSubShape S ⟶ moduleSubShape T :=
  Functor.whiskerRight
    ({ app := fun K => ↾fun (w : {v : MonadModulesCell (K.unop 0).len (K.unop 1).len //
          ∀ i, v.obj i ∈ S}) => (⟨relabelCell f hf h w.1, fun i => hS _ (w.2 i)⟩ :
            {v : MonadModulesCell (K.unop 0).len (K.unop 1).len // ∀ i, v.obj i ∈ T})
       naturality := fun _ _ _ => rfl } : moduleCells S ⟶ moduleCells T) discrete

/-- Relabelling restricts to smaller shapes. -/
theorem incl_relabel (hS : ∀ o ∈ S, f o ∈ T) (hsub : S' ⊆ S) :
    moduleSubShapeIncl hsub ≫ relabel f hf h hS = relabel f hf h fun o ho => hS o (hsub ho) :=
  rfl

/-- Relabelling followed by an inclusion. -/
theorem relabel_incl (hS : ∀ o ∈ S, f o ∈ T) (hsub : T ⊆ T') :
    relabel f hf h hS ≫ moduleSubShapeIncl hsub = relabel f hf h fun o ho => hsub (hS o ho) :=
  rfl

/-- Relabelling that fixes all objects of a shape is its inclusion. -/
theorem relabel_eq_incl (hsub : S ⊆ T) (hfix : ∀ o ∈ S, f o = o) :
    relabel f hf h (S := S) (T := T) (fun o ho => (hfix o ho).symm ▸ hsub ho) =
      moduleSubShapeIncl hsub := by
  ext K Δ w
  refine Subtype.ext (MonadModulesCell.ext_of_val (funext fun i => hfix _ (w.2 i)) rfl ?_)
  intro r s _ i j _ x y e
  obtain rfl : x = y := Fin.ext e
  rfl

/-- Relabellings that agree on the objects of a shape agree on it. -/
theorem relabel_congr {g : Fin 3 → Fin 3} (hg : Monotone g) (h' : ∀ o, g o = o ∨ g o = 1)
    (hS : ∀ o ∈ S, f o ∈ T) (hS' : ∀ o ∈ S, g o ∈ T) (e : ∀ o ∈ S, f o = g o) :
    relabel f hf h hS = relabel g hg h' hS' := by
  ext K Δ w
  refine Subtype.ext (MonadModulesCell.ext_of_val (funext fun i => e _ (w.2 i)) rfl ?_)
  intro r s _ i j _ x y h
  obtain rfl : x = y := Fin.ext h
  rfl

/-- The inclusion of a shape in itself is the identity. -/
theorem moduleSubShapeIncl_refl : moduleSubShapeIncl (le_refl S) = 𝟙 (moduleSubShape S) :=
  rfl

end FurtherTheory.GappedBoundary
