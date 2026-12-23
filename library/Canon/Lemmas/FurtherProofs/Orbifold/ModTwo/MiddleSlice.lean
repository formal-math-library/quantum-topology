/-
Slices in the middle of cylinders, modulo two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Composite
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Matrices

/-!
# Slices in the middle of a cylinder

Let the cylinder over a slice `N` be a composite along a slice `K`.  Then the numbers of solutions
on the two parts are chain maps between the complexes of `N` and `K` modulo two, and one composite
of them is homotopic to the identity.  If the bundle has symmetries, then they keep the homotopy.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsComposite.exists_homotopy`
-/

open scoped Quaternion
open Matrix

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open ModTwoSlice

variable {N K : ModTwoSlice} {Γ : Type}
  {X : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => N)}
  {L : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => K)}
  {R : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim (fun _ : Unit => N) noSlice)}
  {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : N.datum.Symmetries Γ} {k : K.datum.Symmetries Γ}

/-- **A slice in the middle** of a bordism whose numbers of solutions are the unit matrix, up to a
boundary. -/
theorem IsComposite.exists_homotopy {left right b b'} (h : X.IsComposite L R left right b b')
    (hX : X.IsSymmetry U
      (Sum.rec (Sum.rec (fun _ => u) isEmptyElim) (Sum.rec isEmptyElim fun _ => u)))
    (hL : L.IsSymmetry (fun g x => U g (left x))
      (Sum.rec (Sum.rec (fun _ => u) isEmptyElim) (Sum.rec isEmptyElim fun _ => k)))
    (hR : R.IsSymmetry (fun g x => U g (right x))
      (Sum.rec (Sum.rec isEmptyElim fun _ => k) (Sum.rec (fun _ => u) isEmptyElim)))
    (hu : u.Detects) (hk : k.Detects)
    {c f : EndFunction (Sum.elim (fun _ : Unit => N) fun _ : Unit => N)}
    (hc : (X.reindex (Equiv.sumEmpty Unit Empty).symm (Equiv.emptySum Empty Unit).symm).IsKeptCount
      U c) (hf : ∀ g x, f (fun e => (lineSymmetries u e).perm g (x e)) = f x)
    (hcf : (c + fun x => (1 : Matrix N.Generator N.Generator (ZMod 2)) (x (.inl ()))
      (x (.inr ()))) = EndFunction.boundary (endSign Unit Unit) f) :
    ∃ (m : Matrix N.Generator K.Generator (ZMod 2)) (m' : Matrix K.Generator N.Generator (ZMod 2))
      (n : Matrix N.Generator N.Generator (ZMod 2)),
      N.differential * m + m * K.differential = 0 ∧ K.differential * m' + m' * N.differential = 0 ∧
      (∀ g s t, n (u.perm g s) (u.perm g t) = n s t) ∧
      m * m' + 1 = N.differential * n + n * N.differential := by
  obtain ⟨a, ha, ha0⟩ := hL.exists_isKeptCount (by
    rintro ((e | e) | (e | e)) <;> first | exact hu | exact hk | exact e.elim)
  obtain ⟨a', ha', ha0'⟩ := hR.exists_isKeptCount (by
    rintro ((e | e) | (e | e)) <;> first | exact hu | exact hk | exact e.elim)
  obtain ⟨d, hd, h1⟩ := hX.exists_boundary_eq (by
    rintro ((e | e) | (e | e)) <;> first | exact hu | exact e.elim)
      (h.isKeptCount hX.exists_isBundleMap ha ha') hc.of_reindex
  -- the generators at the ends
  let p (K : ModTwoSlice) (s : N.Generator) (t : K.Generator) :
      ∀ e, (Sum.elim (Sum.elim (fun _ : Unit => N) noSlice)
        (Sum.elim noSlice fun _ : Unit => K) e).Generator :=
    Sum.rec (Sum.rec (fun _ => s) isEmptyElim) (Sum.rec isEmptyElim fun _ => t)
  let p' (s : K.Generator) (t : N.Generator) : ∀ e, (Sum.elim (Sum.elim noSlice fun _ : Unit => K)
      (Sum.elim (fun _ : Unit => N) noSlice) e).Generator :=
    Sum.rec (Sum.rec isEmptyElim fun _ => s) (Sum.rec (fun _ => t) isEmptyElim)
  let q (s t : N.Generator) : ∀ e, (Sum.elim (fun _ : Unit => N) (fun _ : Unit => N) e).Generator :=
    Sum.rec (fun _ => s) fun _ => t
  have h2 (K : ModTwoSlice) := EndFunction.of_boundary (A := N) (A' := K)
    (ε := endSign (Unit ⊕ Empty) (Empty ⊕ Unit)) (i := .inl (.inl ())) (k := .inr (.inr ()))
    rfl rfl rfl rfl (by rintro ((e | e) | (e | e)) <;> first | exact e.elim | simp) (p := p K)
    (fun _ _ => .rfl) fun _ _ => .rfl
  have h3 := EndFunction.of_boundary (A := K) (A' := N)
    (ε := endSign (Empty ⊕ Unit) (Unit ⊕ Empty)) (i := .inl (.inr ())) (k := .inr (.inl ()))
    rfl rfl rfl rfl (by rintro ((e | e) | (e | e)) <;> first | exact e.elim | simp) (p := p')
    (fun _ _ => .rfl) (fun _ _ => .rfl) a'
  have h4 := EndFunction.of_boundary (A := N) (A' := N) (ε := endSign Unit Unit) (i := .inl ())
    (k := .inr ()) rfl rfl rfl rfl (by rintro (e | e) <;> simp) (p := q) (fun _ _ => .rfl)
    (fun _ _ => .rfl) f
  refine ⟨_, _, of (fun s t => d (p N s t)) + of fun s t => f (q s t), (h2 K a).symm.trans ?_,
    h3.symm.trans ?_, fun g s t => ?_, ?_⟩
  · rw [ha0]
    rfl
  · rw [ha0']
    rfl
  · refine congrArg₂ (· + ·) (Eq.trans (congrArg d ?_) (hd g (p N s t)))
      (Eq.trans (congrArg f ?_) (hf g (q s t))) <;> funext e
    · rcases e with ((e | e) | (e | e)) <;> first | exact e.elim | rfl
    · rcases e with e | e <;> rfl
  · have h5 (x y z : ZMod 2) : x + z = x + y + (y + z) := by
      revert x y z
      decide
    have h6 (D B B' : Matrix N.Generator N.Generator (ZMod 2)) :
        D * B + B * D + (D * B' + B' * D) = D * (B + B') + (B + B') * D := by
      rw [mul_add, add_mul]
      abel
    refine Eq.trans ?_ ((congrArg₂ (· + ·) (h2 N d) h4).trans (h6 _ _ _))
    ext s t
    refine (h5 _ (c (q s t)) _).trans (congrArg₂ (· + ·) (Eq.trans (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun m _ => congrArg₂ (· * ·) (congrArg a ?_) (congrArg a' ?_))
        (congrArg c ?_)) (congrFun h1 (p N s t))) (congrFun hcf (q s t))) <;> funext e
    · rcases e with ((e | e) | (e | e)) <;> first | exact e.elim | rfl
    · rcases e with ((e | e) | (e | e)) <;> first | exact e.elim | rfl
    · rcases e with e | e <;> rfl

end FurtherProofs.Orbifold.Bordism
