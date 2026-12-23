/-
Numbers of solutions modulo two when a slice is filled.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Composite
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Isomorphism
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Matrices

/-!
# Filled slices

A bordism from `A` to `A` has a further end `K`.  When this end is filled it becomes a cylinder.
So the identity is homotopic to a combination of the matrices of numbers of solutions, one for each
generator of `K`.

## Main results

* `FurtherProofs.Orbifold.Bordism.exists_isHomotopic_outgoing`: the slice `K` is outgoing.
* `FurtherProofs.Orbifold.Bordism.exists_isHomotopic_incoming`: the slice `K` is incoming.
-/

open scoped Quaternion
open Matrix

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open ModTwoSlice

section

variable {ι κ : Type} {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice} {X : Bordism N N'}

/-- No symmetries. -/
private def noSymmetries (e : ι ⊕ κ) : (slice N N' e).Symmetries Empty :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩

private theorem isSymmetry (X : Bordism N N') : X.IsSymmetry isEmptyElim noSymmetries :=
  ⟨isEmptyElim, fun _ => ⟨0, isEmptyElim⟩, fun _ => ⟨0, isEmptyElim⟩⟩

private theorem detects (e : ι ⊕ κ) : (noSymmetries (N := N) (N' := N') e).Detects :=
  SliceDatum.Symmetries.detects_of_isEmpty _ ((Sum.elim N N' e).exists_isSmoothTerm_detects.imp
    fun _ h => ⟨h.1, h.2.2⟩)

private theorem isKeptCount {Γ : Type*} {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : EndFunction (Sum.elim N N')} (h : X.IsKeptCount U c)
    {U' : Empty → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} : X.IsKeptCount U' c :=
  Subsingleton.elim (fun g : Empty => U g.elim) U' ▸ h.comp Empty.elim

end

variable {A K : ModTwoSlice} {Γ : Type*}

/-- The numbers on a cylinder. -/
private theorem exists_isHomotopic_one {Z X : Bordism (fun _ : Unit => A) fun _ : Unit => A} {j V}
    (hZ : Z.IsIsomorphism X j V) (hX : X.IsCylinder) :
    ∃ z, Z.IsKeptCount (isEmptyElim : Empty → _) z ∧
      IsHomotopic 1 (of fun s t => z (Sum.rec (fun _ => s) fun _ => t)) 1 := by
  obtain ⟨z, hz, -⟩ := (isSymmetry Z).exists_isKeptCount detects
  obtain ⟨x, hx, -⟩ := (isSymmetry X).exists_isKeptCount detects
  obtain ⟨b, -, h1⟩ := hZ.exists_boundary_eq (isSymmetry Z) (isSymmetry X) isEmptyElim detects hz hx
  obtain ⟨b', h2⟩ := hX.exists_boundary_eq hx
  have h {c c' b : EndFunction (Sum.elim (fun _ : Unit => A) fun _ : Unit => A)}
      (hb : c + c' = EndFunction.boundary (endSign _ _) b) :=
    EndFunction.isHomotopic (τ := 1) (i := .inl ()) (k := .inr ()) rfl rfl rfl rfl
      (Sum.rec (fun _ => .inl rfl) fun _ => .inr (.inl rfl))
      (p := fun s t => Sum.rec (fun _ => s) fun _ => t) (fun _ _ => .rfl) (fun _ _ => .rfl) hb
      fun _ _ => rfl
  exact ⟨z, hz, (h h1).trans (h h2)⟩

/-- **Outgoing slices** which are filled. -/
theorem exists_isHomotopic_outgoing {L L₁ : Bordism (Sum.elim (fun _ : Unit => A) noSlice)
      (Sum.elim (fun _ : Unit => A) fun _ : Unit => K)}
    {C : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim noSlice noSlice)}
    {Z : Bordism (Sum.elim (fun _ : Unit => A) noSlice) (Sum.elim (fun _ : Unit => A) noSlice)}
    {X : Bordism (fun _ : Unit => A) fun _ : Unit => A} {f f' c c' j V j' V'}
    (h : Z.IsComposite L₁ C f f' c c') (hL : L₁.IsIsomorphism L j V)
    (hZ : (Z.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).IsIsomorphism X j' V')
    (hX : X.IsCylinder) {U : Γ → L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {l} (hl : L.IsKeptCount U l) :
    ∃ c : K.Generator → ZMod 2, IsHomotopic 1 (∑ n, c n • of fun s t => l (Sum.rec
      (Sum.rec (fun _ => s) isEmptyElim) (Sum.rec (fun _ => t) fun _ => n))) 1 := by
  obtain ⟨z, hz, hz1⟩ := exists_isHomotopic_one hZ hX
  obtain ⟨l₁, hl₁, -⟩ := (isSymmetry L₁).exists_isKeptCount detects
  obtain ⟨c, hc, hc0⟩ := (isSymmetry C).exists_isKeptCount detects
  obtain ⟨b₁, -, h1⟩ :=
    hL.exists_boundary_eq (isSymmetry L₁) (isSymmetry L) isEmptyElim detects hl₁ (isKeptCount hl)
  obtain ⟨b₂, -, h2⟩ := (isSymmetry Z).exists_boundary_eq detects
    (h.isKeptCount isEmptyElim (isKeptCount hl₁) (isKeptCount hc)) hz.of_reindex
  have h3 := EndFunction.isHomotopic (τ := 1) (i := .inl (.inl ())) (k := .inr (.inl ())) rfl rfl
    rfl rfl (Sum.rec (Sum.rec (fun _ => .inl rfl) isEmptyElim)
      (Sum.rec (fun _ => .inr (.inl rfl)) isEmptyElim))
    (p := fun s t => Sum.rec (Sum.rec (fun _ => s) isEmptyElim) (Sum.rec (fun _ => t) isEmptyElim))
    (fun _ _ => .rfl) (fun _ _ => .rfl) h2 fun _ _ => rfl
  have h4 := EndFunction.isHomotopic_sum (A := A) (K := K) (i := .inl (.inl ()))
    (j := .inr (.inr ())) (k := .inr (.inl ())) rfl rfl rfl rfl rfl (by simp) (by simp) (Sum.rec
      (Sum.rec (fun _ => .inl rfl) isEmptyElim)
      (Sum.rec (fun _ => .inr (.inl rfl)) fun _ => .inr (.inr rfl)))
    (p := fun s t n => Sum.rec (Sum.rec (fun _ => s) isEmptyElim) (Sum.rec (fun _ => t) fun _ => n))
    (fun _ _ _ => .rfl) (fun _ _ _ => .rfl) (fun _ _ _ => .rfl) ((add_comm _ _).trans h1)
    (c := fun n => c (Sum.rec (Sum.rec isEmptyElim fun _ => n) (Sum.rec isEmptyElim isEmptyElim)))
    fun m => by
      simpa [endSign, not_lt_of_gt (zero_lt_one' ℝ)] using EndFunction.sum_eq_zero (K := K)
        (ε := endSign _ _) (j := .inl (.inr ())) rfl
        (Sum.rec (Sum.rec isEmptyElim fun _ => rfl) (Sum.rec isEmptyElim isEmptyElim))
        (q := fun n => Sum.rec (Sum.rec isEmptyElim fun _ => n) (Sum.rec isEmptyElim isEmptyElim))
        (fun _ => .rfl) hc0 m
  refine ⟨_, h4.trans (.trans
    ((congrArg (IsHomotopic 1 · _) (Matrix.ext fun s t => ?_)).mpr h3) hz1)⟩
  exact (Matrix.sum_apply ..).trans (Finset.sum_congr rfl fun n _ => mul_comm _ _)

/-- **Incoming slices** which are filled. -/
theorem exists_isHomotopic_incoming {R R₁ : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => K)
      (Sum.elim (fun _ : Unit => A) noSlice)}
    {C : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => K)}
    {Z : Bordism (Sum.elim noSlice fun _ : Unit => A) (Sum.elim noSlice fun _ : Unit => A)}
    {X : Bordism (fun _ : Unit => A) fun _ : Unit => A} {f f' c c' j V j' V'}
    (h : Z.IsComposite C R₁ f f' c c') (hR : R₁.IsIsomorphism R j V)
    (hZ : (Z.reindex (Equiv.emptySum _ _).symm (Equiv.emptySum _ _).symm).IsIsomorphism X j' V')
    (hX : X.IsCylinder) {U : Γ → R.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r} (hr : R.IsKeptCount U r) :
    ∃ c : K.Generator → ZMod 2, IsHomotopic 1 (∑ n, c n • of fun s t => r (Sum.rec
      (Sum.rec (fun _ => s) fun _ => n) (Sum.rec (fun _ => t) isEmptyElim))) 1 := by
  obtain ⟨z, hz, hz1⟩ := exists_isHomotopic_one hZ hX
  obtain ⟨r₁, hr₁, -⟩ := (isSymmetry R₁).exists_isKeptCount detects
  obtain ⟨c, hc, hc0⟩ := (isSymmetry C).exists_isKeptCount detects
  obtain ⟨b₁, -, h1⟩ :=
    hR.exists_boundary_eq (isSymmetry R₁) (isSymmetry R) isEmptyElim detects hr₁ (isKeptCount hr)
  obtain ⟨b₂, -, h2⟩ := (isSymmetry Z).exists_boundary_eq detects
    (h.isKeptCount isEmptyElim (isKeptCount hc) (isKeptCount hr₁)) hz.of_reindex
  have h3 := EndFunction.isHomotopic (τ := 1) (i := .inl (.inr ())) (k := .inr (.inr ())) rfl rfl
    rfl rfl (Sum.rec (Sum.rec isEmptyElim fun _ => .inl rfl)
      (Sum.rec isEmptyElim fun _ => .inr (.inl rfl)))
    (p := fun s t => Sum.rec (Sum.rec isEmptyElim fun _ => s) (Sum.rec isEmptyElim fun _ => t))
    (fun _ _ => .rfl) (fun _ _ => .rfl) h2 fun _ _ => rfl
  have h4 := EndFunction.isHomotopic_sum (A := A) (K := K) (i := .inl (.inl ()))
    (j := .inl (.inr ())) (k := .inr (.inl ())) rfl rfl rfl rfl rfl (by simp) (by simp) (Sum.rec
      (Sum.rec (fun _ => .inl rfl) fun _ => .inr (.inr rfl))
      (Sum.rec (fun _ => .inr (.inl rfl)) isEmptyElim))
    (p := fun s t n => Sum.rec (Sum.rec (fun _ => s) fun _ => n) (Sum.rec (fun _ => t) isEmptyElim))
    (fun _ _ _ => .rfl) (fun _ _ _ => .rfl) (fun _ _ _ => .rfl) ((add_comm _ _).trans h1)
    (c := fun n => c (Sum.rec (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => n)))
    fun m => by
      simpa [endSign, not_lt_of_gt (zero_lt_one' ℝ)] using EndFunction.sum_eq_zero (K := K)
        (ε := endSign _ _) (j := .inr (.inr ())) rfl
        (Sum.rec (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => rfl))
        (q := fun n => Sum.rec (Sum.rec isEmptyElim isEmptyElim) (Sum.rec isEmptyElim fun _ => n))
        (fun _ => .rfl) hc0 m
  exact ⟨_, h4.trans (.trans
    ((congrArg (IsHomotopic 1 · _) (Matrix.ext fun s t => Matrix.sum_apply ..)).mpr h3) hz1)⟩

end FurtherProofs.Orbifold.Bordism
