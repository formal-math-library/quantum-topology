/-
The order in which the ends of one orbit are written does not change the sign.
-/
import Canon.Lemmas.FloerApplications.Taubes.GivenSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Borders in another order

Borders written one after the other may be exchanged if the numbers of their unknowns and of their
equations are even.  So the framings of the ends of a curve do not depend on the order of the ends
at one orbit.

## Main definition

* `FarFloer.Taubes.IsEvenReordering f g`: the unknowns and equations in another order.

## Main results

* `FarFloer.Taubes.isEvenReordering_foldl`: sorted lists of borders.
* `FarFloer.Taubes.EndLabels.IsListing.relSign_withEnds`: the framings of the ends of a curve.
-/

open EmbeddedContact Set
open FloerAnalysis.Orientation
open SingularInstanton (Border IsLinearOn relSign relSign_comm)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

section Borders

variable {U T : Type*} {a b c f g h : Border U T}

/-- The border `f` is `g` with its unknowns and its equations in another order, by permutations
whose signs have the product one. -/
def IsEvenReordering (f g : Border U T) : Prop :=
  ∃ (σ : Equiv.Perm (Fin g.m)) (π : Equiv.Perm (Fin g.n)),
    f = ⟨g.m, g.n, fun j => g.ψ (σ j), fun u i => g.Q u (π i), g.M.submatrix π σ⟩ ∧
      (Equiv.Perm.sign π : ℤ) * Equiv.Perm.sign σ = 1

theorem IsEvenReordering.refl (f : Border U T) : IsEvenReordering f f :=
  ⟨1, 1, rfl, by simp⟩

theorem IsEvenReordering.trans (h1 : IsEvenReordering f g) (h2 : IsEvenReordering g h) :
    IsEvenReordering f h := by
  obtain ⟨σ', π', rfl, hs'⟩ := h2
  obtain ⟨σ, π, rfl, hs⟩ := h1
  refine ⟨σ' * σ, π' * π, rfl, ?_⟩
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul]
  push_cast
  linear_combination (Equiv.Perm.sign π' : ℤ) * Equiv.Perm.sign σ' * hs + hs'

/-- The block matrix of two borders written one after the other. -/
private def blockMatrix {m n m' n' : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (N : Matrix (Fin n') (Fin m') ℝ) (i : Fin (n + n')) (j : Fin (m + m')) : ℝ :=
  Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (N i₂) j) i

theorem IsEvenReordering.append (h : IsEvenReordering f g) (c : Border U T) :
    IsEvenReordering (f.append c) (g.append c) := by
  obtain ⟨σ, π, rfl, hs⟩ := h
  obtain ⟨m, n, ψ, Q, M⟩ := g
  obtain ⟨m', n', φ, R, N⟩ := c
  change Equiv.Perm (Fin m) at σ
  change Equiv.Perm (Fin n) at π
  let σ' : Equiv.Perm (Fin (m + m')) := finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ 1)
  let π' : Equiv.Perm (Fin (n + n')) := finSumFinEquiv.permCongr (Equiv.Perm.sumCongr π 1)
  have h1 (j : Fin m) : σ' (Fin.castAdd m' j) = Fin.castAdd m' (σ j) := by simp [σ']
  have h2 (j : Fin m') : σ' (Fin.natAdd m j) = Fin.natAdd m j := by simp [σ']
  have h3 (i : Fin n) : π' (Fin.castAdd n' i) = Fin.castAdd n' (π i) := by simp [π']
  have h4 (i : Fin n') : π' (Fin.natAdd n i) = Fin.natAdd n i := by simp [π']
  refine ⟨σ', π', ?_, ?_⟩
  · refine congrArg (fun z => (⟨m + m', n + n', z⟩ : Border U T)) (Prod.ext (funext fun j => ?_)
      (Prod.ext (funext fun u => funext fun i => ?_) (Matrix.ext fun i j => ?_)))
    · show Fin.append (fun j => ψ (σ j)) φ j = Fin.append ψ φ (σ' j)
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [h1, h2]
    · show Fin.append (fun i => Q u (π i)) (R u) i = Fin.append (Q u) (R u) (π' i)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [h3, h4]
    · show blockMatrix (M.submatrix π σ) N i j = blockMatrix M N (π' i) (σ' j)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [blockMatrix, h1, h2, h3, h4]
  · have h5 : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by simp [σ']
    have h6 : Equiv.Perm.sign π' = Equiv.Perm.sign π := by simp [π']
    exact (congrArg₂ (fun a b : ℤˣ => (a : ℤ) * b) h6 h5).trans hs

/-- Borders of one level, the fields of which agree after permutations. -/
theorem isEvenReordering_of_cast (hm : f.m = g.m) (hn : f.n = g.n) (σ : Equiv.Perm (Fin g.m))
    (π : Equiv.Perm (Fin g.n)) (hψ : ∀ j, f.ψ j = g.ψ (σ (Fin.cast hm j)))
    (hQ : ∀ u i, f.Q u i = g.Q u (π (Fin.cast hn i)))
    (hM : ∀ i j, f.M i j = g.M (π (Fin.cast hn i)) (σ (Fin.cast hm j)))
    (hs : (Equiv.Perm.sign π : ℤ) * Equiv.Perm.sign σ = 1) : IsEvenReordering f g := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', φ, R, N⟩ := g
  change m = m' at hm
  change n = n' at hn
  subst hm hn
  exact ⟨σ, π, congrArg (fun z => (⟨m, n, z⟩ : Border U T)) (Prod.ext (funext hψ)
    (Prod.ext (funext fun u => funext (hQ u)) (Matrix.ext hM))), hs⟩

/-- The last two of three borders may be exchanged if their levels are even. -/
theorem isEvenReordering_swap (h : Even (b.m * c.m + b.n * c.n)) :
    IsEvenReordering ((a.append b).append c) ((a.append c).append b) := by
  obtain ⟨m, n, ψ, Q, M⟩ := a
  obtain ⟨m', n', φ, R, N⟩ := b
  obtain ⟨m'', n'', χ, S, K⟩ := c
  have hm : m + m' + m'' = m + m'' + m' := by omega
  have hn : n + n' + n'' = n + n'' + n' := by omega
  refine isEvenReordering_of_cast hm hn (blockRotation m m'' m') (blockRotation n n'' n')
    (fun j => ?_) (fun u i => ?_) (fun i j => ?_) ?_
  · change Fin (m + m' + m'') at j
    show Fin.append (Fin.append ψ φ) χ j =
      Fin.append (Fin.append ψ χ) φ (blockRotation m m'' m' (Fin.cast hm j))
    refine Fin.addCases (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) (fun j => ?_) j <;>
      simp [blockRotation_left, blockRotation_middle, blockRotation_right]
  · change Fin (n + n' + n'') at i
    show Fin.append (Fin.append (Q u) (R u)) (S u) i =
      Fin.append (Fin.append (Q u) (S u)) (R u) (blockRotation n n'' n' (Fin.cast hn i))
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => ?_) i <;>
      simp [blockRotation_left, blockRotation_middle, blockRotation_right]
  · change Fin (n + n' + n'') at i
    change Fin (m + m' + m'') at j
    show blockMatrix (blockMatrix M N) K i j =
      blockMatrix (blockMatrix M K) N (blockRotation n n'' n' (Fin.cast hn i))
        (blockRotation m m'' m' (Fin.cast hm j))
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) (fun j => ?_) j <;>
        simp [blockMatrix, blockRotation_left, blockRotation_middle, blockRotation_right]
  · refine (congrArg₂ (fun a b : ℤ => a * b) (sign_blockRotation n n'' n')
      (sign_blockRotation m m'' m')).trans ?_
    rw [← pow_add, add_comm]
    exact h.neg_one_pow

/-- Borders written one after the other. -/
theorem IsEvenReordering.foldl {κ : Type*} (B : κ → Border U T) (L : List κ)
    (h : IsEvenReordering f g) : IsEvenReordering (L.foldl (fun b e => b.append (B e)) f)
      (L.foldl (fun b e => b.append (B e)) g) := by
  induction L generalizing f g with
  | nil => exact h
  | cons e L ih => exact ih (h.append _)

/-- A border may be written before others if their levels are even. -/
theorem isEvenReordering_foldl_middle {κ : Type*} (B : κ → Border U T) {e : κ} {A C : List κ}
    (h : ∀ x ∈ A, Even ((B x).m * (B e).m + (B x).n * (B e).n)) (b : Border U T) :
    IsEvenReordering ((A ++ e :: C).foldl (fun b e => b.append (B e)) b)
      ((e :: (A ++ C)).foldl (fun b e => b.append (B e)) b) := by
  induction A generalizing b with
  | nil => exact .refl _
  | cons x A ih =>
    exact (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (b.append (B x))).trans
      ((isEvenReordering_swap (h x List.mem_cons_self)).foldl B (A ++ C))

/-- **Borders written in two orders.**  If both orders are sorted for one relation, and borders
that may stand in either order have even levels, then the order does not matter. -/
theorem isEvenReordering_foldl {κ : Type*} (B : κ → Border U T) {r : κ → κ → Prop} {L L' : List κ}
    (hp : L.Perm L') (hn : L.Nodup) (hL : L.Pairwise r) (hL' : L'.Pairwise r)
    (hB : ∀ e ∈ L, ∀ e' ∈ L, e ≠ e' → r e e' → r e' e →
      Even ((B e).m * (B e').m + (B e).n * (B e').n)) (b : Border U T) :
    IsEvenReordering (L'.foldl (fun b e => b.append (B e)) b)
      (L.foldl (fun b e => b.append (B e)) b) := by
  induction L generalizing b L' with
  | nil => exact hp.nil_eq ▸ .refl _
  | cons e L ih =>
    obtain ⟨A, C, rfl⟩ := List.append_of_mem (hp.subset List.mem_cons_self)
    have h1 : L.Perm (A ++ C) := (hp.trans List.perm_middle).cons_inv
    refine (isEvenReordering_foldl_middle B (fun x hx => ?_) b).trans
      (ih h1 hn.of_cons hL.of_cons (hL'.sublist ((List.sublist_cons_self e C).append_left A))
        (fun x hx y hy => hB x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) _)
    have hx' : x ∈ L := h1.symm.subset (List.mem_append_left _ hx)
    exact hB x (List.mem_cons_of_mem _ hx') e List.mem_cons_self
      (fun h => (List.nodup_cons.1 hn).1 (h ▸ hx'))
      ((List.pairwise_append.1 hL').2.2 x hx e List.mem_cons_self)
      (List.rel_of_pairwise_cons hL hx')

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {U0 : Submodule ℝ U}
  {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

theorem IsEvenReordering.isFraming (h : IsEvenReordering f g) (hg : g.IsFraming D U0 T0 Q0) :
    f.IsFraming D U0 T0 Q0 := by
  obtain ⟨σ, π, rfl, -⟩ := h
  exact isFraming_submatrix σ π hg

theorem IsEvenReordering.relSign_eq_one (hD : IsLinearMap ℝ fun u : U0 => D u)
    (h : IsEvenReordering f g) (hg : g.IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 f g = 1 := by
  have hf := h.isFraming hg
  obtain ⟨σ, π, rfl, hs⟩ := h
  exact (relSign_permute hD σ π hf hg).trans hs

end Borders

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {ι : Type*}
  {u : ι → Parametrisation M}

/-- **The order of the ends at one orbit does not matter.** -/
theorem EndLabels.IsListing.relSign_withEnds {d : OrientationData α J} {lab : EndLabels u} {σ : ℤˣ}
    {L L' : List (Σ k, (u k).Domain)} (hL : lab.IsListing d σ L) (hL' : lab.IsListing d σ L')
    (hm : ∀ e ∈ L, Even (d.framing (lab.orbit e.1 e.2) (lab.cover e.1 e.2)).m)
    (hn : ∀ e ∈ L, ∀ e' ∈ L, e ≠ e' → lab.orbit e.1 e.2 = lab.orbit e'.1 e'.2 →
      Even (d.framing (lab.orbit e.1 e.2) (lab.cover e.1 e.2)).n)
    {D : SectionAlong u → FormAlong u} {U0 : Set (SectionAlong u)} {T0 : Set (FormAlong u)}
    {Q0 : Set (SectionAlong u → ℝ)} (hD : IsLinearOn D U0 T0)
    {b : Border (SectionAlong u) (FormAlong u)} {T : ℝ}
    (hb : (lab.withEnds d b L T).IsFraming D U0 T0 Q0) :
    relSign D U0 T0 Q0 (lab.withEnds d b L T) (lab.withEnds d b L' T) = 1 := by
  obtain ⟨⟨E, rfl, hE⟩, F, rfl⟩ := hD
  rw [relSign_comm hE]
  refine (isEvenReordering_foldl (fun e => lab.endBorder d e T)
    ((List.perm_ext_iff_of_nodup hL.1 hL'.1).2 fun e => (hL.2.1 e).trans (hL'.2.1 e).symm) hL.1
    hL.2.2 hL'.2.2 (fun e he e' he' h h1 h2 => ?_) b).relSign_eq_one hE hb
  exact ((hm e he).mul_right _).add ((hn e he e' he' h (d.order.le_antisymm _ _ h1 h2)).mul_right _)

end FarFloer.Taubes
