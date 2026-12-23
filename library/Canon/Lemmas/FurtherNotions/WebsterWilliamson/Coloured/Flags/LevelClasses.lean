import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Branching
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.WebClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ColumnWebs
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.ExactLevels
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.LevelLifts

/-!
# The classes for all levels of a letter

Let a coloured diagram have square blocks on different edges. For given levels of the letters, the
first columns of the blocks are split off. We consider the classes of a sheaf on the webs for all
levels of one letter, and their inverse images where all strands are divided. If the columns of the
letter have one colour, then these classes have a basis of Schur functions over those for the level
zero.

## Main definitions

* `WebsterWilliamson.Web.updateHom`: the columns of a letter are merged.
* `WebsterWilliamson.Web.columnVariable κ t`: the Chern classes of the columns of a letter.

## Main results

* `WebsterWilliamson.Web.columnVariable_pow_smul`: the products with powers of Chern classes.
* `WebsterWilliamson.Web.isSchurSystem_columnVariable`: the classes for all levels of a letter.
-/

universe w

open CategoryTheory StatementNotions.EtaleCohomology JacobiTrudi
open MvPolynomial (X)
open FurtherNotions.WebsterWilliamson (flagsToKernel)

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack Charts

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {t : ι} {n : ℕ}
  (hn : n ≤ m t)

section Columns

variable [DecidableEq ι] (A : ι → ℕ)

/-- The columns that are split off for a level of one letter, and for the level zero. -/
theorem mem_kernelColumns_update_iff (y : W.Edge) (q : Fin N) :
    q ∈ kernelColumns κ (Function.update A t n) y ↔
      q ∈ kernelColumns κ (Function.update A t 0) y ∨
        W.right (κ t).vertex = y ∧ q ∈ Set.range ((Fin.castLEEmb hn).trans (κ t).col) := by
  constructor
  · rintro ⟨s, rfl, j, hj, rfl⟩
    obtain rfl | hs := eq_or_ne s t
    · rw [Function.update_self] at hj
      exact .inr ⟨rfl, ⟨j, hj⟩, rfl⟩
    · exact .inl ⟨s, rfl, j, by rwa [Function.update_of_ne hs] at hj ⊢, rfl⟩
  · rintro (⟨s, rfl, j, hj, rfl⟩ | ⟨rfl, j, rfl⟩)
    · have hs : s ≠ t := by
        rintro rfl
        simp at hj
      exact ⟨s, rfl, j, by rwa [Function.update_of_ne hs] at hj ⊢, rfl⟩
    · exact ⟨t, rfl, j.castLE hn, by simp, rfl⟩

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

include hκ

/-- The strands for a level of one letter, and for the level zero. -/
theorem kernelWeb_update_edge_eq_iff (y : W.Edge) (i j : Fin N) :
    (kernelWeb κ (Function.update A t n)).edge y i =
      (kernelWeb κ (Function.update A t n)).edge y j ↔
        (kernelWeb κ (Function.update A t 0)).edge y i =
          (kernelWeb κ (Function.update A t 0)).edge y j ∧
          (W.right (κ t).vertex = y ∧ i ∈ Set.range ((Fin.castLEEmb hn).trans (κ t).col) ↔
            W.right (κ t).vertex = y ∧ j ∈ Set.range ((Fin.castLEEmb hn).trans (κ t).col)) := by
  have h₀ (i : Fin N) (hy : W.right (κ t).vertex = y) :
      i ∉ kernelColumns κ (Function.update A t 0) y := by
    subst hy
    rw [mem_kernelColumns_iff hκ]
    simp
  rw [kernelWeb_edge_eq_iff, kernelWeb_edge_eq_iff, mem_kernelColumns_update_iff hn,
    mem_kernelColumns_update_iff hn]
  have := h₀ i
  have := h₀ j
  tauto

/-- The columns of a letter are merged. -/
def updateHom : (W.refined (kernelColumns κ (Function.update A t n))).Hom
    (W.refined (kernelColumns κ (Function.update A t 0))) :=
  ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ id, fun y i j h ↦
    ((kernelWeb_update_edge_eq_iff hn A hκ y i j).1 h).1⟩

theorem cuts_updateHom : (updateHom hn A hκ).Cuts fun y : W.Edge ↦
    {q | W.right (κ t).vertex = y ∧ q ∈ Set.range ((Fin.castLEEmb hn).trans (κ t).col)} :=
  ⟨Function.bijective_id, Function.bijective_id, fun _ _ _ ↦ id,
    kernelWeb_update_edge_eq_iff hn A hκ⟩

variable (hs : ∀ i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j))

include hs

/-- For the level zero, the columns of a letter have one colour. -/
theorem kernelWeb_update_edge_eq (i j : Fin (m t)) :
    (kernelWeb κ (Function.update A t 0)).edge (W.right (κ t).vertex) ((κ t).col i) =
      (kernelWeb κ (Function.update A t 0)).edge (W.right (κ t).vertex) ((κ t).col j) := by
  rw [kernelWeb_edge_eq_iff, mem_kernelColumns_iff hκ, mem_kernelColumns_iff hκ]
  exact ⟨hs i j, by simp⟩

/-- For the level zero, the columns of a letter are a strand. -/
theorem card_kernelWeb_update (i : Fin (m t)) : Fintype.card {q //
    (kernelWeb κ (Function.update A t 0)).edge (W.right (κ t).vertex) q =
      (kernelWeb κ (Function.update A t 0)).edge (W.right (κ t).vertex) ((κ t).col i)} = m t := by
  have hm : 0 < m t := (Nat.zero_le _).trans_lt i.isLt
  refine .trans (Fintype.card_congr (Equiv.subtypeEquivRight fun q ↦ ?_))
    ((card_kernelWeb_edge_eq (B := Function.update A t 0) hκ (n := ⟨0, hm⟩) (d := m t - 1)
      (.inr ⟨Function.update_self .., by simp; omega⟩) hs).trans (Nat.sub_add_cancel hm))
  rw [kernelWeb_update_edge_eq A hκ hs i ⟨0, hm⟩]

end Columns

section Variables

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable (κ t) in
/-- The Chern classes of the columns of a letter, as variables. -/
def columnVariable (j : ℕ) : MvPolynomial (W.Edge × Fin N) ℤ_[ℓ] :=
  if h : j < m t then X (W.right (κ t).vertex, (κ t).col ⟨j, h⟩) else 0

theorem columnVariable_apply (j : Fin (m t)) :
    columnVariable (ℓ := ℓ) κ t j = X (W.right (κ t).vertex, (κ t).col j) :=
  dif_pos j.isLt

theorem jtDet_columnVariable {l : ℕ} (b : Fin l → ℕ) :
    jtDet (completeHom fun j : Fin n ↦ columnVariable (ℓ := ℓ) κ t j) b =
      MvPolynomial.rename (fun j : Fin n ↦ (W.right (κ t).vertex, (κ t).col (j.castLE hn)))
        (jtDet (completeHom X) b) := by
  let f : MvPolynomial (Fin n) ℤ_[ℓ] →ₐ[ℤ_[ℓ]] MvPolynomial (W.Edge × Fin N) ℤ_[ℓ] :=
    MvPolynomial.rename fun j ↦ (W.right (κ t).vertex, (κ t).col (j.castLE hn))
  have h : f.toRingHom ∘ X = fun j : Fin n ↦ columnVariable κ t j := funext fun j ↦
    (MvPolynomial.rename_X _ j).trans (columnVariable_apply (j.castLE hn)).symm
  exact h ▸ (Schur.map_jtDet_completeHom f.toRingHom X b).symm

end Variables

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

section Products

variable {P : Sheaf (etaleTopology (W.flags.stack k) F) (ModuleCat.{0} ℤ_[ℓ])} (v : Classes P)

/-- The products with powers of the Chern class of a column. -/
theorem columnVariable_pow_smul (j : Fin (m t)) (e : ℕ) :
    letI := c.module W.isFlag_fromFlags.coordinate P
    columnVariable (ℓ := ℓ) κ t j ^ e • v =
      (c.mul (W.isFlag_fromFlags.coordinate (W.right (κ t).vertex, (κ t).col j)) ^ e) v := by
  rw [columnVariable_apply, ← c.eval_X W.isFlag_fromFlags.coordinate, ← map_pow]
  rfl

theorem eval_columnVariable {l : ℕ} (b : Fin l → ℕ) :
    c.eval W.isFlag_fromFlags.coordinate
        (jtDet (completeHom fun j : Fin n ↦ columnVariable κ t j) b) v =
      c.eval (fun j : Fin n ↦ W.flags.strandCharacter k (W.right (κ t).vertex)
        ((κ t).col (j.castLE hn)) fun _ h ↦ h) (jtDet (completeHom X) b) v := by
  rw [jtDet_columnVariable hn, c.eval_rename]
  rfl

end Products

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
  (hs : ∀ i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j))
  (Y : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))
  (hq : (W.fromFlags.map k).IsSmooth) (hp : ∀ D, ((W.fromRefined D).map k).IsSmooth)
  (hg : ∀ A, ((flagsToKernel κ A).map k).IsSmooth)

section Basis

variable [DecidableEq ι] (A : ι → ℕ)

include hκ hs hn in
/-- The Schur basis for a level of a letter. -/
theorem exists_bijective_schurSum :
    letI := c.module W.isFlag_fromFlags.coordinate ((inverseImage hq ℤ_[ℓ]).obj Y)
    ∃ B : (Schur.Box n (m t) →
        Classes ((inverseImage (@hp (kernelColumns κ (Function.update A t 0))) ℤ_[ℓ]).obj Y)) →
          Classes ((inverseImage (@hp (kernelColumns κ (Function.update A t n))) ℤ_[ℓ]).obj Y),
      Function.Bijective B ∧ ∀ y, pullWeb @hq (@hp _) (@hg (Function.update A t n)) rfl Y (B y) =
        Schur.schurSum
          (pullWeb @hq (@hp _) (@hg (Function.update A t 0)) rfl Y).toAddMonoidHom (m t)
          (fun j : Fin n ↦ columnVariable (ℓ := ℓ) κ t j) y := by
  obtain ⟨B, hB, hB'⟩ := (cuts_updateHom hn A hκ).exists_bijective c @hq (@hp _) (@hg _) rfl
    (Y := Y) (x := W.right (κ t).vertex) (e := (Fin.castLEEmb hn).trans (κ t).col)
    (Set.ext fun q ↦ and_iff_right rfl)
    (fun y hy ↦ Set.eq_empty_of_forall_notMem fun q hq ↦ hy hq.1.symm)
    (fun i j ↦ kernelWeb_update_edge_eq A hκ hs _ _) hn
    (fun i ↦ card_kernelWeb_update A hκ hs (i.castLE hn)) (@hp _) rfl (g' := flagsToKernel κ _)
    (@hg _) rfl rfl (fun _ _ h ↦ h)
  exact ⟨B, hB, fun y ↦ (hB' y).trans
    (Finset.sum_congr rfl fun b _ ↦ (eval_columnVariable hn c _ _).symm)⟩

end Basis

variable [Finite W.Edge]

include c in
/-- The classes are determined where all strands are divided. -/
theorem injective_pullWeb_flagsToKernel (A : ι → ℕ) :
    Function.Injective (pullWeb @hq (@hp (kernelColumns κ A)) (@hg A) rfl Y) :=
  have h : Hom.IsFlag (W := W.refined (kernelColumns κ A)) (flagsToKernel κ A) :=
    ⟨Function.bijective_id, Function.bijective_id, fun _ _ _ ↦ id, fun _ ↦ Function.injective_id⟩
  have : Finite (W.refined (kernelColumns κ A)).Edge := ‹Finite W.Edge›
  injective_pullWeb @hq (@hp (kernelColumns κ A)) (@hg A) rfl (h.injective_pull c (@hg A))

include hκ hs in
/-- The powers of the Chern class of a column are independent over the classes for one level. -/
theorem eq_zero_of_sum_pow_smul {B : ι → ℕ} {j : Fin (m t)} {d r : ℕ}
    (h : B t = j + 1 ∧ d = j ∨ B t = j ∧ d + 1 + j = m t) (hr : d + 1 = r)
    {y : Fin r → Classes ((inverseImage (@hp (kernelColumns κ B)) ℤ_[ℓ]).obj Y)}
    (hy : letI := c.module W.isFlag_fromFlags.coordinate ((inverseImage hq ℤ_[ℓ]).obj Y)
      ∑ e : Fin r, columnVariable (ℓ := ℓ) κ t j ^ (e : ℕ) •
        pullWeb @hq (@hp _) (@hg B) rfl Y (y e) = 0) : y = 0 := by
  classical
  obtain ⟨A, h₁, h₂⟩ : ∃ A : ι → ℕ, (A t = j ∧ B t = (j : ℕ) + 1 ∨ A t = (j : ℕ) + 1 ∧ B t = j) ∧
      ∀ s ≠ t, A s = B s := h.elim
    (fun h ↦ ⟨Function.update B t j, .inl ⟨Function.update_self .., h.1⟩,
      fun s hs ↦ Function.update_of_ne hs ..⟩)
    fun h ↦ ⟨Function.update B t (j + 1), .inr ⟨Function.update_self .., h.1⟩,
      fun s hs ↦ Function.update_of_ne hs ..⟩
  let T := W.refined (kernelColumns κ B)
  have hf : (T.fromRefined (kernelColumns (W := W) κ A)).IsSplit (W.right (κ t).vertex)
    ((κ t).col j) := isSplit_fromMiddleWeb hκ h₁ h₂
  let g : W.flags.Hom (T.refined (kernelColumns (W := W) κ A)) :=
    Hom.toRefined (W := T) (flagsToKernel κ B) fun _ _ _ h ↦ iff_of_eq (congrArg (· ∈ _) h)
  have hg' : (g.map k).IsSmooth := g.isSmooth_map k Function.injective_id fun _ _ _ ↦ id
  have hg'' : g.IsFlag :=
    ⟨Function.bijective_id, Function.bijective_id, fun _ _ _ ↦ id, fun _ ↦ Function.injective_id⟩
  have : Finite (T.refined (kernelColumns (W := W) κ A)).Edge := ‹Finite W.Edge›
  refine hf.eq_zero_of_sum_pow c @hq (@hp _) (@hg B) rfl
    ((card_kernelWeb_edge_eq hκ h hs).trans hr) @hg' rfl (hg''.injective_pull c @hg')
      (χ := W.isFlag_fromFlags.coordinate (W.right (κ t).vertex, (κ t).col j)) rfl (.trans ?_ hy)
  exact Finset.sum_congr rfl fun e _ ↦ (columnVariable_pow_smul c _ j e).symm

include hκ hs in
/-- The classes for all levels of a letter, with the Chern classes of its columns. -/
theorem isSchurSystem_columnVariable [DecidableEq ι] (A : ι → ℕ) :
    letI := c.module W.isFlag_fromFlags.coordinate ((inverseImage hq ℤ_[ℓ]).obj Y)
    Schur.IsSchurSystem (m t) (columnVariable (ℓ := ℓ) κ t)
      (pullWeb @hq (@hp (kernelColumns κ (Function.update A t 0))) (@hg _) rfl Y).toAddMonoidHom
      fun n ↦ (pullWeb @hq (@hp (kernelColumns κ (Function.update A t n))) (@hg _) rfl
        Y).toAddMonoidHom.range := by
  let := c.module W.isFlag_fromFlags.coordinate ((inverseImage hq ℤ_[ℓ]).obj Y)
  refine ⟨fun {n} hn i v ⟨w, hw⟩ ↦ ?_, fun {n} hn y ↦ ?_, fun {n} hn y y' h ↦ ?_,
    fun {n} hn v ⟨w, hw⟩ ↦ ?_, fun {n} hn v hv h ↦ ?_, fun {n} hn v hv h ↦ ?_⟩
  · subst hw
    have e := pullWeb_product_schurClass c @hq (@hp (kernelColumns κ (Function.update A t n)))
      (@hg _) rfl (x := W.right (κ t).vertex) ((cuts_updateHom hn A hκ).isUnion
        (Set.ext fun q ↦ and_iff_right rfl)) (fun _ : Fin 1 ↦ i) (fun _ _ h ↦ h) w
    refine ⟨_, e.trans ((eval_columnVariable hn c _ fun _ : Fin 1 ↦ i).symm.trans ?_)⟩
    exact congrArg (fun p ↦ c.eval W.isFlag_fromFlags.coordinate p _) (by simp [jtDet, extend])
  · have hu : ((updateHom hn A hκ).map k).IsSmooth := (cuts_updateHom hn A hκ).isSmooth k
    exact ⟨_, pullWeb_pullWeb @hq (@hp _) (@hg _) rfl @hu (@hp _) rfl (@hg _) rfl rfl y⟩
  · obtain ⟨B, hB, hB'⟩ := exists_bijective_schurSum hn c hκ hs Y @hq @hp @hg A
    exact hB.1 (injective_pullWeb_flagsToKernel c Y @hq @hp @hg _
      ((hB' y).trans (h.trans (hB' y').symm)))
  · obtain ⟨B, hB, hB'⟩ := exists_bijective_schurSum hn c hκ hs Y @hq @hp @hg A
    obtain ⟨y, rfl⟩ := hB.2 w
    exact ⟨y, (hB' y).symm.trans hw⟩
  · choose y hy using hv
    obtain rfl := funext hy
    have h₀ := eq_zero_of_sum_pow_smul c hκ hs Y @hq @hp @hg (B := Function.update A t n)
      (j := ⟨n, hn⟩) (d := m t - n - 1) (.inr ⟨Function.update_self .., by simp; omega⟩)
      (by omega) h
    intro e
    rw [h₀]
    exact map_zero _
  · choose y hy using hv
    obtain rfl := funext hy
    have h₀ := eq_zero_of_sum_pow_smul c hκ hs Y @hq @hp @hg (B := Function.update A t (n + 1))
      (j := ⟨n, hn⟩) (.inl ⟨Function.update_self .., rfl⟩) rfl h
    intro e
    rw [h₀]
    exact map_zero _

end WebsterWilliamson.Web
