import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Quotient

/-!
# Entries of matrices as coordinates

The fibres of the map from the coordinates to the space of a diagram are connected, as they are the
orbits of a connected group.  On the set where some of the matrices are triangular, the lower left
entry of a further matrix is a coordinate: inverse images of sheaves along it commute with sections
supported in closed subsets.

## Main statements

* `FurtherNotions.WebsterWilliamson.isPreconnected_preimage_mk`
* `FurtherNotions.WebsterWilliamson.preservesLocal_entry`
-/

universe v v'

open scoped lp
open CategoryTheory Topology TopologicalSpace TopCat.Sheaf.Microlocal WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Numbers that are constant on the edges are the numbers on the edges that they give. -/
theorem edgeNumbers_coe (t : edgeGroup w) : edgeNumbers t.1 = t :=
  Subtype.ext (funext fun a ↦ funext fun q ↦ apply_edgeStart t a q)

/-- The numbers on the edges depend continuously on the numbers on the strands of all levels. -/
theorem continuous_edgeNumbers :
    Continuous (edgeNumbers : (Fin (w.length + 1) → Fin n → ℂˣ) → edgeGroup w) :=
  .subtype_mk (by fun_prop :
    Continuous fun (s : Fin (w.length + 1) → Fin n → ℂˣ) a q ↦ s (edgeStart w q a) q) _

/-- The coordinates of a point of the space of the diagram form a connected space. -/
theorem isPreconnected_preimage_mk (y : DiagramSpace w) :
    IsPreconnected (DiagramSpace.mk ⁻¹' {y}) := by
  obtain ⟨x, rfl⟩ := DiagramSpace.isOpenQuotientMap_mk.surjective y
  let e (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)
  have he : Continuous e := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp
  let f (z : Fin (w.length + 1) → Fin n → ℂ) : DiagramPoint w :=
    edgeNumbers (fun a q ↦ e (z a q)) • x
  have he' : Continuous fun (z : Fin (w.length + 1) → Fin n → ℂ) a q ↦ e (z a q) :=
    continuous_pi fun a ↦ continuous_pi fun q ↦
      he.comp ((continuous_apply q).comp (continuous_apply a))
  have hf : Continuous f := (continuous_edgeNumbers.comp he').smul continuous_const
  have h : DiagramSpace.mk ⁻¹' {DiagramSpace.mk x} = Set.range f := by
    refine Set.Subset.antisymm (fun x' h ↦ ?_) (Set.range_subset_iff.2 fun _ ↦
      DiagramSpace.mk_smul _ x)
    obtain ⟨t, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
    refine ⟨fun a q ↦ Complex.log (t.1 a q), congrArg (· • x) ?_⟩
    refine Eq.trans (congrArg edgeNumbers ?_) (edgeNumbers_coe t)
    exact funext fun a ↦ funext fun q ↦ Units.ext (Complex.exp_log (t.1 a q).ne_zero)
  exact h ▸ isPreconnected_range hf

variable (w) in
/-- All entries of the matrices, the numbers and the vectors. -/
abbrev Entries : Type :=
  (Fin w.length → Fin 2 → Fin 2 → ℂ) × (Fin n → ℂ) × (Fin (w.length + 1) → Fin n → ℓ²(ℕ, ℂ))

section Entry

variable (J : Finset (Fin w.length)) (a : Fin w.length)

/-- The matrix of a letter with given entries, where the lower left entry is a given number for the
letter `a` and zero for the letters in `J`. -/
def entryMatrix (p : ℂ × Entries w) (b : Fin w.length) : Matrix (Fin 2) (Fin 2) ℂ :=
  .of ![p.2.1 b 0, ![if b = a then p.1 else if b ∈ J then 0 else p.2.1 b 1 0, p.2.1 b 1 1]]

/-- The entries of the matrix of a letter depend continuously on the given entries. -/
theorem continuous_entryMatrix (b : Fin w.length) (i j : Fin 2) :
    Continuous fun p ↦ entryMatrix J a p b i j := by
  have h (i j : Fin 2) : Continuous fun p : ℂ × Entries w ↦ p.2.1 b i j := by fun_prop
  fin_cases i
  · exact h 0 j
  fin_cases j
  · change Continuous fun p : ℂ × Entries w ↦
      if b = a then p.1 else if b ∈ J then 0 else p.2.1 b 1 0
    split_ifs
    exacts [continuous_fst, continuous_const, h 1 0]
  · exact h 1 1

/-- The entries that belong to a point. -/
def entryDomain : Opens (ℂ × Entries w) where
  carrier := {p | (∀ b, (entryMatrix J a p b).det ≠ 0) ∧ (∀ q, p.2.2.1 q ≠ 0) ∧
    ∀ c q, p.2.2.2 c q ≠ 0}
  is_open' := by
    simp_rw [Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun b ↦ isOpen_ne_fun ?_ continuous_const).inter
      ((isOpen_iInter_of_finite fun q ↦ isOpen_ne_fun (by fun_prop) continuous_const).inter
        (isOpen_iInter_of_finite fun c ↦ isOpen_iInter_of_finite fun q ↦
          isOpen_ne_fun (by fun_prop) continuous_const))
    exact (continuous_matrix (continuous_entryMatrix J a b)).matrix_det

/-- The point with given entries. -/
def entryPoint (p : entryDomain J a) : DiagramPoint w :=
  ((fun b ↦ .mkOfDetNeZero _ (p.2.1 b), fun q ↦ .mk0 _ (p.2.2.1 q)), fun c q ↦ ⟨_, p.2.2.2 c q⟩)

/-- The point with given entries depends continuously on them. -/
theorem continuous_entryPoint : Continuous (entryPoint J a) := by
  have h : Continuous fun p : entryDomain J a ↦ p.1.2.2 := by fun_prop
  refine .prodMk (.prodMk (continuous_pi fun b ↦ continuous_gl fun i j ↦
    (continuous_entryMatrix J a b i j).comp continuous_subtype_val)
    (continuous_pi fun q ↦ Units.isEmbedding_val₀.continuous_iff.2
      ((continuous_apply q).comp h.fst)))
    (continuous_pi fun c ↦ continuous_pi fun q ↦ .subtype_mk
      ((continuous_apply q).comp ((continuous_apply c).comp h.snd)) _)

/-- The entries of a point. -/
def entries : C(DiagramPoint w, Entries w) where
  toFun x := (fun b i j ↦ x.1.1 b i j, fun q ↦ x.1.2 q, fun c q ↦ (x.2 c q).1)
  continuous_toFun := by
    refine .prodMk (continuous_pi fun b ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
      DiagramPoint.continuous_entry b i j) (.prodMk (continuous_pi fun q ↦
        Units.continuous_val.comp ((continuous_apply q).comp
          (continuous_snd.comp continuous_fst))) (continuous_pi fun c ↦ continuous_pi fun q ↦
            DiagramPoint.continuous_vector c q))

variable {J}

/-- If the matrices of a point are triangular for the letters in `J`, its entries give them back. -/
theorem entryMatrix_entries {x : DiagramPoint w} (hx : ∀ b ∈ J, x.1.1 b 1 0 = 0)
    (b : Fin w.length) : entryMatrix J a (x.1.1 a 1 0, entries x) b = (x.1.1 b).1 := by
  ext i j
  fin_cases i
  · rfl
  fin_cases j
  · change (if b = a then x.1.1 a 1 0 else if b ∈ J then 0 else x.1.1 b 1 0) = x.1.1 b 1 0
    split_ifs with h h'
    exacts [h ▸ rfl, (hx b h').symm, rfl]
  · rfl

end Entry

/-- On the set where some of the matrices are triangular, the lower left entry of a further matrix
is a coordinate. -/
theorem preservesLocal_entry {R : Type} [Ring R]
    [∀ X : TopCat.{0}, HasDerivedCategory.{v} (TopCat.Sheaf (ModuleCat.{0} R) X)]
    [HasDerivedCategory.{v'} (ModuleCat.{0} R)] {J : Finset (Fin w.length)} {a : Fin w.length}
    (ha : a ∉ J) (T : Closeds (TopCat.of (DiagramPoint w)))
    (hT : ∀ x : DiagramPoint w, x ∈ T ↔ ∀ b ∈ J, x.1.1 b 1 0 = 0) :
    PreservesLocal R (closedIncl T ≫
      TopCat.ofHom ⟨fun x ↦ x.1.1 a 1 0, DiagramPoint.continuous_entry a 1 0⟩) := by
  have hp (p : entryDomain J a) : entryPoint J a p ∈ T := (hT _).2 fun b hb ↦
    (if_neg fun h : b = a ↦ ha (h ▸ hb)).trans (if_pos hb)
  have hx (x : DiagramPoint w) (h : x ∈ T) : (x.1.1 a 1 0, entries x) ∈ entryDomain J a :=
    ⟨fun b ↦ (entryMatrix_entries a ((hT x).1 h) b).symm ▸ (x.1.1 b).det.ne_zero,
      fun q ↦ (x.1.2 q).ne_zero, fun c q ↦ (x.2 c q).2⟩
  exact preservesLocal_of_retract (X := TopCat.of (T : Set (DiagramPoint w))) (Y := TopCat.of ℂ)
    _ (entryDomain J a) (entries.comp ⟨Subtype.val, continuous_subtype_val⟩)
    ⟨fun p ↦ ⟨entryPoint J a p, hp p⟩, (continuous_entryPoint J a).subtype_mk hp⟩
    (fun x ↦ hx x.1 x.2) (fun x ↦ Subtype.ext (Prod.ext (Prod.ext (funext fun b ↦
      Units.ext (entryMatrix_entries a ((hT x.1).1 x.2) b)) (funext fun q ↦ Units.ext rfl)) rfl))
    fun p ↦ if_pos rfl

end FurtherNotions.WebsterWilliamson
