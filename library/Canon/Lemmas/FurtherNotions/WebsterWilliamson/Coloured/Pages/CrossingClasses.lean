import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.CellClasses

/-!
# Classes on the closed substacks of the pieces of the weight filtration

Let the first columns of the square blocks of a coloured diagram be split off, for given levels of
the letters. The cohomology classes of the closed substack where these columns vanish are the ones
of the web for the levels. Both have inverse images on the open cell where the minors for the first
columns are invertible, and these agree.

## Main definitions

* `WebsterWilliamson.levelToKernel I k`: the map from the cell to the web where the first columns
  are split off.
* `WebsterWilliamson.levelClass I F ℓ b m`: the classes on the closed substack as classes of the web
  for the levels.

## Main results

* `WebsterWilliamson.closedPull_levelToKernel`: the inverse images on the cell.
-/

universe w

open CategoryTheory Abelian StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts FurtherNotions.WebsterWilliamson Soergel Braid.BraidGroup

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} (I : Levels μ w)

variable (μ w) in
theorem injective_letterCorner_left :
    Function.Injective fun t ↦ (colouredWeb μ w).left (letterCorner μ w t).vertex :=
  injective_letterMiddle

theorem col_notMem_range_row (t : Fin w.length) (j : Fin (letterSize μ w t)) (hj : (j : ℕ) < I t) :
    (letterCorner μ w t).col j ∉ Set.range (letterCorner μ w t).row :=
  letterCorner_col_notMem t j (hj.trans_le (Nat.lt_succ_iff.1 (I t).2))

variable (k : Type) [Field k]

/-- The open substack where the entries outside of the first rows have no common zero. -/
abbrev crossingNonzero : OpenPart ((levelCrossing I).stack k) :=
  Web.nonzeroPart (Web.isBlockUnion_crossingEntries (I := fun t ↦ (I t : ℕ))
    (injective_letterCorner μ w) (injective_letterCorner_left μ w)) k

theorem respectsClosed_fromCrossing :
    ((Web.fromCrossing (letterCorner μ w) fun t ↦ (I t : ℕ)).map k).RespectsClosed
      (crossingNonzero I k) (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) := by
  rw [Web.levelOpen_one]
  refine fun A _ _ x hx ↦ top_le_iff.1 (Eq.trans_le (Eq.symm hx) (Ideal.span_mono ?_))
  rintro _ ⟨a, p, hp, rfl⟩
  exact ⟨a, p, Web.kernelEntries_subset (col_notMem_range_row I) a hp, rfl⟩

/-- The map from the cell to the web where the first columns are split off on the right. -/
def crossingToKernel : Map ((crossingCut I).cell k)
    ((Web.kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) :=
  ((Web.fromCrossing (letterCorner μ w) fun t ↦ (I t : ℕ)).map k).comp
    ((crossingCut I).entry k).openPart.inclusion

/-- The map from the cell where all strands are divided. -/
def levelToKernel : Map ((levelCut I).cell k)
    ((Web.kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) :=
  ((toKernelWeb I).map k).comp ((levelCut I).entry k).openPart.inclusion

lemma isSmooth_crossingToKernel : (crossingToKernel I k).IsSmooth :=
  Map.IsSmooth.comp (Web.isSmooth_fromRefined _ _ k) (OpenPart.isSmooth_inclusion _)

lemma isSmooth_levelToKernel : (levelToKernel I k).IsSmooth :=
  Map.IsSmooth.comp ((toKernelWeb I).isSmooth_map k Function.injective_id fun _ _ _ h ↦ h)
    (OpenPart.isSmooth_inclusion _)

lemma isSmooth_crossingMap : (crossingMap I k).IsSmooth :=
  Map.IsSmooth.comp (isEquivalence_crossingToLevel I k).isSmooth
    (crossingCut I).isAffineBundle_elimination.isSmooth

lemma isSmooth_cellToCrossing : (cellToCrossing I k).IsSmooth :=
  (crossingCut I).isSmooth_cellMap (levelCut I) _
    ((toCrossing I).isSmooth_map k Function.injective_id fun _ _ _ h ↦ h)

theorem crossingToKernel_comp_cellToCrossing :
    (crossingToKernel I k).comp (cellToCrossing I k) = levelToKernel I k :=
  (crossingCut I).comp_cellMap (levelCut I) (toCrossing I) (fun _ ↦ rfl) k
    (g := Web.fromCrossing (letterCorner μ w) fun t ↦ (I t : ℕ)) (g' := toKernelWeb I) rfl

theorem respectsClosed_crossingToKernel : (crossingToKernel I k).RespectsClosed
    (openPreimage ((crossingCut I).entry k).openPart.inclusion (crossingNonzero I k))
      (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) :=
  fun _ _ _ _ ↦ respectsClosed_fromCrossing I k _ _

section Cohomology

variable {k} [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] (b : ℤ)
  (m : ℕ)

theorem bijective_closedPull_crossingToKernel : Function.Bijective (closedPull F ℓ
    (isSmooth_crossingToKernel I k) (respectsClosed_crossingToKernel I k) b m) :=
  bijective_closedPull_comp rfl (Web.bijective_closedPull_fromCrossing _
      (injective_letterCorner_left μ w) letterCorner_left_ne_right (col_notMem_range_row I)
        (fun t j hj ↦ letterCorner_vertex_eq_iff t j (hj.trans_le (Nat.lt_succ_iff.1 (I t).2)))
          (respectsClosed_fromCrossing I k) b m)
    ((crossingCut I).bijective_closedPull _ b m fun _ _ _ hi hj ↦
      (Web.mem_crossingEntries_iff injective_letterMiddle).2 ⟨hi, hj⟩) _ _

theorem bijective_restrictPull_crossingMap : Function.Bijective
    (restrictPull F ℓ (isSmooth_crossingMap I k) (openPreimage
      ((crossingCut I).entry k).openPart.inclusion (crossingNonzero I k)) b m) :=
  bijective_restrictPull_comp (isEquivalence_crossingToLevel I k).isAffineBundle
    ((crossingCut I).bijective_restrictPull (Web.isBlockUnion_crossingEntries
      (injective_letterCorner μ w) (injective_letterCorner_left μ w)) b m
        (fun _ ↦ disjoint_compl_left)
      (fun _ _ _ ↦ Web.mem_crossingEntries_iff injective_letterMiddle) fun _ _ _ _ ↦ .rfl) _

variable (F ℓ) in
/-- The classes on the closed substack where the first columns of the square blocks are zero are the
classes of the web for the levels. -/
def levelClass : ClosedClass F ℓ (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) b m
    ≃ₗ[ℤ_[ℓ]] Ext (C := Sheaf (etaleTopology ((LevelWebs.closed.web I).stack k) F)
      (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf ((LevelWebs.closed.web I).stack k) F ℓ)
        (constantSheaf F ℓ ∅ b) m :=
  closedEquiv (bijective_closedPull_crossingToKernel I b m)
    (bijective_restrictPull_crossingMap I b m)

theorem restrictPull_levelClass (x : ClosedClass F ℓ (levelOpen k (injective_letterCorner μ w) 1
      (fun t ↦ I t) 1) b m) : restrictPull F ℓ (isSmooth_crossingMap I k) (openPreimage
        ((crossingCut I).entry k).openPart.inclusion (crossingNonzero I k)) b m
          (levelClass I F ℓ b m x) = closedPull F ℓ (isSmooth_crossingToKernel I k)
            (respectsClosed_crossingToKernel I k) b m x :=
  restrictPull_closedEquiv _ _ x

theorem bijective_restrictPull_levelCut : Function.Bijective (restrictPull F ℓ
    (levelCut I).isAffineBundle_elimination.isSmooth (openPreimage (levelToKernel I k)
      (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1)) b m) :=
  (levelCut I).bijective_restrictPull (Web.isBlockUnion_flags _) b m
    (Web.disjoint_levelColumns injective_letterMiddle (col_notMem_range_row I))
    (fun _ _ _ ↦ Web.mem_kernelEntries_iff injective_letterMiddle) fun _ _ _ x ↦
      Web.mem_openPreimage_levelOpen (injective_letterCorner μ w) (f := toKernelWeb I)
        (fun a _ ↦ ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ ↦ h ▸ h'⟩) x

/-- The classes of the web for the levels, on the cell where all strands are divided. -/
theorem closedPull_levelToKernel (x : ClosedClass F ℓ (levelOpen k (injective_letterCorner μ w) 1
      (fun t ↦ I t) 1) b m) : closedPull F ℓ (isSmooth_levelToKernel I k)
        (respectsClosed_openPreimage _ _) b m x =
      restrictPull F ℓ (isSmooth_levelMap I k) (openPreimage (levelToKernel I k)
        (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1)) b m
          (levelClass I F ℓ b m x) := by
  have h₀ := (respectsClosed_crossingToKernel I k).comp
    (respectsClosed_openPreimage (cellToCrossing I k) _) (crossingToKernel_comp_cellToCrossing I k)
  have h₁ := closedPull_eq_restrictPull_comp (crossingToKernel_comp_cellToCrossing I k)
    (crossingMap_comp_cellToCrossing I k) (isSmooth_cellToCrossing I k) (isSmooth_levelToKernel I k)
      (isSmooth_levelMap I k) (respectsClosed_openPreimage _ _) h₀ (restrictPull_levelClass I b m x)
  exact closedPull_eq_restrictPull (fun _ _ _ ↦ h₀ _) (bijective_restrictPull_levelCut I b m).2
    ((levelCut I).bijective_restrictPull (Web.isBlockUnion_flags _) b m
      (fun _ ↦ disjoint_compl_left)
      (fun _ _ _ ↦ Web.mem_crossingEntries_iff injective_letterMiddle) fun _ _ _ x ↦
        Web.IsCut.mem_openPreimage_cellMap (f := toCrossing I)
          (fun a _ ↦ ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ ↦ h ▸ h'⟩) x).1 _ _ h₁

end Cohomology

end WebsterWilliamson
