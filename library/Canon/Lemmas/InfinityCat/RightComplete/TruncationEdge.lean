import Canon.Lemmas.InfinityCat.DerivedCategory.TStructure
import Canon.Lemmas.InfinityCat.RightComplete.Cover
import Canon.Lemmas.InfinityCat.RightComplete.CoverTowers
import Canon.Lemmas.InfinityCat.RightComplete.Restriction
import Canon.Lemmas.InfinityCat.TStructureDegrees
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Covers are the truncation edges of the derived infinity-category

When cofibres are mapping cones and the category is stable, shifts move the bounds of cohomology,
so the parts of the t-structure in given degrees are those bounds, and an edge is the cover of its
target by a truncation exactly when its cone has no cohomology in the degrees of the cover.

## Main results

* `InfinityCat.RightCompleteness.isTruncationEdge_iff_cover`
* `InfinityCat.RightCompleteness.coverTowers_eq`,
  `InfinityCat.RightCompleteness.rightCompletion_eq`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.RightCompleteness

open DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Isomorphic objects have isomorphic cohomology. -/
theorem nonempty_complexOf_homology_iso {x y : (derivedInfinityCategory A) _⦋0⦌}
    (h : Nonempty (hoObj x ≅ hoObj y)) (i : ℤ) :
    Nonempty ((complexOf x).homology i ≅ (complexOf y).homology i) :=
  ⟨homologyReindexIso _ i (-i) rfl ≪≫ (nonempty_homology_iso h (-i)).some ≪≫
    (homologyReindexIso _ i (-i) rfl).symm⟩

/-- Iterated suspension lowers the bounds of cohomology. -/
theorem isLE_and_isGE_iff_of_isIteratedSuspension (hA : HasConeCofibres A) {m : ℕ}
    {x y : (derivedInfinityCategory A) _⦋0⦌}
    (h : IsIteratedSuspension (derivedInfinityCategory A) m x y) (j : ℤ) :
    ((complexOf y).IsLE j ↔ (complexOf x).IsLE (j + m)) ∧
      ((complexOf y).IsGE j ↔ (complexOf x).IsGE (j + m)) := by
  induction m generalizing x with
  | zero =>
    have hi := nonempty_complexOf_homology_iso (x := x) (y := y) h
    rw [Nat.cast_zero, add_zero]
    exact ⟨(isLE_iff_of_homology_iso hi j).symm, (isGE_iff_of_homology_iso hi j).symm⟩
  | succ m ih =>
    obtain ⟨z, hz, hzy⟩ := h
    obtain ⟨h₁, h₂⟩ := ih hzy
    exact ⟨h₁.trans (isLE_complexOf_iff_of_isSuspension hA hz (by push_cast; omega)),
      h₂.trans (isGE_complexOf_iff_of_isSuspension hA hz (by push_cast; omega))⟩

/-- Shifting by `n` lowers the bounds of cohomology by `n`. -/
theorem isLE_and_isGE_iff_of_isShift (hA : HasConeCofibres A) {n : ℤ}
    {x y : (derivedInfinityCategory A) _⦋0⦌} (h : IsShift (derivedInfinityCategory A) n x y) :
    ((complexOf y).IsLE 0 ↔ (complexOf x).IsLE n) ∧
      ((complexOf y).IsGE 0 ↔ (complexOf x).IsGE n) := by
  match n, h with
  | .ofNat m, h =>
    have := isLE_and_isGE_iff_of_isIteratedSuspension hA h 0
    rwa [zero_add] at this
  | .negSucc m, h =>
    have := isLE_and_isGE_iff_of_isIteratedSuspension hA h (Int.negSucc m)
    rw [show Int.negSucc m + ((m + 1 : ℕ) : ℤ) = 0 by omega] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- Every object has shifts. -/
theorem exists_isShift (hC : IsStableCategory (derivedInfinityCategory A)) (n : ℤ)
    (x : (derivedInfinityCategory A) _⦋0⦌) : ∃ y, IsShift (derivedInfinityCategory A) n x y := by
  have hsrc : ∀ (m : ℕ) (x : (derivedInfinityCategory A) _⦋0⦌),
      ∃ y, IsIteratedSuspension (derivedInfinityCategory A) m x y := fun m => by
    induction m with
    | zero => exact fun x => ⟨x, ⟨Iso.refl _⟩⟩
    | succ m ih =>
      intro x
      obtain ⟨z, hz⟩ := exists_isSuspension hC x
      obtain ⟨y, hy⟩ := ih z
      exact ⟨y, z, hz, hy⟩
  have htgt : ∀ (m : ℕ) (y : (derivedInfinityCategory A) _⦋0⦌),
      ∃ x, IsIteratedSuspension (derivedInfinityCategory A) m x y := fun m => by
    induction m with
    | zero => exact fun y => ⟨y, ⟨Iso.refl _⟩⟩
    | succ m ih =>
      intro y
      obtain ⟨z, hz⟩ := ih y
      obtain ⟨x, hx⟩ := exists_isSuspension_to hC z
      exact ⟨x, z, hx, hz⟩
  match n with
  | .ofNat m => exact hsrc m x
  | .negSucc m => exact htgt (m + 1) x

variable (hA : HasConeCofibres A) (hC : IsStableCategory (derivedInfinityCategory A))

include hA hC

/-- The part in degrees at most `n` is bounded above by `n`. -/
theorem mem_connectiveFrom_iff (x : (derivedInfinityCategory A) _⦋0⦌) (n : ℤ) :
    x ∈ connectiveFrom (derivedInfinityCategory A) (derivedGE A 0) (-n) ↔
      (complexOf x).IsLE n := by
  rw [mem_connectiveFrom_neg_iff]
  refine ⟨fun ⟨y, hy, h⟩ =>
    (isLE_and_isGE_iff_of_isShift hA h).1.1 ((mem_derivedGE_iff y 0 0 neg_zero).1 hy), fun hx => ?_⟩
  obtain ⟨y, h⟩ := exists_isShift hC n x
  exact ⟨y, (mem_derivedGE_iff y 0 0 neg_zero).2
    ((isLE_and_isGE_iff_of_isShift hA h).1.2 hx), h⟩

/-- The part in degrees at least `n` is bounded below by `n`. -/
theorem mem_coconnectiveUpTo_iff (x : (derivedInfinityCategory A) _⦋0⦌) (n : ℤ) :
    x ∈ coconnectiveUpTo (derivedInfinityCategory A) (derivedLE A 0) (-n) ↔
      (complexOf x).IsGE n := by
  rw [mem_coconnectiveUpTo_neg_iff]
  refine ⟨fun ⟨y, hy, h⟩ =>
    (isLE_and_isGE_iff_of_isShift hA h).2.1 ((mem_derivedLE_iff y 0 0 neg_zero).1 hy), fun hx => ?_⟩
  obtain ⟨y, h⟩ := exists_isShift hC n x
  exact ⟨y, (mem_derivedLE_iff y 0 0 neg_zero).2
    ((isLE_and_isGE_iff_of_isShift hA h).2.2 hx), h⟩

/-- **The truncation edges are the covers.** -/
theorem isTruncationEdge_iff_cover (k : ℤ) (e : Δ[1] ⟶ derivedInfinityCategory A) :
    IsTruncationEdge (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) k e ↔
      Cover A k (SSet.yonedaEquiv e) := by
  have htop : ∀ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ derivedInfinityCategory A,
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ z) =
        z.app _ (unitSquareEdge 0 0 1 0).edge := fun z =>
    congrArg (z.app (op ⦋1⦌)) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  constructor
  · rintro ⟨F, ⟨hz, hpo⟩, rfl, h₀₀, h₁₁⟩
    let g := (unitSquareEdge 0 0 1 0).map (homOfVertex F)
    obtain ⟨φ, hφ⟩ := exists_eq_chainEdge g
    obtain ⟨z, hg, hz', hpo', hiso⟩ := hA g φ hφ
    obtain ⟨i⟩ := nonempty_iso_corner_of_isPushoutSquare hz hz' hg hpo hpo'
    have := (mem_connectiveFrom_iff hA hC _ k).1 h₀₀
    have hcone : (CochainComplex.mappingCone φ).IsGE (k + 1) := by
      rw [← isGE_iff_of_homology_iso hiso,
        ← isGE_iff_of_homology_iso fun j => nonempty_complexOf_homology_iso ⟨i⟩ j]
      exact (mem_coconnectiveUpTo_iff hA hC _ (k + 1)).1 h₁₁
    rw [htop, show (homOfVertex F).app _ (unitSquareEdge 0 0 1 0).edge = g.edge from rfl,
      cover_iff]
    exact ⟨(mem_connectiveFrom_iff hA hC _ k).1 h₀₀, fun j hj => (isIso_homologyAt_iff g hφ j).2
      (CochainComplex.isIso_homologyMap_of_isGE_mappingCone φ (k + 1) j (by omega))⟩
  · intro h
    let g := Edge.mk (X := derivedInfinityCategory A) (SSet.yonedaEquiv e) rfl rfl
    obtain ⟨φ, hφ⟩ := exists_eq_chainEdge g
    obtain ⟨hx, hiso'⟩ := (cover_iff k g).1 h
    obtain ⟨z, hg, hz, hpo, hiso⟩ := hA g φ hφ
    have hh₀ : z.app (op ⦋0⦌) (unitSquareVertex 0 0) = (derivedInfinityCategory A).δ 1 g.edge :=
      (((unitSquareEdge 0 0 1 0).map z).src_eq).symm.trans (congrArg _ hg)
    refine ⟨diagramVertex z, ?_⟩
    simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
    refine ⟨⟨hz, hpo⟩, SSet.yonedaEquiv.injective ((htop z).trans hg), ?_, ?_⟩
    · rw [mem_connectiveFrom_iff hA hC, hh₀]
      exact hx
    · rw [mem_coconnectiveUpTo_iff hA hC, isGE_iff_of_homology_iso hiso]
      have : (complexOf ((derivedInfinityCategory A).δ 1 (SSet.yonedaEquiv e))).IsLE k := hx
      exact CochainComplex.isGE_mappingCone φ k (k + 1) rfl
        fun j hj => (isIso_homologyAt_iff g hφ j).1 (hiso' j hj)

/-- The towers of covers with a last term. -/
theorem coverTowers_eq :
    coverTowers (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) =
      fullSubcomplex _ {G | IsCoverTower (Cover A) (homOfVertex G)} := by
  refine congrArg (fullSubcomplex _) (Set.ext fun G => ?_)
  simp only [Set.mem_ofPred_eq, isTruncationEdge_iff_cover hA hC, SSet.yonedaEquiv_comp,
    orderEdge, Equiv.apply_symm_apply]
  exact Iff.rfl

/-- The towers on the integers. -/
theorem rightCompletion_eq :
    rightCompletion (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) =
      fullSubcomplex _ {G | IsLevelTower (Cover A) (homOfVertex G)} := by
  refine congrArg (fullSubcomplex _) (Set.ext fun G => ?_)
  simp only [Set.mem_ofPred_eq, isTruncationEdge_iff_cover hA hC, SSet.yonedaEquiv_comp,
    orderEdge, Equiv.apply_symm_apply]
  exact Iff.rfl

end InfinityCat.RightCompleteness

end
