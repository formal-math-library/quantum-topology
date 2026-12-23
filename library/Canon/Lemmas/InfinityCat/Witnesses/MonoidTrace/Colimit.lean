import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Cone
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Units

/-!
# The trace of a monoid is the set of its classes

The cone of the classes of a monoid on its two-sided bar construction is a colimit cone.
-/

open CategoryTheory SSet Simplicial Opposite FoundationalLemmas SimplexCategory.Circle HigherCat

noncomputable section

namespace InfinityCat.MonoidTrace

variable {M : Type} [Monoid M]

/-- A map with ordered fibres on a tuple. -/
theorem tuples_map_map {m n : ℕ} (f : Ass.Hom m n) (j : Fin n) (x : Fin m → M) :
    @Eq M (TypeProd.Hom.map ((tuples M).map f) j fun i _ ↦ x i) ((f.fibre j).map x).prod :=
  congrArg List.prod (List.map_congr_left fun i hi ↦
    fill_of (P := fun i ↦ f.toFinPointed.hom.toFun (some i) = some j) _ ((f.mem_fibre i j).1 hi))

/-- Equal morphisms of families have the same value on a tuple. -/
theorem map_congr {A B : TypeProd} {g g' : A ⟶ B} (h : g = g') (j : Fin B.card)
    (x : ∀ i, A.mem i) : g.map j (fun i _ ↦ x i) = g'.map j fun i _ ↦ x i := by
  subst h
  rfl

variable {Z : TypeProd} (φ : ∀ X, (circleFamily M).obj X ⟶ Z)
  (hφ : ∀ {X Y} (f : X ⟶ Y), (circleFamily M).map f ≫ φ Y = φ X)

include hφ in
/-- A compatible family of maps out of the circles depends on the product of two cells alone, up to
`x y ∼ y x`. -/
theorem map_pair (k : Fin Z.card) (x : Fin 4 → M) :
    (φ (interval 0)).map k (fun i _ ↦ (![x 0, x 1 * x 2 * x 3] : Fin 2 → M) i) =
      (φ (interval 0)).map k fun i _ ↦ (![x 3 * x 0 * x 1, x 2] : Fin 2 → M) i := by
  have h (l : Fin 2) := map_congr (hφ (vertexMap (interval 1) l)) k x
  have hf (l : Fin 2) (j : Fin 2) (x : Fin 4 → M) := tuples_map_map (SimplexCategory.Circle.map
    (m := 1) (n := 3) (DeltaN.doubleMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ l)).toOrderHom) j x
  refine Eq.trans ?_ (((h 0).trans (h 1).symm).trans ?_)
  · refine congrArg ((φ (interval 0)).map k) (funext fun (j : Fin 2) ↦ funext fun _ ↦ ?_)
    refine Eq.trans ?_ (hf 0 j x).symm
    match j with
    | 0 => exact (List.prod_singleton).symm
    | 1 => exact (by simp [mul_assoc] : x 1 * x 2 * x 3 = (List.map x [1, 2, 3]).prod)
  · refine congrArg ((φ (interval 0)).map k) (funext fun (j : Fin 2) ↦ funext fun _ ↦ ?_)
    refine (hf 1 j x).trans ?_
    match j with
    | 0 => exact (by simp [mul_assoc] : (List.map x [3, 0, 1]).prod = x 3 * x 0 * x 1)
    | 1 => exact List.prod_singleton

include hφ in
/-- **A compatible family of maps out of the circles factors through the classes**, in one way. -/
theorem existsUnique_circleLeg_comp (u : FinPtd.of.{1} 1 ⟶ TypeProd.index.obj Z)
    (hu : ∀ X i, (φ X).index i = u 0) :
    ∃! a : classes M ⟶ Z, TypeProd.index.map a = u ∧ ∀ X, circleLeg M _ ≫ a = φ X := by
  let s (c : Classes M) : Fin 2 → M := ![1, c.out]
  have hs (c : Classes M) : (Quot.mk _ ((List.finRange 2).map (s c)).prod : Classes M) = c :=
    (congrArg (Quot.mk _) (by simp [s, List.finRange_succ] :
      ((List.finRange 2).map (s c)).prod = c.out)).trans c.out_eq
  let a : classes M ⟶ Z :=
    { index := u
      map := fun k y ↦ (φ (interval 0)).map k fun i hi ↦
        s (y 0 ((hu _ i).symm.trans hi)) i }
  have key : circleLeg M 2 ≫ a = φ (interval 0) := by
    refine TypeProd.hom_ext (funext fun i ↦ (hu (interval 0) i).symm) fun k x ↦ ?_
    change (φ (interval 0)).map k _ = _
    by_cases hk : u 0 = some k
    · let F (p q : M) : Z.mem k := (φ (interval 0)).map k fun i _ ↦ (![p, q] : Fin 2 → M) i
      have hF (p q : M) : F p q = F 1 (p * q) := by
        have h := (map_pair φ hφ k ![1, p, q, 1]).symm
        simp at h
        exact h
      have hF' (p q : M) : F 1 (p * q) = F 1 (q * p) := by
        have h := map_pair φ hφ k ![1, p, 1, q]
        simp at h
        exact h.trans (hF _ _ |>.trans (congrArg (F 1) (mul_one _)))
      have hq (m : M) : F 1 (Quot.mk _ m : Classes M).out = F 1 m :=
        congrArg (Quot.lift (F 1) (by rintro _ _ ⟨p, q, rfl, rfl⟩; exact hF' p q))
          (Quot.out_eq (Quot.mk _ m : Classes M))
      let y : Fin 2 → M := fun i ↦ x i hk
      refine (hq ((List.finRange 2).map y).prod).trans (((congrArg (F 1)
        (by simp [List.finRange_succ])).trans (hF (y 0) (y 1)).symm).trans
          (congrArg ((φ (interval 0)).map k) (funext fun (i : Fin 2) ↦ funext fun hi ↦ ?_)))
      match i with
      | 0 => rfl
      | 1 => rfl
    · exact congrArg ((φ (interval 0)).map k) (funext fun i ↦ funext fun hi ↦
        absurd ((hu (interval 0) i).symm.trans hi) hk)
  refine ⟨a, ⟨rfl, fun X ↦ ?_⟩, fun b hb ↦ ?_⟩
  · rw [← hφ (vertexMap X 0), ← map_comp_circleLeg' M (vertexMap X 0), Category.assoc]
    exact congrArg _ key
  · have h := (hb.2 (interval 0)).trans key.symm
    have hy {c : classes M ⟶ Z} (k : Fin Z.card) (y : ∀ i, c.index i = some k → Classes M) :
        c.map k y = (circleLeg M 2 ≫ c).map k fun i hi ↦ s (y 0 hi) i :=
      congrArg (c.map k) (funext fun i ↦ funext fun hi ↦ by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (hs _).symm)
    have hc {A : TypeProd} {g g' : A ⟶ Z} (h : g = g') (k : Fin Z.card)
        (x : ∀ i, g.index i = some k → A.mem i) :
        g.map k x = g'.map k fun i hi ↦ x i (h ▸ hi) := by
      subst h
      rfl
    refine TypeProd.hom_ext hb.1 fun k y ↦ ?_
    have h₁ := hc h k fun i hi ↦ s (y 0 hi) i
    have h₂ := hy (c := a) k fun i hi ↦ y i ((congrFun hb.1 i).trans hi)
    exact (hy k y).trans (h₁.trans h₂.symm)

variable (M)

/-- The cone of the classes is a colimit cone. -/
theorem isColimitConeOver_cone : NerveCone.IsColimitConeOver TypeProd.index (cone M) := by
  intro Z g u hg hu
  let t := toPushFamily (circleFamily M) (folding M)
  have hX (X : (DeltaN.{1} 1)ᵒᵖ) (a : classes M ⟶ Z) (ha : TypeProd.index.map a = u) :
      leg M X ≫ a = g X ↔ circleLeg M _ ≫ a = t.app X ≫ g X := by
    rw [← toPushFamily_comp_leg, Category.assoc]
    refine ⟨congrArg _, hom_ext_of_bijective (t.app X) (fun _ ↦ Function.bijective_id) ?_⟩
    exact (TypeProd.index.map_comp _ _).trans ((congrArg _ ha).trans (hu X))
  obtain ⟨a, ⟨ha, haX⟩, hu'⟩ := existsUnique_circleLeg_comp (fun X ↦ t.app X ≫ g X)
    (fun {X Y} f ↦ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g Y) (t.naturality f))).trans
      ((Category.assoc _ _ _).trans (congrArg (t.app X ≫ ·) (hg f)))) u fun X i ↦ by
        have e : TypeProd.index.map (t.app X ≫ g X) = TypeProd.index.map (circleLeg M _) ≫ u :=
          (TypeProd.index.map_comp (t.app X) (g X)).trans ((congrArg (_ ≫ ·) (hu X).symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ u)
              ((TypeProd.index.map_comp _ _).symm.trans
                (congrArg TypeProd.index.map (toPushFamily_comp_leg M X))))))
        exact congrFun e i
  exact ⟨a, ⟨ha, fun X ↦ (hX X a ha).2 (haX X)⟩, fun b hb ↦
    hu' b ⟨hb.1, fun X ↦ (hX X b hb.1).1 (hb.2 X)⟩⟩

/-- **The trace of a monoid in sets is the set of its elements up to `x y ∼ y x`.** -/
theorem isHochschildTrace_cone :
    IsHochschildTrace TypeProd.proj (monoidAlgebra M) (nerveMap (cone M)) where
  isSymmetricMonoidal := TypeProd.isSymmetricMonoidal_proj
  isOperadMap := isOperadMap_monoidAlgebra M
  exists_folding := by
    refine ⟨nerveHomotopy (toPushFamily (circleFamily M) (folding M)), ?_, ?_, ?_, fun x ↦ ?_⟩
    · exact (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ TypeProd.index).trans
        (nerveHomotopy_congr rfl (pushFamily_comp_index _ _) fun _ ↦ HEq.rfl)
    · exact ι₀_nerveHomotopy _
    · exact ι₁_nerveHomotopy _
    · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
      exact Eq.mpr (congrArg (IsCoCartesianEdge TypeProd.proj)
        (component_nerveHomotopy (toPushFamily (circleFamily M) (folding M)) x))
        (isCoCartesianEdge_toPushFamily _ _ x)
  exists_legs := ⟨cone M ⋙ TypeProd.index, rfl, rfl, fun X i h ↦
    nomatch (congrFun (leg_index M X) i).symm.trans h⟩
  isColimitOver := NerveCone.isColimitOver_nerveMap (isColimitConeOver_cone M)

end InfinityCat.MonoidTrace
