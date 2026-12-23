import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedNerve
import Mathlib.AlgebraicTopology.SimplicialObject.II

/-!
# The bar construction is cofinal among bipointed finite sets

The cuts of the ordinals `⦋k⦌`, that is their downward closed subsets, form finite sets with two
marked elements, the empty cut and the full one.  This gives a functor from the opposite of the
simplex category to finite sets with two distinct marked points.  We show that all its categories
of structured arrows have weakly contractible nerves, so that its nerve is cofinal.

A structured arrow out of a set `S` is an ordinal `⦋k⦌` with a cut for every unmarked element of
`S`.  Adding a greatest element to the ordinal, outside every proper cut, is natural and maps
both to the identity and to the ordinal `⦋0⦌` with all proper cuts empty.

This is the combinatorial step by which relative tensor products over a commutative algebra are
computed by the bar construction (Lurie, Higher Algebra, proof of Theorem 4.5.2.1).

## Main results

* `InfinityCat.BipointedFin.isWeakEquivalence_nerve_structuredArrow_cuts`
* `InfinityCat.BipointedFin.isCofinal_nerveMap_cuts`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace InfinityCat

/-- A skeleton of the category of finite sets with two distinct marked points: the object with
`n` unmarked elements has underlying set `Fin (n + 2)`, marked at the first and the last
element. -/
structure BipointedFin where
  /-- The number of unmarked elements. -/
  card : ℕ

namespace BipointedFin

/-- A map of bipointed finite sets. -/
@[ext]
structure Hom (S T : BipointedFin) where
  /-- The underlying map. -/
  toFun : Fin (S.card + 2) → Fin (T.card + 2)
  /-- The first marked point is preserved. -/
  map_zero : toFun 0 = 0
  /-- The second marked point is preserved. -/
  map_last : toFun (Fin.last _) = Fin.last _

/-- The category of bipointed finite sets. -/
instance : SmallCategory BipointedFin where
  Hom := Hom
  id _ := ⟨fun x ↦ x, rfl, rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, by simp [f.map_zero, g.map_zero],
    by simp [f.map_last, g.map_last]⟩

/-- A map of bipointed sets is determined by the underlying map. -/
theorem hom_ext {S T : BipointedFin} {f g : S ⟶ T} (h : f.toFun = g.toFun) : f = g :=
  Hom.ext h

/-- The cuts of an ordinal: a map of ordinals acts by inverse images. -/
def cuts : SimplexCategoryᵒᵖ ⥤ BipointedFin where
  obj k := ⟨k.unop.len⟩
  map f := ⟨SimplexCategory.II.map' f.unop.toOrderHom, SimplexCategory.II.map'_zero _,
    SimplexCategory.II.map'_last _⟩
  map_id _ := hom_ext (funext fun x ↦ SimplexCategory.II.map'_id x)
  map_comp f g := hom_ext (funext fun x ↦
    (SimplexCategory.II.map'_map' g.unop.toOrderHom f.unop.toOrderHom x).symm)

section Galois

variable {k l : ℕ} (f : Fin (k + 1) →o Fin (l + 1)) (x : Fin (l + 2))

/-- The cut `map' f x` is below `i` exactly when `x` is below the image of `i`. -/
theorem map'_le_castSucc_iff (i : Fin (k + 1)) :
    SimplexCategory.II.map' f x ≤ i.castSucc ↔ x ≤ (f i).castSucc := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ | hy := Fin.eq_castSucc_or_eq_last (SimplexCategory.II.map' f x)
    · rw [hy, Fin.castSucc_le_castSucc_iff] at h
      exact ((SimplexCategory.II.map'_eq_castSucc_iff f x y).1 hy).1.trans
        (Fin.castSucc_le_castSucc_iff.2 (f.monotone h))
    · rw [hy] at h
      exact absurd (Fin.last_le_iff.1 h) i.castSucc_ne_last
  · intro h
    exact Finset.min'_le _ _ ((SimplexCategory.II.castSucc_mem_finset_iff f x i).2 h)

end Galois

/-- Two cuts of an ordinal below the same elements are equal. -/
theorem cut_ext {k : ℕ} {x y : Fin (k + 2)}
    (h : ∀ i : Fin (k + 1), x ≤ i.castSucc ↔ y ≤ i.castSucc) : x = y := by
  apply le_antisymm
  · obtain ⟨b, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last y
    exacts [(h b).2 le_rfl, Fin.le_last _]
  · obtain ⟨a, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last x
    exacts [(h a).1 le_rfl, Fin.le_last _]

section Contraction

variable {S : BipointedFin}

/-- Monotone extension of a map of ordinals by new greatest elements. -/
def extendTop {k l : ℕ} (f : Fin (k + 1) →o Fin (l + 1)) : Fin (k + 2) →o Fin (l + 2) where
  toFun := Fin.lastCases (Fin.last _) fun i ↦ (f i).castSucc
  monotone' a b h := by
    induction b using Fin.lastCases with
    | last => simp [Fin.le_last]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd (Fin.last_le_iff.1 h) b.castSucc_ne_last
      | cast a => simpa using f.monotone (Fin.castSucc_le_castSucc_iff.1 h)

/-- On the old elements the extension is the map. -/
@[simp]
theorem extendTop_castSucc {k l : ℕ} (f : Fin (k + 1) →o Fin (l + 1)) (i : Fin (k + 1)) :
    extendTop f i.castSucc = (f i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (l + 2)) (last := Fin.last (l + 1)) (cast := fun i ↦ (f i).castSucc) i

/-- The new greatest element goes to the new greatest element. -/
@[simp]
theorem extendTop_last {k l : ℕ} (f : Fin (k + 1) →o Fin (l + 1)) :
    extendTop f (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (l + 2)) (last := Fin.last (l + 1)) (cast := fun i ↦ (f i).castSucc)

/-- A cut as a cut of the ordinal with one more greatest element, which stays outside it unless
the cut is marked as full. -/
def liftCut {k : ℕ} (s : Fin (S.card + 2)) (c : Fin (k + 2)) : Fin (k + 3) :=
  if s = Fin.last _ then Fin.last _ else c.castSucc

/-- A lifted cut restricts to the cut. -/
theorem map'_castSucc_liftCut {k : ℕ} (s : Fin (S.card + 2)) (c : Fin (k + 2))
    (hc : s = Fin.last _ → c = Fin.last _) :
    SimplexCategory.II.map' ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ (liftCut s c) = c := by
  refine cut_ext fun i ↦ ?_
  rw [map'_le_castSucc_iff]
  unfold liftCut
  split_ifs with h
  · simp [hc h, Fin.last_le_iff, Fin.castSucc_ne_last]
  · exact Fin.castSucc_le_castSucc_iff

/-- Lifting cuts commutes with inverse images. -/
theorem map'_extendTop_liftCut {k l : ℕ} (f : Fin (k + 1) →o Fin (l + 1)) (s : Fin (S.card + 2))
    (c : Fin (l + 2)) :
    SimplexCategory.II.map' (extendTop f) (liftCut s c) =
      liftCut s (SimplexCategory.II.map' f c) := by
  refine cut_ext fun i ↦ ?_
  rw [map'_le_castSucc_iff]
  unfold liftCut
  split_ifs with h
  · simp [Fin.last_le_iff, Fin.castSucc_ne_last]
  · induction i using Fin.lastCases with
    | last => simp [Fin.le_last]
    | cast i => simp [map'_le_castSucc_iff]

/-- The structured arrow with one more greatest element. -/
def topArrow (A : StructuredArrow S cuts) : StructuredArrow S cuts :=
  StructuredArrow.mk (Y := op ⦋A.right.unop.len + 1⦌)
    ⟨fun s ↦ liftCut s (A.hom.toFun s), by
      have h0 : (0 : Fin (S.card + 2)) ≠ Fin.last _ := (Fin.last_pos).ne
      simp only [liftCut, if_neg h0, A.hom.map_zero]
      rfl, if_pos rfl⟩

/-- A map of structured arrows respects the cuts. -/
theorem hom_toFun {A B : StructuredArrow S cuts} (f : A ⟶ B) (s : Fin (S.card + 2)) :
    SimplexCategory.II.map' f.right.unop.toOrderHom (A.hom.toFun s) = B.hom.toFun s :=
  congrFun (congrArg Hom.toFun (StructuredArrow.w f)) s

/-- The number of elements of the ordinal of a structured arrow, less one. -/
abbrev rank (A : StructuredArrow S cuts) : ℕ := A.right.unop.len

/-- A monotone map of ordinals respecting the cuts is a map of structured arrows. -/
def arrowHom {A B : StructuredArrow S cuts} (f : Fin (rank B + 1) →o Fin (rank A + 1))
    (h : ∀ s, SimplexCategory.II.map' f (A.hom.toFun s) = B.hom.toFun s) : A ⟶ B :=
  StructuredArrow.homMk (Quiver.Hom.op (SimplexCategory.Hom.mk f : B.right.unop ⟶ A.right.unop))
    (hom_ext (funext h))

/-- A map of structured arrows is determined by the map of ordinals. -/
theorem arrow_ext {A B : StructuredArrow S cuts} {f g : A ⟶ B}
    (h : ∀ i, f.right.unop.toOrderHom i = g.right.unop.toOrderHom i) : f = g :=
  StructuredArrow.ext _ _
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))))

/-- Adding a greatest element is a functor on structured arrows. -/
def topFunctor : StructuredArrow S cuts ⥤ StructuredArrow S cuts where
  obj := topArrow
  map {A B} f := arrowHom (A := topArrow A) (B := topArrow B)
    (extendTop f.right.unop.toOrderHom) fun s ↦
      (map'_extendTop_liftCut (S := S) f.right.unop.toOrderHom s _).trans
        (congrArg (liftCut s) (hom_toFun f s))
  map_id A := arrow_ext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact extendTop_last _
    | cast i => exact extendTop_castSucc _ i
  map_comp {A B C} f g := arrow_ext fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      exact (extendTop_last _).trans
        ((congrArg (extendTop f.right.unop.toOrderHom) (extendTop_last _)).trans
          (extendTop_last _)).symm
    | cast i =>
      exact (extendTop_castSucc _ i).trans
        ((congrArg (extendTop f.right.unop.toOrderHom) (extendTop_castSucc _ i)).trans
          (extendTop_castSucc _ _)).symm

/-- Forgetting the greatest element. -/
def topFunctorToId : topFunctor (S := S) ⟶ 𝟭 _ where
  app A := arrowHom (A := topArrow A) (B := A)
    ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩
    fun s ↦ map'_castSucc_liftCut (S := S) s _ fun h ↦ h ▸ A.hom.map_last
  naturality _ _ _ := arrow_ext fun i ↦ extendTop_castSucc _ i

/-- The point with all proper cuts empty. -/
def pointArrow (S : BipointedFin) : StructuredArrow S cuts :=
  StructuredArrow.mk (Y := op ⦋0⦌)
    ⟨fun s ↦ if s = Fin.last _ then Fin.last _ else 0, if_neg Fin.last_pos.ne, if_pos rfl⟩

/-- In the extended ordinal the greatest element is outside all proper cuts. -/
theorem map'_last_liftCut {k : ℕ} (s : Fin (S.card + 2)) (c : Fin (k + 2)) :
    SimplexCategory.II.map' (OrderHom.const (Fin 1) (Fin.last (k + 1))) (liftCut s c) =
      if s = Fin.last _ then Fin.last _ else 0 := by
  refine cut_ext fun i ↦ ?_
  rw [map'_le_castSucc_iff, OrderHom.const_coe_coe, Function.const_apply]
  unfold liftCut
  obtain rfl : i = 0 := Fin.eq_zero i
  split_ifs with h
  · simp [Fin.last_le_iff, Fin.castSucc_ne_last]
  · exact iff_of_true (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)) (Fin.zero_le _)

/-- The greatest element, as a map to the point. -/
def topFunctorToPoint : topFunctor (S := S) ⟶ (Functor.const _).obj (pointArrow S) where
  app A := arrowHom (A := topArrow A) (B := pointArrow S)
    (OrderHom.const (Fin 1) (Fin.last _)) fun s ↦ map'_last_liftCut s _
  naturality _ _ _ := arrow_ext fun _ ↦ extendTop_last _

end Contraction

/-- The categories of structured arrows to the cuts have weakly contractible nerves. -/
theorem isWeakEquivalence_nerve_structuredArrow_cuts (S : BipointedFin) :
    Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow S cuts))) :=
  Canon.isWeakEquivalence_terminalFrom_nerve_of_natTrans topFunctor (pointArrow S) topFunctorToId
    topFunctorToPoint

/-- The cuts of ordinals are cofinal among bipointed finite sets, in every universe. -/
theorem isCofinal_nerveMap_cuts :
    IsCofinal (SSet.uliftFunctor.{u, 0}.map (nerveMap cuts)) :=
  (Export.isCofinal_iff_o _).2 (by
    simpa using SSet.isCofinal_uliftFunctor_nerveMap_comp cuts
      isWeakEquivalence_nerve_structuredArrow_cuts (𝟙 _))

end BipointedFin

end InfinityCat
