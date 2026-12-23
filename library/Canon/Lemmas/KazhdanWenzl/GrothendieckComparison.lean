import Canon.Lemmas.Grothendieck.EquivOfStructureConstants
import Canon.Lemmas.KazhdanWenzl.ReducedLabels

/-!
# Comparing Grothendieck rings through Pieri systems with the same product rule

Two semisimple tensor categories whose simple objects are the objects of Pieri systems with the
labels of `SL_n` have isomorphic Grothendieck rings as soon as the two systems are subject to
the same three rules: adding a column of `n` cells to a label does not change the object, levels
that are not congruent modulo `n` have no morphisms between them, and products of objects of the
systems decompose with the same multiplicities.

* `KazhdanWenzl.PieriSystem.exists_ringEquiv_of_addColumn`: the isomorphism of Grothendieck
  rings, which matches the classes of the objects with equal labels and maps the classes of
  simple objects onto the classes of simple objects.

The labels are used with repetitions: by the first two rules two objects of either system are
isomorphic exactly when their labels have the same reduced diagram
(`KazhdanWenzl.PieriSystem.nonempty_iso_iff_red_eq`), a condition that does not involve the
system.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat

universe w v u v' u'

namespace PieriSystem

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsMultitensor k D] [IsSemisimple D] {D' : Type u'} [Category.{v'} D']
  [Preadditive D'] [Linear k D'] [MonoidalCategory D'] [IsMultitensor k D'] [IsSemisimple D']
  {X : D} {X' : D'} {n : ℕ} [NeZero n]

/-- **Pieri systems with the same rules give isomorphic Grothendieck rings.** Let `D` and `D'`
be semisimple multitensor categories with Pieri systems `P` and `P'` with the labels of `SL_n`,
whose objects are simple and exhaust the simple objects up to isomorphism. Suppose that in both
systems adding a column of `n` cells to a label does not change the object up to isomorphism,
that there are no nonzero morphisms between objects of levels that are not congruent modulo
`n`, and that the class of the product of the objects with labels `l` and `μ` is the
combination of the classes of the objects of the level of the sum, with one family of
multiplicities `N l μ ν` for both systems. Then there is a ring isomorphism between the
Grothendieck rings that maps the class of the object of `P` with a label to the class of the
object of `P'` with the same label, and the set of classes of simple objects onto the set of
classes of simple objects. -/
theorem exists_ringEquiv_of_addColumn (P : PieriSystem k X (YDn n) (YDn.edge n))
    (P' : PieriSystem k X' (YDn n) (YDn.edge n))
    (hT : ∀ (m : ℕ) (l : YDn n m), Simple (P.T m l))
    (hT' : ∀ (m : ℕ) (l : YDn n m), Simple (P'.T m l))
    (hsurj : ∀ Z : D, Simple Z → ∃ (m : ℕ) (l : YDn n m), Nonempty (Z ≅ P.T m l))
    (hsurj' : ∀ Z : D', Simple Z → ∃ (m : ℕ) (l : YDn n m), Nonempty (Z ≅ P'.T m l))
    (hcol : ∀ (m : ℕ) (l : YDn n m), Nonempty (P.T (m + n) l.addColumn ≅ P.T m l))
    (hcol' : ∀ (m : ℕ) (l : YDn n m), Nonempty (P'.T (m + n) l.addColumn ≅ P'.T m l))
    (hfar : ∀ {m m' : ℕ} (l : YDn n m) (l' : YDn n m') (f : P.T m l ⟶ P.T m' l'),
      ¬ m ≡ m' [MOD n] → f = 0)
    (hfar' : ∀ {m m' : ℕ} (l : YDn n m) (l' : YDn n m') (f : P'.T m l ⟶ P'.T m' l'),
      ¬ m ≡ m' [MOD n] → f = 0)
    (N : YoungDiagram → YoungDiagram → YoungDiagram → ℕ)
    (hmul : ∀ (a b : ℕ) (l : YDn n a) (μ : YDn n b),
      (GrothendieckRing.mk (P.T a l ⊗ P.T b μ) : GrothendieckRing D) =
        ∑ ν : YDn n (a + b), N l.1 μ.1 ν.1 • GrothendieckRing.mk (P.T (a + b) ν))
    (hmul' : ∀ (a b : ℕ) (l : YDn n a) (μ : YDn n b),
      (GrothendieckRing.mk (P'.T a l ⊗ P'.T b μ) : GrothendieckRing D') =
        ∑ ν : YDn n (a + b), N l.1 μ.1 ν.1 • GrothendieckRing.mk (P'.T (a + b) ν)) :
    ∃ i : GrothendieckRing D ≃+* GrothendieckRing D',
      (∀ (m : ℕ) (l : YDn n m), i (GrothendieckRing.mk (P.T m l)) =
        GrothendieckRing.mk (P'.T m l)) ∧
      i '' GrothendieckRing.simpleClasses D = GrothendieckRing.simpleClasses D' := by
  classical
  obtain ⟨i, hi, hi'⟩ := GrothendieckRing.exists_ringEquiv_of_forall_iso_iff k
    (fun a : Σ m, YDn n m => P.T a.1 a.2) (fun a : Σ m, YDn n m => P'.T a.1 a.2)
    (fun a => hT a.1 a.2) (fun a => hT' a.1 a.2)
    (fun a b => by
      rw [P.nonempty_iso_iff_red_eq hcol hfar, P'.nonempty_iso_iff_red_eq hcol' hfar'])
    (fun Z hZ => by
      obtain ⟨m, l, h⟩ := hsurj Z hZ
      exact ⟨⟨m, l⟩, h⟩)
    (fun Z hZ => by
      obtain ⟨m, l, h⟩ := hsurj' Z hZ
      exact ⟨⟨m, l⟩, h⟩)
    (fun a b => by
      refine ⟨∑ ν : YDn n (a.1 + b.1),
        Finsupp.single (⟨a.1 + b.1, ν⟩ : Σ m, YDn n m) (N a.2.1 b.2.1 ν.1 : ℤ), ?_, ?_⟩
      · rw [hmul a.1 b.1 a.2 b.2, ← Finsupp.sum_finsetSum_index (by simp)
          (by intro c m₁ m₂; rw [add_smul])]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finsupp.sum_single_index (by simp), natCast_zsmul]
      · rw [hmul' a.1 b.1 a.2 b.2, ← Finsupp.sum_finsetSum_index (by simp)
          (by intro c m₁ m₂; rw [add_smul])]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finsupp.sum_single_index (by simp), natCast_zsmul])
  exact ⟨i, fun m l => hi ⟨m, l⟩, hi'⟩

end PieriSystem

end KazhdanWenzl
