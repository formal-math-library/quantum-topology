/-
The moments of labelled parts as values of parallel copies.
-/
import Canon.Lemmas.LMOV.Assembly.Copies
import Canon.Lemmas.LMOV.Assembly.LinkBounds
import Canon.Lemmas.LMOV.Cable.Moments
import Mathlib.Data.Nat.Nth

/-!
# Labelled parts as parallel copies

Parts labelled `0, …, l - 1`, each on a component, become parallel copies of the components of a
labelled word; the value of a set of copies with decorations at the cycles of their sizes is the
moment of that set of parts in the family of values at the idempotents of the shapes.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.partCopies`: the parallel copies of labelled parts.
* `LMOV.Assembly.value_partCopies`: their values.
* `LMOV.Assembly.cumulant_partCopies`: their cumulant.
-/

noncomputable section

namespace LMOV.Assembly

open Finset Homfly Cumulant Congruence Configuration SymmetricFunction HeckeAlgebraB
  HeckeAlgebraB.ContentRep YoungDiagram

variable {k l : ℕ} (comp : ℕ → Fin k)

/-- The class of the copy of the part `x`: its component and its rank among the parts there. -/
def copyClass (x : ℕ) : ℕ :=
  Nat.pair (comp x) (Nat.count (fun i => (comp i : ℕ) = comp x) x)

/-- The number of parts on a component. -/
def copyCount (l c : ℕ) : ℕ :=
  Nat.count (fun i => (comp i : ℕ) = c) l

/-- The size of a copy. -/
def copySize (l : ℕ) (b : ℕ → ℕ) (c i : ℕ) : ℕ :=
  b (Function.invFunOn (copyClass comp) (Set.Iio l) (Nat.pair c i))

/-- The parallel copies of the parts `0, …, l - 1` of sizes `b`. -/
abbrev partCopies (B : Bundled) (l : ℕ) (b : ℕ → ℕ) : Bundled :=
  B.copies (copyCount comp l) (copySize comp l b)

/-- Different parts give different copies. -/
theorem copyClass_injective : Function.Injective (copyClass comp) := fun x y h => by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  simp only [h1] at h2
  exact Nat.count_injective (p := fun i => (comp i : ℕ) = comp y) h1 rfl h2

/-- The size of the copy of a part. -/
theorem copySize_copyClass (b : ℕ → ℕ) {x : ℕ} (hx : x < l) :
    copySize comp l b (comp x) (Nat.count (fun i => (comp i : ℕ) = comp x) x) = b x := by
  rw [copySize, ← copyClass,
    ((copyClass_injective comp).injOn (s := Set.Iio l)).leftInvOn_invFunOn (Set.mem_Iio.2 hx)]

/-- The copies are those of the parts. -/
theorem exists_copyClass_eq {c i : ℕ} (hi : i < copyCount comp l c) :
    ∃ x < l, copyClass comp x = Nat.pair c i := by
  set p : ℕ → Prop := fun j => (comp j : ℕ) = c
  refine ⟨Nat.nth p i, Nat.nth_lt_of_lt_count hi, ?_⟩
  have hp : (comp (Nat.nth p i) : ℕ) = c :=
    Nat.nth_mem i fun hf => hi.trans_le (Nat.count_le_card hf l)
  rw [copyClass]
  simp only [hp]
  rw [Nat.count_nth fun hf => hi.trans_le (Nat.count_le_card hf l)]

/-- The sum over the copies on a component in a set is that over their parts. -/
theorem sum_copies {M : Type*} [AddCommMonoid M] (g : ℕ → M) (b : ℕ → ℕ) {T : Finset ℕ}
    (hT : T ⊆ range l) (c : ℕ) :
    (∑ i ∈ (range (copyCount comp l c)).filter fun i => Nat.pair c i ∈ T.image (copyClass comp),
      g (copySize comp l b c i)) = ∑ x ∈ T.filter fun x => (comp x : ℕ) = c, g (b x) := by
  refine (sum_bij (fun x _ => Nat.count (fun i => (comp i : ℕ) = c) x) (fun x hx => ?_)
    (fun x hx y hy e => ?_) (fun i hi => ?_) fun x hx => ?_).symm
  · obtain ⟨hxT, rfl⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_range.2 (Nat.count_strict_mono rfl (mem_range.1 (hT hxT))),
      mem_image_of_mem _ hxT⟩
  · exact Nat.count_injective (mem_filter.1 hx).2 (mem_filter.1 hy).2 e
  · obtain ⟨-, hi'⟩ := mem_filter.1 hi
    obtain ⟨x, hxT, hx⟩ := mem_image.1 hi'
    obtain ⟨rfl, hrank⟩ := Nat.pair_eq_pair.1 hx
    exact ⟨x, mem_filter.2 ⟨hxT, rfl⟩, hrank⟩
  · obtain ⟨hxT, rfl⟩ := mem_filter.1 hx
    rw [copySize_copyClass comp b (mem_range.1 (hT hxT))]

/-- The classes of the copies of the parts. -/
theorem classes_partCopies {B : Bundled} (hcl : B.classes = range k) (b : ℕ → ℕ) :
    (partCopies comp B l b).classes = (range l).image (copyClass comp) := by
  rw [partCopies, Bundled.classes_copies, hcl]
  ext d
  simp only [mem_biUnion, mem_image, mem_range]
  constructor
  · rintro ⟨c, -, i, hi, rfl⟩
    exact exists_copyClass_eq comp hi
  · rintro ⟨x, hx, rfl⟩
    exact ⟨comp x, (comp x).2, _, Nat.count_strict_mono rfl hx, rfl⟩

/-- The size of the copy of a part as a class. -/
theorem size_partCopies (B : Bundled) (b : ℕ → ℕ) {x : ℕ} (hx : x < l) :
    (partCopies comp B l b).size (copyClass comp x) = b x := by
  rw [copyClass, Bundled.size_copies, copySize_copyClass comp b hx]

/-- The parts of a labelled set on one component. -/
theorem curry_exponentOf {ι : Type*} (f : ι → Fin k × ℕ) (T : Finset ι) (i : Fin k) :
    (exponentOf f T).curry i =
      ∑ x ∈ T.filter fun x => (f x).1 = i, Finsupp.single (f x).2 1 := by
  classical
  ext j
  rw [Finsupp.curry_apply, exponentOf, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
    sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finsupp.single_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- The degree of a labelled set in a family. -/
theorem familyDegree_exponentOf {ι : Type*} (f : ι → Fin k × ℕ) (T : Finset ι) (i : Fin k) :
    familyDegree (exponentOf f T) i = ∑ x ∈ T.filter fun x => (f x).1 = i, ((f x).2 + 1) := by
  rw [familyDegree, curry_exponentOf, map_sum]
  exact sum_congr rfl fun x _ => by simp [Finsupp.weight_single, partWeight]

/-- The tuple `A` continued to all classes. -/
def colourOn (A : Fin k → YoungDiagram) (c : ℕ) : YoungDiagram :=
  if h : c < k then A ⟨c, h⟩ else ⊥

/-- The word with the classes drawn at the sizes of the shapes. -/
abbrev coloured (B : Bundled) (A : Fin k → YoungDiagram) : Bundled :=
  ⟨B.k, B.word, B.lab, fun c => (colourOn A c).card⟩

/-- The family `W` consists of the values of the word at the idempotents of the shapes. -/
def IsShapeValue (B : Bundled) {u : AQFieldˣ} (ht : Admissible (u ^ 2)) (cK pK : AQField)
    (W : (Fin k → YoungDiagram) → AQField) : Prop :=
  ∀ (A : Fin k → YoungDiagram) (N : ℕ), (coloured B A).strands (coloured B A).classes ≤ N →
    W A = (coloured B A).value u cK pK N (fun c => shapeIdem ht (colourOn A c).card (colourOn A c))
      (coloured B A).classes

variable {B : Bundled} {u : AQFieldˣ} {ht : Admissible (u ^ 2)} {cK pK : AQField}
  {W : (Fin k → YoungDiagram) → AQField} {b : ℕ → ℕ} {N : ℕ}

/-- **The values of the copies are the moments of their parts.** -/
theorem value_partCopies (hB : B.IsValid) (hcl : B.classes = range k)
    (hW : IsShapeValue B ht cK pK W) (hb : ∀ x < l, 0 < b x)
    (hN : (partCopies comp B l b).strands (partCopies comp B l b).classes ≤ N)
    (D : ∀ d, Hk u ((partCopies comp B l b).size d))
    (hD : ∀ [DecidableEq YoungDiagram], ∀ d ∈ (partCopies comp B l b).classes,
      ∀ ν : YoungDiagram, ν.card = (partCopies comp B l b).size d →
        Matrix.blockTrace (seminormalRep ht ((partCopies comp B l b).size d) (D d)) Std.shape ν =
          (cycleCharacter ((partCopies comp B l b).size d) ν : AQField))
    {T : Finset ℕ} (hT : T ⊆ range l) :
    (partCopies comp B l b).value u cK pK N D (T.image (copyClass comp)) =
      labelledMoment W (partOf comp b) T := by
  classical
  set S := T.image (copyClass comp) with hS
  have hSc : S ⊆ (partCopies comp B l b).classes := by
    rw [classes_partCopies comp hcl]
    exact image_subset_image hT
  have hNS := ((partCopies comp B l b).strands_mono hSc).trans hN
  rw [Bundled.value_copies cK pK hB hNS, labelledMoment]
  set Q := B.merged (copyCount comp l) (copySize comp l b) S with hQ
  have hQN : Q.strands Q.classes ≤ N := (Bundled.strands_copies S).symm.trans_le hNS
  have hsize : ∀ c, Q.size c = ∑ x ∈ T.filter fun x => (comp x : ℕ) = c, b x := fun c => by
    rw [← sum_copies comp (fun x => x) b hT c, sum_filter]
    rfl
  have hdeg : ∀ i : Fin k, Q.size i = familyDegree (exponentOf (partOf comp b) T) i := fun i => by
    rw [hsize, familyDegree_exponentOf]
    refine sum_congr (filter_congr fun x _ => by simp [partOf, Fin.ext_iff]) fun x hx => ?_
    exact (Nat.sub_add_cancel (hb x (mem_range.1 (hT (mem_filter.1 hx).1)))).symm
  have hcol : ∀ A : Fin k → YoungDiagram,
      (∀ i, (A i).card = familyDegree (exponentOf (partOf comp b) T) i) →
      ∀ c, (colourOn A c).card = Q.size c := fun A hA c => by
    rw [colourOn]
    split_ifs with h
    · rw [hA, ← hdeg ⟨c, h⟩]
    · rw [hsize, show (T.filter fun x => (comp x : ℕ) = c) = ∅ from
        filter_false_of_mem fun x _ e => h (e ▸ (comp x).2), sum_empty]
      rfl
  refine Bundled.value_eq_symmetryFactor_mul_partitionFunction u cK pK ht (hB.merged S) hQN
    hcl W _ hdeg _ (fun i ν hν => ?_) colourOn (fun A i => dif_pos i.2) hcol fun A hA => ?_
  · rw [Bundled.blockTrace_juxtDeco ht (fun _ => 1)
      (fun j => Finsupp.single (copySize comp l b i j - 1) 1) (fun j hj hjS => ?_)
      (fun j hj hjS A hA => ?_) hν, prod_const_one, one_mul,
      sum_copies comp (fun x => Finsupp.single (x - 1) 1) b hT i, curry_exponentOf]
    · congr 3
      exact filter_congr fun x _ => by simp [partOf, Fin.ext_iff]
    all_goals
      obtain ⟨x, hx, he⟩ := mem_image.1 hjS
      obtain ⟨hc, hr⟩ := Nat.pair_eq_pair.1 he
      have hxl := mem_range.1 (hT hx)
      have hbx : copySize comp l b i j = b x := by
        rw [← hr, ← hc, copySize_copyClass comp b hxl]
    · rw [weight_single_cycle (hbx ▸ hb x hxl)]
    · rw [one_mul, hD _ (hSc hjS) A hA, Bundled.size_copies,
        cycleCharacter_eq_symmetricCharacter (hbx ▸ hb x hxl)]
  · exact hW A N ((Nat.le_of_eq (sum_congr rfl fun p _ => by
      rw [Bundled.sizes, Bundled.sizes]
      exact if_congr Iff.rfl (hcol A hA _) rfl)).trans hQN)

/-- **The cumulant of the copies is that of the labelled parts.** -/
theorem cumulant_partCopies (hB : B.IsValid) (hcl : B.classes = range k)
    (hW : IsShapeValue B ht cK pK W) (hb : ∀ x < l, 0 < b x) (hl : 0 < l)
    (hN : (partCopies comp B l b).strands (partCopies comp B l b).classes ≤ N)
    (D : ∀ d, Hk u ((partCopies comp B l b).size d))
    (hD : ∀ [DecidableEq YoungDiagram], ∀ d ∈ (partCopies comp B l b).classes,
      ∀ ν : YoungDiagram, ν.card = (partCopies comp B l b).size d →
        Matrix.blockTrace (seminormalRep ht ((partCopies comp B l b).size d) (D d)) Std.shape ν =
          (cycleCharacter ((partCopies comp B l b).size d) ν : AQField)) :
    cumulant ((partCopies comp B l b).value u cK pK N D) (partCopies comp B l b).classes =
      cumulant (labelledMoment W (partOf comp b)) (range l) := by
  classical
  have hcls : (partCopies comp B l b).classes =
      (range l).map ⟨copyClass comp, copyClass_injective comp⟩ := by
    rw [classes_partCopies comp hcl, map_eq_image]
    rfl
  rw [hcls, cumulant_finsetMap _ (Bundled.value_empty _ u cK pK N D)
    (nonempty_range_iff.2 hl.ne')]
  refine cumulant_congr fun T hT _ => ?_
  rw [map_eq_image]
  exact value_partCopies comp hB hcl hW hb hN D hD hT

end LMOV.Assembly
