/-
The Littlewood–Richardson rule for the Pieri system of the comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Lemmas.KazhdanWenzl.LRDecomposition
import Canon.Lemmas.KazhdanWenzl.WordPieri
import Canon.Lemmas.KazhdanWenzl.WordSummands

/-!
# The Littlewood–Richardson rule for the Pieri system of `O_q(SL_n)`

The object of a Young diagram `l` in the Pieri system of the vector comodule of `O_q(SL_n)`
(`QuantumGroup.OqSL.wordPieri`) and the summand of the word comodule of the chosen standard
tableau of shape `l` (`QuantumGroup.OqSL.wordSummand`) are two images of the same idempotent, so
they are isomorphic (`QuantumGroup.OqSL.wordPieriIsoSummand`). Hence the classes of the objects
of the Pieri system multiply in the Grothendieck ring by the Littlewood–Richardson numbers
(`QuantumGroup.OqSL.mk_wordPieri_tensor`).
-/

universe u

namespace QuantumGroup

namespace OqSL

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
  KazhdanWenzl TensorCat

variable {k : Type u} [Field k] (q : kˣ) {n : ℕ} (ht : Admissible (q ^ 2)) {m : ℕ}

/-- The object of a Young diagram in the Pieri system of the vector comodule is the summand of
the word comodule cut out by the diagonal matrix unit of the chosen tableau of that shape. -/
noncomputable def wordPieriIsoSummand (l : YDn n m) :
    (wordPieri q n ht).T m l ≅ wordSummand q n ht (YDn.tab l) where
  hom := wordPieriIncl q ht l ≫ wordSummandπ q n ht (YDn.tab l)
  inv := wordSummandι q n ht (YDn.tab l) ≫ wordPieriProj q ht l
  hom_inv_id := by
    rw [Category.assoc, wordSummandπ_ι_assoc, ← wordPieriProj_comp_wordPieriIncl, Category.assoc,
      wordPieriIncl_comp_wordPieriProj, Category.comp_id, wordPieriIncl_comp_wordPieriProj]
  inv_hom_id := by
    rw [Category.assoc, wordPieriProj_comp_wordPieriIncl_assoc, heckeEnd_wordSummandπ,
      wordSummandι_π]

/-- The object of a Young diagram in the Pieri system is isomorphic to the summand of every
standard tableau of its shape. -/
noncomputable def wordPieriIsoSummandOfShape (l : YDn n m) {S : Std m} (hS : S.shape = l.1) :
    (wordPieri q n ht).T m l ≅ wordSummand q n ht S :=
  wordPieriIsoSummand q ht l ≪≫ wordSummandIso q n ht ((YDn.shape_tab l).trans hS.symm)

/-- **The Littlewood–Richardson rule for the Pieri system of `O_q(SL_n)`.** In the Grothendieck
ring of the comodules of `O_q(SL_n)`, with `q ^ 2` admissible, over a field of characteristic
zero, the class of the tensor product of the objects of two Young diagrams `l` and `μ` with at
most `n` rows is the sum of the classes of the objects of the diagrams `ν` with at most `n`
rows, with the Littlewood–Richardson numbers of `l`, `μ` and `ν` as multiplicities. -/
theorem mk_wordPieri_tensor [CharZero k] {a b : ℕ} (l : YDn n a) (μ : YDn n b) :
    (GrothendieckRing.mk ((wordPieri q n ht).T a l ⊗ (wordPieri q n ht).T b μ) :
        GrothendieckRing (FDComod k (OqSL k q n).1)) =
      ∑ ν : YDn n (a + b), lrNumber l.1 μ.1 ν.1 •
        GrothendieckRing.mk ((wordPieri q n ht).T (a + b) ν) := by
  classical
  -- a tableau for every shape with `a + b` cells
  let s : Finset YoungDiagram := Finset.univ.image (Std.shape : Std (a + b) → YoungDiagram)
  have hex : ∀ i : s, ∃ T : Std (a + b), T.shape = i.1 := fun i => by
    obtain ⟨T, -, hT⟩ := Finset.mem_image.1 i.2
    exact ⟨T, hT⟩
  choose rep hrep using hex
  have huniq : ∀ T : Std (a + b), ∃! i, (rep i).shape = T.shape := fun T =>
    ⟨⟨T.shape, Finset.mem_image_of_mem _ (Finset.mem_univ T)⟩, hrep _,
      fun j hj => Subtype.ext ((hrep j).symm.trans hj)⟩
  rw [mk_tensor_eq_sum_lrNumber_of_retract q n ht (YDn.tab l) (YDn.tab μ)
    (wordPieriIncl q ht l) (wordPieriProj q ht l) (wordPieriIncl_comp_wordPieriProj q ht l)
    (wordPieriProj_comp_wordPieriIncl q ht l) (wordPieriIncl q ht μ) (wordPieriProj q ht μ)
    (wordPieriIncl_comp_wordPieriProj q ht μ) (wordPieriProj_comp_wordPieriIncl q ht μ) rep huniq
    (fun j => wordSummand q n ht (rep j)) (fun j => wordSummandι q n ht (rep j))
    (fun j => wordSummandπ q n ht (rep j)) (fun j => wordSummandι_π q n ht (rep j))
    (fun j => wordSummandπ_ι q n ht (rep j)), YDn.shape_tab, YDn.shape_tab]
  -- the shapes with more than `n` rows do not contribute
  let φ : YDn n (a + b) → s := fun ν =>
    ⟨ν.1, Finset.mem_image.2 ⟨YDn.tab ν, Finset.mem_univ _, YDn.shape_tab ν⟩⟩
  have hφ : Function.Injective φ := fun ν ν' h =>
    Subtype.ext (congrArg (Subtype.val : s → YoungDiagram) h)
  refine (Fintype.sum_of_injective φ hφ _ _ (fun i hi => ?_) fun ν => ?_).symm
  · have hn : n < (rep i).shape.colLen 0 := by
      by_contra hle
      refine hi ⟨⟨i.1, ?_, ?_⟩, rfl⟩
      · rw [← hrep i]
        exact (rep i).card_shape
      · rw [← hrep i]
        exact not_lt.1 hle
    rw [GrothendieckRing.mk_eq_zero_of_isZero
      ((Limits.IsZero.iff_id_eq_zero _).2 ((id_wordSummand_eq_zero_iff q n ht (rep i)).2 hn)),
      smul_zero]
  · have h1 : (rep (φ ν)).shape = ν.1 := hrep (φ ν)
    rw [h1, GrothendieckRing.mk_eq_of_iso (wordPieriIsoSummandOfShape q ht ν h1)]

end OqSL

end QuantumGroup
