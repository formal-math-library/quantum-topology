import Canon.FoamCategories.Webster.Braiding
import Canon.Lemmas.KLR.StendhalNeighbours
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# The bimodule of a crossing has finite dimension

Every diagram with one crossing of red strands is a Stendhal diagram on top of a bare crossing on
top of a Stendhal diagram. So the bimodule of a crossing is spanned over the two algebras by
finitely many classes, and it has finite dimension as they have.

## Main results

* `FoamCat.Webster.finite_carrier_crossingBimodule`: the bimodule has finite dimension.
-/

universe u v

open MulOpposite

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup WStendhalDiagram
open StendhalAlgebra (Gen genTop genBottom)
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {lam lam' : Fin l → I → ℕ}
  {w : Equiv.Perm (Fin l)} {ν : Multiset I} (Q : I → I → MvPolynomial (Fin 2) k)

/-- A valid piece of a Stendhal diagram is that of a generating diagram, for any red labels. -/
theorem exists_genPieces_eq (p : StendhalDiagram.Piece lam ν) (hp : p.IsValid) :
    ∃ g : Gen lam' ν, genPieces lam g = [p] ∧ (genBottom g).relabel lam = p.bottom ∧
      (genTop g).relabel lam = p.top := by
  rcases p with ⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩
  · exact ⟨Sum.inr (Sum.inl (a, s.relabel lam')), rfl, rfl, rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨(a, s.relabel lam'),
      StendhalTriple.adjacent_of_neighbours hp⟩)), rfl, rfl, rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s.relabel lam', t.relabel lam'), hp⟩))),
      rfl, rfl, rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s.relabel lam', t.relabel lam'), hp⟩))),
      rfl, rfl, rfl⟩

/-- A transposition of two neighbours has one inversion. -/
theorem inversions_swap_lo_hi (i : Fin (l - 1)) :
    WStendhalDiagram.inversions (Equiv.swap (lo i) (hi i)) = 1 := by
  classical
  refine Finset.card_eq_one.2 ⟨(lo i, hi i), ?_⟩
  ext ⟨a, b⟩
  have h : ((hi i : Fin l) : ℕ) = (lo i : ℕ) + 1 := rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
    Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> omega

variable (w) in
/-- The class of a list of pieces in the bimodule. -/
noncomputable def stackClass (x : Raw lam ν) : BraidingBimodule Q lam w ν :=
  BraidingBimodule.mk Q lam w ν (LocalWQuotient.mk (toSpan w (Finsupp.single x 1)))

/-- A generating diagram at the top puts its pieces over a list. -/
theorem gen_smul_stackClass (g : Gen lam ν) (a : StendhalTriple lam ν)
    (D : List (WStendhalDiagram.Piece lam ν)) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) •
        stackClass w Q (a, D, (genBottom g).relabel lam) =
      stackClass w Q (a, (genPieces lam g).map Sum.inl ++ D, (genTop g).relabel lam) := by
  classical
  rw [stackClass, BraidingBimodule.gen_smul_mk]
  refine congrArg (fun v => BraidingBimodule.mk Q lam w ν (LocalWQuotient.mk v)) ?_
  refine (LinearMap.congr_fun (topGen_comp_toSpan g) _).trans ?_
  rw [LinearMap.comp_apply, rawGen, Finsupp.linearCombination_single, one_smul, if_pos rfl]

/-- A generating diagram at the bottom puts its pieces under a list. -/
theorem op_gen_smul_stackClass (g : Gen (lam ∘ ⇑w⁻¹) ν) (b : StendhalTriple lam ν)
    (D : List (WStendhalDiagram.Piece lam ν)) :
    op (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g))) •
        stackClass w Q ((genTop g).relabel lam, D, b) =
      stackClass w Q ((genBottom g).relabel lam, D ++ (genPieces lam g).map Sum.inl, b) := by
  classical
  rw [stackClass, BraidingBimodule.op_gen_smul_mk]
  refine congrArg (fun v => BraidingBimodule.mk Q lam w ν (LocalWQuotient.mk v)) ?_
  refine (LinearMap.congr_fun (bottomGen_comp_toSpan g) _).trans ?_
  rw [LinearMap.comp_apply, rawGenBottom, Finsupp.linearCombination_single, one_smul, if_pos rfl]

/-- The bimodule element `t • (crossing) • b` as a bilinear map of `t` and `b`. -/
noncomputable def sandwich (c : BraidingBimodule Q lam w ν) :
    TensorProductAlgebra Q lam ν →ₗ[k] TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν →ₗ[k]
      BraidingBimodule Q lam w ν :=
  LinearMap.mk₂ k (fun t b => t • op b • c)
    (fun t t' b => add_smul t t' _) (fun r t b => BraidingBimodule.smul_top_smul r t _)
    (fun t b b' => by rw [op_add, add_smul, smul_add])
    (fun r t b => by rw [BraidingBimodule.smul_bottom_smul, BraidingBimodule.top_smul_comm])

/-- The units leave an element alone. -/
theorem sandwich_one (c : BraidingBimodule Q lam w ν) : sandwich Q c 1 1 = c := by
  show (1 : TensorProductAlgebra Q lam ν) • op (1 : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν) • c = c
  rw [op_one, one_smul, one_smul]

/-- An element is the value of its sandwich at the units. -/
theorem mem_map₂_sandwich (c : BraidingBimodule Q lam w ν) :
    c ∈ Submodule.map₂ (sandwich Q c) ⊤ ⊤ := by
  have h := Submodule.apply_mem_map₂ (sandwich Q c) (p := ⊤) (q := ⊤)
    (m := (1 : TensorProductAlgebra Q lam ν))
    (n := (1 : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)) Submodule.mem_top Submodule.mem_top
  rwa [sandwich_one] at h

variable (w) in
/-- The span of the classes of the bare crossings of two red strands over the two algebras. -/
noncomputable def crossingSpan : Submodule k (BraidingBimodule Q lam w ν) :=
  ⨆ x : Fin (l - 1) × StendhalTriple lam ν,
    Submodule.map₂ (sandwich Q (stackClass w Q (x.2, [redCross x.1 x.2], x.2))) ⊤ ⊤

/-- The span is stable under the algebra at the top. -/
theorem smul_mem_crossingSpan (t : TensorProductAlgebra Q lam ν)
    {y : BraidingBimodule Q lam w ν} (hy : y ∈ crossingSpan w Q) : t • y ∈ crossingSpan w Q := by
  let f : BraidingBimodule Q lam w ν →ₗ[k] BraidingBimodule Q lam w ν :=
    { toFun := fun z => t • z
      map_add' := fun z z' => smul_add t z z'
      map_smul' := fun r z => BraidingBimodule.top_smul_comm r t z }
  refine (?_ : crossingSpan w Q ≤ (crossingSpan w Q).comap f) hy
  refine iSup_le fun x => Submodule.map₂_le.2 fun a _ b _ => ?_
  refine Submodule.mem_iSup_of_mem x ?_
  rw [show f (sandwich Q _ a b) = sandwich Q _ (t * a) b from
    (BraidingBimodule.top_mul_smul t a _).symm]
  exact Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top

/-- The span is stable under the algebra at the bottom. -/
theorem op_smul_mem_crossingSpan (b₀ : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν)
    {y : BraidingBimodule Q lam w ν} (hy : y ∈ crossingSpan w Q) :
    op b₀ • y ∈ crossingSpan w Q := by
  let f : BraidingBimodule Q lam w ν →ₗ[k] BraidingBimodule Q lam w ν :=
    { toFun := fun z => op b₀ • z
      map_add' := fun z z' => smul_add _ z z'
      map_smul' := fun r z => BraidingBimodule.bottom_smul_comm r b₀ z }
  refine (?_ : crossingSpan w Q ≤ (crossingSpan w Q).comap f) hy
  refine iSup_le fun x => Submodule.map₂_le.2 fun a _ b _ => ?_
  refine Submodule.mem_iSup_of_mem x ?_
  rw [show f (sandwich Q _ a b) = sandwich Q _ a (b * b₀) from
    ((smul_comm a (op b₀) _).symm).trans
      (congrArg (a • ·) (BraidingBimodule.bottom_mul_smul b b₀ _).symm)]
  exact Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top

/-- A crossing over a Stendhal diagram lies in the span. -/
theorem stackClass_redCross_mem (m : Fin (l - 1)) (s a : StendhalTriple lam ν)
    (D : List (WStendhalDiagram.Piece lam ν)) (hD : IsStack D a s)
    (h0 : (D.map Piece.redCount).sum = 0) :
    stackClass w Q (a, redCross m s :: D, s) ∈ crossingSpan w Q := by
  induction D using List.reverseRecOn generalizing a with
  | nil =>
    obtain rfl : a = s := hD
    refine Submodule.mem_iSup_of_mem (m, a) ?_
    exact mem_map₂_sandwich Q _
  | append_singleton D p ih =>
    obtain ⟨c, hc, hc'⟩ := IsStack.split hD
    simp only [List.map_append, List.sum_append, Nat.add_eq_zero_iff] at h0
    rcases p with p | x
    · obtain ⟨hv, ht, hb⟩ := hc'
      obtain ⟨g, hg, hgb, hgt⟩ := exists_genPieces_eq (lam' := lam ∘ ⇑w⁻¹) p hv
      have hm := op_smul_mem_crossingSpan Q
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)))
        (ih ((genTop g).relabel lam) (by
          rw [hgt]
          exact (show p.top = c from ht) ▸ hc) h0.1)
      rw [op_gen_smul_stackClass, hg, hgb] at hm
      rw [show a = p.bottom from hb]
      exact hm
    · exact absurd h0.2 (by show ¬(1 + 0 = 0); omega)

/-- A list with one crossing of red strands lies in the span. -/
theorem stackClass_mem (D : List (WStendhalDiagram.Piece lam ν)) (a b : StendhalTriple lam ν)
    (hD : IsStack D a b) (h1 : (D.map Piece.redCount).sum = 1) :
    stackClass w Q (a, D, b) ∈ crossingSpan w Q := by
  induction D generalizing b with
  | nil => simp at h1
  | cons p D ih =>
    obtain ⟨hv, rfl, hD'⟩ := hD
    rcases p with p | ⟨m, s⟩
    · obtain ⟨g, hg, hgb, hgt⟩ := exists_genPieces_eq (lam' := lam) p hv
      have hm := smul_mem_crossingSpan Q
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)))
        (ih ((genBottom g).relabel lam) (by rw [hgb]; exact hD') (by simpa [Piece.redCount] using h1))
      rw [gen_smul_stackClass, hg, hgt] at hm
      exact hm
    · exact stackClass_redCross_mem Q m s a D hD'
        (by simpa [Piece.redCount] using h1)

/-- The classes of bare crossings span the bimodule of a crossing over the two algebras. -/
theorem crossingSpan_eq_top (hw : WStendhalDiagram.inversions w = 1) :
    crossingSpan (lam := lam) (ν := ν) w Q = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  refine BraidingBimodule.induction_mk x (zero_mem _) (fun _ _ => add_mem) fun ⟨s, t, d⟩ c => ?_
  refine Submodule.smul_mem _ c ?_
  induction d using Quot.ind with
  | mk d =>
    obtain ⟨D, hD, hr⟩ := d
    have h := stackClass_mem Q D (s.relabel lam) t hD (hr.2.trans hw) (w := w)
    rw [stackClass, toSpan_of hD hr] at h
    exact h

/-- The bimodule of a crossing has finite dimension. -/
theorem finite_carrier_crossingBimodule (C : CartanDatum I) (D : ℕ) [NeZero D] [Fintype I]
    [DecidableEq I] [Fact (IsParameterPolynomials C Q)] (lam : Fin l → I → ℕ) (i : Fin (l - 1))
    (ν : Multiset I) :
    Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν)
      (crossingBimodule C D Q lam i ν).carrier) := by
  have h : Fact (IsParameterPolynomials C Q) := inferInstance
  have := TensorProductAlgebra.finite_of_parameters h.out lam ν
  have := TensorProductAlgebra.finite_of_parameters h.out (lam ∘ ⇑(crossingPerm i)⁻¹) ν
  have hP : Module.Finite k (BraidingBimodule Q lam (crossingPerm i) ν) := by
    refine ⟨?_⟩
    rw [← crossingSpan_eq_top (lam := lam) (ν := ν) Q (inversions_swap_lo_hi i)]
    exact Submodule.fg_iSup _ fun x => Submodule.FG.map₂ _ Module.Finite.fg_top Module.Finite.fg_top
  exact Module.Finite.of_surjective
    ({ toFun := fun p => p
       map_add' := fun _ _ => rfl
       map_smul' := fun r p => (((BraidingBimodule.smul_top_smul r 1 p).trans
         (congrArg (r • ·) (one_smul _ p))).symm.trans
           (congrArg (· • p) (Algebra.algebraMap_eq_smul_one r).symm)) } :
      BraidingBimodule Q lam (crossingPerm i) ν →ₗ[k] RestrictScalars k
        (TensorProductAlgebra Q lam ν) (crossingBimodule C D Q lam i ν).carrier)
    fun p => ⟨p, rfl⟩

end FoamCat.Webster
