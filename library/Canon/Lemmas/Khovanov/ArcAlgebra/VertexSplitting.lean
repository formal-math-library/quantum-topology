/-
The complex of a tangle code split into the summands of its resolutions.
-/
import Canon.Khovanov.ArcAlgebra.TangleComplex
import Canon.Lemmas.Homology.SplitTensorTotal

/-!
# The summands of the resolutions in the complex of a tangle code

The complex of a tangle code is split by the sets of crossings with the 1-resolution.  The entry
of the differential between two sets is the signed saddle when the second is the first with one
crossing more, and zero otherwise.

## Main definitions and results

* `KhovanovArc.vertexSplitting`: the splitting.
* `KhovanovArc.vertexEdge`: the edge between two summands.
* `KhovanovArc.inj_d_proj_insert`, `KhovanovArc.inj_d_proj_eq_zero`: the entries.
* `KhovanovArc.vertexInclusion_eq_inj`: the inclusion of a summand.
-/

open CategoryTheory Limits TangleB RightGradedModuleCat SplitTensorTotal

noncomputable section

namespace SplitTensorTotal.Splitting

variable {C : Type*} [Category* C] [Preadditive C] {X : ℤ → C} {α β : Type*} [Fintype α]
  [Fintype β] {deg : α → ℤ} {V : α → C}

/-- A splitting by other names of the same pieces. -/
def reindex (s : Splitting X α deg V) (σ : β ≃ α) {deg' : β → ℤ}
    (h : ∀ b, deg (σ b) = deg' b) : Splitting X β deg' (fun b => V (σ b)) where
  inj b := s.inj (σ b)
  proj b := s.proj (σ b)
  inj_proj b p hb := s.inj_proj _ p ((h b).trans hb)
  inj_proj_ne _ _ p hne := s.inj_proj_ne _ _ p (σ.injective.ne hne)
  inj_eq_zero b p hb := s.inj_eq_zero _ p ((h b).trans_ne hb)
  total p := (σ.sum_comp fun a => s.proj a p ≫ s.inj a p).trans (s.total p)

end SplitTensorTotal.Splitting

namespace KhovanovArc

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (o : D.Orientation)

/-- The summand of the resolution at a set of crossings in the complex of an oriented code. -/
abbrev vertexObj (L : Finset D.Crossing) :
    GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ :=
  (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj L

/-- The degree of the complex in which the summand at a set of crossings stands. -/
abbrev vertexDeg (L : Finset D.Crossing) : ℤ :=
  (L.card : ℤ) - D.xCount o

/-- The edge of the cube between two summands of the complex. -/
def vertexEdge {L M : Finset D.Crossing} (c : D.Crossing) (hc : c ∉ L) (hM : M = insert c L) :
    vertexObj D o L ⟶ vertexObj D o M :=
  cubeEdge D (2 * (D.xCount o : ℤ) - D.yCount o) c hc hM

/-- The sets of crossings of one degree. -/
abbrev VertexIn (p : ℤ) : Type :=
  {L : Finset D.Crossing // (L.card : ℤ) = p + D.xCount o}

/-- The direct sum of the summands of one degree. -/
abbrev vertexSum (p : ℤ) : GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ :=
  ⨁ fun K : VertexIn D o p => vertexObj D o K.1

/-- The inclusion of the summand at a set of crossings in its degree, zero in the other ones. -/
def vertexInj (L : Finset D.Crossing) (p : ℤ) : vertexObj D o L ⟶ vertexSum D o p :=
  if h : (L.card : ℤ) = p + D.xCount o then
    biproduct.ι (fun K : VertexIn D o p => vertexObj D o K.1) ⟨L, h⟩ else 0

/-- The projection to the summand at a set of crossings in its degree, zero in the other ones. -/
def vertexProj (L : Finset D.Crossing) (p : ℤ) : vertexSum D o p ⟶ vertexObj D o L :=
  if h : (L.card : ℤ) = p + D.xCount o then
    biproduct.π (fun K : VertexIn D o p => vertexObj D o K.1) ⟨L, h⟩ else 0

/-- The direct sums of the degrees are split by the sets of crossings. -/
def vertexSumSplitting :
    Splitting (vertexSum D o) (Finset D.Crossing) (vertexDeg D o) (vertexObj D o) where
  inj := vertexInj D o
  proj := vertexProj D o
  inj_proj L p hL := by
    have h : (L.card : ℤ) = p + D.xCount o := by simp only [vertexDeg] at hL; omega
    rw [vertexInj, vertexProj, dif_pos h, dif_pos h]
    exact biproduct.ι_π_self (fun K : VertexIn D o p => vertexObj D o K.1) _
  inj_proj_ne L M p hne := by
    unfold vertexInj vertexProj
    by_cases h₁ : (L.card : ℤ) = p + D.xCount o
    · by_cases h₂ : (M.card : ℤ) = p + D.xCount o
      · rw [dif_pos h₁, dif_pos h₂]
        exact biproduct.ι_π_ne (fun K : VertexIn D o p => vertexObj D o K.1)
          (j := ⟨L, h₁⟩) (j' := ⟨M, h₂⟩) fun h => hne (congrArg Subtype.val h)
      · rw [dif_neg h₂, comp_zero]
    · rw [dif_neg h₁, zero_comp]
  inj_eq_zero L p hL := dif_neg fun h => hL (by simp only [vertexDeg]; omega)
  total p := by
    unfold vertexInj vertexProj
    refine Eq.trans ?_ (biproduct.total (f := fun K : VertexIn D o p => vertexObj D o K.1))
    refine (Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
      (fun _ _ => Finset.mem_univ _) (fun L _ hL => ?_) fun K _ => ?_).symm
    · rw [dif_neg fun h => hL ⟨⟨L, h⟩, Finset.mem_univ _, rfl⟩, dif_neg fun h =>
        hL ⟨⟨L, h⟩, Finset.mem_univ _, rfl⟩, zero_comp]
    · rw [dif_pos K.2, dif_pos K.2]

/-- The complex of an oriented code is split by the sets of crossings with the 1-resolution. -/
def vertexSplitting :
    Splitting (tangleComplex D o).X (Finset D.Crossing) (vertexDeg D o) (vertexObj D o) :=
  vertexSumSplitting D o

/-- The inclusion of a summand is the inclusion of the splitting. -/
theorem vertexInclusion_eq_inj (L : Finset D.Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) (v : Generator D (resolutionAt D L) → ℤ) :
    vertexInclusion D o L h v = ((vertexSplitting D o).inj L i).1 v :=
  congrArg (fun f => f.1 v) (show biproduct.ι (fun K : VertexIn D o i => vertexObj D o K.1) ⟨L, h⟩ =
    vertexInj D o L i by rw [vertexInj, dif_pos h])

/-- The differential of the flattened cube before the shift. -/
abbrev cubeSum (p : ℤ) : vertexSum D o p ⟶ vertexSum D o (p + 1) :=
  (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).totalComplex.d (p + D.xCount o)
    (p + 1 + D.xCount o)

/-- An entry of the differential is that of the flattened cube with the sign of the shift. -/
theorem inj_d_proj (L M : Finset D.Crossing) (p : ℤ) :
    (vertexSplitting D o).inj L p ≫ (tangleComplex D o).d p (p + 1) ≫
        (vertexSplitting D o).proj M (p + 1) =
      ((D.xCount o : ℤ).negOnePow : ℤ) •
        (vertexInj D o L p ≫ cubeSum D o p ≫ vertexProj D o M (p + 1)) := by
  refine (congrArg (fun f : vertexSum D o p ⟶ vertexSum D o (p + 1) =>
      vertexInj D o L p ≫ f ≫ vertexProj D o M (p + 1))
    (Units.smul_def (D.xCount o : ℤ).negOnePow (cubeSum D o p))).trans ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- The flattened cube on one summand is the sum of the edges that leave it. -/
theorem vertexInj_cubeSum (L : Finset D.Crossing) (p : ℤ) (h : (L.card : ℤ) = p + D.xCount o) :
    vertexInj D o L p ≫ cubeSum D o p = ∑ c : {c : D.Crossing // c ∉ L},
      (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).map L c.1 c.2 ≫
        vertexInj D o (insert c.1 L) (p + 1) := by
  have key : ∀ {i j : ℤ} (_ : i + 1 = j) (K : {L : Finset D.Crossing // (L.card : ℤ) = i}) (e : ℤ),
      biproduct.ι (fun K : {L : Finset D.Crossing // (L.card : ℤ) = i} =>
          (tangleCube D e).obj K.1) K ≫
        (tangleCube D e).totalComplex.d i j = ∑ c : {c : D.Crossing // c ∉ K.1},
          (tangleCube D e).map K.1 c.1 c.2 ≫
            biproduct.ι (fun K : {L : Finset D.Crossing // (L.card : ℤ) = j} =>
              (tangleCube D e).obj K.1)
              ⟨insert c.1 K.1, (KhovanovB.SkewCube.natCast_card_insert c.2 K.2).trans ‹_›⟩ := by
    intro i j hij K e
    subst hij
    simp [KhovanovB.SkewCube.totalComplex]
  rw [show vertexInj D o L p = _ from dif_pos h]
  refine (key (show p + D.xCount o + 1 = p + 1 + D.xCount o by ring) ⟨L, h⟩ _).trans ?_
  refine Finset.sum_congr rfl fun c _ => congrArg (_ ≫ ·) (Eq.symm (dif_pos ?_))
  rw [Finset.card_insert_of_notMem c.2, Nat.cast_succ, h]
  ring

/-- The differential of the complex from a set of crossings to that set with one crossing more is
the signed saddle. -/
theorem inj_d_proj_insert {L M : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ L)
    (hM : M = insert c L) {p : ℤ} (hp : vertexDeg D o L = p) :
    (vertexSplitting D o).inj L p ≫ (tangleComplex D o).d p (p + 1) ≫
        (vertexSplitting D o).proj M (p + 1) =
      ((D.xCount o : ℤ).negOnePow : ℤ) • cubeSign D L c • vertexEdge D o c hc hM := by
  subst hM
  refine (inj_d_proj D o L _ p).trans (congrArg (_ • ·) ?_)
  rw [← Category.assoc, vertexInj_cubeSum D o L p (by simp only [vertexDeg] at hp; omega),
    Preadditive.sum_comp, Finset.sum_eq_single ⟨c, hc⟩, Category.assoc]
  · refine (congrArg (_ ≫ ·) ((vertexSumSplitting D o).inj_proj (insert c L) (p + 1) ?_)).trans
      (Category.comp_id _)
    simp only [vertexDeg, Finset.card_insert_of_notMem hc, Nat.cast_succ] at hp ⊢
    omega
  · intro a _ ha
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) ((vertexSumSplitting D o).inj_proj_ne _ _ _ fun he =>
      ha (Subtype.ext ?_))).trans comp_zero
    exact (Finset.mem_insert.1 (he ▸ Finset.mem_insert_self a.1 L)).resolve_right a.2
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The differential of the complex has no entries between other sets of crossings. -/
theorem inj_d_proj_eq_zero {L M : Finset D.Crossing} (hM : ∀ c, c ∉ L → insert c L ≠ M) (p : ℤ) :
    (vertexSplitting D o).inj L p ≫ (tangleComplex D o).d p (p + 1) ≫
        (vertexSplitting D o).proj M (p + 1) = 0 := by
  refine (inj_d_proj D o L M p).trans ((congrArg (_ • ·) ?_).trans (zsmul_zero _))
  by_cases h : (L.card : ℤ) = p + D.xCount o
  · rw [← Category.assoc, vertexInj_cubeSum D o L p h, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Category.assoc]
    exact (congrArg (_ ≫ ·) ((vertexSumSplitting D o).inj_proj_ne _ _ _ (hM a.1 a.2))).trans
      comp_zero
  · rw [show vertexInj D o L p = _ from dif_neg h, zero_comp]

end KhovanovArc
