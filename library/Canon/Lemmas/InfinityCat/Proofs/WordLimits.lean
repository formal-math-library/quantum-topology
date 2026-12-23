import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.CellularCones
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Composite
import Canon.Lemmas.InfinityCat.Operators.DualisableMembers
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex

/-!
# Limits and the words of algebras

In a family of algebras the value at a word is the tensor product of the values at its letters.  So
it keeps the limits that the value at one letter keeps, if the values at the other letters are
constant and dualisable.

## Main results

* `InfinityCat.exists_cut_eq_fold`: active morphisms from the corolla fold all cells.
* `InfinityCat.preservesColimitsOfShape_op_word`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ComparisonTheorems.CompositeAlgebra ComplementaryLemmas

noncomputable section

namespace InfinityCat

/-- Ends of coCartesian transformations over an edge are values of its associated functor. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_end {D : Type u} [Category.{v} D]
    {K X : SSet.{max u v}} {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p) {s t : (nerve D) _⦋0⦌}
    {f : Edge s t} {E : (fibre p s : SSet.{max u v}) ⟶ fibre p t} (hE : IsAssociatedFunctor p f E)
    (W : K ⟶ (fibre p s : SSet.{max u v})) {G : K ⊗ Δ[1] ⟶ X}
    (hG : IsCoCartesianTransformation p f.edge G) (hG₀ : ι₀ ≫ G = W ≫ (fibre p s).ι)
    {E' : K ⟶ (fibre p t : SSet.{max u v})} (hG₁ : ι₁ ≫ G = E' ≫ (fibre p t).ι) :
    AreNaturallyEquivalent (W ≫ E) E' := by
  obtain ⟨H, hH, h₀, h₁⟩ := hE
  refine hp.areNaturallyEquivalent_transport f (h := W ▷ Δ[1] ≫ H) ⟨?_, fun k => ?_⟩ hG ?_ ?_ hG₁
  · rw [Category.assoc, hH.1, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hH.2 _
  · rw [ι₀_comp_assoc, h₀, hG₀]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

/-- An active morphism from the corolla folds all cells. -/
theorem cut_edgeMk_eq_fold {X : DeltaN.{u} 1} (f : DeltaN.corolla.{u} 1 ⟶ X)
    (hf : DeltaN.IsActive f) : (NDelta.cut.{u} 1).app _ (nerve.edgeMk f.op).edge =
      (NFin.fold (DeltaN.numCells X.shape)).edge := by
  have h : (DeltaN.cut.{u} 1).map f.op = FinPtd.fold (DeltaN.numCells X.shape) := by
    funext i
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv X.shape).surjective i
    refine (DeltaN.cut_map_eq_some_iff f c (fun _ => (0 : Fin 1))).2 fun k => ?_
    obtain ⟨h₀, h₁⟩ := hf k
    exact ⟨h₀ ▸ Fin.zero_le _, h₁ ▸ Fin.le_last _⟩
  exact (nerveMap_app_mk₁ _ _).trans (congrArg (ComposableArrows.mk₁ (C := FinPtd.{u})) h)

/-- An active edge to the corolla goes to the edge that folds all points. -/
theorem exists_cut_eq_fold {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsActiveEdge e)
    (h : (NDelta.{u} 1).δ 0 e = NDelta.corolla 1) :
    ∃ m, (NDelta.cut.{u} 1).app _ e = (NFin.fold m).edge := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective (show ComposableArrows _ 1 from e)
  obtain rfl : Y = op (DeltaN.corolla.{u} 1) :=
    congrArg (fun x : (nerve (DeltaN.{u} 1)ᵒᵖ) _⦋0⦌ => nerveEquiv x) h
  exact ⟨_, cut_edgeMk_eq_fold f.unop he⟩

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {Tp : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})} (hTp : C.IsTensorProduct Tp)
  {K T : SSet.{u}} {I : Fin 1 → SimplexCategory}

/-- A word as a vertex. -/
abbrev wordVertex (w : Over (DeltaN.of.{u} I)) : (NDelta.over.{u} I) _⦋0⦌ :=
  nerveEquiv.symm (op w)

/-- The letter of a word at a cell. -/
abbrev wordLetter (w : Over (DeltaN.of.{u} I)) (c : DeltaN.Cell w.left.shape) :
    (NDelta.over.{u} I) _⦋0⦌ :=
  nerveEquiv.symm (op (Over.mk (DeltaN.cellHom w.left.shape c ≫ w.hom)))

/-- The edge from a word to its letter at a cell. -/
def letterEdge (w : Over (DeltaN.of.{u} I)) (c : DeltaN.Cell w.left.shape) :
    (NDelta.over.{u} I) _⦋1⦌ :=
  (nerve.edgeMk (C := (Over (DeltaN.of.{u} I))ᵒᵖ) (Over.homMk (DeltaN.cellHom w.left.shape c) rfl :
    Over.mk (DeltaN.cellHom w.left.shape c ≫ w.hom) ⟶ w).op).edge

/-- The edge lies over that of the cell. -/
theorem letterEdge_proj (w : Over (DeltaN.of.{u} I)) (c : DeltaN.Cell w.left.shape) :
    (NDelta.overProj.{u} I).app _ (letterEdge w c) =
      (NDelta.cellEdge.{u} w.left.shape c).edge :=
  nerveMap_app_mk₁ _ _

include hTp

/-- **The value at a word keeps limits** if the value at one letter does and those at the others are
constant and dualisable. -/
theorem preservesColimitsOfShape_op_word {Φ : NDelta.over.{u} I ⊗ T ⟶ C.total}
    (hΦ : Φ ≫ C.proj = fst _ _ ≫ NDelta.overProj I ≫ NDelta.cut 1)
    (hΦ' : ∀ (e : (NDelta.over.{u} I) _⦋1⦌) (t : T _⦋0⦌),
      NDelta.IsInertEdge ((NDelta.overProj I).app _ e) →
        IsCoCartesianEdge C.proj (Φ.app _ (e, T.σ 0 t)))
    (w : Over (DeltaN.of.{u} I)) {D : T ⟶ (underlying C.proj : SSet.{u})} {G : T ⊗ Δ[1] ⟶ C.total}
    (hG : IsCoCartesianTransformation C.proj (NFin.fold (DeltaN.numCells w.left.shape)).edge G)
    (hG₀ : ι₀ ≫ G = lift (SSet.const (wordVertex w)) (𝟙 T) ≫ Φ)
    (hG₁ : ι₁ ≫ G = D ≫ (underlying C.proj).ι)
    {L : DeltaN.Cell w.left.shape → (T ⟶ (underlying C.proj : SSet.{u}))}
    (hL : ∀ c, L c ≫ (underlying C.proj).ι = lift (SSet.const (wordLetter w c)) (𝟙 T) ≫ Φ)
    (c : DeltaN.Cell w.left.shape) (hc : PreservesColimitsOfShape K (SSet.opFunctor.map (L c)))
    (h : ∀ d, d ≠ c → ∃ v, IsDualisable C.proj v ∧ AreNaturallyEquivalent (L d) (SSet.const v)) :
    PreservesColimitsOfShape K (SSet.opFunctor.map D) := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  let m := DeltaN.numCells w.left.shape
  have hcut {x : (NDelta.over.{u} I) _⦋0⦌} {s : NFin.{u} _⦋0⦌}
      (h : (NDelta.cut.{u} 1).app _ ((NDelta.overProj I).app _ x) = s) :
      (lift (SSet.const x) (𝟙 T) ≫ Φ) ≫ C.proj = SSet.const s := by
    rw [Category.assoc, hΦ, lift_fst_assoc, const_comp]
    exact congrArg SSet.const h
  have hW := hcut (x := wordVertex w) (s := NFin.pt m) (ComposableArrows.ext₀ rfl)
  let W : T ⟶ (fibre C.proj (NFin.pt m) : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre C.proj _ _ hW)
  have hWι : W ≫ (fibre C.proj (NFin.pt m)).ι = lift (SSet.const (wordVertex w)) (𝟙 T) ≫ Φ :=
    Subcomplex.lift_ι _ _
  obtain ⟨F, hF⟩ : ∃ F, IsAssociatedFunctor C.proj (NFin.fold.{u} m) F :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  choose R hR using fun i : Fin m => (IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (NFin.rho.{u} m i) : ∃ F, IsAssociatedFunctor C.proj (NFin.rho.{u} m i) F)
  have hletter (d : DeltaN.Cell w.left.shape) :
      AreNaturallyEquivalent (W ≫ R (DeltaN.cellEquiv _ d)) (L d) := by
    let e : (NDelta.over.{u} I) _⦋1⦌ := letterEdge w d
    have he₁ : (NDelta.over.{u} I).δ 1 e = wordVertex w := ComposableArrows.ext₀ rfl
    have he₀ : (NDelta.over.{u} I).δ 0 e = wordLetter w d := ComposableArrows.ext₀ rfl
    have hce : (NDelta.cut.{u} 1).app _ ((NDelta.overProj I).app _ e) =
        (NFin.rho m (DeltaN.cellEquiv _ d)).edge := by
      rw [← NDelta.cut_cellEdge_edge]
      exact congrArg ((NDelta.cut.{u} 1).app _) (letterEdge_proj w d)
    refine (hR (DeltaN.cellEquiv _ d)).areNaturallyEquivalent_end hq W
      (G := lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _) ≫ Φ) ⟨?_, fun t => ?_⟩ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΦ).trans ?_)
      rw [lift_fst_assoc, Category.assoc]
      refine congrArg (snd _ _ ≫ ·) ?_
      rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hce]
      rfl
    · rw [comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp, SSet.yonedaEquiv_comp]
      refine (congrArg (fun x => IsCoCartesianEdge C.proj (Φ.app _ x)) (Prod.ext
        (show SSet.yonedaEquiv (SSet.yonedaEquiv.symm e) = e from Equiv.apply_symm_apply _ _)
        (SSet.yonedaEquiv_const_one t))).mpr (hΦ' e t ?_)
      rw [letterEdge_proj]
      exact fun k i => by fin_cases i <;> simp [NDelta.cellEdge] <;> rfl
    · refine Eq.trans ?_ hWι.symm
      rw [← Category.assoc, comp_lift, ι₀_snd_yonedaEquiv_symm, ι₀_fst, he₁]
    · refine Eq.trans ?_ (hL d).symm
      rw [← Category.assoc, comp_lift, ι₁_snd_yonedaEquiv_symm, ι₁_fst, he₀]
  refine Operators.preservesColimitsOfShape_op_congr
    (hF.areNaturallyEquivalent_end hq W hG (hG₀.trans hWι.symm) hG₁)
    (Operators.preservesColimitsOfShape_op_fold hTp hF hR (DeltaN.cellEquiv _ c)
      (Operators.preservesColimitsOfShape_op_congr (hletter c).symm hc) fun j hj => ?_)
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv w.left.shape).surjective j
  obtain ⟨v, hv, e⟩ := h d fun hd => hj (congrArg _ hd)
  exact ⟨v, hv, (hletter d).trans e⟩

end InfinityCat

end
