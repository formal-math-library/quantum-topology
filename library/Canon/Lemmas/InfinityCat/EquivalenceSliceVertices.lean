import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.SSet.Anodyne

/-!
# Objects and arrows of slices along an equivalence

An equivalence `F` of quasicategories is a section of a trivial fibration followed by a trivial
fibration, and trivial fibrations induce trivial fibrations of slices.  So the slice under `x`
reaches every object of the slice under `F x` up to equivalence, and all arrows between its
images.

## Main results

* `InfinityCat.IsEquivalence.exists_edge_postcomp`: essential surjectivity on slices.
* `InfinityCat.IsEquivalence.nonempty_edge_of_postcomp`: fullness on slices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {M N : SSet.{u}}

/-- Two objects with the same image along a trivial fibration are joined by an invertible edge. -/
theorem exists_isInvertibleEdge_of_trivialFibrations {ρ : M ⟶ N} (hρ : trivialFibrations ρ)
    (w w' : M _⦋0⦌) (h : ρ.app _ w = ρ.app _ w') :
    ∃ e : Edge w w', IsInvertibleEdge e := by
  obtain ⟨H, h₀, h₁, -, hH⟩ := exists_invertibleTransformation_of_comp_eq hρ
    (f := SSet.const (X := (Δ[0] : SSet.{u})) w) (g := SSet.const w')
    (by rw [const_comp, const_comp, h])
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hc : ∀ z : M _⦋0⦌, (SSet.const z : (Δ[0] : SSet.{u}) ⟶ M).app _ pt = z := fun z =>
    const_app_zero _ _
  refine ⟨(Edge.mk' (yonedaEquiv (lift (SSet.const pt) (𝟙 Δ[1]) ≫ H))).ofEq
    ((δ_one_component _ _).trans (by rw [h₀]; exact hc w))
    ((δ_zero_component _ _).trans (by rw [h₁]; exact hc w')), ?_⟩
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH pt)

variable {F : M ⟶ N} {K : SSet.{u}} {p : K ⟶ M} {p' : K ⟶ N}

/-- An equivalence induces an essentially surjective map of slices. -/
theorem IsEquivalence.exists_edge_postcomp (hF : IsEquivalence F) (hp : p ≫ F = p')
    (s : (altSlice p') _⦋0⦌) :
    ∃ (a : (altSlice p) _⦋0⦌) (η : Edge s ((altSlice.postcomp F hp).app _ a)),
      IsInvertibleEdge η := by
  obtain ⟨Z, f, g, i, hf, hg, hif, hig⟩ := hF.exists_trivialFibrations
  have := hF.1
  have := hF.2.1
  have := quasicategory_of_trivialFibrations hf
  have hf' := altSlice.trivialFibrations_postcomp hf (p := p ≫ i) (p' := p)
    (by rw [Category.assoc, hif, Category.comp_id])
  have hg' := altSlice.trivialFibrations_postcomp hg (p := p ≫ i) (p' := p')
    (by rw [Category.assoc, hig, hp])
  obtain ⟨σ, hσ⟩ := SSet.exists_section_of_trivialFibrations hg'
  let w := σ.app (op ⦋0⦌) s
  let a := (altSlice.postcomp f (p := p ≫ i) (p' := p)
    (by rw [Category.assoc, hif, Category.comp_id])).app _ w
  let w' := (altSlice.postcomp i (p' := p ≫ i) rfl).app _ a
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_trivialFibrations hf' w w'
    (altSlice.obj_ext
      ((Category.assoc (w.1.1 ≫ f) i f).trans
        ((congrArg ((w.1.1 ≫ f) ≫ ·) hif).trans (Category.comp_id _))).symm
      ((Category.assoc (w.1.2 ≫ f) i f).trans
        ((congrArg ((w.1.2 ≫ f) ≫ ·) hif).trans (Category.comp_id _))).symm)
  let G := altSlice.postcomp g (p := p ≫ i) (p' := p') (by rw [Category.assoc, hig, hp])
  refine ⟨a, (e.map G).ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) s)
    (altSlice.obj_ext ((Category.assoc _ _ _).trans (congrArg (a.1.1 ≫ ·) hig))
      ((Category.assoc _ _ _).trans (congrArg (a.1.2 ≫ ·) hig))),
    isInvertibleEdge_of_edge_eq (f := e.map G) rfl (he.map G)⟩

/-- An equivalence induces a full map of slices. -/
theorem IsEquivalence.nonempty_edge_of_postcomp (hF : IsEquivalence F) (hp : p ≫ F = p')
    {a b : (altSlice p) _⦋0⦌}
    (e : Edge ((altSlice.postcomp F hp).app _ a) ((altSlice.postcomp F hp).app _ b)) :
    Nonempty (Edge a b) := by
  obtain ⟨Z, f, g, i, hf, hg, hif, hig⟩ := hF.exists_trivialFibrations
  let I := altSlice.postcomp i (p := p) (p' := p ≫ i) rfl
  have hG : ∀ c, (altSlice.postcomp g (p := p ≫ i) (p' := p')
      (by rw [Category.assoc, hig, hp])).app _ (I.app (op ⦋0⦌) c) =
        (altSlice.postcomp F hp).app _ c := fun c =>
    altSlice.obj_ext ((Category.assoc _ _ _).trans (congrArg (c.1.1 ≫ ·) hig))
      ((Category.assoc _ _ _).trans (congrArg (c.1.2 ≫ ·) hig))
  obtain ⟨e'⟩ := SSet.KanHomotopy.nonempty_edge_of_rlp _ (altSlice.trivialFibrations_postcomp hg
    (p := p ≫ i) (p' := p') (by rw [Category.assoc, hig, hp])) (e₀ := I.app _ a) (e₁ := I.app _ b)
    (e.ofEq (hG a).symm (hG b).symm)
  have hI : ∀ c, (altSlice.postcomp f (p := p ≫ i) (p' := p)
      (by rw [Category.assoc, hif, Category.comp_id])).app _ (I.app (op ⦋0⦌) c) = c := fun c =>
    altSlice.obj_ext ((Category.assoc _ _ _).trans ((congrArg (c.1.1 ≫ ·) hif).trans
      (Category.comp_id _))) ((Category.assoc _ _ _).trans ((congrArg (c.1.2 ≫ ·) hif).trans
        (Category.comp_id _)))
  exact ⟨(e'.map (altSlice.postcomp f (p := p ≫ i) (p' := p)
    (by rw [Category.assoc, hif, Category.comp_id]))).ofEq (hI a) (hI b)⟩

end InfinityCat
