import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Exchange for edges over a thin category

Let `p` be an inner fibration to the nerve of a thin category.  In a commutative square of `p`
with Cartesian vertical edges and coCartesian bottom edge the top edge is coCartesian, if there
is some square over the same square with the same bottom source in which all four edges are of
those kinds: this is how base change makes the forward legs of correspondences coCartesian.

## Main results

* `InfinityCat.isCoCartesianEdge_of_exchange`.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {P : Type u} [Category.{v} P] [Quiver.IsThin P] {X : SSet.{max u v}} {p : X ⟶ nerve P}

/-- Simplices of the nerve of a thin category with the same objects are equal. -/
theorem nerve_ext_of_thin {n : ℕ} {s t : (nerve P) _⦋n⦌}
    (h : ∀ i, (s : ComposableArrows P n).obj i = (t : ComposableArrows P n).obj i) : s = t :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- Edges over the same objects of a thin category lie over the same edge. -/
theorem app_edge_congr_of_thin {a b a' b' : X _⦋0⦌} (e : Edge a b) (e' : Edge a' b')
    (ha : p.app _ a = p.app _ a') (hb : p.app _ b = p.app _ b') :
    p.app _ e.edge = p.app _ e'.edge := by
  refine nerve_ext_of_thin fun i => ?_
  fin_cases i
  · exact congrArg (fun c : ComposableArrows P 0 => c.obj 0)
      (((e.map p).src_eq).trans (ha.trans (e'.map p).src_eq.symm))
  · exact congrArg (fun c : ComposableArrows P 0 => c.obj 0)
      (((e.map p).tgt_eq).trans (hb.trans (e'.map p).tgt_eq.symm))

/-- An edge between objects over the same object lies over a degenerate edge. -/
theorem app_edge_of_thin {a b : X _⦋0⦌} (e : Edge a b) (h : p.app _ a = p.app _ b) :
    p.app _ e.edge = (nerve P).σ 0 (p.app _ a) :=
  (app_edge_congr_of_thin e (Edge.id a) rfl h.symm).trans (σ_naturality_apply p 0 a)

variable [InnerFibration p] [Quasicategory X]

/-- An edge factors through a Cartesian edge with its image. -/
theorem IsCartesianEdge.exists_over {a b c : X _⦋0⦌} {e : Edge b c}
    (he : SSet.IsCartesianEdge p e.edge) (f : Edge a c) (h : p.app _ a = p.app _ b) :
    ∃ r : Edge a b,
      HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
        HomotopyCategory.homMk f.toTruncated ∧
      (SSet.IsCartesianEdge p f.edge → X.IsInvertibleEdge r.edge) := by
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex he f.edge
    (f.tgt_eq.trans e.tgt_eq.symm) ((nerve P).σ 0 (p.app _ e.edge))
    (δ_comp_σ_self_apply 0 _)
    ((δ_comp_σ_succ_apply 0 _).trans (app_edge_congr_of_thin e f h.symm rfl))
  let r : Edge a b := Edge.mk (X.δ 2 σ)
    ((δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl σ).trans
      ((congrArg (X.δ 1) hσ₁).trans f.src_eq))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).trans
      ((congrArg (X.δ 1) hσ₀).trans e.src_eq))
  refine ⟨r, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk σ rfl hσ₀ hσ₁).toTruncated,
    fun hf => ?_⟩
  exact (isInvertibleEdge_iff_edge r).1 (IsCartesianEdge.isInvertibleEdge_of_degenerate
    inferInstance r (IsCartesianEdge.first_of_triangle inferInstance σ (hσ₀ ▸ he) (hσ₁ ▸ hf))
    (app_edge_of_thin r h))

/-- **Exchange.** -/
theorem isCoCartesianEdge_of_exchange {x x' y y' a b c : X _⦋0⦌} {e : Edge x x'} {f : Edge x y}
    {f' : Edge x' y'} {g : Edge y y'}
    (sq : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk f'.toTruncated =
      HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated)
    (he : SSet.IsCartesianEdge p e.edge) (hf' : IsCoCartesianEdge p f'.edge)
    (hg : SSet.IsCartesianEdge p g.edge)
    {e₁ : Edge a x'} {f₁ : Edge a b} {f₁' : Edge x' c} {g₁ : Edge b c}
    (sq₁ : HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk f₁'.toTruncated =
      HomotopyCategory.homMk f₁.toTruncated ≫ HomotopyCategory.homMk g₁.toTruncated)
    (he₁ : SSet.IsCartesianEdge p e₁.edge) (hf₁ : IsCoCartesianEdge p f₁.edge)
    (hf₁' : IsCoCartesianEdge p f₁'.edge) (hg₁ : SSet.IsCartesianEdge p g₁.edge)
    (ha : p.app _ a = p.app _ x) (hb : p.app _ b = p.app _ y) (hc : p.app _ c = p.app _ y') :
    IsCoCartesianEdge p f.edge := by
  have hp : InnerFibration p := inferInstance
  -- the sources
  obtain ⟨r, hr, hri⟩ := IsCartesianEdge.exists_over he₁ e ha.symm
  -- the bottom targets
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := hf₁'.exists_two_simplex f'.edge (f'.src_eq.trans f₁'.src_eq.symm)
    ((nerve P).σ 1 (p.app _ f₁'.edge)) (δ_comp_σ_succ_apply 1 _)
    ((δ_comp_σ_self_apply 1 _).trans (app_edge_congr_of_thin f₁' f' rfl hc))
  let w : Edge c y' := Edge.mk (X.δ 0 σ)
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).symm.trans
      ((congrArg (X.δ 0) hσ₂).trans f₁'.tgt_eq))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ).symm.trans
      ((congrArg (X.δ 0) hσ₁).trans f'.tgt_eq))
  have hw : HomotopyCategory.homMk f₁'.toTruncated ≫ HomotopyCategory.homMk w.toTruncated =
      HomotopyCategory.homMk f'.toTruncated :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk σ hσ₂ rfl hσ₁).toTruncated
  have hwi : X.IsInvertibleEdge w.edge := IsCoCartesianEdge.invStruct_of_degenerate
    (IsCoCartesianEdge.second_of_triangle hp σ (hσ₂ ▸ hf₁') (hσ₁ ▸ hf'))
    (app_edge_of_thin w hc)
  -- the vertical edge into the given target
  obtain ⟨g', hg'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk g₁.toTruncated ≫
      HomotopyCategory.homMk w.toTruncated)
  obtain ⟨sg⟩ := (TwoCells.nonempty_compStruct_iff g₁ w g').2 hg'.symm
  have hg'c : SSet.IsCartesianEdge p g'.edge := by
    rw [← sg.d₁]
    refine IsCartesianEdge.long_of_triangle hp sg.simplex ?_ (sg.d₂ ▸ hg₁)
    rw [sg.d₀]
    exact isCartesianEdge_of_isInvertibleEdge hp w
      ((isInvertibleEdge_iff_edge w).2 hwi)
  obtain ⟨v, hv, hvi⟩ := IsCartesianEdge.exists_over hg g' hb
  -- the top edge through the model
  obtain ⟨η, hη⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk r.toTruncated ≫
      HomotopyCategory.homMk f₁.toTruncated)
  obtain ⟨sη⟩ := (TwoCells.nonempty_compStruct_iff r f₁ η).2 hη.symm
  obtain ⟨η', hη'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk η.toTruncated ≫
      HomotopyCategory.homMk v.toTruncated)
  obtain ⟨sη'⟩ := (TwoCells.nonempty_compStruct_iff η v η').2 hη'.symm
  have hηc : IsCoCartesianEdge p η.edge := by
    rw [← sη.d₁]
    refine IsCoCartesianEdge.long_of_triangle hp sη.simplex ?_ (sη.d₀ ▸ hf₁)
    rw [sη.d₂]
    exact isCoCartesianEdge_of_isInvertibleEdge hp r (hri he)
  have hη'c : IsCoCartesianEdge p η'.edge := by
    rw [← sη'.d₁]
    refine IsCoCartesianEdge.long_of_triangle hp sη'.simplex (sη'.d₂ ▸ hηc) ?_
    rw [sη'.d₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hp v (hvi hg'c)
  have key : HomotopyCategory.homMk η'.toTruncated = HomotopyCategory.homMk f.toTruncated := by
    refine IsCartesianEdge.eq_of_comp_eq hg (Subsingleton.elim _ _) ?_
    rw [hη', hη, Category.assoc, Category.assoc, hv, hg', ← reassoc_of% sq₁, hw, reassoc_of% hr]
    exact sq
  obtain ⟨sf⟩ := (TwoCells.nonempty_compStruct_iff η' (Edge.id y) f).2 (by
    refine Eq.trans ?_ key
    exact (congrArg (HomotopyCategory.homMk η'.toTruncated ≫ ·) (HomotopyCategory.homMk_id
        _)).trans (Category.comp_id _))
  rw [← sf.d₁]
  refine IsCoCartesianEdge.long_of_triangle hp sf.simplex (sf.d₂ ▸ hη'c) ?_
  rw [sf.d₀]
  exact isCoCartesianEdge_σ hp y

end InfinityCat
