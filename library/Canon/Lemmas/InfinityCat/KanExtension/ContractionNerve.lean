import Canon.Lemmas.InfinityCat.BecomesCoCartesian
import Canon.Lemmas.InfinityCat.CartesianBaseChange
import Canon.Lemmas.InfinityCat.KanExtension.ColimitUnique
import Canon.Lemmas.InfinityCat.KanExtension.Contraction
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Colimit cones on contracted categories over a nerve

Let a category `K` be contracted to a category with a terminal object, as in
`Canon/Lemmas/InfinityCat/KanExtension/Contraction.lean`, and let a diagram on `K` lie over a cone
in the base of a coCartesian fibration over a nerve.  It has a colimit cone over that cone as soon
as the edges of the contraction become coCartesian along the arrows of the cone (compare Lurie,
*Higher topos theory*, Proposition 4.3.1.10).

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_becomesCoCartesian`: the criterion.
* `InfinityCat.NerveCone.exists_isColimitOver_of_becomesCoCartesian`: existence.
* `InfinityCat.NerveCone.IsColimitOver.isCoCartesianEdge_of_contraction`: the arrow from the object
  that goes to a terminal one.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.NerveCone

variable {K K₀ D : Type u} [Category.{v} K] [Category.{v} K₀] [Category.{v} D] {i : K₀ ⥤ K}
  {r : K ⥤ K₀} {X : SSet.{max u v}} {p : X ⟶ nerve D} {γ : Join K (Fin 1) ⥤ D}

/-- The base of a component of a homotopy to the apex. -/
theorem app_component_toApex {H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X} (hH : H ≫ p = toApex γ)
    (z : Join K (Fin 1)) :
    p.app _ (component H (nerveEquiv.symm z : (nerve (Join K (Fin 1))) _⦋0⦌)) =
      ComposableArrows.mk₁ (γ.map ((toPosition K 0).app z)) := by
  refine ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)).trans
    (component_leftHomotopy (Functor.whiskerRight (toPosition K 0) γ) z)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hH)

/-- **A contraction gives colimit cones over a nerve.**  If `r` and `i` contract `K` to a category
in which `r k₀` is terminal, a cone sends its arrow from `k₀` to a coCartesian edge, and the edges
of the contraction become coCartesian along the cone in the base, it is a colimit cone. -/
theorem isColimitOver_of_becomesCoCartesian (hp : IsCoCartesianFibration p) (ε : r ⋙ i ⟶ 𝟭 K)
    {k₀ : K} (ht : IsTerminal (r.obj k₀)) {F : nerve (Join K (Fin 1)) ⟶ X}
    (hF : F ≫ p = nerveMap γ)
    (hε : ∀ k, BecomesCoCartesian p
      ((nerveMap (Join.inclLeft K (Fin 1)) ≫ F).app _ (ComposableArrows.mk₁ (ε.app k)))
        (ComposableArrows.mk₁ (γ.map (Join.edge k (0 : Fin 1)))))
    (h : IsCoCartesianEdge p (F.app _ (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge)) :
    IsColimitOver p F := by
  have := hp.1
  obtain ⟨H, hHp, rfl, hH⟩ := hp.exists_transport_homotopy F (toApex γ)
    ((atEnd_zero_leftHomotopy _).trans hF.symm)
  refine isColimitOver_of_toApex hp γ hH hHp
    (isColimitOver_of_contraction ε ht (fun k ↦ ?_) (h.becomesCoCartesian _ |>.atEnd_one hH))
  refine BecomesCoCartesian.atEnd_one hH ((congrArg₂ (BecomesCoCartesian p) ?_ ?_).mpr (hε k))
  · exact congrArg ((atEnd 0 H).app _) (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  · refine Eq.trans ?_ (app_component_toApex hHp (Join.left k))
    exact congrArg (fun z ↦ p.app _ (component H z)) (ComposableArrows.ext₀ rfl)

/-- **Existence of colimit cones over a nerve.**  A diagram over a cone `γ` in the base has a
colimit cone over `γ`, with a coCartesian arrow from `k₀`, if the edges of the contraction become
coCartesian along `γ`. -/
theorem exists_isColimitOver_of_becomesCoCartesian (hp : IsCoCartesianFibration p)
    (ε : r ⋙ i ⟶ 𝟭 K) {k₀ : K} (ht : IsTerminal (r.obj k₀)) (γ : Join K (Fin 1) ⥤ D)
    (d : nerve K ⟶ X) (hd : d ≫ p = nerveMap (Join.inclLeft K (Fin 1) ⋙ γ))
    (hε : ∀ k, BecomesCoCartesian p (d.app _ (ComposableArrows.mk₁ (ε.app k)))
      (ComposableArrows.mk₁ (γ.map (Join.edge k (0 : Fin 1))))) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = d ∧
      F ≫ p = nerveMap γ ∧ IsColimitOver p F ∧
        IsCoCartesianEdge p (F.app _ (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge) := by
  have := hp.1
  let L : nerve K ⟶ nerve (Join K (Fin 1)) := nerveMap (Join.inclLeft K (Fin 1))
  obtain ⟨l, hlp, hl₀, hl⟩ := hp.exists_transport_homotopy d (Δ[1] ◁ L ≫ toApex γ) (by
    refine (atEnd_whiskerLeft 0 L _).trans ?_
    rw [atEnd_zero_leftHomotopy, hd]
    rfl)
  have hlb (k : K) : p.app _ (component l (nerveEquiv.symm k : (nerve K) _⦋0⦌)) =
      ComposableArrows.mk₁ (γ.map (Join.edge k (0 : Fin 1))) := by
    refine ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hlp)))).trans ?_
    refine (component_comp (toApex γ) L _).trans (Eq.trans ?_
      (component_leftHomotopy (Functor.whiskerRight (toPosition K 0) γ) (Join.left k)))
    exact congrArg (component (toApex γ)) (ComposableArrows.ext₀ rfl)
  obtain ⟨F₁, hF₁d, hF₁p, hF₁, hk₁⟩ := exists_isColimitOver_of_contraction hp ε ht (atEnd 1 l)
    (SSet.const (nerveEquiv.symm (γ.obj (.right 0)))) (by
      refine ((Category.assoc _ _ _).trans (congrArg _ hlp)).trans
        ((atEnd_whiskerLeft 1 L _).trans ?_)
      rw [atEnd_one_toApex]) fun k ↦ by
      refine BecomesCoCartesian.atEnd_one hl ((congrArg₂ (BecomesCoCartesian p) ?_ ?_).mpr (hε k))
      · exact congrArg (fun φ : nerve K ⟶ X ↦ φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (ε.app k))) hl₀
      · refine Eq.trans ?_ (hlb k)
        exact congrArg (fun z ↦ p.app _ (component l z)) (ComposableArrows.ext₀ rfl)
  obtain ⟨H, hHp, hH₁, hHL, hH⟩ := exists_homotopy_toApex γ hlp hl hF₁p hF₁d
  refine ⟨atEnd 0 H, ?_, ?_, isColimitOver_of_toApex hp γ hH hHp
    ((congrArg (IsColimitOver p) hH₁).mpr hF₁), ?_⟩
  · rw [← atEnd_whiskerLeft, hHL]
    exact hl₀
  · exact (Category.assoc _ _ _).trans ((congrArg _ hHp).trans (atEnd_zero_leftHomotopy _))
  · obtain ⟨σ, τ, hσ₂, hσ₀, hτ₂, hτ₀, h₁⟩ := exists_homotopy_triangles H
      (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge
    rw [← hσ₂]
    refine Straightening.isCoCartesianEdge_first_of_quasicategory hp.1 σ
      (s := nerveEquiv.symm (γ.obj (.right 0))) ?_ (hσ₀ ▸ hH _)
      (h₁ ▸ IsCoCartesianEdge.long_of_triangle hp.1 τ (hτ₂ ▸ hH _) (hτ₀ ▸ hH₁ ▸ hk₁))
    rw [hσ₀]
    refine (congrArg (fun z ↦ p.app _ (component H z)) (ComposableArrows.ext₀ rfl)).trans
      ((app_component_toApex hHp (Join.right 0)).trans ?_)
    exact (congrArg ComposableArrows.mk₁ (γ.map_id _)).trans (nerve.σ₀_mk₀_eq _).symm

/-! ### The arrow from the terminal object -/

section Leg

variable {K K₀ D : Type u} [Category.{0} K] [Category.{0} K₀] [Category.{0} D] {i : K₀ ⥤ K}
  {r : K ⥤ K₀} {X : SSet.{u}} {p : X ⟶ nerve D} {γ : Join K (Fin 1) ⥤ D}

/-- **A colimit cone has a coCartesian arrow from `k₀`**, if the edges of the contraction become
coCartesian along the cone in the base. -/
theorem IsColimitOver.isCoCartesianEdge_of_contraction (hp : IsCoCartesianFibration p)
    (ε : r ⋙ i ⟶ 𝟭 K) {k₀ : K} (ht : IsTerminal (r.obj k₀)) {F : nerve (Join K (Fin 1)) ⟶ X}
    (hF : F ≫ p = nerveMap γ)
    (hε : ∀ k, BecomesCoCartesian p
      ((nerveMap (Join.inclLeft K (Fin 1)) ≫ F).app _ (ComposableArrows.mk₁ (ε.app k)))
        (ComposableArrows.mk₁ (γ.map (Join.edge k (0 : Fin 1)))))
    (h : IsColimitOver p F) :
    IsCoCartesianEdge p (F.app _ (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge) := by
  have := hp.1
  have := quasicategory_of_innerFibration p
  let L := nerveMap (Join.inclLeft K (Fin 1))
  obtain ⟨F', hF', hF'p, hF'c, he⟩ := exists_isColimitOver_of_becomesCoCartesian hp ε ht γ (L ≫ F)
    ((Category.assoc _ _ _).trans (congrArg (L ≫ ·) hF)) hε
  refine IsCoCartesianEdge.of_areNaturallyEquivalent hp.1
    (areNaturallyEquivalent_of_isColimitOver hp hF'c h (hF.trans hF'p.symm) (fst _ _ ≫ L ≫ F)
      ((ι₀_fst_assoc _ _).trans hF'.symm) (ι₁_fst_assoc _ _) ?_ fun k ↦ ?_) he
  · rw [Category.assoc, Category.assoc, hF, hF'p]
  · exact isInvertibleEdge_of_edge_eq (f := Edge.id ((L ≫ F).app _ k))
      (component_fst_comp (L ≫ F) k).symm (isInvertibleEdge_id _)

end Leg

end InfinityCat.NerveCone
