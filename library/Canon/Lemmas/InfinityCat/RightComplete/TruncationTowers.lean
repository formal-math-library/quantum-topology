import Canon.Lemmas.InfinityCat.DiagramCoreflection.Pointwise
import Canon.Lemmas.InfinityCat.RightComplete.DegreeCoreflector
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Truncation towers

The right completion of a t-structure consists of the towers `G` on the integers in which every
`G k → G l` is a truncation edge at `k`.  The tower of the coreflections of the terms of a tower `X`
is one exactly when, for all `k ≤ l`, the coreflector onto the objects of degree at least `-k`
inverts `X k → X l`.

## Main definitions and results

* `InfinityCat.connectiveTowers`: the towers whose `k`-th term has degree at least `-k`.
* `InfinityCat.truncationTowers`: the objects of the right completion.
* `InfinityCat.source_mem_truncationTowers_iff`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

/-- A transformation that is invertible at the ends of an edge relates the values of its ends at
this edge. -/
theorem isInvertibleEdge_map_iff_of_components {K X : SSet.{u}} [Quasicategory X]
    (h : K ⊗ Δ[1] ⟶ X) {F G : K ⟶ X} (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) {x y : K _⦋0⦌}
    (e : Edge x y) (hx : IsInvertibleEdge (MapEdge.component h h₀ h₁ x))
    (hy : IsInvertibleEdge (MapEdge.component h h₀ h₁ y)) :
    IsInvertibleEdge (e.map F) ↔ IsInvertibleEdge (e.map G) := by
  rw [CoreKan.isInvertibleEdge_iff_isIso] at hx hy ⊢
  rw [CoreKan.isInvertibleEdge_iff_isIso]
  refine (isIso_comp_right_iff (Truncated.HomotopyCategory.homMk (e.map F).toTruncated)
    (Truncated.HomotopyCategory.homMk (MapEdge.component h h₀ h₁ y).toTruncated)).symm.trans ?_
  rw [← homMk_component_square h h₀ h₁ e]
  exact isIso_comp_left_iff _ _

/-- A map inverts the values at an edge of both ends of an arrow of diagrams, or neither, when it
inverts the values of the arrow at the ends of the edge. -/
theorem isInvertibleEdge_homOfVertex_iff {K D : SSet.{u}} [Quasicategory D] (R : C ⟶ D)
    {a b : ((ihom K).obj C) _⦋0⦌} (g : Edge a b) {k l : K _⦋0⦌} (e : Edge k l)
    (hk : IsInvertibleEdge ((g.map (SSet.evalAt C k)).map R))
    (hl : IsInvertibleEdge ((g.map (SSet.evalAt C l)).map R)) :
    IsInvertibleEdge ((e.map (homOfVertex a)).map R) ↔
      IsInvertibleEdge ((e.map (homOfVertex b)).map R) := by
  let θ := SSet.yonedaEquiv.symm g.edge
  have hend : ∀ (i : Fin 2) {v}, θ.app _ (stdSimplex.obj₀Equiv.symm i) = v →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ MonoidalClosed.uncurry θ ≫ R =
        homOfVertex v ≫ R := fun i v hv => by
    rw [← Category.assoc, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry, hv,
      InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex]
  have h₀ := hend 0 ((yonedaEquiv_symm_app_vertex_zero _).trans g.src_eq)
  have h₁ := hend 1 ((yonedaEquiv_symm_app_vertex_one _).trans g.tgt_eq)
  have hcomp : ∀ v : K _⦋0⦌, IsInvertibleEdge ((g.map (SSet.evalAt C v)).map R) →
      IsInvertibleEdge (MapEdge.component (MonoidalClosed.uncurry θ ≫ R) h₀ h₁ v) := fun v hv =>
    isInvertibleEdge_of_edge_eq (f := (g.map (SSet.evalAt C v)).map R) (congrArg (R.app _)
      ((Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans (congrArg SSet.yonedaEquiv
        ((SSet.yonedaEquiv_symm_comp _ _).symm.trans (comp_evalAt θ v))))) hv
  exact isInvertibleEdge_map_iff_of_components _ h₀ h₁ e (hcomp k hk) (hcomp l hl)

/-- The towers whose `k`-th term has degree at least `-k`. -/
abbrev connectiveTowers (P : Set (C _⦋0⦌)) : Set (((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌) :=
  diagramMembers fun k => connectiveFrom C P (-(nerveEquiv k).down)

/-- The objects of the right completion. -/
abbrev truncationTowers (P Q : Set (C _⦋0⦌)) : Set (((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌) :=
  {G | ∀ (k l : ℤ) (h : k ≤ l), IsTruncationEdge C P Q k
    (orderEdge (show ULift.up.{u} k ≤ ULift.up.{u} l from h) ≫ homOfVertex G)}

/-- Edges of the integers are inequalities. -/
theorem down_le_of_edge {k l : (nerve (ULift.{u} ℤ)) _⦋0⦌} (e : Edge k l) :
    (nerveEquiv k).down ≤ (nerveEquiv l).down := by
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨l, rfl⟩ := nerveEquiv.symm.surjective l
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  exact show k ≤ l from leOfHom f

/-- The classes of objects of degree at least `-k` grow with `k`. -/
theorem connectiveFrom_subset_of_edge (h : IsTStructure C P Q)
    {k l : (nerve (ULift.{u} ℤ)) _⦋0⦌} (e : Edge k l) :
    connectiveFrom C P (-(nerveEquiv k).down) ⊆ connectiveFrom C P (-(nerveEquiv l).down) :=
  SatakeTheory.DerivedFoundations.connectiveFrom_antitone h (neg_le_neg (down_le_of_edge e))

/-- The objects of the right completion, read on the edges of the integers. -/
theorem mem_truncationTowers_iff {G : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌} :
    G ∈ truncationTowers P Q ↔ ∀ {k l : (nerve (ULift.{u} ℤ)) _⦋0⦌} (e : Edge k l),
      IsTruncationEdge C P Q (nerveEquiv k).down
        (SSet.yonedaEquiv.symm (e.map (homOfVertex G)).edge) := by
  refine ⟨fun H k l e => ?_, fun H k l hkl => ?_⟩
  · obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨l, rfl⟩ := nerveEquiv.symm.surjective l
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    have := H k.down l.down (show k ≤ l from leOfHom f)
    rwa [orderEdge_comp] at this
  · rw [orderEdge_comp]
    exact H (nerve.edgeMk (homOfLE (show ULift.up.{u} k ≤ ULift.up l from hkl)))

/-- Truncation edges are inverted by the coreflectors onto smaller classes. -/
theorem IsCoreflector.isInvertibleEdge_map_of_isTruncationEdge {k l : ℤ} (hkl : k ≤ l)
    {R : C ⟶ (fullSubcomplex C (connectiveFrom C P (-k)) : SSet.{u})} (hR : IsCoreflector R)
    (h : IsTStructure C P Q) {x y : C _⦋0⦌} {e : Edge x y}
    (he : IsTruncationEdge C P Q l (SSet.yonedaEquiv.symm e.edge)) : IsInvertibleEdge (e.map R) :=
  (hR.isInvertibleEdge_map_iff e).2 fun w hw => ((isTruncationEdge_iff_bijective h l e).1 he).2 w
    (SatakeTheory.DerivedFoundations.connectiveFrom_antitone h (neg_le_neg hkl) hw)

variable {R : ∀ k : ℤ, C ⟶ (fullSubcomplex C (connectiveFrom C P (-k)) : SSet.{u})}
  (hR : ∀ k, IsCoreflector (R k)) (h : IsTStructure C P Q)
include hR h

/-- The objects of the right completion, read through the coreflectors. -/
theorem mem_truncationTowers_iff_isInvertibleEdge
    {G : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌} :
    G ∈ truncationTowers P Q ↔ G ∈ connectiveTowers P ∧
      ∀ {k l : (nerve (ULift.{u} ℤ)) _⦋0⦌} (e : Edge k l),
        IsInvertibleEdge ((e.map (homOfVertex G)).map (R (nerveEquiv k).down)) := by
  rw [mem_truncationTowers_iff]
  have hterm : ∀ k, (SSet.evalAt C k).app _ G = (homOfVertex G).app _ k := fun k =>
    evalAt_app_eq_homOfVertex_app _ _
  refine ⟨fun H => ⟨fun k => ?_, fun {k l} e => ?_⟩, fun H k l e => ?_⟩
  · rw [hterm]
    exact (((hR _).isTruncationEdge_iff h _).1 (H (Edge.id k))).1
  · exact (((hR _).isTruncationEdge_iff h _).1 (H e)).2
  · exact ((hR _).isTruncationEdge_iff h _).2 ⟨hterm k ▸ H.1 k, H.2 e⟩

omit hR in
/-- The `k`-th term of a truncation tower has degree at least `-k`. -/
theorem truncationTowers_subset : truncationTowers P Q ⊆ connectiveTowers P := fun G hG k => by
  have hk := mem_truncationTowers_iff.1 hG (Edge.id k)
  rw [isTruncationEdge_iff_bijective h] at hk
  exact (evalAt_app_eq_homOfVertex_app G k).symm ▸ hk.1

/-- The tower of the covers of the terms of a tower is a truncation tower exactly when the
coreflectors invert the maps of this tower. -/
theorem source_mem_truncationTowers_iff {a b : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌}
    {g : Edge a b} (hg : ∀ k, IsTruncationEdge C P Q (nerveEquiv k).down
      (SSet.yonedaEquiv.symm (g.map (SSet.evalAt C k)).edge)) :
    a ∈ truncationTowers P Q ↔ ∀ {k l : (nerve (ULift.{u} ℤ)) _⦋0⦌} (e : Edge k l),
      IsInvertibleEdge ((e.map (homOfVertex b)).map (R (nerveEquiv k).down)) := by
  have := h.isStableCategory.quasicategory
  have hQ : ∀ k : ℤ, Quasicategory (fullSubcomplex C (connectiveFrom C P (-k)) : SSet.{u}) :=
    fun k => quasicategory_fullSubcomplex _
  refine (mem_truncationTowers_iff_isInvertibleEdge hR h).trans ((and_iff_right fun k =>
    (((hR _).isTruncationEdge_iff h _).1 (hg k)).1).trans ?_)
  exact forall_congr' fun k => forall_congr' fun l => forall_congr' fun e =>
    isInvertibleEdge_homOfVertex_iff _ g e
      ((hR _).isInvertibleEdge_map_of_isTruncationEdge le_rfl h (hg k))
      ((hR _).isInvertibleEdge_map_of_isTruncationEdge (down_le_of_edge e) h (hg l))

/-- The right completion is closed under equivalence. -/
theorem mem_truncationTowers_of_isInvertibleEdge {a b : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌}
    {g : Edge a b} (hg : IsInvertibleEdge g) (hb : b ∈ truncationTowers P Q) :
    a ∈ truncationTowers P Q := by
  have := h.isStableCategory.quasicategory
  have hQ : ∀ k : ℤ, Quasicategory (fullSubcomplex C (connectiveFrom C P (-k)) : SSet.{u}) :=
    fun k => quasicategory_fullSubcomplex _
  rw [mem_truncationTowers_iff_isInvertibleEdge hR h] at hb ⊢
  refine ⟨fun k => ?_, fun {k l} e => (isInvertibleEdge_homOfVertex_iff _ g e
    ((hg.map _).map _) ((hg.map _).map _)).2 (hb.2 e)⟩
  have := (CoreKan.isInvertibleEdge_iff_isIso _).1 (hg.map (SSet.evalAt C k))
  exact (FurtherTheory.isTStructure_degree h _).connective_of_iso
    ⟨(asIso (Truncated.HomotopyCategory.homMk (g.map (SSet.evalAt C k)).toTruncated)).symm⟩
    (hb.1 k)

end InfinityCat
