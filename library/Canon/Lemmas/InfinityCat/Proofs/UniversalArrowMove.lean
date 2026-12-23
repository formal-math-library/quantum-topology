import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.InfinityCat.PathPointInitial
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowModels
import Canon.Lemmas.InfinityCat.StrictTriangles

/-!
# Moving universal arrows

A strongly initial vertex of the fibre product with a point is a universal arrow, and universal
arrows of left fibrations move along invertible squares of the base.

## Main results

* `DerivedGeometry.pointFibreProduct.exists_universalArrow`: the arrow of a vertex.
* `SSet.leftFibrations.exists_moved_edge`: an edge moved along two triangles.
* `InfinityCat.IsUniversalArrow.exists_moved`: the arrow moved along two triangles.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

/-- A strongly initial vertex of the fibre product with a point carries a universal arrow. -/
theorem DerivedGeometry.pointFibreProduct.exists_universalArrow {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {f : X ⟶ Y} {y : Y _⦋0⦌}
    {q : (pointFibreProduct f y : SSet.{u}) _⦋0⦌} (hq : IsStronglyInitial q) :
    ∃ e : Edge y (f.app _ q.1.1),
      e.edge = (slicePointEdge q.1.2).edge ∧ IsUniversalArrow f e := by
  let e := (slicePointEdge q.1.2).ofEq rfl q.2.symm
  refine ⟨e, rfl, ?_⟩
  obtain ⟨v, hv, hvx, hve⟩ := underObjects.exists_pointFibreProduct e
  have hvq : v = q := Subtype.ext (Prod.ext hvx (eq_of_slicePointEdge_eq hve))
  exact underObjects.isUniversalArrow_of_isStronglyInitial (hv.1 (hvq ▸ hq))

namespace SSet.leftFibrations

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- **Edges move along triangles of the base.**  An edge and edges out of its two ends over two
triangles with one long side have an edge between their ends making two triangles. -/
theorem exists_moved_edge (hq : leftFibrations q) {p p' r r' : X _⦋0⦌} (l : Edge p p')
    (m : Edge p r) (m' : Edge p' r') (σ τ : B _⦋2⦌) (hσ₂ : B.δ 2 σ = q.app _ l.edge)
    (hσ₀ : B.δ 0 σ = q.app _ m'.edge) (hτ : B.δ 2 τ = q.app _ m.edge)
    (hστ : B.δ 1 σ = B.δ 1 τ) :
    ∃ (d : Edge p r') (l' : Edge r r'), q.app _ l'.edge = B.δ 0 τ ∧
      Nonempty (Edge.CompStruct l m' d) ∧ Nonempty (Edge.CompStruct m l' d) := by
  obtain ⟨T, hT, hTf⟩ := hq.exists_lift_faces (n := 1) 1 (by decide)
    (fun j _ => if j = 0 then m'.edge else l.edge) σ
    (isCompatible_symm _ fun j k hj hk hjk => by
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by revert hj hk hjk; decide +revert
      exact (m'.src_eq.trans l.tgt_eq.symm :))
    (fun j hj => by
      obtain rfl | rfl : j = 0 ∨ j = 2 := by revert hj; decide +revert
      · simpa using hσ₀.symm
      · simpa using hσ₂.symm)
  have T₀ : X.δ 0 T = m'.edge := by simpa using hTf 0 (by decide)
  have T₂ : X.δ 2 T = l.edge := by simpa using hTf 2 (by decide)
  let d : Edge p r' := Edge.mk (X.δ 1 T)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T).symm.trans
      ((congrArg (X.δ 1) T₂).trans l.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl T).trans
      ((congrArg (X.δ 0) T₀).trans m'.tgt_eq))
  obtain ⟨S, S₂, S₁, hS⟩ := hq.exists_triangle m.edge d.edge τ (m.src_eq.trans d.src_eq.symm)
    hτ (by rw [← hστ, ← hT]; exact (δ_naturality_apply q 1 T).symm)
  let l' : Edge r r' := Edge.mk (X.δ 0 S)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) S).symm.trans
      ((congrArg (X.δ 0) S₂).trans m.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl S).symm.trans
      ((congrArg (X.δ 0) S₁).trans d.tgt_eq))
  exact ⟨d, l', (δ_naturality_apply q 0 S).trans (congrArg _ hS),
    ⟨Edge.CompStruct.mk T T₂ T₀ rfl⟩, ⟨Edge.CompStruct.mk S S₂ rfl S₁⟩⟩

end SSet.leftFibrations

namespace InfinityCat

variable {B : SSet.{u}} [Quasicategory B] {X V : Over B} {f : X ⟶ V}

/-- **Universal arrows move along invertible squares of the base.** -/
theorem IsUniversalArrow.exists_moved (hX : leftFibrations X.hom) (hV : leftFibrations V.hom)
    {v v' : V.left _⦋0⦌} {x : X.left _⦋0⦌} {e : Edge v (f.left.app _ x)}
    (he : IsUniversalArrow f.left e) (lv : Edge v v')
    (hlv : B.IsInvertibleEdge (V.hom.app _ lv.edge)) (σ τ : B _⦋2⦌)
    (hσ : B.δ 2 σ = V.hom.app _ e.edge) (hinv : B.IsInvertibleEdge (B.δ 0 σ))
    (hτ : B.δ 2 τ = V.hom.app _ lv.edge) (hστ : B.δ 1 σ = B.δ 1 τ) :
    ∃ (x' : X.left _⦋0⦌) (lx : Edge x x') (e' : Edge v' (f.left.app _ x')),
      X.hom.app _ lx.edge = B.δ 0 σ ∧ V.hom.app _ e'.edge = B.δ 0 τ ∧
        IsUniversalArrow f.left e' := by
  have := DerivedGeometry.quasicategory_of_leftFibrations hX
  have := DerivedGeometry.quasicategory_of_leftFibrations hV
  have hfX : ∀ {n : ℕ} (s : X.left _⦋n⦌), V.hom.app _ (f.left.app (op ⦋n⦌) s) = X.hom.app _ s :=
    fun s => congrArg (fun φ : X.left ⟶ B => φ.app _ s) (Over.w f)
  obtain ⟨l, hl, hlq⟩ := hX.exists_lift_edge x (B.δ 0 σ) (by
    rw [← hfX x, ← e.tgt_eq, δ_naturality_apply, ← hσ]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm)
  let lx : Edge x (X.left.δ 0 l) := Edge.mk l hl rfl
  have hlq' : V.hom.app _ (lx.map f.left).edge = B.δ 0 σ := (hfX l).trans hlq
  obtain ⟨m, e', he', ⟨tm⟩, ⟨te⟩⟩ :=
    hV.exists_moved_edge e lv (lx.map f.left) σ τ hσ hlq'.symm hτ hστ
  have hlx := (isInvertibleEdge_iff_isIso_homMk lx).1 (hX.isInvertibleEdge_of_map (hlq.symm ▸ hinv))
  have hm : IsUniversalArrow f.left m := he.of_homMk_eq lx
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tm⟩)
  obtain ⟨I⟩ := hV.isInvertibleEdge_of_map hlv
  let J : lv.InvStruct := I.ofEq rfl
  have h₁ : HomotopyCategory.homMk J.inv.toTruncated ≫ HomotopyCategory.homMk lv.toTruncated =
      𝟙 _ := ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨J.invHomId⟩).trans
    (HomotopyCategory.homMk_id _)
  have h₂ : HomotopyCategory.homMk lv.toTruncated ≫ HomotopyCategory.homMk J.inv.toTruncated =
      𝟙 _ := ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨J.homInvId⟩).trans
    (HomotopyCategory.homMk_id _)
  have : IsIso (HomotopyCategory.homMk J.inv.toTruncated) := ⟨_, h₁, h₂⟩
  refine ⟨_, lx, e', hlq, he',
    hm.precomp_of_isIso J.inv ?_⟩
  rw [← (TwoCells.nonempty_compStruct_iff lv e' m).1 ⟨te⟩,
    reassoc_of% h₁]

end InfinityCat
