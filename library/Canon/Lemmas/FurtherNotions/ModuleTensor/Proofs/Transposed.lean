import Canon.InfinityCat.TensorPairing.Proofs.Transpose
import Canon.Lemmas.FurtherNotions.ModuleTensor.Mate

/-!
# A transformation with a given mate

Let `F ⊣ U` and `J ⊣ J'` be adjunctions of infinity-categories over a base, and let `θ` be a natural
equivalence from `J'` followed by an action to a pairing followed by `U`.  If its composites with
the unit of `J ⊣ J'` are universal arrows to `U`, then `θ` is the mate of a natural equivalence: the
free object on the value of the action is the value of the pairing at the free object.

See more: Lurie, *Higher algebra*, Definition 4.7.4.13 and Theorem 4.8.4.6.

## Main results

* `FurtherNotions.exists_transformation_of_free`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace FurtherNotions

variable {B : SSet.{u}} [Quasicategory B]
  {M₀ T₀ Z₀ L₀ : SSet.QCat.{u}} {mM : M₀.obj ⟶ B} {mT : T₀.obj ⟶ B} {mZ : Z₀.obj ⟶ B}
  {mL : L₀.obj ⟶ B} [InnerFibration mM] [InnerFibration mT]
  {F : M₀ ⟶ T₀} {U : T₀ ⟶ M₀} {adj : InfinityCat.Adjunction F U} {J : Z₀ ⟶ L₀} {J' : L₀ ⟶ Z₀}
  {adjJ : InfinityCat.Adjunction J J'} {act : Z₀.obj ⟶ M₀.obj} {P : L₀.obj ⟶ T₀.obj}

/-- **A natural equivalence whose composites with the unit are universal is the mate of one.** -/
theorem exists_transformation_of_free (hadj : adj.IsOver mM mT) (hadjJ : adjJ.IsOver mZ mL)
    (hact : act ≫ mM = mZ) (hP : P ≫ mT = mL)
    {θ : L₀.obj ⊗ Δ[1] ⟶ M₀.obj} (hθ : θ ≫ mM = fst _ _ ≫ mL)
    (hθ₀ : ι₀ ≫ θ = J'.hom ≫ act) (hθ₁ : ι₁ ≫ θ = P ≫ U.hom)
    (hθi : IsInvertibleTransformation θ)
    (hfree : ∀ (z : Z₀.obj _⦋0⦌)
      (a : Edge (act.app _ z) (act.app _ (J'.hom.app _ (J.hom.app _ z))))
      (b : Edge (act.app _ (J'.hom.app _ (J.hom.app _ z)))
        (U.hom.app _ (P.app _ (J.hom.app _ z))))
      (e : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.hom.app _ z)))),
      a.edge = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ adjJ.unit ≫ act) →
      b.edge = SSet.yonedaEquiv (lift (SSet.const (J.hom.app _ z)) (𝟙 Δ[1]) ≫ θ) →
      HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
          HomotopyCategory.homMk e.toTruncated →
      IsUniversalArrow U.hom e) :
    ∃ (ν : Z₀.obj ⊗ Δ[1] ⟶ T₀.obj) (h₀ : ι₀ ≫ ν = act ≫ F.hom) (h₁ : ι₁ ≫ ν = J.hom ≫ P),
      ν ≫ mT = fst _ _ ≫ mZ ∧ IsInvertibleTransformation ν ∧
        ∀ l, IsIso (mateAt adj adjJ h₀ h₁ l) := by
  have : Quasicategory M₀.obj := M₀.property
  have : Quasicategory T₀.obj := T₀.property
  -- the action and its composites with the free objects, as sections of `mM`
  let x := sectionVertex (π := mM) (P := fun _ => True) act hact trivial
  let w := sectionVertex (π := mM) (P := fun _ => True) (J.hom ≫ J'.hom ≫ act)
    (by rw [Category.assoc, Category.assoc, hact, hadjJ.2.1, hadjJ.1]) trivial
  let y := sectionVertex (π := mT) (P := fun _ => True) (J.hom ≫ P)
    (by rw [Category.assoc, hP, hadjJ.1]) trivial
  let postU : (sectionsWith mT mZ (fun _ => True) : SSet.{u}) ⟶
      (sectionsWith mM mZ (fun _ => True) : SSet.{u}) :=
    sectionsPostcomposition hadj.2.1 fun _ _ _ => trivial
  have hx : (homVertexEquiv Z₀.obj M₀.obj).symm x.1 = act :=
    homVertexEquiv_symm_sectionVertex ..
  have hy : (homVertexEquiv Z₀.obj T₀.obj).symm y.1 = J.hom ≫ P :=
    homVertexEquiv_symm_sectionVertex ..
  have hw : (homVertexEquiv Z₀.obj M₀.obj).symm w.1 = J.hom ≫ J'.hom ≫ act :=
    homVertexEquiv_symm_sectionVertex ..
  have hUy : (homVertexEquiv Z₀.obj M₀.obj).symm (postU.app _ y).1 = J.hom ≫ P ≫ U.hom := by
    rw [homVertexEquiv_symm_sectionsPostcomposition, hy, Category.assoc]
  obtain ⟨n', hn'⟩ := exists_sectionEdge (x := x) (y := w) (adjJ.unit ≫ act)
    (by rw [Category.assoc, hact, hadjJ.2.2.1])
    (by rw [← Category.assoc, adjJ.ι₀_unit, Category.id_comp, hx])
    (by rw [← Category.assoc, adjJ.ι₁_unit, Category.assoc, hw])
  obtain ⟨t, ht⟩ := exists_sectionEdge (x := w) (y := postU.app _ y) ((J.hom ▷ Δ[1]) ≫ θ)
    (by rw [Category.assoc, hθ, whiskerRight_fst_assoc, hadjJ.1])
    (by rw [ι₀_comp_assoc, hθ₀, hw]) (by rw [ι₁_comp_assoc, hθ₁, hUy])
  let SM : SSet.{u} := sectionsWith mM mZ fun _ => True
  have : Quasicategory SM := inferInstanceAs (Quasicategory (sectionsWith mM mZ _ : SSet.{u}))
  let n₂ := HomotopyCategory.homMk n'.toTruncated
  let t₂ := HomotopyCategory.homMk t.toTruncated
  obtain ⟨κ, hκ⟩ := TwoCells.exists_homMk_eq (n₂ ≫ t₂)
  obtain ⟨n, ψ, hn, hψ, heq⟩ := hadj.exists_transpose κ fun z e he => by
    have hact' : ((homVertexEquiv Z₀.obj M₀.obj).symm x.1).app _ z = act.app _ z := by rw [hx]
    have hUy' : U.hom.app _ (((homVertexEquiv Z₀.obj T₀.obj).symm y.1).app _ z) =
        U.hom.app _ (P.app _ (J.hom.app _ z)) := by rw [hy]; rfl
    have hw' : ((homVertexEquiv Z₀.obj M₀.obj).symm w.1).app _ z =
        act.app _ (J'.hom.app _ (J.hom.app _ z)) := by rw [hw]; rfl
    have hUy'' : ((homVertexEquiv Z₀.obj M₀.obj).symm (postU.app _ y).1).app _ z =
        U.hom.app _ (P.app _ (J.hom.app _ z)) := by rw [hUy]; rfl
    let e' : Edge (act.app _ z) (U.hom.app _ (P.app _ (J.hom.app _ z))) :=
      Edge.mk e.edge (e.src_eq.trans hact') (e.tgt_eq.trans hUy')
    let a : Edge (act.app _ z) (act.app _ (J'.hom.app _ (J.hom.app _ z))) :=
      Edge.mk (edgeComponent n' z).edge ((edgeComponent n' z).src_eq.trans hact')
        ((edgeComponent n' z).tgt_eq.trans hw')
    let b : Edge (act.app _ (J'.hom.app _ (J.hom.app _ z)))
        (U.hom.app _ (P.app _ (J.hom.app _ z))) :=
      Edge.mk (edgeComponent t z).edge ((edgeComponent t z).src_eq.trans hw')
        ((edgeComponent t z).tgt_eq.trans hUy'')
    have hu : IsUniversalArrow U.hom e' := by
      refine hfree z a b e' ?_ ?_ ?_
      · change SSet.yonedaEquiv _ = _
        rw [hn']
      · change SSet.yonedaEquiv _ = _
        rw [ht, ← Category.assoc]
        refine congrArg (fun φ => SSet.yonedaEquiv (φ ≫ θ))
          (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
      · refine (homMk_comp_eq_of_edge_eq (a₁ := a) (b₁ := b) (c₁ := e')
          (d₁ := Edge.id _) (c := edgeComponent κ z) (d := Edge.id _) ?_ rfl rfl he ?_).trans ?_
        · exact (homMk_edgeComponent_comp hκ.symm z).trans
            ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm
        · rw [Edge.id_edge, Edge.id_edge, hUy'']
        · exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
    intro z'
    obtain ⟨φ, hφ⟩ := (hu.of_edge_eq (d' := ((homVertexEquiv Z₀.obj T₀.obj).symm y.1).app _ z)
      (by rw [hy]; rfl) (e' := Edge.mk e.edge (e.src_eq.trans hact') e.tgt_eq) rfl
      |>.of_edge_eq_of_eq hact'.symm (e' := e) rfl) z'
    exact ⟨φ, hφ⟩
  have hψ₀ : ι₀ ≫ edgeFamily ψ = act ≫ F.hom := by
    rw [ι₀_edgeFamily, homVertexEquiv_symm_sectionsPostcomposition, hx]
  have hψ₁ : ι₁ ≫ edgeFamily ψ = J.hom ≫ P := (ι₁_edgeFamily ψ).trans hy
  refine ⟨edgeFamily ψ, hψ₀, hψ₁, edgeFamily_comp ψ, hψ, fun l => ?_⟩
  -- the mate is the component of `θ`, by the triangle equality
  let k := J'.hom.app _ l
  let ε := component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit l
  have s₁ : HomotopyCategory.homMk (component adj.unit adj.ι₀_unit adj.ι₁_unit
        (act.app _ k)).toTruncated ≫ HomotopyCategory.homMk
          ((component (edgeFamily ψ) hψ₀ hψ₁ k).map U.hom).toTruncated =
      HomotopyCategory.homMk
          ((component adjJ.unit adjJ.ι₀_unit adjJ.ι₁_unit k).map act).toTruncated ≫
        HomotopyCategory.homMk (component θ hθ₀ hθ₁ (J.hom.app _ k)).toTruncated := by
    refine HoCat.square_congr ((homMk_edgeComponent_comp heq k).trans
      (homMk_edgeComponent_comp hκ.symm k).symm) ?_ ?_ ?_ ?_
    · change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
      rw [hn, hx, HoCat.component_whiskerRight]
    · change SSet.yonedaEquiv _ = U.hom.app _ (SSet.yonedaEquiv _)
      rw [edgeFamily_map_sectionsPostcomposition, HoCat.component_comp_map]
    · change SSet.yonedaEquiv _ = act.app _ (SSet.yonedaEquiv _)
      rw [hn', HoCat.component_comp_map]
    · change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
      rw [ht, HoCat.component_whiskerRight]
  have s₂ : HomotopyCategory.homMk (component θ hθ₀ hθ₁ (J.hom.app _ k)).toTruncated ≫
        HomotopyCategory.homMk (ε.map (P ≫ U.hom)).toTruncated =
      HomotopyCategory.homMk (ε.map (J'.hom ≫ act)).toTruncated ≫
        HomotopyCategory.homMk (component θ hθ₀ hθ₁ l).toTruncated :=
    homMk_component_square θ hθ₀ hθ₁ ε
  have s₃ : HomotopyCategory.homMk
        ((component adjJ.unit adjJ.ι₀_unit adjJ.ι₁_unit k).map act).toTruncated ≫
      HomotopyCategory.homMk (ε.map (J'.hom ≫ act)).toTruncated = 𝟙 _ :=
    let A := Truncated.mapHomotopyCategory ((truncation 2).map act)
    (A.map_comp _ _).symm.trans ((congrArg A.map
      (adjJ.homotopyCategoryAdjunction.right_triangle_components (HomotopyCategory.mk l))).trans
        (A.map_id _))
  have e : mateAt adj adjJ hψ₀ hψ₁ l =
      HomotopyCategory.homMk (component θ hθ₀ hθ₁ l).toTruncated :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) s₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) s₂).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) s₃).trans (Category.id_comp _))))))
  rw [e]
  exact (MapEdge.isInvertibleTransformation_iff_at θ hθ₀ hθ₁ l).1 (hθi l)

end FurtherNotions
