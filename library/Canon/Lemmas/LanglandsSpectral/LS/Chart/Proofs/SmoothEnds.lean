import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientDiagonal
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothCoverDescent

/-!
# Paths of a stack with a smooth atlas by a point are smooth over their ends

Let a left fibration over animated algebras have affine paths and a point `v` whose slice is a
trivial fibration over the algebras and smooth affine over it, and let every point be, after an
étale covering, under `v`.  Over a pair whose second member is under `v` the paths are the slice of
`v`; so, as smoothness of affine maps descends, the paths are smooth affine over all pairs.

## Main results

* `LanglandsSpectral.isPullback_reflSlice`: paths over the pairs with a point of the slice.
* `LanglandsSpectral.isAffineMorphismWith_ends_of_covering`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open InfinityCat.LeftLocalization

noncomputable section

namespace LanglandsSpectral

variable {A B Y : SSet.{u}}

/-- The pairs of a point and a point of `A`, as pairs of points. -/
def pairsWith (q : Y ⟶ B) (σ : A ⟶ Y) : pullback q (σ ≫ q) ⟶ pullback q q :=
  pullback.lift (pullback.fst q (σ ≫ q)) (pullback.snd q (σ ≫ q) ≫ σ)
    (by rw [Category.assoc]; exact pullback.condition)

/-- The first component of a pair with a section. -/
@[reassoc (attr := simp)]
theorem pairsWith_fst (q : Y ⟶ B) (σ : A ⟶ Y) :
    pairsWith q σ ≫ pullback.fst q q = pullback.fst q (σ ≫ q) :=
  pullback.lift_fst _ _ _

/-- The second component of a pair with a section is moved by the section. -/
@[reassoc (attr := simp)]
theorem pairsWith_snd (q : Y ⟶ B) (σ : A ⟶ Y) :
    pairsWith q σ ≫ pullback.snd q q = pullback.snd q (σ ≫ q) ≫ σ :=
  pullback.lift_snd _ _ _

/-- A point of `A` with the constant path at its image. -/
def reflSlice (q : Y ⟶ B) (σ : A ⟶ Y) : A ⟶ pullback (pairsWith q σ) (VerticalPath.ends q) :=
  pullback.lift (pullback.lift σ (𝟙 A) (by rw [Category.id_comp])) (σ ≫ VerticalPath.refl q) (by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pairsWith_fst, pullback.lift_fst, Category.assoc, Category.assoc,
        VerticalPath.ends_fst, VerticalPath.refl_source, Category.comp_id]
    · rw [Category.assoc, pairsWith_snd, pullback.lift_snd_assoc, Category.id_comp, Category.assoc,
        Category.assoc, VerticalPath.ends_snd, VerticalPath.refl_target, Category.comp_id])

/-- The slice of constant paths has the section as first component. -/
theorem reflSlice_fst (q : Y ⟶ B) (σ : A ⟶ Y) :
    reflSlice q σ ≫ pullback.fst _ _ ≫ pullback.fst q (σ ≫ q) = σ := by
  rw [reflSlice, pullback.lift_fst_assoc, pullback.lift_fst]

/-- The pairs with a point of `A` are the base change along the second end. -/
theorem isPullback_pairsWith (q : Y ⟶ B) (σ : A ⟶ Y) :
    IsPullback (pullback.snd q (σ ≫ q)) (pairsWith q σ) σ (pullback.snd q q) := by
  refine IsPullback.of_bot ?_ (pairsWith_snd q σ).symm (IsPullback.of_hasPullback q q).flip
  rw [pairsWith_fst]
  exact (IsPullback.of_hasPullback q (σ ≫ q)).flip

/-- The points of `A` are the constant paths among the paths over pairs with a point of `A`. -/
theorem isPullback_reflSlice (q : Y ⟶ B) (σ : A ⟶ Y) :
    IsPullback (reflSlice q σ) σ (pullback.snd (pairsWith q σ) (VerticalPath.ends q))
      (VerticalPath.refl q) := by
  refine IsPullback.of_right (v₁₃ := pairsWith q σ) ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (pairsWith q σ) (VerticalPath.ends q))
  have hΔ : VerticalPath.refl q ≫ VerticalPath.ends q = pullback.diagonal q := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, VerticalPath.ends_fst, VerticalPath.refl_source, pullback.diagonal_fst]
    · rw [Category.assoc, VerticalPath.ends_snd, VerticalPath.refl_target, pullback.diagonal_snd]
  rw [hΔ, reflSlice, pullback.lift_fst]
  refine IsPullback.of_right (v₁₃ := σ) ?_ (pullback.hom_ext ?_ ?_) (isPullback_pairsWith q σ)
  · rw [pullback.lift_snd, pullback.diagonal_snd]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  · rw [Category.assoc, pairsWith_fst, pullback.lift_fst, Category.assoc, pullback.diagonal_fst,
      Category.comp_id]
  · rw [Category.assoc, pairsWith_snd, pullback.lift_snd_assoc, Category.id_comp, Category.assoc,
      pullback.diagonal_snd, Category.comp_id]

/-- The points of `A` are equivalent to the paths over pairs with a point of `A`. -/
theorem isEquivalence_reflSlice [Quasicategory B] [Quasicategory A] {q : Y ⟶ B} {σ : A ⟶ Y}
    (hq : leftFibrations q) (hσ : leftFibrations σ) : InfinityCat.IsEquivalence
        (reflSlice q σ) := by
  have := quasicategory_of_leftFibrations hq
  have hm : leftFibrations (pairsWith q σ) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) (isPullback_pairsWith q σ) hσ
  have h := isEquivalence_pullback_fst_of_section hq.rlp_monomorphisms_source
    (VerticalPath.refl_source q)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) (pairsWith q σ)
      (VerticalPath.ends q) hm)
  have : Quasicategory
      (pullback (pullback.snd (pairsWith q σ) (VerticalPath.ends q)) (VerticalPath.refl q)) :=
    h.1
  rw [← (isPullback_reflSlice q σ).isoPullback_hom_fst]
  exact (isEquivalence_of_isIso_map _).comp h

variable {k : Type u} [Field k] [CharZero k]

/-- **Paths are smooth over their ends** when the slice of a point `v` is smooth affine and every
point is under `v` after an étale covering. -/
theorem isAffineMorphismWith_ends_of_covering {Y : SSet.{u + 1}} {q : Y ⟶ animatedAlgebras k}
    (hq : leftFibrations q) (hends : IsAffineMorphism (VerticalPath.ends q)) (v : Y _⦋0⦌)
    (hv₀ : trivialFibrations (altSlice.forget (SSet.const v : Δ[0] ⟶ Y) ≫ q))
    (hv : IsAffineMorphismWith q {e | animatedAlgebras.IsSmooth e}
      (altSlice.forget (SSet.const v : Δ[0] ⟶ Y)))
    (hcov : ∀ y : Y _⦋0⦌, ∃ (y' : Y _⦋0⦌) (e : SSet.Edge y y'),
      q.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge v y')) :
    IsAffineMorphismWith (pullback.fst q q ≫ q) {e | animatedAlgebras.IsSmooth e}
      (VerticalPath.ends q) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  have hT := isEquivalence_toAnimated k
  let σ := altSlice.forget (SSet.const v : Δ[0] ⟶ Y)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have := quasicategory_of_leftFibrations hσ
  refine isAffineMorphismWith_of_locally_smooth hT (leftFibrations_diagonalObj hq)
    hq.leftFibrations_ends hends fun z => ?_
  -- move the second point under `v`
  obtain ⟨y₂, e₂, he, ⟨d⟩⟩ := hcov ((pullback.snd q q).app _ z)
  obtain ⟨y₁, e₁, -, hd⟩ := leftFibrations.exists_edge_lift hq ((pullback.fst q q).app _ z)
    ((e₂.map q).ofEq (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := q) (g := q)) _) z).symm rfl)
  obtain ⟨w, hw, -⟩ := exists_slicePointEdge_eq d
  have hy : q.app _ y₁ = q.app _ y₂ := by
    rw [← e₁.tgt_eq, ← e₂.tgt_eq, δ_naturality_apply, δ_naturality_apply, hd]
    rfl
  obtain ⟨z', h₁, h₂⟩ := LeftClass.exists_pullback_vertex (f := q) (g := σ ≫ q) y₁ w
    (hy.trans (congrArg (q.app _) hw.symm))
  let E := yonedaEquiv (pullback.lift (yonedaEquiv.symm e₁.edge) (yonedaEquiv.symm e₂.edge)
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hd]; rfl) : Δ[1] ⟶ pullback q q)
  have hE₁ : (pullback.fst q q).app _ E = e₁.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hE₂ : (pullback.snd q q).app _ E = e₂.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  let m := pairsWith q σ
  have hz₁ : (pullback.fst q q).app _ (m.app _ z') = y₁ := by
    rw [← NatTrans.comp_app_apply, show m ≫ pullback.fst q q = pullback.fst _ _ from
      pullback.lift_fst _ _ _, h₁]
  have hz₂ : (pullback.snd q q).app _ (m.app _ z') = y₂ := by
    rw [← NatTrans.comp_app_apply, show m ≫ pullback.snd q q = pullback.snd _ _ ≫ σ from
      pullback.lift_snd _ _ _, NatTrans.comp_app_apply, h₂, hw]
  refine ⟨m.app _ z', Edge.mk E ?_ ?_, ?_, ?_⟩
  · refine LeftClass.pullback_vertex_ext ?_ ?_
    · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hE₁).trans e₁.src_eq)
    · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hE₂).trans e₂.src_eq)
  · refine LeftClass.pullback_vertex_ext ?_ ?_
    · exact ((δ_naturality_apply _ _ _).trans ((congrArg _ hE₁).trans e₁.tgt_eq)).trans hz₁.symm
    · exact ((δ_naturality_apply _ _ _).trans ((congrArg _ hE₂).trans e₂.tgt_eq)).trans hz₂.symm
  · change q.app _ ((pullback.fst q q).app _ E) ∈ _
    rw [hE₁, hd]
    exact he
  -- the affine under the pair, over the pairs with a point of the slice
  obtain ⟨s₀, hs₀, hs₀y⟩ := exists_slice_vertex y₁
  let τ := altSlice.forget (SSet.const y₁ : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  let f₁ := pullback.fst q (σ ≫ q)
  have hf₁ : trivialFibrations f₁ :=
    trivialFibrations_of_isPullback (IsPullback.of_hasPullback q (σ ≫ q)).flip hv₀
  obtain ⟨s, hs₁, hs₂⟩ := LeftClass.exists_pullback_vertex (f := τ) (g := f₁) s₀ z'
    (hs₀y.trans h₁.symm)
  have hs : IsStronglyInitial s :=
    (isStronglyInitial_app_iff_of_trivialFibration
      (trivialFibrations_of_isPullback (IsPullback.of_hasPullback τ f₁).flip hf₁) s).1
      (hs₁.symm ▸ hs₀)
  have hm : leftFibrations m :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
      (isPullback_pairsWith q σ) hσ
  have hπ : leftFibrations (pullback.snd τ f₁ ≫ m) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) τ f₁ hτ) hm
  -- the paths over it are the slice of `v` over the affine under the first point
  let j := pullback.fst m (VerticalPath.ends q) ≫ f₁
  let g : pullback τ j ⟶ pullback τ f₁ :=
    pullback.lift (pullback.fst τ j) (pullback.snd τ j ≫ pullback.fst m (VerticalPath.ends q))
      (by rw [Category.assoc]; exact pullback.condition)
  have hQ : IsPullback g (pullback.snd τ j ≫ pullback.snd m (VerticalPath.ends q))
      (pullback.snd τ f₁ ≫ m) (VerticalPath.ends q) := by
    refine IsPullback.flip (IsPullback.paste_horiz (h₁₁ := pullback.snd τ j) ?_
      (IsPullback.of_hasPullback m (VerticalPath.ends q)).flip)
    refine IsPullback.of_bot ?_ (pullback.lift_snd _ _ _).symm
      (IsPullback.of_hasPullback τ f₁).flip
    rw [pullback.lift_fst]
    exact (IsPullback.of_hasPullback τ j).flip
  let Φ₀ := pullback.map τ σ τ j (𝟙 _) (reflSlice q σ) (𝟙 Y) (by simp)
    (by rw [Category.comp_id]; exact (reflSlice_fst q σ).symm)
  have hΦ₀ : InfinityCat.IsEquivalence Φ₀ :=
    isEquivalence_pullback_map_snd hτ (reflSlice_fst q σ) (isEquivalence_reflSlice hq hσ)
  obtain ⟨c, e, hc, hce⟩ :=
    hv.exists_edge_pullback Prestack.isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge
      hq hτ hs₀
  refine ⟨_, pullback.snd τ f₁ ≫ m, s, hπ, hs, ?_, hQ.isoPullback.hom.app _ (Φ₀.app _ c), ?_⟩
  · rw [NatTrans.comp_app_apply, hs₂]
  obtain ⟨i⟩ := hs.nonempty_edge ((pullback.fst (pullback.snd τ f₁ ≫ m) (VerticalPath.ends q)).app _
    (hQ.isoPullback.hom.app _ (Φ₀.app _ c)))
  refine ⟨i, (isStronglyInitial_app_iff_of_isIso _ _).2 (hΦ₀.isStronglyInitial_app hc), ?_⟩
  have hfst : Φ₀ ≫ hQ.isoPullback.hom ≫
      pullback.fst (pullback.snd τ f₁ ≫ m) (VerticalPath.ends q) ≫ pullback.fst τ f₁ =
        pullback.fst τ σ := by
    rw [IsPullback.isoPullback_hom_fst_assoc, pullback.lift_fst, pullback.lift_fst]
    exact Category.comp_id _
  let i' : SSet.Edge s₀ ((pullback.fst τ σ).app _ c) := (i.map (pullback.fst τ f₁)).ofEq hs₁
    (ConcreteCategory.congr_hom (NatTrans.congr_app hfst (op ⦋0⦌)) c)
  obtain ⟨t⟩ := hs₀.nonempty_compStruct (SSet.Edge.id s₀) e i'
  have hie : q.app _ (τ.app _ i'.edge) ∈ {e | animatedAlgebras.IsSmooth e} := by
    have : Quasicategory (altSlice (SSet.const y₁ : Δ[0] ⟶ Y)) :=
      quasicategory_of_leftFibrations hτ
    refine mem_of_homMk_eq (τ ≫ q) Prestack.isSmooth_δ_one
      animatedAlgebras.isSmooth_of_isInvertibleEdge ?_ hce
    exact (Category.id_comp _).symm.trans ((congrArg
      (· ≫ Truncated.HomotopyCategory.homMk e.toTruncated)
        (Truncated.HomotopyCategory.homMk_id
          (V := (truncation 2).obj (altSlice (SSet.const y₁ : Δ[0] ⟶ Y))) s₀).symm).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩))
  have hπq : (pullback.snd τ f₁ ≫ m) ≫ pullback.fst q q ≫ q = pullback.fst τ f₁ ≫ τ ≫ q := by
    rw [Category.assoc, pairsWith_fst_assoc]
    exact (pullback.condition_assoc _).symm
  have h : ((pullback.snd τ f₁ ≫ m) ≫ pullback.fst q q ≫ q).app (op ⦋1⦌) i.edge =
      (pullback.fst τ f₁ ≫ τ ≫ q).app (op ⦋1⦌) i.edge := by rw [hπq]
  simp only [NatTrans.comp_app_apply] at h ⊢
  rw [h]
  exact hie

end LanglandsSpectral

end
