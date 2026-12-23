/-
The dimensions of products and of affine charts over a field.
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.InverseImage
import Canon.Lemmas.AlgebraicGroup.GeneralLinearSmooth
import Canon.ClassicalLanglands.DModule.Dimension

/-!
# Dimensions of finite products

A point of a finite product of schemes over a field over parts of dimensions `n j` lies in the
part of dimension `∑ n j`, and an affine space chart puts its points in the part of the dimension
of the affine space.

## Main results

* `LanglandsSatake.mem_dimensionLocus_prod`, `LanglandsSatake.mem_dimensionLocus_pi`
* `LanglandsSatake.mem_dimensionLocus_of_affineSpace_chart`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands TopologicalSpace

universe u

namespace LanglandsSatake

variable {k : Type u} [Field k]

/-- A point of a product over parts of dimensions `m` and `n` lies in that of dimension `m + n`. -/
theorem mem_dimensionLocus_prod {X Y : Over (Spec (CommRingCat.of k))} {m n : ℕ}
    {z : (X ⨯ Y).left} (hm : (prod.fst : X ⨯ Y ⟶ X).left z ∈ dimensionLocus X m)
    (hn : (prod.snd : X ⨯ Y ⟶ Y).left z ∈ dimensionLocus Y n) :
    z ∈ dimensionLocus (X ⨯ Y) (m + n) := by
  obtain ⟨U, hU, hzU⟩ := Opens.mem_sSup.1 hm
  change X.left.Opens at U
  obtain ⟨V, hV, hzV⟩ := Opens.mem_sSup.1 hn
  change Y.left.Opens at V
  have hU : SmoothOfRelativeDimension m (U.ι ≫ X.hom) := hU
  have hV : SmoothOfRelativeDimension n (V.ι ≫ Y.hom) := hV
  let e := Over.prodLeftIsoPullback X Y
  let a := pullback.map (U.ι ≫ X.hom) (V.ι ≫ Y.hom) X.hom Y.hom U.ι V.ι (𝟙 _)
    (Category.comp_id _) (Category.comp_id _) ≫ e.inv
  refine Opens.mem_sSup.2 ⟨a.opensRange, ?_, ?_⟩
  · have h₁ : SmoothOfRelativeDimension m (pullback.snd (U.ι ≫ X.hom) (V.ι ≫ Y.hom)) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := m)).of_isPullback
        (IsPullback.of_hasPullback _ _) hU
    have h₂ := smoothOfRelativeDimension_comp (n := m) (m := n)
      (pullback.snd (U.ι ≫ X.hom) (V.ι ≫ Y.hom)) (V.ι ≫ Y.hom)
    have hsnd : e.inv ≫ (X ⨯ Y).hom = pullback.snd X.hom Y.hom ≫ Y.hom := by
      rw [← Over.w (prod.snd : X ⨯ Y ⟶ Y), Iso.inv_comp_eq]
      exact (congrArg (· ≫ Y.hom) (Over.prodLeftIsoPullback_hom_snd X Y).symm).trans
        (Category.assoc _ _ _)
    show SmoothOfRelativeDimension (m + n) (a.opensRange.ι ≫ (X ⨯ Y).hom)
    rw [← a.isoOpensRange_inv_comp, Category.assoc, Category.assoc, hsnd]
    have h₃ := smoothOfRelativeDimension_comp (n := 0) (m := m + n) a.isoOpensRange.inv
      (hg := h₂) (pullback.snd (U.ι ≫ X.hom) (V.ι ≫ Y.hom) ≫ V.ι ≫ Y.hom)
    rw [zero_add] at h₃
    convert h₃ using 2
    exact (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)
  · obtain ⟨w, hw⟩ : e.hom z ∈ Set.range (pullback.map (U.ι ≫ X.hom) (V.ι ≫ Y.hom) X.hom Y.hom
        U.ι V.ι (𝟙 _) (Category.comp_id _) (Category.comp_id _)) := by
      rw [Scheme.Pullback.range_map, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      refine ⟨?_, ?_⟩
      · show pullback.fst X.hom Y.hom (e.hom z) ∈ U
        rwa [← Scheme.Hom.comp_apply, Over.prodLeftIsoPullback_hom_fst]
      · show pullback.snd X.hom Y.hom (e.hom z) ∈ V
        rwa [← Scheme.Hom.comp_apply, Over.prodLeftIsoPullback_hom_snd]
    refine ⟨w, ?_⟩
    show a w = z
    rw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl

/-- An isomorphism over the base preserves the parts of constant dimension. -/
theorem mem_dimensionLocus_of_isIso {X Y : Over (Spec (CommRingCat.of k))} (e : X ⟶ Y) [IsIso e]
    {n : ℕ} {x : X.left} (h : e.left x ∈ dimensionLocus Y n) : x ∈ dimensionLocus X n :=
  have : IsIso e.left := inferInstanceAs (IsIso ((Over.forget _).map e))
  preimage_dimensionLocus_le e n h

/-- A point of a finite product over parts of dimensions `n j` lies in that of dimension
`∑ n j`. -/
theorem mem_dimensionLocus_pi : ∀ {c : ℕ} {X : Fin c → Over (Spec (CommRingCat.of k))}
    {z : (∏ᶜ X).left} (n : Fin c → ℕ), (∀ j, (Pi.π X j).left z ∈ dimensionLocus (X j) (n j)) →
    z ∈ dimensionLocus (∏ᶜ X) (∑ j, n j) := by
  intro c
  induction c with
  | zero =>
    intro X z n _
    let pt : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
    let t : ∏ᶜ X ⟶ pt := Over.homMk (∏ᶜ X).hom (Category.comp_id _)
    have : IsIso t := ⟨Pi.lift fun i => i.elim0, Pi.hom_ext _ _ fun i => i.elim0,
      Over.OverMorphism.ext (((Category.comp_id _).symm.trans
        (Over.w (Pi.lift (fun i => i.elim0) ≫ t))).trans rfl)⟩
    refine mem_dimensionLocus_of_isIso t (Opens.mem_sSup.2 ⟨⊤, ?_, trivial⟩)
    show SmoothOfRelativeDimension _ (Scheme.Opens.ι _ ≫ 𝟙 _)
    rw [Category.comp_id, Fin.sum_univ_zero]
    infer_instance
  | succ c ih =>
    intro X z n hn
    let e : ∏ᶜ X ⟶ X 0 ⨯ ∏ᶜ fun i : Fin c => X i.succ :=
      prod.lift (Pi.π X 0) (Pi.lift fun i => Pi.π X i.succ)
    have : IsIso e := by
      refine ⟨Pi.lift (Fin.cases prod.fst fun i => prod.snd ≫ Pi.π _ i), ?_, ?_⟩
      · refine Pi.hom_ext _ _ fun i => ?_
        rw [Category.assoc, Pi.lift_π, Category.id_comp]
        cases i using Fin.cases with
        | zero => exact prod.lift_fst _ _
        | succ i => exact (prod.lift_snd_assoc _ _ _).trans (Pi.lift_π _ _)
      · refine prod.hom_ext ?_ (Pi.hom_ext _ _ fun i => ?_)
        · rw [Category.assoc, prod.lift_fst, Pi.lift_π, Category.id_comp, Fin.cases_zero]
        · rw [Category.assoc, Category.assoc, prod.lift_snd_assoc, Pi.lift_π, Pi.lift_π,
            Fin.cases_succ, Category.id_comp]
    rw [Fin.sum_univ_succ]
    refine mem_dimensionLocus_of_isIso e (mem_dimensionLocus_prod ?_ (ih (fun i => n i.succ) ?_))
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_fst]
      exact hn 0
    · intro i
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Scheme.Hom.comp_apply, ← Over.comp_left,
        prod.lift_snd_assoc, Pi.lift_π]
      exact hn i.succ

/-- An affine space chart puts its points in the part of its dimension. -/
theorem mem_dimensionLocus_of_affineSpace_chart {X : Over (Spec (CommRingCat.of k))} {σ : Type u}
    [Finite σ] (c : Spec (CommRingCat.of (MvPolynomial σ k)) ⟶ X.left) [IsOpenImmersion c]
    (hc : c ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k))))
    {x : X.left} (hx : x ∈ Set.range c) : x ∈ dimensionLocus X (Nat.card σ) := by
  refine Opens.mem_sSup.2 ⟨c.opensRange, ?_, hx⟩
  show SmoothOfRelativeDimension (Nat.card σ) (c.opensRange.ι ≫ X.hom)
  have h : SmoothOfRelativeDimension (Nat.card σ)
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card σ))]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2
        (Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k σ))
  rw [← c.isoOpensRange_inv_comp, Category.assoc, hc]
  have h' := smoothOfRelativeDimension_comp (n := 0) (m := Nat.card σ) c.isoOpensRange.inv
    (hg := h) (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k))))
  rwa [zero_add] at h'

end LanglandsSatake
