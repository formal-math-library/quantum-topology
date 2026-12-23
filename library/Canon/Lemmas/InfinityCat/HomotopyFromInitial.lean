import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareHomotopy
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Homotopies of maps into left fibrations from edges

Two maps with equal images under a left fibration are homotopic along any edge between their values
at an initial point of the source.  Edges over a point lift along equivalences of left fibrations.

## Main results

* `InfinityCat.exists_homotopy_extending`: the homotopy.
* `InfinityCat.exists_edge_of_isEquivalence`: the lift of an edge.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {B C S : SSet.{u}} {q : B ⟶ C}

/-- Maps into a left fibration with equal images are joined by a homotopy along an edge between
their values at the initial point. -/
theorem exists_homotopy_extending (hq : leftFibrations q) {w : S _⦋0⦌}
    (hw : IsStronglyInitial w) {f a : S ⟶ B} (h : f ≫ q = a ≫ q)
    (E : Edge (f.app _ w) (a.app _ w)) {r : C _⦋0⦌} (hE : q.app _ E.edge = C.σ 0 r) :
    ∃ H : S ⊗ Δ[1] ⟶ B, ι₀ ≫ H = f ∧ ι₁ ≫ H = a ∧ H ≫ q = fst _ _ ≫ a ≫ q ∧
      yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H) = E.edge := by
  let e : (Δ[1] : SSet.{u}) ⟶ B := yonedaEquiv.symm E.edge
  have he₀ : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ e = (SSet.const w : Δ[0] ⟶ S) ≫ f :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const E.yonedaEquiv_symm_app_zero).trans
      (SSet.const_comp _ _).symm)
  have he₁ : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ e = (SSet.const w : Δ[0] ⟶ S) ≫ a :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const E.yonedaEquiv_symm_app_one).trans
      (SSet.const_comp _ _).symm)
  have hr : (a ≫ q).app _ w = r := by
    rw [NatTrans.comp_app_apply, ← E.tgt_eq, δ_naturality_apply, hE]
    exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) r
  have he : e ≫ q = SSet.const w ≫ a ≫ q := yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hE, SSet.const_comp, hr]
    exact (SSet.yonedaEquiv_const_one _).symm)
  let i : (Δ[0] : SSet.{u}) ⟶ S := SSet.const w
  let j := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have hi : leftAnodyne i := (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ S => leftAnodyne f)
    (SSet.yonedaEquiv_symm_zero w)).mp hw.leftAnodyne
  have : Mono i := by
    have : ∀ m, Mono (i.app m) := fun m => (mono_iff_injective _).2
      fun a b _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  have hb : HigherCat.boundaryOneTensorDesc (i ≫ f) (i ≫ a) = j ▷ Δ[0] ≫ fst _ _ ≫ e := by
    rw [HigherCat.boundary_ι_whiskerRight_comp]
    exact congrArg₂ HigherCat.boundaryOneTensorDesc he₀.symm he₁.symm
  obtain ⟨L, hL, hLu, hLv⟩ := hq.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι' _ hi) (fst S _ ≫ a ≫ q) (snd _ _ ≫ e)
    ((β_ S _).hom ≫ HigherCat.boundaryOneTensorDesc f a)
    (by
      rw [whiskerRight_fst_assoc, Category.assoc, he]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a ≫ q) ((SSet.comp_const _ _).trans
        (SSet.comp_const _ _).symm)).trans (Category.assoc _ _ _)))
    (by
      rw [whiskerLeft_fst_assoc]
      ext n ⟨x, v⟩
      change q.app n (if stdSimplex.asOrderHom v.1 0 = 0 then f.app n x else a.app n x) =
        q.app n (a.app n x)
      split_ifs
      · exact (congrArg (fun φ : S ⟶ C => φ.app n x) h)
      · rfl)
    (by
      rw [BraidedCategory.braiding_naturality_left_assoc,
        HigherCat.whiskerLeft_boundaryOneTensorDesc, hb, whiskerRight_fst_assoc,
        braiding_hom_fst_assoc, whiskerLeft_snd_assoc])
  obtain ⟨e₀, e₁⟩ := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
    (K := S) (L := (β_ Δ[1] S).hom ≫ L) (b₀ := f) (b₁ := a) (by
      rw [BraidedCategory.braiding_naturality_left_assoc, hLv, SymmetricCategory.symmetry_assoc])
  refine ⟨L, e₀, e₁, hL, (Equiv.eq_symm_apply _).1 ?_⟩
  have h₁ : lift (SSet.const w) (𝟙 Δ[1]) =
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ i ▷ Δ[1] := by
    rw [lift_whiskerRight, SSet.comp_const]
  rw [h₁, Category.assoc, hLu, lift_snd_assoc, Category.id_comp]

/-- **Edges lift along equivalences** of left fibrations, up to homotopy and over a point. -/
theorem exists_edge_of_isEquivalence {E D A : SSet.{u}} [Quasicategory A] [Quasicategory D]
    [Quasicategory E] {g : E ⟶ D} {q : D ⟶ A}
    (hE : leftFibrations (g ≫ q)) (hg : InfinityCat.IsEquivalence g) {a a' : E _⦋0⦌}
    (e : Edge (g.app _ a) (g.app _ a')) {r : A _⦋0⦌} (he : q.app _ e.edge = A.σ 0 r) :
    ∃ e' : Edge a a', (g ≫ q).app _ e'.edge = A.σ 0 r ∧
      HomotopyCategory.homMk (e'.map g).toTruncated = HomotopyCategory.homMk e.toTruncated := by
  have := hE.innerFibration
  obtain rfl : q.app _ (g.app _ a') = r := by
    rw [← e.tgt_eq, δ_naturality_apply, he]
    exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) r
  obtain ⟨e₁, h₁⟩ :=
    exists_homMk_map_eq_of_isFullyFaithful hg.isFullyFaithful_mapSpace.toQuasicategory e
  have h₂ : HomotopyCategory.homMk ((e₁.map g).map q).toTruncated =
      HomotopyCategory.homMk (e.map q).toTruncated :=
    (Truncated.mapHomotopyCategory_homMk _ _).symm.trans ((congrArg (Truncated.mapHomotopyCategory
      ((truncation 2).map q)).map h₁).trans (Truncated.mapHomotopyCategory_homMk _ _))
  obtain ⟨τ, t₂, t₀, t₁⟩ := exists_simplex_of_homMk_eq h₂ he
  obtain ⟨σ, s₂, s₀, hσ⟩ := exists_triangle_over (g ≫ q) e₁.edge (Edge.id a').edge
    (e₁.tgt_eq.trans (Edge.id a').src_eq.symm) τ t₂ (t₀.trans
      (σ_naturality_apply (g ≫ q) 0 a').symm)
  let e' : Edge a a' := Edge.mk (E.δ 1 σ)
    (((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm.trans
      (congrArg (E.δ 1) s₂)).trans e₁.src_eq)
    (((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans
      (congrArg (E.δ 0) s₀)).trans (Edge.id a').tgt_eq)
  refine ⟨e', (δ_naturality_apply (g ≫ q) 1 σ).trans ((congrArg (A.δ 1) hσ).trans t₁), ?_⟩
  have h₃ : HomotopyCategory.homMk e'.toTruncated = HomotopyCategory.homMk e₁.toTruncated :=
    ((TwoCells.nonempty_compStruct_iff e₁ (Edge.id a') e').1
      ⟨Edge.CompStruct.mk σ s₂ s₀ rfl⟩).symm.trans
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id (V := (truncation 2).obj E) _)).trans
        (Category.comp_id _))
  exact (Truncated.mapHomotopyCategory_homMk _ _).symm.trans ((congrArg
    (Truncated.mapHomotopyCategory ((truncation 2).map g)).map h₃).trans
      ((Truncated.mapHomotopyCategory_homMk _ _).trans h₁))

end InfinityCat
