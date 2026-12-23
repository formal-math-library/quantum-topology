/-
Extending a map over a simplicial set one skeleton at a time.
-/
import Canon.Lemmas.HigherCat.LiftCells
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Extension of maps along the skeletal filtration

* `FusionFieldTheory.exists_skeleton_succ_extension`: one step of the filtration, from lifts on
  the nondegenerate simplices of one dimension.
* `FusionFieldTheory.hasLiftingProperty_skeleton_ι`: the inclusion of a skeleton lifts against a
  map that lifts against the boundary inclusions of the larger dimensions.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace FusionFieldTheory

variable {Q E B : SSet.{u}} (p : E ⟶ B) (q : Q ⟶ B)

/-- A map on the simplices below dimension `n`, over a map `q` to the base, extends to those of
dimension `n` when on each boundary of a nondegenerate `n`-simplex it extends over `q`. -/
theorem exists_skeleton_succ_extension (n : ℕ) (s : (Q.skeleton n : SSet.{u}) ⟶ E)
    (hs : s ≫ p = (Q.skeleton n).ι ≫ q)
    (hcell : ∀ (σ : Q.nonDegenerate n) (f : (∂Δ[n] : SSet.{u}) ⟶ (Q.skeleton n : SSet.{u})),
      f ≫ (Q.skeleton n).ι = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm σ.1 →
        ∃ l : Δ[n] ⟶ E, ∂Δ[n].ι ≫ l = f ≫ s ∧ l ≫ p = SSet.yonedaEquiv.symm σ.1 ≫ q) :
    ∃ t : (Q.skeleton (n + 1) : SSet.{u}) ⟶ E,
      SSet.Subcomplex.homOfLE (Q.skeleton.monotone n.le_succ) ≫ t = s ∧
        t ≫ p = (Q.skeleton (n + 1)).ι ≫ q := by
  let i : ((⊥ : Q.Subcomplex) : SSet.{u}) ⟶ Q := (⊥ : Q.Subcomplex).ι
  have e : ∀ m, SSet.skeletonOfMono i m = Q.skeleton m := fun m => by
    refine le_antisymm (sup_le ?_ le_rfl) le_sup_right
    rintro c x ⟨y, -⟩
    exact y.2.elim
  open SSet.relativeCellComplexOfMono in
  have hc : ∀ c : Cell i n, ∃ l : Δ[n] ⟶ E,
      ∂Δ[n].ι ≫ l = c.ιSigmaBoundary ≫ t i n ≫ (SSet.Subcomplex.eqToIso (e n)).hom ≫ s ∧
        l ≫ p = c.map ≫ q := fun c => by
    obtain ⟨l, h1, h2⟩ := hcell ⟨c.simplex, c.nonDegenerate⟩
      (c.ιSigmaBoundary ≫ t i n ≫ (SSet.Subcomplex.eqToIso (e n)).hom) (by
        ext
        simp [Cell.map])
    exact ⟨l, h1.trans (by simp only [Category.assoc]), h2⟩
  choose l hl₁ hl₂ using hc
  have w : SSet.relativeCellComplexOfMono.t i n ≫
      ((SSet.Subcomplex.eqToIso (e n)).hom ≫ s) =
      SSet.relativeCellComplexOfMono.l i n ≫ Limits.Sigma.desc l := by
    refine Sigma.hom_ext _ _ fun c => ?_
    simp [hl₁]
  let t' := (SSet.relativeCellComplexOfMono.isPushout i n).desc _ _ w
  have hr : SSet.relativeCellComplexOfMono.r i n ≫ t' =
      (SSet.Subcomplex.eqToIso (e n)).hom ≫ s :=
    (SSet.relativeCellComplexOfMono.isPushout i n).inl_desc _ _ w
  have hb : SSet.relativeCellComplexOfMono.b i n ≫ t' = Limits.Sigma.desc l :=
    (SSet.relativeCellComplexOfMono.isPushout i n).inr_desc _ _ w
  refine ⟨(SSet.Subcomplex.eqToIso (e (n + 1))).inv ≫ t', ?_, ?_⟩
  · rw [← cancel_epi (SSet.Subcomplex.eqToIso (e n)).hom, ← hr]
    rfl
  · rw [← cancel_epi (SSet.Subcomplex.eqToIso (e (n + 1))).hom, ← Category.assoc,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    refine (SSet.relativeCellComplexOfMono.isPushout i n).hom_ext ?_ ?_
    · rw [← Category.assoc, hr, Category.assoc, hs]
      rfl
    · refine Sigma.hom_ext _ _ fun c => ?_
      rw [← Category.assoc _ t' p, hb, ← Category.assoc, Sigma.ι_desc, hl₂]
      simp

/-- The inclusion of the simplices below dimension `k` lifts against a map as soon as the
boundary inclusions in dimensions at least `k` do. -/
theorem hasLiftingProperty_skeleton_ι (k : ℕ)
    (h : ∀ n, k ≤ n → HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) :
    HasLiftingProperty (Q.skeleton k).ι p := by
  refine HigherCat.hasLiftingProperty_ι_of_cells (𝟙 Q) (Q.skeleton k)
    (Z := fun {n} _ => (Δ[n] : SSet.{u})) (fun σ => SSet.yonedaEquiv.symm σ.1) p ?_ ?_ ?_ ?_
  · intro n σ m z
    exact ⟨SSet.stdSimplex.objEquiv z, rfl⟩
  · intro n σ m x f _ hx
    exact ⟨SSet.stdSimplex.objEquiv.symm f, hx.symm⟩
  · intro n σ m z z' hz e
    have := HigherCat.epi_of_notMem_cellStage (𝟙 Q) (Q.skeleton k) σ.1
      (SSet.stdSimplex.objEquiv z) rfl hz
    exact SSet.stdSimplex.objEquiv.injective (Q.unique_nonDegenerate_map _
      (SSet.stdSimplex.objEquiv z) σ rfl (SSet.stdSimplex.objEquiv z') σ e)
  · intro n σ
    let A := (HigherCat.cellStage (𝟙 Q) (Q.skeleton k) n).preimage (SSet.yonedaEquiv.symm σ.1)
    have hmem : ∀ (m : SimplexCategoryᵒᵖ) (z : (Δ[n] : SSet.{u}).obj m), m.unop.len < n →
        z ∈ A.obj m := fun m z hm => Or.inr (Q.mem_skeleton (i := m.unop.len) _ hm)
    rcases lt_or_ge n k with hn | hn
    · have hA : A = ⊤ := by
        refine top_le_iff.1 fun m z _ => Or.inl ?_
        exact (Q.skeleton k).map (SSet.stdSimplex.objEquiv z).op (Q.mem_skeleton σ.1 hn)
      have : IsIso A.ι := by
        rw [hA]
        exact inferInstanceAs (IsIso (SSet.Subcomplex.topIso (Δ[n] : SSet.{u})).hom)
      infer_instance
    · have hA : A = ∂Δ[n] := by
        refine (SSet.stdSimplex.eq_boundary_iff _).2 ⟨?_, fun htop => ?_⟩
        · rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
          rintro m ⟨y, hy₁⟩ hy₂
          exact hmem _ y (SSet.dim_lt_of_nonDegenerate (X := (∂Δ[n] : SSet.{u}))
            ⟨⟨y, hy₂⟩, (SSet.Subcomplex.mem_nonDegenerate_iff _ _).2 hy₁⟩ n)
        · have h1 : SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) ∈ A.obj (op ⦋n⦌) := by
            rw [htop]; trivial
          have h2 : Q.map (𝟙 ⦋n⦌).op σ.1 ∈ (Q.skeleton k).obj _ ∨
              Q.map (𝟙 ⦋n⦌).op σ.1 ∈ (Q.skeleton n).obj _ := h1
          rw [op_id, Functor.map_id_apply] at h2
          rcases h2 with h2 | h2 <;>
            have := (Q.mem_skeleton_obj_iff_of_nonDegenerate σ _).1 h2 <;> omega
      rw [show ((HigherCat.cellStage (𝟙 Q) (Q.skeleton k) n).preimage
        (SSet.yonedaEquiv.symm σ.1)) = A from rfl, hA]
      exact h n hn

end FusionFieldTheory
