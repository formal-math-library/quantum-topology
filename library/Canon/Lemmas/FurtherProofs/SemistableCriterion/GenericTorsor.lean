/-
The associated bundles of a torsor over the field of functions.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsBaseChange
import Canon.Lemmas.FurtherProofs.BundleQuotient.GeneratedLattice

/-!
# Associated bundles over the function field

Let `P → Q` be a map of torsors over a map `B → F` to a field. The rows of `Q` for a comatrix of
size `n` are an `F`-space of dimension `n`, spanned by those of `P`. At a place of `F` whose ring
contains the image of `B` the rows of `P` generate a lattice, and a torsor of which `P` is a base
change generates the same.

## Main results

* `HopfAlgebra.AffineTorsor.finrank_rows`.
* `HopfAlgebra.AffineTorsor.Hom.span_range_mapRows`.
* `HopfAlgebra.AffineTorsor.Hom.generatedLattice_mapRows_comp`.
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [Field F] [Algebra k F] {n : ℕ} {c : Fin n → Fin n → H}

/-- The rows over a field have the dimension of the comatrix. -/
theorem finrank_rows (Q : AffineTorsor k H F) (hc : FDComod.IsComatrix (k := k) c) :
    finrank F (Q.rows c) = n := by
  have := Q.isTorsor.faithfullyFlat
  have : Nontrivial Q := (FaithfulSMul.algebraMap_injective F Q).nontrivial
  let e : Q ⊗[F] Q.rows c ≃ₗ[Q] Fin n → Q := .ofBijective _ (Q.isTorsor.bijective_rowsMap hc)
  rw [← finrank_baseChange (R := Q) (M' := Q.rows c), e.finrank_eq, finrank_fin_fun]

/-- The rows of a torsor span those over another base. -/
theorem Hom.span_range_mapRows {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {Q : AffineTorsor k H B'}
    (f : Hom φ P Q) (hc : FDComod.IsComatrix (k := k) c) :
    Submodule.span B' (Set.range (f.mapRows (c := c))) = ⊤ := by
  let _ := φ.toRingHom.toAlgebra
  let _ : Algebra B Q := ((algebraMap B' Q).comp φ.toRingHom).toAlgebra
  have : IsScalarTower B B' Q := .of_algebraMap_eq fun _ ↦ rfl
  let g : P.rows c →ₗ[B] Q.rows c :=
    { toFun := f.mapRows
      map_add' := map_add f.mapRows
      map_smul' := fun b v ↦ (f.mapRows_smul b v).trans (algebraMap_smul B' b _) }
  have h := (f.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc g fun _ ↦ rfl).2
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨z, rfl⟩ := h v
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
  | tmul b v =>
    rw [LinearMap.liftBaseChange_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- Restriction of rows is injective if it is for functions. -/
theorem Hom.mapRows_injective {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {Q : AffineTorsor k H B'}
    (f : Hom φ P Q) (hc : FDComod.IsComatrix (k := k) c) (hφ : Function.Injective φ) :
    Function.Injective (f.mapRows (c := c)) := by
  let _ := φ.toRingHom.toAlgebra
  let _ : Algebra B Q := ((algebraMap B' Q).comp φ.toRingHom).toAlgebra
  have : IsScalarTower B B' Q := .of_algebraMap_eq fun _ ↦ rfl
  let g : P.rows c →ₗ[B] Q.rows c :=
    { toFun := f.mapRows
      map_add' := map_add f.mapRows
      map_smul' := fun b v ↦ (f.mapRows_smul b v).trans (algebraMap_smul B' b _) }
  have h := (f.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc g fun _ ↦ rfl).1
  have : Module.Projective B (P.rows c) := P.isTorsor.projective_equivariantRows hc
  have h₁ := Module.Flat.rTensor_preserves_injective_linearMap (M := P.rows c)
    (Algebra.linearMap B B') hφ
  refine fun p q hpq ↦ (TensorProduct.lid B (P.rows c)).symm.injective (h₁ (h ?_))
  simpa [g] using hpq

/-- The rows over a field as a space over a field of constants. -/
@[reducible]
def constantsModule (K : Type*) [Field K] [Algebra K F] (Q : AffineTorsor k H F) :
    Module K (Q.rows c) :=
  Module.compHom _ (algebraMap K F)

attribute [local instance] constantsModule

/-- The constants act through the field. -/
theorem isScalarTower_constants (K : Type*) [Field K] [Algebra K F] (Q : AffineTorsor k H F) :
    IsScalarTower K F (Q.rows c) :=
  .of_algebraMap_smul fun _ _ ↦ rfl

variable {K : Type*} [Field K] [Algebra K F] {φ : B →ₐ[k] F} {P : AffineTorsor k H B}
  {Q : AffineTorsor k H F} (f : Hom φ P Q) {x : Place K F}

/-- **Rows over a smaller open set generate the same lattices** at its places. -/
theorem Hom.generatedLattice_mapRows_comp (hc : FDComod.IsComatrix (k := k) c)
    (hx : ∀ b, φ b ∈ x.ring) {ψ : B' →ₐ[k] B} {P' : AffineTorsor k H B'} (g : Hom ψ P' P) :
    generatedLattice (fun v : P'.rows c ↦ f.mapRows (g.mapRows v)) x =
      generatedLattice (f.mapRows (c := c)) x := by
  have := isScalarTower_constants (c := c) K Q
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨a, ha, v, rfl⟩
    exact ⟨a, ha, _, rfl⟩
  rintro _ ⟨a, ha, v, rfl⟩
  have hv : v ∈ Submodule.span B (Set.range (g.mapRows (c := c))) :=
    g.span_range_mapRows hc ▸ Submodule.mem_top
  induction hv using Submodule.span_induction generalizing a with
  | mem v hv =>
    obtain ⟨v, rfl⟩ := hv
    exact smul_mem_generatedLattice _ ha v
  | zero => simp
  | add v w _ _ hv hw =>
    rw [map_add, smul_add]
    exact add_mem (hv a ha) (hw a ha)
  | smul b v _ hv =>
    rw [f.mapRows_smul, smul_smul]
    exact hv _ (mul_mem ha (hx b))

/-- Finitely many rows generate the lattices. -/
theorem Hom.exists_generatedLattice_mapRows_eq (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (m : ℕ) (w : Fin m → P.rows c),
      Submodule.span F (Set.range fun i ↦ f.mapRows (w i)) = ⊤ ∧
        ∀ x : Place K F, (∀ b, φ b ∈ x.ring) → generatedLattice (f.mapRows (c := c)) x =
          generatedLattice (fun i ↦ f.mapRows (w i)) x := by
  have : Module.Finite B (P.rows c) := P.isTorsor.finite_equivariantRows hc
  obtain ⟨m, w, hw⟩ := Module.Finite.exists_fin (R := B) (M := P.rows c)
  have hsum (v : P.rows c) : ∃ a : Fin m → B, ∑ i, a i • w i = v :=
    (Submodule.mem_span_range_iff_exists_fun B).1 (hw ▸ Submodule.mem_top)
  have hmap (a : Fin m → B) : f.mapRows (∑ i, a i • w i) = ∑ i, φ (a i) • f.mapRows (w i) := by
    simp only [map_sum, f.mapRows_smul]
  refine ⟨m, w, ?_, fun x hx ↦ le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)⟩
  · rw [eq_top_iff, ← f.span_range_mapRows hc, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    obtain ⟨a, rfl⟩ := hsum v
    rw [hmap]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨g, hg, v, rfl⟩
    obtain ⟨a, rfl⟩ := hsum v
    rw [hmap, Finset.smul_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [smul_smul]
    exact smul_mem_generatedLattice _ (mul_mem hg (hx _)) i
  · rintro _ ⟨g, hg, i, rfl⟩
    exact ⟨g, hg, w i, rfl⟩

end HopfAlgebra.AffineTorsor
