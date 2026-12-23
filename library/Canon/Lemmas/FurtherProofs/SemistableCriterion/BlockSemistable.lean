/-
The associated bundle of a representation in blocks is semistable if the blocks are irreducible.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Blocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.IrreducibleBlocks
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Action
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree

/-!
# Semistability in blocks

A representation in blocks associates with a torsor the direct sum of the bundles of the blocks.  If
a semistable bundle of endomorphisms acts irreducibly on each block, then the bundle is semistable.

## Main definitions

* `BundleQuotient.BlockRepresentation.blockCoeff`: the coefficients of a block.
* `ClassicalLanglands.BunG.TwoChartTorsor.ofBlock`: the bundle of a block in the whole bundle.

## Main results

* `BundleQuotient.BlockRepresentation.IsIrreducible.det_of`: the determinant is one.
* `CurveField.IsSemistableFamily.of_sup`: sums of semistable subbundles.
* `ClassicalLanglands.BunG.TwoChartTorsor.isSemistableFamily_lattice_of_action`.
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

universe u

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [FiniteDimensional K V] {L : Place k K → Submodule k V}

/-- The degree of the sum of a subbundle and semistable subbundles of degree zero. -/
theorem IsSemistableFamily.bundleDegree_le_sup {W : Submodule K V} (hL : IsLatticeFamily L)
    (h : IsSemistableFamily (CurveField.restrict L W)) (U : Submodule K V) :
    bundleDegree (CurveField.restrict L U) ≤ bundleDegree (CurveField.restrict L (U ⊔ W)) := by
  have h1 := bundleDegree_add_le hL U W
  have h2 := h.chi_restrict_le (U.comap W.subtype)
  rw [chi_restrict_restrict hL, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    inf_comm] at h2
  have h3 := h.chi_eq
  simp only [bundleDegree] at h1 ⊢
  linarith

/-- **A sum of semistable subbundles** of degree zero. -/
theorem IsSemistableFamily.of_sup {ι : Type*} (s : Finset ι) {W : ι → Submodule K V}
    (hL : IsLatticeFamily L) (hL0 : bundleDegree L = 0) (hW : s.sup W = ⊤)
    (h : ∀ i ∈ s, IsSemistableFamily (CurveField.restrict L (W i))) : IsSemistableFamily L where
  toIsLatticeFamily := hL
  chi_eq := sub_eq_zero.1 hL0
  chi_restrict_le U := by
    classical
    have h1 : bundleDegree (CurveField.restrict L U) ≤
        bundleDegree (CurveField.restrict L (U ⊔ s.sup W)) := by
      clear hW
      induction s using Finset.induction_on with
      | empty => rw [Finset.sup_empty, sup_bot_eq]
      | insert i s _ ih =>
        rw [Finset.sup_insert, sup_comm (W i), ← sup_assoc]
        exact (ih fun j hj => h j (Finset.mem_insert_of_mem hj)).trans
          ((h i (Finset.mem_insert_self i s)).bundleDegree_le_sup hL _)
    rw [hW, sup_top_eq, bundleDegree, bundleDegree, chi_restrict_top hL, finrank_top] at h1
    exact sub_nonpos.1 (h1.trans hL0.le)

end CurveField

namespace BundleQuotient.BlockRepresentation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (V : BlockRepresentation k H)
  (b : ℕ)

/-- The coordinates in a block. -/
def blockIndex : Fin (Fintype.card {i // V.block i = b}) ≃ {i // V.block i = b} :=
  (Fintype.equivFin _).symm

/-- The coefficients of a block. -/
def blockCoeff (i j : Fin (Fintype.card {i // V.block i = b})) : H :=
  V.c (V.blockIndex b i) (V.blockIndex b j)

variable {b} in
/-- Sums of terms that vanish off a block. -/
theorem sum_blockIndex {M : Type*} [AddCommMonoid M] {f : Fin V.n → M}
    (hf : ∀ i, V.block i ≠ b → f i = 0) : ∑ i, f (V.blockIndex b i) = ∑ i, f i := by
  rw [(V.blockIndex b).sum_comp fun i ↦ f i,
    ← Finset.sum_subtype (Finset.univ.filter (V.block · = b)) (by simp) f]
  exact Finset.sum_filter_of_ne fun i _ h ↦ by_contra fun hi ↦ h (hf i hi)

/-- The coefficients of a block are a comatrix. -/
theorem isComatrix_blockCoeff : FDComod.IsComatrix (k := k) (V.blockCoeff b) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [blockCoeff, V.isComatrix.1]
    exact (V.sum_blockIndex fun l hl ↦ by
      rw [V.eq_zero_of_block_ne _ _ ((V.blockIndex b i).2.trans_ne hl.symm), zero_tmul]).symm
  · rw [blockCoeff, V.isComatrix.2]
    simp only [← Subtype.ext_iff, EmbeddingLike.apply_eq_iff_eq]

variable {V}

/-- The determinant of a block. -/
theorem IsIrreducible.det_blockCoeff (hV : V.IsIrreducible) :
    (Matrix.of (V.blockCoeff b)).det = 1 := by
  rw [← hV.det_eq_one b, ← Matrix.det_reindex_self (V.blockIndex b).symm]
  congr 1

/-- The determinant of the representation is the product of those of the blocks. -/
theorem IsIrreducible.det_of (hV : V.IsIrreducible) : (Matrix.of V.c).det = 1 := by
  have h : (Matrix.of V.c).BlockTriangular V.block := fun i j hij ↦
    V.eq_zero_of_block_ne i j hij.ne'
  rw [h.det]
  exact Finset.prod_eq_one fun b _ ↦ hV.det_eq_one b

section Chart

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  (V) (P : AffineTorsor k H B) {P' : AffineTorsor k H B'}

/-- The component of a section in a block as a section of the bundle of the block. -/
def toBlock : P.rows V.c →ₗ[B] P.rows (V.blockCoeff b) where
  toFun v := ⟨fun i ↦ (v : Fin V.n → P) (V.blockIndex b i),
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦
      ((RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 _).trans
        (V.sum_blockIndex fun i hi ↦ by
          rw [V.eq_zero_of_block_ne _ _ (hi.trans_eq (V.blockIndex b j).2.symm), tmul_zero]).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A section of the bundle of a block as a section of the whole bundle. -/
def ofBlock : P.rows (V.blockCoeff b) →ₗ[B] P.rows V.c where
  toFun v := ⟨fun i ↦ if h : V.block i = b then
      (v : Fin _ → P) ((V.blockIndex b).symm ⟨i, h⟩) else 0, by
    refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
    rw [← V.sum_blockIndex (b := b) fun i hi ↦ by rw [dif_neg hi, zero_tmul]]
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply, (V.blockIndex b _).2, dite_true]
    split_ifs with h
    · obtain ⟨j, hj⟩ := (V.blockIndex b).surjective ⟨j, h⟩
      obtain rfl := congrArg Subtype.val hj
      rw [Subtype.coe_eta, Equiv.symm_apply_apply]
      exact (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 _
    · rw [map_zero]
      exact (Finset.sum_eq_zero fun i _ ↦ by
        rw [V.eq_zero_of_block_ne _ _ fun hi ↦ h (hi.symm.trans (V.blockIndex b i).2),
          tmul_zero]).symm⟩
  map_add' v w := Subtype.ext (funext fun i ↦ by
    by_cases h : V.block i = b <;> simp [h])
  map_smul' r v := Subtype.ext (funext fun i ↦ by
    by_cases h : V.block i = b <;> simp [h])

variable {P}

/-- Maps of torsors commute with the passage to a block. -/
theorem mapRows_toBlock {φ : B →ₐ[k] B'} (f : AffineTorsor.Hom φ P P') (v : P.rows V.c) :
    f.mapRows (V.toBlock b P v) = V.toBlock b P' (f.mapRows v) :=
  rfl

/-- Maps of torsors commute with the passage from a block. -/
theorem mapRows_ofBlock {φ : B →ₐ[k] B'} (f : AffineTorsor.Hom φ P P')
    (v : P.rows (V.blockCoeff b)) : f.mapRows (V.ofBlock b P v) = V.ofBlock b P' (f.mapRows v) :=
  Subtype.ext (funext fun i ↦ (apply_dite f.toAlgHom _ _ _).trans (by rw [map_zero]; rfl))

/-- The component in its block of a section of the bundle of a block. -/
theorem toBlock_ofBlock (v : P.rows (V.blockCoeff b)) : V.toBlock b P (V.ofBlock b P v) = v :=
  Subtype.ext (funext fun i ↦ (dif_pos (V.blockIndex b i).2).trans (by simp))

/-- The component in a block, through the bundle of the block. -/
theorem ofBlock_toBlock (v : P.rows V.c) : V.ofBlock b P (V.toBlock b P v) = V.rowComponent P b v :=
  Subtype.ext (funext fun i ↦ by
    by_cases h : V.block i = b <;> simp [ofBlock, toBlock, rowComponent_apply, h])

/-- The sections in a block. -/
theorem mem_range_ofBlock_iff {v : P.rows V.c} : v ∈ LinearMap.range (V.ofBlock b P) ↔
    ∀ i, V.block i ≠ b → (v : Fin V.n → P) i = 0 := by
  rw [← V.rowComponent_eq_self_iff]
  refine ⟨?_, fun h ↦ ⟨_, (V.ofBlock_toBlock b v).trans h⟩⟩
  rintro ⟨v, rfl⟩
  rw [← ofBlock_toBlock, toBlock_ofBlock]

end Chart

end BundleQuotient.BlockRepresentation

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {V' : Type*} [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V']

/-- Linear maps carry generated lattices to generated lattices. -/
theorem map_mem_generatedLattice {ι ι' : Type*} {w : ι → V} {w' : ι' → V'} (φ : V →ₗ[K] V')
    (h : ∀ i, ∃ j, w' j = φ (w i)) {x : Place k K} {v : V} (hv : v ∈ generatedLattice w x) :
    φ v ∈ generatedLattice w' x := by
  suffices generatedLattice w x ≤ (generatedLattice w' x).comap (φ.restrictScalars k) from this hv
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, i, rfl⟩
  obtain ⟨j, hj⟩ := h i
  exact Submodule.subset_span ⟨f, hf, j, by rw [hj]; exact (map_smul φ f _).symm⟩

end CurveField

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  (T : TwoChartTorsor H C K) (ψ : K ⊗[k] C.A →ₐ[K] F) {n n' : ℕ} {c : Fin n → Fin n → H}
  {c' : Fin n' → Fin n' → H}

/-- Maps of associated bundles carry lattices to lattices. -/
theorem map_mem_lattice (φ : T.Fibre ψ c →ₗ[F] T.Fibre ψ c')
    (h₀ : ∀ v, ∃ v', T.toFibre₀ ψ c' v' = φ (T.toFibre₀ ψ c v))
    (h₁ : ∀ v, ∃ v', T.toFibre₁ ψ c' v' = φ (T.toFibre₁ ψ c v)) {x : Place K F} {v : T.Fibre ψ c}
    (hv : v ∈ T.lattice ψ c x) : φ v ∈ T.lattice ψ c' x := by
  rw [lattice] at hv ⊢
  split_ifs at hv ⊢
  exacts [map_mem_generatedLattice φ h₀ hv, map_mem_generatedLattice φ h₁ hv]

variable (V : BundleQuotient.BlockRepresentation k H) (b : ℕ)

/-- The bundle of a block as a subbundle. -/
def ofBlock : T.Fibre ψ (V.blockCoeff b) →ₗ[F] T.Fibre ψ V.c :=
  V.ofBlock b (T.generic ψ)

/-- The bundle of a block is a subbundle. -/
theorem injective_ofBlock : Function.Injective (T.ofBlock ψ V b) :=
  Function.LeftInverse.injective (V.toBlock_ofBlock b)

/-- The lattices of the bundle of a block are those of the whole bundle. -/
theorem ofBlock_mem_lattice_iff {x : Place K F} {v : T.Fibre ψ (V.blockCoeff b)} :
    T.ofBlock ψ V b v ∈ T.lattice ψ V.c x ↔ v ∈ T.lattice ψ (V.blockCoeff b) x := by
  refine ⟨fun h ↦ ?_, T.map_mem_lattice ψ _
    (fun v ↦ ⟨V.ofBlock b T.P₀ v, V.mapRows_ofBlock b (T.genericHom₀ ψ) v⟩)
    fun v ↦ ⟨V.ofBlock b T.P₁ v, V.mapRows_ofBlock b (T.genericHom₁ ψ) v⟩⟩
  let φ : T.Fibre ψ V.c →ₗ[F] T.Fibre ψ (V.blockCoeff b) := V.toBlock b (T.generic ψ)
  have := T.map_mem_lattice ψ φ
    (fun v ↦ ⟨V.toBlock b T.P₀ v, V.mapRows_toBlock b (T.genericHom₀ ψ) v⟩)
    (fun v ↦ ⟨V.toBlock b T.P₁ v, V.mapRows_toBlock b (T.genericHom₁ ψ) v⟩) h
  exact V.toBlock_ofBlock b v ▸ this

section Curve

variable {V b}

/-- The degree of the bundle of a block. -/
theorem bundleDegree_restrict_range_ofBlock [IsAlgClosed K] [IsCurveField K F]
    (hL : IsLatticeFamily (T.lattice ψ (V.blockCoeff b))) :
    bundleDegree (restrict (T.lattice ψ V.c) (LinearMap.range (T.ofBlock ψ V b))) =
      bundleDegree (T.lattice ψ (V.blockCoeff b)) := by
  let e := LinearEquiv.ofInjective _ (T.injective_ofBlock ψ V b)
  rw [bundleDegree, bundleDegree, ← e.finrank_eq]
  exact congrArg (· - _) (chi_congr hL.isFiniteFamily (e.restrictScalars K)
    fun x v ↦ T.ofBlock_mem_lattice_iff ψ V b)

variable (V) in
/-- The blocks span. -/
theorem sup_range_ofBlock :
    (Finset.univ.image V.block).sup (fun b ↦ LinearMap.range (T.ofBlock ψ V b)) = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  have h : ∑ b ∈ Finset.univ.image V.block, T.ofBlock ψ V b (V.toBlock b (T.generic ψ) v) = v := by
    refine (Finset.sum_congr rfl fun b _ ↦ V.ofBlock_toBlock b v).trans
      (Subtype.ext (funext fun i ↦ ?_))
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact (Finset.sum_ite_eq _ _ _).trans (if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [← h]
  exact sum_mem fun b hb ↦
    Finset.le_sup (f := fun b ↦ LinearMap.range (T.ofBlock ψ V b)) hb ⟨_, rfl⟩

variable [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] {ψ}

/-- The degree of an associated bundle of determinant one. -/
theorem bundleDegree_lattice (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) (hdet : (Matrix.of c).det = 1) :
    bundleDegree (T.lattice ψ c) = 0 := by
  rw [bundleDegree, T.chi_lattice hψ hc hdet, T.finrank_fibre ψ hc, sub_self]

/-- **A bundle on whose blocks a semistable bundle acts irreducibly is semistable.** -/
theorem isSemistableFamily_lattice_of_action [CharZero K] (hψ : TwoChartCurve.IsFunctionField ψ)
    (hV : V.IsIrreducible) {A : Type u} [AddCommGroup A] [Module K A] [Module F A]
    [IsScalarTower K F A] [FiniteDimensional F A] {M : Place K F → Submodule K A}
    (hM : IsSemistableFamily M) {β : A →ₗ[F] T.Fibre ψ V.c →ₗ[F] T.Fibre ψ V.c}
    (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ T.lattice ψ V.c x, β a v ∈ T.lattice ψ V.c x)
    (hblock : ∀ b a (v : T.Fibre ψ V.c), (∀ i, V.block i ≠ b → v.1 i = 0) →
      ∀ i, V.block i ≠ b → (β a v).1 i = 0)
    (hirr : ∀ b (U : Submodule F (T.Fibre ψ V.c)), (∀ u ∈ U, ∀ i, V.block i ≠ b → u.1 i = 0) →
      (∀ a, ∀ u ∈ U, β a u ∈ U) →
        U = ⊥ ∨ ∀ u : T.Fibre ψ V.c, (∀ i, V.block i ≠ b → u.1 i = 0) → u ∈ U) :
    IsSemistableFamily (T.lattice ψ V.c) := by
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ V.isComatrix
  have hL := T.isLatticeFamily_lattice hψ V.isComatrix
  refine .of_sup _ hL (T.bundleDegree_lattice hψ V.isComatrix hV.det_of) (T.sup_range_ofBlock ψ V)
    fun b _ ↦ ?_
  let W := LinearMap.range (T.ofBlock ψ V b)
  have hW {v : T.Fibre ψ V.c} : v ∈ W ↔ ∀ i, V.block i ≠ b → v.1 i = 0 := V.mem_range_ofBlock_iff b
  let β' : A →ₗ[F] W →ₗ[F] W := LinearMap.mk₂ F
    (fun a w ↦ ⟨β a w, hW.2 (hblock b a w (hW.1 w.2))⟩)
    (fun a a' w ↦ Subtype.ext (by simp)) (fun r a w ↦ Subtype.ext (by simp))
    (fun a w w' ↦ Subtype.ext (by simp)) (fun r a w ↦ Subtype.ext (by simp))
  refine .of_irreducible (β := β') hM (hL.restrict W)
    ((T.bundleDegree_restrict_range_ofBlock ψ (T.isLatticeFamily_lattice hψ
      (V.isComatrix_blockCoeff b))).trans (T.bundleDegree_lattice hψ (V.isComatrix_blockCoeff b)
      (hV.det_blockCoeff b))) (fun x a ha w hw ↦ hβ x a ha w hw) fun U hU ↦ ?_
  refine (hirr b (U.map W.subtype) (fun u hu ↦ hW.1 (Submodule.map_subtype_le W U hu)) ?_).imp
    (fun h ↦ Submodule.map_injective_of_injective W.subtype_injective
      (h.trans (Submodule.map_bot _).symm))
    fun h ↦ eq_top_iff.2 fun w _ ↦ ?_
  · rintro a _ ⟨u, hu, rfl⟩
    exact ⟨_, hU a u hu, rfl⟩
  · obtain ⟨w', hw', h'⟩ := h w (hW.1 w.2)
    rwa [← Subtype.ext h']

end Curve

end ClassicalLanglands.BunG.TwoChartTorsor
