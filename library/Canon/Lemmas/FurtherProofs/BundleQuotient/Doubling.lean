/-
A faithful unitary representation and its dual as a representation in blocks.
-/
import Canon.Lemmas.LowDimensionalTopology.Complexification.Functions
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting
import Canon.Lemmas.FurtherProofs.CompactFactors.Products
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Doubling a unitary representation

The entries of a faithful unitary representation of a compact group and of its dual are functions on
the complexification that generate them all.  The two representations together are paired with
themselves, and they keep their blocks.

## Main results

* `BundleQuotient.exists_adjoin_eq_top`: the entries and those of the inverse matrices generate.
* `BundleQuotient.exists_doubling`: the representation and its dual.
-/

noncomputable section

open HopfAlgebra TensorProduct LowDimensionalTopology.Complexification FurtherProofs.CompactFactors

namespace BundleQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {n : ℕ}

/-- Functions whose values are the entries of a matrix representation form a comatrix. -/
theorem isComatrix_of_forall_eq (hι : IsComplexification ι) {ρ : G →* Matrix (Fin n) (Fin n) ℂ}
    {c : Fin n → Fin n → A} (hc : ∀ g i j, (ι g).ofConv (c i j) = ρ g i j) :
    FDComod.IsComatrix (k := ℂ) c := by
  refine ⟨fun i j ↦ TensorProduct.ext_of_forall_map (φ := fun g ↦ (ι g).ofConv.toLinearMap)
    (ψ := fun g ↦ (ι g).ofConv.toLinearMap) hι.injective hι.injective fun g g' ↦ ?_, fun i j ↦ ?_⟩
  · have h := hc (g * g') i j
    rw [map_mul, map_mul, Matrix.mul_apply] at h
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, hc]
    exact h
  · have h := hc 1 i j
    rw [map_one, map_one, Matrix.one_apply] at h
    exact h

/-- The entries of a faithful unitary representation and of the inverse matrices generate the
functions on the complexification. -/
theorem exists_adjoin_eq_top [CompactSpace G] (hι : IsComplexification ι)
    {w : G →* Matrix.unitaryGroup (Fin n) ℂ} (hw : Continuous w) (hinj : Function.Injective w) :
    ∃ c : Bool → Fin n → Fin n → A,
      (∀ g b i j, (ι g).ofConv (c b i j) = if b then (w g⁻¹).1 i j else (w g).1 i j) ∧
        Algebra.adjoin ℂ (Set.range fun p : Bool × Fin n × Fin n ↦ c p.1 p.2.1 p.2.2) = ⊤ := by
  have : IsTopologicalGroup G := (hw.isClosedEmbedding hinj).isInducing.topologicalGroup w
  let ρ : G →* Matrix (Fin n) (Fin n) ℂ := (Matrix.unitaryGroup (Fin n) ℂ).subtype.comp w
  have hκ := isComplexification_toPoints (ρ := ρ) (continuous_subtype_val.comp hw)
    (Subtype.val_injective.comp hinj) fun g ↦ (w g).2
  obtain ⟨f, hf⟩ := exists_bialgHom hι hκ (q := MonoidHom.id G) continuous_id
  have hfs : Function.Surjective f := fun a ↦ by
    obtain ⟨x, hx⟩ := (hι.range_eq.trans hκ.range_eq.symm).subset ⟨a, rfl⟩
    exact ⟨x, hι.injective (funext fun g ↦ (hf g x).trans (congrFun hx g))⟩
  refine ⟨fun b i j ↦ f (coord ρ b i j),
    fun g b i j ↦ (hf g _).trans (toPoints_coord ρ g b i j), ?_⟩
  rw [← (AlgHom.range_eq_top (f : ClosureRing ρ →ₐ[ℂ] A)).2 hfs, ← Algebra.map_top,
    ← adjoin_coord ρ, AlgHom.map_adjoin, ← Set.range_comp]
  rfl

/-- The sum of a unitary representation and its dual. -/
def doubleMatrix (w : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    G →* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ where
  toFun g := Matrix.fromBlocks (w g).1 0 0 ((w g).1.map star)
  map_one' := by
    rw [map_one]
    exact (congrArg _ (Matrix.map_one star (star_zero _) (star_one _))).trans Matrix.fromBlocks_one
  map_mul' g g' := by
    rw [map_mul, Matrix.fromBlocks_multiply]
    simp [Matrix.map_mul (f := starRingEnd ℂ)]

/-- **A faithful unitary representation and its dual**, as a representation in blocks: the
coefficients generate, and those of each block are linearly independent. -/
theorem exists_doubling [CompactSpace G] (hι : IsComplexification ι)
    {w : G →* Matrix.unitaryGroup (Fin n) ℂ} (hw : Continuous w) (hinj : Function.Injective w)
    {block : Fin n → ℕ} (hblock : ∀ g i j, block i ≠ block j → (w g).1 i j = 0)
    (hind : ∀ b, LinearIndependent ℂ fun (p : {i // block i = b} × {i // block i = b}) (g : G) ↦
      (w g).1 p.1 p.2) :
    ∃ (V : BlockRepresentation ℂ A) (e : Fin n ⊕ Fin n ≃ Fin V.n),
      (∀ g, (Matrix.of fun i j ↦ (ι g).ofConv (V.c (e i) (e j))) =
        Matrix.fromBlocks (w g).1 0 0 ((w g).1.map star)) ∧
      ∀ b, LinearIndependent ℂ fun p : {i // V.block i = b} × {i // V.block i = b} ↦
        V.c p.1 p.2 := by
  obtain ⟨c, hc, htop⟩ := exists_adjoin_eq_top hι hw hinj
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let C : Fin n ⊕ Fin n → Fin n ⊕ Fin n → A := fun p q ↦
    Matrix.fromBlocks (Matrix.of (c false)) 0 0 (Matrix.of fun i j ↦ c true j i) p q
  have hC (g : G) (p q) : (ι g).ofConv (C p q) = doubleMatrix w g p q := by
    rcases p with i | i <;> rcases q with j | j <;> simp [C, doubleMatrix, hc]
  have hσ (p q : Fin n ⊕ Fin n) : ∑ x, C p x * C q x.swap = if q = p.swap then 1 else 0 := by
    refine hι.injective (funext fun g ↦ ?_)
    have h (i j) : ∑ x, (w g).1 i x * star ((w g).1 j x) = if i = j then 1 else 0 :=
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (w g).2) i) j
    have h' : (ι g).ofConv (∑ x, C p x * C q x.swap) =
        ∑ x, doubleMatrix w g p x * doubleMatrix w g q x.swap := by
      simp only [map_sum, map_mul, hC]
    refine h'.trans ?_
    rw [Fintype.sum_sum_type]
    rcases p with i | i <;> rcases q with j | j
    · simp [doubleMatrix]
    · simpa [doubleMatrix, apply_ite (ι g).ofConv, eq_comm] using h i j
    · simpa [doubleMatrix, apply_ite (ι g).ofConv, mul_comm] using h j i
    · simp [doubleMatrix]
  let V : BlockRepresentation ℂ A :=
    { n := n + n
      c := fun i j ↦ C (e.symm i) (e.symm j)
      σ := e.symm.trans ((Equiv.sumComm _ _).trans e)
      block := fun i ↦ Sum.elim (fun a ↦ 2 * block a) (fun a ↦ 2 * block a + 1) (e.symm i)
      isComatrix := isComatrix_of_forall_eq hι
        (ρ := (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom.comp (doubleMatrix w))
        fun g i j ↦ hC g _ _
      isSelfPairing := fun i j ↦ by
        have h : j = e.symm.trans ((Equiv.sumComm _ _).trans e) i ↔
            e.symm j = (e.symm i).swap := e.symm_apply_eq.symm
        rw [← e.sum_comp, if_congr h rfl rfl, ← hσ]
        simp
      adjoin_eq_top := by
        refine eq_top_iff.2 (htop ▸ Algebra.adjoin_mono ?_)
        rintro _ ⟨⟨_ | _, i, j⟩, rfl⟩
        · exact ⟨(e (.inl i), e (.inl j)), by simp [C]⟩
        · exact ⟨(e (.inr j), e (.inr i)), by simp [C]⟩
      eq_zero_of_block_ne := fun i j hij ↦ hι.injective (funext fun g ↦ by
        refine (hC g _ _).trans ((?_ : _ = (0 : ℂ)).trans (map_zero (ι g).ofConv).symm)
        rcases hi : e.symm i with i' | i' <;> rcases hj : e.symm j with j' | j' <;>
          simp only [hi, hj, Sum.elim_inl, Sum.elim_inr] at hij
        · exact hblock g _ _ fun h ↦ hij (by rw [h])
        · rfl
        · rfl
        · exact (congrArg star (hblock g _ _ fun h ↦ hij (by rw [h]))).trans (star_zero ℂ)) }
  -- linear independence is checked on the group, in one of the two summands
  have key {b k : ℕ} {s : Fin n → Fin n ⊕ Fin n}
      (hs : ∀ i, V.block i = b → ∃ a, block a = k ∧ e.symm i = s a)
      (h : LinearIndependent ℂ fun (p : {i // block i = k} × {i // block i = k}) (g : G) ↦
        doubleMatrix w g (s p.1) (s p.2)) :
      LinearIndependent ℂ fun p : {i // V.block i = b} × {i // V.block i = b} ↦ V.c p.1 p.2 := by
    choose φ hφ using hs
    let φ' (i : {i // V.block i = b}) : {i // block i = k} := ⟨φ i i.2, (hφ i i.2).1⟩
    have hφ' : Function.Injective φ' := fun i j hij ↦ Subtype.ext (e.symm.injective
      ((hφ i i.2).2.trans ((congrArg (fun a ↦ s a.1) hij).trans (hφ j j.2).2.symm)))
    refine .of_comp (LinearMap.pi fun g ↦ (ι g).ofConv.toLinearMap) ?_
    convert! h.comp (Prod.map φ' φ') (hφ'.prodMap hφ') using 1
    refine funext fun p ↦ funext fun g ↦ (hC g _ _).trans ?_
    rw [(hφ _ p.1.2).2, (hφ _ p.2.2).2]
    rfl
  refine ⟨V, e, fun g ↦ Matrix.ext fun p q ↦ ?_, fun b ↦ ?_⟩
  · exact (congrArg₂ (fun p q ↦ (ι g).ofConv (C p q)) (e.symm_apply_apply p)
      (e.symm_apply_apply q)).trans (hC g p q)
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' b
  · refine key (s := .inl) (fun i hi ↦ ?_) (hind k)
    rcases h : e.symm i with a | a <;> simp only [V, h, Sum.elim_inl, Sum.elim_inr] at hi
    · exact ⟨a, by omega, rfl⟩
    · omega
  · refine key (k := k) (s := .inr) (fun i hi ↦ ?_) ?_
    · rcases h : e.symm i with a | a <;> simp only [V, h, Sum.elim_inl, Sum.elim_inr] at hi
      · omega
      · exact ⟨a, by omega, rfl⟩
    · exact (hind k).map_of_surjective_injective star (starAddEquiv (R := G → ℂ)).toAddMonoidHom
        star_involutive.surjective (fun f ↦ star_eq_zero.1) fun a f ↦ star_smul a f

end BundleQuotient
