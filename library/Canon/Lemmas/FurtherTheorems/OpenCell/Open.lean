/-
Products of two closed subgroups of an affine group that are dense are open.
-/
import Canon.Lemmas.FurtherTheorems.OpenCell.Points
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# Dense products of two subgroups

The image of the product of two closed subgroups of an affine algebraic group is constructible by
Chevalley's theorem, and its points are translates of each other.  So it is open when it is dense.

## Main results

* `FurtherTheorems.PuncturedSurface.OpenCell.isOpen_range_comap`: a dense product is open.
* `FurtherTheorems.PuncturedSurface.OpenCell.pointSubgroup`: the group of complex points of a connected
  subgroup.
-/

noncomputable section

open PrimeSpectrum Set TensorProduct Topology QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization AffineGroup ShortProofs.GoodLocus

namespace FurtherTheorems.PuncturedSurface.OpenCell

/-- The complement of a dense constructible set is not dense. -/
theorem not_dense_compl {R : Type*} [CommRing R] [Nontrivial R] {Z : Set (PrimeSpectrum R)}
    (hZ : IsConstructible Z) (hd : Dense Z) : ¬Dense Zᶜ := by
  obtain ⟨S, _, f, rfl⟩ := exists_range_eq_of_isConstructible hZ
  obtain ⟨S', _, f', hf'⟩ := exists_range_eq_of_isConstructible hZ.compl
  intro hd'
  obtain ⟨I, hI⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top (α := Ideal R))
  have h := (denseRange_comap_iff_minimalPrimes f').1 (by rwa [DenseRange, hf']) I hI
  exact (hf' ▸ h) ((denseRange_comap_iff_minimalPrimes f).1 hd I hI)

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- The complex points of a constructible set are dense in it. -/
theorem subset_closure_inter_range_toPrime [Algebra.FiniteType ℂ H] {Z : Set (PrimeSpectrum H)}
    (hZ : IsConstructible Z) : Z ⊆ closure (Z ∩ range toPrime) := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 hZ
  have : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := ℂ)
  intro x hx
  obtain ⟨C, hC, hx⟩ := mem_iUnion₂.1 hx
  have hl : IsLocallyClosed C.toSet := (isClosed_zeroLocus _).isLocallyClosed.inter
    (isClosed_zeroLocus _).isOpen_compl.isLocallyClosed
  have h : x ∈ closure (C.toSet ∩ closedPoints _) :=
    (JacobsonSpace.closure_inter_closedPoints_eq_closure hl).superset (subset_closure hx)
  refine closure_mono ?_ h
  rintro y ⟨hy, hy'⟩
  obtain ⟨z, hz⟩ := exists_algHom_of_ne_top y.2.ne_top
  exact ⟨mem_biUnion hC hy, .of z, PrimeSpectrum.ext
    (((isClosed_singleton_iff_isMaximal y).1 hy').eq_of_le (RingHom.ker_ne_top _) hz).symm⟩

/-- **Translations**: multiplication by two complex points is continuous. -/
theorem exists_translation (b c : Points ℂ H ℂ) : ∃ T : PrimeSpectrum H → PrimeSpectrum H,
    Continuous T ∧ ∀ x, T (toPrime x) = toPrime (b * x * c) := by
  let u : Points ℂ H H := .map (Algebra.ofId ℂ H) b * .of (.id ℂ H) * .map (Algebra.ofId ℂ H) c
  refine ⟨comap u.hom.toRingHom, continuous_comap _, fun x => PrimeSpectrum.ext ?_⟩
  have h : Points.map x.hom u = b * x * c := by
    rw [map_mul, map_mul, ← Points.map_comp, ← Points.map_comp, Subsingleton.elim
      (x.hom.comp (Algebra.ofId ℂ H)) (.id ℂ ℂ), Points.map_id, Points.map_id]
    rfl
  rw [← h]
  rfl

/-- **A dense product of two closed subgroups is open.** -/
theorem isOpen_range_comap [Algebra.FiniteType ℂ H] {J K : Ideal H} {A B : Subgroup (Points ℂ H ℂ)}
    (hA : ∀ b, b ∈ A ↔ J ≤ RingHom.ker b.hom) (hB : ∀ c, c ∈ B ↔ K ≤ RingHom.ker c.hom)
    (hd : DenseRange (comap ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ J)
      (Ideal.Quotient.mkₐ ℂ K)).comp (Bialgebra.comulAlgHom ℂ H)).toRingHom)) :
    IsOpen (range (comap ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ J)
      (Ideal.Quotient.mkₐ ℂ K)).comp (Bialgebra.comulAlgHom ℂ H)).toRingHom)) := by
  have hmem := toPrime_mem_range_comap_iff J K
  simp only [← hA, ← hB] at hmem
  set φ := (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ J)
    (Ideal.Quotient.mkₐ ℂ K)).comp (Bialgebra.comulAlgHom ℂ H)
  have hS : Algebra.FiniteType ℂ ((H ⧸ J) ⊗[ℂ] (H ⧸ K)) := .trans (S := H ⧸ J) inferInstance
    inferInstance
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing ℂ H
  have hZ : IsConstructible (range (comap φ.toRingHom)) :=
    isConstructible_range_comap <| RingHom.FinitePresentation.of_finiteType.1 <|
      RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ H) <|
        φ.comp_algebraMap ▸ RingHom.finiteType_algebraMap.2 hS
  rw [← isClosed_compl_iff, ← closure_subset_iff_isClosed]
  rintro _ hx ⟨Q, rfl⟩
  -- a complex point of the product that is a limit of the complement
  obtain ⟨y, hy⟩ := exists_algHom_of_ne_top Q.2.ne_top
  have hx₀ : toPrime (.of (y.comp φ)) ∈ closure (range (comap φ.toRingHom))ᶜ :=
    ((le_iff_specializes (comap φ.toRingHom Q) _).1 fun _ hf => hy hf).mem_closed
      isClosed_closure hx
  obtain ⟨b₀, c₀, hb₀, hc₀, h₀⟩ :=
    (hmem (.of (y.comp φ))).1 ⟨⟨RingHom.ker y, RingHom.ker_isPrime _⟩, rfl⟩
  rw [h₀] at hx₀
  have := (y.comp φ).toRingHom.domain_nontrivial
  refine not_dense_compl hZ hd fun z => ?_
  by_cases hz : z ∈ range (comap φ.toRingHom)
  swap
  · exact subset_closure hz
  -- translations carry it to all complex points of the product
  refine closure_minimal ?_ isClosed_closure (subset_closure_inter_range_toPrime hZ hz)
  rintro _ ⟨hz, x, rfl⟩
  obtain ⟨b, c, hb, hc, rfl⟩ := (hmem x).1 hz
  obtain ⟨T, hT, hTx⟩ := exists_translation (b * b₀⁻¹) (c₀⁻¹ * c)
  have h1 : T (toPrime (b₀ * c₀)) = toPrime (b * c) := by
    rw [hTx]
    congr 1
    group
  rw [← h1]
  refine map_mem_closure hT (closure_minimal (subset_closure_inter_range_toPrime hZ.compl)
    isClosed_closure hx₀) ?_
  rintro _ ⟨hx, x, rfl⟩ h
  rw [hTx] at h
  obtain ⟨b', c', hb', hc', h⟩ := (hmem _).1 h
  refine hx ((hmem x).2 ⟨(b * b₀⁻¹)⁻¹ * b', c' * (c₀⁻¹ * c)⁻¹, ?_, ?_, ?_⟩)
  · exact A.mul_mem (A.inv_mem (A.mul_mem hb (A.inv_mem hb₀))) hb'
  · exact B.mul_mem hc' (B.inv_mem (B.mul_mem (B.inv_mem hc₀) hc))
  · rw [mul_assoc, ← mul_assoc b', ← h]
    group

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- **The complex points of a connected subgroup** form a subgroup. -/
def pointSubgroup {s : Set (G.envelopingAlgebra ℂ)} (hs : s ⊆ range (ι G ℂ)) :
    Subgroup (Points ℂ (ClassicalFunctions G) ℂ) where
  carrier := {x | IsPointOf (Algebra.adjoin ℂ s) x}
  mul_mem' := IsPointOf.mul
  one_mem' _ hf := hf 1 (one_mem _)
  inv_mem' {x} hx f hf := hx _ fun a ha => by
    have h : HopfAlgebra.antipode ℂ a ∈ Algebra.adjoin ℂ s := by
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨x, rfl⟩ := hs ha
        exact antipode_ι (G := G) x ▸ neg_mem (Algebra.subset_adjoin ha)
      | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
        exact Subalgebra.smul_mem _ (one_mem _) r
      | add a b _ _ ha hb => exact map_add (HopfAlgebra.antipode ℂ) a b ▸ add_mem ha hb
      | mul a b _ _ ha hb => exact HopfAlgebra.antipode_mul_antidistrib (R := ℂ) a b ▸ mul_mem hb ha
    exact (Hopf.DualSubalgebra.val_antipode (Hopf.FDRep.isClosed_coeffSubalgebra
      (isGroupRep_dual G)) f a).trans (hf _ h)

end FurtherTheorems.PuncturedSurface.OpenCell

end
