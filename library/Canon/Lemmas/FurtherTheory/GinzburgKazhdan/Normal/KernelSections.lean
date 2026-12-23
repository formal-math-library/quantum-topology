import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Sections
import Mathlib.RingTheory.FiniteType

/-!
# Vectors killed by the centralisers

Let `S` be an affine subspace of the dual of the Lie algebra `𝔤` such that all centralisers of the
members of `S` have the same dimension, and let `ρ : 𝔤 → Hom(T, T')` be linear.  For a general point
of `S` every vector killed by the centraliser extends to a regular function on `S` whose values are
killed by the centralisers.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_forall_exists_valueAt_eq`: the extension.
-/

noncomputable section

open HopfAlgebra Matrix Module TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {r : ℕ}

variable (S) in
/-- The regular functions on a set of linear forms are of finite type. -/
theorem finiteType_sliceRing : Algebra.FiniteType ℂ (SliceRing S) := by
  let L : G.LieAlg →ₗ[ℂ] S → ℂ :=
    { toFun ξ s := s.1 ξ
      map_add' ξ η := funext fun s ↦ map_add s.1 ξ η
      map_smul' c ξ := funext fun s ↦ map_smul s.1 c ξ }
  let b := finBasis ℂ G.LieAlg
  have h : sliceFunctions S = Algebra.adjoin ℂ (Set.range (L ∘ b)) := by
    rw [← Algebra.adjoin_span ℂ (s := Set.range (L ∘ b)), Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top]
    rfl
  exact (sliceFunctions S).fg_iff_finiteType.1
    (h ▸ Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)

/-- A linear form on the values of a function. -/
def sectionPairing (l : Module.Dual ℂ G.LieAlg) : SliceRing S ⊗[ℂ] G.LieAlg →ₗ[ℂ] SliceRing S :=
  (TensorProduct.rid ℂ (SliceRing S)).toLinearMap ∘ₗ l.lTensor (SliceRing S)

/-- The values of the pairing. -/
@[simp]
theorem sliceEval_sectionPairing (l : Module.Dual ℂ G.LieAlg)
    (y : SliceRing S ⊗[ℂ] G.LieAlg) (s : S) :
    sliceEval s (sectionPairing l y) = l (valueAt s y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' h h' => simp only [map_add, h, h']
  | tmul r x => simp [sectionPairing, mul_comm]

variable [ConnectedSpace (PrimeSpectrum G.functions)] {T T' : Type} [AddCommGroup T] [Module ℂ T]
  [FiniteDimensional ℂ T] [AddCommGroup T'] [Module ℂ T'] [FiniteDimensional ℂ T']

/-- For a general point of `S` the vectors killed by the centraliser extend to functions with values
killed by the centralisers. -/
theorem exists_forall_exists_valueAt_eq (C : SliceCoordinates S r) {d : ℕ}
    (hd : ∀ s ∈ S, finrank ℂ (centraliser s) = d) (ρ : G.LieAlg →ₗ[ℂ] T →ₗ[ℂ] T') :
    ∃ q : SliceRing S, q ≠ 0 ∧ ∀ s, sliceEval s q ≠ 0 → ∀ t,
      (∀ x ∈ centraliser s.1, ρ x t = 0) → ∃ w : SliceRing S ⊗[ℂ] T, valueAt s w = t ∧
        ∀ (s : S), ∀ x ∈ centraliser s.1, ρ x (valueAt s w) = 0 := by
  have := isDomain_sliceRing C
  have := finiteType_sliceRing S
  have : IsNoetherianRing (SliceRing S) := Algebra.FiniteType.isNoetherianRing ℂ _
  obtain ⟨m, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (centraliserSections S))
  let b := finBasis ℂ T
  let b' := finBasis ℂ T'
  let M : Matrix (Fin m × Fin (finrank ℂ T')) (Fin (finrank ℂ T)) (SliceRing S) :=
    Matrix.of fun p l ↦ sectionPairing (b'.coord p.2 ∘ₗ ρ.flip (b l)) (y p.1)
  -- the kernel of the matrix
  have hM : ∀ (s : S) (v : Fin (finrank ℂ T) → ℂ), M.map (sliceEval s) *ᵥ v = 0 ↔
      ∀ x ∈ centraliser s.1, ρ x (b.equivFun.symm v) = 0 := by
    intro s v
    have h1 : ∀ p, (M.map (sliceEval s) *ᵥ v) p =
        b'.coord p.2 (ρ (valueAt s (y p.1)) (b.equivFun.symm v)) := fun p ↦ by
      simp [M, mulVec, dotProduct, b.equivFun_symm_apply, mul_comm]
    constructor
    · intro h0 x hx
      obtain ⟨z, hz, rfl⟩ := exists_mem_centraliserSections C hd s hx
      rw [← hy] at hz
      clear hx
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact b'.ext_elem fun j ↦ by
          simpa using (h1 (i, j)).symm.trans (congrFun h0 (i, j))
      | zero => simp
      | add z z' _ _ hz hz' => rw [map_add, map_add, LinearMap.add_apply, hz, hz', add_zero]
      | smul c z _ hz => rw [valueAt_smul, map_smul, LinearMap.smul_apply, hz, smul_zero]
    · intro h0
      refine funext fun p ↦ (h1 p).trans ?_
      have hp : y p.1 ∈ centraliserSections S := hy ▸ Submodule.subset_span ⟨p.1, rfl⟩
      rw [h0 _ (hp s), map_zero, Pi.zero_apply]
  obtain ⟨q, hq, hrank⟩ := exists_forall_rank_le (k := ℂ) M
  refine ⟨q, hq, fun s hs t ht ↦ ?_⟩
  obtain ⟨w, hw, hws⟩ := exists_mulVec_eq_zero M (sliceEval s) (hrank _ hs) (v := b.equivFun t)
    ((hM s _).2 (by simpa using ht))
  have hval : ∀ s : S, valueAt s (∑ j, w j ⊗ₜ[ℂ] b j) =
      b.equivFun.symm fun j ↦ sliceEval s (w j) := fun s ↦ by
    simp [b.equivFun_symm_apply]
  refine ⟨∑ j, w j ⊗ₜ b j, ?_, fun s ↦ ?_⟩
  · rw [hval, funext hws, LinearEquiv.symm_apply_apply]
  · rw [hval]
    refine (hM s _).1 (funext fun p ↦ ?_)
    have h := congrArg (sliceEval s) (congrFun hw p)
    rw [Pi.zero_apply, map_zero] at h
    rw [Pi.zero_apply, ← h]
    exact ((sliceEval s).toRingHom.map_mulVec _ _ p).symm

end FurtherTheory.GinzburgKazhdan
