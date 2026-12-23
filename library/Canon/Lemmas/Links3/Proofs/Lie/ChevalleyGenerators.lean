/-
The generators of a split reductive datum are Chevalley generators.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.Lie.StandardRMatrix
import Canon.Lemmas.Lie.SplitReductive.Components

/-!
# Chevalley generators of a split reductive datum

A split reductive datum is a Lie algebra with a torus, an invariant form and a faithful
representation.  For a base of its roots the families of generators chosen in `Chevalley`, which
are normalised by the form, are the Chevalley generators that are normalised by their brackets.

## Main results

* `Published3.Links.SplitReductive.isChevalleyGenerators_iff`: two families are Chevalley
  generators exactly when they are the generators of a structure `Chevalley`.
-/

attribute [local instance] LieRing.ofAssociativeRing

open Lie.SplitReductive

namespace Published3.Links.SplitReductive

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The generalised eigenvectors of a diagonalisable operator are eigenvectors. -/
theorem maxGenEigenspace_le {f : Module.End ℂ V} (hf : ⨆ μ, f.eigenspace μ = ⊤) (μ : ℂ) :
    f.maxGenEigenspace μ ≤ f.eigenspace μ := by
  intro x hx
  have h : x ∈ f.eigenspace μ ⊔ ⨆ (ν) (_ : ν ≠ μ), f.eigenspace ν := by
    rw [← iSup_split_single, hf]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  have hle : ∀ ν, f.eigenspace ν ≤ f.maxGenEigenspace ν := fun ν =>
    f.genEigenspace_le_maximal ν 1
  have hb' : b ∈ ⨆ (ν) (_ : ν ≠ μ), f.maxGenEigenspace ν :=
    iSup₂_mono (fun ν _ => hle ν) hb
  have hbμ : b ∈ f.maxGenEigenspace μ := by
    simpa using sub_mem hx (hle μ ha)
  rw [Submodule.disjoint_def.1 (f.independent_maxGenEigenspace μ) b hbμ hb', add_zero]
  exact ha

/-- **A basis of common eigenvectors** of the torus in the representation. -/
theorem exists_weight_basis [Module.Finite ℂ V] (S : IsDatum H κ ρ) :
    ∃ (t : Set V) (_ : Fintype t) (b : Module.Basis t ℂ V) (ε : t → Module.Dual ℂ H),
      ∀ a (h : H), ρ (h : g) (b a) = ε a h • b a := by
  let f : H → Module.End ℂ V := fun h => ρ (h : g)
  have hc : ∀ h h', Commute (f h) (f h') := fun h h' => by
    have e := ρ.map_lie (h : g) (h' : g)
    rw [S.abelian, map_zero, eq_comm, Ring.lie_def, sub_eq_zero] at e
    exact e
  have htop :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      (fun i j _ => hc i j) fun h => Module.End.iSup_maxGenEigenspace_eq_top (f h)
  let s : Set V := {v | ∃ χ : H → ℂ, ∀ h, f h v = χ h • v}
  have hs : Submodule.span ℂ s = ⊤ := by
    refine eq_top_iff.2 (htop.ge.trans (iSup_le fun χ x hx =>
      Submodule.subset_span ⟨χ, fun h => ?_⟩))
    exact Module.End.mem_eigenspace_iff.1
      (maxGenEigenspace_le (S.diagonalisable h) _ ((Submodule.mem_iInf _).1 hx h))
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent ℂ s
  have : Finite t := hli.finite
  let b : Module.Basis t ℂ V := Module.Basis.mk hli (by
    rw [Subtype.range_coe, hspan, hs])
  have hb : ∀ a : t, b a = a := fun a => by simp [b]
  choose χ hχ using fun a : t => hts a.2
  have hb0 : ∀ a : t, (a : V) ≠ 0 := fun a => hli.ne_zero a
  refine ⟨t, Fintype.ofFinite t, b, fun a => ⟨⟨χ a, fun h h' => ?_⟩, fun c h => ?_⟩,
    fun a h => by rw [hb]; exact hχ a h⟩
  · refine smul_left_injective ℂ (hb0 a) ?_
    simp only
    rw [add_smul, ← hχ, ← hχ, ← hχ]
    simp [f]
  · refine smul_left_injective ℂ (hb0 a) ?_
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [mul_smul, ← hχ, ← hχ]
    simp [f]

variable [Module.Finite ℂ g] [Module.Finite ℂ V] {ι : Type*} [Fintype ι]
  {α : ι → Module.Dual ℂ H}

/-- The weights of the representation are a family of weights of every choice of generators. -/
theorem exists_isWeightFamily {S : IsDatum H κ ρ} (C : Chevalley S α) :
    ∃ (t : Set V) (_ : Fintype t) (ε : t → Module.Dual ℂ H), C.IsWeightFamily ε := by
  classical
  obtain ⟨t, _, b, ε, hε⟩ := exists_weight_basis S
  refine ⟨t, inferInstance, ε, fun x hx => Subtype.ext (S.injective ?_), fun a i => ?_,
    fun i => ⟨LinearMap.trace ℂ V (ρ (C.e i) * ρ (C.f i)), fun x => ?_⟩⟩
  · refine b.ext fun a => ?_
    rw [hε, hx, zero_smul]
    simp
  · exact C.exists_int_of_apply_eq i (b.ne_zero a) (hε a _)
  · have hd : ∀ h : H, LinearMap.toMatrix b b (ρ (h : g)) = Matrix.diagonal fun a => ε a h := by
      intro h
      ext i j
      rw [LinearMap.toMatrix_apply, hε, map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul,
        Matrix.diagonal_apply, Finsupp.single_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hij.symm]
    have key : ∑ a, ε a (C.h i) * ε a x =
        LinearMap.trace ℂ V (ρ (C.h i : g) * ρ (x : g)) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul, hd, hd,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hf : ρ (C.f i) * ρ (x : g) - ρ (x : g) * ρ (C.f i) = α i x • ρ (C.f i) := by
      rw [← Ring.lie_def, ← ρ.map_lie, ← lie_skew, mem_rootVectors.1 (C.f_mem i),
        LinearMap.neg_apply, neg_smul, neg_neg, map_smul]
    rw [key, ← (C.triple i).lie_e_f, ρ.map_lie, Ring.lie_def, sub_mul, map_sub, mul_assoc,
      mul_assoc (ρ (C.f i)), LinearMap.trace_mul_comm ℂ (ρ (C.f i)), mul_assoc, ← map_sub,
      ← mul_sub, hf, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

/-- **Chevalley generators**: families are the generators of a structure `Chevalley` exactly when
they are Chevalley generators of the Lie algebra for the Cartan subalgebra and the base. -/
theorem isChevalleyGenerators_iff (S : IsDatum H κ ρ) (e f : ι → g) :
    H.IsChevalleyGenerators α e f ↔ ∃ C : Chevalley S α, C.e = e ∧ C.f = f := by
  constructor
  · rintro ⟨hb, h, -, -⟩
    have he : ∀ i, e i ∈ rootVectors H (α i) := fun i => mem_rootVectors.2 fun x => ((h i).2.2 x).1
    have hf : ∀ i, f i ∈ rootVectors H (-α i) := fun i => mem_rootVectors.2 fun x => by
      rw [((h i).2.2 x).2, LinearMap.neg_apply, neg_smul]
    have he0 : ∀ i, e i ≠ 0 := fun i => (h i).2.1.e_ne_zero
    refine ⟨⟨hb, e, f, he, hf, he0, fun i => ?_⟩, rfl, rfl⟩
    have hne := S.apply_self_ne_zero (hb.2.1 i).1 (he i) (he0 i)
    have h2 := (h i).2.1.lie_h_e_nsmul
    rw [S.lie_eq (he i) (hf i), smul_lie, mem_rootVectors.1 (he i), smul_smul, ← S.dualForm_eq,
      two_nsmul, ← two_smul ℂ] at h2
    rw [eq_div_iff hne]
    exact smul_left_injective ℂ (he0 i) h2
  · rintro ⟨C, rfl, rfl⟩
    refine ⟨C.isBase, fun i => ?_, fun i j hij => C.lie_e_f_ne hij, ?_⟩
    · have ht := C.triple i
      rw [ht.lie_e_f]
      refine ⟨(C.h i).2, ht, fun x => ⟨mem_rootVectors.1 (C.e_mem i) x, ?_⟩⟩
      rw [mem_rootVectors.1 (C.f_mem i), LinearMap.neg_apply, neg_smul]
    · obtain ⟨m, _, ε, W⟩ := exists_isWeightFamily C
      refine eq_top_iff.2 fun A _ => ?_
      obtain ⟨b, hb, h, rfl⟩ := C.exists_add_eq W A
      refine add_mem (LieSubalgebra.lieSpan_mono ?_ hb)
        (LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2)))
      rw [Set.union_assoc]
      exact Set.subset_union_right

end Published3.Links.SplitReductive
