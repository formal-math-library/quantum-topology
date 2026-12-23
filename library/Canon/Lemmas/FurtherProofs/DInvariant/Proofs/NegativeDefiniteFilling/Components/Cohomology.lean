import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.SignatureComponents

/-!
# Cohomology of finitely many open and closed pieces

A singular simplex of a space that is the union of finitely many disjoint open pieces lies in one
of them.  So a relative class is determined by its restrictions to the pieces, and any family of
classes of the pieces is the family of restrictions of one class.

## Main definitions

* `AlgebraicTopology.opensInclusion U`: the inclusion of an open piece.
* `FurtherProofs.DInvariant.AlgebraicTopology.piecesRestrict`: the restrictions of a class to all
  pieces.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.bijective_piecesRestrict`: the restrictions are
  bijective. -/

universe v w

open Set TopologicalSpace

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {X : Type} [TopologicalSpace X] {ι : Type*} [Fintype ι] (U : ι → Opens X)

/-- The inclusion of an open subset. -/
def opensInclusion (V : Opens X) : C(V, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of an open subset is an embedding. -/
theorem isEmbedding_opensInclusion (V : Opens X) : Topology.IsEmbedding (opensInclusion V) :=
  Topology.IsEmbedding.subtypeVal

/-- The range of the inclusion of an open subset. -/
theorem range_opensInclusion (V : Opens X) : range (opensInclusion V) = (V : Set X) :=
  Subtype.range_val

variable (R A) in
/-- The restrictions of a class of `(X, T)` to the pieces, relative to the traces of `T`. -/
def piecesRestrict (T : Set X) (n : ℕ) :
    relativeCohomology R X A T n →ₗ[R]
      ∀ i, relativeCohomology R (U i) A (Subtype.val ⁻¹' T) n :=
  LinearMap.pi fun i => relativeCohomology.map R A n (opensInclusion (U i)) fun _ hx => hx

omit [Fintype ι] in
/-- A component of the restrictions is the restriction to the piece. -/
theorem piecesRestrict_apply {T : Set X} {n : ℕ} (a : relativeCohomology R X A T n) (i : ι) :
    piecesRestrict R A U T n a i =
      relativeCohomology.map R A n (opensInclusion (U i)) (fun _ hx => hx) a :=
  rfl

variable {U} (hd : Pairwise fun i j => Disjoint (U i : Set X) (U j)) (hc : ∀ x, ∃ i, x ∈ U i)

omit [Fintype ι] in
include hd hc in
/-- The pieces of a finite open partition are open and closed. -/
theorem isClopen_range_opensInclusion (i : ι) : IsClopen (range (opensInclusion (U i))) := by
  rw [range_opensInclusion]
  exact Manifold.isClopen_of_pairwise_disjoint U hd hc i

omit [Fintype ι] in
include hd hc in
/-- A cochain is determined by its restrictions to the pieces. -/
theorem singularCochain_ext_pieces {n : ℕ} {φ ψ : singularCochain X A n}
    (h : ∀ i, singularCochainMap R A n (opensInclusion (U i)) φ =
      singularCochainMap R A n (opensInclusion (U i)) ψ) : φ = ψ := by
  funext σ
  obtain ⟨i, hi⟩ := hc (SingularSimplex.toMap σ (stdSimplex.vertex 0))
  have hcl : IsClopen (range (opensInclusion (U i))) := by
    rw [range_opensInclusion]
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_), (U i).2⟩
    obtain ⟨j, hj⟩ := hc x
    exact ⟨U j, subset_compl_iff_disjoint_right.2 (hd fun h => hx (h ▸ hj)), (U j).2, hj⟩
  obtain ⟨τ, rfl⟩ := exists_toSSet_map_eq_of_mem_range (opensInclusion (U i))
    (isEmbedding_opensInclusion _) hcl σ ⟨_, ⟨⟨_, hi⟩, rfl⟩⟩
  exact congrFun (h i) τ

include hd in
/-- The restriction of a sum of extensions by zero to one piece is that summand. -/
theorem singularCochainMap_sum_extend {n : ℕ} (φ : ∀ i, singularCochain (U i) A n) (j : ι) :
    singularCochainMap R A n (opensInclusion (U j))
      (∑ i, singularCochainExtend R A n (opensInclusion (U i)) (φ i)) = φ j := by
  classical
  rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => absurd (Finset.mem_univ j) h)]
  · exact singularCochainMap_singularCochainExtend n _ (isEmbedding_opensInclusion _).injective _
  refine funext fun σ => singularCochainExtend_apply_of_not_exists (R := R) n
    (opensInclusion (U i)) _ _ fun ⟨τ, hτ⟩ => ?_
  obtain ⟨s₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  have h := congrArg (fun ρ => SingularSimplex.toMap ρ s₀) hτ
  simp only [toMap_toSSet_map] at h
  exact disjoint_left.1 (hd hij) (SingularSimplex.toMap τ s₀).2
    ((congrArg (fun p : X => p ∈ U j) h).mpr (SingularSimplex.toMap σ s₀).2)

include hd hc in
/-- **The classes of a space are the families of classes of its pieces.** -/
theorem bijective_piecesRestrict (T : Set X) (m : ℕ) :
    Function.Bijective (piecesRestrict R A U T (m + 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have h : ∀ i, ∃ γ : singularCochain (U i) A m,
        γ ∈ relativeCochains R (U i) A (Subtype.val ⁻¹' T) m ∧
          singularCoboundary R (U i) A m γ =
            singularCochainMap R A (m + 1) (opensInclusion (U i)) φ.1 := fun i =>
      mem_relativeCoboundaries_succ_iff.1 ((Submodule.Quotient.mk_eq_zero
        (x := relativeCocycleMap R A (m + 1) (opensInclusion (U i)) (fun _ hx => hx) φ)
        ((relativeCoboundaries R (U i) A (Subtype.val ⁻¹' T) (m + 1)).submoduleOf _)).1
        (congrFun ha i))
    choose γ hγ hγd using h
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_relativeCoboundaries_succ_iff.2
      ⟨∑ i, singularCochainExtend R A m (opensInclusion (U i)) (γ i),
        Submodule.sum_mem _ fun i _ => singularCochainExtend_mem_relativeCochains m _
          (isEmbedding_opensInclusion _).injective (fun _ hx => hx) (hγ i), ?_⟩)
    refine singularCochain_ext_pieces (R := R) hd hc fun i => ?_
    rw [singularCochainMap_singularCoboundary, singularCochainMap_sum_extend hd, hγd]
    rfl
  · choose φ hφ using fun i => Submodule.Quotient.mk_surjective _ (a i)
    obtain ⟨ψ, hψ⟩ := Manifold.exists_forall_relativeCocycleMap_eq
      (fun i => opensInclusion (U i)) (fun i => isEmbedding_opensInclusion _)
      (isClopen_range_opensInclusion hd hc)
      (fun i j hij => by simpa only [range_opensInclusion] using hd hij)
      (S := fun i => Subtype.val ⁻¹' T) (fun i _ hx => hx) (fun i _ hx => hx) φ
    exact ⟨Submodule.Quotient.mk ψ,
      funext fun j => (congrArg Submodule.Quotient.mk (hψ j)).trans (hφ j)⟩

omit [Fintype ι] in
/-- Restriction to a piece commutes with forgetting. -/
theorem forget_map_opensInclusion {T : Set X} {n : ℕ} (a : relativeCohomology R X A T n) (i : ι) :
    relativeCohomology.forget R (U i) A (Subtype.val ⁻¹' T) n
        (relativeCohomology.map R A n (opensInclusion (U i)) (fun _ hx => hx) a) =
      singularCohomologyB.map R A n (opensInclusion (U i))
        (relativeCohomology.forget R X A T n a) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

end FurtherProofs.DInvariant.AlgebraicTopology

end
