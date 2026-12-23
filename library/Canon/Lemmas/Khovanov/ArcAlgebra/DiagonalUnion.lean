/-
Mayer-Vietoris for sets of configurations that are unions of diagonals.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.DiagonalMayerVietoris
import Canon.Lemmas.SingularCohomology.SphereFactor

/-!
# Mayer-Vietoris inside an invariant set of configurations

Two unions of diagonals `U`, `V` of an invariant set of configurations satisfy Mayer-Vietoris
inside their union `U ∪ V`, with no thickenings in the statement.

## Main definitions

* `DiagonalCollapse.IsDiagonalUnion X U`: `U` is a union of diagonals of `X`.

## Main results

* `DiagonalCollapse.IsDiagonalUnion.eq_zero_of_restrict`: injectivity.
* `DiagonalCollapse.IsDiagonalUnion.exists_glue`: gluing of classes.
-/

universe w

open AlgebraicTopology

noncomputable section

namespace DiagonalCollapse

variable {ι : Type} [Fintype ι] {X U V : Set (ι → ℝ)} {R : Type w} [CommRing R]

/-- A set of configurations that is a union of diagonals of `X`. -/
def IsDiagonalUnion (X U : Set (ι → ℝ)) : Prop :=
  ∃ (κ : Type) (E : κ → Set (ι × ι)), U = diagonalSet X E

omit [Fintype ι] in
/-- A union of diagonals of an invariant set is invariant. -/
theorem invariant_diagonalSet {κ : Type*} (hX : Invariant X) (E : κ → Set (ι × ι)) :
    Invariant (diagonalSet X E) :=
  ⟨fun x hx f hf h0 h1 => ⟨hX.comp_mem x hx.1 f hf h0 h1,
    hx.2.imp fun _ hk pq hpq => congrArg f (hk pq hpq)⟩⟩

/-- The map between two descriptions of a subset of configurations. -/
def reembed {W U : Set (ι → ℝ)} {P : Set W} (h : ∀ x ∈ P, (x : ι → ℝ) ∈ U) : C(P, U) :=
  ⟨fun x => ⟨x.1.1, h x.1 x.2⟩, by fun_prop⟩

/-- The map back from a set of configurations to the corresponding subset of `W`. -/
def reembedInv {W U : Set (ι → ℝ)} {P : Set W} (hU : U ⊆ W) (h : ∀ x : U, ⟨x.1, hU x.2⟩ ∈ P) :
    C(U, P) :=
  ⟨fun x => ⟨⟨x.1, hU x.2⟩, h x⟩, by fun_prop⟩

namespace IsDiagonalUnion

omit [Fintype ι] in
/-- A union of diagonals is contained in the ambient set. -/
theorem subset (hU : IsDiagonalUnion X U) : U ⊆ X := by
  obtain ⟨κ, E, rfl⟩ := hU
  exact fun x hx => hx.1

omit [Fintype ι] in
/-- The union of two unions of diagonals is one. -/
theorem union (hU : IsDiagonalUnion X U) (hV : IsDiagonalUnion X V) :
    IsDiagonalUnion X (U ∪ V) := by
  obtain ⟨κ₁, E₁, rfl⟩ := hU
  obtain ⟨κ₂, E₂, rfl⟩ := hV
  refine ⟨κ₁ ⊕ κ₂, Sum.elim E₁ E₂, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro (⟨hx, a, ha⟩ | ⟨hx, b, hb⟩)
    · exact ⟨hx, Sum.inl a, ha⟩
    · exact ⟨hx, Sum.inr b, hb⟩
  · rintro ⟨hx, a | b, hk⟩
    · exact Or.inl ⟨hx, a, hk⟩
    · exact Or.inr ⟨hx, b, hk⟩

omit [Fintype ι] in
/-- The empty set is a union of diagonals. -/
theorem empty : IsDiagonalUnion X ∅ :=
  ⟨Empty, Empty.elim, (Set.eq_empty_iff_forall_notMem.2 fun _ h => h.2.elim fun k _ => k.elim).symm⟩

/-- If every class of `U ∩ V` comes from `U`, a class of `U ∪ V` that vanishes on both is zero. -/
theorem eq_zero_of_restrict (hU : IsDiagonalUnion X U) (hV : IsDiagonalUnion X V)
    (hX : Invariant X)
    (hsurj : ∀ k, Function.Surjective (singularCohomologyB.map R R k
      (inclusionMap (Set.inter_subset_left : U ∩ V ⊆ U)))) {k : ℕ}
    (γ : singularCohomologyB R ↥(U ∪ V) R k)
    (hγ₁ : singularCohomologyB.map R R k (inclusionMap Set.subset_union_left) γ = 0)
    (hγ₂ : singularCohomologyB.map R R k (inclusionMap Set.subset_union_right) γ = 0) :
    γ = 0 := by
  obtain ⟨κ, E, hW⟩ := hU.union hV
  have hinv : Invariant (U ∪ V) := hW ▸ invariant_diagonalSet hX E
  have hUX := hU.subset
  have hVX := hV.subset
  obtain ⟨κ₁, E₁, rfl⟩ := hU
  obtain ⟨κ₂, E₂, rfl⟩ := hV
  let φ₁ : C(part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁, diagonalSet X E₁) :=
    reembed fun x hx => ⟨x.2.elim (fun h => h.1) fun h => h.1, hx.2⟩
  let φ₂ : C(part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂, diagonalSet X E₂) :=
    reembed fun x hx => ⟨x.2.elim (fun h => h.1) fun h => h.1, hx.2⟩
  have hcov : part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁ ∪
      part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂ = Set.univ :=
    Set.eq_univ_iff_forall.2 fun x => x.2.imp (fun h => ⟨x.2, h.2⟩) fun h => ⟨x.2, h.2⟩
  have h₁ : singularCohomologyB.map R R k
      (subsetInclusion (part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁)) γ = 0 := by
    have e : subsetInclusion (part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁) =
        (inclusionMap Set.subset_union_left).comp φ₁ := rfl
    rw [e, ← singularCohomologyB.map_map, hγ₁, map_zero]
  have h₂ : singularCohomologyB.map R R k
      (subsetInclusion (part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂)) γ = 0 := by
    have e : subsetInclusion (part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂) =
        (inclusionMap Set.subset_union_right).comp φ₂ := rfl
    rw [e, ← singularCohomologyB.map_map, hγ₂, map_zero]
  cases k with
  | zero => exact eq_zero_of_diagonal_cover_zero hinv hcov γ h₁ h₂
  | succ k =>
    refine eq_zero_of_diagonal_cover hinv hcov (fun g => ?_) γ h₁ h₂
    let ψ : C(↥(diagonalSet X E₁ ∩ diagonalSet X E₂),
        ↥(part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁ ∩
          part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂)) :=
      reembedInv (fun x hx => Or.inl hx.1)
        fun x => ⟨⟨Or.inl x.2.1, x.2.1.2⟩, Or.inl x.2.1, x.2.2.2⟩
    let φ : C(↥(part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁ ∩
          part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂),
        ↥(diagonalSet X E₁ ∩ diagonalSet X E₂)) :=
      reembed fun x hx => ⟨(φ₁ ⟨x, hx.1⟩).2, (φ₂ ⟨x, hx.2⟩).2⟩
    obtain ⟨α, hα⟩ := hsurj k (singularCohomologyB.map R R k ψ g)
    refine ⟨singularCohomologyB.map R R k φ₁ α, 0, ?_⟩
    rw [map_zero, add_zero, singularCohomologyB.map_map]
    have e : φ₁.comp (inclusionMap Set.inter_subset_left) =
        (inclusionMap Set.inter_subset_left).comp φ := rfl
    have e' : ψ.comp φ = ContinuousMap.id _ := rfl
    rw [e, ← singularCohomologyB.map_map, hα, singularCohomologyB.map_map, e',
      singularCohomologyB.map_id]
    rfl

/-- Two classes of `U` and `V` with the same restriction to `U ∩ V` are the restrictions of a
class of `U ∪ V`. -/
theorem exists_glue (hU : IsDiagonalUnion X U) (hV : IsDiagonalUnion X V) (hX : Invariant X)
    {k : ℕ} (α : singularCohomologyB R U R k) (β : singularCohomologyB R V R k)
    (h : singularCohomologyB.map R R k (inclusionMap Set.inter_subset_left) α =
      (singularCohomologyB.map R R k (inclusionMap Set.inter_subset_right) β :
        singularCohomologyB R ↥(U ∩ V) R k)) :
    ∃ γ : singularCohomologyB R ↥(U ∪ V) R k,
      singularCohomologyB.map R R k (inclusionMap Set.subset_union_left) γ = α ∧
        singularCohomologyB.map R R k (inclusionMap Set.subset_union_right) γ = β := by
  obtain ⟨κ, E, hW⟩ := hU.union hV
  have hinv : Invariant (U ∪ V) := hW ▸ invariant_diagonalSet hX E
  obtain ⟨κ₁, E₁, rfl⟩ := hU
  obtain ⟨κ₂, E₂, rfl⟩ := hV
  let φ₁ : C(part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁, diagonalSet X E₁) :=
    reembed fun x hx => ⟨x.2.elim (fun h => h.1) fun h => h.1, hx.2⟩
  let φ₂ : C(part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂, diagonalSet X E₂) :=
    reembed fun x hx => ⟨x.2.elim (fun h => h.1) fun h => h.1, hx.2⟩
  let ψ₁ : C(diagonalSet X E₁, part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁) :=
    reembedInv (fun x hx => Or.inl hx) fun x => ⟨Or.inl x.2, x.2.2⟩
  let ψ₂ : C(diagonalSet X E₂, part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂) :=
    reembedInv (fun x hx => Or.inr hx) fun x => ⟨Or.inr x.2, x.2.2⟩
  let φ : C(↥(part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁ ∩
        part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂),
      ↥(diagonalSet X E₁ ∩ diagonalSet X E₂)) :=
    reembed fun x hx => ⟨(φ₁ ⟨x, hx.1⟩).2, (φ₂ ⟨x, hx.2⟩).2⟩
  have hcov : part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁ ∪
      part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂ = Set.univ :=
    Set.eq_univ_iff_forall.2 fun x => x.2.imp (fun h => ⟨x.2, h.2⟩) fun h => ⟨x.2, h.2⟩
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_map_eq_of_diagonal_cover hinv hcov
    (singularCohomologyB.map R R k φ₁ α) (singularCohomologyB.map R R k φ₂ β) (by
      rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
      have e₁ : φ₁.comp (inclusionMap Set.inter_subset_left) =
          (inclusionMap Set.inter_subset_left).comp φ := rfl
      have e₂ : φ₂.comp (inclusionMap Set.inter_subset_right) =
          (inclusionMap Set.inter_subset_right).comp φ := rfl
      rw [e₁, e₂, ← singularCohomologyB.map_map, h, singularCohomologyB.map_map])
  refine ⟨γ, ?_, ?_⟩
  · have e : inclusionMap Set.subset_union_left =
        (subsetInclusion (part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₁)).comp ψ₁ := rfl
    rw [e, ← singularCohomologyB.map_map, hγ₁, singularCohomologyB.map_map]
    exact LinearMap.congr_fun (singularCohomologyB.map_id R R k) α
  · have e : inclusionMap Set.subset_union_right =
        (subsetInclusion (part (diagonalSet X E₁ ∪ diagonalSet X E₂) E₂)).comp ψ₂ := rfl
    rw [e, ← singularCohomologyB.map_map, hγ₂, singularCohomologyB.map_map]
    exact LinearMap.congr_fun (singularCohomologyB.map_id R R k) β

end IsDiagonalUnion

end DiagonalCollapse
