/-
The matrices up to sign of the isometries of a group, seen in a normalisation.
-/
import Canon.Lemmas.Kleinian.Deformation.Reversing
import Canon.Lemmas.Kleinian.Teichmueller.Space

/-!
# The projective group of a group of isometries in a normalisation

The matrices acting as elements of a group `G` of isometries, up to sign and moved by a matrix
`m`, form a subgroup of `PSL(2, ℂ)`.  It is discrete and countable when the matrices of `G` form
a discrete group, and with the image under `m` of an invariant set that contains the preimages of
`0`, `1` and `∞` it is a frame.

## Main definitions

* `Kleinian.Gluing.projectiveGroup`: the subgroup.
* `Kleinian.Gluing.frameOf`: the frame.

## Main results

* `Kleinian.Gluing.mk_mem_projectiveGroup`: membership.
* `Kleinian.Gluing.discreteTopology_projectiveGroup`,
  `Kleinian.Gluing.countable_projectiveGroup`: discreteness and countability.
-/

open Filter Function Hyperbolic Set Topology
open Kleinian.Deformation Kleinian.Teichmueller
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Gluing

variable {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {m : SL(2, ℂ)}

/-- The matrices of `G` up to sign, conjugated by `m`. -/
def projectiveGroup (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (m : SL(2, ℂ)) :
    Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  ((G.comap moebius).map (MulAut.conj m).toMonoidHom).map (QuotientGroup.mk' _)

/-- A matrix up to sign lies in the group when it is that of an element of `G`, moved. -/
theorem mk_mem_projectiveGroup {A : SL(2, ℂ)} :
    ((m * A * m⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈
      projectiveGroup G m ↔ moebius A ∈ G := by
  refine ⟨?_, fun h => ⟨_, ⟨A, h, rfl⟩, rfl⟩⟩
  rintro ⟨_, ⟨B, hB, rfl⟩, he⟩
  have hsign : moebius (MulAut.conj m B) = moebius (m * A * m⁻¹) := by
    rcases eq_or_eq_neg_of_moebiusAtInfinity_eq (g := MulAut.conj m B) (h := m * A * m⁻¹)
      (fun p => congrArg (fun q => sphereMoebius q p) he) with e | e
    · rw [e]
    · rw [e, neg_eq_neg_one_mul, map_mul, moebius_neg_one, one_mul]
  rw [MulAut.conj_apply, map_mul, map_mul, map_mul, map_mul] at hsign
  rw [← mul_left_cancel (mul_right_cancel hsign)]
  exact hB

/-- Every element is a moved matrix of `G`. -/
theorem exists_of_mem_projectiveGroup {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : a ∈ projectiveGroup G m) :
    ∃ A : SL(2, ℂ), moebius A ∈ G ∧ ((m * A * m⁻¹ : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = a := by
  obtain ⟨_, ⟨B, hB, rfl⟩, rfl⟩ := ha
  exact ⟨B, hB, rfl⟩

/-- Smaller groups give smaller groups. -/
theorem projectiveGroup_mono {H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : G ≤ H) :
    projectiveGroup G m ≤ projectiveGroup H m :=
  Subgroup.map_mono (Subgroup.map_mono (Subgroup.comap_mono h))

/-- Moving the group by `m` and `n` differ by conjugation with `m n⁻¹`. -/
theorem conj_mem_projectiveGroup (n : SL(2, ℂ))
    (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ((m * n⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * a *
        ((m * n⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)⁻¹ ∈
      projectiveGroup G m ↔ a ∈ projectiveGroup G n := by
  induction a using QuotientGroup.induction_on with | _ A => ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    show m * n⁻¹ * A * (m * n⁻¹)⁻¹ = m * (n⁻¹ * A * n) * m⁻¹ by group,
    mk_mem_projectiveGroup]
  conv_rhs => rw [show A = n * (n⁻¹ * A * n) * n⁻¹ by group]
  rw [mk_mem_projectiveGroup]

/-- **Discreteness.** -/
theorem discreteTopology_projectiveGroup (h : DiscreteTopology (G.comap moebius)) :
    DiscreteTopology (projectiveGroup G m) := by
  rw [discreteTopology_iff_isOpen_singleton_one] at h ⊢
  obtain ⟨U, hU, hUG⟩ := isOpen_induced_iff.1 h
  set f := fun A : SL(2, ℂ) => m⁻¹ * A * m
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  refine isOpen_induced_iff.2
    ⟨_, QuotientGroup.isOpenMap_coe (N := Subgroup.center SL(2, ℂ)) _ (hU.preimage hf), ?_⟩
  ext ⟨a, ha⟩
  simp only [mem_preimage, mem_singleton_iff]
  refine ⟨?_, fun e => ⟨1, ?_, ?_⟩⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' : moebius (f u) ∈ G := by
      rw [← mk_mem_projectiveGroup (m := m), show m * f u * m⁻¹ = u by simp [f, mul_assoc]]
      exact ha
    have h1 : (⟨f u, hu'⟩ : G.comap moebius) ∈ Subtype.val ⁻¹' U := hu
    rw [hUG, mem_singleton_iff, Subtype.ext_iff] at h1
    have : u = 1 := by
      have := congrArg (fun v => m * v * m⁻¹) (show f u = 1 from h1)
      simpa [f, mul_assoc] using this
    subst this
    rfl
  · have h1 : (1 : G.comap moebius) ∈ Subtype.val ⁻¹' U := hUG ▸ mem_singleton _
    show m⁻¹ * 1 * m ∈ U
    rwa [mul_one, inv_mul_cancel]
  · rw [show a = 1 from congrArg Subtype.val e]
    rfl

/-- **Countability.** -/
theorem countable_projectiveGroup (h : DiscreteTopology (G.comap moebius)) :
    Countable (projectiveGroup G m) := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have : SecondCountableTopology SL(2, ℂ) :=
    (Topology.IsEmbedding.subtypeVal).secondCountableTopology
  have hc : (↑(G.comap moebius) : Set SL(2, ℂ)).Countable :=
    countable_coe_iff.1
      ((TopologicalSpace.separableSpace_iff_countable (α := G.comap moebius)).1 inferInstance)
  exact countable_coe_iff.2 ((hc.image _).image _)

/-- **The frame** of a group with an invariant set in the normalisation `m`. -/
def frameOf (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (B : Set (OnePoint ℂ))
    (m : SL(2, ℂ)) (hB : ∀ A : SL(2, ℂ), moebius A ∈ G → MapsTo (moebiusAtInfinity A) B B)
    (h0 : moebiusAtInfinity m⁻¹ ((0 : ℂ) : OnePoint ℂ) ∈ B)
    (h1 : moebiusAtInfinity m⁻¹ ((1 : ℂ) : OnePoint ℂ) ∈ B)
    (hi : moebiusAtInfinity m⁻¹ ∞ ∈ B) : Frame where
  group := projectiveGroup G m
  boundary := moebiusAtInfinity m⁻¹ ⁻¹' B
  zero_mem := h0
  one_mem := h1
  infty_mem := hi
  mapsTo a ha x hx := by
    obtain ⟨A, hA, rfl⟩ := exists_of_mem_projectiveGroup ha
    rw [mem_preimage, sphereMoebius_mk, ← moebiusAtInfinity_mul,
      show m⁻¹ * (m * A * m⁻¹) = A * m⁻¹ by group, moebiusAtInfinity_mul]
    exact hB A hA hx

end Kleinian.Gluing
