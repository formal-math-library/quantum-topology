/-
The algebra of chord diagrams on strands and the algebra of Jacobi diagrams on strands.
-/
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordStack
import Canon.Lemmas.Jacobi.StrandResolution.Bijective
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.RingTheory.GradedCompletionExp

/-!
# The two algebras of diagrams on strands

In the algebra of chord diagrams the left factor of a product is the upper one, in that of Jacobi
diagrams the left factor comes first along the strands.  Reading a chord diagram downwards, from
the greater heights to the smaller ones, is therefore an isomorphism of the two algebras.  It is
the linear bijection `FiniteTypeFoundations.chordsToJacobi` after all strands are turned.  It
keeps the degree, extends to the completions and commutes there with the exponential.

## Main definitions

* `Jacobi.StrandResolution.downEquiv`, `Jacobi.StrandResolution.completedDownEquiv`: the
  isomorphisms.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.StrandResolution

open StrandChord FiniteTypeFoundations

section turnAll

variable {k : Type*} [CommRing k] {X : Type} [DecidableEq X]

/-- Turning every strand upside down. -/
abbrev turnAll : ChordAlgebra k X →ₗ[k] ChordAlgebra k X :=
  ChordAlgebra.glue k (fun x : X => (x, 0)) fun _ => true

omit [DecidableEq X] in
/-- The strands are the only pieces of themselves. -/
theorem piece_injective : Function.Injective fun x : X => (x, 0) := fun _ _ h => (Prod.mk.inj h).1

/-- The class of a diagram with all strands turned: no sign, as the end points are of even
number. -/
theorem turnAll_of (D : StrandChord.Diagram X) :
    turnAll (ChordAlgebra.of k X D) =
      ChordAlgebra.of k X (D.glue (fun x : X => (x, 0)) fun _ => true) := by
  rw [turnAll, ChordAlgebra.glue_of k piece_injective,
    show StrandChord.Diagram.glueSign (fun _ => true) D = 1 by
      rw [StrandChord.Diagram.glueSign, Finset.filter_true_of_mem fun _ _ => rfl,
        D.card_points_eq_two_mul_degree, pow_mul]
      simp,
    one_smul]

/-- Turning every strand twice changes nothing. -/
theorem turnAll_turnAll (a : ChordAlgebra k X) : turnAll (turnAll a) = a := by
  rw [turnAll, ChordAlgebra.glue_glue k piece_injective piece_injective _ _ piece_injective
    (t := fun _ : X => false) (fun _ => rfl) (fun a b _ h => absurd h (lt_irrefl 0))
    (fun _ => rfl)]
  refine LinearMap.congr_fun (f := ChordAlgebra.glue k (fun x : X => (x, 0)) fun _ => false)
    (g := LinearMap.id) (LinearMap.ext_on_range (ChordAlgebra.span_range_of k) fun D => ?_) a
  rw [LinearMap.id_apply, ChordAlgebra.glue_of k piece_injective,
    StrandChord.Diagram.glueSign_eq_one fun _ _ => rfl, one_smul]
  conv_lhs => rw [← D.ofRaw_chords]
  rw [StrandChord.Diagram.glue_ofRaw D.isValid_chords piece_injective _ (φ := id) (fun _ _ => rfl)
    (fun _ _ _ _ _ h => absurd h (lt_irrefl 0)) (fun _ _ _ _ _ h => by simpa using h),
    Sym2.map_id, Finset.image_id, D.ofRaw_chords]

/-- Turning every strand reverses the products. -/
theorem turnAll_mul (a b : ChordAlgebra k X) : turnAll (a * b) = turnAll b * turnAll a := by
  induction a using ChordAlgebra.induction_smul_of with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, mul_add, map_add, ha, ha']
  | smul_of c D =>
    induction b using ChordAlgebra.induction_smul_of with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, add_mul, map_add, hb, hb']
    | smul_of e E =>
      simp only [smul_mul_smul_comm, map_smul, mul_comm c e]
      rw [ChordAlgebra.glue_of_mul_of_of_above piece_injective _
        fun a b _ _ h => Or.inr ⟨h, rfl⟩]

variable (k X) in
/-- Turning every strand, as a linear bijection. -/
def turnAllEquiv : ChordAlgebra k X ≃ₗ[k] ChordAlgebra k X :=
  LinearEquiv.ofInvolutive turnAll turnAll_turnAll

end turnAll

variable (k : Type*) [CommRing k] (X : Type) [Fintype X] [DecidableEq X]

/-- Chord diagrams read downwards: a linear bijection with the Jacobi diagrams on strands, which
is an isomorphism of algebras (`downEquiv_mul`). -/
def downEquiv : ChordAlgebra k X ≃ₗ[k] TangleSpace k (fun _ : X => SiteKind.interval) :=
  (turnAllEquiv k X).trans
    (LinearEquiv.ofBijective (chordsToJacobi k fun _ : X => false) (chordsToJacobi_bijective k))

variable {k X}

/-- Reading downwards is reading upwards after turning every strand. -/
theorem downEquiv_apply (a : ChordAlgebra k X) :
    downEquiv k X a = chordsToJacobi k (fun _ : X => false) (turnAll a) :=
  rfl

/-- Products go to products. -/
theorem downEquiv_mul (a b : ChordAlgebra k X) :
    downEquiv k X (a * b) = downEquiv k X a * downEquiv k X b := by
  have h : ∀ u v : TangleSpace k (fun _ : X => SiteKind.interval),
      u * v = TangleSpace.stack k _ (fun _ => Or.inl rfl) u v := fun _ _ => rfl
  rw [h, downEquiv_apply, downEquiv_apply, downEquiv_apply, turnAll_mul]
  exact chordsToJacobi_mul k (closed := fun _ : X => false) (fun _ => Or.inl rfl) _ _

/-- The empty diagrams correspond. -/
theorem downEquiv_one : downEquiv k X 1 = 1 := by
  rw [← (downEquiv k X).apply_symm_apply 1]
  conv_rhs => rw [← one_mul ((downEquiv k X).symm 1)]
  rw [downEquiv_mul, (downEquiv k X).apply_symm_apply, mul_one]

variable (k X) in
/-- The isomorphism of the algebras. -/
def downAlgEquiv : ChordAlgebra k X ≃ₐ[k] TangleSpace k (fun _ : X => SiteKind.interval) :=
  AlgEquiv.ofLinearEquiv (downEquiv k X) downEquiv_one downEquiv_mul

/-- The isomorphism carries each degree onto the same degree. -/
theorem downEquiv_mem_degreePart {a : ChordAlgebra k X} {d : ℕ} :
    downEquiv k X a ∈ TangleSpace.degreePart k (fun _ : X => SiteKind.interval) d ↔
      a ∈ ChordAlgebra.degreePart k X d := by
  refine ⟨fun h => ?_, fun h => chordsToJacobi_mem_degreePart k (fun _ : X => false) d
    (ChordAlgebra.glue_mem_degreePart k _ _ d a h)⟩
  have h' : chordsToJacobi k (fun _ : X => false) (turnAll a) ∈
      TangleSpace.degreePart k (skeletonKinds fun _ : X => false) d := h
  rw [← map_degreePart_chordsToJacobi] at h'
  obtain ⟨b, hb, e⟩ := Submodule.mem_map.mp h'
  rw [← turnAll_turnAll a, ← chordsToJacobi_injective k e]
  exact ChordAlgebra.glue_mem_degreePart k _ _ d b hb

/-- The inverse keeps the degree. -/
theorem downEquiv_symm_mem_degreePart {x : TangleSpace k (fun _ : X => SiteKind.interval)}
    {d : ℕ} (hx : x ∈ TangleSpace.degreePart k (fun _ : X => SiteKind.interval) d) :
    (downAlgEquiv k X).symm x ∈ ChordAlgebra.degreePart k X d :=
  downEquiv_mem_degreePart.mp (((downAlgEquiv k X).apply_symm_apply x).symm ▸ hx :
    downEquiv k X ((downAlgEquiv k X).symm x) ∈ _)

/-- The isomorphism respects the degrees, as a homomorphism. -/
theorem downAlgHom_mem_degreePart (d : ℕ) (a : ChordAlgebra k X)
    (ha : a ∈ ChordAlgebra.degreePart k X d) :
    (downAlgEquiv k X).toAlgHom a ∈
      TangleSpace.degreePart k (fun _ : X => SiteKind.interval) d :=
  downEquiv_mem_degreePart.mpr ha

/-- The inverse respects the degrees, as a homomorphism. -/
theorem downAlgHom_symm_mem_degreePart (d : ℕ)
    (x : TangleSpace k (fun _ : X => SiteKind.interval))
    (hx : x ∈ TangleSpace.degreePart k (fun _ : X => SiteKind.interval) d) :
    (downAlgEquiv k X).symm.toAlgHom x ∈ ChordAlgebra.degreePart k X d :=
  downEquiv_symm_mem_degreePart hx

variable (k X) in
/-- The isomorphism of the completions, term by term. -/
def completedDownEquiv : CompletedChordAlgebra k X ≃ₐ[k]
    GradedCompletion (TangleSpace.degreePart k (fun _ : X => SiteKind.interval)) :=
  AlgEquiv.ofAlgHom
    (GradedCompletion.map (downAlgEquiv k X).toAlgHom downAlgHom_mem_degreePart)
    (GradedCompletion.map (downAlgEquiv k X).symm.toAlgHom downAlgHom_symm_mem_degreePart)
    (AlgHom.ext fun x => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      simp)
    (AlgHom.ext fun x => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      simp)

/-- The terms of an image. -/
theorem component_completedDownEquiv (x : CompletedChordAlgebra k X) (d : ℕ) :
    GradedCompletion.component (TangleSpace.degreePart k (fun _ : X => SiteKind.interval)) d
        (completedDownEquiv k X x) =
      downEquiv k X (GradedCompletion.component (ChordAlgebra.degreePart k X) d x) :=
  GradedCompletion.component_map (downAlgEquiv k X).toAlgHom downAlgHom_mem_degreePart d x

/-- The terms of a preimage. -/
theorem component_completedDownEquiv_symm
    (y : GradedCompletion (TangleSpace.degreePart k (fun _ : X => SiteKind.interval))) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart k X) d
        ((completedDownEquiv k X).symm y) =
      (downEquiv k X).symm
        (GradedCompletion.component
          (TangleSpace.degreePart k (fun _ : X => SiteKind.interval)) d y) := by
  apply (downEquiv k X).injective
  rw [← component_completedDownEquiv, AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The exponentials correspond. -/
theorem completedDownEquiv_exp [Algebra ℚ k] (x : CompletedChordAlgebra k X) :
    completedDownEquiv k X (GradedCompletion.exp x) =
      GradedCompletion.exp (completedDownEquiv k X x) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_completedDownEquiv]
  simp only [GradedCompletion.exp, GradedCompletion.component_apply, PowerSeries.coeff_mk,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  have h := component_completedDownEquiv (x ^ n) d
  rw [map_pow] at h
  simpa [GradedCompletion.component_apply] using h.symm

end Jacobi.StrandResolution

end
