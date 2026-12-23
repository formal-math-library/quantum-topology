/-
The spaces of bordisms structured by a vector bundle, in the proofs and officially.
-/
import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.Lemmas.Links2.Proofs.HigherBordism.Framed
import Canon.Lemmas.Links2.Proofs.HigherBordism.FrameSpace
import Canon.Lemmas.Topology.OrthonormalFrameBases

/-!
# The spaces of bordisms structured by a vector bundle

Let `ζ` be a vector bundle of rank `n` with inner product.  The space
`Canon.PBordBundleStructured n ζ` of the proofs is made of families of `n`-dimensional bordisms
which vary continuously over the topological simplices, with a class of frames of `ζ` and of tangent
vectors at each point.  The official `HigherBord.PBordStrGamma` is made of families which vary
smoothly over the extended simplices, with isomorphisms of the tangent spaces with fibres of `ζ`.
The natural map from the latter to the former is a bijection of the bordisms without parameters, and
a weak equivalence at every level.

## Main definitions

* `Published2.Links.HigherBordism.frameHomeomorph`: the two spaces of orthonormal frames of `ζ`.
* `Published2.Links.HigherBordism.structuredComparison`: the natural map.

## Main results

* `Published2.Links.HigherBordism.structuredComparison_agrees`: the comparison of the two spaces.
-/

open Set CategoryTheory Opposite Simplicial Bundle Canon.Bordism HigherBord CobordismLow
open Canon (TopologicalSimplex OrthonormalFrame PBordStructured PBordBundleStructured)

noncomputable section

namespace Published2.Links.HigherBordism

variable {n : ℕ} {X : Type} [TopologicalSpace X] (ζ : X → Type) [∀ x, NormedAddCommGroup (ζ x)]
  [∀ x, InnerProductSpace ℝ (ζ x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) ζ] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) ζ]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) ζ]

/-- The vectors of an orthonormal frame of the proofs span the fibre. -/
theorem top_le_span_vec (p : OrthonormalFrame n ζ) : ⊤ ≤ Submodule.span ℝ (range p.vec) := by
  have := OrthonormalFrameB.finiteDimensional_fibre (n := n) (E := ζ) p.base
  exact (p.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank'
    ((Fintype.card_fin n).trans (OrthonormalFrameB.finrank_fibre (n := n) p.base).symm)).ge

/-- **Orthonormal frames.**  The orthonormal frames of the proofs are the official ones. -/
def frameHomeomorph : OrthonormalFrameB n ζ ≃ₜ OrthonormalFrame n ζ where
  toFun p := ⟨p.proj, p.basis, p.basis.orthonormal⟩
  invFun p := .mk p.base (.mk p.orthonormal (top_le_span_vec ζ p))
  left_inv p := congrArg (OrthonormalFrameB.mk p.proj) (DFunLike.coe_injective
    (OrthonormalBasis.coe_mk p.basis.orthonormal _))
  right_inv p := OrthonormalFrame.ext rfl (heq_of_eq
    (OrthonormalBasis.coe_mk p.orthonormal (top_le_span_vec ζ p)))
  continuous_toFun := continuous_induced_rng.2 continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 <| by
    refine continuous_induced_dom.congr fun p => Prod.ext rfl (funext fun i => ?_)
    exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.base)
      (congrFun (OrthonormalBasis.coe_mk p.orthonormal (top_le_span_vec ζ p)) i).symm

/-- The two actions of the orthogonal group on frames agree. -/
theorem frameHomeomorph_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n ζ) :
    frameHomeomorph ζ (g • p) = g • frameHomeomorph ζ p :=
  OrthonormalFrame.ext rfl (heq_of_eq (funext fun j => rotateBasis_apply g p.basis j))

/-- The bordisms of the proofs with fields of classes of official frames are those structured by the
vector bundle. -/
def fieldIso : StructuredFamily.gammaSpace (fieldStructure (structureClassType n
    (OrthonormalFrameB n ζ))) ≅ PBordBundleStructured n ζ :=
  have := isIso_ofTangentialStructure (n := n) (P := OrthonormalFrameB n ζ)
  (asIso (ofTangentialStructure n (OrthonormalFrameB n ζ))).symm ≪≫
    pBordStructuredIso (frameHomeomorph ζ) (frameHomeomorph_smul ζ)

/-- The natural map from the official bordisms structured by a vector bundle to those of the proofs:
it restricts a smooth family over an extended simplex to the simplex, and an isomorphism of a
tangent space with a fibre becomes the class of an orthonormal frame of the fibre and its
preimage. -/
def structuredComparison : PBordStrGamma (EuclideanSpace ℝ (Fin n)) ζ n n ⟶
    HigherCat.Bridge.ofGammaSpace (PBordBundleStructured n ζ) :=
  strComparison ζ ≫ Functor.whiskerLeft HigherCat.Bridge.toCanonGamma
    (Functor.curry.map (fieldIso ζ).hom)

variable {ζ} in
/-- Over a point every family of bordisms with a field of classes of frames comes from exactly one
official tuple of structured bordisms. -/
theorem strToFields_bijective (m : ℕ) (k : Fin n → ℕ) :
    Function.Bijective (strToFields (E := ζ) (m := m) (k := k) (a := ⦋0⦌)) := by
  let c : C(ExtSimplex 0, TopologicalSimplex 0) := .const _ (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
  have h1 : ∀ x : ExtSimplex 0, stdToExt (c x) = x := fun x =>
    (ExtSimplex.eq_vertex_zero _).trans (ExtSimplex.eq_vertex_zero x).symm
  have h2 : ∀ x : TopologicalSimplex 0, c (stdToExt x) = x := fun x =>
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  refine ⟨fun p p' h => strMembers_injective (funext fun x => ?_), fun σ => ?_⟩
  · have h' := congrFun (congrArg fieldMembers h) (c x)
    rwa [fieldMembers_strToFields, fieldMembers_strToFields, Function.comp_apply,
      Function.comp_apply, h1] at h'
  · have hv := (isFieldMemberFamily_fieldMembers σ).comp c
    obtain ⟨G, hG⟩ := hv.isMemberFamily
    obtain ⟨T, rfl⟩ := isSmooth_of_point G
    obtain ⟨p, hp⟩ := exists_strMembers_eq hv hG
    refine ⟨p, fieldMembers_injective (funext fun x => ?_)⟩
    rw [fieldMembers_strToFields, hp, Function.comp_apply, Function.comp_apply, h2]

/-- **The spaces of structured bordisms.**  Let `ζ` be a vector bundle of rank `n` with inner
product. For every number of labels `m` and all numbers of intervals `K`, the natural map from the
official space of bordisms structured by `ζ` to the one of the proofs is a bijection on vertices,
which are the bordisms without parameters, and a weak equivalence. -/
theorem structuredComparison_agrees (m : HigherCat.SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective ((((structuredComparison ζ).app m).app K).app (op ⦋0⦌)) ∧
      HigherCat.IsWeakEquivalence (((structuredComparison ζ).app m).app K) := by
  let e : (StructuredFamily.gammaSpace (fieldStructure (structureClassType n
      (OrthonormalFrameB n ζ)))).obj (⟨m⟩, K) ≅ (PBordBundleStructured n ζ).obj (⟨m⟩, K) :=
    (fieldIso ζ).app (⟨m⟩, K)
  refine ⟨((isIso_iff_bijective (e.hom.app (op ⦋0⦌))).1 inferInstance).comp
    (strToFields_bijective m _), ?_⟩
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((isWeakEquivalence_strRestrict m K).comp (Canon.IsWeakEquivalence.of_isIso e.hom))

end Published2.Links.HigherBordism

end
