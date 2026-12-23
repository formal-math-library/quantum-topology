import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Pieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.ConstantRank
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebCohomology

/-!
# Blocks of constant rank and the columns of a web

A map of webs splits a column off a strand on the right of a vertex. Consider the open substack
where this column does not vanish in some rows of the matrix of the vertex. If the block of these
rows and of the strand has constant rank on a locally closed substack, then the powers of the Chern
class of the column, below the rank, are a basis of the classes on the open substack, for all
sheaves on the locally closed substack.

## Main results

* `WebsterWilliamson.QuotientStack.VectorBundle.IsSplitting.isExtBasis_of_rank_eq`
* `WebsterWilliamson.Web.Hom.IsSplit.isExtBasis_of_rank_eq`
-/

universe w

open CategoryTheory Limits Abelian Matrix Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts StatementNotions.EtaleCohomology FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [IsAlgClosed F]

namespace QuotientStack.VectorBundle.IsSplitting

variable {S S' : QuotientStack k} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
  {V : VectorBundle S ι} {p : ι} {φ : Map S' S} {χ : Character S'} (h : V.IsSplitting p φ χ)
  (hV : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Surjective (V.value A))
  (τ : V.Matrices ι') {U U' : OpenPart S} {m : ℕ}
  (hm : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ U'.1 L → x ∉ U.1 L →
    (τ.value x).rank = m) {D : OpenPart S'}
  (hD : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S'.Points A), x ∈ D.1 A ↔
    Ideal.span (Set.range fun i ↦ τ.value (φ.onPoints x) i p) = ⊤)

include h hD in
omit [Fintype k] [IsAlgClosed F] in
theorem openPreimage_nonzeroPart : openPreimage h.toLines τ.nonzeroPart = D := by
  refine Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦ ?_)
  refine Iff.trans (iff_of_eq (congrArg (· = ⊤) ?_)) (hD A x).symm
  have h₁ : τ.value (φ.onPoints x) * vecMulVec (Pi.single p 1) (Pi.single p (1 : A)) =
      vecMulVec ((τ.value (φ.onPoints x)).col p) (Pi.single p 1) := by
    rw [mul_vecMulVec, mulVec_single_one]
  refine (congrArg spanEntries h₁).trans (le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_))
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨(i, p), by simp [vecMulVec_apply]⟩

include h hV hm hD in
/-- If a linear map has constant rank on a locally closed substack, then the powers of the Chern
class of a basis vector, below the rank, are a basis of the classes on the open substack where the
map does not kill the basis vector. -/
theorem isExtBasis_of_rank_eq (c : ChernClasses.{w} k F ℓ) (hπ : (φ.comp D.inclusion).IsSmooth)
    (b : ℤ) {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    (hX : stratumSheaves F ℤ_[ℓ] U U' X) (n : ℕ) :
    IsExtBasis (inverseImage hπ ℤ_[ℓ])
      (fun i : Fin m ↦ c.inverseImagePow (χ.pullback D.inclusion) hπ b i) X n := by
  obtain rfl := h.openPreimage_nonzeroPart τ hD
  have hθ := (h.isLocalEquivalence_toLines hV).openMap τ.nonzeroPart
  have hρ : (V.projection.comp τ.nonzeroPart.inclusion).IsSmooth :=
    V.isSmooth_projection.comp τ.nonzeroPart.isSmooth_inclusion
  have h₁ := isExtBasis_comp c @hρ @hθ.isSmooth @hπ rfl (hθ.bijective_mapExtAddHom _ _ n)
    (FurtherNotions.WebsterWilliamson.isExtBasis_of_rank_eq τ hm c @hρ b hX n)
  have hi (i : ℕ) : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine h₁.of_iso (fun i ↦ ⟨(-1 : ℤ) ^ (i : ℕ) • 𝟙 _, (-1 : ℤ) ^ (i : ℕ) • 𝟙 _, ?_, ?_⟩) fun i ↦ ?_
  · simp [smul_smul, hi]
  · simp [smul_smul, hi]
  · exact (congrArg (c.inverseImagePow · hπ b i) (inv_inv _).symm).trans
      (c.inverseImagePow_inv (χ.pullback (openPreimage h.toLines τ.nonzeroPart).inclusion)⁻¹
        @hπ b i)

end QuotientStack.VectorBundle.IsSplitting

namespace Web

variable {N : ℕ} {W W' : Web N}

section Block

variable {a : W.Vertex} {R : Set (Fin N)}
  (hR : ∀ i i', W.edge (W.left a) i = W.edge (W.left a) i' → i ∈ R → i' ∈ R)

include hR in
open scoped Classical in
/-- The block of a union of strands on the left of a vertex and of a strand on its right. -/
def blockMatrices (c : Fin N) : (W.blockBundle k (W.right a) c).Matrices R where
  value {A} _ _ x := (W.points A x a).1.1.toBlock (· ∈ R) (W.edge (W.right a) · = c)
  map_value f x := rfl
  exists_value_smul {A} _ _ g x := by
    let l := W.group A g (W.left a)
    let r := W.group A g (W.right a)
    let M := (W.points A x a).1.1
    have hl : l.1.1.toBlock (· ∈ R) (fun i ↦ ¬ i ∈ R) = 0 := Matrix.ext fun i j ↦
      l.2 i j fun hij ↦ j.2 (hR _ _ hij i.2)
    have hr : r.1.1.toBlock (fun i ↦ ¬ W.edge (W.right a) i = c)
        (W.edge (W.right a) · = c) = 0 := Matrix.ext fun i j ↦ r.2 i j fun hij ↦ i.2 (hij.trans j.2)
    have h₁ : l.1.1 * M * (r⁻¹).1.1 * r.1.1 = l.1.1 * M := by
      rw [Matrix.mul_assoc _ _ r.1.1]
      exact (congrArg (l.1.1 * M * ·) congr(($(inv_mul_cancel r)).1.1)).trans (Matrix.mul_one _)
    refine ⟨l.1.1.toBlock (· ∈ R) (· ∈ R), ?_⟩
    have h₂ := toBlock_mul_eq_add (· ∈ R) (W.edge (W.right a) · = c) (W.edge (W.right a) · = c)
      (l.1.1 * M * (r⁻¹).1.1) r.1.1
    have h₃ := toBlock_mul_eq_add (· ∈ R) (· ∈ R) (W.edge (W.right a) · = c) l.1.1 M
    rw [hr, Matrix.mul_zero, add_zero, h₁, h₃, hl, Matrix.zero_mul, add_zero] at h₂
    exact h₂.symm

end Block

variable {f : W'.Hom W} {a : W.Vertex} {p : Fin N} (h : f.IsSplit (W.right a) p) {R : Set (Fin N)}
  (hR : ∀ i i', W.edge (W.left a) i = W.edge (W.left a) i' → i ∈ R → i' ∈ R)
  {E : W'.Vertex → Set (Fin N × Fin N)} (hE : W'.IsBlockUnion E)
  (hE' : ∀ v i j, (i, j) ∈ E v ↔ v = f.vertex a ∧ i ∈ R ∧ j = p) {U U' : OpenPart (W.stack k)}
  {m : ℕ} (hm : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L),
    x ∈ U'.1 L → x ∉ U.1 L → ((W.points L x a).1.1.toBlock (· ∈ R)
      (W.edge (W.right a) · = W.edge (W.right a) p)).rank = m)

include hR hE' hm in
/-- **Blocks of constant rank**: the powers of the Chern class of a column, below the rank, are a
basis of the classes on the open substack where the column does not vanish in the block. -/
theorem Hom.IsSplit.isExtBasis_of_rank_eq (c : ChernClasses.{w} k F ℓ)
    (hπ : ((f.map k).comp (nonzeroPart hE k).inclusion).IsSmooth) (b : ℤ)
    {X : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
    (hX : stratumSheaves F ℤ_[ℓ] U U' X) (n : ℕ) :
    IsExtBasis (inverseImage hπ ℤ_[ℓ]) (fun i : Fin m ↦
      c.inverseImagePow (h.character.pullback (nonzeroPart hE k).inclusion) hπ b i) X n := by
  classical
  refine h.isSplitting.isExtBasis_of_rank_eq (W.surjective_value_blockBundle k _ _)
    (blockMatrices hR _) hm (fun A _ _ x ↦ ?_) c hπ b hX n
  refine iff_of_eq (congrArg (· = ⊤) (congrArg Ideal.span (Set.ext fun z ↦ ?_)))
  constructor
  · rintro ⟨v, ⟨i, j⟩, hij, rfl⟩
    obtain ⟨rfl, hi, rfl⟩ := (hE' _ _ _).1 hij
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨f.vertex a, _, (hE' _ _ _).2 ⟨rfl, i.2, rfl⟩, rfl⟩

end Web

end WebsterWilliamson
