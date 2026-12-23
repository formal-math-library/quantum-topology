import Canon.ClassicalLanglands.TwistedProduct
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.Sheaf

/-!
# The twisted product of the affine Grassmannian of a torus

The loop group of a split torus is commutative, so arcs fix every coset and
`(g, x) ↦ (g L⁺T, x)` identifies the pairs modulo arcs with pairs of cosets, at every algebra.
As the cosets form an fppf sheaf, so do the pairs: the twisted product `LT ×^{L⁺T} Gr_T` has the
pairs as its points, and the convolution map becomes the addition of `Gr_T`.

## Main definitions

* `LanglandsSatake.twistedCosetEquiv`: pairs modulo arcs as pairs of cosets.
* `LanglandsSatake.twistedSquareEquiv`: the points of the twisted product as pairs of cosets.

## Main results

* `LanglandsSatake.convolutionMul_twistedSquareEquiv`: multiplication is the product of cosets.
* `LanglandsSatake.bijective_twistedFst_convolutionMul`: the shear map is bijective.
-/

noncomputable section

universe u

open CategoryTheory Opposite HopfAlgebra AlgebraicGeometry

namespace LanglandsSatake

variable {k : Type u} [CommRing k] {X : Type u} [AddCommGroup X]

/-- An arc fixes every coset of loops in a torus. -/
theorem torus_arc_smul {R : Type u} [CommRing R] [Algebra k R]
    (h : ArcGroup k (AddMonoidAlgebra k X) R)
    (x : AffineGrassmannian k (AddMonoidAlgebra k X) R) :
    ArcGroup.toLoopGroup k (AddMonoidAlgebra k X) R h • x = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, mul_comm _ g, mul_inv_rev,
      mul_inv_cancel_left]
    exact inv_mem ⟨h, rfl⟩

variable (k X)

/-- Pairs of a loop and a coset modulo arcs are pairs of cosets, `[g, x] ↦ (g L⁺T, x)`. -/
def twistedCosetEquiv (R : CommAlgCat.{u} k) :
    Quotient (twistedSetoid k (AddMonoidAlgebra k X) R) ≃
      AffineGrassmannian k (AddMonoidAlgebra k X) R ×
        AffineGrassmannian k (AddMonoidAlgebra k X) R :=
  Equiv.ofBijective
    (Quotient.lift (fun p => (AffineGrassmannian.ofLoop k _ R p.1, p.2))
      fun p q ⟨h, h₁, h₂⟩ => Prod.ext
        (QuotientGroup.eq.2 ⟨h⁻¹, by rw [h₁, map_inv]; group⟩)
        (by dsimp only; rw [h₂, torus_arc_smul]))
    ⟨fun a b hab => by
      induction a using Quotient.inductionOn with
      | h p =>
        induction b using Quotient.inductionOn with
        | h q =>
          obtain ⟨h, hh⟩ := QuotientGroup.eq.1 (congrArg Prod.fst hab)
          refine Quotient.sound ⟨h⁻¹, ?_, ?_⟩
          · rw [map_inv, hh]; group
          · rw [torus_arc_smul]; exact (congrArg Prod.snd hab).symm,
    fun y => by
      obtain ⟨c, x⟩ := y
      induction c using QuotientGroup.induction_on with
      | H g => exact ⟨Quotient.mk _ (g, x), rfl⟩⟩

/-- The pair of cosets of a class. -/
theorem twistedCosetEquiv_mk (R : CommAlgCat.{u} k) (g : LoopGroup k (AddMonoidAlgebra k X) R)
    (x : AffineGrassmannian k (AddMonoidAlgebra k X) R) :
    twistedCosetEquiv k X R (Quotient.mk _ (g, x)) = (AffineGrassmannian.ofLoop k _ R g, x) :=
  rfl

/-- The pairs of cosets of classes are natural in the algebra. -/
theorem twistedCosetEquiv_map {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (a : Quotient (twistedSetoid k (AddMonoidAlgebra k X) R)) :
    twistedCosetEquiv k X S ((twistedCosetFunctor k (AddMonoidAlgebra k X)).map φ a) =
      ((loopCosetFunctor k (AddMonoidAlgebra k X)).map φ (twistedCosetEquiv k X R a).1,
        (loopCosetFunctor k (AddMonoidAlgebra k X)).map φ (twistedCosetEquiv k X R a).2) := by
  induction a using Quotient.inductionOn with
  | h p => rfl

/-- Multiplication of a class is the product of its two cosets. -/
theorem twistedCosetMul_eq (R : CommAlgCat.{u} k)
    (a : Quotient (twistedSetoid k (AddMonoidAlgebra k X) R)) :
    (twistedCosetMul k (AddMonoidAlgebra k X)).app R a =
      (twistedCosetEquiv k X R a).1 * (twistedCosetEquiv k X R a).2 := by
  induction a using Quotient.inductionOn with
  | h p =>
    obtain ⟨g, x⟩ := p
    induction x using QuotientGroup.induction_on with
    | H y => rfl

/-- The presheaf of pairs of a loop and a coset modulo arcs of a torus. -/
abbrev torusTwistedCosets : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1) :=
  unopUnop _ ⋙ twistedCosetFunctor k (AddMonoidAlgebra k X) ⋙ uliftFunctor.{u + 1}

/-- The first coset of a class, as a map of presheaves. -/
def torusTwistedFst : torusTwistedCosets k X ⟶ torusCosets k X where
  app T := TypeCat.ofHom fun (a : ULift (Quotient (twistedSetoid k (AddMonoidAlgebra k X)
      (T.unop.unop : CommAlgCat k)))) => ULift.up (twistedCosetEquiv k X _ a.down).1
  naturality _ _ f := by
    ext a
    exact congrArg ULift.up (congrArg Prod.fst (twistedCosetEquiv_map k X f.unop.unop a.down))

/-- The second coset of a class, as a map of presheaves. -/
def torusTwistedSnd : torusTwistedCosets k X ⟶ torusCosets k X where
  app T := TypeCat.ofHom fun (a : ULift (Quotient (twistedSetoid k (AddMonoidAlgebra k X)
      (T.unop.unop : CommAlgCat k)))) => ULift.up (twistedCosetEquiv k X _ a.down).2
  naturality _ _ f := by
    ext a
    exact congrArg ULift.up (congrArg Prod.snd (twistedCosetEquiv_map k X f.unop.unop a.down))

/-- The pairs modulo arcs form an fppf sheaf: they are the pairs of two copies of a sheaf. -/
theorem isSheaf_torusTwistedCosets :
    Presieve.IsSheaf (affineFppfTopology (CommRingCat.of k)) (torusTwistedCosets k X) := by
  intro T S hS x hx
  have hC := isSheaf_torusCosets k X S hS
  obtain ⟨a, ha, hau⟩ := hC (x.map (torusTwistedFst k X)) (hx.map (torusTwistedFst k X))
  obtain ⟨b, hb, hbu⟩ := hC (x.map (torusTwistedSnd k X)) (hx.map (torusTwistedSnd k X))
  refine ⟨ULift.up ((twistedCosetEquiv k X _).symm (a.down, b.down)), fun V f hf => ?_,
    fun c hc => ?_⟩
  · refine ULift.down_injective ((twistedCosetEquiv k X _).injective ?_)
    refine (twistedCosetEquiv_map k X f.unop _).trans ?_
    refine (congrArg (fun p => ((loopCosetFunctor k (AddMonoidAlgebra k X)).map f.unop p.1,
      (loopCosetFunctor k (AddMonoidAlgebra k X)).map f.unop p.2))
        ((twistedCosetEquiv k X _).apply_symm_apply (a.down, b.down))).trans ?_
    exact Prod.ext (congrArg ULift.down (ha f hf)) (congrArg ULift.down (hb f hf))
  · refine ULift.down_injective ((twistedCosetEquiv k X _).injective ?_)
    rw [Equiv.apply_symm_apply]
    refine Prod.ext (congrArg ULift.down (hau ((torusTwistedFst k X).app _ c) fun V f hf => ?_))
      (congrArg ULift.down (hbu ((torusTwistedSnd k X).app _ c) fun V f hf => ?_))
    · rw [← NatTrans.naturality_apply (torusTwistedFst k X) f.op c, hc f hf]; rfl
    · rw [← NatTrans.naturality_apply (torusTwistedSnd k X) f.op c, hc f hf]; rfl

/-- The point of the twisted product of a class. -/
def twistedCosetPoint (R : CommAlgCat.{u} k)
    (a : Quotient (twistedSetoid k (AddMonoidAlgebra k X) R)) :
    (twistedSquare k (AddMonoidAlgebra k X)).obj R :=
  (toSheafify (affineFppfTopology (CommRingCat.of k)) (torusTwistedCosets k X)).app (op (op R))
    (ULift.up.{u + 1} a)

/-- Sheafification adds no points to the pairs modulo arcs. -/
theorem bijective_twistedCosetPoint (R : CommAlgCat.{u} k) :
    Function.Bijective (twistedCosetPoint k X R) := by
  have := isIso_toSheafify (affineFppfTopology (CommRingCat.of k))
    ((isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_torusTwistedCosets k X))
  exact ((isIso_iff_bijective _).1 inferInstance).comp Equiv.ulift.{u + 1}.symm.bijective

/-- **The points of the twisted product are the pairs of cosets.** -/
def twistedSquareEquiv (R : CommAlgCat.{u} k) :
    (twistedSquare k (AddMonoidAlgebra k X)).obj R ≃
      AffineGrassmannian k (AddMonoidAlgebra k X) R ×
        AffineGrassmannian k (AddMonoidAlgebra k X) R :=
  (Equiv.ofBijective _ (bijective_twistedCosetPoint k X R)).symm.trans (twistedCosetEquiv k X R)

/-- The pair of cosets of `[g, x L⁺T]`. -/
theorem twistedSquareEquiv_point (R : CommAlgCat.{u} k)
    (g x : LoopGroup k (AddMonoidAlgebra k X) R) :
    twistedSquareEquiv k X R (twistedSquarePoint k (AddMonoidAlgebra k X) R g x) =
      (AffineGrassmannian.ofLoop k _ R g, AffineGrassmannian.ofLoop k _ R x) :=
  congrArg (twistedCosetEquiv k X R)
    ((Equiv.ofBijective _ (bijective_twistedCosetPoint k X R)).symm_apply_apply
      (Quotient.mk _ (g, AffineGrassmannian.ofLoop k _ R x)))

/-- Every point of the twisted product is a class `[g, x L⁺T]`. -/
theorem exists_twistedSquarePoint_eq (R : CommAlgCat.{u} k)
    (z : (twistedSquare k (AddMonoidAlgebra k X)).obj R) :
    ∃ g x, twistedSquarePoint k (AddMonoidAlgebra k X) R g x = z := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep (twistedSquareEquiv k X R z).1
  obtain ⟨x, hx⟩ := Quotient.exists_rep (twistedSquareEquiv k X R z).2
  refine ⟨g, x, (twistedSquareEquiv k X R).injective ?_⟩
  rw [twistedSquareEquiv_point]
  exact Prod.ext hg hx

/-- The projection is the first coset. -/
theorem twistedFst_twistedSquareEquiv (R : CommAlgCat.{u} k)
    (z : (twistedSquare k (AddMonoidAlgebra k X)).obj R) :
    (twistedFst k (AddMonoidAlgebra k X)).app R z =
      torusCosetPoint k X R (twistedSquareEquiv k X R z).1 := by
  obtain ⟨g, x, rfl⟩ := exists_twistedSquarePoint_eq k X R z
  rw [twistedFst_point, twistedSquareEquiv_point, torusCosetPoint_ofLoop]

/-- **The convolution map is the product of the two cosets.** -/
theorem convolutionMul_twistedSquareEquiv (R : CommAlgCat.{u} k)
    (z : (twistedSquare k (AddMonoidAlgebra k X)).obj R) :
    (convolutionMul k (AddMonoidAlgebra k X)).app R z =
      torusCosetPoint k X R ((twistedSquareEquiv k X R z).1 * (twistedSquareEquiv k X R z).2) := by
  obtain ⟨g, x, rfl⟩ := exists_twistedSquarePoint_eq k X R z
  rw [convolutionMul_point, twistedSquareEquiv_point]
  exact (torusCosetPoint_ofLoop k X R (g * x)).symm

/-- The pairs of cosets are natural in the algebra. -/
theorem twistedSquareEquiv_map {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (z : (twistedSquare k (AddMonoidAlgebra k X)).obj R) :
    twistedSquareEquiv k X S ((twistedSquare k (AddMonoidAlgebra k X)).map φ z) =
      ((loopCosetFunctor k (AddMonoidAlgebra k X)).map φ (twistedSquareEquiv k X R z).1,
        (loopCosetFunctor k (AddMonoidAlgebra k X)).map φ (twistedSquareEquiv k X R z).2) := by
  obtain ⟨g, x, rfl⟩ := exists_twistedSquarePoint_eq k X R z
  rw [twistedSquarePoint_map]
  refine (twistedSquareEquiv_point k X S _ _).trans ?_
  rw [twistedSquareEquiv_point]
  rfl

/-- **The shear map** `(pr₁, m) : Gr ×̃ Gr → Gr × Gr` is bijective on points. -/
theorem bijective_twistedFst_convolutionMul (R : CommAlgCat.{u} k) :
    Function.Bijective fun z : (twistedSquare k (AddMonoidAlgebra k X)).obj R =>
      ((twistedFst k (AddMonoidAlgebra k X)).app R z,
        (convolutionMul k (AddMonoidAlgebra k X)).app R z) := by
  have hb := bijective_torusCosetPoint k X R
  have : (fun z : (twistedSquare k (AddMonoidAlgebra k X)).obj R =>
      ((twistedFst k (AddMonoidAlgebra k X)).app R z,
        (convolutionMul k (AddMonoidAlgebra k X)).app R z)) =
      Prod.map (torusCosetPoint k X R) (torusCosetPoint k X R) ∘
        Equiv.prodShear (Equiv.refl _) Equiv.mulLeft ∘ twistedSquareEquiv k X R := funext fun z =>
    Prod.ext (twistedFst_twistedSquareEquiv k X R z) (convolutionMul_twistedSquareEquiv k X R z)
  rw [this]
  exact (hb.prodMap hb).comp ((Equiv.bijective _).comp (Equiv.bijective _))

end LanglandsSatake
