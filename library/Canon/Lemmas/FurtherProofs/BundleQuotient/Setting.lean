import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Coefficients
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Gram

/-!
# Frames with an invertible determinant

A curve with marked points `x i`, a self-paired representation of an affine group scheme in blocks
and a twist `m` such that the twisted structure sheaf has `e` sections, more than there are
differentials with simple poles at infinity. For a bundle with values in the representation and
covectors `l i` of length `r` at the `r e` marked points, the values `∑ s, l i s • w s (x i)` of `r`
sections `w s` of the twist form a square matrix if the bundle has degree zero. `theta l l'` is the
product of the determinants for `l` and `l'`, read off the Gram matrix of a frame.

## Main definitions

* `BundleQuotient.BlockRepresentation`, `BundleQuotient.Setting`: the data.
* `BundleQuotient.Setting.IsThetaFrame`: frames of the sections in blocks, for a family with an
  invertible determinant.
* `BundleQuotient.Setting.IsUniversal`: the universal family with such a frame.
* `BundleQuotient.IsBlockLinear`: the group of invertible matrices in blocks.
* `BundleQuotient.Setting.IsFrameAction`: its action on the parameters of the universal family.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace BundleQuotient

/-- A representation in blocks, paired with itself, whose coefficients generate the functions on the
group. -/
structure BlockRepresentation (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] where
  /-- The dimension. -/
  n : ℕ
  /-- The coefficients. -/
  c : Fin n → Fin n → H
  /-- The pairing. -/
  σ : Equiv.Perm (Fin n)
  /-- The block of a coordinate. -/
  block : Fin n → ℕ
  isComatrix : FDComod.IsComatrix (k := k) c
  isSelfPairing : HopfAlgebra.IsSelfPairing c σ
  adjoin_eq_top : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤
  eq_zero_of_block_ne : ∀ i j, block i ≠ block j → c i j = 0

/-- A representation in blocks with marked points on the first chart of a curve, a twist and the sizes
of frames of sections. -/
structure Setting {k : Type u} [Field k] (C : TwoChartCurve k) (H : Type u) [CommRing H]
    [HopfAlgebra k H] extends BlockRepresentation k H where
  /-- The twist. -/
  m : ℤ
  /-- The number of sections of the twisted structure sheaf. -/
  e : ℕ
  /-- The number of sections in a frame. -/
  a : ℕ
  /-- The block of a section in a frame. -/
  frameBlock : Fin a → ℕ
  /-- The length of the covectors. -/
  r : ℕ
  /-- The marked points. -/
  x : Fin (r * e) → C.A₀ →ₐ[k] k
  surjective_twistedDifference : Function.Surjective (C.twistedDifference (m - 1))
  finrank_ker : Module.finrank k (LinearMap.ker (C.twistedDifference m)) = e
  finrank_quotient_lt :
    Module.finrank k (C.A ⧸ LinearMap.range (C.twistedDifference (-1))) < e
  card_frameBlock : ∀ b, Fintype.card {j // frameBlock j = b} =
    Fintype.card {l // block l = b} * e
  injective_x : Function.Injective x
  r_pos : 0 < r

namespace Setting

variable {k H : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  (D : Setting C H) {R : Type u} [CommRing R] [Algebra k R]

/-- The value of a function with parameters at a marked point. -/
def eval (i : Fin (D.r * D.e)) : R ⊗[k] C.A₀ →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) ((Algebra.ofId k R).comp (D.x i))
    fun _ _ ↦ Commute.all _ _

/-- The product of the determinants of the values of `r`-tuples of sections for the covectors `l`
and `l'`, in terms of the Gram matrix of a frame. -/
def theta (l l' : Fin (D.r * D.e) → Fin D.r → k) (G : Matrix (Fin D.a) (Fin D.a) (R ⊗[k] C.A₀)) :
    R :=
  (Matrix.of fun p p' : Fin D.r × Fin D.a ↦
    ∑ i, algebraMap k R (l i p.1 * l' i p'.1) * D.eval i (G p.2 p'.2)).det

/-- A frame of the sections in blocks, for a family without first cohomology one twist below and
with an invertible determinant for the covectors `l`. -/
structure IsThetaFrame (l : Fin (D.r * D.e) → Fin D.r → k) (T : TwoChartTorsor H C R)
    (v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) : Prop where
  surjective_cech : Function.Surjective (T.cech D.c (D.m - 1))
  isFrame : T.IsFrame D.c D.m v
  fst_eq_zero : ∀ j i, D.block i ≠ D.frameBlock j → ((v j).1 : Fin D.n → T.P₀) i = 0
  snd_eq_zero : ∀ j i, D.block i ≠ D.frameBlock j → ((v j).2 : Fin D.n → T.P₁) i = 0
  isUnit_theta : ∀ G₀ G₁, T.IsGram D.σ v G₀ G₁ → IsUnit (D.theta l l G₀)

/-- Every family with a frame as in `IsThetaFrame` comes from `U` and `v` by exactly one map of the
parameters. -/
structure IsUniversal (l : Fin (D.r * D.e) → Fin D.r → k) (U : TwoChartTorsor H C R)
    (v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c) : Prop where
  isThetaFrame : D.IsThetaFrame l U v
  existsUnique : ∀ (S : Type u) [CommRing S] [Algebra k S] (T : TwoChartTorsor H C S)
    (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c), D.IsThetaFrame l T w →
      ∃! ψ : R →ₐ[k] S, ∃ h : TwoChartTorsor.Hom ψ U T, ∀ j, h.mapPair (v j) = w j

end Setting

/-- The coefficients `g` are those of the group scheme of invertible matrices in blocks. -/
structure IsBlockLinear (k : Type u) {L : Type u} [Field k] [CommRing L] [HopfAlgebra k L] {a : ℕ}
    (block : Fin a → ℕ) (g : Fin a → Fin a → L) : Prop where
  isComatrix : FDComod.IsComatrix (k := k) g
  eq_zero_of_block_ne : ∀ i j, block i ≠ block j → g i j = 0
  existsUnique : ∀ (S : Type u) [CommRing S] [Algebra k S] (M : Matrix (Fin a) (Fin a) S),
    IsUnit M → (∀ i j, block i ≠ block j → M i j = 0) → ∃! ψ : L →ₐ[k] S, ∀ i j, ψ (g i j) = M i j

/-- The coaction `P` changes the frame `v` by the matrix `g`: the frame `w` goes to `w g`. -/
def Setting.IsFrameAction {k H L : Type u} [Field k] {C : TwoChartCurve k} [CommRing H]
    [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L] (D : Setting C H) {B : Type u} [CommRing B]
    [Algebra k B] (U : TwoChartTorsor H C B) (v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c)
    (g : Fin D.a → Fin D.a → L) {P : RightComodule k L B} (hP : P.IsAlgebraCoaction) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra k S] (ψ : B →ₐ[k] S) (γ : L →ₐ[k] S)
    (T : TwoChartTorsor H C S) (h : TwoChartTorsor.Hom ψ U T),
    ∃ h' : TwoChartTorsor.Hom ((Algebra.TensorProduct.lift ψ γ fun _ _ ↦ Commute.all _ _).comp
      hP.algHom) U T, ∀ j, h'.mapPair (v j) = ∑ i, T.baseSMul D.c (γ (g i j)) (h.mapPair (v i))

end BundleQuotient
