/-
Quotients of functors with values in complexes.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.PointwiseEquivalence
import Canon.Lemmas.FurtherProofs.BlobAction.Quotients

/-!
# Quotients of functors with values in complexes

## Main definitions

* `FurtherProofs.BlobAction.Coefficients.quotient`: the quotient by a functor of subcomplexes.
* `FurtherProofs.BlobAction.Coefficients.toQuotient`: the quotient map.

## Main results

* `FurtherProofs.BlobAction.Coefficients.isRetractionAt_toQuotient`: the quotient by a contracted
  subcomplex is a deformation retract.
-/

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction.Coefficients

variable {k : Type u} [CommRing k] {P : Type v} [Preorder P]

variable (F : Coefficients.{u, v, w} k P) (R : ∀ p n, Submodule k (F.X n p))
  (hres : ∀ n (p q : P) (h : p ≤ q), ∀ x ∈ R p n, F.res n h x ∈ R q n)
  (hd : ∀ p n, ∀ x ∈ R p (n + 1), F.d n p x ∈ R p n)

/-- The quotient of a functor by subcomplexes. -/
def quotient : Coefficients.{u, v, w} k P where
  X n p := ModuleCat.of k (F.X n p ⧸ R p n)
  res n _ _ h := (R _ n).mapQ (R _ n) (F.res n h) (hres n _ _ h)
  d n p := (R p (n + 1)).mapQ (R p n) (F.d n p) (hd p n)
  res_self n p h x := by
    obtain ⟨x, rfl⟩ := (R p n).mkQ_surjective x
    exact congrArg (R p n).mkQ (F.res_self n h x)
  res_res n p q r h h' x := by
    obtain ⟨x, rfl⟩ := (R p n).mkQ_surjective x
    exact congrArg (R r n).mkQ (F.res_res n h h' x)
  d_res n p q h x := by
    obtain ⟨x, rfl⟩ := (R p (n + 1)).mkQ_surjective x
    exact congrArg (R q n).mkQ (F.d_res n h x)
  d_d n p x := by
    obtain ⟨x, rfl⟩ := (R p (n + 2)).mkQ_surjective x
    exact (congrArg (R p n).mkQ (F.d_d n p x)).trans (map_zero _)

/-- The quotient map. -/
def toQuotient : CoefficientsHom F (F.quotient R hres hd) OrderHom.id where
  app n p := (R p n).mkQ
  res_app _ _ _ _ _ := rfl
  d_app _ _ _ := rfl

variable {F R hres hd} in
/-- The quotient by a contracted subcomplex is a deformation retract. -/
theorem isRetractionAt_toQuotient {p : P} {h : ∀ n, F.X n p →ₗ[k] F.X (n + 1) p}
    (hp : ContractsAlong (M := fun n => F.X n p) (fun n => F.d n p) h (R p)) :
    (F.toQuotient R hres hd).IsRetractionAt p := by
  obtain ⟨i, h1, h2, h3⟩ := hp.exists_section (F.d_d · p) (hd p)
  exact ⟨i, h, h1, h2, fun x => (h3 0 x).symm, fun n x => (h3 (n + 1) x).symm⟩

end FurtherProofs.BlobAction.Coefficients
