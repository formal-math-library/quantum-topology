/-
Maps of quotients of functors with values in complexes.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.QuotientCoefficients
import Canon.Lemmas.FurtherProofs.BlobAction.RegionAction

/-!
# Maps of quotients of functors with values in complexes

## Main definitions

* `FurtherProofs.BlobAction.CoefficientsHom.mapQuotient`: the induced map of quotients.
* `FurtherProofs.BlobAction.Coefficients.Action.quotient`: the induced action on a quotient.
-/

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction

variable {k : Type u} [CommRing k] {P P' : Type v} [Preorder P] [Preorder P']
  {F : Coefficients.{u, v, w} k P} {F' : Coefficients.{u, v, w} k P'}
  {R : ∀ p n, Submodule k (F.X n p)} {R' : ∀ p n, Submodule k (F'.X n p)}
  {hres : ∀ n (p q : P) (h : p ≤ q), ∀ x ∈ R p n, F.res n h x ∈ R q n}
  {hd : ∀ p n, ∀ x ∈ R p (n + 1), F.d n p x ∈ R p n}
  {hres' : ∀ n (p q : P') (h : p ≤ q), ∀ x ∈ R' p n, F'.res n h x ∈ R' q n}
  {hd' : ∀ p n, ∀ x ∈ R' p (n + 1), F'.d n p x ∈ R' p n}

/-- The map of quotients. -/
def CoefficientsHom.mapQuotient {f : P →o P'} (φ : CoefficientsHom F F' f)
    (h : ∀ n p, ∀ x ∈ R p n, φ.app n p x ∈ R' (f p) n) :
    CoefficientsHom (F.quotient R hres hd) (F'.quotient R' hres' hd') f where
  app n p := (R p n).mapQ (R' (f p) n) (φ.app n p) (h n p)
  res_app n p q hpq x := by
    obtain ⟨x, rfl⟩ := (R p n).mkQ_surjective x
    exact congrArg (R' (f q) n).mkQ (φ.res_app n hpq x)
  d_app n p x := by
    obtain ⟨x, rfl⟩ := (R p (n + 1)).mkQ_surjective x
    exact congrArg (R' (f p) n).mkQ (φ.d_app n p x)

/-- The action on a quotient. -/
def Coefficients.Action.quotient {Γ : Type*} [Group Γ] {move : Γ →* (P ≃o P)} (A : F.Action move)
    (hA : ∀ n {g : Γ} {a b : P} (h : move g a ≤ b), ∀ x ∈ R a n, A.push n h x ∈ R b n) :
    (F.quotient R hres hd).Action move where
  push n _ a b h := (R a n).mapQ (R b n) (A.push n h) (hA n h)
  push_one n a b h h' x := by
    obtain ⟨x, rfl⟩ := (R a n).mkQ_surjective x
    exact congrArg (R b n).mkQ (A.push_one n h h' x)
  push_push n g g' a b c h h' h'' x := by
    obtain ⟨x, rfl⟩ := (R a n).mkQ_surjective x
    exact congrArg (R c n).mkQ (A.push_push n h h' h'' x)
  d_push n g a b h x := by
    obtain ⟨x, rfl⟩ := (R a (n + 1)).mkQ_surjective x
    exact congrArg (R b n).mkQ (A.d_push n h x)

end FurtherProofs.BlobAction

end
