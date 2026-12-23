import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.ExtendsFixing

/-!
# Extension of marked sections along deformations

A deformation of a simplicial set onto a simplicial subset, whose components are marked and whose
start keeps the marked edges, lets marked sections extend from the simplicial subset: the value at
a simplex is transported from that at its start.

## Main results

* `LanglandsSpectral.ExtendsFixing.of_deformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair

namespace LanglandsSpectral

variable {X S C : SSet.{u}} {p : X ⟶ S} {v : C ⟶ S} {M : Set (C _⦋1⦌)} {P₀ : C.Subcomplex}
  {d : (P₀ : SSet.{u}) ⟶ X}

/-- **Extension along a deformation.** If a homotopy with marked components runs to the identity
from a map into `A` that keeps the marked edges, and keeps `A`, marked sections extend from `A`. -/
theorem ExtendsFixing.of_deformation [Quasicategory S] (hp : IsCoCartesianFibration p)
    (A : C.Subcomplex) (hP₀ : P₀ ≤ A) (H : (Δ[1] : SSet.{u}) ⊗ C ⟶ C)
    (h₁ : atTime 1 C ≫ H = 𝟙 C) (h₀ : Subcomplex.range (atTime 0 C ≫ H) ≤ A)
    (hA : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ A.ι ≫ H) ≤ A)
    (hHM : ∀ c, H.app _ (stdSimplex.objEquiv.symm (𝟙 _), C.σ 0 c) ∈ M)
    (hM : ∀ e ∈ M, (atTime 0 C ≫ H).app _ e ∈ M) :
    ExtendsFixing p v M d A ⊤ := by
  refine ⟨hP₀, le_top, fun T T' f hf _ => ?_⟩
  let N := rim A ⊤ T'
  let h : (Δ[1] : SSet.{u}) ⊗ (C ⊗ T) ⟶ C ⊗ T :=
    lift ((Δ[1] : SSet.{u}) ◁ fst C T ≫ H) (snd _ _ ≫ snd C T)
  let hN : (Δ[1] : SSet.{u}) ⊗ (N : SSet.{u}) ⟶ (N : SSet.{u}) :=
    Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ N.ι ≫ h) (by
      rintro Δ _ ⟨x, rfl⟩
      exact mem_rim.2 ⟨trivial, (mem_rim.1 x.2.2).2.imp id fun hx =>
        hA _ ⟨(x.1, ⟨x.2.1.1, hx⟩), rfl⟩⟩)
  let a : C ⊗ T ⟶ X := Subcomplex.lift (atTime 0 _ ≫ h) (by
    rintro Δ _ ⟨x, rfl⟩
    exact mem_rim.2 ⟨trivial, Or.inr (h₀ _ ⟨x.1, rfl⟩)⟩) ≫ f
  obtain ⟨l, hlp, hlN, hl₀, hlE⟩ := hp.exists_transport_of_mono N.ι a (h ≫ fst C T ≫ v)
    (hN ≫ f) (by rw [Category.assoc, hf.comp]; rfl) (by rw [Category.assoc, hf.comp]; rfl) rfl
    (fun q => by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
      exact hf.edge _ (hHM q.1.1) ⟨q.1.2, rfl⟩)
  have hcomp : ∀ k, IsCoCartesianEdge p
      (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), (C ⊗ T).σ 0 k)) := fun k => by
    have h' := hlE k
    rwa [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h'
  refine ⟨(over T ⊤).ι ≫ atTime 1 _ ≫ l, ⟨?_, fun e he ⟨t, ht⟩ => ?_⟩, fun Δ x hx => ?_⟩
  · rw [Category.assoc, Category.assoc, hlp]
    ext Δ x
    exact congrArg (v.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) x.1.1)
  · refine isCoCartesianEdge_end hp.1 l hcomp (e := e.1) ?_
    rw [hl₀]
    refine hf.edge _ ?_ ⟨t, ht⟩
    exact hM _ he
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hlN Δ)
      ((atTime 1 (N : SSet.{u})).app Δ ⟨x, hx⟩)).trans ?_
    exact congrArg (fun w => f.app Δ w) (Subtype.ext (Prod.ext
      (by exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) x.1) rfl))

end LanglandsSpectral
