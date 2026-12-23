import Canon.Lemmas.Links2.DouglasReutter.BasisIndependence
import Canon.Lemmas.Links2.Proofs.DouglasReutter.RelativeSum

/-!
# The state sum with boundary is linear in the vectors at the boundary

The state sum with boundary of Douglas and Reutter has a vector of the positive and one of the
negative associator space at every boundary tetrahedron.  When only one 4-simplex lies on the
tetrahedron, the value is linear in one of them and does not depend on the other.

## Main results

* `Published2.Links.LocalStateSum.exists_linearMap_relativeStateSum`: this linearity.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex CraneYetter
open DouglasReutter DouglasReutter.Locality
open Published2.DouglasReutter (OrdSimplex faceAt orderSign Representatives IsBoundaryPair
  relativeStateSum restrict glue glue_of_mem glue_of_notMem)
open Function (update)
open scoped Classical

universe w' w v u u₁

namespace Published2.Links.LocalStateSum

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type u₁} [LinearOrder V] {K L : PreAbstractSimplicialComplex V} (hL : L ≤ K)
  (oK : K.realization.Orientation 4)

/-- A tetrahedron of a subcomplex as a tetrahedron of the complex. -/
def inclusion (κ : L.OrdTetrahedron) : K.OrdTetrahedron :=
  ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hL κ.2.2.2.2⟩

/-- One of two vectors of the associator spaces at a tetrahedron. -/
def pick {Γ : State M K} {κ : K.OrdTetrahedron} (v : Γ.AssocSpace true κ)
    (w : Γ.AssocSpace false κ) : ∀ s, Γ.AssocSpace s κ
  | true => v
  | false => w

/-- Changing the vector at a tetrahedron of the subcomplex. -/
theorem glue_update_inclusion {Γ : State M K} {s : Bool} (x : ∀ κ, (restrict Γ hL).AssocSpace s κ)
    (e : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Γ.AssocSpace s κ.1) (κ₀ : L.OrdTetrahedron) (v : Γ.AssocSpace s (inclusion hL κ₀)) :
    glue hL (update x κ₀ v) e = update (glue hL x e) (inclusion hL κ₀) v := by
  funext κ
  by_cases hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces
  · rw [glue_of_mem _ _ hκ]
    by_cases h0 : (⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hκ⟩ : L.OrdTetrahedron) = κ₀
    · subst h0
      exact (Function.update_self ..).trans (Function.update_self (inclusion hL _) ..).symm
    · have hne : κ ≠ inclusion hL κ₀ := by
        rintro rfl
        exact h0 rfl
      exact (dif_neg h0).trans ((dif_neg hne).trans (glue_of_mem x e hκ)).symm
  · have hne : κ ≠ inclusion hL κ₀ := by
      rintro rfl
      exact hκ κ₀.2.2.2.2
    exact (glue_of_notMem _ e hκ).trans ((dif_neg hne).trans (glue_of_notMem x e hκ)).symm

/-- The tetrahedron `κ` is a face of the 4-simplex `ξ`, on which the orientation of `ξ` induces that
of the vertex order (`s` true) or the opposite one (`s` false). -/
def HasRole (κ : K.OrdTetrahedron) (ξ : K.OrdFourSimplex) (s : Bool) : Prop :=
  ∃ i, faceAt ξ i = κ ∧ (-1) ^ (i : ℕ) * orderSign oK ξ = if s then 1 else -1

/-- The weight of a 4-simplex is linear in the vector at a face whose role is `s`. -/
theorem exists_linearMap_weight {κ : K.OrdTetrahedron} {ξ : K.OrdFourSimplex} {s : Bool}
    (hs : HasRole oK κ ξ s) (Γ : State M K) (x : ∀ κ, Γ.AssocSpace true κ)
    (y : ∀ κ, Γ.AssocSpace false κ) :
    ∃ A : Γ.AssocSpace s κ →ₗ[k] k, ∀ v w,
      Published2.DouglasReutter.weight h S oK Γ (update x κ v) (update y κ w) (.fourSimplex ξ) =
        A (pick v w s) := by
  obtain ⟨i, rfl, hi⟩ := hs
  cases s with
  | true =>
    exact Published2.DouglasReutter.exists_linearMap_weight_of_isBasisFace h S oK Γ x y
      (Published2.DouglasReutter.isBasisFace_faceAt oK ξ i hi)
  | false =>
    exact Published2.DouglasReutter.exists_linearMap_weight_of_isDualFace h S oK Γ x y
      (Published2.DouglasReutter.isDualFace_faceAt oK ξ i hi)

variable {ρ : Palette M} {R : Choice ρ V} {ω : Representatives M V}

/-- **The state sum with boundary is linear in the vector at a boundary tetrahedron** that lies on
exactly one 4-simplex. -/
theorem exists_linearMap_relativeStateSum (hK : IsBoundaryPair K L) (hω : IsChoiceOf R ω)
    {Γ₀ : State M L} (x : ∀ κ, Γ₀.AssocSpace true κ) (y : ∀ κ, Γ₀.AssocSpace false κ)
    (κ₀ : L.OrdTetrahedron) {ξ : K.OrdFourSimplex}
    (hξ : (OrdSimplex.fourSimplex ξ).support ∉ L.faces)
    (hone : ∀ ν, IsFaceOf (inclusion hK.le κ₀) ν → ν = ξ) {s : Bool}
    (hs : HasRole oK (inclusion hK.le κ₀) ξ s) :
    ∃ A : Γ₀.AssocSpace s κ₀ →ₗ[k] k, ∀ v w,
      relativeStateSum h S ω oK hK Γ₀ (update x κ₀ v) (update y κ₀ w) = A (pick v w s) := by
  have := hK.finite.to_subtype
  have : Finite K.OrdTetrahedron :=
    .of_injective (OrdSimplex.tetrahedron (K := K)) fun _ _ => by simp
  have := finite_contains (K := K) hω
  have : Finite {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀} :=
    .of_injective (fun Γ => (⟨Γ.1, Γ.2.1⟩ : {Γ : State M K // ω.Contains Γ})) fun _ _ he =>
      Subtype.ext (Subtype.mk.inj he)
  have := Fintype.ofFinite {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀}
  have := fun Γ : {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀} => Fintype.ofFinite
    (∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Fin (Module.finrank k (Γ.1.AssocSpace true κ.1)))
  have := Fintype.ofFinite {t : OrdSimplex K // t.support ∉ L.faces}
  have key (Γ : {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀})
      (e : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
        Γ.1.AssocSpace true κ.1)
      (e' : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
        Γ.1.AssocSpace false κ.1) : ∃ A : Γ₀.AssocSpace s κ₀ →ₗ[k] k, ∀ v w,
      ∏ᶠ t : {t : OrdSimplex K // t.support ∉ L.faces},
        Published2.DouglasReutter.weight h S oK Γ.1
          (glue hK.le (Γ.2.2.symm ▸ update x κ₀ v) e)
          (glue hK.le (Γ.2.2.symm ▸ update y κ₀ w) e') t.1 = A (pick v w s) := by
    obtain ⟨Γ, hΓ, rfl⟩ := Γ
    obtain ⟨A, hA⟩ := exists_linearMap_weight h S oK hs Γ (glue hK.le x e) (glue hK.le y e')
    let t₀ : {t : OrdSimplex K // t.support ∉ L.faces} := ⟨_, hξ⟩
    have hprod (v w) : ∏ᶠ t : {t : OrdSimplex K // t.support ∉ L.faces},
        Published2.DouglasReutter.weight h S oK Γ (update (glue hK.le x e) (inclusion hK.le κ₀) v)
          (update (glue hK.le y e') (inclusion hK.le κ₀) w) t.1 =
        ((∏ t ∈ Finset.univ.erase t₀, Published2.DouglasReutter.weight h S oK Γ
          (glue hK.le x e) (glue hK.le y e') t.1) • A) (pick v w s) := by
      rw [finprod_eq_prod_of_fintype, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
        hA, mul_comm]
      refine congrArg (· * A (pick v w s)) (Finset.prod_congr rfl fun t ht => ?_)
      refine Published2.DouglasReutter.weight_update_of_not_isFaceOf h S oK Γ _ _
        (fun μ hμ hf => (Finset.mem_erase.1 ht).1 (Subtype.ext ?_)) v w
      rw [hμ, hone μ hf]
    exact ⟨_, fun v w => (congrArg₂ (fun X Y => ∏ᶠ t : {t : OrdSimplex K // t.support ∉ L.faces},
      Published2.DouglasReutter.weight h S oK Γ X Y t.1) (glue_update_inclusion hK.le x e κ₀ v)
        (glue_update_inclusion hK.le y e' κ₀ w)).trans (hprod v w)⟩
  choose A hA using key
  refine ⟨∑ Γ : {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀},
    ∑ c : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Fin (Module.finrank k (Γ.1.AssocSpace true κ.1)),
      A Γ (fun κ => Published2.DouglasReutter.posBasis h Γ.1 κ.1 (c κ))
        fun κ => Published2.DouglasReutter.dualVector h S Γ.1 κ.1 (c κ), fun v w => ?_⟩
  simp only [relativeStateSum, hA, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

end Published2.Links.LocalStateSum
