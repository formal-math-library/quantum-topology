/-
Tensor products of lists of factors.
-/
import Batteries.Data.List.Perm
import Canon.Lemmas.FoamCategories.Comparison.FactorMap
import Canon.Lemmas.FoamCategories.Comparison.TotalPermutation

/-!
# Lists of factors

* `FoamCat.ColouredKR.listFamily`: the family of a list of factors.
* `FoamCat.ColouredKR.SameTotal`: two families of factors with the same homology.
* `FoamCat.ColouredKR.sameTotal_and_symm`: a homogeneous isomorphism keeps it both ways.
* `FoamCat.ColouredKR.sameTotal_perm`: a permutation of a list keeps the homology.
* `FoamCat.ColouredKR.sameTotal_map`: so does an isomorphism of the rings of coefficients.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ τ υ : Type} [CommRing k] {wt : σ → ℤ} {wt' : τ → ℤ} {wt'' : υ → ℤ} {γ : ℤ}

/-- The family of a list of factors. -/
abbrev listFamily (L : List (Factor k σ)) : Fin L.length → Factor k σ :=
  fun i => L[(i : ℕ)]

/-- If the first family is the complex of a potential zero, so is the second, and they have the
same homology. -/
def SameTotal {m m' : ℕ} (wt : σ → ℤ) (wt' : τ → ℤ) (γ : ℤ) (F : Fin m → Factor k σ)
    (F' : Fin m' → Factor k τ) : Prop :=
  IsTotalComplex F wt γ → IsTotalComplex F' wt' γ ∧
    ∀ ε i j, Nonempty (totalHomology F wt ε i j ≃ₗ[k] totalHomology F' wt' ε i j)

variable {m m' m'' : ℕ} {F : Fin m → Factor k σ} {F' : Fin m' → Factor k τ}
  {F'' : Fin m'' → Factor k υ}

/-- A family is the same as itself. -/
theorem SameTotal.refl : SameTotal wt wt γ F F :=
  fun h => ⟨h, fun _ _ _ => ⟨LinearEquiv.refl k _⟩⟩

/-- Sameness is transitive. -/
theorem SameTotal.trans (h₁ : SameTotal wt wt' γ F F') (h₂ : SameTotal wt' wt'' γ F' F'') :
    SameTotal wt wt'' γ F F'' := fun h =>
  ⟨(h₂ (h₁ h).1).1, fun ε i j =>
    ⟨((h₁ h).2 ε i j).some.trans ((h₂ (h₁ h).1).2 ε i j).some⟩⟩

/-- Families that agree up to the name of their index are the same. -/
theorem sameTotal_congr {F' : Fin m' → Factor k σ} (e : m = m')
    (h : ∀ i, F' (Fin.cast e i) = F i) : SameTotal wt wt γ F F' := by
  subst e
  obtain rfl : F' = F := funext h
  exact SameTotal.refl

/-- Equal lists give the same family. -/
theorem sameTotal_of_eq {L L' : List (Factor k σ)} (h : L = L') :
    SameTotal wt wt γ (listFamily L) (listFamily L') := by
  subst h
  exact SameTotal.refl

/-- **An isomorphism of tensor products that is homogeneous and commutes with both differentials
keeps the homology in both directions.** -/
theorem sameTotal_and_symm (π : Total F →ₗ[k] Total F')
    (hd : ∀ x, π (totalD F x) = totalD F' (π x))
    (hδ : ∀ x, π (totalDelta F x) = totalDelta F' (π x))
    (hpiece : ∀ ε i j, ∀ x ∈ totalPiece F wt ε i j, π x ∈ totalPiece F' wt' ε i j)
    (hπ : Function.Bijective π) : SameTotal wt wt' γ F F' ∧ SameTotal wt' wt γ F' F := by
  classical
  refine ⟨fun h => transfer_totalHomology_bijective h π hd hδ hpiece hπ, fun h' => ?_⟩
  have hback : ∀ ε i j x, π x ∈ totalPiece F' wt' ε i j → x ∈ totalPiece F wt ε i j :=
    fun ε i j x hx => by
    have e := gradedProjection_map (T := π) (f := id) (γ := 0) Function.injective_id
      (fun a j' y hy => by
        rw [add_zero, id, ← Prod.mk.eta (p := a), ← totalPiece_eq]
        exact hpiece a.1 a.2 j' y (by rwa [totalPiece_eq])) (ε, i) j x
    rw [totalPiece_eq] at hx ⊢
    rw [add_zero, id, gradedProjection_of_mem hx, if_pos ⟨rfl, rfl⟩] at e
    rw [hπ.injective e]
    exact gradedProjection_mem _ _ _
  have h : IsTotalComplex F wt γ :=
    ⟨fun x => hπ.injective (by rw [hd, hd, h'.sq, map_zero]),
      fun x hx => hπ.injective (by
        rw [hd, hδ, h'.cycle _ (by rw [← hd, hx, map_zero]), map_zero]),
      fun ε i j x hx => hback _ _ _ _ (by
        rw [hd]
        exact h'.piece ε i j _ (hpiece _ _ _ _ hx))⟩
  exact ⟨h, fun ε i j =>
    ⟨((transfer_totalHomology_bijective h π hd hδ hpiece hπ).2 ε i j).some.symm⟩⟩

/-- **A permutation of the factors keeps the homology.** -/
theorem sameTotal_perm {L L' : List (Factor k σ)} (h : L.Perm L')
    (hM : ∀ F ∈ L, ∃ w, F.IsMorphic wt γ w) :
    SameTotal wt wt γ (listFamily L) (listFamily L') := by
  classical
  intro hT
  choose w hw using fun i : Fin L.length => hM _ (List.getElem_mem i.isLt)
  exact transfer_permutation (Equiv.ofBijective h.idxBij ⟨h.idxBij_injective, h.idxBij_surjective⟩)
    hT (fun i => h.getElem_idxBij_eq_getElem i) hw

/-- **An isomorphism of the coefficients keeps the homology.** -/
theorem sameTotal_map (L : List (Factor k σ)) (ψ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hψ : Function.Bijective ψ)
    (hdeg : ∀ p j, IsWeightedHomogeneous wt p j → IsWeightedHomogeneous wt' (ψ p) j) :
    SameTotal wt wt' γ (listFamily L) (listFamily (L.map (Factor.map · ψ.toRingHom))) := by
  refine SameTotal.trans (F' := fun i : Fin L.length => (L[(i : ℕ)]).map ψ.toRingHom) ?_
    (sameTotal_congr (by simp) fun i => List.getElem_map _)
  intro hT
  let T := totalMap (listFamily L) ψ.toRingHom
  refine transfer_totalHomology_bijective hT
    { toFun := T
      map_add' := map_add T
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← algebraMap_smul (MvPolynomial σ k) r x, map_smulₛₗ,
          ← algebraMap_smul (MvPolynomial τ k) r (T _)]
        exact congrArg (· • _) (ψ.commutes r) }
    (fun x => (totalMap_totalD _ _ x).1) (fun x => (totalMap_totalD _ _ x).2)
    (fun ε i j x hx => totalMap_mem_totalPiece _ _ hdeg hx) ⟨?_, ?_⟩
  · exact Finsupp.mapRange_injective _ (map_zero ψ.toRingHom) hψ.1
  · exact Finsupp.mapRange_surjective _ (map_zero ψ.toRingHom) hψ.2

end FoamCat.ColouredKR
