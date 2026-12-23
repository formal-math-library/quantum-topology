/-
The rank of Khovanov's pairing of foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovGluing
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovSpace
import Canon.Lemmas.LinkPoly.FoamEvaluation.PairingTransfer

/-!
# The rank of the pairing of foams

The pairing of foams into and out of a web is the constant term of a sum over the colourings of the
web.  So dual families with as many members as there are colourings expand it.

## Main results

* `KhovanovFoam.pairing_eq_sum_of_dual`: this expansion.
* `KhovanovFoam.Space.equiv`, `KhovanovFoam.Space.equiv_mk_eq`: the group `F(Γ)` as another
  universal construction, and where the isomorphism sends a class.
-/

namespace KhovanovFoam

open Matrix MvPolynomial

variable {Γ : Web}

/-- The value of a foam into a web stacked with one out of it is the constant term of a sum over the
colourings of the web. -/
theorem Foam.exists_constantCoeff_eq_value (U : Foam Web.empty Γ) (V : Foam Γ Web.empty) :
    ∃ p : MvPolynomial (Fin 3) ℤ, algebraMap _ (FractionRing (MvPolynomial (Fin 3) ℤ)) p =
      U.lowerVector ⬝ᵥ V.upperVector ∧
        constantCoeff p = value (U.stack V).vertex (U.stack V).dots := by
  have hc := (U.stack V).not_isBoundary
  obtain ⟨p, hp, hv⟩ := KhovanovFoam.exists_constantCoeff_eq_value (U.stack V).isComplex hc
    (U.stack V).dots
  exact ⟨p, hp.trans (U.colourSum_stack V hc), hv⟩

/-- **Dual families expand the pairing of foams** when they have as many members as the web has
colourings. -/
theorem pairing_eq_sum_of_dual {J : Type*} [Fintype J] [DecidableEq J]
    (hJ : Nat.card {γ // Γ.IsColouring γ} ≤ Fintype.card J) (x : J → Foam Web.empty Γ →₀ ℤ)
    (y : J → Foam Γ Web.empty →₀ ℤ)
    (hxy : ∀ j j', pairing Γ (x j) (y j') = if j = j' then 1 else 0) (u : Foam Web.empty Γ →₀ ℤ)
    (v : Foam Γ Web.empty →₀ ℤ) :
    pairing Γ u v = ∑ j, pairing Γ u (y j) * pairing Γ (x j) v := by
  choose p hp hv using fun (U : Foam Web.empty Γ) (V : Foam Γ Web.empty) =>
    U.exists_constantCoeff_eq_value V
  let B : (Foam Web.empty Γ →₀ ℤ) →ₗ[ℤ] (Foam Γ Web.empty →₀ ℤ) →ₗ[ℤ] MvPolynomial (Fin 3) ℤ :=
    Finsupp.linearCombination ℤ fun U => Finsupp.linearCombination ℤ (p U)
  have hB : ∀ u v, constantCoeff (B u v) = pairing Γ u v := fun u v => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' h h' => simp [h, h']
    | single U a =>
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' h h' => simp [h, h']
      | single V b => simp [B, pairing, hv]
  have hB' : ∀ u v, algebraMap _ (FractionRing (MvPolynomial (Fin 3) ℤ)) (B u v) =
      Finsupp.linearCombination ℤ Foam.lowerVector u ⬝ᵥ
        Finsupp.linearCombination ℤ Foam.upperVector v := fun u v => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' h h' => simp [h, h', add_dotProduct]
    | single U a =>
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' h h' => simp [h, h', dotProduct_add]
      | single V b =>
        simp only [B, Finsupp.linearCombination_single, LinearMap.smul_apply, map_zsmul, hp,
          smul_dotProduct, dotProduct_smul]
        exact smul_comm a b _
  have h := LinkPoly.UniversalConstruction.pairing_eq_sum_of_dual
    (by rwa [← Nat.card_eq_fintype_card]) (algebraMap _ _) (IsFractionRing.injective _ _)
    constantCoeff (fun u v => B u v) _ _ hB' x y (fun j j' => (hB _ _).trans (hxy j j')) u v
  simpa only [hB] using h

variable {S T J : Type*} [AddCommGroup S] [AddCommGroup T] [Fintype J] [DecidableEq J]

/-- **The group `F(Γ)` as another universal construction.**  Let the maps `f` and `g` send the
cobordisms of a universal construction to combinations of foams and keep the pairings.  If its
pairing has dual families with as many members as the web has colourings, then its quotient is the
group `F(Γ)`. -/
noncomputable def Space.equiv (B : S →ₗ[ℤ] T →ₗ[ℤ] ℤ) (f : S →ₗ[ℤ] Foam Web.empty Γ →₀ ℤ)
    (g : T →ₗ[ℤ] Foam Γ Web.empty →₀ ℤ) (h : ∀ u v, pairing Γ (f u) (g v) = B u v)
    (hJ : Nat.card {γ // Γ.IsColouring γ} ≤ Fintype.card J) (x : J → S) (y : J → T)
    (hxy : ∀ j j', B (x j) (y j') = if j = j' then 1 else 0) :
    (S ⧸ LinearMap.ker B) ≃ₗ[ℤ] Space Γ :=
  have hxy' : ∀ j j', pairing Γ (f (x j)) (g (y j')) = if j = j' then 1 else 0 := fun j j' =>
    (h _ _).trans (hxy j j')
  LinkPoly.UniversalConstruction.descendEquiv B (pairing Γ) f g h
    (fun u' => ⟨∑ j, pairing Γ u' (g (y j)) • x j, fun v' => by
      rw [pairing_eq_sum_of_dual hJ _ _ hxy', map_sum, map_sum, LinearMap.sum_apply]
      simp⟩)
    fun v' => ⟨∑ j, pairing Γ (f (x j)) v' • y j, fun u => by
      rw [pairing_eq_sum_of_dual hJ _ _ hxy', map_sum, map_sum]
      simp [mul_comm]⟩

@[simp]
theorem Space.equiv_mk (B : S →ₗ[ℤ] T →ₗ[ℤ] ℤ) (f : S →ₗ[ℤ] Foam Web.empty Γ →₀ ℤ)
    (g : T →ₗ[ℤ] Foam Γ Web.empty →₀ ℤ) (h : ∀ u v, pairing Γ (f u) (g v) = B u v)
    (hJ : Nat.card {γ // Γ.IsColouring γ} ≤ Fintype.card J) (x : J → S) (y : J → T)
    (hxy : ∀ j j', B (x j) (y j') = if j = j' then 1 else 0) (u : S) :
    Space.equiv B f g h hJ x y hxy (Submodule.Quotient.mk u) = Submodule.Quotient.mk (f u) :=
  rfl

/-- The isomorphism sends a class to that of any combination of foams with the same pairings. -/
theorem Space.equiv_mk_eq (B : S →ₗ[ℤ] T →ₗ[ℤ] ℤ) (f : S →ₗ[ℤ] Foam Web.empty Γ →₀ ℤ)
    (g : T →ₗ[ℤ] Foam Γ Web.empty →₀ ℤ) (h : ∀ u v, pairing Γ (f u) (g v) = B u v)
    (hJ : Nat.card {γ // Γ.IsColouring γ} ≤ Fintype.card J) (x : J → S) (y : J → T)
    (hxy : ∀ j j', B (x j) (y j') = if j = j' then 1 else 0) {u : S} {u' : Foam Web.empty Γ →₀ ℤ}
    (hu : ∀ v, pairing Γ u' (g v) = B u v) :
    Space.equiv B f g h hJ x y hxy (Submodule.Quotient.mk u) = Submodule.Quotient.mk u' := by
  have hxy' : ∀ j j', pairing Γ (f (x j)) (g (y j')) = if j = j' then 1 else 0 := fun j j' =>
    (h _ _).trans (hxy j j')
  rw [Space.equiv_mk, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
  refine LinearMap.ext fun v => ?_
  rw [pairing_eq_sum_of_dual hJ _ _ hxy', pairing_eq_sum_of_dual hJ _ _ hxy' u']
  simp only [h, hu]

end KhovanovFoam
