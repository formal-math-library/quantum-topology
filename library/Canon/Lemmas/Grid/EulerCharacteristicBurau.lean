/-
The Euler characteristic of the hat grid homology of a link and the Alexander module.
-/
import Canon.Lemmas.Burau.MultiFoxColoured
import Canon.Lemmas.Grid.ColouredEulerChar
import Canon.Lemmas.Grid.EulerCharacteristicLink

/-!
# The Euler characteristic of the hat grid homology of a link and the Alexander module

Let `G` be a grid diagram with `l` components, numbered by `e : G.Component ≃ Fin l`, with one
marked column `start k` on the component numbered `k`.  The graded Euler characteristic of the
hat version of grid homology, multiplied by `t_c - 1` for the component `c` of the last column,
is a principal cofactor of one minus the coloured Burau matrix of the reversed braid word of the
diagram, up to sign and a monomial.  Such a cofactor is `t_q⁻¹ - 1` times an order of the
Alexander module of a group presented by the Artin relators of that word, for the homomorphism
to `ℤˡ` that sends the generator of a strand to the basis vector of the number of its
component.  Two such equations with different components cancel against each other, because the
`t_c⁻¹ - 1` of different components are relatively prime: the graded Euler characteristic, with
all variables inverted, is a unit times the product of the `1 - t_k` times an order of that
Alexander module (`Grid.Diagram.exists_isUnit_mapDomain_neg_gradedEulerChar_eq`).

`Grid.Diagram.unregrade` passes from integral exponents indexed by the numbers of the components
to the rational exponents indexed by the components of the diagram.
-/

namespace Grid

namespace Diagram

open AddMonoidAlgebra Module Burau

variable {m l : ℕ} (G : Diagram (m + 1)) (start : Fin l → Fin (m + 1))
  (e : G.Component ≃ Fin l) (he : ∀ k, e (G.comp (start k)) = k)

/-- The passage from integral exponents indexed by the numbers of the components to rational
exponents indexed by the components of the diagram. -/
def unregrade : (Fin l → ℤ) →+ (G.Component → ℚ) where
  toFun v c := (v (e c) : ℚ)
  map_zero' := by
    funext c
    simp
  map_add' v v' := by
    funext c
    simp

/-- The passage to rational exponents indexed by the components carries the basis vector of a
number to that of its component. -/
theorem unregrade_single (c : G.Component) (r : ℤ) :
    G.unregrade e (Pi.single (e c) r) = Pi.single c (r : ℚ) := by
  funext c'
  change ((Pi.single (e c) r : Fin l → ℤ) (e c') : ℚ) = _
  rw [Pi.single_apply, Pi.single_apply]
  by_cases h : c' = c
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h (e.injective h')), Int.cast_zero]

include he in
/-- Going to the components of the diagram and back to their numbers is the inclusion of the
integral exponents in the rational ones. -/
theorem regrade_unregrade (v : Fin l → ℤ) :
    G.regrade start (G.unregrade e v) = fun i => (v i : ℚ) := by
  funext i
  change ((v (e (G.comp (start i))) : ℤ) : ℚ) = _
  rw [he]

variable (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k]
  {S : EmptyRectB (m + 1) → ℤˣ}

include he in
/-- **The Euler characteristic of the hat version and the Alexander module.**  Let `G` be a grid
diagram with one marked column `start k` on every component, and let a group `Γ` be presented
by the Artin relators of the reversed braid word of `G`, with a homomorphism `ψ` onto `ℤˡ` that
sends the generator of every strand to the basis vector of the number of the component of the
strand.  Suppose that some strand lies on another component than the last column.  Then, for
signs that can serve over `k`, the graded Euler characteristic of the hat version of grid
homology, with all variables inverted, is a unit times the product of the `1 - t_k` times an
order of the Alexander module of `(Γ, ψ)`. -/
theorem exists_isUnit_mapDomain_neg_gradedEulerChar_eq (hS : IsSignFunction k S)
    {Γ : Type*} [Group Γ]
    (E : PresentedGroup (Set.range (Braid.artinRelator G.braidWord.reverse)) ≃* Γ)
    (ψ : Γ →* Multiplicative (Fin l → ℤ)) (hψ : Function.Surjective ψ)
    (hcol : ∀ p : Fin G.braidStrands, ψ (E (PresentedGroup.of p)) =
      Multiplicative.ofAdd (Pi.single (e (G.comp (G.O.symm (G.strandRow p)))) 1))
    (j₁ : Fin G.braidStrands)
    (hj₁ : G.comp (G.O.symm (G.strandRow j₁)) ≠ G.comp (Fin.last m))
    {Δ₀ : AddMonoidAlgebra ℤ (Fin l → ℤ)}
    (hΔ₀ : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin l → ℤ)) (Alexander.MultiModule ψ hψ) Δ₀) :
    ∃ U : AddMonoidAlgebra ℤ (Fin l → ℚ), IsUnit U ∧
      mapDomain (fun v : Fin l → ℚ => -v)
          (mapDomain (G.regrade start)
            (gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
              G.gridHomology k S (Finset.univ.image start) d s)) =
        U * ((∏ k : Fin l, (1 - single (Pi.single k 1 : Fin l → ℚ) (1 : ℤ))) *
          mapDomain (fun (u : Fin l → ℤ) (i : Fin l) => (u i : ℚ)) Δ₀) := by
  classical
  have hgcd := AddMonoidAlgebra.isGCDMonoid_int_pi l
  have hnoeth := AddMonoidAlgebra.isNoetherianRing_int_pi l
  set q : Fin G.braidStrands := ⟨G.rankBefore 0 (G.O (Fin.last m)),
    G.rankBefore_lt (Nat.zero_le _) G.O_last_mem_rowsBefore_zero⟩ with hqdef
  have hq : (q : ℕ) = G.rankBefore 0 (G.O (Fin.last m)) := rfl
  have hrowq : G.strandRow q = G.O (Fin.last m) :=
    G.strandRow_rankBefore G.O_last_mem_rowsBefore_zero
  obtain ⟨K, hK⟩ := G.gradedEulerChar_gridHomology_mul_rowColour_sub_one k hS
    (Finset.univ.image start) (G.exists_mem_image_start start e he) q hq
  -- the homomorphism with the inverted colours
  let ψ' : Γ →* Multiplicative (Fin l → ℤ) :=
    (MulEquiv.inv (Multiplicative (Fin l → ℤ))).toMonoidHom.comp ψ
  have hψ'g : ∀ g, ψ' g = (ψ g)⁻¹ := fun g => rfl
  have hψ' : Function.Surjective ψ' := fun a => by
    obtain ⟨g, hg⟩ := hψ a⁻¹
    exact ⟨g, by rw [hψ'g, hg, inv_inv]⟩
  have hΔ₁ : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin l → ℤ)) (Alexander.MultiModule ψ' hψ')
      (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.neg (Fin l → ℤ)) Δ₀) :=
    (Alexander.isOrder_multiModule_congr ψ hψ ψ' hψ' (MulEquiv.refl Γ)
      (AddEquiv.neg (Fin l → ℤ)) (fun g => rfl) Δ₀).2 hΔ₀
  have hcol' : ∀ p : Fin G.braidStrands, ψ' (E (PresentedGroup.of p)) =
      Multiplicative.ofAdd (-Pi.single (e (G.comp (G.O.symm (G.strandRow p)))) 1) := fun p => by
    rw [hψ'g, hcol]
    rfl
  -- the cofactor of the coloured Burau matrix
  have hrel : IsRelPrime
      ((monomialUnit (ψ' (E (PresentedGroup.of q))) : AddMonoidAlgebra ℤ (Fin l → ℤ)) - 1)
      ((monomialUnit (ψ' (E (PresentedGroup.of j₁))) : AddMonoidAlgebra ℤ (Fin l → ℤ)) - 1) := by
    rw [hcol', hcol', monomialUnit_val, monomialUnit_val, toAdd_ofAdd, toAdd_ofAdd]
    refine AddMonoidAlgebra.isRelPrime_single_neg_sub_one fun h => hj₁ ?_
    rw [← e.injective h, hrowq, Equiv.symm_apply_apply]
  obtain ⟨w, hw⟩ := associated_adjugate_one_sub_colBurau G.braidWord.reverse E ψ' hψ' hΔ₁ q j₁ hrel
  -- the passage to the ring of the Euler characteristic
  set F : AddMonoidAlgebra ℤ (Fin l → ℤ) →+* AddMonoidAlgebra ℤ (G.Component → ℚ) :=
    mapDomainRingHom ℤ (G.unregrade e) with hF
  have hFc : ∀ p : Fin G.braidStrands,
      Units.map (F : AddMonoidAlgebra ℤ (Fin l → ℤ) →* AddMonoidAlgebra ℤ (G.Component → ℚ))
        (monomialUnit (ψ' (E (PresentedGroup.of p)))) = G.rowColour (G.strandRow p) := by
    intro p
    apply Units.ext
    rw [Units.coe_map, hcol', monomialUnit_val, toAdd_ofAdd, rowColour_val]
    change mapDomain (G.unregrade e) (single _ _) = _
    rw [mapDomain_single, map_neg, unregrade_single, Int.cast_one]
  have hFadj : F ((1 - colBurau G.braidWord.reverse fun p =>
      monomialUnit (ψ' (E (PresentedGroup.of p)))).adjugate q q) =
      (1 - colBurau G.braidWord.reverse fun a => G.rowColour (G.strandRow a)).adjugate q q := by
    have h1 := RingHom.map_adjugate F (1 - colBurau G.braidWord.reverse fun p =>
      monomialUnit (ψ' (E (PresentedGroup.of p))))
    have h2 : F.mapMatrix (1 - colBurau G.braidWord.reverse fun p =>
        monomialUnit (ψ' (E (PresentedGroup.of p)))) =
        1 - colBurau G.braidWord.reverse fun a => G.rowColour (G.strandRow a) := by
      rw [map_sub, map_one, RingHom.mapMatrix_apply, colBurau_map]
      congr 2
      funext a
      exact hFc a
    rw [h2] at h1
    exact congrFun (congrFun h1 q) q
  -- the Euler characteristic times the unit `F w`
  have hw' : (1 - colBurau G.braidWord.reverse fun a => G.rowColour (G.strandRow a)).adjugate
      q q * F w = ((G.rowColour (G.strandRow q) : AddMonoidAlgebra ℤ (G.Component → ℚ)) - 1) *
        F (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.neg (Fin l → ℤ)) Δ₀) := by
    have h1 := congrArg F hw
    rw [map_mul, map_mul, map_sub, map_one, hFadj] at h1
    rw [h1, ← hFc q]
    rfl
  have hq0 : ((G.rowColour (G.strandRow q) : AddMonoidAlgebra ℤ (G.Component → ℚ)) - 1) ≠ 0 := by
    rw [rowColour_val]
    exact G.single_neg_single_sub_one_ne_zero _
  have h3 : gradedEulerChar k (fun (d : ℤ) (s : G.Component → ℚ) =>
      G.gridHomology k S (Finset.univ.image start) d s) * F w =
      (-1) ^ (m + (Finset.univ.image start)ᶜ.card) * (single K (1 : ℤ) *
        (∏ z ∈ Finset.univ.image start,
          (single (-(Pi.single (G.comp z) (1 : ℚ))) (1 : ℤ) - 1)) *
        F (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.neg (Fin l → ℤ)) Δ₀)) := by
    apply mul_right_cancel₀ hq0
    linear_combination F w * hK + (-1) ^ (m + (Finset.univ.image start)ᶜ.card) *
      (single K (1 : ℤ) * (∏ z ∈ Finset.univ.image start,
        (single (-(Pi.single (G.comp z) (1 : ℚ))) (1 : ℤ) - 1))) * hw'
  -- back to the numbers of the components, with the variables inverted
  set Θ : AddMonoidAlgebra ℤ (G.Component → ℚ) →+* AddMonoidAlgebra ℤ (Fin l → ℚ) :=
    (mapDomainRingHom ℤ (negAddMonoidHom : (Fin l → ℚ) →+ (Fin l → ℚ))).comp
      (mapDomainRingHom ℤ (G.regrade start)) with hΘ
  have hΘsingle : ∀ (a : G.Component → ℚ), Θ (single a (1 : ℤ)) =
      single (-(G.regrade start a)) (1 : ℤ) := by
    intro a
    change mapDomain (fun v : Fin l → ℚ => -v) (mapDomain (G.regrade start) (single a 1)) = _
    rw [mapDomain_single, mapDomain_single]
  have hΘΔ : Θ (F (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.neg (Fin l → ℤ)) Δ₀)) =
      mapDomain (fun (u : Fin l → ℤ) (i : Fin l) => (u i : ℚ)) Δ₀ := by
    have hcomp : (Θ.comp F).comp
        (mapDomainRingHom ℤ (AddEquiv.neg (Fin l → ℤ)).toAddMonoidHom) =
        mapDomainRingHom ℤ ((Int.castAddHom ℚ).compLeft (Fin l)) := by
      rw [hΘ, hF, ← mapDomainRingHom_comp, ← mapDomainRingHom_comp, ← mapDomainRingHom_comp]
      congr 1
      refine AddMonoidHom.ext fun v => funext fun i => ?_
      change -(G.regrade start (G.unregrade e (-v))) i = ((v i : ℤ) : ℚ)
      rw [G.regrade_unregrade start e he]
      simp
    exact DFunLike.congr_fun hcomp Δ₀
  have hΘP : Θ (∏ z ∈ Finset.univ.image start,
      (single (-(Pi.single (G.comp z) (1 : ℚ))) (1 : ℤ) - 1)) =
      (-1) ^ l * ∏ k : Fin l, (1 - single (Pi.single k 1 : Fin l → ℚ) (1 : ℤ)) := by
    rw [map_prod, Finset.prod_image fun a _ b _ h => G.start_injective start e he h]
    have hfac : ∀ i : Fin l, Θ (single (-(Pi.single (G.comp (start i)) (1 : ℚ))) (1 : ℤ) - 1) =
        -(1 - single (Pi.single i 1 : Fin l → ℚ) (1 : ℤ)) := by
      intro i
      rw [map_sub, map_one, hΘsingle, map_neg, neg_neg, G.regrade_single start e he, he, neg_sub]
    rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_neg, Finset.card_univ,
      Fintype.card_fin]
  have h4 := congrArg Θ h3
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, hΘΔ, hΘP, hΘsingle] at h4
  obtain ⟨W, hW⟩ := (w.isUnit.map (Θ.comp F)).exists_right_inv
  have hW' : Θ (F w) * W = 1 := hW
  refine ⟨(-1) ^ (m + (Finset.univ.image start)ᶜ.card) * single (-(G.regrade start K)) (1 : ℤ) *
    (-1) ^ l * W, ?_, ?_⟩
  · exact (((isUnit_one.neg.pow _).mul (isUnit_single_one _)).mul (isUnit_one.neg.pow _)).mul
      (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hW'))
  · change Θ _ = _
    linear_combination W * h4 - Θ (gradedEulerChar k (fun (d : ℤ) (s : G.Component → ℚ) =>
      G.gridHomology k S (Finset.univ.image start) d s)) * hW'

end Diagram

end Grid
