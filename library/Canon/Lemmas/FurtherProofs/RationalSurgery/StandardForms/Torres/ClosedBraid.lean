/-
The symmetry of the Alexander polynomial of a closed braid, with sign and parity.
-/
import Canon.Lemmas.ColoredJones.ClosureParity
import Canon.Lemmas.Perm.CycleSign
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.TorresReduction
import Canon.Lemmas.StandardForms.Torres.Cofactor
import Canon.Lemmas.StandardForms.Torres.Parity

/-!
# The symmetry of the multivariable Alexander polynomial, with sign and parity

A link with at least two components is the closed braid of a word `w` on `N` strands, and a
principal cofactor of one minus the coloured Burau matrix of `w` is `t - 1`, for the variable of
its strand, times an Alexander polynomial.  At inverse colours it changes by the determinant of
the Burau matrix and monomials: the sign is `(-1) ^ (N + |w|)`, that is `(-1) ^ μ`, and the
exponent of a variable has the parity of one plus the linking numbers of its component with the
others (`StandardForms.Torres.mapDomain_neg_eq_of_isClosedBraidFrom`,
`StandardForms.Torres.exists_symmetry_exponents`).
-/

open scoped Manifold
open Metric AddMonoidAlgebra FurtherProofs.RationalSurgery.AddMonoidAlgebra

namespace FurtherProofs.RationalSurgery.StandardForms.Torres

open _root_.StandardForms.Torres
open FurtherProofs.RationalSurgery
open _root_.Burau FurtherProofs.RationalSurgery.Burau

section Monomial

variable {A : Type*} [AddCommGroup A] {ι : Type*}

/-- The monomials, as a homomorphism to the units of the group ring. -/
noncomputable def monomialHom : Multiplicative A →* (AddMonoidAlgebra ℤ A)ˣ :=
  (Units.map (AddMonoidAlgebra.of ℤ A)).comp toUnits.toMonoidHom

/-- A product of monomials. -/
theorem prod_monomialUnit (s : Finset ι) (g : ι → Multiplicative A) :
    ∏ k ∈ s, ((monomialUnit (g k) : (AddMonoidAlgebra ℤ A)ˣ) : AddMonoidAlgebra ℤ A) =
      single (∑ k ∈ s, (g k).toAdd) 1 := by
  simp only [monomialUnit_val]
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]

/-- The inversion of the variables, as a ring homomorphism, sends a monomial to its inverse. -/
theorem map_neg_monomialUnit (g : Multiplicative A) :
    Units.map (mapDomainRingHom ℤ (negAddMonoidHom : A →+ A) :
      AddMonoidAlgebra ℤ A →* AddMonoidAlgebra ℤ A) (monomialUnit g) = (monomialUnit g)⁻¹ := by
  refine Units.ext ?_
  rw [monomialUnit_inv_val]
  exact mapDomain_single

end Monomial

variable {μ N : ℕ} {w : List (Fin (N - 1) × Bool)} {f : Fin μ → Fin N}
  {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) μ}

/-- **The exponent of a component and its parity.**  With the colour `-1` on the strands of the
component `i` and `0` on the others, the products of the colours passed add up to minus the
linking numbers with `i` and the crossings of `i` with itself, and the latter have the parity of
the number of its strands minus one. -/
theorem exists_parity_passProd (hC : Braid.IsClosedBraidFrom w f C) (cmp : Fin N → Fin μ)
    (hcmp : ∀ k, (Braid.strandPerm w).SameCycle (f (cmp k)) k)
    (g : Fin N → Multiplicative (Fin μ → ℤ))
    (hg : ∀ k, (g k).toAdd = -Pi.single (cmp k) 1) (i : Fin μ) :
    ∃ z : ℤ, -(∑ k, (passProd w g k).toAdd i) =
      (∑ j ∈ Finset.univ.erase i, C.linkingNumber i j) +
        ((Finset.univ.filter fun k => cmp k = i).card - 1) + 2 * z := by
  classical
  let p : (Fin μ → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin μ => ℤ) i
  let α : Fin N → ℤ := fun k => if cmp k = i then 1 else 0
  let S : ℤ := ∑ k, α k * (passProd w (fun j => Multiplicative.ofAdd (α j)) k).toAdd
  have hcyc : ∀ k, cmp k = i ↔ (Braid.strandPerm w).SameCycle (f i) k := fun k =>
    ⟨fun h => h ▸ hcmp k, fun h => (hC.1 k).unique (hcmp k) h⟩
  -- the crossings with the other components
  have hother : ∀ a ∈ Finset.univ.erase i,
      ∑ k with cmp k = a, (passProd w g k).toAdd i = -C.linkingNumber i a := by
    intro a ha
    have h := hC.sum_passProd cmp hcmp (FreeGroup.lift g) p (Finset.ne_of_mem_erase ha)
      (fun k => by
        rw [FreeGroup.lift_apply_of, hg]
        change -(Pi.single (cmp k) (1 : ℤ) : Fin μ → ℤ) i = _
        rw [Pi.single_apply]
        simp only [eq_comm (a := i)]
        split <;> simp)
    simp only [FreeGroup.lift_apply_of] at h
    rw [Knot.Link.linkingNumber_symm]
    exact h
  -- the crossings inside the component
  have hself : ∑ k with cmp k = i, (passProd w g k).toAdd i = -S := by
    have hpass : ∀ k, (passProd w g k).toAdd i =
        -(passProd w (fun j => Multiplicative.ofAdd (α j)) k).toAdd := fun k => by
      have h1 := map_passProd (AddMonoidHom.toMultiplicative p) w g k
      have h2 := map_passProd (AddMonoidHom.toMultiplicative (negAddMonoidHom : ℤ →+ ℤ)) w
        (fun j => Multiplicative.ofAdd (α j)) k
      have hc : AddMonoidHom.toMultiplicative p ∘ g =
          AddMonoidHom.toMultiplicative (negAddMonoidHom : ℤ →+ ℤ) ∘
            fun j => Multiplicative.ofAdd (α j) := funext fun j => by
        change Multiplicative.ofAdd ((g j).toAdd i) = Multiplicative.ofAdd (-α j)
        rw [hg, Pi.neg_apply, Pi.single_apply]
        simp only [α, eq_comm (a := i)]
      rw [hc, ← h2] at h1
      exact congrArg Multiplicative.toAdd h1
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpass]
    by_cases h : cmp k = i <;> simp [α, h]
  -- the parity
  have hpar : Even (S - ((Finset.univ.filter fun k => cmp k = i).card - 1 : ℤ)) := by
    have h := neg_one_zpow_selfCrossing w (f i) (fun k => cmp k = i) hcyc
    change (-1 : ℤˣ) ^ S = _ at h
    generalize (Finset.univ.filter fun k => cmp k = i).card = c at h ⊢
    generalize S = S₀ at h ⊢
    rcases Int.even_or_odd S₀ with hs | hs <;> rcases Nat.even_or_odd c with hc | hc
    · rw [hs.neg_one_zpow, hc.neg_one_pow] at h
      exact absurd h (by decide)
    · exact hs.sub ((Int.odd_coe_nat c).2 hc |>.sub_odd odd_one)
    · exact hs.sub_odd (((Int.even_coe_nat c).2 hc).sub_odd odd_one)
    · rw [hs.neg_one_zpow, hc.neg_one_pow] at h
      exact absurd h (by decide)
  obtain ⟨z, hz⟩ := hpar
  refine ⟨z, ?_⟩
  rw [← Finset.sum_fiberwise Finset.univ cmp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    hself, Finset.sum_congr rfl hother, Finset.sum_neg_distrib]
  linarith

/-- The sign of the word of a closed braid. -/
theorem neg_one_pow_length_add (hC : Braid.IsClosedBraidFrom w f C) {R : Type*} [CommRing R] :
    (-1 : R) ^ (N + w.length) = (-1) ^ μ := by
  have h := Equiv.Perm.sign_eq_neg_one_pow_of_existsUnique_sameCycle _ f hC.1
  rw [ColoredJones.sign_strandPerm] at h
  have h' : (-1 : ℤˣ) ^ (N + w.length) = (-1) ^ μ := by
    rw [pow_add, h, ← pow_add, ← add_assoc, pow_add, Even.neg_one_pow ⟨N, rfl⟩, one_mul]
  have h'' := congrArg (fun u : ℤˣ => ((u : ℤ) : R)) h'
  simpa using h''

/-- **The symmetry for a closed braid.** -/
theorem mapDomain_neg_eq_of_isClosedBraidFrom (hN : 2 ≤ N) (hμ : 2 ≤ μ)
    (hC : Braid.IsClosedBraidFrom w f C) {Δ : AddMonoidAlgebra ℤ (Fin μ → ℤ)}
    (hΔ : C.toSphere.IsMultivariableAlexanderPolynomial Δ) :
    ∃ ν : Fin μ → ℤ,
      mapDomain (fun s : Fin μ → ℤ => -s) Δ = (-1) ^ μ * single (fun i => ν i - 1) 1 * Δ ∧
        ∀ i, ν i ≡ ∑ j ∈ Finset.univ.erase i, C.linkingNumber i j [ZMOD 2] := by
  classical
  have := C.toSphere.pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty C.toSphere.complement)
  obtain ⟨ψ, hψ, hker, hmer⟩ := C.toSphere.exists_monoidHom_meridian x
  obtain ⟨E, hE⟩ := hC.exists_mulEquiv_presentedGroup_isMeridian_of_two_le hN x
  choose cmp hcmp using fun k => (hC.1 k).exists
  have hcu : ∀ {c k}, (Braid.strandPerm w).SameCycle (f c) k → cmp k = c := fun h =>
    (hC.1 _).unique (hcmp _) h
  have hcmpf : ∀ c, cmp (f c) = c := fun c => hcu (Equiv.Perm.SameCycle.refl _ _)
  have hψk : ∀ k, ψ (E (PresentedGroup.of k)) =
      Multiplicative.ofAdd (-Pi.single (cmp k) (1 : ℤ)) := fun k => by
    have h := hmer _ _ (hE (cmp k) k (hcmp k))
    rw [map_inv, inv_eq_iff_eq_inv] at h
    exact h
  have := isGCDMonoid_int_pi μ
  have := isNoetherianRing_int_pi μ
  have hord : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin μ → ℤ))
      (Alexander.MultiModule ψ hψ) Δ := by
    obtain ⟨Δ₁, hΔ₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin μ → ℤ))
      (M := Alexander.MultiModule ψ hψ)
    exact hΔ₁.of_associated (hΔ.associated_sphere ⟨x, ψ, hψ, hker, hmer, hΔ₁⟩).symm
  -- the cofactor at a strand of the first component
  let i₀ : Fin μ := ⟨0, by omega⟩
  let i₁ : Fin μ := ⟨1, by omega⟩
  let q : Fin N := f i₀
  let g : Fin N → Multiplicative (Fin μ → ℤ) := fun k => ψ (E (PresentedGroup.of k))
  have hg : ∀ k, (g k).toAdd = -Pi.single (cmp k) 1 := fun k => by
    simp only [g, hψk, toAdd_ofAdd]
  let c : Fin N → (AddMonoidAlgebra ℤ (Fin μ → ℤ))ˣ := fun k => monomialUnit (g k)
  have hadj := Burau.associated_adjugate_one_sub_colBurau w E ψ hψ hord q (f i₁) (by
    rw [hψk, hψk, hcmpf, hcmpf, monomialUnit_val, monomialUnit_val, toAdd_ofAdd, toAdd_ofAdd]
    exact isRelPrime_single_neg_sub_one (by simp [i₀, i₁, Fin.ext_iff]))
  obtain ⟨u, hu⟩ := hadj.symm
  obtain ⟨a, ha⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (u : AddMonoidAlgebra ℤ (Fin μ → ℤ)) = single a (ε : ℤ) := by
    rcases ha with h | h
    · exact ⟨1, h⟩
    · exact ⟨-1, h⟩
  change ((c q : AddMonoidAlgebra ℤ (Fin μ → ℤ)) - 1) * Δ * u =
    (1 - colBurau w c).adjugate q q at hu
  -- the identity between the cofactors
  have hc : c ∘ ⇑(Braid.strandPerm w)⁻¹ = c := funext fun k => by
    have h : cmp ((Braid.strandPerm w)⁻¹ k) = cmp k :=
      hcu (Equiv.Perm.sameCycle_apply_right.1 (by
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact hcmp k))
    simp only [c, g, Function.comp_apply, hψk, h]
  have hne : ∀ k, (((c k)⁻¹ : (AddMonoidAlgebra ℤ (Fin μ → ℤ))ˣ) :
      AddMonoidAlgebra ℤ (Fin μ → ℤ)) ≠ 1 := fun k h => by
    simp only [c, monomialUnit_inv_val, hg, neg_neg, one_def] at h
    have := congrFun ((single_left_inj (one_ne_zero (α := ℤ))).1 h) (cmp k)
    simp at this
  have hkey := det_mul_adjugate_inv_eq w c hc hne q
  -- the cofactor at inverse colours is the image of the cofactor
  set σ : AddMonoidAlgebra ℤ (Fin μ → ℤ) →+* AddMonoidAlgebra ℤ (Fin μ → ℤ) :=
    mapDomainRingHom ℤ (negAddMonoidHom : (Fin μ → ℤ) →+ (Fin μ → ℤ)) with hσ
  have hσc : (fun k => (c k)⁻¹) = fun k => Units.map (σ : AddMonoidAlgebra ℤ (Fin μ → ℤ) →*
      AddMonoidAlgebra ℤ (Fin μ → ℤ)) (c k) := funext fun k => (map_neg_monomialUnit (g k)).symm
  have hinv : (1 - colBurau w fun k => (c k)⁻¹).adjugate q q =
      σ ((1 - colBurau w c).adjugate q q) := by
    have h : σ.mapMatrix (1 - colBurau w c) = 1 - colBurau w fun k => (c k)⁻¹ := by
      rw [map_sub, map_one, RingHom.mapMatrix_apply, colBurau_map, hσc]
    rw [← h, ← RingHom.map_adjugate]
    rfl
  have hσsingle : ∀ (v : Fin μ → ℤ) (r : ℤ), σ (single v r) = single (-v) r := fun v r =>
    mapDomain_single
  have hcval : ∀ k, (c k : AddMonoidAlgebra ℤ (Fin μ → ℤ)) = single (g k).toAdd 1 := fun k =>
    monomialUnit_val _
  have hcinv : ∀ k, (((c k)⁻¹ : (AddMonoidAlgebra ℤ (Fin μ → ℤ))ˣ) :
      AddMonoidAlgebra ℤ (Fin μ → ℤ)) = single (-(g k).toAdd) 1 := fun k =>
    monomialUnit_inv_val _
  -- the monomials that occur
  set below : Fin μ → ℤ := ∑ k ∈ Finset.univ.filter (· < q), (g k).toAdd
  set total : Fin μ → ℤ := ∑ k, (g k).toAdd
  set ω : Fin μ → ℤ := ∑ k, (passProd w g k).toAdd
  have hP : colFixedVec c q = single below 1 := prod_monomialUnit _ _
  have hP' : colFixedVec (fun k => (c k)⁻¹) q = single (-below) 1 := by
    simp only [colFixedVec, hcinv, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
      Finset.sum_neg_distrib, below]
  have hT : ∏ k, (((c k)⁻¹ : (AddMonoidAlgebra ℤ (Fin μ → ℤ))ˣ) :
      AddMonoidAlgebra ℤ (Fin μ → ℤ)) = single (-total) 1 := by
    simp only [hcinv, AddMonoidAlgebra.prod_single, Finset.prod_const_one, Finset.sum_neg_distrib,
      total]
  have hdet : (colBurau w c).det = (-1) ^ w.length * single ω 1 := by
    rw [det_colBurau]
    congr 1
    have h : ∀ k, passProd w c k = monomialHom (passProd w g k) := fun k =>
      (map_passProd (monomialHom (A := Fin μ → ℤ)) w g k).symm
    rw [Units.coe_prod, Finset.prod_congr rfl fun k _ => congrArg Units.val (h k)]
    exact prod_monomialUnit _ _
  have hσu : σ u = single (-a) (ε : ℤ) := by rw [hε, hσsingle]
  have hεsplit : ∀ v : Fin μ → ℤ, (single v (ε : ℤ) : AddMonoidAlgebra ℤ (Fin μ → ℤ)) =
      single 0 (ε : ℤ) * single v 1 := fun v => by
    rw [single_mul_single, zero_add, mul_one]
  rw [hinv, ← hu, map_mul, map_mul, map_sub, map_one, hσu, hdet, hP, hP', hT, hε, hcinv, hcval,
    hσsingle, hεsplit a, hεsplit (-a)] at hkey
  -- cancel
  set v₁ : AddMonoidAlgebra ℤ (Fin μ → ℤ) := single (g q).toAdd 1 - 1 with hv₁
  set v₂ : AddMonoidAlgebra ℤ (Fin μ → ℤ) := single (-(g q).toAdd) 1 - 1 with hv₂
  have hv₂0 : v₂ ≠ 0 := by
    rw [hv₂, ← hcinv]
    exact sub_ne_zero.2 (hne q)
  have hv₁0 : v₁ ≠ 0 := by
    rw [hv₁, ← hcval]
    intro h
    apply hne q
    rw [← Units.val_one, Units.val_inj, inv_eq_one, ← Units.val_inj, Units.val_one]
    exact sub_eq_zero.1 h
  have hε0 : (single 0 (ε : ℤ) : AddMonoidAlgebra ℤ (Fin μ → ℤ)) ≠ 0 := by
    rw [Ne, single_eq_zero]
    exact ε.ne_zero
  have hcancel : (-1) ^ w.length * single (ω + below + -a + -total) 1 * σ Δ =
      (-1) ^ N * single (-below + a) 1 * Δ := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hv₁0 hv₂0) hε0)
    have hm : ∀ v v' : Fin μ → ℤ, (single (v + v') (1 : ℤ) : AddMonoidAlgebra ℤ (Fin μ → ℤ)) =
        single v 1 * single v' 1 := fun v v' => by rw [single_mul_single, mul_one]
    simp only [hm]
    linear_combination hkey
  let ν : Fin μ → ℤ := fun i => (-below + a - (ω + below + -a + -total)) i + 1
  refine ⟨ν, ?_, fun i => ?_⟩
  · change σ Δ = _
    have h1 : (fun i => ν i - 1) = -below + a - (ω + below + -a + -total) :=
      funext fun i => add_sub_cancel_right _ _
    rw [h1, ← neg_one_pow_length_add hC]
    have h2 : (single (-(ω + below + -a + -total)) (1 : ℤ) : AddMonoidAlgebra ℤ (Fin μ → ℤ)) *
        single (ω + below + -a + -total) 1 = 1 := by
      rw [single_mul_single, neg_add_cancel, mul_one, one_def]
    have h3 : ((-1 : AddMonoidAlgebra ℤ (Fin μ → ℤ)) ^ w.length) * (-1) ^ w.length = 1 := by
      rw [← mul_pow]
      simp
    rw [show (single (-below + a - (ω + below + -a + -total)) (1 : ℤ) :
      AddMonoidAlgebra ℤ (Fin μ → ℤ)) =
        single (-(ω + below + -a + -total)) 1 * single (-below + a) 1 by
          rw [single_mul_single, mul_one, ← neg_add_eq_sub], pow_add]
    linear_combination (-1) ^ w.length * single (-(ω + below + -a + -total)) 1 * hcancel -
      σ Δ * h3 - (-1) ^ w.length * (-1) ^ w.length * σ Δ * h2
  · obtain ⟨z, hz⟩ := exists_parity_passProd hC cmp hcmp g hg i
    have htotal : total i = -((Finset.univ.filter fun k => cmp k = i).card : ℤ) := by
      simp only [total, Finset.sum_apply, hg, Pi.neg_apply, Finset.sum_neg_distrib,
        Pi.single_apply, eq_comm (a := i), Finset.sum_boole]
    have hω : ω i = ∑ k, (passProd w g k).toAdd i := Finset.sum_apply _ _ _
    rw [Int.modEq_iff_dvd]
    refine ⟨below i - a i - z, ?_⟩
    simp only [ν, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, hω, htotal]
    linear_combination -hz

/-- **Torres symmetry with sign and parity.**  Every Alexander polynomial of a link with at least
two components has the symmetry with the sign `(-1) ^ μ` and exponents of the parities fixed by
the linking numbers. -/
theorem exists_symmetry_exponents (hμ : 2 ≤ μ)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ)
    {Δ : AddMonoidAlgebra ℤ (Fin μ → ℤ)} (hΔ : L.IsMultivariableAlexanderPolynomial Δ) :
    ∃ ν : Fin μ → ℤ,
      mapDomain (fun s : Fin μ → ℤ => -s) Δ = (-1) ^ μ * single (fun i => ν i - 1) 1 * Δ ∧
        ∀ i, ν i ≡ ∑ j ∈ Finset.univ.erase i, L.sphereLinkingNumber i j [ZMOD 2] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : μ ≠ 0)
  obtain ⟨N, w, f, C, hN, hC, hiso⟩ :=
    Knot.Link.exists_isClosedBraidFrom_isotopic_toSphere (by omega) L
  simp only [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso]
  exact mapDomain_neg_eq_of_isClosedBraidFrom hN hμ hC
    ((hiso.isMultivariableAlexanderPolynomial_iff Δ).1 hΔ)

end FurtherProofs.RationalSurgery.StandardForms.Torres
