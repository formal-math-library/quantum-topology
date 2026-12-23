/-
The cofactors of a two-component closed braid along a class, at the roots of unity.
-/
import Canon.Lemmas.Alexander.TorresReduction
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The Torres condition at roots of unity

Let `C` be a closed braid with two components, the first of which has a commutative group, and
give the meridians the weights `x` and `n`.  The principal cofactor at a slot `q` is
`(T ^ a_q - 1) P` up to a unit for one Laurent polynomial `P`, and at every `n`-th root of unity
`t` the value `P(t) (t ^ x - 1)` is `± t ^ j (t ^ (x l) - 1)`, with one sign and one exponent,
`l` being the linking number.

* `FloerLinks.Greene.exists_cofactor_eval_torres`
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial

namespace FloerLinks.Greene

variable {N : ℕ} {w : List (Fin (N - 1) × Bool)} {f : Fin 2 → Fin N}
  {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}

/-- **The Torres condition at roots of unity**, in exact form. -/
theorem exists_cofactor_eval_torres (hC : Braid.IsClosedBraidFrom w f C)
    (hA : ∀ y, commutator (FundamentalGroup (C.toSphere.component 0).complement y) = ⊥)
    {lab : Fin N → Fin 2} (hlab : ∀ k, (Braid.strandPerm w).SameCycle (f (lab k)) k) (x n : ℤ) :
    ∃ P : ℤ[T;T⁻¹],
      (∀ q, Associated ((Alexander.multiMatrix (Braid.artinRelator w)
          (FreeGroup.lift fun s => Multiplicative.ofAdd (![x, n] (lab s)))).adjugate q q)
        ((T (![x, n] (lab q)) - 1) * P)) ∧
      ∃ (ε : ℤˣ) (j : ℤ), ∀ t : ℂˣ, t ^ n = 1 →
        eval₂ (Int.castRingHom ℂ) t P * ((t : ℂ) ^ x - 1) =
          (ε : ℤ) * (t : ℂ) ^ j * ((t : ℂ) ^ (x * C.toSphere.sphereLinkingNumber 0 1) - 1) := by
  classical
  -- two components need two strands
  have hcu : ∀ {c k}, (Braid.strandPerm w).SameCycle (f c) k → lab k = c := fun h =>
    (hC.1 _).unique (hlab _) h
  have hlabf : ∀ c, lab (f c) = c := fun c => hcu (Equiv.Perm.SameCycle.refl _ _)
  have hN : 2 ≤ N := by
    simpa using Fintype.card_le_of_injective f fun a b h => (hlabf a).symm.trans (h ▸ hlabf b)
  -- the abelianisation and the polynomial
  have := C.toSphere.pathConnectedSpace_complement_sphere
  obtain ⟨y⟩ := (inferInstance : Nonempty C.toSphere.complement)
  obtain ⟨ψ, hψ, hker, hmer⟩ := C.toSphere.exists_monoidHom_meridian y
  obtain ⟨E, hE⟩ := hC.exists_mulEquiv_presentedGroup_isMeridian_of_two_le hN y
  have := AddMonoidAlgebra.isGCDMonoid_int_pi 2
  have := AddMonoidAlgebra.isNoetherianRing_int_pi 2
  obtain ⟨Δ, hord⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin 2 → ℤ))
    (M := Alexander.MultiModule ψ hψ)
  have hΔ : C.toSphere.IsMultivariableAlexanderPolynomial Δ := ⟨y, ψ, hψ, hker, hmer, hord⟩
  have hψk : ∀ k, ψ (E (PresentedGroup.of k)) =
      Multiplicative.ofAdd (-Pi.single (lab k) (1 : ℤ)) := fun k => by
    have h := hmer _ _ (hE (lab k) k (hlab k))
    rw [map_inv, inv_eq_iff_eq_inv] at h
    exact h
  -- the weights
  let F : (Fin 2 → ℤ) →+ ℤ :=
    -(x • Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0 + n • Pi.evalAddMonoidHom _ 1)
  have hF : ∀ s, F s = -(x * s 0 + n * s 1) := fun s => by simp [F]
  have hF1 : ∀ c : Fin 2, F (-Pi.single c 1) = ![x, n] c := fun c => by
    rw [hF]; fin_cases c <;> simp
  refine ⟨AddMonoidAlgebra.mapDomainRingHom ℤ F Δ, fun q => ?_, ?_⟩
  · -- the cofactor is the image of that along the abelianisation
    obtain ⟨c', hc'⟩ : ∃ c', lab q ≠ c' := exists_ne (lab q) |>.imp fun _ h => h.symm
    have hadj := Burau.associated_adjugate_one_sub_foxMatrix w E ψ hψ hord q (f c') (by
      rw [hψk, hψk, hlabf, toAdd_ofAdd, toAdd_ofAdd]
      exact AddMonoidAlgebra.isRelPrime_single_neg_sub_one hc')
    set π := E.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w)))
    set χ : FreeGroup (Fin N) →* Multiplicative ℤ :=
      FreeGroup.lift fun s => Multiplicative.ofAdd (![x, n] (lab s)) with hχdef
    have hχ : (AddMonoidHom.toMultiplicative F).comp (ψ.comp π) = χ :=
      FreeGroup.ext_hom _ _ fun s => by
        rw [hχdef, FreeGroup.lift_apply_of, MonoidHom.comp_apply, MonoidHom.comp_apply]
        change Multiplicative.ofAdd (F (ψ (E (PresentedGroup.of s))).toAdd) = _
        rw [hψk, toAdd_ofAdd, hF1]
    have hmap := congrFun (congrFun (RingHom.map_adjugate (AddMonoidAlgebra.mapDomainRingHom ℤ F)
      (1 - Burau.foxMatrix w (ψ.comp π))) q) q
    rw [map_sub, map_one, ← Burau.foxMatrix_comp F w (ψ.comp π), hχ,
      RingHom.mapMatrix_apply, Matrix.map_apply] at hmap
    have h := Associated.map (AddMonoidAlgebra.mapDomainRingHom ℤ F) hadj
    rw [hmap, map_mul, map_sub, map_one, hψk, toAdd_ofAdd,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, hF1] at h
    rw [Burau.multiMatrix_artinRelator, Matrix.adjugate_mul_distrib, Matrix.adjugate_diagonal,
      Matrix.mul_diagonal]
    refine Associated.trans ?_ h
    refine associated_mul_unit_left _ _ (IsUnit.prod_iff.2 fun k _ => ?_)
    exact (Burau.isUnit_single_one _).neg
  · -- the Torres condition
    obtain ⟨Δ', hΔ'⟩ := (C.toSphere.component 0).exists_isMultivariableAlexanderPolynomial
    have hu : IsUnit Δ' := hΔ'.isUnit_of_commutator_eq_bot hA
    have hT := Knot.Link.associated_mapDomain_castSucc_of_eq_one hΔ hΔ'
    set l := C.toSphere.sphereLinkingNumber 0 1
    let F₀ : (Fin 1 → ℤ) →+ ℤ := -(x • Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0)
    let G₀ : (Fin 2 → ℤ) →+ (Fin 1 → ℤ) :=
      AddMonoidHom.pi fun _ => Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0
    replace hT := (hT.trans (associated_mul_unit_left _ _ hu)).map
      (AddMonoidAlgebra.mapDomainRingHom ℤ F₀)
    obtain ⟨u, hu⟩ := hT.symm
    have hF₀ : ∀ c : ℤ, AddMonoidAlgebra.mapDomainRingHom ℤ F₀
        (AddMonoidAlgebra.single (fun _ => c) 1 - 1) = T (-(x * c)) - 1 := fun c => by
      rw [map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, show F₀ (fun _ => c) = -(x * c) by simp [F₀]]
      rfl
    rw [map_mul, hF₀, hF₀, mul_one] at hu
    obtain ⟨ε, j, hεj⟩ : ∃ (ε : ℤˣ) (j : ℤ),
        (u : ℤ[T;T⁻¹]) = LaurentPolynomial.C (ε : ℤ) * T j := by
      obtain ⟨j, hj | hj⟩ := int_isUnit_iff.1 u.isUnit
      · exact ⟨1, j, by simp [hj]⟩
      · exact ⟨-1, j, by simp [hj]⟩
    rw [hεj] at hu
    refine ⟨ε, j + x - x * l, fun t ht => ?_⟩
    set ev := eval₂ (Int.castRingHom ℂ) t
    have hev : (ev.comp (AddMonoidAlgebra.mapDomainRingHom ℤ F)) Δ =
        ev (AddMonoidAlgebra.mapDomainRingHom ℤ F₀
          (AddMonoidAlgebra.mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) Δ)) := by
      refine RingHom.congr_fun (f := ev.comp (AddMonoidAlgebra.mapDomainRingHom ℤ F))
        (g := (ev.comp (AddMonoidAlgebra.mapDomainRingHom ℤ F₀)).comp
          (AddMonoidAlgebra.mapDomainRingHom ℤ G₀)) ?_ Δ
      refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun s => ?_
      · simp
      · simp only [RingHom.comp_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
          AddMonoidAlgebra.mapDomain_single, hF, show F₀ (G₀ s) = -(x * s 0) by simp [F₀, G₀]]
        change ev (T _) = ev (T _)
        rw [eval₂_T, eval₂_T]
        congr 1
        rw [show -(x * s 0 + n * s 1) = -(x * s 0) + n * -s 1 by ring, zpow_add, zpow_mul t n, ht,
          one_zpow, mul_one]
    have h := congrArg ev hu
    simp only [map_mul, map_sub, map_one, ev, eq_intCast, map_intCast, eval₂_T, ← hev,
        RingHom.comp_apply,
      Units.val_zpow_eq_zpow_val] at h
    have ht0 : (t : ℂ) ≠ 0 := t.ne_zero
    rw [zpow_sub₀ ht0, zpow_add₀ ht0]
    simp only [zpow_neg] at h
    field_simp at h ⊢
    simp only [ev]
    linear_combination h

end FloerLinks.Greene
