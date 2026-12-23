import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionEuler

/-!
# Bundles with connection lie in one chart of the stack of bundles

Let `A₀`, `A₁` be sets of places covering all of them, `A₀` with finite complement, and `t` an
element with divisor of poles `D`, supported outside `A₀` and equal to `-ord t` on `A₁`, as for
the two charts of a finite map to the projective line. Then the Čech map `(p, q) ↦ p - t ^ m q` of
a family is onto as soon as the twist by `m • D` has no first cohomology, and its kernel is the
space of sections of the twist. With the bounds for a bundle with connection, one `m` works for
all bundles with connection of a given rank, and their twists have equally many sections: this is
what puts them into finitely many charts of the atlas of the stack of bundles.

## Main results

* `CurveField.H0_twist_eq_inf`, `CurveField.exists_sub_smul_eq`.
* `CurveField.exists_sub_smul_eq_of_connection`, `CurveField.finrank_inf_of_connection`.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V} {A₀ A₁ : Set (Place k K)}
  {t : K} {D : Place k K →₀ ℤ}

/-- On the second chart the twist by `m • D` is `t ^ m` times the family. -/
theorem mem_twist_iff_zpow_inv_smul_mem (hL : IsLatticeFamily L) (ht : t ≠ 0) {x : Place k K}
    (hD : D x = -ord x t) (m : ℤ) (v : V) :
    v ∈ twist L (m • D) x ↔ (t ^ m)⁻¹ • v ∈ L x := by
  obtain ⟨b, hb⟩ := hL.exists_basis x
  rw [twist_eq_basisLattice hb (zpow_ne_zero m ht) (by
    rw [ord_zpow, Finsupp.smul_apply, hD, smul_eq_mul]; ring), hb, mem_basisLattice,
    mem_basisLattice]
  exact forall_congr' fun i => Iff.rfl

/-- Off the divisor the twist is the family. -/
theorem twist_smul_eq (hL : IsLatticeFamily L) {x : Place k K} (hD : D x = 0) (m : ℤ) :
    twist L (m • D) x = L x := by
  obtain ⟨b, hb⟩ := hL.exists_basis x
  rw [twist_eq_of_apply_eq_zero hb (by rw [Finsupp.smul_apply, hD, smul_zero]), hb]

/-- **The sections of the twist are the kernel of the Čech map.** -/
theorem H0_twist_eq_inf (hL : IsLatticeFamily L) (hcov : A₀ ∪ A₁ = Set.univ) (ht : t ≠ 0)
    (hD₀ : ∀ x ∈ A₀, D x = 0) (hD₁ : ∀ x ∈ A₁, D x = -ord x t) (m : ℤ) :
    H0 (twist L (m • D)) = (⨅ x ∈ A₀, L x) ⊓ (⨅ x ∈ A₁, L x).map
      ((LinearEquiv.smulOfUnit (R := K) (M := V) (Units.mk0 (t ^ m) (zpow_ne_zero m ht))
        ).restrictScalars k).toLinearMap := by
  ext v
  simp only [mem_H0, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_map_equiv]
  refine ⟨fun h => ⟨fun x hx => twist_smul_eq hL (hD₀ x hx) m ▸ h x,
    fun x hx => (mem_twist_iff_zpow_inv_smul_mem hL ht (hD₁ x hx) m v).1 (h x)⟩,
    fun h x => ?_⟩
  rcases (hcov.symm ▸ Set.mem_univ x : x ∈ A₀ ∪ A₁) with hx | hx
  · exact (twist_smul_eq hL (hD₀ x hx) m).symm ▸ h.1 x hx
  · exact (mem_twist_iff_zpow_inv_smul_mem hL ht (hD₁ x hx) m v).2 (h.2 x hx)

/-- **The Čech map is onto when the twist has no first cohomology.** -/
theorem exists_sub_smul_eq (hL : IsLatticeFamily L) (hfin : A₀ᶜ.Finite) (ht : t ≠ 0) (hD₀ : ∀ x ∈ A₀, D x = 0)
    (hD₁ : ∀ x ∈ A₁, D x = -ord x t) {m : ℤ} (hH1 : Subsingleton (H1 (twist L (m • D))))
    {a : V} (ha : ∀ x ∈ A₀ ∩ A₁, a ∈ L x) :
    ∃ p q : V, (∀ x ∈ A₀, p ∈ L x) ∧ (∀ x ∈ A₁, q ∈ L x) ∧ p - t ^ m • q = a := by
  classical
  have hα : (fun x => if x ∈ A₀ then 0 else a) ∈ adeles (twist L (m • D)) :=
    hfin.subset fun x hx h => hx (by simp [h])
  have hpart : (fun x => if x ∈ A₀ then 0 else a) ∈ principalPart (twist L (m • D)) :=
    Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 (hH1.elim
      (Submodule.Quotient.mk ⟨_, hα⟩ : H1 (twist L (m • D))) 0 :) :)
  obtain ⟨β, hβ, γ, ⟨w, rfl⟩, hsum⟩ := Submodule.mem_sup.1 hpart
  have hval : ∀ x, (if x ∈ A₀ then 0 else a) - w ∈ twist L (m • D) x := fun x => by
    have h := congrFun hsum x
    rw [Pi.add_apply, diag_apply] at h
    rw [← h, add_sub_cancel_right]
    exact mem_boundedAdeles.1 hβ x
  refine ⟨w, (t ^ m)⁻¹ • (w - a), fun x hx => ?_, fun x hx => ?_,
    by rw [smul_inv_smul₀ (zpow_ne_zero m ht), sub_sub_cancel]⟩
  · have h := hval x
    rw [if_pos hx, zero_sub, Submodule.neg_mem_iff, twist_smul_eq hL (hD₀ x hx)] at h
    exact h
  · rw [← mem_twist_iff_zpow_inv_smul_mem hL ht (hD₁ x hx), ← Submodule.neg_mem_iff, neg_sub]
    by_cases hx₀ : x ∈ A₀
    · have h := hval x
      rw [if_pos hx₀, zero_sub] at h
      rw [sub_eq_add_neg]
      refine add_mem ?_ h
      rw [twist_smul_eq hL (hD₀ x hx₀)]
      exact ha x ⟨hx₀, hx⟩
    · have h := hval x
      rwa [if_neg hx₀] at h

variable [IsAlgClosed k] [IsCurveField k K] [CharZero k] [FiniteDimensional K V] {η : Ω[K⁄k]}
  {δ : Derivation k K K} {c : Place k K →₀ ℤ} {nabla : V →+ V}

/-- **One twist works for all bundles with connection of a given rank.** -/
theorem exists_sub_smul_eq_of_connection (hη : η ≠ 0)
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hL : IsLatticeFamily L) (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x) (hfin : A₀ᶜ.Finite)
    (ht : t ≠ 0) (hD₀ : ∀ x ∈ A₀, D x = 0)
    (hD₁ : ∀ x ∈ A₁, D x = -ord x t) (hdeg : 0 < degree D) {m : ℤ}
    (hm : (finrank K V + 2 : ℕ) * max (degree c) 0 < 2 * m) {a : V}
    (ha : ∀ x ∈ A₀ ∩ A₁, a ∈ L x) :
    ∃ p q : V, (∀ x ∈ A₀, p ∈ L x) ∧ (∀ x ∈ A₁, q ∈ L x) ∧ p - t ^ m • q = a :=
  exists_sub_smul_eq hL hfin ht hD₀ hD₁
    (subsingleton_H1_twist_smul hη hδ hc hL hnabla hreg hdeg hm) ha

/-- **Twists of bundles with connection of a given rank have equally many sections.** -/
theorem finrank_inf_of_connection (hη : η ≠ 0)
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hc : ∀ x h, h • η ∈ regularForms x ↔ ((-c x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hL : IsLatticeFamily L) (hnabla : ∀ (a : K) (v : V), nabla (a • v) = δ a • v + a • nabla v)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ h ∈ ordGE x (c x), h • nabla v ∈ L x)
    (hcov : A₀ ∪ A₁ = Set.univ) (ht : t ≠ 0) (hD₀ : ∀ x ∈ A₀, D x = 0)
    (hD₁ : ∀ x ∈ A₁, D x = -ord x t) (hdeg : 0 < degree D) {m : ℤ}
    (hm : (finrank K V + 2 : ℕ) * max (degree c) 0 < 2 * m) :
    (finrank k ↥((⨅ x ∈ A₀, L x) ⊓ (⨅ x ∈ A₁, L x).map
      ((LinearEquiv.smulOfUnit (R := K) (M := V) (Units.mk0 (t ^ m) (zpow_ne_zero m ht))
        ).restrictScalars k).toLinearMap) : ℤ) =
      finrank K V * (1 - genus k K + m * degree D : ℤ) := by
  rw [← H0_twist_eq_inf hL hcov ht hD₀ hD₁]
  exact finrank_H0_twist_smul hη hδ hc hL hnabla hreg hdeg hm

end CurveField
