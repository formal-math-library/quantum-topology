import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.TwistScalar

/-!
# Resolutions along an inclusion with cokernel in degree zero

Let an inclusion of two-term complexes have the cohomology of its cokernel in degree `0` free on a
basis.  Then an approximation of the subcomplex whose extension along lifts of the basis is a
resolution is a resolution, and a resolution of the complex gives one of the subcomplex.

## Main results

* `LanglandsSpectral.isQuis_of_isQuis_framing`
* `LanglandsSpectral.exists_res_of_classes`
* `LanglandsSpectral.det_mul_twistScalar`: the scalar at a tuple of classes.
-/

noncomputable section

universe u v

open Matrix Module DetCohomology DetCohomology.Inclusion

namespace LanglandsSpectral

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {I : Inclusion d d'} {n : ℕ}

/-- An approximation of the subcomplex whose extension is a resolution is a resolution. -/
theorem isQuis_of_isQuis_framing {a : Approx d} (F : Framing I a n) (h : F.approx.IsQuis) :
    a.IsQuis := by
  have hd : ∀ (u : Fin a.cx.rk₀ → R) (c : Fin n → R), a.cx.d *ᵥ u + F.e *ᵥ c = 0 →
      F.approx.cx.d *ᵥ (Sum.elim u c ∘ finSumFinEquiv.symm) = 0 := fun u c e => by
    rw [F.approx_d, e]
    ext i
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp [Function.comp_apply]
  have hc : ∀ {u : Fin a.cx.rk₀ → R} {c : Fin n → R} {z : M₀},
      F.approx.ψ₀ (Sum.elim u c ∘ finSumFinEquiv.symm) = I.i₀ z → c = 0 ∧ a.ψ₀ u = z := by
    intro u c z e
    rw [F.approx_ψ₀] at e
    obtain rfl := F.indep c (z - a.ψ₀ u) (by rw [map_sub, ← e, add_sub_cancel_left])
    rw [map_zero, add_zero] at e
    exact ⟨rfl, I.injective₀ e⟩
  constructor
  · intro u hu hu'
    have e := h.inj₀ (Sum.elim u 0 ∘ finSumFinEquiv.symm) (hd u 0 (by simp [hu]))
      (by rw [F.approx_ψ₀, hu', map_zero, map_zero, add_zero])
    exact funext fun i => by simpa using congr_fun e (finSumFinEquiv (Sum.inl i))
  · intro m hm
    obtain ⟨x, hx, hxm⟩ := h.surj₀ (I.i₀ m) (by rw [I.comm, hm, map_zero])
    obtain ⟨u, c, rfl⟩ := F.exists_pair₀ x
    obtain ⟨rfl, rfl⟩ := hc hxm
    refine ⟨u, funext fun i => ?_, rfl⟩
    rw [F.approx_d] at hx
    simpa using congr_fun hx (finSumFinEquiv (Sum.inl i))
  · intro y m hy
    obtain ⟨x, hx⟩ := h.inj₁ (Sum.elim y (0 : Fin 0 → R) ∘ finSumFinEquiv.symm) (I.i₀ m)
      (by rw [F.approx_ψ₁, hy, I.comm])
    obtain ⟨z, hz, hz'⟩ := h.surj₀ (F.approx.ψ₀ x - I.i₀ m)
      (by rw [map_sub, F.approx.comm, hx, F.approx_ψ₁, hy, I.comm, sub_self])
    obtain ⟨u, c, huc⟩ := F.exists_pair₀ (x - z)
    have e : F.approx.ψ₀ (Sum.elim u c ∘ finSumFinEquiv.symm) = I.i₀ m := by
      rw [← huc, map_sub, hz', sub_sub_cancel]
    obtain ⟨rfl, -⟩ := hc e
    have hd' := congrArg (F.approx.cx.d *ᵥ ·) huc
    simp only [mulVec_sub, hx, hz, sub_zero, F.approx_d, mulVec_zero, add_zero] at hd'
    exact ⟨u, funext fun i => by simpa using (congr_fun hd' (finSumFinEquiv (Sum.inl i))).symm⟩
  · intro m
    obtain ⟨x, k, hxk⟩ := h.surj₁ (I.i₁ m)
    obtain ⟨y, rfl⟩ := F.exists_pair₁ x
    rw [F.approx_ψ₁, ← sub_eq_iff_eq_add', ← map_sub] at hxk
    obtain ⟨c, z, rfl⟩ := F.span k _ hxk.symm
    rw [map_add, F.d'_ofColumns, I.comm, ← map_add] at hxk
    refine ⟨y + F.e *ᵥ c, z, ?_⟩
    rw [map_add, add_assoc, ← I.injective₁ hxk, add_sub_cancel]

section Classes

variable {T : Type*} [AddCommGroup T] [Module R T] (P : Classes I T)

include P in
/-- A resolution of the complex and a basis of the classes give a resolution of the subcomplex. -/
theorem exists_res_of_classes (b : Res d') (β : Basis (Fin n) R T) : Nonempty (Res d) := by
  choose m' k hmk using fun i => I.surjective₁ (b.1.ψ₁ (Pi.single i 1))
  let μ' : (Fin b.1.cx.rk₁ → R) →ₗ[R] M₁ := ofColumns m'
  let κ : (Fin b.1.cx.rk₁ → R) →ₗ[R] N₀ := ofColumns k
  have hμ : ∀ y, b.1.ψ₁ y = I.i₁ (μ' y) + d' (κ y) :=
    LinearMap.congr_fun (ext_single (f := b.1.ψ₁) (g := I.i₁ ∘ₗ μ' + d' ∘ₗ κ) fun i => by
      simp [μ', κ, ofColumns_single, hmk i])
  choose x hx using fun j => P.surjective (β j)
  choose m hm using fun j => (x j).2
  let μ : (Fin n → R) →ₗ[R] M₁ := ofColumns m
  let τ : (Fin n → R) →ₗ[R] Submodule.comap d' (LinearMap.range I.i₁) := ofColumns x
  have hτ : ∀ c, d' (τ c : N₀) = I.i₁ (μ c) :=
    LinearMap.congr_fun (ext_single (f := d' ∘ₗ Submodule.subtype _ ∘ₗ τ) (g := I.i₁ ∘ₗ μ)
      fun j => by simp [τ, μ, ofColumns_single, hm j])
  have hcls : ∀ c, P.cls (τ c) = ∑ j, c j • β j := fun c => by
    simp [τ, ofColumns, Basis.constr_apply_fintype, hx]
  let ψ' : (Fin b.1.cx.rk₀ → R) →ₗ[R] N₀ := b.1.ψ₀ - κ ∘ₗ toLin' b.1.cx.d
  have hψ' : ∀ u, d' (ψ' u) = I.i₁ (μ' (b.1.cx.d *ᵥ u)) := fun u => by
    simp [ψ', toLin'_apply, b.1.comm, hμ]
  let η : (Fin b.1.cx.rk₀ → R) →ₗ[R] Submodule.comap d' (LinearMap.range I.i₁) :=
    ψ'.codRestrict _ fun u => ⟨_, (hψ' u).symm⟩
  let γ : (Fin b.1.cx.rk₀ → R) →ₗ[R] Fin n → R := β.equivFun.toLinearMap ∘ₗ P.cls ∘ₗ η
  have hγ : ∀ u, ∑ j, γ u j • β j = P.cls (η u) := fun u => β.sum_equivFun _
  choose z hz using fun i => (P.ker (η (Pi.single i 1) - τ (γ (Pi.single i 1)))).1
    (by rw [map_sub, hcls, hγ, sub_self])
  let ζ : (Fin b.1.cx.rk₀ → R) →ₗ[R] M₀ := ofColumns z
  have hζ : ∀ u, I.i₀ (ζ u) = ψ' u - τ (γ u) :=
    LinearMap.congr_fun (ext_single (f := I.i₀ ∘ₗ ζ)
      (g := ψ' - (Submodule.subtype _ ∘ₗ τ) ∘ₗ γ) fun i => by
        simp [ζ, ofColumns_single, hz i]
        rfl)
  have hdζ : ∀ u, d (ζ u) = μ' (b.1.cx.d *ᵥ u) - μ (γ u) := fun u => I.injective₁ <| by
    rw [← I.comm, hζ, map_sub, hψ', hτ, map_sub]
  let C : Matrix (Fin n) (Fin b.1.cx.rk₀) R := LinearMap.toMatrix' γ
  let cx : TwoTerm R := ⟨b.1.cx.rk₀, b.1.cx.rk₁ + n,
    (fromRows b.1.cx.d (-C)).submatrix finSumFinEquiv.symm id⟩
  have hcxd : ∀ u, cx.d *ᵥ u = Sum.elim (b.1.cx.d *ᵥ u) (-γ u) ∘ finSumFinEquiv.symm :=
    fun u => funext fun i => by
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      simp only [cx, Function.comp_apply, Equiv.symm_apply_apply]
      show ((fromRows b.1.cx.d (-C)) *ᵥ u) (finSumFinEquiv.symm (finSumFinEquiv i)) = _
      rw [fromRows_mulVec, Equiv.symm_apply_apply]
      rcases i with i | i <;> simp [C, neg_mulVec, LinearMap.toMatrix'_mulVec]
  let a : Approx d :=
    { cx := cx
      ψ₀ := ζ
      ψ₁ := μ' ∘ₗ LinearMap.funLeft R R (finSumFinEquiv ∘ Sum.inl) +
        μ ∘ₗ LinearMap.funLeft R R (finSumFinEquiv ∘ Sum.inr)
      comm := fun u => by
        rw [hcxd, hdζ]
        simp [LinearMap.funLeft, Function.comp_def, -finSumFinEquiv_apply_left,
          -finSumFinEquiv_apply_right, sub_eq_add_neg]
        exact (map_neg μ _).symm }
  have haψ : ∀ (y : Fin b.1.cx.rk₁ → R) (c : Fin n → R),
      a.ψ₁ (Sum.elim y c ∘ finSumFinEquiv.symm) = μ' y + μ c := fun y c => by
    simp [a, LinearMap.funLeft, Function.comp_def, -finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right]
  let e : Matrix (Fin a.cx.rk₁) (Fin n) R :=
    (fromRows (0 : Matrix (Fin b.1.cx.rk₁) (Fin n) R) 1).submatrix finSumFinEquiv.symm id
  have he : ∀ c, e *ᵥ c = Sum.elim (0 : Fin b.1.cx.rk₁ → R) c ∘ finSumFinEquiv.symm := fun c =>
    funext fun i => by
    show ((fromRows (0 : Matrix (Fin b.1.cx.rk₁) (Fin n) R) 1) *ᵥ c) (finSumFinEquiv.symm i) = _
    rw [fromRows_mulVec, zero_mulVec, one_mulVec]
    rfl
  obtain ⟨F, hFτ, hFe⟩ := P.exists_framing_of_lifts (a := a) β x hx e fun j => by
    rw [he, haψ, map_zero, zero_add, ← hm j]
    simp [μ, ofColumns_single]
  have hFτ' : ∀ c, ofColumns F.τ c = (τ c : N₀) :=
    LinearMap.congr_fun (ext_single (f := ofColumns F.τ) (g := Submodule.subtype _ ∘ₗ τ) fun j => by
      simp [τ, ofColumns_single, hFτ j])
  have hF₀ : ∀ u c, F.approx.ψ₀ (Sum.elim u c ∘ finSumFinEquiv.symm) =
      b.1.ψ₀ u - κ (b.1.cx.d *ᵥ u) + (τ (c - γ u) : N₀) := fun u c => by
    rw [F.approx_ψ₀, hFτ']
    show I.i₀ (ζ u) + _ = _
    rw [hζ, map_sub, Submodule.coe_sub]
    simp only [ψ', LinearMap.sub_apply, LinearMap.comp_apply, toLin'_apply]
    abel
  have hFd : ∀ u c, F.approx.cx.d *ᵥ (Sum.elim u c ∘ finSumFinEquiv.symm) =
      Sum.elim (Sum.elim (b.1.cx.d *ᵥ u) (c - γ u) ∘ finSumFinEquiv.symm) (0 : Fin 0 → R) ∘
        finSumFinEquiv.symm := fun u c => by
    rw [F.approx_d, hFe, he, hcxd]
    congr 2
    ext i
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp [Function.comp_apply, add_comm,
      sub_eq_add_neg]
  have hF₁ : ∀ y c, F.approx.ψ₁ (Sum.elim (Sum.elim y c ∘ finSumFinEquiv.symm) (0 : Fin 0 → R) ∘
      finSumFinEquiv.symm) = I.i₁ (μ' y + μ c) := fun y c => by rw [F.approx_ψ₁, haψ]
  refine ⟨⟨a, isQuis_of_isQuis_framing F ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · intro w hw hw'
    obtain ⟨u, c, rfl⟩ := F.exists_pair₀ w
    rw [hFd] at hw
    have h₁ : b.1.cx.d *ᵥ u = 0 := funext fun i => by
      simpa [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right] using congr_fun
        hw (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i))))
    have h₂ : c = γ u := sub_eq_zero.1 <| funext fun i => by
      simpa [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right] using congr_fun
        hw (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i))))
    subst h₂
    rw [hF₀, h₁, map_zero, sub_zero, sub_self, map_zero, Submodule.coe_zero, add_zero] at hw'
    obtain rfl := b.2.inj₀ u h₁ hw'
    ext i
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp
      [Function.comp_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := b.2.surj₀ l hl
    refine ⟨Sum.elim u (γ u) ∘ finSumFinEquiv.symm, ?_, ?_⟩
    · rw [hFd, hu, sub_self]
      ext i
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i
      · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp
          [Function.comp_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
      · exact i.elim0
    · rw [hF₀, hu, map_zero, sub_zero, sub_self, map_zero, Submodule.coe_zero, add_zero]
  · intro w l hl
    obtain ⟨v, rfl⟩ := F.exists_pair₁ w
    obtain ⟨y, c, rfl⟩ : ∃ y c, v = Sum.elim y c ∘ finSumFinEquiv.symm :=
      ⟨v ∘ (finSumFinEquiv ∘ Sum.inl), v ∘ (finSumFinEquiv ∘ Sum.inr), funext fun i => by
        obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> simp
          [Function.comp_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]⟩
    rw [hF₁, map_add, eq_sub_of_add_eq (hμ y).symm, ← hτ] at hl
    obtain ⟨u, hu⟩ := b.2.inj₁ y (l + κ y - τ c) (by
      rw [map_sub, map_add, ← hl]
      abel)
    exact ⟨Sum.elim u (c + γ u) ∘ finSumFinEquiv.symm, by rw [hFd, hu, add_sub_cancel_right]⟩
  · intro l
    obtain ⟨y, q, rfl⟩ := b.2.surj₁ l
    refine ⟨Sum.elim (Sum.elim y 0 ∘ finSumFinEquiv.symm) (0 : Fin 0 → R) ∘ finSumFinEquiv.symm,
      κ y + q, ?_⟩
    rw [hF₁, map_zero, add_zero, hμ, map_add]
    abel

/-- The scalar at a tuple of classes, the determinant of the tuple in a basis times the scalar of
the basis, does not depend on the basis. -/
theorem det_mul_twistScalar (a : Res d) (b : Res d') (β β' : Basis (Fin n) R T) (p : Fin n → T) :
    β.det p * P.twistScalar a b β = β'.det p * P.twistScalar a b β' := by
  rw [P.twistScalar_change a a b b β β', transition_self, transition_self, one_mul, mul_one,
    ← mul_assoc, mul_comm (β.det p)]
  have h := congrArg (fun f : T [⋀^Fin n]→ₗ[R] R => f p) (β'.det.eq_smul_basis_det β)
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h
  rw [← h]

end Classes

end LanglandsSpectral

end
