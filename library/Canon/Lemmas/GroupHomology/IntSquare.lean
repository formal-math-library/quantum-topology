/-
Two-cycles of the free abelian group of rank two.
-/
import Canon.Lemmas.GroupHomology.Conjugation
import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Second homology of `ℤ²` is seen by one pairing

A two-cycle of `ℤ²` with trivial coefficients whose pairing with the cocycle `(g, h) ↦ g₂ h₁`
vanishes is a boundary.  For the proof, the universal cocycle with values in chains modulo
boundaries gives a central extension; the section `(k, l) ↦ A ^ k * B ^ l` shows that this cocycle
is a multiple of `g₂ h₁` up to a coboundary.  Hence an automorphism that changes `g₂ h₁` by a
coboundary fixes second homology (`groupHomology.intSquare_map_eq_id`).
-/

open CategoryTheory Finsupp

namespace groupHomology.IntSquare


/-- A pair of a value and a group element, multiplied through a cocycle. -/
structure Ext {G M : Type} [Group G] [AddCommGroup M] (c : G → G → M)
    (hc : ∀ x y z, c y z - c (x * y) z + c x (y * z) - c x y = 0) where
  /-- The value. -/
  val : M
  /-- The underlying group element. -/
  elt : G

namespace Ext

variable {G M : Type} [Group G] [AddCommGroup M] {c : G → G → M}
  {hc : ∀ x y z, c y z - c (x * y) z + c x (y * z) - c x y = 0}

include hc in
/-- A cocycle is constant on pairs whose first entry is the identity. -/
theorem one_left (z : G) : c 1 z = c 1 1 := by
  have := hc 1 1 z
  simp only [one_mul] at this
  rwa [sub_self, zero_add, sub_eq_zero] at this

include hc in
/-- A cocycle is constant on pairs whose second entry is the identity. -/
theorem one_right (x : G) : c x 1 = c 1 1 := by
  have := hc x 1 1
  simp only [mul_one] at this
  rw [sub_add_cancel, sub_eq_zero] at this
  exact this.symm

/-- Extensionality. -/
theorem ext' {a b : Ext c hc} (h1 : a.val = b.val) (h2 : a.elt = b.elt) : a = b := by
  cases a; cases b; subst h1; subst h2; rfl

instance : Mul (Ext c hc) := ⟨fun a b => ⟨a.val + b.val + c a.elt b.elt, a.elt * b.elt⟩⟩
instance : One (Ext c hc) := ⟨⟨-c 1 1, 1⟩⟩
instance : Inv (Ext c hc) := ⟨fun a => ⟨-a.val - c 1 1 - c a.elt⁻¹ a.elt, a.elt⁻¹⟩⟩

/-- The value of a product. -/
theorem val_mul (a b : Ext c hc) : (a * b).val = a.val + b.val + c a.elt b.elt := rfl

/-- The element under a product. -/
theorem elt_mul (a b : Ext c hc) : (a * b).elt = a.elt * b.elt := rfl

instance : Group (Ext c hc) where
  mul_assoc a b d := by
    refine ext' ?_ (mul_assoc _ _ _)
    have := hc a.elt b.elt d.elt
    simp only [val_mul, elt_mul]
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  one_mul a := ext' (by
    change -c 1 1 + a.val + c 1 a.elt = a.val
    rw [one_left (hc := hc) a.elt]; abel) (one_mul _)
  mul_one a := ext' (by
    change a.val + -c 1 1 + c a.elt 1 = a.val
    rw [one_right (hc := hc) a.elt]; abel) (mul_one _)
  inv_mul_cancel a := ext' (by
    change -a.val - c 1 1 - c a.elt⁻¹ a.elt + a.val + c a.elt⁻¹ a.elt = -c 1 1
    abel) (inv_mul_cancel _)

/-- The projection to the group. -/
def proj : Ext c hc →* G where
  toFun := elt
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The central copy of the coefficients. -/
def incl : Multiplicative M →* Ext c hc where
  toFun m := ⟨m.toAdd - c 1 1, 1⟩
  map_one' := ext' (by change (0 : M) - c 1 1 = -c 1 1; abel) rfl
  map_mul' m n := ext' (by
    change m.toAdd + n.toAdd - c 1 1 = m.toAdd - c 1 1 + (n.toAdd - c 1 1) + c 1 1
    abel) (one_mul 1).symm

/-- The coefficients are central. -/
theorem incl_comm (m : Multiplicative M) (a : Ext c hc) : incl m * a = a * incl m := by
  refine ext' ?_ ((one_mul _).trans (mul_one _).symm)
  change m.toAdd - c 1 1 + a.val + c 1 a.elt = a.val + (m.toAdd - c 1 1) + c a.elt 1
  rw [one_left (hc := hc) a.elt, one_right (hc := hc) a.elt]
  abel

/-- An element over the identity is in the central copy. -/
theorem eq_incl {a : Ext c hc} (h : a.elt = 1) :
    a = incl (Multiplicative.ofAdd (a.val + c 1 1)) := by
  refine ext' ?_ h
  change a.val = a.val + c 1 1 - c 1 1
  abel

end Ext

variable {M : Type} [AddCommGroup M] (c : (Multiplicative ℤ × Multiplicative ℤ) → (Multiplicative ℤ × Multiplicative ℤ) → M)

/-- Every cocycle on `ℤ²` is a multiple of `g₂ h₁` up to a coboundary. -/
theorem exists_eq_smul_add_coboundary
    (hc : ∀ x y z, c y z - c (x * y) z + c x (y * z) - c x y = 0) :
    ∃ (γ : M) (u : (Multiplicative ℤ × Multiplicative ℤ) → M), ∀ g h : (Multiplicative ℤ × Multiplicative ℤ),
      c g h = (g.2.toAdd * h.1.toAdd) • γ + (u (g * h) - u g - u h) := by
  let A : Ext c hc := ⟨0, (Multiplicative.ofAdd 1, 1)⟩
  let B : Ext c hc := ⟨0, (1, Multiplicative.ofAdd 1)⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Multiplicative M, B * A = Ext.incl γ * (A * B) := by
    refine ⟨Multiplicative.ofAdd ((B * A * (A * B)⁻¹).val + c 1 1), ?_⟩
    rw [← mul_inv_eq_iff_eq_mul]
    refine Ext.eq_incl ?_
    change Ext.proj (B * A * (A * B)⁻¹) = 1
    simp [mul_comm (Ext.proj B)]
  have hcent : ∀ (m : Multiplicative M) (a : Ext c hc), Commute (Ext.incl m) a := Ext.incl_comm
  have hconj : B * A * B⁻¹ = Ext.incl γ * A := by
    rw [hγ, mul_assoc, mul_assoc A, mul_inv_cancel, mul_one]
  have hpow : ∀ l : ℤ, B ^ l * A * (B ^ l)⁻¹ = Ext.incl γ ^ l * A := by
    intro l
    induction l using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, mul_inv_rev, show B ^ (n : ℤ) * B * A * (B⁻¹ * (B ^ (n : ℤ))⁻¹) =
        B ^ (n : ℤ) * (B * A * B⁻¹) * (B ^ (n : ℤ))⁻¹ by group, hconj, ← mul_assoc,
        ← ((hcent γ) (B ^ (n : ℤ))).eq, mul_assoc (Ext.incl γ), mul_assoc (Ext.incl γ), ih,
        ← mul_assoc, ← mul_self_zpow]
    | pred n ih =>
      have h1 : B⁻¹ * A * B = (Ext.incl γ)⁻¹ * A := by
        have : A = Ext.incl γ * (B⁻¹ * A * B) := by
          calc A = B⁻¹ * (B * A * B⁻¹) * B := by group
            _ = B⁻¹ * (Ext.incl γ * A) * B := by rw [hconj]
            _ = Ext.incl γ * (B⁻¹ * A * B) := by
              rw [← mul_assoc B⁻¹, ← (hcent γ B⁻¹).eq]; group
        exact eq_inv_mul_of_mul_eq this.symm
      rw [zpow_sub_one, mul_inv_rev, inv_inv, show B ^ (-(n : ℤ)) * B⁻¹ * A *
        (B * (B ^ (-(n : ℤ)))⁻¹) = B ^ (-(n : ℤ)) * (B⁻¹ * A * B) * (B ^ (-(n : ℤ)))⁻¹ by group,
        h1, ← mul_assoc, ← ((hcent γ) (B ^ (-(n : ℤ)))).inv_left.eq, mul_assoc (Ext.incl γ)⁻¹,
        mul_assoc (Ext.incl γ)⁻¹, ih, ← mul_assoc,
        ((Commute.refl (Ext.incl γ)).inv_left.zpow_right (-(n : ℤ))).eq, zpow_sub_one]
  have hswap : ∀ k l : ℤ, B ^ l * A ^ k = Ext.incl γ ^ (l * k) * (A ^ k * B ^ l) := by
    intro k l
    have := conj_zpow (i := k) (a := B ^ l) (b := A)
    rw [hpow, (((hcent γ) A).zpow_left l).mul_zpow, ← zpow_mul] at this
    rw [← mul_assoc, this, inv_mul_cancel_right]
  let s : (Multiplicative ℤ × Multiplicative ℤ) → Ext c hc := fun g => A ^ g.1.toAdd * B ^ g.2.toAdd
  have hs : ∀ g, (s g).elt = g := by
    intro g
    change Ext.proj (s g) = g
    simp only [s, map_mul, map_zpow]
    change (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ^ g.1.toAdd *
      ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ^ g.2.toAdd = g
    ext <;> simp
  refine ⟨Multiplicative.toAdd γ, fun g => (s g).val, fun g h => ?_⟩
  have hmul : s g * s h = Ext.incl γ ^ (g.2.toAdd * h.1.toAdd) * s (g * h) := by
    simp only [s, Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
    calc A ^ g.1.toAdd * B ^ g.2.toAdd * (A ^ h.1.toAdd * B ^ h.2.toAdd)
        = A ^ g.1.toAdd * (B ^ g.2.toAdd * A ^ h.1.toAdd) * B ^ h.2.toAdd := by group
      _ = _ := by
        rw [hswap, ← mul_assoc (A ^ g.1.toAdd), ← (((hcent γ) _).zpow_left _).eq]
        group
  have hv := congrArg Ext.val hmul
  rw [← map_zpow] at hv
  change (s g).val + (s h).val + c (s g).elt (s h).elt =
    (γ ^ (g.2.toAdd * h.1.toAdd)).toAdd - c 1 1 + (s (g * h)).val + c 1 (s (g * h)).elt at hv
  rw [hs, hs, hs] at hv
  rw [Ext.one_left (hc := hc) (g * h), toAdd_zpow] at hv
  beta_reduce
  rw [← sub_eq_zero] at hv ⊢
  rw [← hv]
  abel

/-- The pairing of two-chains with the cocycle `(g, h) ↦ g₂ h₁`. -/
noncomputable def pairing : ((Multiplicative ℤ × Multiplicative ℤ) × (Multiplicative ℤ × Multiplicative ℤ) →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun p => p.1.2.toAdd * p.2.1.toAdd

/-- A two-cycle of `ℤ²` on which the pairing vanishes is a boundary. -/
theorem mem_boundaries₂_of_pairing_eq_zero (z : cycles₂ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ))
    (hz : pairing z.1 = 0) : z.1 ∈ boundaries₂ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ) := by
  let q : ((Multiplicative ℤ × Multiplicative ℤ) × (Multiplicative ℤ × Multiplicative ℤ) →₀ ℤ) →ₗ[ℤ] ((Multiplicative ℤ × Multiplicative ℤ) × (Multiplicative ℤ × Multiplicative ℤ) →₀ ℤ) ⧸ boundaries₂ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ) :=
    Submodule.mkQ (boundaries₂ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ))
  obtain ⟨γ, u, hu⟩ := exists_eq_smul_add_coboundary (fun g h => q (single (g, h) 1))
    fun x y w => by
      have h0 : q (d₃₂ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ) (single (x, y, w) 1)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
      erw [d₃₂_trivial_single, map_sub, map_add, map_sub] at h0
      exact h0
  let U := Finsupp.linearCombination ℤ u
  have key : q = (LinearMap.toSpanSingleton ℤ _ γ) ∘ₗ pairing -
      U ∘ₗ (d₂₁ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ)).hom := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    obtain ⟨g, h⟩ := p
    refine (hu g h).trans ?_
    change _ = _ - U (d₂₁ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ) (single (g, h) 1))
    erw [d₂₁_single]
    simp [pairing, U, Rep.trivial]
    abel
  have hd : (d₂₁ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ)).hom z.1 = 0 := z.2
  have h1 := LinearMap.congr_fun key z.1
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply] at h1
  erw [hz, hd, map_zero, map_zero, sub_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).1 h1

end IntSquare

open IntSquare in
/-- An endomorphism of `ℤ²` under which the cocycle `g₂ h₁` changes by the coboundary of `v`
fixes second homology; with the sign `-1` it negates it. -/
theorem intSquare_mapCycles₂_comp (f : Multiplicative ℤ × Multiplicative ℤ →*
      Multiplicative ℤ × Multiplicative ℤ) (ε : ℤ) (v : Multiplicative ℤ × Multiplicative ℤ → ℤ)
    (hf : ∀ g h, (f g).2.toAdd * (f h).1.toAdd - ε * (g.2.toAdd * h.1.toAdd) =
      v (g * h) - v g - v h) :
    mapCycles₂ f (trivialResHom f) ≫ H2π (Rep.trivial ℤ _ ℤ) =
      ε • H2π (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ) := by
  ext z
  let V := Finsupp.linearCombination ℤ v
  have key : pairing ∘ₗ (chainsMap₂ f (trivialResHom f)).hom - ε • pairing =
      -(V ∘ₗ (d₂₁ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ)).hom) := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    obtain ⟨g, h⟩ := p
    change _ = -V (d₂₁ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ) (single (g, h) 1))
    erw [d₂₁_single]
    simp [pairing, V, trivialResHom, Rep.trivial]
    linarith [hf g h]
  have hd : (d₂₁ (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ)).hom z.1 = 0 := z.2
  have h1 := LinearMap.congr_fun key z.1
  rw [LinearMap.neg_apply, LinearMap.comp_apply] at h1
  erw [hd, map_zero, neg_zero] at h1
  have h2 : H2π (Rep.trivial ℤ _ ℤ) (mapCycles₂ f (trivialResHom f) z - ε • z) = 0 :=
    (H2π_eq_zero_iff _).2 (mem_boundaries₂_of_pairing_eq_zero _ (by
      rw [Submodule.coe_sub, SetLike.val_smul, map_sub, map_smul, coe_mapCycles₂]
      exact h1))
  rw [map_sub, map_zsmul, sub_eq_zero] at h2
  exact h2

open IntSquare in
/-- An endomorphism of `ℤ²` under which the cocycle `g₂ h₁` changes by a coboundary induces the
identity on second homology. -/
theorem intSquare_map_eq_id (f : Multiplicative ℤ × Multiplicative ℤ →*
      Multiplicative ℤ × Multiplicative ℤ) (v : Multiplicative ℤ × Multiplicative ℤ → ℤ)
    (hf : ∀ g h, (f g).2.toAdd * (f h).1.toAdd - g.2.toAdd * h.1.toAdd =
      v (g * h) - v g - v h) :
    map f (trivialResHom f) 2 =
      𝟙 (groupHomology (Rep.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ) ℤ) 2) := by
  rw [← mapCycles₂_comp_H2π_eq_iff,
    intSquare_mapCycles₂_comp f 1 v (by simpa using hf), one_smul]

end groupHomology
