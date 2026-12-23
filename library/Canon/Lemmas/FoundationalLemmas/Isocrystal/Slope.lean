import Canon.Lemmas.FoundationalLemmas.Isocrystal.SlopeSubspace

/-!
# Slope subspaces of isocrystals

Properties of `WittVector.Isocrystal.slopeSubspace`, whose definition asks for bounded orbits of
`p^{-r} Φ^s`:

* the standard isocrystal of slope `m` is its own part of slope `m`;
* a Tate twist by `n` lowers all slopes by `n`, and keeps the height;
* maps of isocrystals respect slope subspaces;
* the plane with Frobenius `(a, b) ↦ (p σ b, σ a)` is its own part of slope `1/2`.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {V : Type} [AddCommGroup V] [WittVector.Isocrystal p k V]

/-- `p^{-r} Φ^s`, written as an iterate. -/
theorem slopeOperator_apply (r : ℤ) (s : ℕ) (x : V) :
    WittVector.Isocrystal.slopeOperator p k V r s x =
      (p : K(p, k)) ^ (-r) • (⇑(Φ(p, k) : V ≃ᶠˡ[p, k] V))^[s] x := by
  rw [WittVector.Isocrystal.slopeOperator, Equiv.Perm.mul_apply, Equiv.Perm.coe_pow]
  rfl

/-- A vector fixed by `p^{-r} Φ^s` has slope `r / s`. -/
theorem mem_slopeSubspace_of_fixed (q : ℚ) {x : V}
    (h : WittVector.Isocrystal.slopeOperator p k V q.num q.den x = x) :
    x ∈ WittVector.Isocrystal.slopeSubspace p k V q := by
  let : Module (WittVector p k) V := Module.compHom V (algebraMap (WittVector p k) K(p, k))
  refine Submodule.subset_span ?_
  show (Submodule.span (WittVector p k) (Set.range fun n : ℤ =>
    (WittVector.Isocrystal.slopeOperator p k V q.num q.den ^ n) x)).FG
  simp only [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h, Set.range_const]
  exact Submodule.fg_span_singleton x

/-- The standard isocrystal of slope `m` has slope subspace the whole space at `m`. -/
theorem slopeSubspace_standard_self (m : ℤ) :
    WittVector.Isocrystal.slopeSubspace p k (StandardOneDimIsocrystal p k m) m = ⊤ := by
  refine top_unique fun x _ => ?_
  have hx : x = @id K(p, k) x • @id (StandardOneDimIsocrystal p k m) (1 : K(p, k)) :=
    (mul_one (@id K(p, k) x)).symm
  rw [hx]
  refine Submodule.smul_mem _ _ (mem_slopeSubspace_of_fixed _ ?_)
  rw [slopeOperator_apply, Rat.den_intCast, Rat.num_intCast, Function.iterate_one,
    StandardOneDimIsocrystal.frobenius_apply]
  change (p : K(p, k)) ^ (-m) * ((p : K(p, k)) ^ m * φ(p, k) 1) = 1
  rw [map_one, mul_one, ← zpow_add₀ (FractionRing.p_nonzero p k), neg_add_cancel, zpow_zero]

variable (p k) in
/-- A plane with the Frobenius `(a, b) ↦ (p σ b, σ a)`, of slope one half. -/
def HalfSlope : Type := K(p, k) × K(p, k)

/-- The additive group of the plane. -/
instance : AddCommGroup (HalfSlope p k) := inferInstanceAs (AddCommGroup (K(p, k) × K(p, k)))

/-- The vector space structure of the plane. -/
instance : Module K(p, k) (HalfSlope p k) :=
  inferInstanceAs (Module K(p, k) (K(p, k) × K(p, k)))

/-- The plane of slope one half as an isocrystal. -/
instance : WittVector.Isocrystal p k (HalfSlope p k) :=
  { (inferInstance : Module K(p, k) (HalfSlope p k)) with
    frob :=
      { toFun := fun x => ((p : K(p, k)) * φ(p, k) x.2, φ(p, k) x.1)
        invFun := fun y => ((FractionRing.frobenius p k).symm y.2,
          (FractionRing.frobenius p k).symm ((p : K(p, k))⁻¹ * y.1))
        map_add' := fun x y => Prod.ext ((congrArg _ (map_add _ x.2 y.2)).trans (mul_add _ _ _))
          (map_add _ x.1 y.1)
        map_smul' := fun c x => Prod.ext
          ((congrArg _ (map_mul _ c x.2)).trans (mul_left_comm _ _ _)) (map_mul _ c x.1)
        left_inv := fun x => Prod.ext ((FractionRing.frobenius p k).symm_apply_apply x.1)
          ((congrArg _ (inv_mul_cancel_left₀ (FractionRing.p_nonzero p k) _)).trans
            ((FractionRing.frobenius p k).symm_apply_apply x.2))
        right_inv := fun y => Prod.ext
          ((congrArg _ ((FractionRing.frobenius p k).apply_symm_apply _)).trans
            (mul_inv_cancel_left₀ (FractionRing.p_nonzero p k) _))
          ((FractionRing.frobenius p k).apply_symm_apply y.2) } }

/-- The plane of slope one half is its own part of slope one half. -/
theorem slopeSubspace_halfSlope :
    WittVector.Isocrystal.slopeSubspace p k (HalfSlope p k) (1 / 2) = ⊤ := by
  refine top_unique fun x _ => ?_
  have hfix : ∀ a b : K(p, k), φ(p, k) a = a → φ(p, k) b = b →
      (show HalfSlope p k from (a, b)) ∈
        WittVector.Isocrystal.slopeSubspace p k (HalfSlope p k) (1 / 2) := by
    intro a b ha hb
    refine mem_slopeSubspace_of_fixed _ ?_
    rw [slopeOperator_apply, show ((1 : ℚ) / 2).den = 2 by norm_num,
      show ((1 : ℚ) / 2).num = 1 by norm_num]
    change (p : K(p, k)) ^ (-1 : ℤ) •
      (((p : K(p, k)) * φ(p, k) (φ(p, k) a), φ(p, k) ((p : K(p, k)) * φ(p, k) b)) :
        K(p, k) × K(p, k)) = (a, b)
    rw [map_mul, map_natCast, ha, ha, hb, hb, zpow_neg_one]
    exact Prod.ext (inv_mul_cancel_left₀ (FractionRing.p_nonzero p k) a)
      (inv_mul_cancel_left₀ (FractionRing.p_nonzero p k) b)
  have hx : ∀ y : K(p, k) × K(p, k), y = y.1 • (1, 0) + y.2 • (0, 1) := fun y => by
    ext <;> simp
  exact (congrArg (· ∈ WittVector.Isocrystal.slopeSubspace p k (HalfSlope p k) (1 / 2))
    (hx x)).mpr (Submodule.add_mem _ (Submodule.smul_mem _ _ (hfix 1 0 (map_one _) (map_zero _)))
      (Submodule.smul_mem _ _ (hfix 0 1 (map_zero _) (map_one _))))

/-- In the twist `V(n)`, the operator `p^{-r} Φ^s` is `p^{-(r + s n)} Φ^s` of `V`. -/
theorem slopeOperator_tateTwist (n r : ℤ) (s : ℕ) :
    WittVector.Isocrystal.slopeOperator p k (WittVector.Isocrystal.TateTwist n V) r s =
      (WittVector.Isocrystal.slopeOperator p k V (r + s * n) s : Equiv.Perm V) := by
  have h : ∀ (s : ℕ) (x : V),
      (⇑(Φ(p, k) : WittVector.Isocrystal.TateTwist n V ≃ᶠˡ[p, k] _))^[s] x =
        ((p : K(p, k)) ^ (-(s * n)) • (⇑(Φ(p, k) : V ≃ᶠˡ[p, k] V))^[s] x : V) := by
    intro s x
    induction s with
    | zero => simp
    | succ i hi =>
      rw [Function.iterate_succ_apply', hi, Function.iterate_succ_apply']
      change (p : K(p, k)) ^ (-n) • (Φ(p, k) : V ≃ᶠˡ[p, k] V) _ = _
      rw [LinearEquiv.map_smulₛₗ, map_zpow₀, map_natCast, smul_smul,
        ← zpow_add₀ (FractionRing.p_nonzero p k)]
      push_cast
      ring_nf
  refine Equiv.ext fun x => ?_
  refine (slopeOperator_apply (V := WittVector.Isocrystal.TateTwist n V) r s x).trans
    (Eq.trans ?_ (slopeOperator_apply (V := V) _ s x).symm)
  refine (congrArg (fun y : V => (p : K(p, k)) ^ (-r) • y) (h s x)).trans ?_
  rw [smul_smul, ← zpow_add₀ (FractionRing.p_nonzero p k)]
  ring_nf

/-- The Tate twist by `n` lowers slopes by `n`: `V(n)_q = V_{q + n}`. -/
theorem slopeSubspace_tateTwist (n : ℤ) (q : ℚ) :
    WittVector.Isocrystal.slopeSubspace p k (WittVector.Isocrystal.TateTwist n V) q =
      (WittVector.Isocrystal.slopeSubspace p k V (q + n) : Submodule K(p, k) V) := by
  have hnum : (q + n).num = q.num + q.den * n := by
    have h := Rat.mul_den_eq_num (q + n)
    rw [Rat.add_intCast_den, add_mul, Rat.mul_den_eq_num] at h
    exact_mod_cast (by rw [← h]; ring : ((q + n).num : ℚ) = q.num + q.den * n)
  simp only [WittVector.Isocrystal.slopeSubspace, slopeOperator_tateTwist, Rat.add_intCast_den,
    hnum]
  rfl

/-- The twist `V(n)` has the height of `V`. -/
theorem height_tateTwist (n : ℤ) :
    WittVector.Isocrystal.height p k (WittVector.Isocrystal.TateTwist n V) =
      WittVector.Isocrystal.height p k V :=
  rfl

/-- The covariant convention: `E_0(1)`, the module of `μ_{p^∞}`, has slope `-1` and not `1`. -/
theorem slopeSubspace_tateTwist_one_standard_zero :
    WittVector.Isocrystal.slopeSubspace p k
        (WittVector.Isocrystal.TateTwist 1 (StandardOneDimIsocrystal p k 0)) (-1) = ⊤ ∧
      WittVector.Isocrystal.slopeSubspace p k
        (WittVector.Isocrystal.TateTwist 1 (StandardOneDimIsocrystal p k 0)) 1 = ⊥ := by
  rw [slopeSubspace_tateTwist, slopeSubspace_tateTwist]
  refine ⟨?_, slopeSubspace_standardOneDim_eq_bot p k 0 _ (by norm_num)⟩
  rw [show ((-1 : ℚ) + ((1 : ℤ) : ℚ)) = ((0 : ℤ) : ℚ) by norm_num]
  exact slopeSubspace_standard_self 0

/-- A map of isocrystals carries each slope subspace into the one of the same slope. -/
theorem map_mem_slopeSubspace {V' : Type} [AddCommGroup V'] [WittVector.Isocrystal p k V']
    (f : WittVector.IsocrystalHom p k V V') (q : ℚ) {x : V}
    (hx : x ∈ WittVector.Isocrystal.slopeSubspace p k V q) :
    f.toLinearMap x ∈ WittVector.Isocrystal.slopeSubspace p k V' q := by
  set A := WittVector.Isocrystal.slopeOperator p k V q.num q.den
  set B := WittVector.Isocrystal.slopeOperator p k V' q.num q.den
  have hA : ∀ y, B (f.toLinearMap y) = f.toLinearMap (A y) := fun y => by
    rw [slopeOperator_apply, slopeOperator_apply, map_smul]
    exact congrArg (fun z => (p : K(p, k)) ^ (-q.num) • z)
      ((Function.Semiconj.iterate_right (fun z => (f.frob_equivariant z).symm) q.den) y).symm
  have hZ : ∀ (n : ℤ) (y : V), (B ^ n) (f.toLinearMap y) = f.toLinearMap ((A ^ n) y) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact fun y => rfl
    | succ i hi =>
      intro y
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hA, hi]
    | pred i hi =>
      intro y
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hi]
      refine congrArg _ ?_
      rw [Equiv.Perm.inv_eq_iff_eq, hA, ← Equiv.Perm.mul_apply, mul_inv_cancel,
        Equiv.Perm.one_apply]
  let : Module (WittVector p k) V := Module.compHom _ (algebraMap (WittVector p k) K(p, k))
  let : Module (WittVector p k) V' := Module.compHom _ (algebraMap (WittVector p k) K(p, k))
  let g : V →ₗ[WittVector p k] V' :=
    { toFun := f.toLinearMap
      map_add' := map_add _
      map_smul' := fun w y => f.toLinearMap.map_smul (algebraMap (WittVector p k) K(p, k) w) y }
  refine (Submodule.span_le.2 ?_ : _ ≤ Submodule.comap f.toLinearMap
    (WittVector.Isocrystal.slopeSubspace p k V' q)) hx
  intro v hv
  refine Submodule.subset_span ?_
  change (Submodule.span (WittVector p k) _).FG
  have hr : Set.range (fun n : ℤ => (B ^ n) (f.toLinearMap v)) =
      g '' Set.range (fun n : ℤ => (A ^ n) v) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun n => hZ n v)
  rw [hr, Submodule.span_image]
  exact Submodule.FG.map _ hv

end FoundationalLemmas.Isocrystal
