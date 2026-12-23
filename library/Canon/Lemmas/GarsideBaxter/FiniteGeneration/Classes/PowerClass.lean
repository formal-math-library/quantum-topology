import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.MemberClass
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Pushout

/-!
# The class of a member from a power of an element of a commutative algebra

`L` acts by derivations on a commutative algebra `S` of characteristic `p`, commuting with a
derivation `D`, and the first terms of a two step extension lie in `S` with differential `D`.
If the members of the family are `X ^ p - X'` with `X ^ p b = X' b`, then the element
`b ^ (p - 1) * D b` lifts a class whose spliced pushforward is the class of the member `i`,
pushed out along `-(X i b) ^ p`, as soon as the pushforward kills the other `(X m b) ^ p`.

## Main statements

* `GarsideBaxter.FiniteGeneration.memberClass_comp_eq_spliced_pow`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits CentralRegular
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable {k L B S : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Ring B] [Algebra k B]
  [CommRing S] [Algebra k S]

/-- The value of the representation on a quotient. -/
theorem quotientRep_apply (π : UniversalEnvelopingAlgebra k L →ₐ[k] B) (J : ModuleCat.{u} B)
    (x : L) (v : J) : quotientRep π J x v = π (UniversalEnvelopingAlgebra.ι k x) • v := by
  rw [← lift_quotientRep, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- A power of the representation on a quotient. -/
theorem quotientRep_pow_apply (π : UniversalEnvelopingAlgebra k L →ₐ[k] B) (J : ModuleCat.{u} B)
    (x : L) (n : ℕ) (v : J) :
    (quotientRep π J x ^ n) v = π (UniversalEnvelopingAlgebra.ι k x ^ n) • v := by
  rw [← lift_quotientRep, map_pow, UniversalEnvelopingAlgebra.lift_ι_apply]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {f : ι → Subalgebra.center k (UniversalEnvelopingAlgebra k L)}
  {π : UniversalEnvelopingAlgebra k L →ₐ[k] B} (hreg : IsRegularFamily f)
  (hπ : IsQuotientBy f π Finset.univ) {X : ModuleCat.{u} B} (g : ModuleCat.of B B ⟶ X) [Epi g]
  {W J₀ Z J₁ Y : ModuleCat.{u} B}
  {f₁ : W ⟶ J₀} {g₁ : J₀ ⟶ Z} {w₁ : f₁ ≫ g₁ = 0}
  {f₂ : Z ⟶ J₁} {g₂ : J₁ ⟶ Y} {w₂ : f₂ ≫ g₂ = 0}

include hπ in
/-- **The spliced class of `b ^ (p - 1) * D b` is the class of the member `i`.** -/
theorem memberClass_comp_eq_spliced_pow (p : ℕ) [Fact p.Prime] [CharP S p]
    (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact) (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact)
    (ρ : L →ₗ⁅k⁆ Derivation k S S) (D : Derivation k S S) (b : S)
    (hD : ∀ x, D (ρ x b) = ρ x (D b))
    (e e' : ι → L) (hf : ∀ m, (f m : UniversalEnvelopingAlgebra k L) =
      UniversalEnvelopingAlgebra.ι k (e m) ^ p - UniversalEnvelopingAlgebra.ι k (e' m))
    (he : ∀ m, (derivationEnd ρ (e m) ^ p) b = ρ (e' m) b)
    (i₀ : J₀ →ₗ[k] S) (hi₀ : Function.Injective i₀)
    (hρ₀ : ∀ x v, i₀ (π (UniversalEnvelopingAlgebra.ι k x) • v) = ρ x (i₀ v))
    (i₁ : J₁ →ₗ[k] S) (hi₁ : Function.Injective i₁)
    (hρ₁ : ∀ x v, i₁ (π (UniversalEnvelopingAlgebra.ι k x) • v) = ρ x (i₁ v))
    (hd : ∀ v, i₁ (f₂ (g₁ v)) = D (i₀ v))
    (hmem : ∀ x, powCocycle ρ p b x ∈ LinearMap.range i₀)
    (hε : ∀ a, g (π a) = 0 → UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ Module.End k k) a 1 = 0)
    (j : J₁) (hj₁ : i₁ j = b ^ (p - 1) * D b) (u : X ⟶ Y) (hj : g₂ j = u (g (1 : B)))
    {W' : ModuleCat.{u} B} (θ : W ⟶ W') (c : ι → W) (hc : ∀ m, i₀ (f₁ (c m)) = ρ (e m) b ^ p)
    (i : ι) (hθ : ∀ m, m ≠ i → θ (c m) = 0) (w : X ⟶ W') (hw : w (g (1 : B)) = -θ (c i)) :
    (memberClass g hreg hπ (Finset.mem_univ i)).comp (Ext.mk₀ w) (add_zero 2) =
      (Ext.mk₀ u).comp ((h₂.extClass.comp h₁.extClass (rfl : 1 + 1 = 2)).comp (Ext.mk₀ θ)
        (add_zero 2)) (zero_add 2) := by
  choose φ hφ using hmem
  let h₀ : L →ₗ[k] J₀ :=
    { toFun := φ
      map_add' := fun x y => hi₀ (by rw [map_add i₀, hφ, hφ, hφ, map_add])
      map_smul' := fun r x => hi₀ (by rw [map_smul i₀, hφ, hφ, RingHom.id_apply, map_smul]) }
  have hh₀ : ∀ x, i₀ (h₀ x) = powCocycle ρ p b x := hφ
  have hh : ∀ x y, quotientRep π J₀ x (h₀ y) - quotientRep π J₀ y (h₀ x) = h₀ ⁅x, y⁆ := fun x y =>
    hi₀ (by
      rw [map_sub, quotientRep_apply, quotientRep_apply, hρ₀, hρ₀, hh₀, hh₀, hh₀]
      exact powCocycle_sub ρ p b x y)
  obtain ⟨J', f', g', q, w', h', hfq, hqg, hclass⟩ := exists_pushout h₁ θ
  have hq : ∀ v, g' (q v) = g₁ v := fun v => ConcreteCategory.congr_hom hqg v
  have hqf : ∀ v, f' (θ v) = q (f₁ v) := fun v => (ConcreteCategory.congr_hom hfq v).symm
  let h : L →ₗ[k] J' := (q.hom.restrictScalars k).comp h₀
  have hh' : ∀ x y, quotientRep π J' x (h y) - quotientRep π J' y (h x) = h ⁅x, y⁆ := fun x y => by
    show _ = q (h₀ ⁅x, y⁆)
    rw [← hh, map_sub, quotientRep_apply, quotientRep_apply, quotientRep_apply, quotientRep_apply,
      map_smul, map_smul]
    rfl
  have hval : ∀ m, UniversalEnvelopingAlgebra.lift k (cocycleExtension (quotientRep π J') h hh')
      (f m) (0, 1) = (-f' (θ (c m)), 0) := by
    intro m
    have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
    have hpow := lift_cocycleExtension_pow_succ hh' (e m) (p - 1)
    rw [hp] at hpow
    rw [hf, map_sub, LinearMap.sub_apply, hpow, UniversalEnvelopingAlgebra.lift_ι_apply,
      cocycleExtension_apply]
    refine Prod.ext ?_ (sub_zero 0)
    show (quotientRep π J' (e m) ^ (p - 1)) (q (h₀ (e m))) -
      (quotientRep π J' (e' m) 0 + (1 : k) • q (h₀ (e' m))) = -f' (θ (c m))
    rw [map_zero, zero_add, one_smul, quotientRep_pow_apply, hqf, ← map_smul q.hom, ← map_sub,
      ← map_neg q.hom]
    refine congrArg q (hi₀ ?_)
    rw [map_sub, map_neg, hh₀, hc]
    have hsmul : ∀ (n : ℕ) (v : J₀), i₀ (π (UniversalEnvelopingAlgebra.ι k (e m) ^ n) • v) =
        (derivationEnd ρ (e m) ^ n) (i₀ v) := fun n => by
      induction n with
      | zero => intro v; rw [pow_zero, map_one, one_smul, pow_zero, Module.End.one_apply]
      | succ n ih =>
        intro v
        rw [pow_succ', map_mul, mul_smul, hρ₀, ih, pow_succ', Module.End.mul_apply]
        rfl
    rw [hsmul, hh₀, derivationEnd_pow_pred_powCocycle, he]
    show _ - b ^ (p - 1) * ρ (e' m) b = _
    ring
  have hΦ : ∀ x, f₂ (g' (h x)) = π (UniversalEnvelopingAlgebra.ι k x) • j := fun x => by
    show f₂ (g' (q (h₀ x))) = _
    refine hi₁ ?_
    rw [hq, hd, hh₀, hρ₁, hj₁]
    show D (b ^ (p - 1) * ρ x b) = ρ x (b ^ (p - 1) * D b)
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hD]
    ring
  have key := memberClass_comp_eq_spliced hreg hπ g h' h₂ u hh' hε j hj hΦ i
    (fun m hm => by rw [hval, hθ m hm, map_zero, neg_zero]; rfl) w
    (by rw [hval, hw, map_neg])
  rw [key, ← hclass]
  exact congrArg (fun t => (Ext.mk₀ u).comp t (zero_add 2))
    (Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega)).symm

end GarsideBaxter.FiniteGeneration
