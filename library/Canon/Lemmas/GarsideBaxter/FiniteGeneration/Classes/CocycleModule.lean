import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.Derivation.Lie
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.DerivationPower

/-!
# The extension of a module by a one-cocycle

A representation `ρ` of a Lie algebra `L` on `M` and a linear map `h : L → M` with
`ρ X (h Y) - ρ Y (h X) = h [X, Y]` give a representation on `M × k`, hence a module over the
enveloping algebra: an extension of the trivial module by `M`.

For derivations of a commutative algebra of characteristic `p`, a fixed element `b` gives the
cocycle `h X = b ^ (p - 1) * X b`, and `X ^ p` sends `(0, 1)` to `b ^ (p-1) * X^p b - (X b) ^ p`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.cocycleExtension`: the representation on `M × k`.
* `GarsideBaxter.FiniteGeneration.powCocycle`: the cocycle of an element.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
variable {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A linear map intertwining two representations intertwines their lifts to the enveloping
algebra. -/
theorem lift_apply_map (ρ : L →ₗ⁅k⁆ Module.End k M) (σ : L →ₗ⁅k⁆ Module.End k N) (f : M →ₗ[k] N)
    (hf : ∀ X m, f (ρ X m) = σ X (f m)) (a : UniversalEnvelopingAlgebra k L) (m : M) :
    f (UniversalEnvelopingAlgebra.lift k ρ a m) = UniversalEnvelopingAlgebra.lift k σ a (f m) := by
  let S : Subalgebra k (Module.End k M × Module.End k N) :=
    { carrier := {q | ∀ m, f (q.1 m) = q.2 (f m)}
      mul_mem' := fun {q r} hq hr m => by
        show f (q.1 (r.1 m)) = q.2 (r.2 (f m))
        rw [hq, hr]
      add_mem' := fun {q r} hq hr m => by
        show f (q.1 m + r.1 m) = q.2 (f m) + r.2 (f m)
        rw [map_add, hq, hr]
      algebraMap_mem' := fun c m => map_smul f c m }
  let F := UniversalEnvelopingAlgebra.lift k
    (show L →ₗ⁅k⁆ S from
      { toFun := fun X => ⟨(ρ X, σ X), hf X⟩
        map_add' := fun X Y => Subtype.ext (Prod.ext (map_add ρ X Y) (map_add σ X Y))
        map_smul' := fun c X => Subtype.ext (Prod.ext (map_smul ρ c X) (map_smul σ c X))
        map_lie' := fun {X Y} => Subtype.ext (Prod.ext (LieHom.map_lie ρ X Y)
          (LieHom.map_lie σ X Y)) })
  have hρ : ((AlgHom.fst k (Module.End k M) (Module.End k N)).comp S.val).comp F =
      UniversalEnvelopingAlgebra.lift k ρ := by
    refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun X => ?_)
    simp [F]
  have hσ : ((AlgHom.snd k (Module.End k M) (Module.End k N)).comp S.val).comp F =
      UniversalEnvelopingAlgebra.lift k σ := by
    refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun X => ?_)
    simp [F]
  rw [← hρ, ← hσ]
  exact (F a).2 m

variable (ρ : L →ₗ⁅k⁆ Module.End k M) (h : L →ₗ[k] M)

/-- The representation on `M × k` extending `ρ` by the cocycle `h`. -/
def cocycleExtension (hh : ∀ X Y, ρ X (h Y) - ρ Y (h X) = h ⁅X, Y⁆) :
    L →ₗ⁅k⁆ Module.End k (M × k) where
  toFun X := (LinearMap.inl k M k).comp ((ρ X).coprod (LinearMap.toSpanSingleton k M (h X)))
  map_add' X Y := by
    refine LinearMap.ext fun q => Prod.ext ?_ (add_zero 0).symm
    show ρ (X + Y) q.1 + q.2 • h (X + Y) = ρ X q.1 + q.2 • h X + (ρ Y q.1 + q.2 • h Y)
    rw [map_add, LinearMap.add_apply, map_add, smul_add]
    abel
  map_smul' c X := by
    refine LinearMap.ext fun q => Prod.ext ?_ (mul_zero c).symm
    show ρ (c • X) q.1 + q.2 • h (c • X) = c • (ρ X q.1 + q.2 • h X)
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_add, smul_comm]
  map_lie' {X Y} := by
    refine LinearMap.ext fun q => Prod.ext ?_ (sub_zero 0).symm
    show ρ ⁅X, Y⁆ q.1 + q.2 • h ⁅X, Y⁆ =
      ρ X (ρ Y q.1 + q.2 • h Y) + (0 : k) • h X - (ρ Y (ρ X q.1 + q.2 • h X) + (0 : k) • h Y)
    rw [LieHom.map_lie, ← hh, zero_smul, zero_smul, add_zero, add_zero, map_add, map_add,
      map_smul, map_smul, smul_sub, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply]
    abel

variable {ρ h} (hh : ∀ X Y, ρ X (h Y) - ρ Y (h X) = h ⁅X, Y⁆)

/-- The value of the extended representation. -/
theorem cocycleExtension_apply (X : L) (q : M × k) :
    cocycleExtension ρ h hh X q = (ρ X q.1 + q.2 • h X, 0) :=
  rfl

/-- On `M` the enveloping algebra acts through `ρ`. -/
theorem lift_cocycleExtension_inl (a : UniversalEnvelopingAlgebra k L) (m : M) :
    UniversalEnvelopingAlgebra.lift k (cocycleExtension ρ h hh) a (m, 0) =
      (UniversalEnvelopingAlgebra.lift k ρ a m, 0) :=
  (lift_apply_map ρ (cocycleExtension ρ h hh) (LinearMap.inl k M k)
    (fun X x => by simp [cocycleExtension_apply]) a m).symm

/-- On the quotient `k` the enveloping algebra acts through the augmentation. -/
theorem lift_cocycleExtension_snd (a : UniversalEnvelopingAlgebra k L) (q : M × k) :
    (UniversalEnvelopingAlgebra.lift k (cocycleExtension ρ h hh) a q).2 =
      UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ Module.End k k) a q.2 :=
  lift_apply_map (cocycleExtension ρ h hh) 0 (LinearMap.snd k M k) (fun _ _ => rfl) a q

/-- A power of `X` on `(0, 1)`. -/
theorem lift_cocycleExtension_pow_succ (X : L) (n : ℕ) :
    UniversalEnvelopingAlgebra.lift k (cocycleExtension ρ h hh)
        (UniversalEnvelopingAlgebra.ι k X ^ (n + 1)) (0, 1) = ((ρ X ^ n) (h X), 0) := by
  rw [pow_succ, map_mul, map_pow, UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply,
    cocycleExtension_apply]
  show (cocycleExtension ρ h hh X ^ n) (ρ X 0 + (1 : k) • h X, (0 : k)) = _
  rw [map_zero, zero_add, one_smul]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (cocycleExtension ρ h hh X), pow_succ' (ρ X), Module.End.mul_apply,
      Module.End.mul_apply, ih, cocycleExtension_apply, zero_smul, add_zero]

section Derivation

variable {S : Type*} [CommRing S] [Algebra k S] (ρ : L →ₗ⁅k⁆ Derivation k S S) (p : ℕ) (b : S)

/-- An action by derivations as an action by linear maps. -/
def derivationEnd : L →ₗ⁅k⁆ Module.End k S where
  toFun X := (ρ X).toLinearMap
  map_add' X Y := LinearMap.ext fun s => DFunLike.congr_fun (map_add ρ X Y) s
  map_smul' c X := LinearMap.ext fun s => DFunLike.congr_fun (map_smul ρ c X) s
  map_lie' {X Y} := LinearMap.ext fun s =>
    (DFunLike.congr_fun (LieHom.map_lie ρ X Y) s).trans (Derivation.commutator_apply s)

/-- The cocycle of an element of a commutative algebra on which `L` acts by derivations. -/
def powCocycle : L →ₗ[k] S where
  toFun X := b ^ (p - 1) * ρ X b
  map_add' X Y := by rw [map_add, Derivation.add_apply, mul_add]
  map_smul' c X := by rw [map_smul, Derivation.smul_apply, mul_smul_comm]; rfl

/-- `powCocycle` is a cocycle. -/
theorem powCocycle_sub (X Y : L) :
    derivationEnd ρ X (powCocycle ρ p b Y) - derivationEnd ρ Y (powCocycle ρ p b X) =
      powCocycle ρ p b ⁅X, Y⁆ := by
  show ρ X (powCocycle ρ p b Y) - ρ Y (powCocycle ρ p b X) = _
  simp only [powCocycle, LinearMap.coe_mk, AddHom.coe_mk, LieHom.map_lie,
    Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul]
  ring

/-- The `p`th power of `X` on the new vector. -/
theorem derivationEnd_pow_pred_powCocycle [Fact p.Prime] [CharP S p] (X : L) :
    (derivationEnd ρ X ^ (p - 1)) (powCocycle ρ p b X) =
      b ^ (p - 1) * (derivationEnd ρ X ^ p) b - ρ X b ^ p := by
  rw [Module.End.coe_pow, Module.End.coe_pow]
  exact iterate_pred_pow_mul (ρ X) p b

end Derivation

end GarsideBaxter.FiniteGeneration
