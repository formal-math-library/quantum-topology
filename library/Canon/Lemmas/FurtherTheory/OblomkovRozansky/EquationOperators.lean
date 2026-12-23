import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CochainMaps
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Equation
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.RegularCharacter
import Canon.Lemmas.OblomkovRozansky.CharacterTwist
import Canon.MatrixFactorization.Equivariant.Group

/-!
# Operators over the zeros of an equation

Cochains restrict to the zeros of an equation.  Operators on the zeros extend to the larger space,
and an operator whose values vanish on the zeros is divisible by the equation, in one way.

## Main definitions

* `FurtherTheory.Equation.res`: the restriction of cochains.

## Main results

* `FurtherTheory.Equation.exists_lift`: the extension of operators.
* `FurtherTheory.Equation.exists_div`: the division by the equation.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory.Equation

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}
  (E : Equation Z S) {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

/-! ### Restriction -/

/-- The restriction of cochains to the zeros. -/
def res : S.cochains W →ₗ[ℂ] Z.cochains W :=
  (pullForm (fun _ => 1) E.toFun LinearMap.id).restrict fun _ =>
    pullForm_mem_cochains E.regular _ _

@[simp] theorem coe_res (m : S.cochains W) (T : Finset (Root n ℓ)) (z : Z.Point) :
    (E.res m).1 T z = m.1 T (E.toFun z) := by
  show (∏ _ ∈ T, (1 : ℂ)) • m.1 T (E.toFun z) = _
  rw [Finset.prod_const_one, one_smul]

theorem res_ceC (hρ : IsRationalRep R₀ ρ) (m : S.cochains W) :
    E.res (ceC hρ m) = ceC hρ (E.res m) := by
  refine Subtype.ext ?_
  have h := pullForm_ceOn (L := LinearMap.id) (κ := fun _ => 1) (θ := fun _ => 1) (c := 1) hρ hρ
    E.regular (fun _ => (one_mul 1).symm) (fun _ _ _ _ => rfl)
    (fun a t z => by rw [one_mul, E.map_smul]) (fun a t w => by rw [one_mul]; rfl) Finset.univ m.2
  exact h.trans (one_smul ℂ _)

/-- The equation, as a regular function. -/
def fn : S.ring :=
  ⟨E.eqn, E.eqn_mem⟩

theorem res_mulC_fn (m : S.cochains W) : E.res (mulC E.fn m) = 0 :=
  Subtype.ext (funext fun T => funext fun z => by
    rw [coe_res, coe_mulC]
    exact (congrArg (· • _) (E.eqn_toFun z)).trans (zero_smul ℂ _))

/-- The restriction commutes with fields that correspond to each other. -/
theorem res_actC {f : S.Field W W'} (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W')
    {g : Z.Field W W'} (hg : ∀ T w, (fun z => g T z w) ∈ regularMaps Z.ring W')
    (h : ∀ T z, g T z = f T (E.toFun z)) (m : S.cochains W) :
    E.res (actC σ σ' f hf m) = actC σ σ' g hg (E.res m) := by
  refine Subtype.ext ?_
  have h := act_pullForm (σ := σ) (σ' := σ') (σ₁ := σ) (σ₂ := σ') (f := f) (f' := g)
    (φ := E.toFun) (κ := fun _ => 1) (b := 1) (L := LinearMap.id) (L' := LinearMap.id)
    (fun _ => rfl) (fun _ => rfl) (fun T u w => by simp [h]) m.1
  exact (h.trans (one_smul ℂ _)).symm

/-! ### Extension -/

section Extension

variable {f : Z.Point → W} (hf : f ∈ regularMaps Z.ring W)

theorem comp_mem_ring (hf : f ∈ regularMaps Z.ring W) (φ : Module.Dual ℂ W) :
    (fun z => φ (f z)) ∈ Z.ring :=
  regularMaps_complex.1 (linearMap_comp_mem_regularMaps φ hf)

include hf in
theorem exists_liftMap : ∃ g ∈ regularMaps S.ring W, ∀ (φ : Module.Dual ℂ W)
    (h : (fun z => φ (f z)) ∈ Z.ring) z, φ (g z) = (E.lift ⟨_, h⟩).1 z := by
  refine (regularMaps_induction (P := fun f => f ∈ regularMaps Z.ring W ∧
    ∃ g ∈ regularMaps S.ring W, ∀ (φ : Module.Dual ℂ W) (h : (fun z => φ (f z)) ∈ Z.ring) z,
      φ (g z) = (E.lift ⟨_, h⟩).1 z) hf (fun a ha w => ?_) fun f f' hf hf' => ?_).2
  · refine ⟨smul_vec_mem_regularMaps ha w, _, smul_vec_mem_regularMaps (E.lift ⟨a, ha⟩).2 w,
      fun φ h z => ?_⟩
    have e : (⟨_, h⟩ : Z.ring) = φ w • ⟨a, ha⟩ :=
      Subtype.ext (funext fun z => by simp [mul_comm])
    rw [e, _root_.map_smul, _root_.map_smul, smul_eq_mul, mul_comm]
    rfl
  · obtain ⟨hf, g, hg, e⟩ := hf
    obtain ⟨hf', g', hg', e'⟩ := hf'
    refine ⟨add_mem hf hf', g + g', add_mem hg hg', fun φ h z => ?_⟩
    have e₀ : (⟨_, h⟩ : Z.ring) = ⟨_, comp_mem_ring hf φ⟩ + ⟨_, comp_mem_ring hf' φ⟩ :=
      Subtype.ext (funext fun z => map_add φ (f z) (f' z))
    rw [e₀, map_add, Pi.add_apply, map_add, e, e']
    rfl

/-- A regular map on the zeros, extended to the larger space. -/
def liftMap : S.Point → W :=
  (E.exists_liftMap hf).choose

theorem liftMap_mem : E.liftMap hf ∈ regularMaps S.ring W :=
  (E.exists_liftMap hf).choose_spec.1

theorem dual_liftMap (φ : Module.Dual ℂ W) (z : S.Point) :
    φ (E.liftMap hf z) = (E.lift ⟨_, comp_mem_ring hf φ⟩).1 z :=
  (E.exists_liftMap hf).choose_spec.2 φ _ z

theorem eq_of_dual {w w' : W} (h : ∀ φ : Module.Dual ℂ W, φ w = φ w') : w = w' :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by rw [map_sub, h, sub_self])

/-- A map is extended before or after a linear map. -/
theorem map_liftMap (L : W →ₗ[ℂ] W') {g : Z.Point → W'} (hg : g ∈ regularMaps Z.ring W')
    (h : ∀ z, g z = L (f z)) (z : S.Point) : L (E.liftMap hf z) = E.liftMap hg z :=
  eq_of_dual fun φ => by
    rw [dual_liftMap, show φ (L (E.liftMap hf z)) = (φ ∘ₗ L) (E.liftMap hf z) from rfl,
      dual_liftMap]
    exact congrArg (fun a => (E.lift a).1 z) (Subtype.ext (funext fun z => congrArg φ (h z).symm))

theorem liftMap_toFun (z : Z.Point) : E.liftMap hf (E.toFun z) = f z :=
  eq_of_dual fun φ => by rw [dual_liftMap, E.lift_toFun]

theorem liftMap_add {f' : Z.Point → W} (hf' : f' ∈ regularMaps Z.ring W) (z : S.Point) :
    E.liftMap (add_mem hf hf') z = E.liftMap hf z + E.liftMap hf' z :=
  eq_of_dual fun φ => by
    have e : (⟨_, comp_mem_ring (add_mem hf hf') φ⟩ : Z.ring) =
        ⟨_, comp_mem_ring hf φ⟩ + ⟨_, comp_mem_ring hf' φ⟩ :=
      Subtype.ext (funext fun z => map_add φ (f z) (f' z))
    rw [dual_liftMap, map_add, dual_liftMap, dual_liftMap, e, map_add]
    rfl

theorem liftMap_smul (s : StrongGroup G n ℓ) {g : Z.Point → W} (hg : g ∈ regularMaps Z.ring W)
    (h : ∀ z, g z = f (strongIncl G n ℓ s • z)) (z : S.Point) :
    E.liftMap hg z = E.liftMap hf (strongIncl G n ℓ s • z) :=
  eq_of_dual fun φ => by
    rw [dual_liftMap, dual_liftMap]
    exact E.lift_smul s _ _ (fun z => congrArg φ (h z)) z

theorem liftMap_eq_zero (h : ∀ z, f z = 0) (z : S.Point) : E.liftMap hf z = 0 :=
  (E.map_liftMap (W := W) (W' := W) hf 0 hf h z).symm

/-- The extension has its values where the map has them. -/
theorem liftMap_mem_of_forall {V : Submodule ℂ W} (h : ∀ z, f z ∈ V) (z : S.Point) :
    E.liftMap hf z ∈ V :=
  (Submodule.Quotient.mk_eq_zero V).1
    ((E.map_liftMap hf V.mkQ (linearMap_comp_mem_regularMaps V.mkQ hf) (fun _ => rfl) z).trans
      (E.liftMap_eq_zero _ (fun z => (Submodule.Quotient.mk_eq_zero V).2 (h z)) z))

end Extension

/-- A field of operators on the zeros, extended to the larger space. -/
def liftField (f : Z.Field W W') (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps Z.ring W') :
    S.Field W W' := fun T z =>
  { toFun := fun w => E.liftMap (hf T w) z
    map_add' := fun w w' => (E.map_liftMap (hf T (w + w')) LinearMap.id
      (add_mem (hf T w) (hf T w')) (fun z => (map_add (f T z) w w').symm) z).trans
        (E.liftMap_add _ _ z)
    map_smul' := fun c w => (E.map_liftMap (hf T w) (c • LinearMap.id) _
      (fun z => _root_.map_smul (f T z) c w) z).symm }

variable {E} in
theorem isHomogeneousFor_liftField {f : Z.Field W W'} (hf : IsHomogeneousFor Z ⊤ ρ σ ρ' σ' p f) :
    IsHomogeneousFor S ⊤ ρ σ ρ' σ' p (E.liftField f hf.regular) where
  regular T w := E.liftMap_mem (hf.regular T w)
  parity T z w := by
    have h := linearMap_comp_mem_regularMaps σ' (hf.regular T w)
    exact (E.map_liftMap (hf.regular T w) σ' h (fun _ => rfl) z).trans
      (E.map_liftMap (hf.regular T (σ w)) ((-1 : ℂ) ^ (p + T.card) • LinearMap.id) h
        (fun z => hf.parity T z w) z).symm
  equivariant s hs T z w := by
    have h := linearMap_comp_mem_regularMaps (((monomialWeight G T s : ℂ) *
      (s.2.2.2 : ℂ) ^ p) • ρ' (strongIncl G n ℓ s)) (hf.regular T w)
    exact (E.liftMap_smul (hf.regular T _) s h (fun z => (hf.equivariant s hs T z w).symm) z).symm.trans
      (E.map_liftMap (hf.regular T w) _ h (fun _ => rfl) z).symm

theorem liftField_toFun (f : Z.Field W W') (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps Z.ring W')
    (T : Finset (Root n ℓ)) (z : Z.Point) : E.liftField f hf T (E.toFun z) = f T z :=
  LinearMap.ext fun w => E.liftMap_toFun (hf T w) z

/-- Operators on the zeros extend. -/
theorem exists_lift (h : IsParityRep R₀ ρ σ) (h' : IsParityRep R₀ ρ' σ')
    {A : Z.cochains W →ₗ[ℂ] Z.cochains W'} (hA : IsFormMap ⊤ p ρ σ ρ' σ' A) :
    ∃ B : S.cochains W →ₗ[ℂ] S.cochains W', IsFormMap ⊤ p ρ σ ρ' σ' B ∧
      ∀ m, E.res (B m) = A (E.res m) := by
  obtain ⟨f, hf, e⟩ := hA.exists_field h h'
  refine ⟨_, isFormMap_actC h h' (isHomogeneousFor_liftField (E := E) hf), fun m => ?_⟩
  rw [E.res_actC _ hf.regular fun T z => (E.liftField_toFun f hf.regular T z).symm]
  exact Subtype.ext (e (E.res m))

/-! ### Division -/

theorem mulC_fn_injective : Function.Injective (mulC E.fn : Module.End ℂ (S.cochains W)) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm =>
    Subtype.ext (funext fun T => funext fun z => ?_)
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  refine congrFun (E.eq_zero (fun z => φ (m.1 T z)) (regularMaps_complex.1
    (linearMap_comp_mem_regularMaps φ (m.2 T))) fun z => ?_) z
  have := congrArg φ (congrFun (congrFun (congrArg Subtype.val hm) T) z)
  rw [coe_mulC, _root_.map_smul] at this
  exact this.trans (map_zero φ)

/-- A regular map that vanishes on the zeros is divisible by the equation. -/
theorem exists_eq_smul {f : S.Point → W} (hf : f ∈ regularMaps S.ring W)
    (h : ∀ z, f (E.toFun z) = 0) : ∃ g ∈ regularMaps S.ring W, ∀ z, f z = E.eqn z • g z := by
  have key : ∃ hf : (fun z => f (E.toFun z)) ∈ regularMaps Z.ring W,
      ∃ g ∈ regularMaps S.ring W, ∀ z, f z - E.liftMap hf z = E.eqn z • g z := by
    refine regularMaps_induction (P := fun f =>
      ∃ hf : (fun z => f (E.toFun z)) ∈ regularMaps Z.ring W,
        ∃ g ∈ regularMaps S.ring W, ∀ z, f z - E.liftMap hf z = E.eqn z • g z) hf
      (fun a ha w => ?_) fun f f' hf hf' => ?_
    · let r : Z.ring := ⟨_, E.regular a ha⟩
      obtain ⟨b, hb, e⟩ := E.exists_eq_mul (a - (E.lift r).1) (sub_mem ha (E.lift r).2) fun z => by
        rw [Pi.sub_apply, E.lift_toFun, sub_self]
      refine ⟨smul_vec_mem_regularMaps r.2 w, _, smul_vec_mem_regularMaps hb w, fun z => ?_⟩
      rw [← mul_smul, ← e, Pi.sub_apply, sub_smul]
      congr 1
      exact (E.map_liftMap (regularMaps_complex.2 r.2) (LinearMap.toSpanSingleton ℂ W w) _
        (fun _ => rfl) z).symm.trans
          (congrArg (· • w) (E.dual_liftMap (regularMaps_complex.2 r.2) LinearMap.id z))
    · obtain ⟨hf, g, hg, e⟩ := hf
      obtain ⟨hf', g', hg', e'⟩ := hf'
      refine ⟨add_mem hf hf', g + g', add_mem hg hg', fun z => ?_⟩
      rw [Pi.add_apply, Pi.add_apply, smul_add, ← e, ← e']
      refine (congrArg (f z + f' z - ·) (E.liftMap_add hf hf' z)).trans ?_
      abel
  obtain ⟨hf, g, hg, e⟩ := key
  exact ⟨g, hg, fun z => by rw [← e, E.liftMap_eq_zero hf h, sub_zero]⟩

theorem exists_mulC_fn_eq (m : S.cochains W) (h : E.res m = 0) : ∃ m', mulC E.fn m' = m := by
  have h' : ∀ T, ∃ g ∈ regularMaps S.ring W, ∀ z, m.1 T z = E.eqn z • g z := fun T =>
    E.exists_eq_smul (m.2 T) fun z => by
      rw [← coe_res, h]
      rfl
  choose g hg e using h'
  exact ⟨⟨g, hg⟩, Subtype.ext (funext fun T => funext fun z => (e T z).symm)⟩

/-- An operator whose values vanish on the zeros is divisible by the equation. -/
theorem exists_div (A : S.cochains W →ₗ[ℂ] S.cochains W') (hA : ∀ m, E.res (A m) = 0) :
    ∃ B : S.cochains W →ₗ[ℂ] S.cochains W', ∀ m, mulC E.fn (B m) = A m := by
  choose b hb using fun m => E.exists_mulC_fn_eq (A m) (hA m)
  exact ⟨{ toFun := b
           map_add' := fun m m' => E.mulC_fn_injective (by simp [hb])
           map_smul' := fun c m => E.mulC_fn_injective (by simp [hb]) }, hb⟩

/-! ### The line of the equation -/

/-- The character of the equation, in degree `-1`. -/
def twist : EquivGroup G n ℓ →* ℂˣ where
  toFun h := E.character h * h.2.2.2⁻¹
  map_one' := by simp
  map_mul' g h := by simp [mul_comm, mul_left_comm, mul_assoc]

theorem twist_apply (h : EquivGroup G n ℓ) : E.twist h = E.character h * h.2.2.2⁻¹ :=
  rfl

theorem twist_mem : (fun h => (E.twist h : ℂ)) ∈ equivGroupRing R₀ n ℓ := by
  simp only [twist_apply, Units.val_mul, Units.val_inv_eq_inv_val]
  exact mul_mem E.character_mem (Algebra.subset_adjoin (Or.inr (by simp)))

/-- The character of the generator of the Koszul complex of the equation. -/
def line : TwistCharacter R₀ n ℓ where
  char := E.twist⁻¹
  regular := by
    convert inv_mem_equivGroupRing S.regular_inv E.twist_mem using 1
    funext h
    rw [MonoidHom.inv_apply, map_inv]
  rootSubgroup_eq_one a t := by
    rw [MonoidHom.inv_apply, character_rootSubgroup E.twist_mem, inv_one]

section Division

variable {E} {B : S.cochains W →ₗ[ℂ] S.cochains W'}

theorem mulC_extC (g : S.ring) (a : Root n ℓ) (m : S.cochains W) :
    mulC g (extC a m) = extC a (mulC g m) :=
  Subtype.ext (funext fun T => funext fun z => by
    rw [coe_mulC, coe_extC, coe_extC, ext_coeff, ext_coeff]
    split_ifs
    · rw [coe_mulC, smul_comm]
    · rw [smul_zero])

theorem signC_extC (a : Root n ℓ) (m : S.cochains W) :
    signC σ (extC a m) = -extC a (signC σ m) :=
  Subtype.ext (funext fun T => funext fun z => by
    rw [coe_signC, coe_extC, Forms.totalSign, ext_coeff]
    show _ = -(Forms.ext a (Forms.totalSign σ m.1) T z)
    rw [ext_coeff]
    split_ifs with h
    · rw [Forms.totalSign, ← Finset.card_erase_add_one h, pow_succ, _root_.map_smul]
      module
    · simp)

theorem mulC_signC (g : S.ring) (m : S.cochains W) :
    mulC g (signC σ m) = signC σ (mulC g m) :=
  Subtype.ext (funext fun T => funext fun z => by
    simp [Forms.totalSign, smul_comm (g.1 z)])

theorem weightC_mulC_fn (s : StrongGroup G n ℓ) (m : S.cochains W) :
    weightC ρ s (mulC E.fn m) =
      ((E.character (strongIncl G n ℓ s))⁻¹ : ℂ) • mulC E.fn (weightC ρ s m) :=
  Subtype.ext (funext fun T => funext fun z => by
    have h : E.fn.1 ((strongIncl G n ℓ s)⁻¹ • z) =
        (E.character (strongIncl G n ℓ s) : ℂ)⁻¹ * E.fn.1 z := by
      refine (E.eqn_smul _ z).trans ?_
      rw [map_inv, Units.val_inv_eq_inv_val]
      rfl
    rw [coe_weightC, coe_mulC, h, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, coe_mulC,
      coe_weightC, _root_.map_smul]
    module)

variable (hB : IsFormMap ⊤ p ρ σ ρ' σ' (mulC E.fn ∘ₗ B))
include hB

theorem div_extC (a : Root n ℓ) (m : S.cochains W) :
    B (extC a m) = (-1 : ℂ) ^ p • extC a (B m) :=
  E.mulC_fn_injective (by
    rw [_root_.map_smul, mulC_extC]
    exact hB.map_ext a m)

theorem div_mulC (g : S.ring) (m : S.cochains W) : B (mulC g m) = mulC g (B m) :=
  E.mulC_fn_injective ((hB.map_mul g m).trans (Subtype.ext (funext fun _ => funext fun _ =>
    smul_comm _ _ _)))

theorem div_signC (m : S.cochains W) : B (signC σ m) = (-1 : ℂ) ^ p • signC σ' (B m) :=
  E.mulC_fn_injective (by
    rw [_root_.map_smul, mulC_signC]
    exact hB.map_sign m)

theorem div_weightC (s : StrongGroup G n ℓ) (m : S.cochains W) : B (weightC ρ s m) =
    ((s.2.2.2 : ℂ) ^ p * (E.character (strongIncl G n ℓ s) : ℂ)⁻¹) • weightC ρ' s (B m) :=
  E.mulC_fn_injective (by
    have h := hB.map_weight s trivial m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weightC_mulC_fn, smul_smul] at h
    rw [h, _root_.map_smul])

omit hB in
theorem signC_signC (hσ : ∀ w, σ (σ w) = w) (m : S.cochains W) : signC σ (signC σ m) = m :=
  Subtype.ext (funext fun T => funext fun z => by
    simp only [coe_signC, Forms.totalSign, _root_.map_smul, hσ, smul_smul, ← mul_pow]
    simp)

omit hB in
theorem signC_neg (m : S.cochains W) : signC (-σ) m = -signC σ m :=
  Subtype.ext (funext fun T => funext fun z => by
    simp [Forms.totalSign])

omit hB in
theorem weightC_line (s : StrongGroup G n ℓ) (m : S.cochains W) :
    weightC (twistRep E.line ρ) s m =
      ((E.character (strongIncl G n ℓ s) : ℂ)⁻¹ * (s.2.2.2 : ℂ)) • weightC ρ s m :=
  Subtype.ext (funext fun T => funext fun z => by
    have h : (E.line.char (strongIncl G n ℓ s) : ℂ) =
        (E.character (strongIncl G n ℓ s) : ℂ)⁻¹ * (s.2.2.2 : ℂ) := by
      show (((E.character (strongIncl G n ℓ s) * s.2.2.2⁻¹)⁻¹ : ℂˣ) : ℂ) = _
      simp [mul_comm]
    rw [coe_weightC, twistRep_apply, h, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      coe_weightC, smul_comm])

omit hB in
theorem signC_weightC (h : ∀ g w, σ (ρ g w) = ρ g (σ w)) (s : StrongGroup G n ℓ)
    (m : S.cochains W) : signC σ (weightC ρ s m) = weightC ρ s (signC σ m) :=
  Subtype.ext (funext fun T => funext fun z => by
    simp only [coe_signC, Forms.totalSign, coe_weightC, _root_.map_smul, h]
    exact smul_comm _ _ _)

/-- The quotient of an operator by the equation, with values in the line of the equation. -/
theorem isFormMap_signC_comp (h' : IsParityRep R₀ ρ' σ') :
    IsFormMap ⊤ (p - 1) ρ σ (twistRep E.line ρ') (-σ') (signC σ' ∘ₗ B) where
  map_ext a m := by
    rw [LinearMap.comp_apply, div_extC hB, _root_.map_smul, signC_extC,
      zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0), LinearMap.comp_apply]
    norm_num
    module
  map_mul g m := by
    rw [LinearMap.comp_apply, div_mulC hB, ← mulC_signC, LinearMap.comp_apply]
  map_sign m := by
    rw [LinearMap.comp_apply, div_signC hB, _root_.map_smul, signC_neg,
      zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0), LinearMap.comp_apply]
    norm_num
  map_weight s _ m := by
    rw [LinearMap.comp_apply, div_weightC hB, _root_.map_smul, weightC_line,
      signC_weightC h'.sign_rep, smul_smul, zpow_sub_one₀ (Units.ne_zero s.2.2.2),
      LinearMap.comp_apply]
    congr 1
    field_simp

end Division

/-- The quotient of an operator by the equation, from the line of the equation. -/
theorem isFormMap_comp_signC {B : S.cochains W →ₗ[ℂ] S.cochains W'} (h : IsParityRep R₀ ρ σ)
    (hB : IsFormMap ⊤ p (twistRep E.line ρ) (-σ) ρ' σ' (mulC E.fn ∘ₗ B)) :
    IsFormMap ⊤ (p - 1) ρ σ ρ' σ' (B ∘ₗ signC σ) where
  map_ext a m := by
    rw [LinearMap.comp_apply, signC_extC, map_neg, div_extC hB,
      zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0), LinearMap.comp_apply]
    norm_num
    module
  map_mul g m := by
    rw [LinearMap.comp_apply, ← mulC_signC, div_mulC hB, LinearMap.comp_apply]
  map_sign m := by
    have e := div_signC hB (signC σ m)
    rw [signC_neg, map_neg] at e
    rw [LinearMap.comp_apply, ← neg_neg (B _), e, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
      LinearMap.comp_apply]
    norm_num
    module
  map_weight s _ m := by
    have e := div_weightC hB s (signC σ m)
    rw [weightC_line, _root_.map_smul, ← signC_weightC h.sign_rep] at e
    rw [LinearMap.comp_apply, LinearMap.comp_apply, zpow_sub_one₀ (Units.ne_zero s.2.2.2)]
    have h₁ : (E.character (strongIncl G n ℓ s) : ℂ) ≠ 0 := Units.ne_zero _
    have h₂ : (s.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
    have e' := congrArg (((E.character (strongIncl G n ℓ s) : ℂ) * (s.2.2.2 : ℂ)⁻¹) • ·) e
    simp only [smul_smul] at e'
    rw [show (E.character (strongIncl G n ℓ s) : ℂ) * (s.2.2.2 : ℂ)⁻¹ *
      ((E.character (strongIncl G n ℓ s) : ℂ)⁻¹ * (s.2.2.2 : ℂ)) = 1 by field_simp, one_smul] at e'
    rw [e']
    congr 1
    field_simp

end FurtherTheory.Equation
