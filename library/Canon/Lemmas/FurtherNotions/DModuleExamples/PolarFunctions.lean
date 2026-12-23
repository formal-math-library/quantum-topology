import Canon.Lemmas.FurtherNotions.DModuleExamples.DerivedTensorUnit
import Canon.Lemmas.FurtherNotions.DModuleExamples.PolarModule

/-!
# Functions with poles

For a function `f` on a scheme the functions with poles along the zeros of `f` form a D-module. Its
stalks are the localisations at `f` of the local rings, so they are flat. If some derivative of `f`
is `1`, the inverse of `f` generates it.

## Main results

* `ClassicalLanglands.isLocalizedModule_polar`, `ClassicalLanglands.flat_stalk_polarFunctions`
* `ClassicalLanglands.isZero_tensorOverFunctions`
* `ClassicalLanglands.isZero_of_inverse_eq_zero`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry TensorProduct

open ClassicalLanglands.DerivedTensor (moduleGerm)

open SatakePackage.LanglandsSatake

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {f : Γ(X.left, ⊤)}
  {U : X.left.Opens} {x : X.left}

/-- The germ of a function with poles. -/
def polarGerm (hx : x ∈ U) :
    Γ(X.left, X.left.basicOpen f ⊓ U) →+
      ↑(TopCat.Presheaf.stalk (polarFunctions X f).val.presheaf x) :=
  AddMonoidHom.mk' (fun s => moduleGerm (polarFunctions X f).val U x hx s) fun s t =>
    map_add (moduleGerm (polarFunctions X f).val U x hx) s t

theorem exists_polarGerm (t : ↑(TopCat.Presheaf.stalk (polarFunctions X f).val.presheaf x)) :
    ∃ (U : X.left.Opens) (hx : x ∈ U) (s : Γ(X.left, X.left.basicOpen f ⊓ U)),
      polarGerm hx s = t := by
  obtain ⟨U, hx, s, h⟩ := TopCat.Presheaf.exists_germ_eq (polarFunctions X f).val.presheaf t
  exact ⟨U, hx, s, h⟩

theorem smul_polarGerm (hx : x ∈ U) (g : Γ(X.left, U)) (s : Γ(X.left, X.left.basicOpen f ⊓ U)) :
    X.left.presheaf.germ U x hx g • polarGerm hx s =
      polarGerm hx (restrictSections X inf_le_right g * s) :=
  germ_smul_moduleGerm (polarFunctions X f) hx g s

theorem polarGerm_restrict {V : X.left.Opens} (h : V ≤ U) (hx : x ∈ V)
    (s : Γ(X.left, X.left.basicOpen f ⊓ U)) :
    polarGerm hx (restrictSections X (inf_le_inf_left _ h) s) = polarGerm (h hx) s :=
  DerivedTensor.moduleGerm_res (M := (polarFunctions X f).val) h hx s

theorem exists_restrict_polar_eq_zero {hx : x ∈ U} {s : Γ(X.left, X.left.basicOpen f ⊓ U)}
    (hs : polarGerm hx s = 0) :
    ∃ (V : X.left.Opens) (h : V ≤ U), x ∈ V ∧ IsAffineOpen V ∧
      restrictSections X (inf_le_inf_left (X.left.basicOpen f) h) s = 0 := by
  obtain ⟨V, hxV, i, j, e⟩ := TopCat.Presheaf.germ_eq (polarFunctions X f).val.presheaf x hx hx s 0
    (hs.trans (map_zero (polarGerm hx)).symm)
  obtain ⟨W, hW, hxW, h⟩ := exists_isAffineOpen_mem_and_subset hxV
  have h' : W ≤ V := h
  have e' : restrictSections X (inf_le_inf_left (X.left.basicOpen f) i.le) s = 0 :=
    e.trans (map_zero ((polarFunctions X f).val.presheaf.map j.op).hom)
  refine ⟨W, h'.trans i.le, hxW, hW, ?_⟩
  rw [← restrictSections_restrictSections X (inf_le_inf_left _ i.le) (inf_le_inf_left _ h'), e',
    map_zero]

variable (U) in
theorem isUnit_restrict_polar :
    IsUnit (restrictSections X (le_top : X.left.basicOpen f ⊓ U ≤ ⊤) f) := by
  have h := X.left.toRingedSpace.isUnit_res_basicOpen f
  rw [← restrictSections_restrictSections X (le_top : X.left.basicOpen f ≤ ⊤) inf_le_left]
  exact h.map _

variable (f x) in
/-- The function `f` acts bijectively on the germs of functions with poles there. -/
theorem bijective_smul_polar :
    Function.Bijective fun t : ↑(TopCat.Presheaf.stalk (polarFunctions X f).val.presheaf x) =>
      X.left.presheaf.germ ⊤ x (Opens.mem_top x) f • t := by
  have key : ∀ (U : X.left.Opens) (hx : x ∈ U) (s : Γ(X.left, X.left.basicOpen f ⊓ U)),
      X.left.presheaf.germ ⊤ x (Opens.mem_top x) f • polarGerm hx s =
        polarGerm hx (restrictSections X (le_top : X.left.basicOpen f ⊓ U ≤ ⊤) f * s) := by
    intro U hx s
    rw [← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE le_top) x hx f]
    refine (smul_polarGerm hx _ s).trans ?_
    rw [show X.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f = restrictSections X le_top f
      from rfl, restrictSections_restrictSections]
  constructor
  · refine (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom _
      (X.left.presheaf.germ ⊤ x (Opens.mem_top x) f))).2 fun t ht => ?_
    obtain ⟨U, hx, s, rfl⟩ := exists_polarGerm t
    obtain ⟨V, h, hxV, -, e⟩ := exists_restrict_polar_eq_zero ((key U hx s).symm.trans ht)
    rw [map_mul, restrictSections_restrictSections] at e
    rw [← polarGerm_restrict h hxV, (isUnit_restrict_polar V).mul_right_eq_zero.1 e, map_zero]
  · intro t
    obtain ⟨U, hx, s, rfl⟩ := exists_polarGerm t
    obtain ⟨v, hv⟩ := isUnit_restrict_polar (f := f) U
    refine ⟨polarGerm hx (↑v⁻¹ * s), (key U hx _).trans (congrArg _ ?_)⟩
    rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]

variable (f x) in
/-- The germ of the function `1`. -/
def polarOne : ↑(TopCat.Presheaf.stalk (polarFunctions X f).val.presheaf x) :=
  polarGerm (U := ⊤) (Opens.mem_top x) 1

theorem smul_polarOne (hx : x ∈ U) (g : Γ(X.left, U)) :
    X.left.presheaf.germ U x hx g • polarOne f x =
      polarGerm hx (restrictSections X inf_le_right g) := by
  rw [polarOne, ← polarGerm_restrict (le_top : U ≤ ⊤) hx, map_one, smul_polarGerm, mul_one]

theorem isLocalization_polar (hU : IsAffineOpen U) :
    @IsLocalization.Away _ _ (restrictSections X (le_top : U ≤ ⊤) f)
      Γ(X.left, X.left.basicOpen f ⊓ U) _
      (restrictSections X (inf_le_right : X.left.basicOpen f ⊓ U ≤ U)).toRingHom.toAlgebra :=
  hU.isLocalization_of_eq_basicOpen _ (homOfLE inf_le_right)
    ((inf_comm _ _).trans (X.left.basicOpen_res f (homOfLE le_top).op).symm)

variable (f x) in
/-- The germs of functions with poles are the localisation of the germs of functions. -/
theorem isLocalizedModule_polar :
    IsLocalizedModule (Submonoid.powers (X.left.presheaf.germ ⊤ x (Opens.mem_top x) f))
      (LinearMap.toSpanSingleton (X.left.presheaf.stalk x) _ (polarOne f x)) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow _ ?_
    exact (Module.End.isUnit_iff _).2 (bijective_smul_polar f x)
  surj t := by
    obtain ⟨U₀, hx₀, s₀, rfl⟩ := exists_polarGerm t
    obtain ⟨U, hU, hx, h⟩ := exists_isAffineOpen_mem_and_subset hx₀
    let _ := (restrictSections X (inf_le_right : X.left.basicOpen f ⊓ U ≤ U)).toRingHom.toAlgebra
    have := isLocalization_polar (f := f) hU
    obtain ⟨⟨a, _, n, rfl⟩, e⟩ := IsLocalization.surj
      (Submonoid.powers (restrictSections X (le_top : U ≤ ⊤) f))
      (restrictSections X (inf_le_inf_left (X.left.basicOpen f) h) s₀)
    refine ⟨⟨X.left.presheaf.germ U x hx a, _, n, rfl⟩, ?_⟩
    refine Eq.trans ?_ (smul_polarOne hx a).symm
    rw [← polarGerm_restrict h hx]
    have e' := (mul_comm _ _).trans e
    change X.left.presheaf.germ ⊤ x (Opens.mem_top x) f ^ n • polarGerm hx _ =
      polarGerm hx (restrictSections X inf_le_right a)
    change _ = restrictSections X inf_le_right a at e'
    rw [← e', ← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE le_top) x hx f, ← map_pow]
    exact smul_polarGerm hx _ _
  exists_of_eq {r₁ r₂} h := by
    rw [← sub_eq_zero, ← map_sub] at h
    obtain ⟨U, hx, g, hg⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf (r₁ - r₂)
    rw [← hg] at h
    obtain ⟨V, hV, hxV, hV', e⟩ := exists_restrict_polar_eq_zero ((smul_polarOne hx g).symm.trans h)
    let _ := (restrictSections X (inf_le_right : X.left.basicOpen f ⊓ V ≤ V)).toRingHom.toAlgebra
    have := isLocalization_polar (f := f) hV'
    rw [restrictSections_restrictSections,
      ← restrictSections_restrictSections X hV inf_le_right] at e
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (restrictSections X (le_top : V ≤ ⊤) f)) _ _).1 e
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    rw [← sub_eq_zero, ← smul_sub]
    change X.left.presheaf.germ ⊤ x (Opens.mem_top x) f ^ n * (r₁ - r₂) = 0
    rw [← hg, ← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE le_top) x hxV f, ← map_pow,
      ← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE hV) x hxV g, ← map_mul]
    exact (congrArg _ hn).trans (map_zero _)

variable (f x) in
/-- The germs of functions with poles are flat over the germs of functions. -/
theorem flat_stalk_polarFunctions : Module.Flat (X.left.presheaf.stalk x)
    ↑(TopCat.Presheaf.stalk (polarFunctions X f).val.presheaf x) := by
  let S := Submonoid.powers (X.left.presheaf.germ ⊤ x (Opens.mem_top x) f)
  have := isLocalizedModule_polar f x
  have := IsLocalization.flat (Localization S) S
  exact Module.Flat.of_linearEquiv (IsLocalizedModule.linearEquiv S
    (LinearMap.toSpanSingleton (X.left.presheaf.stalk x) _ (polarOne f x))
    (Algebra.linearMap (X.left.presheaf.stalk x) (Localization S)))

variable (f) in
/-- Some power of `f` kills each germ of the module. -/
def IsTorsionAlong (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ∀ (x : X.left) (t : ↑(TopCat.Presheaf.stalk M.val.presheaf x)),
    ∃ n : ℕ, X.left.presheaf.germ ⊤ x (Opens.mem_top x) f ^ n • t = 0

variable (f) in
/-- The function `f` acts surjectively on the germs of the module. -/
def IsDivisibleAlong (N : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ∀ x : X.left, Function.Surjective fun t : ↑(TopCat.Presheaf.stalk N.val.presheaf x) =>
    X.left.presheaf.germ ⊤ x (Opens.mem_top x) f • t

variable (X f) in
theorem isDivisibleAlong_polarFunctions : IsDivisibleAlong f (polarFunctions X f) :=
  fun x => (bijective_smul_polar f x).2

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Quotients of torsion modules are torsion modules. -/
theorem IsTorsionAlong.of_epi (hM : IsTorsionAlong f M) (φ : M ⟶ N) [Epi φ] :
    IsTorsionAlong f N := fun x t => by
  obtain ⟨b, rfl⟩ : ∃ b, stalkLinearMap φ x b = t := (AddCommGrpCat.epi_iff_surjective
    ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).map φ)).1 inferInstance t
  obtain ⟨n, hn⟩ := hM x b
  exact ⟨n, ((stalkLinearMap φ x).map_smul _ b).symm.trans
    ((congrArg (stalkLinearMap φ x) hn).trans (map_zero _))⟩

/-- Quotients of divisible modules are divisible. -/
theorem IsDivisibleAlong.of_epi (hM : IsDivisibleAlong f M) (φ : M ⟶ N) [Epi φ] :
    IsDivisibleAlong f N := fun x t => by
  obtain ⟨b, rfl⟩ : ∃ b, stalkLinearMap φ x b = t := (AddCommGrpCat.epi_iff_surjective
    ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).map φ)).1 inferInstance t
  obtain ⟨c, rfl⟩ := hM x b
  exact ⟨stalkLinearMap φ x c, ((stalkLinearMap φ x).map_smul _ c).symm⟩

/-- The tensor product of a torsion module with a divisible one vanishes. -/
theorem isZero_tensorOverFunctions [CharZero k] [Smooth X.hom] (hM : IsTorsionAlong f M)
    (hN : IsDivisibleAlong f N) : IsZero (tensorOverFunctions M N) := by
  refine SheafOfModules.isZero_of_stalkAb _ fun x => ?_
  have h : ∀ t : StalkProduct M N x, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | add a b ha hb => rw [ha, hb, add_zero]
    | tmul a b =>
      obtain ⟨n, hn⟩ := hM x a
      obtain ⟨c, rfl⟩ : ∃ c, X.left.presheaf.germ ⊤ x (Opens.mem_top x) f ^ n • c = b := by
        clear hn
        induction n generalizing b with
        | zero => exact ⟨b, by rw [pow_zero, one_smul]⟩
        | succ n ih =>
          obtain ⟨b, rfl⟩ := hN x b
          obtain ⟨c, rfl⟩ := ih b
          exact ⟨c, by rw [pow_succ', mul_smul]⟩
      rw [← TensorProduct.smul_tmul, hn, TensorProduct.zero_tmul]
  have : Subsingleton (StalkProduct M N x) := ⟨fun a b => (h a).trans (h b).symm⟩
  have : Subsingleton ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj
      (tensorOverFunctions M N)) := (tensorStalkEquiv M N x).symm.injective.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

section Generation

variable {θ : differentialOperatorsOn X ⊤} (hθ : IsVectorField θ)
  (hf : θ.1 ⟨⊤, le_rfl⟩ f = 1) {v : Γ(X.left, X.left.basicOpen f ⊓ ⊤)}
  (hv : restrictSections X le_top f * v = 1)

include hθ hf hv in
/-- The derivatives of the inverse of `f`. -/
theorem apply_inverse_pow (n : ℕ) :
    θ.1 ⟨X.left.basicOpen f ⊓ ⊤, le_top⟩ (v ^ (n + 1)) = -((n + 1 : ℕ) : k) • v ^ (n + 2) := by
  let d := θ.1 ⟨X.left.basicOpen f ⊓ ⊤, le_top⟩
  have hd : ∀ a b, d (a * b) = a * d b + b * d a := hθ ⟨_, le_top⟩
  have h₁ : d 1 = 0 := by simpa using hd 1 1
  have hf' : d (restrictSections X le_top f) = 1 := by
    rw [show d (restrictSections X le_top f) = restrictSections X le_top (θ.1 ⟨⊤, le_rfl⟩ f) from
      (θ.2.1 ⟨⊤, le_rfl⟩ ⟨_, le_top⟩ le_top f).symm, hf, map_one]
  have h₂ : d v = -v ^ 2 := by
    have h := hd (restrictSections X le_top f) v
    rw [hv, h₁, hf', mul_one] at h
    have h' := congrArg (v * ·) h
    simp only [mul_zero, mul_add, ← mul_assoc, mul_comm v (restrictSections X le_top f), hv,
      one_mul] at h'
    rw [pow_two]
    exact eq_neg_of_add_eq_zero_left h'.symm
  change d (v ^ (n + 1)) = _
  induction n with
  | zero => simpa using h₂
  | succ n ih =>
    rw [pow_succ, hd, ih, h₂, mul_smul_comm, mul_neg, ← pow_add, ← pow_succ', Nat.cast_succ (n + 1)]
    module

include hθ hf hv in
/-- **The functions with poles are generated by the inverse of `f`**, as a D-module: a quotient in
which it vanishes is zero. -/
theorem isZero_of_inverse_eq_zero [CharZero k]
    {C : SheafOfModules.{u} (differentialOperatorSheaf X)} (ρ : polarFunctions X f ⟶ C) [Epi ρ]
    (h : ρ.val.app (op ⊤) v = 0) : IsZero C := by
  have hpow : ∀ n : ℕ, ρ.val.app (op ⊤) (v ^ (n + 1) : Γ(X.left, X.left.basicOpen f ⊓ ⊤)) = 0 := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hn : -((n + 1 : ℕ) : k) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 n.succ_ne_zero)
      let P : differentialOperatorsOn X ⊤ := algebraMap k _ (-((n + 1 : ℕ) : k))⁻¹ * θ
      have hP : P.1 ⟨X.left.basicOpen f ⊓ ⊤, le_top⟩ (v ^ (n + 1)) = v ^ (n + 2) := by
        refine (congrArg ((-((n + 1 : ℕ) : k))⁻¹ • ·) (apply_inverse_pow hθ hf hv n)).trans ?_
        exact inv_smul_smul₀ hn _
      refine (congrArg (ρ.val.app (op ⊤)) hP.symm).trans ?_
      refine (map_smul (ρ.val.app (op ⊤)).hom
        (show (differentialOperatorSheaf X).obj.obj (op ⊤) from P) _).trans ?_
      exact (congrArg (_ • ·) ih).trans (smul_zero _)
  refine SheafOfModules.isZero_of_stalkAb _ fun x => ?_
  have ht : ∀ t : ↑(TopCat.Presheaf.stalk C.val.presheaf x), t = 0 := fun t => by
    obtain ⟨b, rfl⟩ : ∃ b, stalkLinearMap ρ x b = t := (AddCommGrpCat.epi_iff_surjective
      ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).map ρ)).1 inferInstance t
    have := isLocalizedModule_polar f x
    obtain ⟨⟨a, _, n, rfl⟩, e⟩ := IsLocalizedModule.surj
      (Submonoid.powers (X.left.presheaf.germ ⊤ x (Opens.mem_top x) f))
      (LinearMap.toSpanSingleton (X.left.presheaf.stalk x) _ (polarOne f x)) b
    have e' : b = (a * X.left.presheaf.germ ⊤ x (Opens.mem_top x) f) •
        polarGerm (U := ⊤) (Opens.mem_top x) (v ^ (n + 1)) := by
      refine ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units
        (LinearMap.toSpanSingleton (X.left.presheaf.stalk x) _ (polarOne f x))
        (⟨_, n, rfl⟩ : Submonoid.powers (X.left.presheaf.germ ⊤ x (Opens.mem_top x) f)))).1 ?_
      refine e.trans ?_
      change a • polarOne f x = X.left.presheaf.germ ⊤ x (Opens.mem_top x) f ^ n •
        ((a * X.left.presheaf.germ ⊤ x (Opens.mem_top x) f) • polarGerm (U := ⊤) (Opens.mem_top x) (v ^ (n + 1)))
      rw [smul_smul, mul_left_comm, ← pow_succ, mul_smul, ← map_pow, smul_polarGerm, map_pow]
      exact congrArg (fun s => a • polarGerm (Opens.mem_top x) s) ((one_pow (n + 1)).symm.trans
        ((congrArg (· ^ (n + 1)) hv.symm).trans (mul_pow _ _ _)))
    rw [e', map_smul]
    refine (congrArg _ ((stalkLinearMap_germ ρ (x := x) (U := ⊤) (Opens.mem_top x) _).trans
      ((congrArg _ (hpow n)).trans (map_zero (moduleGerm C.val ⊤ x (Opens.mem_top x)))))).trans (smul_zero _)
  have : Subsingleton ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj C) :=
    ⟨fun a b => (ht a).trans (ht b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

end Generation

end ClassicalLanglands
