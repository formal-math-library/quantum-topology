/-
The pushes of the puncture act on the moduli space by tensor products with characters.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.MappingClass
import Canon.Lemmas.Surface.PuncturedExtensionCovers

/-!
# The pushes of the puncture

A mapping class that fixes the puncture and is the identity of the closed surface is a push of the
puncture.  Its automorphisms of the extended surface group are conjugations up to powers of the
central generator, so it acts on the moduli space of flat connections by the tensor product with a
character with values in the centre, and trivially in degree zero.

## Main results

* `FurtherTheory.Faithful.Marking.exists_conj_of_forgetsTo_one`: it induces conjugations of the
  surface group.
* `FurtherTheory.Faithful.Marking.exists_isTwist_of_forgetsTo_one`: the action in every degree.
* `FurtherTheory.Faithful.Marking.smul_eq_self_of_forgetsTo_one`: the action in degree zero.
-/

open FlatConnection QuantumRep.SUn Surface Surface.PunctureMarking
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Marking

variable {g n : ℕ} {d : ZMod n}

/-! ### The centre of `SU(n)` -/

theorem specialUnitaryCentre_natCast_mul [NeZero n] (c : ℕ) (d : ZMod n) :
    (specialUnitaryCentre n ((c : ZMod n) * d)).1 = (specialUnitaryCentre n d).1 ^ c := by
  refine Subtype.ext ?_
  simp only [specialUnitaryCentre, SubmonoidClass.coe_pow, smul_pow, one_pow, ← Complex.exp_nat_mul]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hv : ((c : ZMod n) * d).val = c * d.val % n := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  have hm : ((c * d.val % n : ℕ) : ℂ) = (c : ℂ) * d.val - n * ((c * d.val / n : ℕ) : ℂ) := by
    have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.mod_add_div (c * d.val) n)
    push_cast at h
    linear_combination h
  generalize c * d.val / n = q at hm
  refine ⟨-(q : ℤ), ?_⟩
  rw [hv]
  push_cast
  rw [hm]
  field_simp
  ring

/-- The powers of a central element are the central elements of the multiples. -/
theorem specialUnitaryCentre_intCast_mul [NeZero n] (c : ℤ) (d : ZMod n) :
    (specialUnitaryCentre n ((c : ZMod n) * d)).1 = (specialUnitaryCentre n d).1 ^ c := by
  have h0 : (specialUnitaryCentre n d).1 ^ n = 1 := by
    rw [← specialUnitaryCentre_natCast_mul, ZMod.natCast_self, zero_mul]
    exact Subtype.ext (by simp [specialUnitaryCentre])
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le
    (Int.emod_nonneg c (Int.natCast_ne_zero.2 (NeZero.ne n)))
  rw [← Int.emod_add_mul_ediv c n, hk]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, h0,
    one_zpow, mul_one, specialUnitaryCentre_natCast_mul]

/-! ### The automorphisms of a push -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Sg : ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}

/-- The inverse mapping class induces the inverse. -/
theorem inducesExtensionAut_inv {φ : Mod Sg.orientation ({p} : Set S)}
    {α : SurfaceGroupExtension.centreAut g} (hφ : Mod.InducesExtensionAut Sg μ φ α) :
    Mod.InducesExtensionAut Sg μ φ⁻¹ α⁻¹ := by
  rw [Mod.InducesExtensionAut, map_inv, hφ]
  rfl

/-- **A push of the puncture induces conjugations of the surface group**: a homotopy to the identity
moves the base point along a loop. -/
theorem exists_conj_of_forgetsTo_one (hl : LiesOver μ m)
    {φ : Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ 1)
    {α : SurfaceGroupExtension.centreAut g} (hα : Mod.InducesExtensionAut Sg μ φ α) :
    ∃ c, ∀ x, SurfaceGroupExtension.toSurfaceGroup g
        ((α : MulAut (SurfaceGroupExtension g)) x) =
      c * SurfaceGroupExtension.toSurfaceGroup g x * c⁻¹ := by
  obtain ⟨f, f₀, hf, rfl, hf₀⟩ := hφ
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨F, -, hs, hF₀, hF₁⟩ := (QuotientGroup.eq_one_iff f₀).1 hf₀
  let H : ContinuousMap.Homotopy ((f : S ≃ₜ S) : C(S, S)) (((1 : S ≃ₜ S)) : C(S, S)) :=
    { toFun := fun z => F z.1 z.2
      continuous_toFun := hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => (congrArg (fun e : S ≃ₜ S => e x) hF₀).trans
        (congrArg (fun e : S ≃ₜ S => e x) hf)
      map_one_left := fun x => congrArg (fun e : S ≃ₜ S => e x) hF₁ }
  let γ := PathConnectedSpace.somePath (puncturedHomeo f q) q
  let γ' : Path ((f : S ≃ₜ S) (q : S)) (q : S) := γ.map (inclusion p).continuous
  let δ : Path ((1 : S ≃ₜ S) (q : S)) (q : S) := Path.refl _
  let c : FundamentalGroup.Concat S q :=
    FundamentalGroup.Concat.mk (γ'.symm.trans ((H.evalAt (q : S)).trans δ))
  have h1 : ∀ u : FundamentalGroup.Concat S q,
      (1 : S ≃ₜ S).mulAutFundamentalGroup δ u = u := fun u => by
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath u.unop)
    obtain rfl : FundamentalGroup.Concat.mk a = u := by rw [FundamentalGroup.Concat.mk, ha]; rfl
    refine (Homeomorph.mulAutFundamentalGroup_concatMk _ δ a).trans
      (Homeomorph.concatMk_eq_concatMk (Quotient.sound ?_))
    exact ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl a)⟩
  have key : ∀ w, SurfaceGroupExtension.toSurfaceGroup g
      (MulAut.congr μ (puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ) w) =
        m c * SurfaceGroupExtension.toSurfaceGroup g w * (m c)⁻¹ := by
    intro w
    obtain ⟨z, rfl⟩ := μ.surjective w
    induction z using QuotientGroup.induction_on with
    | _ y =>
      have e : MulAut.congr μ (puncturedExtensionAut (puncturedHomeo f) f
          (fun _ => rfl) γ) (μ (QuotientGroup.mk y)) =
          μ (QuotientGroup.mk ((puncturedHomeo f).mulAutFundamentalGroup γ y)) := by
        simp only [MulAut.congr]
        exact congrArg μ (congrArg _ (μ.symm_apply_apply _))
      rw [e, hl, hl]
      let u : FundamentalGroup.Concat S (q : S) := FundamentalGroup.Concat.map (inclusion p) rfl y
      refine (congrArg m (a₂ := c * u * c⁻¹) ?_).trans
        ((map_mul m _ _).trans (congrArg₂ (· * ·) (map_mul m _ _) (map_inv m _)))
      obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
      obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
      have hf' : (f : S ≃ₜ S).mulAutFundamentalGroup γ' =
          MulAut.conj c * (1 : S ≃ₜ S).mulAutFundamentalGroup δ := by
        rw [← Homeomorph.mulAutFundamentalGroup_of_homotopy H δ]
        exact Homeomorph.mulAutFundamentalGroup_change_path _ _ _
      have hincl : FundamentalGroup.Concat.map (inclusion p) rfl
          ((puncturedHomeo f).mulAutFundamentalGroup γ (FundamentalGroup.Concat.mk a)) =
          (f : S ≃ₜ S).mulAutFundamentalGroup γ'
            (FundamentalGroup.Concat.mk (a.map (inclusion p).continuous)) := by
        rw [Homeomorph.mulAutFundamentalGroup_concatMk, concatMap_mk]
        refine Eq.trans ?_ (Homeomorph.mulAutFundamentalGroup_concatMk _ γ' _).symm
        refine congrArg FundamentalGroup.Concat.mk ?_
        ext t
        simp only [γ', Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
        erw [Path.trans_apply]
        split_ifs
        · rfl
        all_goals
          erw [Path.trans_apply]
          first
          | (rw [dif_pos (by assumption)]; rfl)
          | (rw [dif_neg (by assumption)]; rfl)
      rw [hincl, hf', MulAut.mul_apply, h1, MulAut.conj_apply]
      refine congrArg (c * · * c⁻¹) (Eq.trans ?_ (concatMap_mk (inclusion p) rfl a).symm)
      rfl
  obtain ⟨b, hb⟩ := QuotientGroup.eq.1 ((diffeoExtensionClass_eq Sg μ f γ).symm.trans hα)
  refine ⟨m c * SurfaceGroupExtension.toSurfaceGroup g b, fun x => ?_⟩
  have hx : (α : MulAut (SurfaceGroupExtension g)) x =
      MulAut.congr μ (puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ)
        (b * x * b⁻¹) := by
    rw [← MulAut.conj_apply, hb, ← MulAut.mul_apply, mul_inv_cancel_left]
  rw [hx, key, map_mul, map_mul, map_inv]
  group

/-- A push of the puncture induces conjugations up to powers of the central generator. -/
theorem exists_conj_mul_centre_zpow (hl : LiesOver μ m)
    {φ : Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ 1)
    {α : SurfaceGroupExtension.centreAut g} (hα : Mod.InducesExtensionAut Sg μ φ α) :
    ∃ b, ∀ x, ∃ i : ℤ, α.1 x = b * x * b⁻¹ * SurfaceGroupExtension.centre g ^ i := by
  obtain ⟨c, h⟩ := exists_conj_of_forgetsTo_one hl hφ hα
  obtain ⟨b, rfl⟩ := toSurfaceGroup_surjective g c
  refine ⟨b, fun x => ?_⟩
  have hk : (b * x * b⁻¹)⁻¹ * α.1 x ∈ (SurfaceGroupExtension.toSurfaceGroup g).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, map_mul, map_mul, map_inv]
    group
  rw [ker_toSurfaceGroup] at hk
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hk
  exact ⟨i, by rw [hi, mul_inv_cancel_left]⟩

/-! ### The action on the moduli space -/

/-- **The pushes of the puncture act by tensor products** with characters with values in the
centre. -/
theorem exists_isTwist_of_forgetsTo_one [NeZero n] (hl : LiesOver μ m)
    {φ : Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ 1)
    {α : SurfaceGroupExtension.centreAut g} (hα : Mod.InducesExtensionAut Sg μ φ α) :
    ∃ χ : Fin g × Fin 2 → ZMod n,
      ∀ x : SpecialUnitaryModuli g n d, QuantumModuli.IsTwist χ x (α • x) := by
  obtain ⟨b, hb⟩ := exists_conj_mul_centre_zpow hl hφ hα
  choose i hi using hb
  refine ⟨fun y => ((-i ((α⁻¹).1 (PresentedGroup.of (some y))) : ℤ) : ZMod n) * d, fun x => ?_⟩
  induction x using Quotient.inductionOn' with
  | h ρ =>
    set ψ := PresentedGroup.toGroup ρ.2.1 with hψ
    refine ⟨ρ, ConjAct.toConjAct (ψ b) • (α • ρ), rfl, Quotient.sound' ⟨_, rfl⟩, fun y => ?_⟩
    change ConjAct.ofConjAct (ConjAct.toConjAct (ψ b)) *
      ψ ((α⁻¹).1 (PresentedGroup.of (some y))) *
      (ConjAct.ofConjAct (ConjAct.toConjAct (ψ b)))⁻¹ = _
    rw [ConjAct.ofConjAct_toConjAct, specialUnitaryCentre_intCast_mul]
    have e := congrArg ψ (hi ((α⁻¹).1 (PresentedGroup.of (some y))))
    rw [show (α : MulAut (SurfaceGroupExtension g)) ((α⁻¹).1 (PresentedGroup.of (some y))) =
      PresentedGroup.of (some y) from MulEquiv.apply_symm_apply _ _] at e
    have hJ : ψ (SurfaceGroupExtension.centre g) = (specialUnitaryCentre n d).1 := by
      rw [hψ, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of]
      exact ρ.2.2
    rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hJ] at e
    conv_rhs => rw [← PresentedGroup.toGroup.of (x := some y) ρ.2.1, ← hψ, e]
    rw [← (Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ (specialUnitaryCentre n d).2 _) _),
      zpow_neg, mul_inv_cancel_right]

/-- The tensor product with a character gives one class to each class. -/
theorem isTwist_unique {χ : Fin g × Fin 2 → ZMod n} {x y y' : SpecialUnitaryModuli g n d}
    (h : QuantumModuli.IsTwist χ x y) (h' : QuantumModuli.IsTwist χ x y') : y = y' := by
  obtain ⟨ρ, ρ', rfl, rfl, hρ⟩ := h
  obtain ⟨σ, σ', hσm, rfl, hσ⟩ := h'
  obtain ⟨a, ha⟩ := Quotient.exact hσm
  refine Quotient.sound ⟨a⁻¹, Subtype.ext (funext fun o => ?_)⟩
  have hv : ∀ o, σ.1 o = ConjAct.ofConjAct a * ρ.1 o * (ConjAct.ofConjAct a)⁻¹ := fun o => by
    rw [← ha]
    rfl
  show ConjAct.ofConjAct a⁻¹ * σ'.1 o * (ConjAct.ofConjAct a⁻¹)⁻¹ = ρ'.1 o
  rcases o with _ | x
  · rw [σ'.2.2, ρ'.2.2, ConjAct.ofConjAct_inv, inv_inv, mul_assoc]
    rw [← Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2, inv_mul_cancel_left]
  · rw [hσ x, hρ x, hv, ConjAct.ofConjAct_inv, inv_inv]
    have hz := Subgroup.mem_center_iff.1 (specialUnitaryCentre n (χ x)).2
    rw [← mul_assoc, hz (ConjAct.ofConjAct a)⁻¹]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- **The pushes of the puncture act trivially in degree zero.** -/
theorem smul_eq_self_of_forgetsTo_one (hl : LiesOver μ m)
    {φ : Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ 1)
    {α : SurfaceGroupExtension.centreAut g} (hα : Mod.InducesExtensionAut Sg μ φ α)
    (x : SpecialUnitaryModuli g n (0 : ZMod n)) : α • x = x := by
  obtain ⟨b, hb⟩ := exists_conj_mul_centre_zpow hl hφ hα
  induction x using Quotient.inductionOn' with
  | h ρ =>
    set ψ := PresentedGroup.toGroup ρ.2.1 with hψ
    have hJ : ψ (SurfaceGroupExtension.centre g) = 1 := by
      rw [hψ, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of, ρ.2.2]
      exact Subtype.ext (by simp [specialUnitaryCentre])
    refine Quotient.sound' ⟨ConjAct.toConjAct (ψ b)⁻¹, Subtype.ext (funext fun o => ?_)⟩
    change ConjAct.ofConjAct (ConjAct.toConjAct (ψ b)⁻¹) * ρ.1 o *
      (ConjAct.ofConjAct (ConjAct.toConjAct (ψ b)⁻¹))⁻¹ = ψ ((α⁻¹).1 (PresentedGroup.of o))
    rw [ConjAct.ofConjAct_toConjAct, inv_inv]
    obtain ⟨i, hi⟩ := hb ((α⁻¹).1 (PresentedGroup.of o))
    rw [show (α : MulAut (SurfaceGroupExtension g)) ((α⁻¹).1 (PresentedGroup.of o)) =
      PresentedGroup.of o from MulEquiv.apply_symm_apply _ _] at hi
    have hi' := congrArg ψ hi
    rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hJ, one_zpow, mul_one, hψ,
      PresentedGroup.toGroup.of] at hi'
    rw [hψ, hi']
    group

end FurtherTheory.Faithful.Marking

end
