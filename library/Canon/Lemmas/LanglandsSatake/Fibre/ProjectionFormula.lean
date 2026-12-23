import Canon.Lemmas.Homology.ExtInterchange
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Cup product and the classes of a closed subscheme

Natural classes of degree `q` between exact functors that commute with the classes of short exact
sequences up to `(-1)^q` commute with every class up to the product of the degrees. With two such
universal families, as belong to a map `π` and to a retraction `r` of one closed subscheme, this
gives a universal class `γ` of the image of the subscheme through which cup product with a class
`c` becomes cup product with `c₀`, as soon as `π^* c` is `r^* c₀`.

## Main results

* `LanglandsSatake.comp_commutes_signed`: natural classes commute with all classes up to sign.
* `LanglandsSatake.exists_universal_class_commuting`: the projection formula.
-/

noncomputable section

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B] [EnoughInjectives B]
  {V : Type u₂} [Category.{v₂} V] [Abelian V] [HasExt.{w₂} V]

section Signed

variable (F : B ⥤ V) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (F' : B ⥤ V) [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  {q : ℕ} (τ : ∀ M, Ext.{w₂} (F.obj M) (F'.obj M) q)
  (hnat : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (F.map f)).comp (τ N) (zero_add q) =
    (τ M).comp (Ext.mk₀ (F'.map f)) (add_zero q))
  (hsign : ∀ {S : ShortComplex B} (hS : S.ShortExact),
    (hS.extClass.mapExactFunctor F).comp (τ S.X₁) (add_comm 1 q) =
      ((-1 : ℤ) ^ q) • (τ S.X₃).comp (hS.extClass.mapExactFunctor F') rfl)

include hnat hsign in
/-- Natural classes commute with every class up to the sign of the degrees. -/
theorem comp_commutes_signed {M N : B} {l m : ℕ} (x : Ext.{w} M N l) (h : l + q = m) :
    (x.mapExactFunctor F).comp (τ N) h =
      ((-1 : ℤ) ^ (q * l)) • (τ M).comp (x.mapExactFunctor F') ((add_comm q l).trans h) := by
  induction l generalizing N m with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M N).2 x
    obtain rfl : q = m := by omega
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, mul_zero, pow_zero, one_smul]
    exact hnat f
  | succ l ih =>
    obtain ⟨y, rfl⟩ := ExtExternal.exists_comp_extClass x
    have hI := ExtExternal.shortExact_injective N
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.comp_assoc _ _ _ rfl (add_comm 1 q) (by omega)]
    refine (congrArg (fun z => Ext.comp _ z (by omega)) (hsign hI)).trans ?_
    rw [ExtExternal.comp_zsmul, ← Ext.comp_assoc _ _ _ rfl rfl (by omega), ih y rfl,
      ExtExternal.zsmul_comp, smul_smul, Ext.comp_assoc _ _ _ _ rfl (by omega), ← pow_add]
    congr 1
    rw [mul_add, mul_one, add_comm]

end Signed

variable {W : Type u₁} [Category.{v₁} W] [Abelian W] [HasExt.{w₁} W]
  (P : W ⥤ V) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (R : B ⥤ V) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (H : B ⥤ W) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (I : B ⥤ V) [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]

/-- **The projection formula.** Let `τ` from `P ⋙ H` and `σ` from `R` to `I` be natural universal
classes of degrees `d` and `d + e` commuting up to sign with short exact sequences, and let `c`
and `c₀` have the same image under `P` and `R` along `j`, in even degree. Then some
`γ ∈ Extᵉ(OW, H OB)` is universal and has `c γ = γ c₀`. -/
theorem exists_universal_class_commuting {OW : W} {OB : B} {d d' e a n : ℕ} (hde : e + d = d')
    (j : P.obj OW ≅ R.obj OB)
    (τ : ∀ M, Ext.{w₂} (P.obj (H.obj M)) (I.obj M) d)
    (hτ : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (P.map (H.map f))).comp (τ N) (zero_add d) =
      (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (hτs : ∀ {S : ShortComplex B} (hS : S.ShortExact),
      ((hS.extClass.mapExactFunctor H).mapExactFunctor P).comp (τ S.X₁) (add_comm 1 d) =
        ((-1 : ℤ) ^ d) • (τ S.X₃).comp (hS.extClass.mapExactFunctor I) rfl)
    (hτb : ∀ (M : B) (m l : ℕ) (h : m + d = l), Function.Bijective
      fun y : Ext.{w₁} OW (H.obj M) m => (y.mapExactFunctor P).comp (τ M) h)
    (σ : ∀ M, Ext.{w₂} (R.obj M) (I.obj M) d')
    (hσ : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (σ N) (zero_add d') =
      (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d'))
    (hσs : ∀ {S : ShortComplex B} (hS : S.ShortExact),
      (hS.extClass.mapExactFunctor R).comp (σ S.X₁) (add_comm 1 d') =
        ((-1 : ℤ) ^ d') • (σ S.X₃).comp (hS.extClass.mapExactFunctor I) rfl)
    (hσb : ∀ (M : B) (m l : ℕ) (h : m + d' = l), Function.Bijective
      fun z : Ext.{w} OB M m => (z.mapExactFunctor R).comp (σ M) h)
    (c : Ext.{w₁} OW OW a) (c₀ : Ext.{w} OB OB a) (ha : Even a) (hn : a + e = n)
    (hc : (c.mapExactFunctor P).comp (Ext.mk₀ j.hom) (add_zero a) =
      (Ext.mk₀ j.hom).comp (c₀.mapExactFunctor R) (zero_add a)) :
    ∃ γ : Ext.{w₁} OW (H.obj OB) e,
      c.comp γ hn = γ.comp (c₀.mapExactFunctor H) ((add_comm e a).trans hn) ∧
        ∀ (M : B) (l m : ℕ) (h : e + l = m), Function.Bijective
          fun z : Ext.{w} OB M l => γ.comp (z.mapExactFunctor H) h := by
  have : PreservesFiniteLimits (H ⋙ P) := comp_preservesFiniteLimits H P
  have : PreservesFiniteColimits (H ⋙ P) := comp_preservesFiniteColimits H P
  obtain ⟨γ, hγ⟩ := (hτb OB e d' hde).2 ((Ext.mk₀ j.hom).comp (σ OB) (zero_add d'))
  dsimp only at hγ
  have hcomp : ∀ {M N : B} {l : ℕ} (x : Ext.{w} M N l),
      x.mapExactFunctor (H ⋙ P) = (x.mapExactFunctor H).mapExactFunctor P := by
    intro M N l x
    induction l generalizing N with
    | zero =>
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective M N).2 x
      simp [Ext.mapExactFunctor_mk₀]
    | succ l ih =>
      obtain ⟨y, rfl⟩ := ExtExternal.exists_comp_extClass x
      have hI := ExtExternal.shortExact_injective N
      have h1 : hI.extClass.mapExactFunctor (H ⋙ P) =
          (hI.extClass.mapExactFunctor H).mapExactFunctor P := by
        rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
        exact (Ext.mapExactFunctor_extClass P (hI.map_of_exact H)).symm
      rw [Ext.mapExactFunctor_comp, h1, ih, ← Ext.mapExactFunctor_comp,
        ← Ext.mapExactFunctor_comp]
  -- through `τ` the classes `γ z` are `z` through `σ`, up to sign
  have key : ∀ {M : B} {l m p : ℕ} (z : Ext.{w} OB M l) (h : e + l = m) (hp : m + d = p),
      ((γ.comp (z.mapExactFunctor H) h).mapExactFunctor P).comp (τ M) hp =
        ((-1 : ℤ) ^ (d * l) * (-1 : ℤ) ^ (d' * l)) • (Ext.mk₀ j.hom).comp
          ((z.mapExactFunctor R).comp (σ M) (show l + d' = p by omega)) (zero_add p) := by
    intro M l m p z h hp
    have h1 : ((z.mapExactFunctor H).mapExactFunctor P).comp (τ M) (rfl : l + d = l + d) =
        ((-1 : ℤ) ^ (d * l)) • (τ OB).comp (z.mapExactFunctor I) (add_comm d l) := by
      rw [← hcomp]
      exact comp_commutes_signed (H ⋙ P) I τ hτ (fun hS => by rw [hcomp]; exact hτs hS) z rfl
    have h2 : (z.mapExactFunctor R).comp (σ M) (show l + d' = p by omega) =
        ((-1 : ℤ) ^ (d' * l)) • (σ OB).comp (z.mapExactFunctor I) (show d' + l = p by omega) :=
      comp_commutes_signed R I σ hσ hσs z _
    rw [Ext.mapExactFunctor_comp, Ext.comp_assoc _ _ _ h rfl (by omega), h1,
      ExtExternal.comp_zsmul,
      ← Ext.comp_assoc (γ.mapExactFunctor P) (τ OB) _ hde (add_comm d l) (by omega), hγ, h2,
      ExtExternal.comp_zsmul, smul_smul, Ext.comp_assoc _ _ _ (zero_add d') _ (by omega)]
    have hs : (-1 : ℤ) ^ (d' * l) * (-1 : ℤ) ^ (d' * l) = 1 := by
      rw [← mul_pow]; simp
    rw [mul_assoc, hs, mul_one]
  refine ⟨γ, (hτb OB n (d' + a) (by omega)).1 ?_, fun M l m h => ?_⟩
  · dsimp only
    rw [Ext.mapExactFunctor_comp, Ext.comp_assoc _ _ _ hn hde (by omega), hγ,
      ← Ext.comp_assoc _ _ _ (add_zero a) (zero_add d') (by omega), hc,
      Ext.comp_assoc _ _ _ (zero_add a) (show a + d' = d' + a by omega) (by omega),
      key c₀ ((add_comm e a).trans hn) (by omega), (ha.mul_left d).neg_one_pow,
      (ha.mul_left d').neg_one_pow, one_mul, one_smul]
  · let u : ℤ := (-1 : ℤ) ^ (d * l) * (-1 : ℤ) ^ (d' * l)
    have hu : u * u = 1 := by simp [u, mul_mul_mul_comm, ← mul_pow]
    have hbσ := hσb M l (m + d) (by omega)
    refine ⟨fun z z' hz => hbσ.1 ?_, fun y => ?_⟩
    · have h' := congrArg (fun y => (y.mapExactFunctor P).comp (τ M) (rfl : m + d = m + d)) hz
      simp only [key] at h'
      have h'' := congrArg (fun y => (Ext.mk₀ j.inv).comp (u • y) (zero_add (m + d))) h'
      simp only [smul_smul] at h''
      simpa [u, hu, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp] using h''
    · obtain ⟨z, hz⟩ := hbσ.2 (u • (Ext.mk₀ j.inv).comp
        ((y.mapExactFunctor P).comp (τ M) rfl) (zero_add (m + d)))
      refine ⟨z, (hτb M m (m + d) rfl).1 ?_⟩
      dsimp only at hz ⊢
      rw [key z h rfl, hz, ExtExternal.comp_zsmul, smul_smul, hu, one_smul,
        Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

end LanglandsSatake

end
