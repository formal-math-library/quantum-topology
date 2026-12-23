import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PicardGroup

/-!
# An invertible module which is its own square

An invertible module `L` with a bilinear multiplication `L × L → L` whose values span has exactly
one unit, and the unit generates `L`.  Semilinear multiplicative maps whose images span carry
units to units.  So an idempotent line, natural in a family of rings, is trivial naturally.

## Main results

* `LanglandsTheory.existsUnique_unit_of_invertible`
* `LanglandsTheory.bijective_smul_unit_of_invertible`
* `LanglandsTheory.map_unit_of_invertible`
-/

namespace LanglandsTheory

variable {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L] [Module.Invertible A L]
  (μ : L →ₗ[A] L →ₗ[A] L)

/-- The scalar by which the multiplication by an element acts. -/
private theorem exists_scalar :
    ∃ ψ : L →ₗ[A] A, ∀ x y, μ x y = ψ x • y := by
  have hb := Module.Invertible.toModuleEnd_bijective A L
  choose ψ hψ using fun x => hb.2 (μ x)
  have hψ' (x y : L) : μ x y = ψ x • y := (LinearMap.congr_fun (hψ x) y).symm
  refine ⟨{ toFun := ψ
            map_add' := fun x y => hb.1 ?_
            map_smul' := fun a x => hb.1 ?_ }, hψ'⟩
  all_goals
    ext z
    simp [← hψ', add_smul, mul_smul]

variable {μ} (hμ : Submodule.span A {z | ∃ x y, μ x y = z} = ⊤)

include hμ in
/-- The scalar is bijective. -/
private theorem bijective_scalar {ψ : L →ₗ[A] A} (hψ : ∀ x y, μ x y = ψ x • y) :
    Function.Bijective ψ := by
  have htop : LinearMap.range ψ • (⊤ : Submodule A L) = ⊤ := by
    refine eq_top_iff.2 (hμ.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, y, rfl⟩
    rw [hψ]
    exact Submodule.smul_mem_smul ⟨x, rfl⟩ Submodule.mem_top
  refine Module.Invertible.bijective_of_surjective ?_
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (LinearMap.range ψ) (⊤ : Submodule A L) Module.Finite.fg_top htop.ge
  have h0 : r = 0 := (Module.Invertible.toModuleEnd_bijective A L).1 <| LinearMap.ext fun x => by
    simpa using hr' x Submodule.mem_top
  rw [h0, zero_sub] at hr
  exact LinearMap.range_eq_top.1 ((Ideal.eq_top_iff_one _).2 (by simpa using hr))

include hμ in
/-- There is exactly one unit. -/
theorem existsUnique_unit_of_invertible : ∃! v : L, ∀ x, μ v x = x := by
  obtain ⟨ψ, hψ⟩ := exists_scalar μ
  obtain ⟨v, hv⟩ := (bijective_scalar hμ hψ).2 1
  refine ⟨v, fun x => by rw [hψ, hv, one_smul], fun w hw => (bijective_scalar hμ hψ).1 ?_⟩
  refine (Module.Invertible.toModuleEnd_bijective A L).1 (LinearMap.ext fun x => ?_)
  simpa [← hψ, hv] using hw x

include hμ in
/-- The unit generates freely. -/
theorem bijective_smul_unit_of_invertible {v : L} (hv : ∀ x, μ v x = x) :
    Function.Bijective fun a : A => a • v := by
  obtain ⟨ψ, hψ⟩ := exists_scalar μ
  have hv' : ψ v = 1 := (Module.Invertible.toModuleEnd_bijective A L).1 <| LinearMap.ext fun x => by
    simpa [← hψ] using hv x
  refine ⟨fun a b h => by simpa [hv'] using congrArg ψ h,
    fun x => ⟨ψ x, (bijective_scalar hμ hψ).1 (by simp [hv'])⟩⟩

variable {B N : Type*} [CommRing B] [AddCommGroup N] [Module B N] [Module.Invertible B N]
  {ν : N →ₗ[B] N →ₗ[B] N} (hν : Submodule.span B {z | ∃ x y, ν x y = z} = ⊤)
  {φ : A →+* B} (g : L →ₛₗ[φ] N)

omit [Module.Invertible A L] in
include hν in
/-- Multiplicative semilinear maps whose images span carry units to units. -/
theorem map_unit_of_invertible (hg : Submodule.span B (Set.range g) = ⊤)
    (hmul : ∀ x y, g (μ x y) = ν (g x) (g y)) {v : L} (hv : ∀ x, μ v x = x) {w : N}
    (hw : ∀ x, ν w x = x) : g v = w := by
  have h : ν (g v) = LinearMap.id := LinearMap.ext_on hg <| by
    rintro _ ⟨x, rfl⟩
    rw [← hmul, hv, LinearMap.id_apply]
  exact (existsUnique_unit_of_invertible hν).unique (fun x => LinearMap.congr_fun h x) hw

end LanglandsTheory
