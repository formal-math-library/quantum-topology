import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homology of a complex of modules by chosen cycles

The homology of a complex of modules in a degree is a quotient `Z / B` of submodules of any module
into which the terms of that degree embed, provided that `Z` consists of images of cycles, that
every cycle lies in `Z` up to a boundary, and that the boundaries among the elements of `Z` are
those of `B`.

## Main results

* `Published3.Links.ModuleHomology.homologyπ_eq_zero_iff`: the cycles of class zero.
* `Published3.Links.ModuleHomology.exists_linearEquiv_homology`: the homology by chosen cycles.
-/

open CategoryTheory

universe u v

namespace Published3.Links.ModuleHomology

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c) {h i j : ι}

/-- An element killed by the differential is a cycle. -/
theorem exists_iCycles_eq (hj : c.next i = j) {x : K.X i} (hx : K.d i j x = 0) :
    ∃ z : K.cycles i, K.iCycles i z = x := by
  subst hj
  exact ⟨(K.sc i).moduleCatCyclesIso.inv ⟨x, hx⟩,
    (K.sc i).moduleCatCyclesIso_inv_iCycles_apply ⟨x, hx⟩⟩

/-- The class of a cycle is zero exactly when the cycle is a boundary. -/
theorem homologyπ_eq_zero_iff (hh : c.prev i = h) (z : K.cycles i) :
    K.homologyπ i z = 0 ↔ ∃ w, K.d h i w = K.iCycles i z := by
  subst hh
  have hmono : Function.Injective ((K.sc i).homologyι) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hc : (K.sc i).homologyι ((K.sc i).homologyπ z) = (K.sc i).pOpcycles ((K.sc i).iCycles z) :=
    ConcreteCategory.congr_hom (K.sc i).homology_π_ι z
  refine (map_eq_zero_iff (K.sc i).homologyι.hom hmono).symm.trans ?_
  exact (Eq.congr_left hc).trans ((K.sc i).moduleCat_pOpcycles_eq_zero_iff _)

/-- **Homology by chosen cycles.** Let the terms of degree `i` embed into a module `M`, and let `Z`
and `B` be submodules of `M` such that the elements of `Z` are images of cycles, every cycle lies in
`Z` up to a boundary, and an element of `Z` lies in `B` exactly when it is the image of a boundary.
Then `Z / B` is the homology in degree `i`, the class of a cycle in `Z` being the class of the
cycle. -/
theorem exists_linearEquiv_homology (hh : c.prev i = h) (hj : c.next i = j) {M : Type*}
    [AddCommGroup M] [Module R M] (ev : K.X i →ₗ[R] M) (hev : Function.Injective ev)
    (Z B : Submodule R M) (h₁ : ∀ m ∈ Z, ∃ x, K.d i j x = 0 ∧ ev x = m)
    (h₂ : ∀ x, K.d i j x = 0 → ∃ w, ev (x - K.d h i w) ∈ Z)
    (h₃ : ∀ x, ev x ∈ Z → (ev x ∈ B ↔ ∃ w, K.d h i w = x)) :
    ∃ e : (Z ⧸ B.comap Z.subtype) ≃ₗ[R] K.homology i, ∀ (f : Z) (z : K.cycles i),
      ev (K.iCycles i z) = f → e (Submodule.Quotient.mk f) = K.homologyπ i z := by
  have hi : Function.Injective (K.iCycles i) := (ModuleCat.mono_iff_injective _).1 inferInstance
  let F : K.cycles i →ₗ[R] M := ev ∘ₗ (K.iCycles i).hom
  have hF : Function.Injective F := hev.comp hi
  let T := Z.comap F
  let E : T ≃ₗ[R] Z := LinearEquiv.ofBijective (F.restrict fun _ hz => hz) ⟨fun a b hab =>
    Subtype.ext (hF (congrArg Subtype.val hab)), fun f => by
      obtain ⟨x, hx, hf⟩ := h₁ f f.2
      obtain ⟨z, rfl⟩ := exists_iCycles_eq K hj hx
      exact ⟨⟨z, show F z ∈ Z from hf ▸ f.2⟩, Subtype.ext hf⟩⟩
  let G : Z →ₗ[R] K.homology i := (K.homologyπ i).hom ∘ₗ T.subtype ∘ₗ E.symm.toLinearMap
  have hG : ∀ (f : Z) (z : K.cycles i), ev (K.iCycles i z) = f → G f = K.homologyπ i z :=
    fun f z hz => by
      have : E.symm f = ⟨z, show F z ∈ Z from hz ▸ f.2⟩ := (E.symm_apply_eq).2 (Subtype.ext hz.symm)
      exact congrArg (fun t : T => K.homologyπ i t) this
  have hd : ∀ z : K.cycles i, K.d i j (K.iCycles i z) = 0 := fun z =>
    ConcreteCategory.congr_hom (K.iCycles_d i j) z
  have hdd : ∀ w, K.d i j (K.d h i w) = 0 := fun w =>
    ConcreteCategory.congr_hom (K.d_comp_d h i j) w
  have hsurj : Function.Surjective G := fun y => by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance y
    obtain ⟨w, hw⟩ := h₂ _ (hd z)
    obtain ⟨z', hz'⟩ := exists_iCycles_eq K hj
      (show K.d i j (K.iCycles i z - K.d h i w) = 0 by rw [map_sub, hd, hdd, sub_zero])
    refine ⟨⟨_, hw⟩, (hG _ z' (congrArg ev hz')).trans (sub_eq_zero.1 ?_).symm⟩
    rw [← map_sub, homologyπ_eq_zero_iff K hh, map_sub, hz']
    exact ⟨w, (sub_sub_cancel _ _).symm⟩
  have hker : LinearMap.ker G = B.comap Z.subtype := Submodule.ext fun f => by
    obtain ⟨x, hx, hf⟩ := h₁ f f.2
    obtain ⟨z, rfl⟩ := exists_iCycles_eq K hj hx
    rw [LinearMap.mem_ker, hG f z hf, homologyπ_eq_zero_iff K hh, ← h₃ _ (hf ▸ f.2), hf]
    rfl
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (G.quotKerEquivOfSurjective hsurj), hG⟩

end Published3.Links.ModuleHomology
