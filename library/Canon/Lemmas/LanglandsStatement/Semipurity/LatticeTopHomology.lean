import Canon.Lemmas.LanglandsStatement.Semipurity.DualLattice
import Canon.Lemmas.LanglandsStatement.Semipurity.NilpotentTopHomology

/-!
# Lattices in the dual module of dual resolutions

Let resolutions of `M` and of a right module `M'` be dual to each other in complementary degrees,
that of `M` of length `l`. The forms on the last term map onto `Ext^l(M, A)` and onto `M'` with
the smaller kernel for the first, so stable lattices in the extensions give stable lattices in `M'`.

## Main results

* `Semipurity.IsLatticeModule.hasStableLattices_topHomology`.
-/

universe w u

open CategoryTheory Abelian Limits MulOpposite Monodromic

noncomputable section

namespace Semipurity

attribute [local instance] rightExtModule

variable {S A : Type u} [CommRing S] [Ring A] [HasExt.{w} (ModuleCat.{u} A)] {ψ : S →+* A}
  {e : ℕ} {v : Fin e → A} {δ : Fin e → S → S}
  (hv : ∀ j a, v j * ψ a = ψ a * v j + ψ (δ j a))
  (hfin : ∀ s : Finset A, ∃ (r : ℕ) (t : Fin r → A), (∀ P ∈ s, P ∈ (combination ψ t).range) ∧
    (∀ j a, v j * t a - t a * v j ∈ (combination ψ t).range) ∧
    ∀ a x, t a * ψ x ∈ (combination ψ t).range)
  (hfin' : ∀ s : Finset A, ∃ (r : ℕ) (t : Fin r → A),
    (∀ P ∈ s, P ∈ (combination (rightScalars ψ) t).range) ∧
    (∀ j a, v j * t a - t a * v j ∈ (combination (rightScalars ψ) t).range) ∧
    ∀ a x, ψ x * t a ∈ (combination (rightScalars ψ) t).range)
  {M : ModuleCat.{u} A} (R : ProjectiveResolution M)
  {M' : ModuleCat.{u} Aᵐᵒᵖ} (R' : ProjectiveResolution M') {l : ℕ}
  (θ : ∀ p q : ℕ, p + q = l → (R'.complex.X q ≃ₗ[Aᵐᵒᵖ] (R.complex.X p →ₗ[A] A)))
  (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = l) (h' : p + 1 + q = l) (x : R'.complex.X (q + 1)),
    θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
      dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x))
  (hR : IsZero (R.complex.X (l + 1)))

/-- The class of the form given by an element of the dual resolution. -/
def formClass : R'.complex.X 0 →ₗ[Aᵐᵒᵖ] Ext.{w} M (ModuleCat.of A A) l where
  toFun x := R.extMk (ModuleCat.ofHom (θ l 0 (add_zero l) x) : R.complex.X l ⟶ ModuleCat.of A A)
    (l + 1) rfl (hR.eq_of_src _ _)
  map_add' x y := by
    rw [R.add_extMk]
    congr 1
    rw [map_add]
    rfl
  map_smul' Q x := by
    refine Eq.trans ?_ (R.extMk_comp_mk₀ _ _ rfl (hR.eq_of_src _ _) (rightMulHom Q.unop)).symm
    congr 1
    rw [map_smul]
    exact ModuleCat.hom_ext (LinearMap.ext fun y => rfl)

theorem surjective_formClass : Function.Surjective (formClass.{w} R R' θ hR) := fun ξ => by
  obtain ⟨φ, hφ, rfl⟩ := R.extMk_surjective ξ (l + 1) rfl
  exact ⟨(θ l 0 (add_zero l)).symm φ.hom, by
    simp only [formClass, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
      ModuleCat.ofHom_hom]⟩

include hθ hR hv hfin hfin' in
/-- Every finite set of the dual module of a lattice module lies in a finitely generated right
submodule over the functions stable under right multiplication by the elements. -/
theorem IsLatticeModule.hasStableLattices_topHomology [IsNoetherianRing S] [IsNoetherianRing A]
    (hM : IsLatticeModule ψ v M) (hl : 0 < l) :
    HasStableLattices (rightScalars ψ) fun j (m' : M') => op (v j) • m' := by
  classical
  intro s
  have : Epi (R'.π.f 0) := inferInstance
  choose x hx using (ModuleCat.epi_iff_surjective (R'.π.f 0)).1 this
  have hker : ∀ z, formClass.{w} R R' θ hR z = 0 → (R'.π.f 0).hom z = 0 := fun z hz =>
    π_eq_zero_of_extMk_eq_zero R R' θ hθ hR hl hz
  obtain ⟨r, ξ, hs, hξ⟩ :=
    hM.hasStableLattices_ext hv hfin hfin' l (s.image fun m' => formClass R R' θ hR (x m'))
  choose y hy using fun a => surjective_formClass R R' θ hR (ξ a)
  have key : ∀ z, formClass R R' θ hR z ∈ (combination (rightScalars ψ) ξ).range →
      (R'.π.f 0).hom z ∈
        (combination (rightScalars ψ) fun a => (R'.π.f 0).hom (y a)).range := by
    rintro z ⟨c, hc⟩
    refine ⟨c, (sub_eq_zero.1 ?_).symm⟩
    have := hker (z - ∑ a, rightScalars ψ (c a) • y a) (by
      rw [map_sub, sub_eq_zero, ← hc, map_sum, combination_apply]
      simp only [map_smul, hy])
    simpa only [map_sub, map_sum, map_smul, combination_apply] using this
  refine ⟨r, fun a => (R'.π.f 0).hom (y a), fun m' hm' => ?_, fun j a => ?_⟩
  · have h := key _ (hs _ (Finset.mem_image_of_mem _ hm'))
    rwa [show (R'.π.f 0).hom (x m') = m' from hx m'] at h
  · change op (v j) • (R'.π.f 0).hom (y a) ∈ _
    rw [← map_smul]
    exact key _ (by rw [map_smul, hy]; exact hξ j a)

end Semipurity
