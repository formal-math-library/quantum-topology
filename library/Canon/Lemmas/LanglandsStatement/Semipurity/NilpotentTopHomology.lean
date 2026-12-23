import Canon.Lemmas.LanglandsStatement.DualityVanishing
import Canon.Lemmas.LanglandsStatement.Semipurity.NilpotentDual

/-!
# Local nilpotence on the dual module of dual resolutions

Let resolutions of `M` and of a right module `M'` be dual to each other in complementary degrees,
that of `M` of length `l`. An element with locally nilpotent commutator acting locally nilpotently
on `M` acts so on `M'`: a form on the last term is a class in `Ext^l(M, A)`, on which right
multiplication by the element is locally nilpotent.

## Main results

* `Semipurity.exists_pow_op_smul_eq_zero`.
-/

universe w u

open CategoryTheory Abelian Limits MulOpposite Monodromic

noncomputable section

namespace Semipurity

variable {A : Type u} [Ring A] [IsNoetherianRing A] [HasExt.{w} (ModuleCat.{u} A)] {v : A}
  (had : ∀ P : A, P ∈ nilpotentVectors (commutatorHom v))
  {M : ModuleCat.{u} A} (R : ProjectiveResolution M)
  {M' : ModuleCat.{u} Aᵐᵒᵖ} (R' : ProjectiveResolution M') {l : ℕ}
  (θ : ∀ p q : ℕ, p + q = l → (R'.complex.X q ≃ₗ[Aᵐᵒᵖ] (R.complex.X p →ₗ[A] A)))
  (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = l) (h' : p + 1 + q = l) (x : R'.complex.X (q + 1)),
    θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
      dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x))
  (hR : IsZero (R.complex.X (l + 1))) [Module.Finite A M]

omit [IsNoetherianRing A] [Module.Finite A M] in
/-- Iterated postcomposition of a cocycle with right multiplication. -/
theorem extMk_comp_rightMulHom_iterate (φ : R.complex.X l ⟶ ModuleCat.of A A) (a : ℕ) :
    (fun y => y.comp (Ext.mk₀ (rightMulHom v)) (add_zero l))^[a]
        (R.extMk φ (l + 1) rfl (hR.eq_of_src _ _)) =
      R.extMk (φ ≫ rightMulHom (v ^ a)) (l + 1) rfl (hR.eq_of_src _ _) := by
  induction a with
  | zero =>
    rw [Function.iterate_zero, id_eq]
    congr 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x => ((mul_one (φ.hom x : A)).symm).trans
      (by rw [pow_zero]; rfl))
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih]
    refine (R.extMk_comp_mk₀ _ _ rfl (hR.eq_of_src _ _) _).trans ?_
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (φ.hom x : A) * v ^ a * v = φ.hom x * v ^ (a + 1)
    rw [pow_succ, mul_assoc]

include hθ in
omit [IsNoetherianRing A] [Module.Finite A M] in
/-- A form on the last term with vanishing class is zero in the dual module. -/
theorem π_eq_zero_of_extMk_eq_zero (hl : 0 < l) {x : R'.complex.X 0}
    (hx : R.extMk (ModuleCat.ofHom (θ l 0 (add_zero l) x) : R.complex.X l ⟶ ModuleCat.of A A)
      (l + 1) rfl (hR.eq_of_src _ _) = 0) : (R'.π.f 0).hom x = 0 := by
  cases l with
  | zero => exact absurd hl (lt_irrefl 0)
  | succ p =>
    obtain ⟨g, hg⟩ := (R.extMk_eq_zero_iff _ (p + 2) rfl (hR.eq_of_src _ _) p rfl).1 hx
    obtain ⟨z, hz⟩ := (θ p 1 rfl).surjective g.hom
    have hd : x = (R'.complex.d 1 0).hom z := by
      refine (θ (p + 1) 0 (add_zero _)).injective ?_
      rw [hθ p 0 rfl (add_zero _) z, hz]
      exact (congrArg ModuleCat.Hom.hom hg).symm
    rw [hd]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom R'.complex_d_comp_π_f_zero) z

include θ hθ hR had in
/-- The element acts locally nilpotently on the dual module. -/
theorem exists_pow_op_smul_eq_zero (hl : 0 < l) (hnil : ∀ m : M, ∃ a : ℕ, v ^ a • m = 0) (m' : M') :
    ∃ a : ℕ, op v ^ a • m' = 0 := by
  let π : R'.complex.X 0 ⟶ M' := R'.π.f 0
  have hπ : Epi π := inferInstanceAs (Epi (R'.π.f 0))
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective π).1 hπ m'
  let φ : R.complex.X l ⟶ ModuleCat.of A A := ModuleCat.ofHom (θ l 0 (add_zero l) x)
  obtain ⟨a, ha⟩ := exists_pow_comp_rightMul_eq_zero had hnil l
    (R.extMk φ (l + 1) rfl (hR.eq_of_src _ _))
  rw [extMk_comp_rightMulHom_iterate R hR φ a] at ha
  refine ⟨a, ?_⟩
  rw [← map_smul]
  refine π_eq_zero_of_extMk_eq_zero R R' θ hθ hR hl ?_
  refine Eq.trans ?_ ha
  congr 1
  rw [map_smul, ← op_pow]
  exact ModuleCat.hom_ext (LinearMap.ext fun y => rfl)

end Semipurity
