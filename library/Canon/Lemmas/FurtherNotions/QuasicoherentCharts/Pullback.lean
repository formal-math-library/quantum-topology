import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.Hom

/-!
# Maps from a pullback are given on affine opens

For a morphism `f : Y ⟶ X` and affine opens of `X` that cover it and are closed under intersection,
a map from the pullback of a quasi-coherent sheaf is given by semilinear maps on the sections over
the members. It is an isomorphism when these are base changes.

## Main results

* `QuasicoherentCharts.pullback_hom_ext`, `QuasicoherentCharts.exists_pullback_hom`
* `QuasicoherentCharts.exists_pullback_iso`
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules.QuasicoherentCharts

/-- A map of quasi-coherent sheaves that is bijective on the sections over affine opens that cover
the scheme is an isomorphism. -/
theorem isIso_of_app {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    {κ : Type*} {V : κ → X.Opens} (hV : ∀ k, IsAffineOpen (V k)) (hcov : ∀ x, ∃ k, x ∈ V k)
    (f : M ⟶ N) (h : ∀ k, Function.Bijective (f.app (V k))) : IsIso f := by
  refine isIso_of_bijective_app_affine f (fun U => ∃ k, ∃ c : Γ(X, V k), X.basicOpen c = U)
    (fun x U hx => ?_) ?_
  · obtain ⟨k, hk⟩ := hcov x
    obtain ⟨c, hc, hxc⟩ := (hV k).exists_basicOpen_le ⟨x, hx⟩ hk
    exact ⟨_, ⟨k, c, rfl⟩, hxc, hc⟩
  · rintro _ ⟨k, c, rfl⟩
    have hu (n : ℕ) : IsUnit (X.fres (X.basicOpen_le c) c ^ n) := (isUnit_fres le_rfl).pow n
    refine ⟨(injective_iff_map_eq_zero (f.app (X.basicOpen c)).hom).2 fun s hs => ?_, fun t => ?_⟩
    · obtain ⟨n, m, hm⟩ := exists_res_eq_fres_pow_smul (hV k) c s
      have h0 : N.res (X.basicOpen_le c) (f.app (V k) m) = 0 := by
        rw [← app_res, hm, Hom.app_smul]
        exact (congrArg _ hs).trans (smul_zero _)
      obtain ⟨j, hj⟩ := (isLocalizingOn_of_isAffineOpen (hV k)).exists_torsion c _ h0
      have h1 : c ^ j • m = 0 := (h k).1 (by rw [Hom.app_smul, hj, map_zero])
      have h2 := congrArg (M.res (X.basicOpen_le c)) h1
      rwa [res_smul', map_pow, res_zero, (hu j).smul_eq_zero, hm, (hu n).smul_eq_zero] at h2
    · obtain ⟨n, m', hm⟩ := exists_res_eq_fres_pow_smul (hV k) c t
      obtain ⟨m, rfl⟩ := (h k).2 m'
      refine ⟨(hu n).unit⁻¹ • M.res (X.basicOpen_le c) m, (hu n).smul_left_cancel.1 ?_⟩
      rw [← hm, ← app_res, ← Hom.app_smul]
      exact congrArg _ (smul_inv_smul (hu n).unit _)

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {E : X.Modules} [E.IsQuasicoherent] {F : Y.Modules}
  {κ : Type u} {V : κ → X.Opens} {W : κ → Y.Opens} (hV : ∀ k, IsAffineOpen (V k))
  (hcov : ∀ x, ∃ k, x ∈ V k) (hW : ∀ k, W k = f ⁻¹ᵁ V k)

include hV hcov in
/-- Maps from a pullback agree if they do so on the sections pulled back from affine opens. -/
theorem pullback_hom_ext {φ ψ : (pullback f).obj E ⟶ F}
    (h : ∀ k m, φ.app (W k) (pullbackSectionHom f E (hW k).le m) =
      ψ.app (W k) (pullbackSectionHom f E (hW k).le m)) : φ = ψ := by
  obtain rfl : W = fun k => f ⁻¹ᵁ V k := funext hW
  refine ((pullbackPushforwardAdjunction f).homEquiv E F).injective
    (hom_ext_of_app hV hcov fun k m => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have e : pullbackSectionHom f E (hW k).le m =
      ((pullbackPushforwardAdjunction f).unit.app E).app (V k) m := res_self _
  have h' := h k m
  rw [e] at h'
  exact h'

include hV hcov in
/-- Maps from a pullback are given on affine opens. -/
theorem exists_pullback_hom [Preorder κ] (hmono : ∀ {k l}, k ≤ l → V l ≤ V k)
    (hinf : ∀ k l, ∃ q, k ≤ q ∧ l ≤ q ∧ V k ⊓ V l ≤ V q) (δ : ∀ k, Γ(E, V k) →+ Γ(F, W k))
    (hsmul : ∀ k (a : Γ(X, V k)) m, δ k (a • m) = f.appLE (V k) (W k) (hW k).le a • δ k m)
    (hres : ∀ {k l} (h : k ≤ l) (h' : W l ≤ W k) m,
      F.res h' (δ k m) = δ l (E.res (hmono h) m)) :
    ∃ φ : (pullback f).obj E ⟶ F, ∀ k m,
      φ.app (W k) (pullbackSectionHom f E (hW k).le m) = δ k m := by
  obtain rfl : W = fun k => f ⁻¹ᵁ V k := funext hW
  obtain ⟨g, hg, -⟩ := existsUnique_hom (M := E) (N := (pushforward f).obj F) (V := V) (φ := δ) hV
    (fun k a m => (hsmul k a m).trans (by rw [Hom.appLE_eq_app]; rfl)) (fun _ _ => hmono) hinf
    (fun k l h m => hres h _ m) hcov
  obtain ⟨φ, rfl⟩ := ((pullbackPushforwardAdjunction f).homEquiv E F).surjective g
  rw [Adjunction.homEquiv_unit] at hg
  exact ⟨φ, fun k m => (congrArg (φ.app (f ⁻¹ᵁ V k)) (res_self _)).trans (hg k m)⟩

include hV hcov in
/-- A quasi-coherent sheaf whose sections over affine opens are base changes is a pullback. -/
theorem exists_pullback_iso [Preorder κ] [F.IsQuasicoherent] (hmono : ∀ {k l}, k ≤ l → V l ≤ V k)
    (hinf : ∀ k l, ∃ q, k ≤ q ∧ l ≤ q ∧ V k ⊓ V l ≤ V q) (hW' : ∀ k, IsAffineOpen (W k))
    (δ : ∀ k, Γ(E, V k) →+ Γ(F, W k))
    (hδ : ∀ k, (f.appLE (V k) (W k) (hW k).le).hom.IsBaseChangeMap (δ k))
    (hres : ∀ {k l} (h : k ≤ l) (h' : W l ≤ W k) m,
      F.res h' (δ k m) = δ l (E.res (hmono h) m)) :
    ∃ φ : (pullback f).obj E ≅ F, ∀ k m,
      φ.hom.app (W k) (pullbackSectionHom f E (hW k).le m) = δ k m := by
  obtain ⟨φ, hφ⟩ := exists_pullback_hom f hV hcov hW hmono hinf δ (fun k => (hδ k).map_smul) hres
  have : ((pullback f).obj E).IsQuasicoherent := isQuasicoherent_pullback_obj f E
  have hcovW (y : Y) : ∃ k, y ∈ W k := by
    obtain ⟨k, hk⟩ := hcov (f y)
    exact ⟨k, (hW k).ge hk⟩
  have : IsIso φ := isIso_of_app hW' hcovW φ fun k =>
    (isBaseChangeMap_pullbackSection f E (hV k) (hW' k) (hW k).le).bijective_of_comp (hδ k)
      { (φ.app (W k)).hom with map_smul' := φ.app_smul } (hφ k)
  exact ⟨asIso φ, hφ⟩

end AlgebraicGeometry.Scheme.Modules.QuasicoherentCharts
