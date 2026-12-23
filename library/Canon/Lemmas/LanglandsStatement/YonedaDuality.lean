import Canon.Lemmas.LanglandsStatement.ExtDegeneration
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Duality by the Yoneda pairing, by descent from generators

Let `O` be an object of a linear abelian category and `N` a number. The Yoneda pairing sends
`Ext^i(O, M)` to the maps from `Ext^j(M, O)` to `Ext^N(O, O)`, `i + j = N`. If a class of objects is
covered, with kernels in the class, by generators `G` with `Ext^i(O, G) = 0` for `i < N`,
`Ext^j(G, O) = 0` for `j > 0` and a bijective pairing in degree `(N, 0)`, and if `Ext^{N+1}(O, -)`
vanishes on the class, then the pairing is bijective on the whole class in all degrees. For
D-modules on a projective variety this is Poincaré duality: it turns de Rham cohomology into
compactly supported de Rham cohomology, the generators being the induced modules of negative line
bundles.

## Main results

* `LanglandsStatement.yonedaMap_bijective`: the duality.
* `LanglandsStatement.subsingleton_ext_of_lt`: nothing in degrees above `N`.
-/

noncomputable section

open CategoryTheory Abelian

universe w v u t

namespace LanglandsStatement

variable {k : Type t} [Field k] {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear k 𝒞]
  [HasExt.{w} 𝒞] (O : 𝒞) (N : ℕ)

variable (k) in
/-- The Yoneda pairing, as a map to the dual with values in `Ext^N(O, O)`. -/
def yonedaMap (M : 𝒞) (i j : ℕ) (h : i + j = N) :
    Ext O M i →ₗ[k] Ext M O j →ₗ[k] Ext O O N :=
  LinearMap.mk₂ k (fun x y => x.comp y h) (fun _ _ _ => Ext.add_comp _ _ _ _)
    (fun c x y => Ext.smul_comp x y h c) (fun _ _ _ => Ext.comp_add _ _ _ _)
    (fun c x y => Ext.comp_smul x y h c)

/-- The value of the Yoneda pairing. -/
theorem yonedaMap_apply {M : 𝒞} {i j : ℕ} (h : i + j = N) (x : Ext O M i) (y : Ext M O j) :
    yonedaMap k O N M i j h x y = x.comp y h := rfl

/-- A linear map killing the kernel of another factors through it, over a field. -/
theorem exists_comp_eq_of_ker_le {V W L : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup L] [Module k L] (g : V →ₗ[k] W) (φ : V →ₗ[k] L)
    (h : ∀ x, g x = 0 → φ x = 0) : ∃ ψ : W →ₗ[k] L, ψ.comp g = φ := by
  have hker : LinearMap.ker g ≤ LinearMap.ker φ := fun x hx => h x hx
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    (((LinearMap.ker g).liftQ φ hker).comp g.quotKerEquivRange.symm.toLinearMap)
  refine ⟨ψ, LinearMap.ext fun x => ?_⟩
  have := LinearMap.congr_fun hψ ⟨g x, LinearMap.mem_range_self g x⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at this
  rw [LinearMap.comp_apply, this, show g.quotKerEquivRange.symm ⟨g x, LinearMap.mem_range_self g x⟩
    = Submodule.Quotient.mk x from g.quotKerEquivRange_symm_apply_image x _]
  rfl

variable (P G : ObjectProperty 𝒞) (hGP : ∀ ⦃X⦄, G X → P X)
  (hcover : ∀ M, P M → ∃ (S : ShortComplex 𝒞) (_ : S.ShortExact) (_ : S.X₃ ≅ M), G S.X₂ ∧ P S.X₁)
  (hcd : ∀ ⦃M⦄, P M → Subsingleton (Ext O M (N + 1)))
  (hlow : ∀ ⦃X⦄, G X → ∀ i < N, Subsingleton (Ext O X i))
  (hproj : ∀ ⦃X⦄, G X → ∀ j, Subsingleton (Ext X O (j + 1)))
  (hgen : ∀ ⦃X⦄, G X → Function.Bijective (yonedaMap k O N X N 0 (add_zero N)))

/-- Bijectivity of the pairing depends only on the isomorphism class. -/
theorem yonedaMap_bijective_of_iso {M M' : 𝒞} (e : M ≅ M') {i j : ℕ} (h : i + j = N)
    (hb : Function.Bijective (yonedaMap k O N M i j h)) :
    Function.Bijective (yonedaMap k O N M' i j h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun ψ => ?_⟩
  · have h0 : x.comp (Ext.mk₀ e.inv) (add_zero i) = 0 := hb.1 <| by
      rw [map_zero]
      refine LinearMap.ext fun y => ?_
      have := LinearMap.congr_fun hx ((Ext.mk₀ e.inv).comp y (zero_add j))
      rw [yonedaMap_apply, LinearMap.zero_apply] at this ⊢
      rw [Ext.comp_assoc_of_second_deg_zero]
      exact this
    rw [← x.comp_mk₀_id, ← e.inv_hom_id, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero, h0, Ext.zero_comp]
  · obtain ⟨x, hx⟩ := hb.2 (ψ.comp
      (extPrecomp (k := k) e.inv O _))
    refine ⟨x.comp (Ext.mk₀ e.hom) (add_zero i), LinearMap.ext fun y => ?_⟩
    have := LinearMap.congr_fun hx ((Ext.mk₀ e.hom).comp y (zero_add j))
    simp only [yonedaMap_apply, LinearMap.comp_apply, extPrecomp, LinearMap.coe_mk, AddHom.coe_mk,
      Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp] at this
    rw [yonedaMap_apply, Ext.comp_assoc_of_second_deg_zero]
    exact this

include hGP hcover hcd hlow hproj hgen in
/-- The Yoneda pairing is bijective on the whole class in all degrees. -/
theorem yonedaMap_bijective : ∀ (j i : ℕ) (h : i + j = N) (M : 𝒞), P M →
    Function.Bijective (yonedaMap k O N M i j h) := by
  intro j
  induction j with
  | zero =>
    intro i h
    obtain rfl : i = N := by omega
    have hsurj : ∀ M, P M → Function.Surjective (yonedaMap k O i M i 0 h) := by
      intro M hM ψ
      obtain ⟨S, hS, e, hG, -⟩ := hcover M hM
      have := hS.epi_g
      let f : Ext M O 0 →ₗ[k] Ext S.X₂ O 0 :=
        (extPrecomp (k := k) (S.g ≫ e.hom) O _)
      have hf : Function.Injective f := Ext.precomp_mk₀_injective_of_epi O (S.g ≫ e.hom)
      obtain ⟨ψ', hψ'⟩ := exists_comp_eq_of_ker_le f ψ fun y hy => by
        rw [hf (hy.trans (map_zero f).symm), map_zero]
      obtain ⟨x, hx⟩ := (hgen hG).2 ψ'
      refine ⟨x.comp (Ext.mk₀ (S.g ≫ e.hom)) (add_zero i), LinearMap.ext fun y => ?_⟩
      rw [yonedaMap_apply, Ext.comp_assoc_of_second_deg_zero, ← yonedaMap_apply (k := k), hx]
      exact LinearMap.congr_fun hψ' y
    intro M hM
    obtain ⟨S, hS, e, hG, hK⟩ := hcover M hM
    refine yonedaMap_bijective_of_iso O i e h
      ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, ?_⟩
    · have := hcd hK
      obtain ⟨g, rfl⟩ := Ext.covariant_sequence_exact₃ O hS x rfl (Subsingleton.elim _ _)
      let f : Ext S.X₂ O 0 →ₗ[k] Ext S.X₁ O 0 :=
        (extPrecomp (k := k) S.f O _)
      obtain ⟨β, hβ⟩ := exists_comp_eq_of_ker_le f (yonedaMap k O i S.X₂ i 0 h g) fun y hy => by
        obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS O y hy
        rw [yonedaMap_apply, ← Ext.comp_assoc_of_second_deg_zero]
        exact LinearMap.congr_fun hx z
      obtain ⟨κ, rfl⟩ := hsurj _ hK β
      have hg : g = κ.comp (Ext.mk₀ S.f) (add_zero i) := (hgen hG).1 <| LinearMap.ext fun y => by
        rw [yonedaMap_apply _ _ _ (κ.comp _ _), Ext.comp_assoc_of_second_deg_zero]
        exact (LinearMap.congr_fun hβ y).symm
      rw [hg, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero,
        Ext.comp_zero]
    · intro ψ
      obtain ⟨S', hS', e', hG', -⟩ := hcover M hM
      obtain ⟨x, hx⟩ := hsurj M hM (ψ.comp
        (extPrecomp (k := k) e.hom O _))
      refine ⟨x.comp (Ext.mk₀ e.inv) (add_zero i), LinearMap.ext fun y => ?_⟩
      have := LinearMap.congr_fun hx ((Ext.mk₀ e.inv).comp y (zero_add 0))
      simp only [yonedaMap_apply, LinearMap.comp_apply, extPrecomp, LinearMap.coe_mk, AddHom.coe_mk,
        Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp] at this
      rw [yonedaMap_apply, Ext.comp_assoc_of_second_deg_zero]
      exact this
  | succ j ih =>
    intro i h M hM
    obtain ⟨S, hS, e, hG, hK⟩ := hcover M hM
    have h' : i + 1 + j = N := by omega
    have := hlow hG i (by omega)
    have := hproj hG j
    have hKb := ih (i + 1) h' S.X₁ hK
    have hGb := ih (i + 1) h' S.X₂ (hGP hG)
    refine yonedaMap_bijective_of_iso O N e h
      ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun ψ => ?_⟩
    · have h0 : x.comp hS.extClass rfl = 0 := hKb.1 <| by
        rw [map_zero]
        refine LinearMap.ext fun z => ?_
        rw [yonedaMap_apply, Ext.comp_assoc (a₂₃ := j + 1) _ _ _ rfl (add_comm 1 j) (by omega)]
        exact LinearMap.congr_fun hx _
      obtain ⟨g, rfl⟩ := Ext.covariant_sequence_exact₃ O hS x rfl h0
      rw [Subsingleton.elim g 0, Ext.zero_comp]
    · let δ : Ext S.X₁ O j →ₗ[k] Ext S.X₃ O (j + 1) := extConnecting hS.extClass O j
      obtain ⟨κ, hκ⟩ := hKb.2 (ψ.comp δ)
      have h0 : κ.comp (Ext.mk₀ S.f) (add_zero (i + 1)) = 0 := hGb.1 <| by
        rw [map_zero]
        refine LinearMap.ext fun y => ?_
        rw [yonedaMap_apply, Ext.comp_assoc_of_second_deg_zero, ← yonedaMap_apply (k := k), hκ,
          LinearMap.comp_apply, show δ ((Ext.mk₀ S.f).comp y (zero_add j)) = 0 from
            hS.extClass_comp_assoc (h := add_comm 1 j) y, map_zero, LinearMap.zero_apply]
      obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₁ O hS κ h0 rfl
      refine ⟨x, LinearMap.ext fun y => ?_⟩
      obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hS O y (Subsingleton.elim _ _)
        (add_comm 1 j)
      have := LinearMap.congr_fun hκ z
      rw [yonedaMap_apply, Ext.comp_assoc (a₂₃ := j + 1) _ _ _ rfl (add_comm 1 j) (by omega)]
        at this
      exact this

include hGP hcover hcd hlow hproj hgen in
/-- Above degree `N` there are no `Ext` groups into `O` from the class, unless `Ext^N(O, O)` is
zero. -/
theorem subsingleton_ext_of_lt [Nontrivial (Ext O O N)] (hN : 0 < N) :
    ∀ (j : ℕ), N < j → ∀ M, P M → Subsingleton (Ext M O j) := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj M hM
    obtain ⟨S, hS, e, hG, hK⟩ := hcover M hM
    have := hproj hG j
    have hzero : Subsingleton (Ext S.X₁ O j) := by
      rcases Nat.lt_or_ge N j with hlt | hge
      · exact ih hlt _ hK
      obtain rfl : j = N := by omega
      have hhom : Subsingleton (Ext O S.X₁ 0) := by
        have := hlow hG 0 hN
        have := hS.mono_f
        exact (Ext.postcomp_mk₀_injective_of_mono O S.f).subsingleton
      have hsub : Subsingleton (Ext S.X₁ O j →ₗ[k] Ext O O j) :=
        (yonedaMap_bijective O j P G hGP hcover hcd hlow hproj hgen j 0 (zero_add j) _ hK).2
          |>.subsingleton
      refine subsingleton_of_forall_eq 0 fun z => ?_
      by_contra hz
      obtain ⟨u, hu⟩ := exists_ne (0 : Ext O O j)
      obtain ⟨φ, hφ⟩ := exists_comp_eq_of_ker_le (k := k) (LinearMap.toSpanSingleton k _ z)
        (LinearMap.toSpanSingleton k _ u) fun c hc => by
          obtain rfl : c = 0 := (smul_eq_zero.1 hc).resolve_right hz
          exact map_zero _
      refine hu ?_
      have h1 := LinearMap.congr_fun hφ 1
      rw [Subsingleton.elim φ 0] at h1
      simpa using h1.symm
    refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS O ((Ext.mk₀ e.hom).comp y (zero_add _))
      (Subsingleton.elim _ _) (add_comm 1 j)
    rw [Subsingleton.elim z 0, Ext.comp_zero] at hz
    rw [← Ext.mk₀_id_comp y, ← e.inv_hom_id, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, ← hz, Ext.comp_zero]

end LanglandsStatement
