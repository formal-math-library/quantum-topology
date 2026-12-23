/-
Realisations of anyon models and realisations of fusion rules.
-/
import Canon.Lemmas.FSymbol.Braided
import Canon.Lemmas.FSymbol.Fusion
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Published2.AnyonModel.Realization
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Realisations of anyon models and of fusion rules

A realisation of multiplicity-free fusion rules by basis vectors and dual basis vectors,
`FSymbol.Realization`, in a braided fusion category realises the anyon model of its own F- and
R-symbols, and every realisation of an anyon model arises in this way.

* `Published2.AnyonModel.Realization.ofFSymbol`
* `Published2.AnyonModel.Realization.exists_fSymbol`
-/

universe w v u

namespace Published2.AnyonModel.Realization

open CategoryTheory MonoidalCategory TensorCat

variable {M : Type w} [Fintype M] {N : M → M → M → Prop} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]

/-- The realisation of the anyon model of the F- and R-symbols of a realisation of fusion rules
that generates a braided fusion category. -/
def ofFSymbol [MonoidalPreadditive C] (hC : IsFusion ℂ C) (ρ : FSymbol.Realization ℂ C N)
    (hρ : ρ.Generates) : Realization N ρ.fSymbol ρ.rSymbol C where
  obj := ρ.X
  vertex := ρ.v
  isFusion := hC
  simple_obj := ρ.simple hρ
  eq_of_iso a b := fun ⟨e⟩ ↦ by
    have := ρ.simple hρ a
    by_contra h
    exact id_nonzero (ρ.X a) (by
      rw [← e.hom_inv_id, ρ.hom_eq_zero a b h e.hom, Limits.zero_comp])
  exists_iso X _ := (ρ.exists_iso_of_simple hρ X).imp fun _ ⟨e⟩ ↦ ⟨e.symm⟩
  vertex_ne_zero_iff a b c := by
    have := ρ.simple hρ c
    refine ⟨fun h ↦ by_contra fun h' ↦ h (ρ.v_eq_zero a b c h'), fun h h' ↦ ?_⟩
    exact id_nonzero (ρ.X c) (by rw [← ρ.v_w a b c h, h', Limits.zero_comp])
  exists_eq_smul a b c f := ⟨_, ρ.eq_coeff_smul_v f⟩
  associator a b c u e _ _ := ρ.assoc_hom a b c u e
  braiding a b c _ := ρ.v_braiding a b c

/-- The labels of an anyon model are the isomorphism classes of simple objects. -/
theorem card_simpleClass {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}
    (ρ : Realization N F R C) : Nat.card (SimpleClass C) = Fintype.card M := by
  have := ρ.simple_obj
  have e : M ≃ SimpleClass C := .ofBijective (fun a ↦ .mk (ρ.obj a))
    ⟨fun a b h ↦ ρ.eq_of_iso a b ((SimpleClass.mk_eq_mk_iff _ _).1 h), fun x ↦
      (ρ.exists_iso x.out inferInstance).imp fun a h ↦
        ((SimpleClass.mk_eq_mk_iff _ _).2 (h.map Iso.symm)).trans x.mk_out⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]

/-- When the braiding multiplies some non-zero vector of the splitting space `V_c^{aa}` by `r`, then
`c` occurs in `a × a` and the R-symbol is `r`. -/
theorem allowed_and_eq_of_braiding {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}
    (ρ : Realization N F R C) {a c : M} {X Y : C} (ea : ρ.obj a ≅ X) (ec : ρ.obj c ≅ Y)
    {f : Y ⟶ X ⊗ X} (hf : f ≠ 0) {r : ℂ} (h : f ≫ (β_ X X).hom = r • f) :
    N a a c ∧ R a a c = r := by
  have hf' : ec.hom ≫ f ≫ (ea.inv ⊗ₘ ea.inv) ≠ 0 := fun h' ↦ hf (by
    rw [← cancel_epi ec.hom, ← cancel_mono (ea.inv ⊗ₘ ea.inv), Category.assoc, h']
    simp)
  obtain ⟨t, ht⟩ := ρ.exists_eq_smul a a c (ec.hom ≫ f ≫ (ea.inv ⊗ₘ ea.inv))
  have hN : N a a c := (ρ.vertex_ne_zero_iff a a c).1 fun h' ↦ hf' (by rw [ht, h', smul_zero])
  refine ⟨hN, smul_left_injective ℂ hf' ?_⟩
  trans (ec.hom ≫ f ≫ (ea.inv ⊗ₘ ea.inv)) ≫ (β_ (ρ.obj a) (ρ.obj a)).hom
  · rw [ht, Linear.smul_comp, ρ.braiding a a c hN, smul_comm]
  · simp only [Category.assoc, BraidedCategory.braiding_naturality]
    rw [reassoc_of% h, Linear.smul_comp, Linear.comp_smul]

/-- The vacuum occurs in its product with itself. -/
theorem allowed_unit {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}
    (ρ : Realization N F R C) {e : M} (i : ρ.obj e ≅ 𝟙_ C) : N e e e := by
  have : Simple (𝟙_ C) := ρ.isFusion.simple_unit
  refine (ρ.allowed_and_eq_of_braiding (r := 1) i i (f := (λ_ (𝟙_ C)).inv)
    (fun h ↦ id_nonzero (𝟙_ C) ?_) ?_).1
  · rw [← (λ_ (𝟙_ C)).inv_hom_id, h, Limits.zero_comp]
  · rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, one_smul, unitors_inv_equal]

omit [BraidedCategory C] in
/-- The F-symbols of a realisation of fusion rules are the coefficients of the right trees in the
left trees. -/
private theorem fSymbol_eq [DecidableEq M] [∀ a b c, Decidable (N a b c)] [MonoidalPreadditive C]
    (ρ : FSymbol.Realization ℂ C N) {a b c u e f : M} {F : M → ℂ}
    (h : ρ.v e c u ≫ (ρ.v a b e ▷ ρ.X c) ≫ (α_ (ρ.X a) (ρ.X b) (ρ.X c)).hom =
      ∑ f, F f • (ρ.v a f u ≫ (ρ.X a ◁ ρ.v b c f))) (h₁ : N b c f) (h₂ : N a f u) :
    ρ.fSymbol a b c u e f = F f := by
  have h' := congrArg (fun t ↦ ρ.coeff u (t ≫ ρ.X a ◁ ρ.w b c f ≫ ρ.w a f u)) h
  simp only [Category.assoc, Preadditive.sum_comp, ρ.coeff_sum, Linear.smul_comp, ρ.coeff_smul,
    ρ.coeff_right_right] at h'
  refine h'.trans ?_
  rw [Fintype.sum_eq_single f fun x hx ↦ by rw [if_neg fun h ↦ hx h.1, mul_zero],
    if_pos ⟨rfl, h₁, h₂⟩, mul_one]

/-- The R-symbols of a realisation of fusion rules are the factors of the braiding. -/
theorem rSymbol_eq (ρ : FSymbol.Realization ℂ C N) {a b c : M} {r : ℂ}
    (h : ρ.v a b c ≫ (β_ (ρ.X a) (ρ.X b)).hom = r • ρ.v b a c) (h' : N b a c) :
    ρ.rSymbol a b c = r := by
  rw [FSymbol.Realization.rSymbol, ← Category.assoc, h, Linear.smul_comp, ρ.coeff_smul,
    ρ.v_w _ _ _ h', ρ.coeff_id, mul_one]

/-- Every realisation of an anyon model comes from a realisation of its fusion rules whose F- and
R-symbols are those of the model at the allowed labels. -/
theorem exists_fSymbol [DecidableEq M] [∀ a b c, Decidable (N a b c)]
    {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ} (ρ : Realization N F R C) :
    ∃ (_ : MonoidalPreadditive C) (ρ' : FSymbol.Realization ℂ C N), ρ'.Generates ∧ ρ'.X = ρ.obj ∧
      (∀ a b c u e f, N a b e → N e c u → N b c f → N a f u →
        ρ'.fSymbol a b c u e f = F a b c u e f) ∧
      ∀ a b c, N a b c → ρ'.rSymbol a b c = R a b c := by
  obtain ⟨X, v, hC, hs, hinj, hsurj, hne, hsm, ha, hb⟩ := ρ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have o := FSymbol.homOrthogonal_of_simple (k := ℂ) X hs hinj
  have hd := FSymbol.nonempty_decomposition_of_simple (k := ℂ) X hsurj
  obtain ⟨ρ₀, rfl⟩ := FSymbol.Realization.exists_of_decomposition (k := ℂ) (N := N) X o
    (fun s f ↦ have := hs s; FSymbol.exists_eq_smul_id_of_simple (X s) f)
    (fun s ↦ have := hs s; id_nonzero (X s)) (fun s t ↦ hd _)
    (fun s t u h ↦ (finrank_eq_one_iff_of_nonzero' _ ((hne s t u).2 h)).2 fun f ↦
      (hsm s t u f).imp fun _ ↦ Eq.symm)
    (fun s t u h ↦ by
      have h0 : v s t u = 0 := by_contra fun h' ↦ h ((hne s t u).1 h')
      have : Subsingleton (X u ⟶ X s ⊗ X t) := subsingleton_of_forall_eq 0 fun f ↦ by
        obtain ⟨c, rfl⟩ := hsm s t u f
        rw [h0, smul_zero]
      exact Module.finrank_zero_of_subsingleton)
  have hg (a b c : M) : ∃ g : ℂˣ, v a b c = (g : ℂ) • ρ₀.v a b c := by
    by_cases h : N a b c
    · refine ⟨Units.mk0 (ρ₀.coeff c (v a b c ≫ ρ₀.w a b c)) fun h0 ↦ (hne a b c).2 h ?_,
        ρ₀.eq_coeff_smul_v _⟩
      rw [ρ₀.eq_coeff_smul_v (v a b c), h0, zero_smul]
    · exact ⟨1, by rw [ρ₀.v_eq_zero a b c h, smul_zero]; exact not_not.1 (mt (hne a b c).1 h)⟩
  choose g hg using hg
  obtain rfl : v = (ρ₀.rescale g).v := funext fun a ↦ funext fun b ↦ funext fun c ↦ hg a b c
  exact ⟨inferInstance, ρ₀.rescale g, FSymbol.Realization.generates_of_decomposition _ hd, rfl,
    fun a b c u e f h₁ h₂ h₃ h₄ ↦ fSymbol_eq (ρ₀.rescale g) (ha a b c u e h₁ h₂) h₃ h₄,
    fun a b c h ↦ rSymbol_eq (ρ₀.rescale g) (hb a b c h) ((ρ₀.rescale g).symmFusion h)⟩

end Published2.AnyonModel.Realization
