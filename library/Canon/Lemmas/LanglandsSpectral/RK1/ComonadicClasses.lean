/-
Degree-two endomorphisms killed by a comonadic functor.
-/
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Degree-two endomorphisms killed by a comonadic functor

Let `F` be a triangulated functor with a right adjoint whose counit is split with kernel the shift
by minus one, such that there are no maps downwards between objects over the shifts of an object
`x`.  The cone of the unit at an object `a` over `x` lies over `x⟦-1⟧`, so it is `a⟦-1⟧`, and its
connecting map is a class `c : a ⟶ a⟦2⟧` through which every class killed by `F` factors.  For
the atlas `pt ⟶ B 𝔾ₘ` of de Rham stacks this is the first Chern class.

See more: Lurie, *Higher algebra*, Section 4.7.3.

## Main results

* `LanglandsSpectral.RK1.nonempty_iso_cone_unit`: the cone of the unit after `F`;
* `LanglandsSpectral.RK1.bijective_map_of_splitting_counit`: full faithfulness over `x`;
* `LanglandsSpectral.RK1.exists_class_generating_kernel`: the class and its freeness.
-/

open CategoryTheory Limits Pretriangulated

namespace LanglandsSpectral.RK1

variable {E C : Type*} [Category* E] [Category* C] [HasZeroObject E] [HasZeroObject C]
  [Preadditive E] [Preadditive C] [HasShift E ℤ] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated E] [Pretriangulated C] {F : E ⥤ C} [F.CommShift ℤ] [F.IsTriangulated]
  {G : C ⥤ E} (adj : F ⊣ G)

variable {M' : C ⥤ C} (hM' : ∀ y, Nonempty (M'.obj y ≅ y⟦(-1 : ℤ)⟧)) {ι : M' ⟶ G ⋙ F}
  {w : ∀ y, ι.app y ≫ adj.counit.app y = 0}
  (hs : ∀ y, Nonempty (ShortComplex.mk _ _ (w y)).Splitting)

include hM' hs in
/-- The cone of the unit at `b` lies over the shift by minus one of the value at `b`. -/
theorem nonempty_iso_cone_unit {b K : E} {β : G.obj (F.obj b) ⟶ K} {δ : K ⟶ b⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj.unit.app b) β δ ∈ distTriang E) :
    Nonempty (F.obj K ≅ (F.obj b)⟦(-1 : ℤ)⟧) := by
  obtain ⟨S⟩ := hs (F.obj b)
  obtain ⟨e⟩ := hM' (F.obj b)
  have hFT := F.map_distinguished _ hT
  let f : F.obj b ⟶ F.obj (G.obj (F.obj b)) := F.map (adj.unit.app b)
  let g : F.obj (G.obj (F.obj b)) ⟶ F.obj K := F.map β
  let ε : F.obj (G.obj (F.obj b)) ⟶ F.obj b := adj.counit.app (F.obj b)
  have hfε : f ≫ ε = 𝟙 _ := adj.left_triangle_components b
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hFT
  -- the section of the cokernel killed by the counit
  have hk : (𝟙 _ - ε ≫ f) ≫ g = g := by simp [hfg]
  have h3 : (F.mapTriangle.obj (Triangle.mk (adj.unit.app b) β δ)).mor₃ = 0 := by
    have : Mono f := (SplitMono.mk ε hfε).mono
    exact (Triangle.mor₃_eq_zero_iff_mono₁ _ hFT).2 this
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F.obj K ⟶ F.obj (G.obj (F.obj b)), 𝟙 (F.obj K) = t₀ ≫ g :=
    Triangle.coyoneda_exact₃ _ hFT (𝟙 (F.obj K)) (by rw [h3]; exact comp_zero)
  let t : F.obj K ⟶ F.obj (G.obj (F.obj b)) := t₀ ≫ (𝟙 _ - ε ≫ f)
  have htg : t ≫ g = 𝟙 _ := (Category.assoc _ _ _).trans ((congrArg (t₀ ≫ ·) hk).trans ht₀.symm)
  have hte : t ≫ ε = 0 := by
    show (t₀ ≫ (𝟙 _ - ε ≫ f)) ≫ ε = 0
    rw [Category.assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc, hfε,
      Category.comp_id, sub_self, comp_zero]
  let rS : F.obj (G.obj (F.obj b)) ⟶ M'.obj (F.obj b) := S.r
  let iS : M'.obj (F.obj b) ⟶ F.obj (G.obj (F.obj b)) := ι.app (F.obj b)
  let sS : F.obj b ⟶ F.obj (G.obj (F.obj b)) := S.s
  have hid : rS ≫ iS + ε ≫ sS = 𝟙 _ := S.id
  have hfr : g ≫ t = 𝟙 _ - ε ≫ f := by
    have hep : (g ≫ t - (𝟙 _ - ε ≫ f)) ≫ g = 0 := by simp [htg, hk]
    obtain ⟨h, hh⟩ : ∃ h : F.obj (G.obj (F.obj b)) ⟶ F.obj b,
        g ≫ t - (𝟙 _ - ε ≫ f) = h ≫ f := Triangle.coyoneda_exact₂ _ hFT _ hep
    have h0 : h = 0 := by
      have := congrArg (· ≫ ε) hh
      simpa [hte, hfε] using this.symm
    rwa [h0, zero_comp, sub_eq_zero] at hh
  have hw : iS ≫ ε = 0 := w (F.obj b)
  have hr : iS ≫ rS = 𝟙 _ := S.f_r
  refine ⟨({ hom := t ≫ rS, inv := iS ≫ g, hom_inv_id := ?_, inv_hom_id := ?_ } :
    F.obj K ≅ M'.obj (F.obj b)) ≪≫ e⟩
  · calc (t ≫ rS) ≫ iS ≫ g = t ≫ (rS ≫ iS) ≫ g := by simp
      _ = 𝟙 _ := by rw [eq_sub_of_add_eq hid]; simp [htg, reassoc_of% hte]
  · calc (iS ≫ g) ≫ t ≫ rS = iS ≫ (g ≫ t) ≫ rS := by simp
      _ = 𝟙 _ := by rw [hfr]; simp [hr, reassoc_of% hw]

include adj hM' hs in
/-- **Full faithfulness between objects over `x`.** -/
theorem bijective_map_of_splitting_counit {x : C} (hdown : ∀ (a b : E) (i i' : ℤ), i' < i →
      Nonempty (F.obj a ≅ x⟦i⟧) → Nonempty (F.obj b ≅ x⟦i'⟧) → ∀ φ : a ⟶ b, φ = 0) {a b : E}
          (ha : Nonempty (F.obj a ≅ x))
    (hb : Nonempty (F.obj b ≅ x)) : Function.Bijective (F.map : (a ⟶ b) → _) := by
  obtain ⟨K, β, δ, hT⟩ := distinguished_cocone_triangle (adj.unit.app b)
  obtain ⟨eK⟩ := nonempty_iso_cone_unit adj hM' hs hT
  obtain ⟨eb⟩ := hb
  have ha₀ : Nonempty (F.obj a ≅ x⟦(0 : ℤ)⟧) := ha.map (· ≪≫ ((shiftFunctorZero C ℤ).app x).symm)
  have hK : ∀ φ : a ⟶ K, φ = 0 := hdown a K 0 (-1) (by omega) ha₀
    ⟨eK ≪≫ (shiftFunctor C (-1 : ℤ)).mapIso eb⟩
  have hK' : ∀ φ : a ⟶ K⟦(-1 : ℤ)⟧, φ = 0 := hdown a _ 0 (-2) (by omega) ha₀
    ⟨(F.commShiftIso (-1 : ℤ)).app K ≪≫ (shiftFunctor C (-1 : ℤ)).mapIso
      (eK ≪≫ (shiftFunctor C (-1 : ℤ)).mapIso eb) ≪≫
        ((shiftFunctorAdd' C (-1 : ℤ) (-1) (-2) (by omega)).app x).symm⟩
  have hnat : ∀ φ : a ⟶ b, φ ≫ adj.unit.app b = adj.homEquiv a (F.obj b) (F.map φ) := fun φ => by
    rw [Adjunction.homEquiv_unit]
    exact adj.unit.naturality φ
  refine ⟨fun φ ψ h => sub_eq_zero.1 ?_, fun g => ?_⟩
  · obtain ⟨χ, hχ⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (φ - ψ)
      (show (φ - ψ) ≫ adj.unit.app b = 0 by rw [Preadditive.sub_comp, hnat, hnat, h, sub_self])
    rw [hχ, hK' χ]
    exact zero_comp
  · obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₂ _ hT (adj.homEquiv a (F.obj b) g) (hK _)
    exact ⟨φ, (adj.homEquiv a (F.obj b)).injective ((hnat φ).symm.trans hφ.symm)⟩

include adj hM' hs in
/-- **The class of the cone of the unit.**  There is a degree-two endomorphism killed by `F`
through which all such endomorphisms factor, freely when `F a` has no degree-one endomorphism. -/
theorem exists_class_generating_kernel {a : E} (hdown : ∀ (a' b : E) (i i' : ℤ), i' < i →
      Nonempty (F.obj a' ≅ (F.obj a)⟦i⟧) → Nonempty (F.obj b ≅ (F.obj a)⟦i'⟧) →
      ∀ φ : a' ⟶ b, φ = 0) :
    ∃ c : a ⟶ a⟦(2 : ℤ)⟧, F.map c = 0 ∧
      (∀ e : a ⟶ a⟦(2 : ℤ)⟧, F.map e = 0 → ∃ φ : a ⟶ a, e = φ ≫ c) ∧
      ((∀ θ : F.obj a ⟶ (F.obj a)⟦(1 : ℤ)⟧, θ = 0) → ∀ φ : a ⟶ a, φ ≫ c = 0 → φ = 0) := by
  obtain ⟨K, β, δ, hT⟩ := distinguished_cocone_triangle (adj.unit.app a)
  obtain ⟨eK⟩ := nonempty_iso_cone_unit adj hM' hs hT
  let T' := (Triangle.mk (adj.unit.app a) β δ).invRotate
  have hT' : T' ∈ distTriang E := inv_rot_of_distTriang _ hT
  let z : E := K⟦(-1 : ℤ)⟧
  let d : z ⟶ a := T'.mor₁
  have := adj.right_adjoint_additive
  have hfactor : ∀ {v : E} (e' : v ⟶ a), F.map e' = 0 → ∃ ψ : v ⟶ z, e' = ψ ≫ d :=
    fun {v} e' he => Triangle.coyoneda_exact₂ T' hT' e' (show e' ≫ adj.unit.app a = 0 from
      (adj.unit.naturality e').trans (by
        rw [Functor.comp_map, he, G.map_zero]; exact comp_zero))
  have hFd : F.map d = 0 := by
    have h : F.map d ≫ F.map (adj.unit.app a) = 0 := by
      rw [← F.map_comp]
      exact (congrArg F.map (comp_distTriang_mor_zero₁₂ _ hT')).trans (F.map_zero _ _)
    simpa using congrArg (· ≫ adj.counit.app (F.obj a)) h
  -- `z⟦2⟧` lies over `F a`, so it is `a`
  have hz : Nonempty (F.obj (z⟦(2 : ℤ)⟧) ≅ F.obj a) :=
    ⟨(F.commShiftIso (2 : ℤ)).app z ≪≫ (shiftFunctor C (2 : ℤ)).mapIso
      ((F.commShiftIso (-1 : ℤ)).app K ≪≫ (shiftFunctor C (-1 : ℤ)).mapIso eK ≪≫
        ((shiftFunctorAdd' C (-1 : ℤ) (-1) (-2) (by omega)).app _).symm) ≪≫
      ((shiftFunctorAdd' C (-2 : ℤ) 2 0 (by omega)).app _).symm ≪≫
      (shiftFunctorZero C ℤ).app _⟩
  have hbij := fun {p q : E} (hp : Nonempty (F.obj p ≅ F.obj a))
    (hq : Nonempty (F.obj q ≅ F.obj a)) =>
      bijective_map_of_splitting_counit adj hM' hs hdown hp hq
  obtain ⟨ez⟩ := hz
  obtain ⟨u, hu⟩ := (hbij ⟨ez⟩ ⟨Iso.refl _⟩).2 ez.hom
  obtain ⟨v, hv⟩ := (hbij ⟨Iso.refl _⟩ ⟨ez⟩).2 ez.inv
  let θ : z⟦(2 : ℤ)⟧ ≅ a := ⟨u, v, (hbij ⟨ez⟩ ⟨ez⟩).1 (by simp [hu, hv]),
    (hbij ⟨Iso.refl _⟩ ⟨Iso.refl _⟩).1 (by simp [hu, hv])⟩
  let ρ : a⟦(-2 : ℤ)⟧⟦(2 : ℤ)⟧ ≅ a :=
    ((shiftFunctorAdd' E (-2 : ℤ) 2 0 (by omega)).app a).symm ≪≫ (shiftFunctorZero E ℤ).app a
  have hFnat : ∀ {p q : E} (r : p ⟶ q) (n : ℤ),
      F.map ((shiftFunctor E n).map r) ≫ ((F.commShiftIso n).app q).hom =
        ((F.commShiftIso n).app p).hom ≫ (F.map r)⟦n⟧' := fun r n =>
    (F.commShiftIso n).hom.naturality r
  refine ⟨θ.inv ≫ (shiftFunctor E (2 : ℤ)).map d, ?_, fun e he => ?_, fun hext φ hφ => ?_⟩
  · rw [F.map_comp, ← cancel_mono ((F.commShiftIso (2 : ℤ)).app a).hom, Category.assoc, hFnat,
      hFd, Functor.map_zero, comp_zero, comp_zero, zero_comp]
  · obtain ⟨e', he'⟩ := (shiftFunctor E (2 : ℤ)).map_surjective (ρ.hom ≫ e)
    have hFe' : F.map e' = 0 := (shiftFunctor C (2 : ℤ)).map_injective <| by
      rw [Functor.map_zero, ← cancel_epi ((F.commShiftIso (2 : ℤ)).app _).hom, ← hFnat, he']
      simp [he]
    obtain ⟨ψ, rfl⟩ := hfactor e' hFe'
    refine ⟨ρ.inv ≫ ψ⟦(2 : ℤ)⟧' ≫ θ.hom, ?_⟩
    rw [← cancel_epi ρ.hom, ← he', Functor.map_comp]
    simp
  · obtain ⟨ψ, hψ⟩ := (shiftFunctor E (2 : ℤ)).map_surjective (ρ.hom ≫ φ ≫ θ.inv)
    have hψd : ψ ≫ d = 0 := (shiftFunctor E (2 : ℤ)).map_injective <| by
      rw [Functor.map_comp, hψ, Category.assoc, Category.assoc, hφ, comp_zero, Functor.map_zero]
    obtain ⟨χ, hχ⟩ : ∃ χ : a⟦(-2 : ℤ)⟧ ⟶ (G.obj (F.obj a))⟦(-1 : ℤ)⟧,
        ψ = χ ≫ T'.invRotate.mor₁ :=
      Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT') ψ hψd
    have hψ0 : ψ = 0 := by
      rw [hχ]
      have : χ = 0 := by
        apply (shiftFunctor E (1 : ℤ)).map_injective
        rw [Functor.map_zero]
        let r : (G.obj (F.obj a))⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ G.obj (F.obj a) :=
          ((shiftFunctorAdd' E (-1 : ℤ) 1 0 (by omega)).app _).symm ≪≫
            (shiftFunctorZero E ℤ).app _
        rw [← cancel_mono r.hom, zero_comp]
        apply (adj.homEquiv _ _).symm.injective
        refine Eq.trans ?_ (by simp [Adjunction.homEquiv_counit] : (0 : F.obj _ ⟶ F.obj a) = _)
        let s : F.obj (a⟦(-2 : ℤ)⟧⟦(1 : ℤ)⟧) ≅ (F.obj a)⟦(-1 : ℤ)⟧ :=
          (F.commShiftIso (1 : ℤ)).app _ ≪≫
            (shiftFunctor C (1 : ℤ)).mapIso ((F.commShiftIso (-2 : ℤ)).app a) ≪≫
            ((shiftFunctorAdd' C (-2 : ℤ) 1 (-1) (by omega)).app _).symm
        let o : (F.obj a)⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ F.obj a :=
          ((shiftFunctorAdd' C (-1 : ℤ) 1 0 (by omega)).app _).symm ≪≫
            (shiftFunctorZero C ℤ).app _
        rw [← cancel_epi s.inv, comp_zero]
        apply (shiftFunctor C (1 : ℤ)).map_injective
        rw [Functor.map_zero, ← cancel_epi o.inv, comp_zero]
        exact hext _
      rw [this]
      exact zero_comp
    rw [hψ0, Functor.map_zero] at hψ
    have h₀ : φ ≫ θ.inv = 0 := by
      rw [← cancel_epi ρ.hom, ← hψ, comp_zero]
    calc φ = (φ ≫ θ.inv) ≫ θ.hom := by rw [Category.assoc, θ.inv_hom_id, Category.comp_id]
      _ = 0 := by rw [h₀, zero_comp]

end LanglandsSpectral.RK1
