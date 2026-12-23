import Canon.Lemmas.LanglandsSpectral.LS.ChartConeFiniteness
import Canon.Lemmas.LanglandsSpectral.LS.TwoTermHypercohomology

/-!
# Hypercohomology of a two-term complex on two affine charts

Let two affine opens `U₀`, `U₁` with affine intersection `U` cover a scheme and let `D : E ⟶ M`
be a map of sheaves that split on affine opens.  The hypercohomology of `E ⟶ M` in degrees `0`,
`1`, `2` is the cohomology of `E(U₀) × E(U₁) → E(U) × (M(U₀) × M(U₁)) → M(U)`, and it is finitely
generated over a Noetherian ring when the kernels and cokernels of the differences of the
restrictions of `E` and of `M` are.

## Main definitions

* `LanglandsSpectral.chartDiff`: the difference of the restrictions.
* `LanglandsSpectral.chartFirst`, `LanglandsSpectral.chartSecond`: the maps of the complex.

## Main results

* `LanglandsSpectral.nonempty_hypercohomology_zero_equiv_chart`
* `LanglandsSpectral.nonempty_hypercohomology_one_equiv_chart`
* `LanglandsSpectral.nonempty_hypercohomology_two_equiv_chart`
* `LanglandsSpectral.subsingleton_hypercohomology_chart`
* `LanglandsSpectral.finite_hypercohomology_chart`
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry ClassicalLanglands

universe u

namespace LanglandsSpectral

section Transport

variable {R A B C A' B' C' : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A'] [AddCommGroup B']
  [Module R B'] [AddCommGroup C'] [Module R C'] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
  {f' : A' →ₗ[R] B'} {g' : B' →ₗ[R] C'} (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')

/-- Kernels of conjugate maps are equivalent. -/
theorem nonempty_ker_equiv_of_conj (hf : ∀ x, b (f x) = f' (a x)) :
    Nonempty (LinearMap.ker f ≃ₗ[R] LinearMap.ker f') := by
  refine ⟨LinearEquiv.ofSubmodules a _ _ (le_antisymm ?_ fun y hy => ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hf x).symm.trans ((congrArg b hx).trans (map_zero b))
  · refine ⟨a.symm y, b.injective ?_, a.apply_symm_apply y⟩
    rw [hf, a.apply_symm_apply, map_zero]
    exact hy

/-- Middle cohomologies of conjugate sequences are equivalent. -/
theorem nonempty_middle_equiv_of_conj (hf : ∀ x, b (f x) = f' (a x))
    (hg : ∀ v, g v = 0 ↔ g' (b v) = 0) :
    Nonempty ((LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[R]
      LinearMap.ker g' ⧸ (LinearMap.range f').comap (LinearMap.ker g').subtype) := by
  have hker : (LinearMap.ker g).map b.toLinearMap = LinearMap.ker g' := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hg x).1 hx
    · refine ⟨b.symm y, (hg _).2 ?_, b.apply_symm_apply y⟩
      rw [b.apply_symm_apply]
      exact hy
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofSubmodules b _ _ hker)
    (le_antisymm ?_ ?_)⟩
  · rintro _ ⟨x, ⟨y, hy⟩, rfl⟩
    exact ⟨a y, (hf y).symm.trans (congrArg b hy)⟩
  · rintro v ⟨y, hy⟩
    refine ⟨(LinearEquiv.ofSubmodules b _ _ hker).symm v, ⟨a.symm y, b.injective ?_⟩,
      LinearEquiv.apply_symm_apply _ v⟩
    rw [hf, a.apply_symm_apply]
    exact hy.trans (b.apply_symm_apply v.1).symm

end Transport

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  {E M : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat} (D : E ⟶ M) (U₀ U₁ : X.Opens)

/-- The difference of the restrictions to the intersection of two opens. -/
def chartDiff (F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat) :
    F.obj.obj (op U₀) × F.obj.obj (op U₁) →ₗ[R] F.obj.obj (op (U₀ ⊓ U₁)) :=
  (F.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.coprod
    (-(F.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom)

/-- The difference on a pair of sections. -/
theorem chartDiff_apply (F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat)
    (a : F.obj.obj (op U₀)) (b : F.obj.obj (op U₁)) :
    chartDiff U₀ U₁ F (a, b) = F.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op a -
      F.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op b :=
  (sub_eq_add_neg _ _).symm

/-- The map on the sections over the two opens. -/
def twoChartMap : E.obj.obj (op U₀) × E.obj.obj (op U₁) →ₗ[R]
    M.obj.obj (op U₀) × M.obj.obj (op U₁) :=
  (D.hom.app (op U₀)).hom.prodMap (D.hom.app (op U₁)).hom

/-- The first map: the difference and the values of `D`. -/
def chartFirst : E.obj.obj (op U₀) × E.obj.obj (op U₁) →ₗ[R]
    E.obj.obj (op (U₀ ⊓ U₁)) × (M.obj.obj (op U₀) × M.obj.obj (op U₁)) :=
  (chartDiff U₀ U₁ E).prod (twoChartMap D U₀ U₁)

/-- The second map: the value of `D` less the difference. -/
def chartSecond : E.obj.obj (op (U₀ ⊓ U₁)) × (M.obj.obj (op U₀) × M.obj.obj (op U₁)) →ₗ[R]
    M.obj.obj (op (U₀ ⊓ U₁)) :=
  (D.hom.app (op (U₀ ⊓ U₁))).hom.coprod (-chartDiff U₀ U₁ M)

/-- The differences commute with `D`. -/
theorem chartDiff_comp_twoChartMap :
    (D.hom.app (op (U₀ ⊓ U₁))).hom ∘ₗ chartDiff U₀ U₁ E =
      chartDiff U₀ U₁ M ∘ₗ twoChartMap D U₀ U₁ := by
  refine LinearMap.ext fun ⟨a, b⟩ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chartDiff_apply, map_sub]
  refine Eq.trans ?_ (chartDiff_apply U₀ U₁ M _ _).symm
  exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom (D.hom.naturality _) a)
    (ConcreteCategory.congr_hom (D.hom.naturality _) b)

variable {U₀ U₁}

/-- The sections of an extension are those on the open. -/
def extendTopEquiv (D : X.Opens) (F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat) :
    (globalSections R X.toTopCat).obj ((TwoChart.extend D).obj F) ≃ₗ[R] F.obj.obj (op D) :=
  (F.obj.mapIso (eqToIso (inf_top_eq D).symm).op).toLinearEquiv

/-- The sections of an extension are natural in the sheaf. -/
theorem extendTopEquiv_map (W : X.Opens) {E M : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat}
    (D : E ⟶ M) (s : (globalSections R X.toTopCat).obj ((TwoChart.extend W).obj E)) :
    extendTopEquiv W M ((globalSections R X.toTopCat).map ((TwoChart.extend W).map D) s) =
      D.hom.app (op W) (extendTopEquiv W E s) :=
  (ConcreteCategory.congr_hom (D.hom.naturality (eqToIso (inf_top_eq W).symm).op.hom) s).symm

variable (U₀ U₁) in
/-- The pair of sections on the opens of a section of the middle term of the resolution. -/
def resolutionTopMap (F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat) :
    (globalSections R X.toTopCat).obj ((TwoChart.resolution U₀ U₁).obj F).X₂ →ₗ[R]
      F.obj.obj (op U₀) × F.obj.obj (op U₁) :=
  ((extendTopEquiv U₀ F).toLinearMap ∘ₗ
      ((globalSections R X.toTopCat).map (biprod.fst : (TwoChart.extend U₀).obj F ⊞
        (TwoChart.extend U₁).obj F ⟶ _)).hom).prod
    ((extendTopEquiv U₁ F).toLinearMap ∘ₗ
      ((globalSections R X.toTopCat).map (biprod.snd : (TwoChart.extend U₀).obj F ⊞
        (TwoChart.extend U₁).obj F ⟶ _)).hom)

variable (U₀ U₁) in
/-- A section of the middle term is the pair of its restrictions. -/
theorem bijective_resolutionTopMap (F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat) :
    Function.Bijective (resolutionTopMap U₀ U₁ F) := by
  let G := globalSections R X.toTopCat
  let A := (TwoChart.extend U₀).obj F
  let B := (TwoChart.extend U₁).obj F
  have key : ∀ x : G.obj (A ⊞ B), G.map biprod.inl (G.map (biprod.fst : A ⊞ B ⟶ A) x) +
      G.map biprod.inr (G.map (biprod.snd : A ⊞ B ⟶ B) x) = x := fun x =>
    TwoChart.biprod_app_eq ⊤ x
  refine ⟨fun x y hxy => ?_, fun v => ?_⟩
  · have h₀ : G.map (biprod.fst : A ⊞ B ⟶ A) x = G.map biprod.fst y :=
      (extendTopEquiv U₀ F).injective (congrArg Prod.fst hxy)
    have h₁ : G.map (biprod.snd : A ⊞ B ⟶ B) x = G.map biprod.snd y :=
      (extendTopEquiv U₁ F).injective (congrArg Prod.snd hxy)
    exact (key x).symm.trans ((congrArg₂ (· + ·) (congrArg _ h₀) (congrArg _ h₁)).trans (key y))
  · let a : G.obj A := (extendTopEquiv U₀ F).symm v.1
    let b : G.obj B := (extendTopEquiv U₁ F).symm v.2
    refine ⟨G.map biprod.inl a + G.map biprod.inr b, Prod.ext ?_ ?_⟩
    · refine Eq.trans (congrArg (extendTopEquiv U₀ F) ?_)
        ((extendTopEquiv U₀ F).apply_symm_apply v.1)
      change (G.map (biprod.fst : A ⊞ B ⟶ A)).hom (G.map biprod.inl a + G.map biprod.inr b) = a
      rw [map_add, ← ModuleCat.comp_apply, ← G.map_comp, biprod.inl_fst, G.map_id,
        ← ModuleCat.comp_apply, ← G.map_comp, biprod.inr_fst, G.map_zero]
      exact add_zero a
    · refine Eq.trans (congrArg (extendTopEquiv U₁ F) ?_)
        ((extendTopEquiv U₁ F).apply_symm_apply v.2)
      change (G.map (biprod.snd : A ⊞ B ⟶ B)).hom (G.map biprod.inl a + G.map biprod.inr b) = b
      rw [map_add, ← ModuleCat.comp_apply, ← G.map_comp, biprod.inl_snd, G.map_zero,
        ← ModuleCat.comp_apply, ← G.map_comp, biprod.inr_snd, G.map_id]
      exact zero_add b

variable (U₀ U₁) in
/-- The sections of the middle term of the resolution are the pairs of sections on the opens. -/
def resolutionTopEquiv (F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat) :
    (globalSections R X.toTopCat).obj ((TwoChart.resolution U₀ U₁).obj F).X₂ ≃ₗ[R]
      F.obj.obj (op U₀) × F.obj.obj (op U₁) :=
  LinearEquiv.ofBijective (resolutionTopMap U₀ U₁ F) (bijective_resolutionTopMap U₀ U₁ F)

/-- The difference in the resolution is the difference of the restrictions. -/
theorem extendTopEquiv_resolution_g (F : TopCat.Sheaf (ModuleCat.{u} R) X.toTopCat)
    (s : (globalSections R X.toTopCat).obj ((TwoChart.resolution U₀ U₁).obj F).X₂) :
    extendTopEquiv (U₀ ⊓ U₁) F
        ((globalSections R X.toTopCat).map ((TwoChart.resolution U₀ U₁).obj F).g s) =
      chartDiff U₀ U₁ F (resolutionTopEquiv U₀ U₁ F s) := by
  refine (congrArg (extendTopEquiv (U₀ ⊓ U₁) F) (TwoChart.g_app_apply F ⊤ s)).trans ?_
  refine ((extendTopEquiv (U₀ ⊓ U₁) F).map_sub _ _).trans ?_
  refine Eq.trans ?_ (chartDiff_apply U₀ U₁ F _ _).symm
  exact congrArg₂ (· - ·)
    (ConcreteCategory.congr_hom (TwoChart.map_comp_eq F _ _ _ _) _)
    (ConcreteCategory.congr_hom (TwoChart.map_comp_eq F _ _ _ _) _)

/-- The map of middle terms of the resolutions is `D` on both opens. -/
theorem resolutionTopEquiv_map
    (s : (globalSections R X.toTopCat).obj ((TwoChart.resolution U₀ U₁).obj E).X₂) :
    resolutionTopEquiv U₀ U₁ M
        ((globalSections R X.toTopCat).map ((TwoChart.resolution U₀ U₁).map D).τ₂ s) =
      twoChartMap D U₀ U₁ (resolutionTopEquiv U₀ U₁ E s) := by
  let G := globalSections R X.toTopCat
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (extendTopEquiv_map U₀ D _)
    refine congrArg (extendTopEquiv U₀ M) ?_
    change (G.map (biprod.map _ _) ≫ G.map biprod.fst).hom s =
      (G.map biprod.fst ≫ G.map ((TwoChart.extend U₀).map D)).hom s
    rw [← G.map_comp, ← G.map_comp, biprod.map_fst]
  · refine Eq.trans ?_ (extendTopEquiv_map U₁ D _)
    refine congrArg (extendTopEquiv U₁ M) ?_
    change (G.map (biprod.map _ _) ≫ G.map biprod.snd).hom s =
      (G.map biprod.snd ≫ G.map ((TwoChart.extend U₁).map D)).hom s
    rw [← G.map_comp, ← G.map_comp, biprod.map_snd]

variable (U₀ U₁) in
/-- The middle term of the cone as the middle term of the complex of the charts. -/
def coneMiddleEquiv :
    ((globalSections R X.toTopCat).obj ((TwoChart.resolution U₀ U₁).obj E).X₃ ×
      (globalSections R X.toTopCat).obj ((TwoChart.resolution U₀ U₁).obj M).X₂) ≃ₗ[R]
      E.obj.obj (op (U₀ ⊓ U₁)) × (M.obj.obj (op U₀) × M.obj.obj (op U₁)) :=
  ((extendTopEquiv (U₀ ⊓ U₁) E).trans (LinearEquiv.neg R)).prodCongr
    (resolutionTopEquiv U₀ U₁ M)

/-- The first map of the cone is the first map of the charts. -/
theorem coneMiddleEquiv_coneFirst
    (s : (globalSections R X.toTopCat).obj ((TwoChart.resolution U₀ U₁).obj E).X₂) :
    coneMiddleEquiv U₀ U₁ (coneFirst (globalSections R X.toTopCat)
        ((TwoChart.resolution U₀ U₁).map D) s) =
      chartFirst D U₀ U₁ (resolutionTopEquiv U₀ U₁ E s) := by
  refine Prod.ext ?_ (resolutionTopEquiv_map D s)
  refine ((congrArg Neg.neg (map_neg (extendTopEquiv (U₀ ⊓ U₁) E) _)).trans (neg_neg _)).trans ?_
  exact extendTopEquiv_resolution_g E s

/-- The second map of the cone is minus the second map of the charts. -/
theorem chartSecond_coneMiddleEquiv (v) :
    chartSecond D U₀ U₁ (coneMiddleEquiv (E := E) (M := M) U₀ U₁ v) =
      -extendTopEquiv (U₀ ⊓ U₁) M (coneSecond (globalSections R X.toTopCat)
        ((TwoChart.resolution U₀ U₁).map D) v) := by
  obtain ⟨x, y⟩ := v
  let Φ := extendTopEquiv (U₀ ⊓ U₁) M
  let p : (globalSections R X.toTopCat).obj ((TwoChart.extend (U₀ ⊓ U₁)).obj M) :=
    (globalSections R X.toTopCat).map ((TwoChart.extend (U₀ ⊓ U₁)).map D) x
  let q : (globalSections R X.toTopCat).obj ((TwoChart.extend (U₀ ⊓ U₁)).obj M) :=
    (globalSections R X.toTopCat).map ((TwoChart.resolution U₀ U₁).obj M).g y
  change D.hom.app (op (U₀ ⊓ U₁)) (-extendTopEquiv (U₀ ⊓ U₁) E x) +
      -chartDiff U₀ U₁ M (resolutionTopEquiv U₀ U₁ M y) = -Φ (p + q)
  refine Eq.trans ?_ ((congrArg Neg.neg (Φ.map_add _ _)).trans (neg_add _ _)).symm
  exact congrArg₂ (· + ·) ((map_neg (D.hom.app (op (U₀ ⊓ U₁))).hom _).trans
      (congrArg Neg.neg (extendTopEquiv_map (U₀ ⊓ U₁) D x).symm))
    (congrArg Neg.neg (extendTopEquiv_resolution_g M y).symm)

variable (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁) (h : ∀ x : X, x ∈ U₀ ∨ x ∈ U₁)
  (hsep : ∀ U V : X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
  (hE : SplitsOnAffines (𝟙 X) (TwoChart.underlying E))
  (hM : SplitsOnAffines (𝟙 X) (TwoChart.underlying M))
  (hD : CochainComplex.IsStrictlyGE
    (HomologicalComplex.double D (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0)

/-- The hypercohomology of `D`. -/
abbrev doubleHypercohomology (n : ℤ) : ModuleCat.{u} R :=
  (hypercohomology R X.toTopCat n).obj
    ⟨HomologicalComplex.double D (show (ComplexShape.up ℤ).Rel 0 1 from rfl), 0, hD⟩

include hU₀ hU₁ h hsep hE hM

/-- **Degree zero.** -/
theorem nonempty_hypercohomology_zero_equiv_chart :
    Nonempty (doubleHypercohomology D hD 0 ≃ₗ[R] LinearMap.ker (chartFirst D U₀ U₁)) := by
  have hU := hsep U₀ U₁ hU₀ hU₁
  obtain ⟨e⟩ := nonempty_hypercohomology_zero_equiv
    (TwoChart.isAcyclicClass_splitsOnCover hU₀ hU₁ hU h) ((TwoChart.resolution U₀ U₁).map D)
    (TwoChart.shortExact_resolution h E) (TwoChart.shortExact_resolution h M)
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hE).1
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hE).2
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hM).1
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hM).2
  obtain ⟨e'⟩ := nonempty_ker_equiv_of_conj (resolutionTopEquiv U₀ U₁ E)
    (coneMiddleEquiv (E := E) (M := M) U₀ U₁) (coneMiddleEquiv_coneFirst D)
  exact ⟨e.trans e'⟩

/-- **Degree one.** -/
theorem nonempty_hypercohomology_one_equiv_chart :
    Nonempty (doubleHypercohomology D hD 1 ≃ₗ[R]
      LinearMap.ker (chartSecond D U₀ U₁) ⧸ (LinearMap.range (chartFirst D U₀ U₁)).comap
        (LinearMap.ker (chartSecond D U₀ U₁)).subtype) := by
  have hU := hsep U₀ U₁ hU₀ hU₁
  obtain ⟨e⟩ := nonempty_hypercohomology_one_equiv
    (TwoChart.isAcyclicClass_splitsOnCover hU₀ hU₁ hU h) ((TwoChart.resolution U₀ U₁).map D)
    (TwoChart.shortExact_resolution h E) (TwoChart.shortExact_resolution h M)
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hE).1
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hE).2
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hM).1
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hM).2
  obtain ⟨e'⟩ := nonempty_middle_equiv_of_conj (resolutionTopEquiv U₀ U₁ E)
    (coneMiddleEquiv (E := E) (M := M) U₀ U₁) (coneMiddleEquiv_coneFirst D)
    (fun v => (extendTopEquiv (U₀ ⊓ U₁) M).map_eq_zero_iff.symm.trans
      ((neg_eq_zero (a := extendTopEquiv (U₀ ⊓ U₁) M _)).symm.trans
        (Eq.congr_left (chartSecond_coneMiddleEquiv D v).symm)))
  exact ⟨e.trans e'⟩

/-- **Degree two.** -/
theorem nonempty_hypercohomology_two_equiv_chart :
    Nonempty (doubleHypercohomology D hD 2 ≃ₗ[R]
      M.obj.obj (op (U₀ ⊓ U₁)) ⧸ LinearMap.range (chartSecond D U₀ U₁)) := by
  obtain ⟨e⟩ := TwoChart.nonempty_hypercohomology_double_equiv hU₀ hU₁ (hsep _ _ hU₀ hU₁) h hsep
    D hE hM hD
  refine ⟨e.trans (Submodule.quotEquivOfEq _ _ ?_)⟩
  rw [chartSecond, LinearMap.range_coprod, LinearMap.range_neg, chartDiff,
    LinearMap.range_coprod, LinearMap.range_neg, sup_comm]

/-- **Nothing outside degrees zero to two.** -/
theorem subsingleton_hypercohomology_chart {n : ℤ} (hn : n < 0 ∨ 2 < n) :
    Subsingleton (doubleHypercohomology D hD n) :=
  have hU := hsep U₀ U₁ hU₀ hU₁
  subsingleton_hypercohomology
    (TwoChart.isAcyclicClass_splitsOnCover hU₀ hU₁ hU h) ((TwoChart.resolution U₀ U₁).map D)
    (TwoChart.shortExact_resolution h E) (TwoChart.shortExact_resolution h M)
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hE).1
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hE).2
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hM).1
    (splitsOnCover_resolution hU₀ hU₁ hU h hsep hM).2 hn

/-- **Finiteness.** -/
theorem finite_hypercohomology_chart [IsNoetherianRing R]
    [Module.Finite R (LinearMap.ker (chartDiff U₀ U₁ E))]
    [Module.Finite R (LinearMap.ker (chartDiff U₀ U₁ M))]
    [Module.Finite R (E.obj.obj (op (U₀ ⊓ U₁)) ⧸ LinearMap.range (chartDiff U₀ U₁ E))]
    [Module.Finite R (M.obj.obj (op (U₀ ⊓ U₁)) ⧸ LinearMap.range (chartDiff U₀ U₁ M))] (n : ℤ) :
    Module.Finite R (doubleHypercohomology D hD n) := by
  obtain hn | rfl | rfl | rfl : (n < 0 ∨ 2 < n) ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · have := subsingleton_hypercohomology_chart D hU₀ hU₁ h hsep hE hM hD hn
    infer_instance
  · obtain ⟨e⟩ := nonempty_hypercohomology_zero_equiv_chart D hU₀ hU₁ h hsep hE hM hD
    have : Module.Finite R (LinearMap.ker (chartFirst D U₀ U₁)) := finite_ker_prod _ _
    exact Module.Finite.equiv e.symm
  · obtain ⟨e⟩ := nonempty_hypercohomology_one_equiv_chart D hU₀ hU₁ h hsep hE hM hD
    have : Module.Finite R (LinearMap.ker (chartSecond D U₀ U₁) ⧸
        (LinearMap.range (chartFirst D U₀ U₁)).comap
          (LinearMap.ker (chartSecond D U₀ U₁)).subtype) :=
      finite_middle_of_cone (chartDiff U₀ U₁ E) (chartDiff U₀ U₁ M) (twoChartMap D U₀ U₁)
      (D.hom.app (op (U₀ ⊓ U₁))).hom (chartDiff_comp_twoChartMap D U₀ U₁)
    exact Module.Finite.equiv e.symm
  · obtain ⟨e⟩ := nonempty_hypercohomology_two_equiv_chart D hU₀ hU₁ h hsep hE hM hD
    have : Module.Finite R (M.obj.obj (op (U₀ ⊓ U₁)) ⧸ LinearMap.range (chartSecond D U₀ U₁)) :=
      finite_cokernel_coprod _ _
    exact Module.Finite.equiv e.symm

end LanglandsSpectral
