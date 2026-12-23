import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.LanglandsStatement.ExtBiproduct
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartComparison
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Extensions with supports in an affine chart by modules of sections

Let `U` be an affine open of a smooth scheme, with Noetherian ring of differential operators, and
`Z ⊆ U` locally closed. If the free sheaf on `U` has extensions by `O` with supports in `Z` in the
degree `c` only, then for a coherent sheaf of left D-modules `M` the group `Ext^{c+i}(M_Z, O)` is
`Ext^i` of the sections of `M` over `U` into the degree `c` group of the free sheaf, and the
groups below `c` vanish.

## Main results

* `LanglandsStatement.nonempty_linearEquiv_chart`, `LanglandsStatement.subsingleton_chart_lt`.
-/

universe u

open CategoryTheory Abelian Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SheafOfModules

noncomputable section

namespace LanglandsStatement

attribute [local instance] sectionsAlgebra Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} (U : X.left.Opens)

/-- A sheaf of left D-modules localising on `U` with finitely generated sections over it. -/
def IsChartModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ((forgetAction X).obj M).IsLocalizingOn U ∧
    Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U)

variable {M F : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
theorem exists_lift_of_isLocalizingOn (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (g : Γ(X.left, U)) (y : sectionsModule X M (X.left.basicOpen g)) :
    ∃ (j : ℕ) (t : sectionsModule X M U), restrictModule X M (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) • y :=
  hM.exists_lift g y

omit [CharZero k] in
theorem exists_torsion_of_isLocalizingOn (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (g : Γ(X.left, U)) (t : sectionsModule X M U)
    (ht : restrictModule X M (X.left.basicOpen_le g) t = 0) :
    ∃ j : ℕ, mulOn X U (g ^ j) • t = 0 :=
  hM.exists_torsion g t ht

instance : (sectionsAt U).Additive where
  map_add := rfl

/-- A map on sections. -/
def sectionsMapLinear (f : M ⟶ F) (V : X.left.Opens) :
    sectionsModule X M V →ₗ[differentialOperatorsOn X V] sectionsModule X F V :=
  (f.val.app (op V)).hom

omit [CharZero k] in
theorem restrictModule_sectionsMapLinear (f : M ⟶ F) {V W : X.left.Opens} (h : W ≤ V)
    (s : sectionsModule X M V) :
    restrictModule X F h (sectionsMapLinear f V s) =
      sectionsMapLinear f W (restrictModule X M h s) :=
  (PresheafOfModules.naturality_apply f.val (homOfLE h).op s).symm

omit [CharZero k] in
theorem sectionsMapLinear_smul (f : M ⟶ F) (V : X.left.Opens) (c : differentialOperatorsOn X V)
    (y : sectionsModule X M V) :
    sectionsMapLinear f V (c • y) = c • sectionsMapLinear f V y :=
  (sectionsMapLinear f V).map_smul c y

omit [CharZero k] in
theorem restrictModule_mulOn_pow_smul {V : X.left.Opens} (h : V ≤ U) (g : Γ(X.left, U)) (j : ℕ)
    (s : sectionsModule X M U) :
    restrictModule X M h (mulOn X U (g ^ j) • s) =
      mulOn X V (restrictSections X h g ^ j) • restrictModule X M h s := by
  rw [restrictModule_smul, ClassicalLanglands.restrictOperators_mulOn, map_pow]

omit [CharZero k] in
/-- Sufficient conditions for localising, in terms of the action of operators. -/
theorem isLocalizingOn_of_mulOn
    (hlift : ∀ (g : Γ(X.left, U)) (y : sectionsModule X M (X.left.basicOpen g)),
      ∃ (j : ℕ) (t : sectionsModule X M U), restrictModule X M (X.left.basicOpen_le g) t =
        mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) • y)
    (htors : ∀ (g : Γ(X.left, U)) (t : sectionsModule X M U),
      restrictModule X M (X.left.basicOpen_le g) t = 0 → ∃ j : ℕ, mulOn X U (g ^ j) • t = 0) :
    ((forgetAction X).obj M).IsLocalizingOn U where
  exists_lift := hlift
  exists_torsion := htors

/-- The universal section of the free sheaf, restricted. -/
def freeRestricted {V : X.left.Opens} (h : V ≤ U) :
    sectionsModule X (freeOn (differentialOperatorSheaf X) U) V :=
  restrictSection (freeOn (differentialOperatorSheaf X) U) h (freeOnSection _ U)

omit [CharZero k] in
theorem bijective_smul_freeRestricted {V : X.left.Opens} (h : V ≤ U) :
    Function.Bijective fun P : differentialOperatorsOn X V => P • freeRestricted U h :=
  bijective_smul_restrictSection (R := differentialOperatorSheaf X) U h

omit [CharZero k] in
theorem restrictModule_freeRestricted {V : X.left.Opens} (h : V ≤ U)
    (Q : differentialOperatorsOn X U) :
    restrictModule X _ h (Q • freeRestricted U le_rfl) =
      restrictOperators X h Q • freeRestricted U h :=
  (restrictModule_smul X _ h Q _).trans (congrArg (restrictOperators X h Q • ·)
    (restrictSection_restrictSection _ h le_rfl _))

omit [CharZero k] in
/-- Raising the exponent of a lift. -/
theorem restrictModule_pow_add_smul {g : Γ(X.left, U)} {a b N : ℕ} (hN : a + b = N)
    {t : sectionsModule X M U} {y : sectionsModule X M (X.left.basicOpen g)}
    (ht : restrictModule X M (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ b) • y) :
    restrictModule X M (X.left.basicOpen_le g) (mulOn X U (g ^ a) • t) =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ N) • y := by
  rw [restrictModule_mulOn_pow_smul, ht, mulOn_smul_smul, ← pow_add, hN]

attribute [local instance 50] ZeroMemClass.zero MulMemClass.mul in
/-- The free sheaf on the open localises there. -/
theorem isLocalizingOn_freeOn [Smooth X.hom] (hU : IsAffineOpen U) :
    ((forgetAction X).obj (freeOn (differentialOperatorSheaf X) U)).IsLocalizingOn U := by
  refine isLocalizingOn_of_mulOn U (fun g y => ?_) fun g t ht => ?_
  · obtain ⟨P, rfl⟩ := (bijective_smul_freeRestricted U (X.left.basicOpen_le g)).2 y
    obtain ⟨j, Q, hQ⟩ := exists_restrictOperators_eq_pow_mul_of_isAffineOpen hU g P
    refine ⟨j, Q • freeRestricted U le_rfl, ?_⟩
    rw [restrictModule_freeRestricted, hQ, mul_smul]
  · obtain ⟨Q, rfl⟩ := (bijective_smul_freeRestricted U le_rfl).2 t
    have h0 : restrictOperators X (X.left.basicOpen_le g) Q = 0 := by
      refine (bijective_smul_freeRestricted U (X.left.basicOpen_le g)).1 ?_
      change restrictOperators X (X.left.basicOpen_le g) Q • _ =
        (0 : differentialOperatorsOn X _) • _
      rw [zero_smul, ← restrictModule_freeRestricted]
      exact ht
    have : ((forgetAction X).obj
        (SheafOfModules.unit (differentialOperatorSheaf X))).IsQuasicoherent :=
      ClassicalLanglands.isQuasicoherentDModule_unit
    obtain ⟨j, hj⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen
      (M := (forgetAction X).obj (SheafOfModules.unit (differentialOperatorSheaf X))) hU
      ).exists_torsion g Q h0
    refine ⟨j, ?_⟩
    rw [smul_smul, show mulOn X U (g ^ j) * Q = 0 from hj, zero_smul]

omit [CharZero k] in
/-- A section of a finite biproduct is the sum of its components. -/
theorem sectionsMapLinear_biproduct_total {m : ℕ}
    (G : Fin m → SheafOfModules.{u} (differentialOperatorSheaf X)) (V : X.left.Opens)
    (y : sectionsModule X (⨁ G) V) :
    y = ∑ i, sectionsMapLinear (biproduct.ι G i) V
      (sectionsMapLinear (biproduct.π G i) V y) := by
  have hT : 𝟙 ((sectionsAt V).obj (⨁ G)) =
      ∑ i, (sectionsAt V).map (biproduct.π G i) ≫ (sectionsAt V).map (biproduct.ι G i) := by
    rw [← (sectionsAt V).map_id, ← biproduct.total, Functor.map_sum]
    simp only [Functor.map_comp]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hT) y).trans ?_
  rw [ModuleCat.hom_sum]
  exact LinearMap.sum_apply _ _ y

omit [CharZero k] in
/-- Raising the exponent of a lift in a summand. -/
theorem restrictModule_biproduct_ι_pow {m : ℕ}
    (G : Fin m → SheafOfModules.{u} (differentialOperatorSheaf X)) (i : Fin m) (g : Γ(X.left, U))
    {a b N : ℕ} (hN : a + b = N) (t : sectionsModule X (G i) U)
    (y : sectionsModule X (G i) (X.left.basicOpen g))
    (ht : restrictModule X (G i) (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ b) • y) :
    restrictModule X (⨁ G) (X.left.basicOpen_le g)
        (sectionsMapLinear (biproduct.ι G i) U (mulOn X U (g ^ a) • t)) =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ N) •
        sectionsMapLinear (biproduct.ι G i) (X.left.basicOpen g) y := by
  rw [restrictModule_sectionsMapLinear, restrictModule_pow_add_smul U hN ht,
    sectionsMapLinear_smul]

omit [CharZero k] in
/-- A power killing a component kills its image with any larger exponent. -/
theorem mulOn_pow_smul_biproduct_ι {m : ℕ}
    (G : Fin m → SheafOfModules.{u} (differentialOperatorSheaf X)) (i : Fin m) (g : Γ(X.left, U))
    {a b N : ℕ} (hN : a + b = N) (t : sectionsModule X (G i) U)
    (ht : mulOn X U (g ^ b) • t = 0) :
    mulOn X U (g ^ N) • sectionsMapLinear (biproduct.ι G i) U t = 0 := by
  rw [← sectionsMapLinear_smul]
  rw [← hN, pow_add, ← mulOn_smul_smul, ht, smul_zero, map_zero]

omit [CharZero k] in
/-- Lifts in a finite biproduct. -/
theorem exists_lift_biproduct {m : ℕ}
    (G : Fin m → SheafOfModules.{u} (differentialOperatorSheaf X))
    (h : ∀ i, ((forgetAction X).obj (G i)).IsLocalizingOn U) (g : Γ(X.left, U))
    (y : sectionsModule X (⨁ G) (X.left.basicOpen g)) :
    ∃ (j : ℕ) (t : sectionsModule X (⨁ G) U), restrictModule X (⨁ G) (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) • y := by
  choose j t ht using fun i => exists_lift_of_isLocalizingOn U (h i) g
    (sectionsMapLinear (biproduct.π G i) _ y)
  refine ⟨∑ i, j i, ∑ i, sectionsMapLinear (biproduct.ι G i) U
    (mulOn X U (g ^ (∑ l, j l - j i)) • t i), ?_⟩
  conv_rhs => rw [sectionsMapLinear_biproduct_total G _ y, Finset.smul_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => restrictModule_biproduct_ι_pow U G i g
    (Nat.sub_add_cancel (Finset.single_le_sum (fun l _ => Nat.zero_le (j l)) (Finset.mem_univ i)))
    (t i) _ (ht i)

omit [CharZero k] in
/-- Torsion in a finite biproduct. -/
theorem exists_torsion_biproduct {m : ℕ}
    (G : Fin m → SheafOfModules.{u} (differentialOperatorSheaf X))
    (h : ∀ i, ((forgetAction X).obj (G i)).IsLocalizingOn U) (g : Γ(X.left, U))
    (t : sectionsModule X (⨁ G) U)
    (ht : restrictModule X (⨁ G) (X.left.basicOpen_le g) t = 0) :
    ∃ j : ℕ, mulOn X U (g ^ j) • t = 0 := by
  choose j hj using fun i => exists_torsion_of_isLocalizingOn U (h i) g
    (sectionsMapLinear (biproduct.π G i) U t) (by
      rw [restrictModule_sectionsMapLinear, ht, map_zero])
  refine ⟨∑ i, j i, ?_⟩
  rw [sectionsMapLinear_biproduct_total G U t, Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ => mulOn_pow_smul_biproduct_ι U G i g
    (Nat.sub_add_cancel (Finset.single_le_sum (fun l _ => Nat.zero_le (j l)) (Finset.mem_univ i)))
    _ (hj i)

omit [CharZero k] in
/-- Localising passes to finite biproducts. -/
theorem isLocalizingOn_biproduct {m : ℕ}
    (G : Fin m → SheafOfModules.{u} (differentialOperatorSheaf X))
    (h : ∀ i, ((forgetAction X).obj (G i)).IsLocalizingOn U) :
    ((forgetAction X).obj (⨁ G)).IsLocalizingOn U :=
  isLocalizingOn_of_mulOn U (exists_lift_biproduct U G h) (exists_torsion_biproduct U G h)

attribute [local instance 50] OneMemClass.one in
omit [CharZero k] in
/-- Near a point of the open, germs are fractions of sections over it. -/
theorem exists_stalkGerm_eq_smul (hU : IsAffineOpen U)
    (hM : ((forgetAction X).obj M).IsLocalizingOn U) {x : X.left} (hx : x ∈ U)
    (t : (stalkAb (differentialOperatorSheaf X) x).obj M) :
    ∃ (V : X.left.Opens) (hV : V ≤ U) (hxV : x ∈ V) (P : differentialOperatorsOn X V)
      (s : sectionsModule X M U),
      stalkGerm M V x hxV (P • restrictModule X M hV s) = t := by
  obtain ⟨W, hxW, y, rfl⟩ := exists_stalkGerm_eq t
  obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx
  let y' : sectionsModule X M (X.left.basicOpen g) := M.val.map (homOfLE hgW).op y
  obtain ⟨j, s, hs⟩ := exists_lift_of_isLocalizingOn U hM g y'
  obtain ⟨v, hv⟩ := ClassicalLanglands.exists_mul_pow_restrictSections_eq_one hU g j
  refine ⟨X.left.basicOpen g, X.left.basicOpen_le g, hxg, mulOn X _ v, s, ?_⟩
  rw [hs, mulOn_smul_smul, hv, map_one, one_smul]
  exact TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE hgW) x hxg y

variable {p : F ⟶ M}

omit [CharZero k] in
/-- A map that is onto on the sections over the open is onto on the stalks at its points. -/
theorem epi_stalkAb_of_surjective (hU : IsAffineOpen U)
    (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (hp : Function.Surjective (sectionsMapLinear p U)) {x : X.left} (hx : x ∈ U) :
    Epi ((stalkAb (differentialOperatorSheaf X) x).map p) := by
  refine (AddCommGrpCat.epi_iff_surjective _).2 fun t => ?_
  obtain ⟨V, hV, hxV, P, s, rfl⟩ := exists_stalkGerm_eq_smul U hU hM hx t
  obtain ⟨s', rfl⟩ := hp s
  refine ⟨stalkGerm F V x hxV (P • restrictModule X F hV s'), ?_⟩
  refine (stalkAb_map_stalkGerm p V x hxV _).trans (congrArg _ ?_)
  exact ((sectionsMapLinear p V).map_smul P _).trans
    (congrArg (P • ·) (restrictModule_sectionsMapLinear p hV s').symm)

omit [CharZero k] in
/-- The sections of a kernel are injected into those of the source. -/
theorem injective_sectionsMapLinear_kernel_ι (f : F ⟶ M) (V : X.left.Opens) :
    Function.Injective (sectionsMapLinear (kernel.ι f) V) :=
  (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono ((sectionsAt V).map (kernel.ι f))))

omit [CharZero k] in
/-- A section killed by a map comes from the kernel. -/
theorem exists_sectionsMapLinear_kernel_ι_eq (f : F ⟶ M) (V : X.left.Opens)
    (s : sectionsModule X F V) (hs : sectionsMapLinear f V s = 0) :
    ∃ s', sectionsMapLinear (kernel.ι f) V s' = s :=
  (ShortComplex.moduleCat_exact_iff _).1
    (((ShortComplex.mk (kernel.ι f) f (kernel.condition f)).exact_of_f_is_kernel
      (kernelIsKernel f)).map_of_mono_of_preservesKernel (sectionsAt V) inferInstance inferInstance)
    s hs

omit [CharZero k] in
/-- A map kills the sections of its kernel. -/
theorem sectionsMapLinear_kernel_condition (f : F ⟶ M) (V : X.left.Opens)
    (y : sectionsModule X (kernel f) V) :
    sectionsMapLinear f V (sectionsMapLinear (kernel.ι f) V y) = 0 := by
  have h : (sectionsAt V).map (kernel.ι f) ≫ (sectionsAt V).map f = 0 := by
    rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) y

omit [CharZero k] in
/-- The image of a lift of a section of the kernel restricts to zero. -/
theorem restrictModule_lift_kernel_eq_zero (g : Γ(X.left, U)) (n : ℕ) (t : sectionsModule X F U)
    (y : sectionsModule X (kernel p) (X.left.basicOpen g))
    (ht : restrictModule X F (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ n) •
        sectionsMapLinear (kernel.ι p) (X.left.basicOpen g) y) :
    restrictModule X M (X.left.basicOpen_le g) (sectionsMapLinear p U t) = 0 := by
  rw [restrictModule_sectionsMapLinear, ht, map_smul, sectionsMapLinear_kernel_condition,
    smul_zero]

omit [CharZero k] in
/-- A lift in the source that lies in the kernel is a lift in the kernel. -/
theorem restrictModule_eq_of_kernel_ι (g : Γ(X.left, U)) (j n : ℕ) (t : sectionsModule X F U)
    (t' : sectionsModule X (kernel p) U) (y : sectionsModule X (kernel p) (X.left.basicOpen g))
    (ht : restrictModule X F (X.left.basicOpen_le g) t =
      mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ n) •
        sectionsMapLinear (kernel.ι p) (X.left.basicOpen g) y)
    (ht' : sectionsMapLinear (kernel.ι p) U t' = mulOn X U (g ^ j) • t) :
    restrictModule X (kernel p) (X.left.basicOpen_le g) t' =
      mulOn X (X.left.basicOpen g)
        (restrictSections X (X.left.basicOpen_le g) g ^ (j + n)) • y := by
  have h₁ := restrictModule_sectionsMapLinear (kernel.ι p) (X.left.basicOpen_le g) t'
  have h₂ := restrictModule_pow_add_smul U (M := F) (rfl : j + n = j + n) ht
  have h₃ := sectionsMapLinear_smul (kernel.ι p) (X.left.basicOpen g)
    (mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ (j + n))) y
  exact injective_sectionsMapLinear_kernel_ι p (X.left.basicOpen g)
    (h₁.symm.trans ((congrArg (restrictModule X F (X.left.basicOpen_le g)) ht').trans
      (h₂.trans h₃.symm)))

omit [CharZero k] in
/-- Lifts in a kernel. -/
theorem exists_lift_kernel (hF : ((forgetAction X).obj F).IsLocalizingOn U)
    (hM : ((forgetAction X).obj M).IsLocalizingOn U) (g : Γ(X.left, U))
    (y : sectionsModule X (kernel p) (X.left.basicOpen g)) :
    ∃ (j : ℕ) (t : sectionsModule X (kernel p) U),
      restrictModule X (kernel p) (X.left.basicOpen_le g) t =
        mulOn X (X.left.basicOpen g) (restrictSections X (X.left.basicOpen_le g) g ^ j) • y := by
  have e₁ := exists_lift_of_isLocalizingOn U hF g
    (sectionsMapLinear (kernel.ι p) (X.left.basicOpen g) y)
  obtain ⟨n, t, ht⟩ := e₁
  have e₂ := exists_torsion_of_isLocalizingOn U hM g (sectionsMapLinear p U t)
    (restrictModule_lift_kernel_eq_zero U g n t y ht)
  obtain ⟨j, hj⟩ := e₂
  have e₃ := exists_sectionsMapLinear_kernel_ι_eq p U (mulOn X U (g ^ j) • t)
    ((sectionsMapLinear_smul p U (mulOn X U (g ^ j)) t).trans hj)
  obtain ⟨t', ht'⟩ := e₃
  exact ⟨j + n, t', restrictModule_eq_of_kernel_ι U g j n t t' y ht ht'⟩

omit [CharZero k] in
/-- Torsion in a kernel. -/
theorem exists_torsion_kernel (hF : ((forgetAction X).obj F).IsLocalizingOn U) (g : Γ(X.left, U))
    (t : sectionsModule X (kernel p) U)
    (ht : restrictModule X (kernel p) (X.left.basicOpen_le g) t = 0) :
    ∃ j : ℕ, mulOn X U (g ^ j) • t = 0 := by
  have h0 : restrictModule X F (X.left.basicOpen_le g) (sectionsMapLinear (kernel.ι p) U t) = 0 :=
    (restrictModule_sectionsMapLinear (kernel.ι p) (X.left.basicOpen_le g) t).trans
      ((congrArg _ ht).trans (map_zero _))
  have e₁ := exists_torsion_of_isLocalizingOn U hF g (sectionsMapLinear (kernel.ι p) U t) h0
  obtain ⟨j, hj⟩ := e₁
  exact ⟨j, injective_sectionsMapLinear_kernel_ι p U
    ((sectionsMapLinear_smul (kernel.ι p) U (mulOn X U (g ^ j)) t).trans
      (hj.trans (map_zero _).symm))⟩

omit [CharZero k] in
/-- Localising passes to kernels. -/
theorem isLocalizingOn_kernel (hF : ((forgetAction X).obj F).IsLocalizingOn U)
    (hM : ((forgetAction X).obj M).IsLocalizingOn U) :
    ((forgetAction X).obj (kernel p)).IsLocalizingOn U :=
  isLocalizingOn_of_mulOn U (exists_lift_kernel U hF hM) (exists_torsion_kernel U hF)

omit [CharZero k] in
/-- The sections of the free sheaf over its open are projective. -/
theorem projective_sectionsAt_freeOn :
    Projective ((sectionsAt U).obj (freeOn (differentialOperatorSheaf X) U)) :=
  Projective.of_iso (LinearEquiv.toModuleIso
    (X₁ := (differentialOperatorSheaf X).obj.obj (op U))
    (X₂ := (freeOn (differentialOperatorSheaf X) U).val.obj (op U))
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (freeOnSection _ U))
      (bijective_smul_freeOnSection (R := differentialOperatorSheaf X) U)))
    ((IsProjective.iff_projective _).1 (Module.Projective.of_free
      (R := (differentialOperatorSheaf X).obj.obj (op U))))

variable {Z : Set X.left} (hZ : IsLocallyClosed Z)
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  (O : SheafOfModules.{u} (differentialOperatorSheaf X)) (c : ℕ)

/-- The chart modules are covered by finite sums of the free sheaf on the open. -/
def chartConcentration [Smooth X.hom] (hU : IsAffineOpen U) (hZU : Z ⊆ U)
    [IsNoetherianRing (differentialOperatorsOn X U)]
    (hgen : ∀ q, q ≠ c →
      Subsingleton (Ext.{u} ((extendByZero hZ).obj (freeOn (differentialOperatorSheaf X) U)) O q)) :
    CoveredConcentration (k := k) (extendByZero hZ) (sectionsAt U) O
      (localExtModule U hZ O c) c where
  class' := IsChartModule U
  generator := fun F => ∃ m, Nonempty
    (F = (⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) U : SheafOfModules.{u} _))
  theta M := localTheta U hZ O c M
  theta_natural f x := localTheta_naturality U hZ O c f x
  bijective_theta_generator F hF := by
    obtain ⟨m, ⟨rfl⟩⟩ := hF
    exact bijective_theta_biproduct (extendByZero hZ) _ O c (sectionsAt U) _
      (fun M => (localTheta U hZ O c M).toAddMonoidHom)
      (fun f x => localTheta_naturality U hZ O c f x)
      fun _ => bijective_localTheta_generator U hZ O c
  subsingleton_generator F hF q hq := by
    obtain ⟨m, ⟨rfl⟩⟩ := hF
    exact subsingleton_ext_biproduct (extendByZero hZ) _ O q fun _ => hgen q hq
  subsingleton_ext_sections F hF i := by
    obtain ⟨m, ⟨rfl⟩⟩ := hF
    refine subsingleton_ext_biproduct (sectionsAt U) _ _ (i + 1) fun _ => ?_
    have := projective_sectionsAt_freeOn U
    exact ⟨fun x y => (Ext.eq_zero_of_projective x).trans (Ext.eq_zero_of_projective y).symm⟩
  cover M hM := by
    have : Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) := hM.2
    obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := differentialOperatorsOn X U)
      (M := sectionsModule X M U)
    let p : (⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) ⟶ M :=
      biproduct.desc fun i => sectionHom U (s i)
    have hp : Function.Surjective (sectionsMapLinear p U) := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨sectionsMapLinear (biproduct.ι _ i) U (freeOnSection _ U), ?_⟩
      refine (congrArg (fun f : freeOn _ U ⟶ M => sectionsMapLinear f U (freeOnSection _ U))
        (biproduct.ι_desc (fun i => sectionHom U (s i)) i)).trans ?_
      exact sectionHom_app U (s i)
    have hF : ((forgetAction X).obj
        (⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) U)).IsLocalizingOn U :=
      isLocalizingOn_biproduct U _ fun _ => isLocalizingOn_freeOn U hU
    have hK : Module.Finite (differentialOperatorsOn X U) (sectionsModule X (kernel p) U) := by
      have hfree : Module.Finite (differentialOperatorsOn X U)
          (sectionsModule X (freeOn (differentialOperatorSheaf X) U) U) :=
        Module.Finite.of_surjective (LinearMap.toSpanSingleton _ _ (freeOnSection _ U))
          (bijective_smul_freeOnSection (R := differentialOperatorSheaf X) U).2
      have : Module.Finite (differentialOperatorsOn X U)
          (sectionsModule X (⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) U) :=
        Module.Finite.of_surjective (∑ i, (sectionsMapLinear (biproduct.ι _ i) U).comp
          (LinearMap.proj i)) fun y => ⟨fun i => sectionsMapLinear (biproduct.π _ i) U y, by
            rw [LinearMap.sum_apply]
            exact (sectionsMapLinear_biproduct_total _ U y).symm⟩
      have : _root_.IsNoetherian (differentialOperatorsOn X U)
          (sectionsModule X (⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) U) :=
        isNoetherian_of_isNoetherianRing_of_finite (differentialOperatorsOn X U) _
      exact Module.Finite.of_injective (sectionsMapLinear (kernel.ι p) U)
        ((ModuleCat.mono_iff_injective _).1
          (inferInstanceAs (Mono ((sectionsAt U).map (kernel.ι p)))))
    let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
      ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel p)
    refine ⟨_, _, kernel.ι p, p, kernel.condition p, ⟨m, ⟨rfl⟩⟩,
      ⟨isLocalizingOn_kernel U hF hM.1, hK⟩,
      shortExact_map_extendByZero_of_stalks hZ fun x hx => ?_, ?_⟩
    · exact ShortComplex.ShortExact.mk'
        (hS.map_of_mono_of_preservesKernel (stalkAb (differentialOperatorSheaf X) x) inferInstance
          inferInstance)
        (inferInstanceAs (Mono ((stalkAb (differentialOperatorSheaf X) x).map (kernel.ι p))))
        (epi_stalkAb_of_surjective U hU hM.1 hp (hZU hx))
    · exact ShortComplex.ShortExact.mk'
        (hS.map_of_mono_of_preservesKernel (sectionsAt U) inferInstance inferInstance)
        (inferInstanceAs (Mono ((sectionsAt U).map (kernel.ι p))))
        ((ModuleCat.epi_iff_surjective _).2 hp)

omit [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))] in
/-- A quasi-coherent sheaf of left D-modules with finitely generated sections is a chart module. -/
theorem isChartModule_of_isCoherentDModule [Smooth X.hom] (hU : IsAffineOpen U)
    (hM : IsCoherentDModule M) : IsChartModule U M :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM.1
  ⟨Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M) hU, hM.finite hU⟩

omit [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))] in
/-- With coordinates and Noetherian functions the differential operators are Noetherian. -/
theorem isNoetherianRing_differentialOperatorsOn (hU : IsAffineOpen U) {n : ℕ}
    (f : CoordinateSystem k Γ(X.left, U) (Fin n)) [IsNoetherianRing Γ(X.left, U)] :
    IsNoetherianRing (differentialOperatorsOn X U) :=
  isNoetherianRing_iff.2
    ((differentialFrameOn X hU f).isNoetherian_of_finite (differentialOperatorsOn X U))

/-- Below the degree of concentration the extensions with supports in the chart vanish. -/
theorem subsingleton_chart_lt [Smooth X.hom] (hU : IsAffineOpen U) (hZU : Z ⊆ U)
    [IsNoetherianRing (differentialOperatorsOn X U)]
    (hgen : ∀ q, q ≠ c →
      Subsingleton (Ext.{u} ((extendByZero hZ).obj (freeOn (differentialOperatorSheaf X) U)) O q))
    (hM : IsCoherentDModule M) {q : ℕ} (hq : q < c) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj M) O q) :=
  (chartConcentration U hZ O c hU hZU hgen).subsingleton_lt q hq M
    (isChartModule_of_isCoherentDModule U hU hM)

/-- The extensions with supports in the chart are the extensions of the sections over it. -/
theorem nonempty_linearEquiv_chart [Smooth X.hom] (hU : IsAffineOpen U) (hZU : Z ⊆ U)
    [IsNoetherianRing (differentialOperatorsOn X U)]
    (hgen : ∀ q, q ≠ c →
      Subsingleton (Ext.{u} ((extendByZero hZ).obj (freeOn (differentialOperatorSheaf X) U)) O q))
    (hM : IsCoherentDModule M) (i : ℕ) :
    Nonempty (Ext.{u} ((extendByZero hZ).obj M) O (c + i) ≃ₗ[k]
      Ext.{u} ((sectionsAt U).obj M) (localExtModule U hZ O c) i) :=
  (chartConcentration U hZ O c hU hZU hgen).nonempty_linearEquiv i M
    (isChartModule_of_isCoherentDModule U hU hM)

end LanglandsStatement
