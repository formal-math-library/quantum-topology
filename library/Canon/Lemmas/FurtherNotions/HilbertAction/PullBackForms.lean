/-
The pull-back of the tautological bundles on the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.PullBack
import Canon.Lemmas.FurtherNotions.HilbertAction.StructureSheaf
import Canon.Lemmas.FurtherNotions.HilbertAction.TautologicalForms
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# The pull-back of the tautological bundles

The tensor powers of the duals of the tautological bundles are vector bundles, and their pull-backs
are the same powers.

## Main results

* `Supplements.HilbertKTheory.isPullBack_pullFunctions`: the pull-back of the structure sheaf.
* `Supplements.HilbertKTheory.PullMap.IsPullBack.forms`: the pull-back of a product with the dual
  of a tautological bundle.
* `Supplements.HilbertKTheory.exists_isPullBack_iterate_forms`: the pull-back of the powers.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s s' : Finset ℕ} {n : ℕ}

/-! ### The structure sheaf -/

section Structure

theorem isQuasiCoherent_structureSheaf (s : Finset ℕ) : IsQuasiCoherent (structureSheaf s) :=
  (isCoherent_structureSheaf s).isQuasiCoherent

/-- The constant function one as a section of the structure sheaf. -/
def unitSection (A : Site s) : (structureSheaf s).obj (A.up (-A.weight)) :=
  ⟨1, by
    show (1 : Functions A.chart) ∈ piece A.chart (A.weight + -A.weight)
    rw [add_neg_cancel]
    exact one_mem_piece⟩

theorem of_eq_smul (A : Site s) (w : ℤ × ℤ) (f : piece A.chart (A.weight + w)) :
    Sections.of (isQuasiCoherent_structureSheaf s) A w f =
      (f : Functions A.chart) • Sections.of (isQuasiCoherent_structureSheaf s) A (-A.weight)
        (unitSection A) := by
  let g : A.up (-A.weight) ⟶ A.up w := homOf (subset_refl A.chart) f.2 (by
    show A.weight + w - (A.weight + -A.weight) = _
    rw [add_neg_cancel, sub_zero])
  refine Eq.trans (congrArg (Sections.of _ A w) (Subtype.ext ?_))
    (Sections.of_map g rfl (unitSection A))
  exact ((congrArg (· * f.1) (map_one (res (subset_refl A.chart)))).trans (one_mul f.1)).symm

theorem smul_unitSection_eq_zero {A : Site s} {f : Functions A.chart}
    (hf : f • Sections.of (isQuasiCoherent_structureSheaf s) A (-A.weight) (unitSection A) = 0) :
    f = 0 := by
  refine (DirectSum.decompose (piece A.chart)).injective (DFinsupp.ext fun v => Subtype.ext ?_)
  have h := congrArg (Sections.proj (v - A.weight)) hf
  rw [Sections.proj_smul_of, map_zero] at h
  have h' : res (subset_refl A.chart) 1 * Hom.fn (component A f (-A.weight) (v - A.weight)) = 0 :=
    congrArg Subtype.val h
  rw [map_one, one_mul, component_fn, sub_neg_eq_add, sub_add_cancel] at h'
  rw [h', DirectSum.decompose_zero]
  rfl

/-- The functions are the sections of the structure sheaf. -/
def sectionsEquiv (A : Site s) :
    Functions A.chart ≃ₗ[Functions A.chart] Sections (isQuasiCoherent_structureSheaf s) A :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (Sections.of _ A _ (unitSection A))) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => smul_unitSection_eq_zero hf, fun y => ?_⟩
    induction y using Sections.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of w f => exact ⟨f.1, (of_eq_smul A w f).symm⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ a b⟩

theorem sectionsEquiv_one (A : Site s) : sectionsEquiv A 1 =
    Sections.of (isQuasiCoherent_structureSheaf s) A (-A.weight) (unitSection A) :=
  (LinearEquiv.ofBijective_apply _ _).trans
    ((LinearMap.toSpanSingleton_apply _ _ _ _).trans (one_smul _ _))

theorem isVectorBundle_structureSheaf (s : Finset ℕ) :
    IsVectorBundle (isQuasiCoherent_structureSheaf s) :=
  fun A => .of_equiv (sectionsEquiv A)

variable (h : s ⊆ s')

/-- The pull-back of functions. -/
def pullFunctions : PullMap h (structureSheaf s) (structureSheaf s') where
  app A := (res (forgetSite_subset h A)).toLinearMap.restrict fun _ =>
    res_mem_piece (forgetSite_subset h A)
  naturality {A B} hAB f x := Subtype.ext <| by
    show res (forgetSite_subset h B) (res (Hom.le f) x.1 * Hom.fn f) =
      res hAB (res (forgetSite_subset h A) x.1) * res (forgetSite_subset h B) (Hom.fn f)
    rw [map_mul, res_res, res_res]

/-- The structure sheaf is the pull-back of that of the smaller flags. -/
theorem isPullBack_pullFunctions : (pullFunctions h).IsPullBack (isQuasiCoherent_structureSheaf s)
    (isQuasiCoherent_structureSheaf s') := fun A =>
  (IsBaseChange.iff_of_equiv_comm (sectionsEquiv (forgetSite h A)) (sectionsEquiv A) <|
    LinearMap.ext_ring <| (congrArg _ (sectionsEquiv_one (forgetSite h A))).trans <|
      ((pullFunctions h).sectionsHom_of _ _ A _ _).trans <|
        (congrArg (Sections.of _ A _) (Subtype.ext (map_one (res (forgetSite_subset h A))))).trans
          ((congrArg (sectionsEquiv A) (map_one (res (forgetSite_subset h A)))).trans
            (sectionsEquiv_one A)).symm).1 (IsBaseChange.linearMap _ _)

end Structure

/-! ### Forms -/

section Forms

variable {E : Site s ⥤ ModuleCat.{0} ℂ} (hE : IsQuasiCoherent E)
  (hF : IsQuasiCoherent (forms n E)) (A : Site s)

/-- The sum of two raisings of the degree. -/
def upHom (v w : ℤ × ℤ) : (A.up v).up w ⟶ A.up (v + w) :=
  restrict (A := (A.up v).up w) (B := A.up (v + w)) (subset_refl A.chart) (add_assoc _ _ _)

/-- The value of a form at a monomial. -/
def formValue (w : ℤ × ℤ) (m : ℕ × ℕ) :
    (forms n E).obj (A.up w) →ₗ[ℂ] E.obj (A.up (w + degree m)) :=
  (E.map (upHom A w (degree m))).hom ∘ₗ LinearMap.proj m ∘ₗ
    Submodule.subtype (formSubmodule n E (A.up w))

theorem formValue_apply (w : ℤ × ℤ) (m : ℕ × ℕ) (ω : (forms n E).obj (A.up w)) :
    formValue A w m ω = E.map (upHom A w (degree m)) (ω.1 m) := rfl

/-- The values at a monomial of the forms of all degrees. -/
def valueHom (m : ℕ × ℕ) : Sections hF A →ₗ[ℂ] Sections hE A :=
  Sections.desc hF fun w => Sections.of hE A (w + degree m) ∘ₗ formValue A w m

theorem valueHom_of (m : ℕ × ℕ) (w : ℤ × ℤ) (ω : (forms n E).obj (A.up w)) :
    valueHom hE hF A m (Sections.of hF A w ω) =
      Sections.of hE A (w + degree m) (formValue A w m ω) :=
  Sections.desc_of _ w ω

theorem valueHom_smul (m : ℕ × ℕ) (a : Functions A.chart) (x : Sections hF A) :
    valueHom hE hF A m (a • x) = a • valueHom hE hF A m x := by
  induction a using DirectSum.Decomposition.inductionOn (piece A.chart) with
  | zero => rw [zero_smul, map_zero, zero_smul]
  | @homogeneous v a =>
    induction x using Sections.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | of w x =>
      rw [Sections.smul_of a.2, valueHom_of, valueHom_of, Sections.smul_of a.2, formValue_apply,
        formValue_apply]
      have h := map_map (F := E) (Hom.up (raise A a w) (degree m)) (upHom A (w + v) (degree m))
        (x.1 m)
      refine (congrArg (Sections.of hE A _) h).trans
        (Eq.trans ?_ (congrArg (Sections.of hE A _) (map_map _ _ (x.1 m))).symm)
      have h₁ : res (subset_refl A.chart) a.1 * 1 = res (subset_refl A.chart) 1 * a.1 := by
        rw [res_self, map_one, mul_one, one_mul]
      exact Sections.of_map_congr hE (add_right_comm _ _ _) h₁ (x.1 m)
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | add a b ha hb => rw [add_smul, map_add, add_smul, ha, hb]

theorem proj_valueHom (m : ℕ × ℕ) (w : ℤ × ℤ) (x : Sections hF A) :
    Sections.proj (w + degree m) (valueHom hE hF A m x) = formValue A w m (Sections.proj w x) := by
  refine LinearMap.congr_fun (f := Sections.proj (w + degree m) ∘ₗ valueHom hE hF A m)
    (g := formValue A w m ∘ₗ Sections.proj w) (Sections.linearMap_ext fun v x => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, valueHom_of]
  by_cases h : v = w
  · subst h
    rw [Sections.proj_of, Sections.proj_of]
  · rw [Sections.proj_of_ne h, Sections.proj_of_ne fun h' => h (add_right_cancel h'), map_zero]

variable {A} (B : A.chart)

/-- The values on the members of a basis of the forms of all degrees. -/
def valuesHom : Sections hF A →ₗ[Functions A.chart] B.1 → Sections hE A :=
  LinearMap.pi fun b =>
    { valueHom hE hF A b with map_smul' := valueHom_smul hE hF A b }

theorem map_upHom_eq_zero {w : ℤ × ℤ} {v : ℤ × ℤ} {x : E.obj ((A.up v).up w)}
    (hx : E.map (upHom A v w) x = 0) : x = 0 := by
  have h := congrArg (E.map (restrict (A := A.up (v + w)) (B := (A.up v).up w) (subset_refl A.chart)
    (add_assoc _ _ _).symm)) hx
  rw [map_map, map_zero] at h
  refine (Eq.trans ?_ (map_congr (g := 𝟙 _) ?_ x).symm).trans h
  · rw [E.map_id]
    rfl
  · exact (mul_one _).trans (map_one _)

theorem bijective_valuesHom (hB : B.1.card = n) : Function.Bijective (valuesHom hE hF B) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => Sections.ext fun w => ?_
    rw [map_zero]
    refine (bijective_formValues (A := A.up w) hE.isLinear B hB).1 (funext fun b => ?_)
    refine (map_upHom_eq_zero (A := A) (v := w) (w := degree b) ?_).trans
      (congrFun (map_zero ((formValues B.1 n E).app (A.up w)).hom) b).symm
    refine (proj_valueHom hE hF A b w x).symm.trans ?_
    rw [show valueHom hE hF A b x = 0 from congrFun hx b, map_zero]
  · suffices H : ∀ (b : B.1) (z : Sections hE A), Pi.single b z ∈ LinearMap.range
        (valuesHom hE hF B) from fun y => by
      rw [← Finset.univ_sum_single y]
      exact sum_mem fun b _ => H b (y b)
    intro b z
    induction z using Sections.induction_on with
    | zero => rw [Pi.single_zero]; exact zero_mem _
    | of v e =>
      let e' : E.obj ((A.up (v - degree b)).up (degree b)) := E.map (restrict (A := A.up v)
        (B := (A.up (v - degree b)).up (degree b)) (subset_refl A.chart) (by
          show A.weight + v = A.weight + (v - degree b) + degree b
          rw [add_assoc, sub_add_cancel])) e
      obtain ⟨ω, hω, h⟩ := exists_form (A := A.up (v - degree b)) hE.isLinear B hB
        (Pi.single b e')
      refine ⟨Sections.of hF A (v - degree b) ⟨ω, hω⟩, funext fun b' => ?_⟩
      refine (valueHom_of hE hF A b' _ _).trans ((congrArg (fun x => Sections.of hE A _
        (E.map (upHom A (v - degree b) (degree b')) x)) (h b')).trans ?_)
      by_cases hb : b' = b
      · subst hb
        rw [Pi.single_eq_same, Pi.single_eq_same, map_map]
        refine (Sections.of_map_congr hE (sub_add_cancel v (degree b')) (f' := 𝟙 _) ?_ e).trans ?_
        · exact (mul_one _).trans (map_one (res (subset_refl A.chart)))
        · rw [E.map_id]
          rfl
      · rw [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hb, map_zero, map_zero]
    | add x y hx hy => rw [Pi.single_add]; exact add_mem hx hy

/-- The forms of all degrees are given by their values on the members of a basis. -/
def valuesEquiv (hB : B.1.card = n) : Sections hF A ≃ₗ[Functions A.chart] B.1 → Sections hE A :=
  LinearEquiv.ofBijective _ (bijective_valuesHom hE hF B hB)

/-- The product of a vector bundle with the dual of a tautological bundle is a vector bundle. -/
theorem IsVectorBundle.forms (hn : n ∈ s) (hE' : IsVectorBundle hE) :
    IsVectorBundle hF := fun A => by
  obtain ⟨B, hB, hn⟩ := Finset.mem_image.1 (A.image_card.symm ▸ hn)
  have := hE' A
  exact .of_equiv ((DFinsupp.linearEquivFunOnFintype (R := Functions A.chart)
    (M := fun _ : B => Sections hE A)).trans (valuesEquiv hE hF ⟨B, hB⟩ hn).symm)

end Forms

variable {h : s ⊆ s'} {E : Site s ⥤ ModuleCat.{0} ℂ} {G : Site s' ⥤ ModuleCat.{0} ℂ}

namespace PullMap

variable (φ : PullMap h E G)

theorem appUp_map {A B : Site s'} (hAB : A.chart ⊆ B.chart) {v w : ℤ × ℤ}
    (f : (forgetSite h A).up v ⟶ (forgetSite h B).up w) (g : A.up v ⟶ B.up w)
    (hg : Hom.fn g = res (forgetSite_subset h B) (Hom.fn (B := (forgetSite h B).up w) f))
    (x : E.obj ((forgetSite h A).up v)) :
    φ.appUp B w (E.map f x) = G.map g (φ.appUp A v x) :=
  (φ.naturality (A := A.up v) (B := B.up w) hAB f x).trans (map_congr hg.symm _)

theorem forms_mem (hn : n ∈ s) (hE : IsLinear E) (hG : IsLinear G) (A : Site s')
    {ω : ∀ m : ℕ × ℕ, E.obj ((forgetSite h A).up (degree m))}
    (hω : ω ∈ formSubmodule n E (forgetSite h A)) :
    (fun m => φ.appUp A (degree m) (ω m)) ∈ formSubmodule n G A := by
  obtain ⟨B, hB, hn⟩ := Finset.mem_image.1 ((forgetSite h A).image_card.symm ▸ hn)
  refine (mem_formSubmodule_iff hG ⟨B, forgetSite_subset h A hB⟩ hn).2 fun m => ?_
  refine (congrArg (φ.appUp A (degree m)) ((mem_formSubmodule_iff hE ⟨B, hB⟩ hn).1 hω m)).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => ?_))
  exact φ.appUp_map (subset_refl _) _ _ (res_coeff (forgetSite_subset h A) ⟨B, hB⟩ m b).symm _

/-- The pull-back of forms. -/
def forms (hn : n ∈ s) (hE : IsLinear E) (hG : IsLinear G) :
    PullMap h (HilbertKTheory.forms n E) (HilbertKTheory.forms n G) where
  app A := (LinearMap.pi fun m : ℕ × ℕ => φ.appUp A (degree m) ∘ₗ LinearMap.proj m).restrict
    fun _ => φ.forms_mem hn hE hG A
  naturality hAB f ω := Subtype.ext <| funext fun m =>
    φ.appUp_map hAB (Hom.up f (degree m)) (Hom.up (pullHom h hAB f) (degree m)) rfl (ω.1 m)

variable {φ} (hE : IsQuasiCoherent E) (hG : IsQuasiCoherent G)
  (hE' : IsQuasiCoherent (HilbertKTheory.forms n E))
  (hG' : IsQuasiCoherent (HilbertKTheory.forms n G))

theorem sections_valueHom (hn : n ∈ s) (A : Site s') (m : ℕ × ℕ)
    (x : Sections hE' (forgetSite h A)) :
    φ.sections hE hG A (valueHom hE hE' (forgetSite h A) m x) =
      valueHom hG hG' A m ((φ.forms hn hE.isLinear hG.isLinear).sections hE' hG' A x) := by
  induction x using Sections.induction_on with
  | zero => simp only [map_zero]
  | of w x =>
    have h₁ := (φ.forms hn hE.isLinear hG.isLinear).sectionsHom_of hE' hG' A w x
    refine (congrArg (φ.sections hE hG A) (valueHom_of hE hE' (forgetSite h A) m w x)).trans
      ((φ.sectionsHom_of hE hG A _ _).trans (Eq.trans (congrArg (Sections.of hG A _) ?_)
        ((congrArg (valueHom hG hG' A m) h₁).trans (valueHom_of hG hG' A m w _)).symm))
    exact (φ.naturality (A := (A.up w).up (degree m)) (B := A.up (w + degree m)) (subset_refl _)
      (upHom (forgetSite h A) w (degree m)) (x.1 m)).trans
        (map_congr (map_one (res (forgetSite_subset h A))) _)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The product of the pull-back with the dual of the tautological bundle is the pull-back of the
product. -/
theorem IsPullBack.forms (hn : n ∈ s) (hφ : φ.IsPullBack hE hG) :
    (φ.forms hn hE.isLinear hG.isLinear).IsPullBack hE' hG' := fun A => by
  obtain ⟨B, hB, hB'⟩ := Finset.mem_image.1 ((forgetSite h A).image_card.symm ▸ hn)
  refine (IsBaseChange.iff_of_equiv_comm (valuesEquiv hE hE' ⟨B, hB⟩ hB')
    (valuesEquiv hG hG' ⟨B, forgetSite_subset h A hB⟩ hB') ?_).2 ((hφ A).finitePow B)
  exact LinearMap.ext fun x => funext fun b => sections_valueHom hE hG hE' hG' hn A b x

end PullMap

variable (h) in
/-- The tensor powers of the dual of a tautological bundle are vector bundles, and those of the
larger flags are the pull-backs of those of the smaller ones. -/
theorem exists_isPullBack_iterate_forms (hn : n ∈ s) (k : ℕ) :
    ∃ (hE : IsCoherent ((forms n)^[k] (structureSheaf s)))
      (hG : IsCoherent ((forms n)^[k] (structureSheaf s')))
      (φ : PullMap h ((forms n)^[k] (structureSheaf s)) ((forms n)^[k] (structureSheaf s'))),
      IsVectorBundle hE.isQuasiCoherent ∧ φ.IsPullBack hE.isQuasiCoherent hG.isQuasiCoherent := by
  induction k with
  | zero => exact ⟨isCoherent_structureSheaf s, isCoherent_structureSheaf s', pullFunctions h,
      isVectorBundle_structureSheaf s, isPullBack_pullFunctions h⟩
  | succ k ih =>
    obtain ⟨h₁, h₂, φ, hE, hφ⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨h₁.forms hn, h₂.forms (h hn), φ.forms hn h₁.isLinear h₂.isLinear, hE.forms _ _ hn,
      hφ.forms _ _ _ _ hn⟩

end Supplements.HilbertKTheory

end
