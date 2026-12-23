import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationValue
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FibreDivision
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Chain
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KoszulPair

/-!
# The extension from the upper space for two strands

For `GL₂` the upper space is the zero locus of the entry `x̃₁` of `Ad_{g₁}⁻¹ X` below the diagonal.
So the right adjoint of the restriction to it takes the pullback of `[-y₂, x̃₂]` to
`[x̃₁, y₁] ⊗ [-y₂, x̃₂]`.

## Main results

* `FurtherTheory.KnorrerPair.nonempty_rightAdjoint_iso`: its value for two strands.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open OblomkovRozansky.PairFactorization (pairRep pairRep_apply pairSign pairMap upperEntry
  strandCharacter)
open FurtherTheory.EquivariantSplitting
open scoped TensorProduct

namespace FurtherTheory

section General

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {X Y : MixedFactorization S F}

/-- A map of factorizations is an isomorphism if it is bijective on cochains. -/
theorem isIso_of_bijective_cochainMap (f : X ⟶ Y) (h : Function.Bijective (cochainMap f)) :
    IsIso f := by
  have hf := isFormMap_cochainMap f
  let e := (LinearEquiv.ofBijective (cochainMap f) h).symm
  have he : ∀ m, cochainMap f (e m) = m :=
    (LinearEquiv.ofBijective (cochainMap f) h).apply_symm_apply
  have hA : IsFormMap ⊤ 0 Y.rep Y.sign X.rep X.sign e.toLinearMap :=
    { map_ext := fun a m => h.1 ((he _).trans (by simp [hf.map_ext, he]))
      map_mul := fun g m => h.1 ((he _).trans (by simp [hf.map_mul, he]))
      map_sign := fun m => h.1 ((he _).trans (by simp [hf.map_sign, he]))
      map_weight := fun s hs m => h.1 ((he _).trans (by simp [hf.map_weight s hs, he])) }
  have hc : ∀ m, e.toLinearMap (cochainTotal Y m) = cochainTotal X (e.toLinearMap m) := fun m =>
    h.1 ((he _).trans (by rw [cochainMap_cochainTotal, LinearEquiv.coe_coe, he]))
  have hg : homOfCochainMap e.toLinearMap hA hc ≫ f = 𝟙 Y := cochainMap_injective fun m => by
    obtain ⟨m, rfl⟩ := h.2 m
    rw [cochainMap_comp, cochainMap_homOfCochainMap, LinearEquiv.coe_coe, he, ← cochainMap_comp,
      Category.comp_id]
  refine ⟨homOfCochainMap e.toLinearMap hA hc, cochainMap_injective fun m => h.1 ?_, hg⟩
  rw [← cochainMap_comp, Category.assoc, hg, Category.comp_id, ← cochainMap_comp, Category.id_comp]

theorem cochainTotal_of_strict (hX : ∀ T, T ≠ ∅ → X.diff T = 0) (m : S.cochains X.carrier)
    (T : Finset (Root n ℓ)) (z : S.Point) : (cochainTotal X m).1 T z =
      (ceC X.rational m).1 T z + (-1 : ℂ) ^ T.card • X.diff ∅ z (m.1 T z) :=
  congrFun (congrFun (EquivariantFactorization.total_eq_of_strict hX m.1) T) z

end General

namespace KnorrerPair

/-! ### The equation of the upper space -/

/-- The position above the diagonal. -/
def pairRoot : Root 2 1 :=
  ⟨0, 0, 1, by decide⟩

theorem eq_pairRoot (a : Root 2 1) : a = pairRoot :=
  Finset.mem_singleton.1 (univ_root_two ▸ Finset.mem_univ a)

theorem mem_upperLocus {z : ConfigPoint 2 2} (h : slicedEntry pairRoot z = 0) :
    z ∈ upperLocus 2 := fun i j hij => by
  rw [← h, slicedEntry, ← eq_pairRoot ⟨0, j, i, hij⟩]

theorem isTranslation_slicedEntry : IsTranslation (configurationSpace 2 2).ring
    (slicedEntry pairRoot) (moveEntry pairRoot) where
  mem := slicedMatrix_mem _ _
  zero := moveEntry_zero pairRoot
  add := slicedEntry_moveEntry_self pairRoot
  affine := configRing_le_affine pairRoot

/-- The projection to the upper space. -/
def dropPair (z : (configurationSpace 2 2).Point) : (upperSpace 2).Point :=
  ⟨dropEntry pairRoot z,
    mem_upperLocus ((slicedEntry_moveEntry_self pairRoot z _).trans (add_neg_cancel _))⟩

/-- The upper space is the zero locus of the entry below the diagonal. -/
def pairEquation : SplitEquation (upperSpace 2) (configurationSpace 2 2) where
  toFun z := z.1
  regular a ha := ⟨a, ha, rfl⟩
  map_smul _ _ := rfl
  eqn := slicedEntry pairRoot
  eqn_mem := slicedMatrix_mem _ _
  character := entryCharacter pairRoot
  character_mem := entryCharacter_mem pairRoot
  eqn_smul h z := slicedEntry_smul (B := ∅) (fun b _ _ hb => absurd (eq_pairRoot b) hb) h
    fun b hb => absurd hb (Finset.notMem_empty b)
  eqn_toFun z := z.2 pairRoot.row_lt_col
  retract := dropPair
  lift := liftAlong dropPair <| by
    rintro _ ⟨b, hb, rfl⟩
    exact comp_moveEntry_mem (Subalgebra.neg_mem _ (slicedMatrix_mem _ _)) hb
  lift_smul s b c h z :=
    (h _).trans (congrArg b.1 (Subtype.ext (dropEntry_smul pairRoot s z)).symm)
  lift_toFun b z := congrArg b.1 (Subtype.ext (dropEntry_of_eq_zero (z.2 pairRoot.row_lt_col)))
  lift_eq _ _ := rfl
  exists_eq_mul b hb h := by
    obtain ⟨g, hg, e⟩ := isTranslation_slicedEntry.exists_eq_smul (regularMaps_complex.2 hb)
      fun z hz => h ⟨z, mem_upperLocus hz⟩
    exact ⟨g, regularMaps_complex.1 hg, e⟩
  eq_zero b hb := isTranslation_slicedEntry.eq_zero_of_smul_eq_zero (regularMaps_complex.2 hb)

/-! ### The two parts of the factorization -/

/-- The pullback of `[-y₂, x̃₂]` to the upper space. -/
abbrev upperPair :
    MixedFactorization (upperSpace 2) fun z => potential 2 (pairEquation.toFun z) :=
  upperPullbackObj reducedPair

theorem upperPair_diff_ne (T : Finset (Root 2 2)) (hT : T ≠ ∅) : upperPair.diff T = 0 :=
  funext fun _ => congrFun (reducedPair_diff_ne T hT) _

/-- The projection of `[x̃₁, y₁] ⊗ [-y₂, x̃₂]` to the second factor. -/
def toUpper : tensorPair.carrier →ₗ[ℂ] upperPair.carrier :=
  fstPart

/-- The inclusion of the second factor. -/
def fromUpper : upperPair.carrier →ₗ[ℂ] tensorPair.carrier :=
  TensorProduct.mk ℂ (ℂ × ℂ) (ℂ × ℂ) (1, 0)

/-- The projection to the second factor in odd degree. -/
def toLine : tensorPair.carrier →ₗ[ℂ] upperPair.carrier :=
  pairSign ∘ₗ sndPart

/-- The inclusion of the second factor in odd degree. -/
def fromLine : upperPair.carrier →ₗ[ℂ] tensorPair.carrier :=
  TensorProduct.mk ℂ (ℂ × ℂ) (ℂ × ℂ) (0, 1) ∘ₗ pairSign

theorem toUpper_fromUpper (q : upperPair.carrier) : toUpper (fromUpper q) = q :=
  one_smul ℂ (q : ℂ × ℂ)

theorem toUpper_fromLine (q : upperPair.carrier) : toUpper (fromLine q) = 0 :=
  zero_smul ℂ (pairSign q)

theorem fromUpper_add_fromLine (w : tensorPair.carrier) :
    fromUpper (toUpper w) + fromLine (toLine w) = w :=
  (congrArg (fun q => ((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] fstPart w + ((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] q)
    (pairSign_pairSign (sndPart w))).trans (eq_parts w)

theorem toUpper_sign (w : tensorPair.carrier) :
    toUpper (tensorPair.sign w) = upperPair.sign (toUpper w) := by
  have e : fstPart ∘ₗ TensorProduct.map pairSign pairSign = pairSign ∘ₗ fstPart :=
    TensorProduct.ext' fun p q => by simp [fstPart_tmul, pairSign]
  exact LinearMap.congr_fun e w

theorem toUpper_rep (h : EquivGroup (GL (Fin 2) ℂ) 2 2) (w : tensorPair.carrier) :
    toUpper (tensorPair.rep h w) = upperPair.rep h (toUpper w) := by
  have e : fstPart ∘ₗ TensorProduct.map (pairRep (strandCharacter 0)⁻¹ h)
      (pairRep (strandCharacter 1) h) = pairRep (strandCharacter 1) h ∘ₗ fstPart :=
    TensorProduct.ext' fun p q => by simp [fstPart_tmul, pairRep_apply]
  exact LinearMap.congr_fun e w

theorem toUpper_diff (z : (configurationSpace 2 2).Point) (w : tensorPair.carrier) :
    toUpper (tensorPair.diff ∅ z w) = slicedEntry pairRoot z • sndPart w +
      pairMap (-upperEntry 1 z) (PairFactorization.lowerEntry 1 z) (fstPart w) := by
  let D := pairMap (-upperEntry 1 z) (PairFactorization.lowerEntry 1 z)
  have e : (tensorPair.diff ∅ z : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] _) =
      TensorProduct.map (pairMap (slicedEntry pairRoot z) (upperEntry 0 z)) LinearMap.id +
        TensorProduct.map pairSign D :=
    TensorProduct.ext' fun p q => tensorPair_diff z p q
  have h : fstPart ∘ₗ (TensorProduct.map (pairMap (slicedEntry pairRoot z) (upperEntry 0 z))
      LinearMap.id + TensorProduct.map pairSign D) =
        slicedEntry pairRoot z • sndPart + D ∘ₗ fstPart :=
    TensorProduct.ext' fun p q => by
      simp [fstPart_tmul, sndPart_tmul, pairMap, pairSign, mul_smul]
  exact (congrArg fstPart (LinearMap.congr_fun e w)).trans (LinearMap.congr_fun h w)

theorem toUpper_diff_toFun (z : (upperSpace 2).Point) (w : tensorPair.carrier) :
    toUpper (tensorPair.diff ∅ (pairEquation.toFun z) w) = upperPair.diff ∅ z (toUpper w) := by
  have h : ((((ConfigPoint.g z.1 0)⁻¹ * ConfigPoint.g z.1 1)⁻¹).val * slicedMatrix z.1 *
      ((ConfigPoint.g z.1 0)⁻¹ * ConfigPoint.g z.1 1).val) 1 0 =
        (((ConfigPoint.g z.1 1)⁻¹).val * ConfigPoint.X z.1 * (ConfigPoint.g z.1 1).val) 1 0 := by
    simp [slicedMatrix, Matrix.mul_assoc]
  rw [toUpper_diff, show slicedEntry pairRoot (pairEquation.toFun z) = 0 from
    pairEquation.eqn_toFun z, zero_smul, zero_add]
  exact (congrArg (fun c => pairMap (-upperEntry 1 z.1) c (fstPart w)) h.symm).trans
    (reducedPair_diff ((upperProjection 2).toFun z) (fstPart w)).symm

theorem toUpper_diff_fromLine (z : (configurationSpace 2 2).Point) (q : upperPair.carrier) :
    toUpper (tensorPair.diff ∅ z (fromLine q)) = slicedEntry pairRoot z • upperPair.sign q := by
  have h : fstPart (fromLine q) = 0 := toUpper_fromLine q
  have h' : sndPart (fromLine q) = pairSign q := one_smul ℂ (pairSign q)
  rw [toUpper_diff, h, h', map_zero, add_zero]
  rfl

theorem toUpper_total (m : (configurationSpace 2 2).cochains tensorPair.carrier)
    (T : Finset (Root 2 2)) (z : (configurationSpace 2 2).Point) :
    (valueC toUpper (cochainTotal tensorPair m)).1 T z =
      (ceC upperPair.rational (valueC toUpper m)).1 T z +
        (-1 : ℂ) ^ T.card • toUpper (tensorPair.diff ∅ z (m.1 T z)) := by
  rw [coe_valueC, cochainTotal_of_strict fun _ => tensorPair_diff_ne, map_add, map_smul,
    ceC_valueC tensorPair.rational upperPair.rational fun a t => toUpper_rep (rootSubgroup a t)]
  rfl

/-! ### The comparison with the push-forward -/

theorem cochainTotal_res_toUpper (m : (configurationSpace 2 2).cochains tensorPair.carrier) :
    cochainTotal upperPair (pairEquation.res (valueC toUpper m)) =
      pairEquation.res (valueC toUpper (cochainTotal tensorPair m)) :=
  Subtype.ext (funext fun T => funext fun z => by
    rw [cochainTotal_of_strict upperPair_diff_ne, ← Equation.res_ceC, Equation.coe_res,
      Equation.coe_res, Equation.coe_res, toUpper_total, toUpper_diff_toFun, coe_valueC])

/-- The push-forward of `[-y₂, x̃₂]` is `[x̃₁, y₁] ⊗ [-y₂, x̃₂]`. -/
theorem nonempty_iso_koszul (hF : potential 2 ∈ (configurationSpace 2 2).ring)
    (hF' : ∀ (h : EquivGroup (GL (Fin 2) ℂ) 2 2) z,
      potential 2 (h • z) = (h.2.2.2 : ℂ) ^ 2 * potential 2 z) :
    Nonempty (tensorPair ≅ pairEquation.koszul upperPair hF hF') := by
  obtain ⟨f, hf⟩ := pairEquation.exists_toKoszul (M := upperPair) (N := tensorPair) (hF := hF)
    (hF' := hF') (g := valueC toUpper) (isFormMap_valueC toUpper_rep toUpper_sign) fun m => by
      rw [Equation.res_liftTotal, cochainTotal_res_toUpper]
  have h₀ : ∀ a, valueC toUpper (valueC fromLine a) = (0 : (configurationSpace 2 2).cochains _) :=
    fun a => Subtype.ext (funext fun T => funext fun z => toUpper_fromLine _)
  have h₁ : ∀ a : (configurationSpace 2 2).cochains _, valueC toUpper (valueC fromUpper a) = a :=
    fun a => Subtype.ext (funext fun T => funext fun z => toUpper_fromUpper _)
  have h₂ : ∀ m : (configurationSpace 2 2).cochains _,
      valueC fromUpper (valueC toUpper m) + valueC fromLine (valueC toLine m) = m := fun m =>
    Subtype.ext (funext fun T => funext fun z => fromUpper_add_fromLine _)
  have h : ∀ a, cochainMap f (valueC fromLine a) = valueC (pairEquation.koszulInr _ _ _) a := by
    refine fun a => pairEquation.koszul_ext (by rw [hf, h₀, Equation.koszulFst_inr]) ?_
    have e := congrArg (valueC (pairEquation.koszulFst _ _ _))
      (cochainMap_cochainTotal f (valueC fromLine a))
    rw [hf, Equation.koszulFst_total, hf, h₀, map_zero, zero_add] at e
    have e' : valueC toUpper (cochainTotal tensorPair (valueC fromLine a)) =
        mulC pairEquation.fn (signC upperPair.sign a) :=
      Subtype.ext (funext fun T => funext fun z => by
        rw [toUpper_total, h₀, map_zero, coe_valueC, toUpper_diff_fromLine]
        exact (zero_add _).trans (smul_comm _ _ _))
    have e'' := congrArg (signC upperPair.sign) (pairEquation.mulC_fn_injective (e'.symm.trans e))
    rw [Equation.signC_signC upperPair.sign_sign, Equation.signC_signC upperPair.sign_sign] at e''
    exact e''.symm.trans (pairEquation.koszulSnd_inr a).symm
  have : IsIso f := by
    refine isIso_of_bijective_cochainMap f ⟨(injective_iff_map_eq_zero _).2 fun m hm => ?_,
      fun k => ?_⟩
    · have e := h₂ m
      rw [← hf, hm, map_zero, map_zero, zero_add] at e
      have e' := congrArg (valueC (pairEquation.koszulSnd _ _ _))
        ((h (valueC toLine m)).symm.trans ((congrArg _ e).trans hm))
      rw [Equation.koszulSnd_inr, map_zero] at e'
      rw [← e, e', map_zero]
    · let m := valueC fromUpper (valueC (pairEquation.koszulFst _ _ _) k)
      refine ⟨m + valueC fromLine (valueC (pairEquation.koszulSnd _ _ _) (k - cochainMap f m)),
        pairEquation.koszul_ext ?_ ?_⟩
      · rw [map_add, map_add, hf, h, h₁, Equation.koszulFst_inr, add_zero]
      · rw [map_add, map_add, h, Equation.koszulSnd_inr, map_sub, add_sub_cancel]
  exact ⟨asIso f⟩

/-- The right adjoint of the restriction to the upper space takes the pullback of `[-y₂, x̃₂]` to
`[x̃₁, y₁] ⊗ [-y₂, x̃₂]`. -/
theorem nonempty_rightAdjoint_iso
    {R : LargeHomotopyCategory (upperSpace 2)
        (fun z => potential 2 ((upperInclusion 2).toFun z)) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace 2 2) (potential 2) (split := false)}
    (adj : (upperInclusion 2).pullbackHomotopy ⊣ R) :
    Nonempty (R.obj ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
        (upperPullbackObj reducedPair)) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj tensorPair) := by
  obtain ⟨e⟩ := pairEquation.nonempty_rightAdjoint_iso upperPair (potential_mem 2) potential_smul
    adj
  obtain ⟨e'⟩ := nonempty_iso_koszul (potential_mem 2) potential_smul
  exact ⟨e ≪≫ ((CategoryTheory.Quotient.functor _).mapIso e').symm⟩

end KnorrerPair

end FurtherTheory
