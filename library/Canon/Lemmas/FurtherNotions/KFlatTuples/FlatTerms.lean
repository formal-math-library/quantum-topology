import Canon.Lemmas.Algebra.Homology.BoundedTotal
import Canon.Lemmas.Algebra.Homology.KFlatTotal
import Canon.Lemmas.Algebra.Homology.KFlatTensor
import Canon.Lemmas.Algebra.Homology.MapBifunctorSingle
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Complexes of flat modules

A complex of flat modules is K-flat if it vanishes in large degrees, and tensoring with any complex
of flat modules preserves the acyclic complexes that vanish in small degrees.  A module in one
degree is K-flat exactly if it is flat.

## Main results

* `FurtherNotions.KFlatTuples.isKFlat_of_flat`: complexes of flat modules bounded above.
* `FurtherNotions.KFlatTuples.acyclic_tensorObj_of_flat`: acyclic complexes bounded below.
* `FurtherNotions.KFlatTuples.isKFlat_single_iff`: one module.
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace FurtherNotions.KFlatTuples

variable {R : Type u} [CommRing R]

/-- A complex of flat modules that vanishes in large degrees is K-flat: its tensor product with an
acyclic complex is the total complex of a bicomplex with acyclic columns. -/
theorem isKFlat_of_flat (K : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    (hb : ∀ n, b < n → IsZero (K.X n)) (hK : ∀ n, Module.Flat R (K.X n)) : K.IsKFlat := by
  intro L _ hL
  have h (p : ℤ) :
      (((tensorLeft (K.X p)).mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic := by
    intro q
    have := hK p
    have := Functor.preservesHomology_of_map_exact (tensorLeft (K.X p))
      (Module.Flat.lTensor_shortComplex_exact (K.X p))
    exact (exactAt_iff _ q).2 (((exactAt_iff _ q).1 (hL q)).map (tensorLeft (K.X p)))
  refine HomologicalComplex₂.acyclic_total_of_bounded b (fun p hp => ?_) h
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun q => ?_)
  exact ((tensorRight (L.X q)).map_isZero (hb p hp)).eq_of_src _ _

/-- The terms of degree above `b`. -/
def aboveTerms (K : CochainComplex (ModuleCat.{u} R) ℤ) (b n : ℤ) : Submodule R (K.X n) :=
  if n ≤ b then ⊥ else ⊤

/-- The quotient of a complex by its terms of degree above `b`. -/
def cutAbove (K : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X n := ModuleCat.of R (K.X n ⧸ aboveTerms K b n)
  d i j := ModuleCat.ofHom (Submodule.mapQ _ _ (K.d i j).hom (by
    intro x hx
    by_cases hi : i ≤ b
    · rw [aboveTerms, if_pos hi, Submodule.mem_bot] at hx
      rw [hx]
      exact Submodule.zero_mem _
    · by_cases hj : j ≤ b
      · rw [K.shape i j (by simp; omega)]
        exact Submodule.zero_mem _
      · rw [Submodule.mem_comap, aboveTerms, if_neg hj]
        trivial))
  shape i j h := by
    ext x
    simp [K.shape i j h]
  d_comp_d' i j k _ _ := by
    ext x
    exact congrArg (aboveTerms K b k).mkQ (congr($(K.d_comp_d i j k) x))

/-- The projection to the quotient by the terms of degree above `b`. -/
def toCutAbove (K : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) : K ⟶ cutAbove K b where
  f n := ModuleCat.ofHom (aboveTerms K b n).mkQ
  comm' i j _ := by
    ext x
    rfl

/-- Up to degree `b` the projection is bijective. -/
theorem isIso_toCutAbove (K : CochainComplex (ModuleCat.{u} R) ℤ) {b n : ℤ} (h : n ≤ b) :
    IsIso ((toCutAbove K b).f n) := by
  have h' : aboveTerms K b n = ⊥ := if_pos h
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, Submodule.mkQ_surjective _⟩
  exact LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans h')

/-- Above degree `b` the quotient vanishes. -/
theorem isZero_cutAbove (K : CochainComplex (ModuleCat.{u} R) ℤ) {b n : ℤ} (h : b < n) :
    IsZero ((cutAbove K b).X n) := by
  have h' : aboveTerms K b n = ⊤ := if_neg (not_le.2 h)
  have : Subsingleton (K.X n ⧸ aboveTerms K b n) := Submodule.Quotient.subsingleton_iff.2 h'
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (K.X n ⧸ aboveTerms K b n))

/-- A map that is invertible on the factors of total degree `m` is so on the tensor product. -/
theorem isIso_leftMap_f {K K' : CochainComplex (ModuleCat.{u} R) ℤ}
    (L : CochainComplex (ModuleCat.{u} R) ℤ) (φ : K ⟶ K') {m : ℤ}
    (h : ∀ p q, p + q = m → IsIso (φ.f p ▷ L.X q)) :
    IsIso ((mapBifunctorMap φ (𝟙 L) (curriedTensor (ModuleCat.{u} R))
      (ComplexShape.up ℤ)).f m) := by
  refine ⟨mapBifunctorDesc fun p q hpq => have := h p q hpq; inv (φ.f p ▷ L.X q) ≫
    ιMapBifunctor K L (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) p q m hpq,
    mapBifunctor.hom_ext fun p q hpq => ?_, mapBifunctor.hom_ext fun p q hpq => ?_⟩
  · have := h p q hpq
    simp
  · have := h p q hpq
    simp

/-- Tensoring with a complex of flat modules preserves acyclic complexes that vanish in small
degrees. -/
theorem acyclic_tensorObj_of_flat (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : ∀ n, Module.Flat R (K.X n)) (a : ℤ) (ha : ∀ n, n < a → IsZero (L.X n))
    (hL : L.Acyclic) : (HomologicalComplex.tensorObj K L).Acyclic := by
  intro n
  let b := n + 1 - a
  have hflat (m : ℤ) : Module.Flat R ((cutAbove K b).X m) := by
    by_cases hm : m ≤ b
    · have := isIso_toCutAbove K hm
      exact .of_linearEquiv (asIso ((toCutAbove K b).f m)).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero (isZero_cutAbove K (not_le.1 hm))
      infer_instance
  have h := isKFlat_of_flat _ b (fun m hm => isZero_cutAbove K hm) hflat L hL n
  let φ := mapBifunctorMap (toCutAbove K b) (𝟙 L) (curriedTensor (ModuleCat.{u} R))
    (ComplexShape.up ℤ)
  have hiso (m : ℤ) (hm : m ≤ n + 1) : IsIso (φ.f m) := by
    refine isIso_leftMap_f L _ fun p q hpq => ?_
    by_cases hp : p ≤ b
    · have := isIso_toCutAbove K hp
      infer_instance
    · have hq := ha q (by omega)
      exact ⟨0, ((tensorLeft (K.X p)).map_isZero hq).eq_of_src _ _,
        ((tensorLeft ((cutAbove K b).X p)).map_isZero hq).eq_of_src _ _⟩
  have h₁ := hiso (n - 1) (by omega)
  have h₂ := hiso n (by omega)
  have h₃ := hiso (n + 1) le_rfl
  rw [exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)] at h ⊢
  exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (@asIso _ _ _ _ (φ.f (n - 1)) h₁)
    (@asIso _ _ _ _ (φ.f n) h₂) (@asIso _ _ _ _ (φ.f (n + 1)) h₃) (φ.comm _ _) (φ.comm _ _))).2 h

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring with a module that is K-flat in degree zero preserves quasi-isomorphisms. -/
theorem quasiIso_tensor_of_isKFlat_single {M : ModuleCat.{u} R}
    (h : CochainComplex.IsKFlat ((single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj M))
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L) [QuasiIso g] :
    QuasiIso ((((curriedTensor (ModuleCat.{u} R)).flip.obj M).mapHomologicalComplex
      (ComplexShape.up ℤ)).map g) := by
  let F := curriedTensor (ModuleCat.{u} R)
  have i₁ := isIso_mapBifunctorSingleRight F M K
  have i₂ := isIso_mapBifunctorSingleRight F M L
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (@asIso _ _ _ _ _ i₁)
    (@asIso _ _ _ _ _ i₂) (mapBifunctorSingleRight_naturality F M g).symm)).2 (h.quasiIso_tensor g)

/-- An additive functor whose extension to complexes preserves quasi-isomorphisms preserves
injections. -/
theorem mono_map_of_quasiIso (T : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [T.Additive]
    (hT : ∀ {K L : CochainComplex (ModuleCat.{u} R) ℤ} (g : K ⟶ L) [QuasiIso g],
      QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map g))
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) : Mono (T.map S.f) := by
  let F := single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0
  let φ : F.obj S.X₁ ⟶ F.obj S.X₂ := F.map S.f
  let C := CochainComplex.mappingCone φ
  let q : C ⟶ F.obj S.X₃ := CochainComplex.mappingCone.descShortComplex (S.map F)
  have : QuasiIso q := CochainComplex.mappingCone.quasiIso_descShortComplex (hS.map_of_exact F)
  have h₁ := hT q
  have h₂ : ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj C).ExactAt (-1) :=
    (exactAt_iff_of_quasiIsoAt ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map q) _).2
      (ShortComplex.exact_of_isZero_X₂ _ (T.map_isZero
        (isZero_single_obj_X _ _ _ _ (by decide))))
  have h₃ : Mono (T.map (C.d (-1) 0)) := by
    rw [exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp)] at h₂
    refine h₂.mono_g ((T.map_isZero ?_).eq_of_src _ _)
    exact IsZero.of_iso ((biprod_isZero_iff _ _).2 ⟨isZero_single_obj_X _ _ _ _ (by decide),
      isZero_single_obj_X _ _ _ _ (by decide)⟩) (homotopyCofiber.XIsoBiprod φ (-2) (-1) (by simp))
  refine Preadditive.mono_of_cancel_zero _ fun x hx => ?_
  let s := singleObjXSelf (ComplexShape.up ℤ) 0 S.X₁
  let i := (CochainComplex.mappingCone.inl φ).v 0 (-1) (by decide)
  let p := (CochainComplex.mappingCone.fst φ).1.v (-1) 0 (by decide)
  have hi : i ≫ C.d (-1) 0 = φ.f 0 ≫ (CochainComplex.mappingCone.inr φ).f 0 := by
    refine (CochainComplex.mappingCone.inl_v_d φ 0 (-1) 1 (by decide) (by decide)).trans ?_
    rw [show (F.obj S.X₁).d 0 1 = 0 from single_obj_d _ _ _ _ _, zero_comp, sub_zero]
  have hs : s.inv ≫ φ.f 0 = S.f ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).inv := by
    rw [Iso.inv_comp_eq]
    exact single_map_f_self _ _ _
  have hx' : x ≫ T.map (s.inv ≫ i) = 0 := by
    rw [← cancel_mono (T.map (C.d (-1) 0)), Category.assoc, ← T.map_comp, Category.assoc, hi,
      reassoc_of% hs, T.map_comp, reassoc_of% hx, zero_comp, zero_comp]
  have hp : (s.inv ≫ i) ≫ p ≫ s.hom = 𝟙 _ := by
    rw [Category.assoc, CochainComplex.mappingCone.inl_v_fst_v_assoc, Iso.inv_hom_id]
  have := congrArg (· ≫ T.map (p ≫ s.hom)) hx'
  rwa [Category.assoc, ← T.map_comp, hp, T.map_id, Category.comp_id, zero_comp] at this

/-- A module in one degree is K-flat exactly if it is flat. -/
theorem isKFlat_single_iff (M : ModuleCat.{u} R) (m : ℤ) :
    CochainComplex.IsKFlat ((single (ModuleCat.{u} R) (ComplexShape.up ℤ) m).obj M) ↔
      Module.Flat R M := by
  refine ⟨fun h => ?_, fun h => isKFlat_of_flat _ m
    (fun n hn => isZero_single_obj_X _ _ _ _ hn.ne') fun n => ?_⟩
  · have h₀ : CochainComplex.IsKFlat ((single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj M) :=
      (h.shift m).of_iso (((CochainComplex.singleFunctors (ModuleCat.{u} R)).shiftIso m 0 m
        (add_zero m)).app M)
    rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ f hf
    let S : ShortComplex (ModuleCat.{u} R) := .mk (ModuleCat.ofHom f)
      (ModuleCat.ofHom (LinearMap.range f).mkQ) (by ext x; simp)
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (fun x => (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl) hf (Submodule.mkQ_surjective _)
    exact (ModuleCat.mono_iff_injective _).1 (mono_map_of_quasiIso
      ((curriedTensor (ModuleCat.{u} R)).flip.obj M)
      (fun g _ => quasiIso_tensor_of_isKFlat_single h₀ g) hS)
  · by_cases hn : n = m
    · subst hn
      exact .of_linearEquiv (singleObjXSelf (ComplexShape.up ℤ) n M).toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero
        (isZero_single_obj_X (ComplexShape.up ℤ) m M n hn)
      infer_instance

end FurtherNotions.KFlatTuples

end
