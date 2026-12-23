/-
The step of a natural map of exact functors of complexes.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.ShiftClass
import Canon.Lemmas.FloerLinks.Homology.SplitTower
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# The step of a natural map of exact functors

A natural map `η : G₀ ⟶ L` of exact functors of complexes gives the natural short exact sequence
`0 → L K⟦-1⟧ → cone(η K)⟦-1⟧ → G₀ K → 0`.  Its connecting map is the value of `η`, and its middle
term, shifted by one, is a cone of that value.

## Main definitions

* `FloerLinks.FunctorStep.ofNatTrans`

## Main results

* `FloerLinks.shortExact_map_middle`
* `FloerLinks.FunctorStep.triangleOfSESδ_ofNatTrans`,
  `FloerLinks.FunctorStep.exists_distTriang_ofNatTrans`
-/

universe w v v' u u'

open CategoryTheory Category Limits DerivedCategory Pretriangulated

noncomputable section

namespace FloerLinks

variable {C : Type u} [Category.{v} C] [Abelian C] {C' : Type u'} [Category.{v'} C'] [Abelian C']

/-- The middle of a natural short exact sequence of functors with exact ends is exact. -/
theorem shortExact_map_middle {G₁ GX G₀ : C ⥤ C'} [GX.PreservesZeroMorphisms]
    [G₁.PreservesZeroMorphisms] [G₀.PreservesZeroMorphisms] (a : G₁ ⟶ GX) (b : GX ⟶ G₀)
    (zero : ∀ K, a.app K ≫ b.app K = 0)
    (hseq : ∀ K, (ShortComplex.mk (a.app K) (b.app K) (zero K)).ShortExact)
    (S : ShortComplex C) (h₁ : (S.map G₁).ShortExact) (h₀ : (S.map G₀).ShortExact) :
    (S.map GX).ShortExact := by
  have mono₁ : Mono (G₁.map S.f) := h₁.mono_f
  have mono₀ : Mono (G₀.map S.f) := h₀.mono_f
  have epi₁ : Epi (G₁.map S.g) := h₁.epi_g
  have epi₀ : Epi (G₀.map S.g) := h₀.epi_g
  have monoa : ∀ K, Mono (a.app K) := fun K => (hseq K).mono_f
  have epib : ∀ K, Epi (b.app K) := fun K => (hseq K).epi_g
  have hm : Mono (GX.map S.f) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} z hz => ?_
    have h : z ≫ b.app S.X₁ = 0 := by
      rw [← cancel_mono (G₀.map S.f), assoc, zero_comp, ← b.naturality, ← assoc]
      exact (congrArg (· ≫ b.app S.X₂) hz).trans zero_comp
    obtain ⟨z', hz'⟩ := (hseq S.X₁).exact.lift' z h
    have : z' = 0 := by
      rw [← cancel_mono (G₁.map S.f), ← cancel_mono (a.app S.X₂), assoc, a.naturality, ← assoc,
        zero_comp, zero_comp]
      exact (congrArg (· ≫ GX.map S.f) hz').trans hz
    exact hz'.symm.trans ((congrArg (· ≫ a.app S.X₁) this).trans zero_comp)
  have he : Epi (GX.map S.g) := by
    refine Preadditive.epi_of_cancel_zero _ fun {Z} z hz => ?_
    have h : a.app S.X₃ ≫ z = 0 := by
      rw [← cancel_epi (G₁.map S.g), comp_zero, a.naturality_assoc]
      exact (congrArg (a.app S.X₂ ≫ ·) hz).trans comp_zero
    obtain ⟨z', hz'⟩ : ∃ z', b.app S.X₃ ≫ z' = z :=
      ⟨(hseq S.X₃).exact.desc z h, (hseq S.X₃).exact.g_desc z h⟩
    have : z' = 0 := by
      rw [← cancel_epi (G₀.map S.g), ← cancel_epi (b.app S.X₂), ← b.naturality_assoc, comp_zero,
        comp_zero]
      exact (congrArg (GX.map S.g ≫ ·) hz').trans hz
    exact hz'.symm.trans ((congrArg (b.app S.X₃ ≫ ·) this).trans comp_zero)
  suffices h : ∀ (A : C') (x : A ⟶ GX.obj S.X₂), x ≫ GX.map S.g = 0 →
      ∃ (A' : C') (π : A' ⟶ A) (_ : Epi π) (x₁ : A' ⟶ GX.obj S.X₁), π ≫ x = x₁ ≫ GX.map S.f from
    ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_exact_up_to_refinements _).2 h) hm he
  intro A x hx
  have hxb : (x ≫ b.app S.X₂) ≫ G₀.map S.g = 0 := by
    rw [assoc, ← b.naturality, ← assoc]
    exact (congrArg (· ≫ b.app S.X₃) hx).trans zero_comp
  obtain ⟨A₁, π₁, hπ₁, (y₀ : A₁ ⟶ G₀.obj S.X₁), (hy₀ : _ = y₀ ≫ G₀.map S.f)⟩ :=
    h₀.exact.exact_up_to_refinements _ hxb
  obtain ⟨A₂, π₂, hπ₂, y, hy⟩ := surjective_up_to_refinements_of_epi (b.app S.X₁) y₀
  have hd : (π₂ ≫ π₁ ≫ x - y ≫ GX.map S.f) ≫ b.app S.X₂ = 0 := by
    rw [Preadditive.sub_comp, assoc, assoc, assoc, b.naturality, ← reassoc_of% hy, sub_eq_zero]
    exact congrArg (π₂ ≫ ·) hy₀
  obtain ⟨(z : A₂ ⟶ G₁.obj S.X₂), (hz : z ≫ a.app S.X₂ = _)⟩ := (hseq S.X₂).exact.lift' _ hd
  have hzg : z ≫ G₁.map S.g = 0 := by
    have : Mono (a.app S.X₃) := monoa _
    rw [← cancel_mono (a.app S.X₃), assoc, a.naturality, ← assoc, zero_comp,
      show z ≫ a.app S.X₂ = _ from hz, Preadditive.sub_comp, assoc, assoc, assoc, ← GX.map_comp,
      S.zero, GX.map_zero, comp_zero, sub_zero,
      show x ≫ GX.map S.g = 0 from hx, comp_zero, comp_zero]
  obtain ⟨A₃, π₃, hπ₃, (u : A₃ ⟶ G₁.obj S.X₁), (hu : _ = u ≫ G₁.map S.f)⟩ :=
    h₁.exact.exact_up_to_refinements _ hzg
  have := hπ₁
  have := hπ₂
  have := hπ₃
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, π₃ ≫ y + u ≫ a.app S.X₁, ?_⟩
  show (π₃ ≫ π₂ ≫ π₁) ≫ x = (π₃ ≫ y + u ≫ a.app S.X₁) ≫ GX.map S.f
  rw [Preadditive.add_comp, assoc u, ← a.naturality, ← assoc u,
    show u ≫ G₁.map S.f = π₃ ≫ z from hu.symm, assoc π₃ z,
    show z ≫ a.app S.X₂ = _ from hz, Preadditive.comp_sub]
  simp

/-- The two signs in the connecting map of a sequence shifted back cancel. -/
theorem negOnePow_smul_comp_map_neg {D E : Type*} [Category* D] [Preadditive D] [Category* E]
    [Preadditive E] (F : D ⥤ E) [F.Additive] {X Y : D} {W Z : E} (a : W ⟶ F.obj X) (b : X ⟶ Y)
    (c : F.obj Y ⟶ Z) :
    (-1 : ℤ).negOnePow • (a ≫ F.map (-b) ≫ c) = a ≫ F.map b ≫ c := by
  simp [Units.smul_def]

/-- The connecting map of the sequence of a cone after its target is the map, shifted, with its
sign changed. -/
theorem triangleOfSESδ_triangleRotate [HasDerivedCategory.{w} C] {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) (h : (CochainComplex.mappingCone.triangleRotateShortComplex φ).ShortExact) :
    triangleOfSESδ h =
      -(Q.map (φ⟦(1 : ℤ)⟧' ) ≫ (Q.commShiftIso (1 : ℤ)).hom.app L) := by
  have := CochainComplex.mappingCone.quasiIso_descShortComplex h
  let e := CochainComplex.mappingCone.rotateHomotopyEquiv φ
  have hid : e.hom ≫ CochainComplex.mappingCone.descShortComplex (CochainComplex.mappingCone.triangleRotateShortComplex φ) =
      𝟙 _ := by
    show e.hom ≫ CochainComplex.mappingCone.desc (CochainComplex.mappingCone.inr φ) 0 (CochainComplex.mappingCone.triangle φ).mor₃ _ = 𝟙 _
    ext n
    simp only [e, CochainComplex.mappingCone.rotateHomotopyEquiv, HomologicalComplex.comp_f]
    erw [CochainComplex.mappingCone.lift_desc_f _ _ _ _ _ _ _ _ _ rfl]
    simp only [CochainComplex.shiftFunctor_obj_X', Int.reduceNeg,
      CochainComplex.HomComplex.Cocycle.coe_neg, CochainComplex.HomComplex.Cocycle.leftShift_coe,
      CochainComplex.HomComplex.Cocycle.ofHom_coe, CochainComplex.HomComplex.Cochain.neg_v,
      CochainComplex.HomComplex.Cochain.zero_v,
      (CochainComplex.mappingCone.inl φ).leftShift_v 1 0 _ _ n _ (n + 1)
        (by simp only [add_neg_cancel_right]),
      mul_zero, sub_self, Int.zero_ediv, add_zero, Int.negOnePow_zero,
      CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, one_smul]
    erw [comp_zero, zero_add, Preadditive.neg_comp, assoc,
      CochainComplex.mappingCone.inl_v_triangle_mor₃_f]
    exact (congrArg Neg.neg (id_comp _)).trans (neg_neg _)
  have h' := congrArg (Q.map e.hom ≫ ·) (descShortComplex_triangleOfSESδ h)
  refine Eq.trans ?_ (h'.trans ?_)
  · exact ((Q.map_comp_assoc _ _ _).symm.trans ((congrArg (fun t => Q.map t ≫ _) hid).trans
      ((congrArg (· ≫ _) (Q.map_id _)).trans (id_comp _)))).symm
  · exact (Q.map_comp_assoc _ _ _).symm.trans
      ((congrArg (fun t => Q.map t ≫ _) (CochainComplex.mappingCone.rotateHomotopyEquiv_comm₃ φ)).trans
        ((congrArg (· ≫ _) (Q.map_neg)).trans (Preadditive.neg_comp _ _)))

namespace FunctorStep

section Cone

variable {G₀ L : CochainComplex C ℤ ⥤ CochainComplex C' ℤ} (η : G₀ ⟶ L)

/-- The cones of the values of a natural map. -/
def coneFunctor : CochainComplex C ℤ ⥤ CochainComplex C' ℤ where
  obj K := CochainComplex.mappingCone (η.app K)
  map f := CochainComplex.mappingCone.map _ _ (G₀.map f) (L.map f) (η.naturality f).symm
  map_id K := by simp [CochainComplex.mappingCone.map_id]
  map_comp f g := by
    rw [← CochainComplex.mappingCone.map_comp]
    congr 1 <;> simp

instance [G₀.Additive] [L.Additive] : (coneFunctor η).Additive where
  map_add {K K' f g} := by
    show CochainComplex.mappingCone.map (η.app K) (η.app K') (G₀.map (f + g)) (L.map (f + g))
        (η.naturality (f + g)).symm =
      CochainComplex.mappingCone.map (η.app K) (η.app K') (G₀.map f) (L.map f) (η.naturality f).symm +
        CochainComplex.mappingCone.map (η.app K) (η.app K') (G₀.map g) (L.map g)
          (η.naturality g).symm
    ext n
    simp [CochainComplex.mappingCone.map,
      CochainComplex.mappingCone.ext_from_iff _ (n + 1) n rfl, Functor.map_add]

/-- The target into the cone. -/
def coneIncl : L ⟶ coneFunctor η where
  app K := CochainComplex.mappingCone.inr (η.app K)
  naturality K K' f := (CochainComplex.mappingCone.triangleMap (η.app K) (η.app K') (G₀.map f) (L.map f)
    (η.naturality f).symm).comm₂.symm

/-- The cone onto the source shifted by one. -/
def coneProj : coneFunctor η ⟶ G₀ ⋙ shiftFunctor (CochainComplex C' ℤ) (1 : ℤ) where
  app K := (CochainComplex.mappingCone.triangle (η.app K)).mor₃
  naturality K K' f := (CochainComplex.mappingCone.triangleMap (η.app K) (η.app K') (G₀.map f) (L.map f)
    (η.naturality f).symm).comm₃.symm

theorem shortExact_cone (K : CochainComplex C ℤ) :
    (CochainComplex.mappingCone.triangleRotateShortComplex (η.app K)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting (η.app K) n).shortExact

end Cone

variable {G₀ L : CochainComplex C ℤ ⥤ CochainComplex C' ℤ} (η : G₀ ⟶ L)

/-- The projection of the middle onto the source. -/
def sourceProj : coneFunctor η ⋙ shiftFunctor (CochainComplex C' ℤ) (-1 : ℤ) ⟶ G₀ :=
  Functor.whiskerRight (coneProj η) _ ≫
    Functor.whiskerLeft G₀ (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).hom

theorem shortExact_shift (n : ℤ) {S : ShortComplex (CochainComplex C' ℤ)} (hS : S.ShortExact) :
    (S.map (shiftFunctor (CochainComplex C' ℤ) n)).ShortExact :=
  hS.map_of_exact _

theorem sourceProj_zero (K : CochainComplex C ℤ) :
    ((coneIncl η).app K)⟦(-1 : ℤ)⟧' ≫ (sourceProj η).app K = 0 := by
  show _ ≫ ((coneProj η).app K)⟦(-1 : ℤ)⟧' ≫ _ = 0
  rw [← Functor.map_comp_assoc]
  refine (congrArg (fun t => t⟦(-1 : ℤ)⟧' ≫ _)
    (CochainComplex.mappingCone.triangleRotateShortComplex (η.app K)).zero).trans ?_
  rw [Functor.map_zero]
  exact zero_comp

/-- The sequence of a value is the shifted sequence of its cone, the source renamed. -/
def sourceSeqIso (K : CochainComplex C ℤ) :
    (CochainComplex.mappingCone.triangleRotateShortComplex (η.app K)).map
        (shiftFunctor (CochainComplex C' ℤ) (-1 : ℤ)) ≅
      ShortComplex.mk (((coneIncl η).app K)⟦(-1 : ℤ)⟧' ) ((sourceProj η).app K)
        (sourceProj_zero η K) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).app (G₀.obj K))
    ((id_comp _).trans (comp_id _).symm)
    (id_comp _)

theorem shortExact_source (K : CochainComplex C ℤ) :
    (ShortComplex.mk (((coneIncl η).app K)⟦(-1 : ℤ)⟧' ) ((sourceProj η).app K)
      (sourceProj_zero η K)).ShortExact :=
  ShortComplex.shortExact_of_iso (sourceSeqIso η K)
    (shortExact_shift (-1) (shortExact_cone η K))

variable [G₀.Additive] [L.Additive]
  (h₀ : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map G₀).ShortExact)
  (hL : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map L).ShortExact)

/-- **The step of a natural map.** -/
def ofNatTrans : FunctorStep C C' where
  G₁ := L ⋙ shiftFunctor _ (-1 : ℤ)
  GX := coneFunctor η ⋙ shiftFunctor _ (-1 : ℤ)
  G₀ := G₀
  additive₁ := inferInstance
  additiveX := inferInstance
  additive₀ := inferInstance
  exact₁ _ hS := shortExact_shift (-1) (hL _ hS)
  exactX S hS := shortExact_map_middle
    (Functor.whiskerRight (coneIncl η) (shiftFunctor _ (-1 : ℤ))) (sourceProj η)
    (sourceProj_zero η) (shortExact_source η) S (shortExact_shift (-1) (hL _ hS)) (h₀ _ hS)
  exact₀ := h₀
  a := Functor.whiskerRight (coneIncl η) _
  b := sourceProj η
  zero := sourceProj_zero η
  shortExact := shortExact_source η

variable [HasDerivedCategory.{w} C']

/-- **The connecting map of the step is the value of the natural map.** -/
theorem triangleOfSESδ_ofNatTrans (K : CochainComplex C ℤ) :
    triangleOfSESδ ((ofNatTrans η h₀ hL).shortExact K) =
      Q.map (η.app K) ≫
        (shiftFunctorCompIsoId (DerivedCategory C') (-1 : ℤ) 1 (by omega)).inv.app
            (Q.obj (L.obj K)) ≫
          ((Q.commShiftIso (-1 : ℤ)).inv.app (L.obj K))⟦(1 : ℤ)⟧' := by
  have hS := shortExact_cone η K
  have hS' := shortExact_shift (-1) hS
  have hn := triangleOfSESδ_naturality hS' (shortExact_source η K) (sourceSeqIso η K).hom
  let c := Q.mapIso ((shiftFunctorCompIsoId (CochainComplex C' ℤ) (1 : ℤ) (-1) (by omega)).app
    (G₀.obj K))
  have hn' : triangleOfSESδ hS' = c.hom ≫ triangleOfSESδ (shortExact_source η K) := by
    refine Eq.trans ?_ hn
    show _ = _ ≫ (Q.map (𝟙 _))⟦(1 : ℤ)⟧'
    rw [Q.map_id, CategoryTheory.Functor.map_id, comp_id]
  refine ((c.eq_inv_comp).2 hn'.symm).trans ?_
  have h₂ : triangleOfSESδ hS' =
      (Q.commShiftIso (-1 : ℤ)).hom.app ((G₀.obj K)⟦(1 : ℤ)⟧) ≫
        (Q.map ((η.app K)⟦(1 : ℤ)⟧' ) ≫ (Q.commShiftIso (1 : ℤ)).hom.app (L.obj K))⟦(-1 : ℤ)⟧' ≫
          (shiftFunctorComm (DerivedCategory C') (1 : ℤ) (-1)).hom.app (Q.obj (L.obj K)) ≫
            ((Q.commShiftIso (-1 : ℤ)).inv.app (L.obj K))⟦(1 : ℤ)⟧' := by
    refine (triangleOfSESδ_shift hS (-1) hS').trans ?_
    refine Eq.trans ?_ (negOnePow_smul_comp_map_neg (shiftFunctor (DerivedCategory C') (-1 : ℤ))
      _ _ _)
    rw [triangleOfSESδ_triangleRotate (η.app K) hS]
    rfl
  have hq := (Q.commShiftIso (1 : ℤ)).hom.naturality (η.app K)
  simp only [Functor.comp_map] at hq
  have hcinv : c.inv = Q.map ((shiftFunctorCompIsoId (CochainComplex C' ℤ) (1 : ℤ) (-1)
    (by omega)).inv.app (G₀.obj K)) := rfl
  have hc := (shiftFunctorCompIsoId (DerivedCategory C') (1 : ℤ) (-1) (by omega)).inv.naturality
    (Q.map (η.app K))
  simp only [Functor.comp_map, Functor.id_map] at hc
  have hkey : Q.map ((shiftFunctorCompIsoId (CochainComplex C' ℤ) (1 : ℤ) (-1)
        (by omega)).inv.app (G₀.obj K)) ≫ (Q.commShiftIso (-1 : ℤ)).hom.app ((G₀.obj K)⟦(1 : ℤ)⟧) ≫
      (Q.map ((η.app K)⟦(1 : ℤ)⟧' ) ≫ (Q.commShiftIso (1 : ℤ)).hom.app (L.obj K))⟦(-1 : ℤ)⟧' =
    Q.map (η.app K) ≫
      (shiftFunctorCompIsoId (DerivedCategory C') (1 : ℤ) (-1) (by omega)).inv.app
        (Q.obj (L.obj K)) := by
    rw [hq, Q.map_shiftFunctorCompIsoId_inv_app, hc]
    simp only [assoc, Functor.map_comp, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp_assoc (shiftFunctor (DerivedCategory C') (-1 : ℤ))
      ((Q.commShiftIso (1 : ℤ)).inv.app (G₀.obj K)), Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, id_comp]
  have hcomm : (shiftFunctorCompIsoId (DerivedCategory C') (1 : ℤ) (-1) (by omega)).inv.app
        (Q.obj (L.obj K)) ≫
      (shiftFunctorComm (DerivedCategory C') (1 : ℤ) (-1)).hom.app (Q.obj (L.obj K)) =
    (shiftFunctorCompIsoId (DerivedCategory C') (-1 : ℤ) 1 (by omega)).inv.app
      (Q.obj (L.obj K)) := by
    rw [shiftFunctorComm_eq (DerivedCategory C') (1 : ℤ) (-1) 0 (by omega)]
    simp [shiftFunctorCompIsoId]
  rw [h₂, hcinv]
  refine (congrArg (_ ≫ ·) (assoc _ _ _).symm).trans ((assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) hkey).trans ?_
  refine (assoc _ _ _).trans (congrArg (Q.map (η.app K) ≫ ·) ?_)
  exact (assoc _ _ _).symm.trans (congrArg (· ≫ _) hcomm)

/-- **The middle of the step, shifted by one, is a cone of the value of the natural map.** -/
theorem exists_distTriang_ofNatTrans (K : CochainComplex C ℤ) :
    ∃ (j : Q.obj (L.obj K) ⟶ (Q.obj ((ofNatTrans η h₀ hL).GX.obj K))⟦(1 : ℤ)⟧)
      (p : (Q.obj ((ofNatTrans η h₀ hL).GX.obj K))⟦(1 : ℤ)⟧ ⟶ (Q.obj (G₀.obj K))⟦(1 : ℤ)⟧),
      Triangle.mk (Q.map (η.app K)) j p ∈ distTriang _ := by
  let T := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (η.app K))
  let e : T.obj₃ ≅ (Q.obj ((CochainComplex.mappingCone (η.app K))⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ :=
    Q.mapIso ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by omega)).app _).symm ≪≫
      (Q.commShiftIso (1 : ℤ)).app _
  refine ⟨T.mor₂ ≫ e.hom, e.inv ≫ T.mor₃, isomorphic_distinguished T
    ((mem_distTriang_iff _).2 ⟨_, _, η.app K, ⟨Iso.refl _⟩⟩) _ ?_⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_
  · exact (comp_id _).trans (id_comp _).symm
  · exact ((assoc _ _ _).trans ((congrArg (T.mor₂ ≫ ·) e.hom_inv_id).trans
      (comp_id _))).trans (id_comp _).symm
  · show (e.inv ≫ T.mor₃) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = e.inv ≫ T.mor₃
    rw [CategoryTheory.Functor.map_id, comp_id]

end FunctorStep

end FloerLinks

end
