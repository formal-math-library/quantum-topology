/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.Banach.CurryZeroAtInfty
import Canon.Lemmas.KTheory.Banach.PeriodicityRestrict
import Canon.Lemmas.KTheory.Banach.SymbolTransfer
import Canon.Lemmas.KTheory.Sections.LineClass
import Canon.Lemmas.KTheory.Sections.MapsAlong

/-!
# The classes of a cell as classes of functions on its one-point compactification

The sections of a twisting with Hilbert space `ℂ` are the functions on the base that vanish at
infinity.  So over a base `Y` fixed by the group the suspended groups are subgroups of the
equivariant `K_0` of the functions on the one-point compactification of `Y × ℝ^j`, and a change
of group becomes the restriction of these classes.

## Main definitions

* `KTheory.CompactOperatorBundle.lineFunctions`: the functions of the sections.
* `KTheory.CompactOperatorBundle.cellValues`: the functions on the one-point compactification.
* `KTheory.CompactOperatorBundle.cellK`: the map of the groups.

## Main results

* `KTheory.CompactOperatorBundle.injective_cellK`: it is injective.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.cellK_pullK`: it commutes with changes of group.
-/

open Topology Filter
open scoped ZeroAtInfty OnePoint
open ZeroAtInftyContinuousMap (mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle

section Functions

variable {G X Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G X ℂ Q)

/-- The function of a section of a twisting with Hilbert space `ℂ`. -/
def lineFunctions : σ.Sections →ₙₐ[ℂ] C₀(X, ℂ) where
  toFun s :=
    { toFun := σ.lineValue s
      continuous_toFun := σ.continuous_lineValue s
      zero_at_infty' := by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        obtain ⟨K, hK, hout⟩ := s.isSection.2.2.2 ε hε
        refine mem_cocompact.2 ⟨K, hK, fun x hx => ?_⟩
        rw [Set.mem_ofPred_eq, dist_zero_right]
        refine lt_of_le_of_lt ?_ (hout (Function.surjInv σ.surjective_proj x)
          (by rwa [Function.surjInv_eq σ.surjective_proj]))
        exact ((s _).le_opNorm 1).trans_eq (by rw [norm_one, mul_one]) }
  map_smul' c s := by ext x; simp [lineValue]
  map_zero' := by ext x; simp [lineValue]
  map_add' s t := by ext x; simp [lineValue]
  map_mul' s t := by ext x; exact σ.lineValue_mul s t x

@[simp]
theorem lineFunctions_apply (s : σ.Sections) (x : X) : σ.lineFunctions s x = σ.lineValue s x := rfl

/-- The functions of the sections depend continuously on them. -/
theorem continuous_lineFunctions : Continuous σ.lineFunctions :=
  AddMonoidHomClass.continuous_of_bound σ.lineFunctions 1 fun s => by
    rw [one_mul]
    refine AlgAction.norm_zeroAtInfty_le (norm_nonneg s) fun x => ?_
    exact ((s _).le_opNorm 1).trans (by rw [norm_one, mul_one]; exact s.norm_apply_le _)

/-- The section of a function. -/
def scalarSection : C₀(X, ℂ) →ₙₐ[ℂ] σ.Sections where
  toFun f := Sections.mk (fun q => f (σ.proj q) • (1 : ℂ →L[ℂ] ℂ))
    ⟨((map_continuous f).comp σ.continuous_proj).smul continuous_const,
      fun q => (isCompactOperator_id (E := ℂ)).smul (f (σ.proj q)),
      fun q u => by
        simp only [σ.proj_act, mul_smul_comm, mul_one, smul_mul_assoc,
          Unitary.star_mul_self_of_mem u.2],
      fun ε hε => by
        obtain ⟨K, hK, h⟩ := AlgAction.exists_isCompact_norm_lt f hε
        refine ⟨K, hK, fun q hq => lt_of_le_of_lt ?_ (h _ hq)⟩
        exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)⟩
  map_smul' c f := Sections.ext fun q => by
    show (c • f) (σ.proj q) • (1 : ℂ →L[ℂ] ℂ) = c • (f (σ.proj q) • (1 : ℂ →L[ℂ] ℂ))
    exact ContinuousLinearMap.ext_ring (by simp)
  map_zero' := Sections.ext fun q => by
    show (0 : C₀(X, ℂ)) (σ.proj q) • (1 : ℂ →L[ℂ] ℂ) = 0
    exact ContinuousLinearMap.ext_ring (by simp)
  map_add' f g := Sections.ext fun q => by
    show (f + g) (σ.proj q) • (1 : ℂ →L[ℂ] ℂ) =
      f (σ.proj q) • (1 : ℂ →L[ℂ] ℂ) + g (σ.proj q) • (1 : ℂ →L[ℂ] ℂ)
    exact ContinuousLinearMap.ext_ring (by simp)
  map_mul' f g := Sections.ext fun q => by
    show (f * g) (σ.proj q) • (1 : ℂ →L[ℂ] ℂ) =
      (f (σ.proj q) • (1 : ℂ →L[ℂ] ℂ)) * (g (σ.proj q) • (1 : ℂ →L[ℂ] ℂ))
    exact ContinuousLinearMap.ext_ring (by simp [mul_apply_eq_comp])

/-- The section of a function depends continuously on it. -/
theorem continuous_scalarSection : Continuous σ.scalarSection :=
  AddMonoidHomClass.continuous_of_bound σ.scalarSection 1 fun f => by
    rw [one_mul]
    refine (Sections.norm_le (norm_nonneg f)).2 fun q => ?_
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (AlgAction.norm_zeroAtInfty_apply_le f _))

/-- The function of the section of a function. -/
theorem lineFunctions_scalarSection (f : C₀(X, ℂ)) : σ.lineFunctions (σ.scalarSection f) = f := by
  ext x
  show σ.lineValue (σ.scalarSection f) x = f x
  delta lineValue
  show (f (σ.proj (Function.surjInv σ.surjective_proj x)) • (1 : ℂ →L[ℂ] ℂ)) 1 = f x
  rw [Function.surjInv_eq σ.surjective_proj]
  simp

/-- A section with no function is zero. -/
theorem injective_lineFunctions : Function.Injective σ.lineFunctions :=
  (injective_iff_map_eq_zero _).2 fun s hs => Sections.ext fun q => by
    rw [Sections.zero_apply]
    refine ContinuousLinearMap.ext_ring ?_
    rw [← σ.lineValue_proj]
    exact DFunLike.congr_fun hs (σ.proj q)

end Functions

section Cell

variable (G : Type*) {Y Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G (WithTrivialAction G Y) ℂ Q)
  (S : SubMulAction G (WithTrivialAction G Y)) (hS : ∀ y, y ∈ S) (j : ℕ)

/-- The coordinates of `Y × ℝ^j`. -/
def cellHomeomorph :
    WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j)) ≃ₜ EuclideanSpace ℝ (Fin j) × S where
  toFun w := (w.out.2, ⟨WithTrivialAction.mk w.out.1, hS _⟩)
  invFun z := WithTrivialAction.mk (z.2.1.out, z.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.prodMk (continuous_fst.subtype_mk _)
  continuous_invFun := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst

/-- The function on `Y × ℝ^j` with a value at infinity of a suspended section. -/
def cellFunctions :
    C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections) →ₙₐ[ℂ]
      C(OnePoint (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))), ℂ) :=
  let F : C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections) →ₙₐ[ℂ]
      C₀(WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j)), ℂ) :=
    ((ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ)
      (cellHomeomorph G S hS j).toCocompactMap).comp AlgAction.uncurryZeroAtInfty).comp
        (mapValues _ (σ.restrict S).lineFunctions (σ.restrict S).continuous_lineFunctions)
  { toFun := fun φ => OnePoint.continuousMapMk (F φ).toContinuousMap 0 (by
      rw [coclosedCompact_eq_cocompact]
      exact zero_at_infty (F φ))
    map_smul' := fun c φ => ContinuousMap.ext fun z => by
      induction z using OnePoint.rec with
      | infty => exact (smul_zero c).symm
      | coe w => exact DFunLike.congr_fun (map_smul F c φ) w
    map_zero' := ContinuousMap.ext fun z => by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe w => exact DFunLike.congr_fun (map_zero F) w
    map_add' := fun φ ψ => ContinuousMap.ext fun z => by
      induction z using OnePoint.rec with
      | infty => exact (add_zero 0).symm
      | coe w => exact DFunLike.congr_fun (map_add F φ ψ) w
    map_mul' := fun φ ψ => ContinuousMap.ext fun z => by
      induction z using OnePoint.rec with
      | infty => exact (mul_zero 0).symm
      | coe w => exact DFunLike.congr_fun (map_mul F φ ψ) w }

/-- The function at infinity. -/
theorem cellFunctions_infty (φ : C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections)) :
    cellFunctions G σ S hS j φ ∞ = 0 := rfl

/-- The function at a finite point. -/
theorem cellFunctions_coe (φ : C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections))
    (w : WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) :
    cellFunctions G σ S hS j φ (w : OnePoint _) =
      (σ.restrict S).lineValue (φ w.out.2) ⟨WithTrivialAction.mk w.out.1, hS _⟩ := rfl

/-- The functions on the one-point compactification of `Y × ℝ^j` of the suspended sections with a
unit adjoined. -/
def cellValues :
    Unitization ℂ C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections) →ₐ[ℂ]
      C(OnePoint (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))), ℂ) :=
  Unitization.lift (cellFunctions G σ S hS j)

/-- The value at infinity is the scalar part. -/
theorem cellValues_infty
    (a : Unitization ℂ C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections)) :
    cellValues G σ S hS j a ∞ = a.fst := by
  simp [cellValues, Unitization.lift_apply, cellFunctions_infty]

/-- The value at a finite point. -/
theorem cellValues_coe
    (a : Unitization ℂ C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections))
    (w : WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) :
    cellValues G σ S hS j a (w : OnePoint _) =
      a.fst + (σ.restrict S).lineValue (a.snd w.out.2) ⟨WithTrivialAction.mk w.out.1, hS _⟩ := by
  simp [cellValues, Unitization.lift_apply, cellFunctions_coe]

/-- **The functions determine the suspended sections, and every function occurs.** -/
theorem bijective_cellValues : Function.Bijective (cellValues G σ S hS j) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun H => ?_⟩
  · have h0 : a.fst = 0 := by
      rw [← cellValues_infty G σ S hS j, ha]
      rfl
    refine Unitization.ext h0 (ZeroAtInftyContinuousMap.ext fun u => ?_)
    refine (σ.restrict S).injective_lineFunctions (ZeroAtInftyContinuousMap.ext fun x => ?_)
    have h := DFunLike.congr_fun ha
      ((WithTrivialAction.mk (x.1.out, u) : WithTrivialAction G _) : OnePoint _)
    rw [cellValues_coe, h0, zero_add] at h
    simp only [lineFunctions_apply, Unitization.snd_zero, ZeroAtInftyContinuousMap.zero_apply,
      map_zero]
    exact h
  · let H₀ : C₀(WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j)), ℂ) :=
      { toFun := fun w => H (w : OnePoint _) - H ∞
        continuous_toFun := ((map_continuous H).comp OnePoint.continuous_coe).sub continuous_const
        zero_at_infty' := by
          rw [← coclosedCompact_eq_cocompact]
          have h := (((map_continuous H).tendsto ∞).comp OnePoint.tendsto_coe_infty).sub_const
            (H ∞)
          simpa using h }
    refine ⟨Unitization.inl (H ∞) + Unitization.inr
      (mapValues _ (σ.restrict S).scalarSection (σ.restrict S).continuous_scalarSection
        (AlgAction.curryZeroAtInfty (ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ)
          (cellHomeomorph G S hS j).symm.toCocompactMap H₀))),
      ContinuousMap.ext fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => simp [cellValues_infty]
    | coe w =>
      rw [cellValues_coe, Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add,
        Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
        ← lineFunctions_apply]
      show H ∞ + (σ.restrict S).lineFunctions ((σ.restrict S).scalarSection _) _ = _
      rw [lineFunctions_scalarSection]
      show H ∞ + (H ((w : WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) : OnePoint _) -
        H ∞) = _
      ring

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The functions commute with the actions. -/
theorem cellValues_action (g : G)
    (a : Unitization ℂ C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections)) :
    cellValues G σ S hS j
        (((σ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).unitAction g a) =
      onePointAction _ (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g
        (cellValues G σ S hS j a) := by
  refine ContinuousMap.ext fun z => ?_
  induction z using OnePoint.rec with
  | infty =>
    show _ = cellValues G σ S hS j a ∞
    rw [cellValues_infty, cellValues_infty, AlgAction.unitAction_apply, AlgAction.fst_unitMap]
  | coe w =>
    have hsnd : (((σ.restrict S).sectionsAction.zeroAtInfty
        (EuclideanSpace ℝ (Fin j))).unitAction g a).snd w.out.2 =
          (σ.restrict S).sectionsTranslate g (a.snd w.out.2) := by
      rw [AlgAction.unitAction_apply, AlgAction.snd_unitMap]
      rfl
    have hr : onePointAction (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j)))
        (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g (cellValues G σ S hS j a)
          (w : OnePoint _) =
          cellValues G σ S hS j a (w : OnePoint _) := rfl
    have hfst : (((σ.restrict S).sectionsAction.zeroAtInfty
        (EuclideanSpace ℝ (Fin j))).unitAction g a).fst = a.fst := by
      rw [AlgAction.unitAction_apply, AlgAction.fst_unitMap]
    refine (cellValues_coe G σ S hS j _ w).trans (Eq.trans ?_
      (hr.trans (cellValues_coe G σ S hS j a w)).symm)
    refine congrArg₂ (· + ·) hfst ((congrArg (fun s => (σ.restrict S).lineValue s
      ⟨WithTrivialAction.mk w.out.1, hS _⟩) hsnd).trans ?_)
    obtain ⟨q, hq⟩ := (σ.restrict S).surjective_proj ⟨WithTrivialAction.mk w.out.1, hS _⟩
    rw [← hq, lineValue_proj, lineValue_proj, sectionsTranslate_apply,
      ← (σ.restrict S).lineValue_proj, ← (σ.restrict S).lineValue_proj, (σ.restrict S).proj_smul]
    congr 1

/-- **The classes on the one-point compactification of a class of the cell.** -/
def cellK :
    σ.PartK S j →+ equivariantK0 (onePointAction
      (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) (1 : G →* (ℂ →ₐ[ℂ] ℂ))
      fun _ => continuous_id) :=
  (equivariantK0.map (cellValues G σ S hS j) (cellValues_action G σ S hS j)).comp
    ((σ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0.subtype

/-- **The classes of the cell are determined by those on the one-point compactification.** -/
theorem injective_cellK : Function.Injective (cellK G σ S hS j) := by
  let e := AlgEquiv.ofBijective (cellValues G σ S hS j) (bijective_cellValues G σ S hS j)
  let e' : C(OnePoint (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))), ℂ) →ₐ[ℂ]
      Unitization ℂ C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections) := e.symm.toAlgHom
  have he : ∀ g F, e' (onePointAction _ (1 : G →* (ℂ →ₐ[ℂ] ℂ))
      (fun _ => continuous_id) g F) =
        ((σ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).unitAction g
          (e' F) := fun g F => e.injective <| by
    show e (e.symm _) = cellValues G σ S hS j _
    rw [e.apply_symm_apply, cellValues_action]
    exact congrArg _ (e.apply_symm_apply F).symm
  have hl : ∀ x, equivariantK0.map e' he
      (equivariantK0.map (cellValues G σ S hS j) (cellValues_action G σ S hS j) x) = x := fun x =>
    (k0_map_map_eq _ _ _ _ (AlgHom.id ℂ _) (fun _ _ => rfl)
      (fun a => e.symm_apply_apply a) x).trans (k0_map_id (fun _ _ => rfl) x)
  exact fun x y hxy => Subtype.ext <| (hl _).symm.trans
    ((congrArg (equivariantK0.map e' he) hxy).trans (hl _))

end Cell

section ChangeGroup

variable {G K Y Q Q' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q']
  [MulAction K Q'] {σ : CompactOperatorBundle G (WithTrivialAction G Y) ℂ Q}
  {σ' : CompactOperatorBundle K (WithTrivialAction K Y) ℂ Q'} {φ : K →* G} {F : Q' → Q}
  {S : SubMulAction G (WithTrivialAction G Y)} {S' : SubMulAction K (WithTrivialAction K Y)}

/-- The functions on the compactifications of one space with two groups. -/
def pullCompactification (G K W : Type*) [TopologicalSpace W] :
    C(OnePoint (WithTrivialAction G W), ℂ) →ₐ[ℂ] C(OnePoint (WithTrivialAction K W), ℂ) :=
  onePointPullback ⟨⟨fun w => WithTrivialAction.mk w.out, fun w => WithTrivialAction.mk w.out,
    fun _ => rfl, fun _ => rfl⟩, continuous_id, continuous_id⟩

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K] in
/-- The identity of the space commutes with the actions along every homomorphism. -/
theorem pullCompactification_action {W : Type*} [TopologicalSpace W] (φ : K →* G) (k : K)
    (a : C(OnePoint (WithTrivialAction G W), ℂ)) :
    pullCompactification G K W
        (onePointAction _ (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) (φ k) a) =
      onePointAction _ (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) k
        (pullCompactification G K W a) := by
  refine ContinuousMap.ext fun z => ?_
  induction z using OnePoint.rec <;> rfl

/-- **The classes on the compactification commute with changes of group.** -/
theorem IsBundleMapAlong.cellK_pullK
    (hb : IsBundleMapAlong φ σ' σ (fun y => WithTrivialAction.mk y.out) F) (hφ : Continuous φ)
    (hS : ∀ y, y ∈ S) (hS' : ∀ y, y ∈ S')
    (h : Set.MapsTo (fun y : WithTrivialAction K Y => (WithTrivialAction.mk y.out :
      WithTrivialAction G Y)) S' S)
    (hp : IsProperMap (h.restrict (fun y : WithTrivialAction K Y =>
      (WithTrivialAction.mk y.out : WithTrivialAction G Y)) S' S)) (j : ℕ) (x : σ.PartK S j) :
    cellK K σ' S' hS' j (hb.pullK hφ h hp j x) =
      restrictMap (pullCompactification_action φ) hφ (cellK G σ S hS j x) := by
  let α := (σ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))
  let i := mapValues (EuclideanSpace ℝ (Fin j)) ((hb.restrictParts h).pullback hp)
    ((hb.restrictParts h).continuous_pullback hp)
  have hi : (α.comap φ hφ).IsEquivariant
      ((σ'.restrict S').sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))) i :=
    ((hb.restrictParts h).isEquivariant_pullback hφ hp).mapValues _
  rw [hb.pullK_apply hφ h hp j x]
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.map (cellValues K σ' S' hS' j) (cellValues_action K σ' S' hS' j)).comp
      ((AlgAction.unitK0Map i hi).comp (α.unitK0Restrict φ hφ)))
    (ψ := (restrictMap (pullCompactification_action φ) hφ).comp
      (equivariantK0.map (cellValues G σ S hS j) (cellValues_action G σ S hS j))) fun P => ?_) x.1
  simp only [AddMonoidHom.comp_apply, AlgAction.unitK0Restrict, equivariantK0.map,
    equivariantK0.lift_of, AlgAction.unitK0Map_of, restrictMap_of]
  congr 1
  simp only [EquivariantIdempotent.map, mapIdempotent, AlgAction.restrictIdempotent]
  congr 1
  refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
  simp only [Matrix.map_apply]
  induction z using OnePoint.rec with
  | infty => simp [pullCompactification, cellValues_infty]
  | coe w =>
    simp only [pullCompactification, onePointPullback_coe, cellValues_coe]
    refine congrArg₂ (· + ·) (by simp) ?_
    obtain ⟨q, hq⟩ := (σ'.restrict S').surjective_proj ⟨WithTrivialAction.mk w.out.1, hS' _⟩
    rw [← hq, lineValue_proj]
    show _ = (σ.restrict S).lineValue ((P.matrix a b).snd w.out.2)
      ⟨WithTrivialAction.mk w.out.1, hS _⟩
    have hq' : (σ.restrict S).proj ⟨F q.1, show σ.proj (F q.1) ∈ (S : Set _) from hS _⟩ =
        ⟨WithTrivialAction.mk w.out.1, hS _⟩ := Subtype.ext <| by
      show σ.proj (F q.1) = _
      rw [hb.proj_map]
      exact congrArg (fun v : S' => WithTrivialAction.mk v.1.out) hq
    rw [show (⟨WithTrivialAction.mk w.out.1, hS _⟩ : S) = _ from hq'.symm, lineValue_proj]
    simp [i]

end ChangeGroup

end KTheory.CompactOperatorBundle
