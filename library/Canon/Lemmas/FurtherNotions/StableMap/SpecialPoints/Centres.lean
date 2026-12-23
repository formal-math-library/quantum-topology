import Canon.Lemmas.ClassicalLanglands.CurveField.ValuationRing
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.PlacesAt
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The centres of places on a proper curve

The function field of a proper nodal curve is a curve field, each of its places has exactly one
centre, and each closed point is the centre of a place.

## Main results

* `FurtherNotions.StableMap.mem_placesAt_iff_exists_extension`: the centre by the valuative criterion.
* `FurtherNotions.StableMap.IsNodalCurve.isCurveField`
* `FurtherNotions.StableMap.IsNodalCurve.existsUnique_mem_placesAt`
* `FurtherNotions.StableMap.IsNodalCurve.nonempty_placesAt`
* `FurtherNotions.StableMap.IsNodalCurve.mem_range_iff`
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet IsLocalRing
open ClassicalLanglands.CurveBridge

noncomputable section

namespace FurtherNotions.StableMap

variable {X : Scheme.{0}} [IsIntegral X]

/-- All rational functions are regular at the generic point, and at no other point. -/
theorem surjective_algebraMap_stalk_iff {x : X} :
    Function.Surjective (algebraMap (X.presheaf.stalk x) X.functionField) ↔ x = genericPoint X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q, hq⟩ : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact genericPoint_specializes x
    have hm := isField_iff_maximalIdeal_eq.1 (IsFractionRing.surjective_iff_isField.1 h)
    have hq' : q = closedPoint _ := PrimeSpectrum.ext <|
      (le_maximalIdeal q.2.ne_top).antisymm (hm.le.trans bot_le)
    rw [← hq, hq', Scheme.fromSpecStalk_closedPoint]
  · have : IsIso (X.presheaf.stalkSpecializes (genericPoint_specializes x)) :=
      (X.presheaf.stalkCongr (.of_eq h)).isIso_hom
    exact (ConcreteCategory.bijective_of_isIso
      (X.presheaf.stalkSpecializes (genericPoint_specializes x))).2

variable (f : X ⟶ Spec (.of ℂ))

/-- The constants are regular at each point. -/
theorem algebraMap_mem_range_stalk (x : X) (c : ℂ) :
    letI := functionFieldAlgebra f
    algebraMap ℂ X.functionField c ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  ⟨X.presheaf.germ ⊤ x (Opens.mem_top x) (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom c), by
    change (X.presheaf.germ ⊤ x (Opens.mem_top x) ≫ X.presheaf.stalkSpecializes _).hom _ = _
    rw [X.presheaf.germ_stalkSpecializes]
    rfl⟩

/-- A function that is regular at the centre of a place vanishes at the centre if it vanishes at the
place. -/
theorem mem_maximalIdeal_of_mem_placesAt {x : X} (a : X.presheaf.stalk x) :
    letI := functionFieldAlgebra f
    ∀ v ∈ placesAt f x, algebraMap _ X.functionField a ∈ v.ring.nonunits → a ∈ maximalIdeal _ := by
  let _ := functionFieldAlgebra f
  rintro v hv ha ⟨u, rfl⟩
  rcases v.ring.mem_nonunits_iff_or.1 ha with h | h
  · exact (u.isUnit.map (algebraMap _ X.functionField)).ne_zero h
  · refine h ?_
    rw [← map_units_inv]
    exact (hv _).1

/-- The generic point as a point with values in the function field. -/
theorem fromSpecStalk_genericPoint_comp :
    letI := functionFieldAlgebra f
    X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ X.functionField)) := by
  have hfac : f = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop) := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  conv_lhs => rw [hfac, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp]
  rfl

/-- **A place is centred at the image of the closed point** under an extension of the generic point
to its ring. -/
theorem mem_placesAt_iff_exists_extension {x : X} :
    letI := functionFieldAlgebra f
    ∀ v : Place ℂ X.functionField, v ∈ placesAt f x ↔ ∃ l : Spec (.of v.ring) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap v.ring X.functionField)) ≫ l =
        X.fromSpecStalk (genericPoint X) ∧ l (closedPoint v.ring) = x := by
  let _ := functionFieldAlgebra f
  refine fun v ↦ ⟨fun hv ↦ ?_, ?_⟩
  · let φ : X.presheaf.stalk x ⟶ .of v.ring := CommRingCat.ofHom
      ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict v.ring.toSubring
        fun a ↦ (hv a).1)
    have hφ : φ ≫ CommRingCat.ofHom (algebraMap v.ring X.functionField) =
      X.presheaf.stalkSpecializes (genericPoint_specializes x) := rfl
    have hloc : IsLocalHom φ.hom := ⟨fun a ha ↦ by
      by_contra hna
      exact (mem_maximalIdeal _).1 (ValuationSubring.coe_mem_nonunits_iff.1
        ((hv a).2 ((mem_maximalIdeal a).2 hna))) ha⟩
    refine ⟨Spec.map φ ≫ X.fromSpecStalk x, ?_, ?_⟩
    · rw [← Category.assoc, ← Spec.map_comp, hφ, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    · exact (congrArg (X.fromSpecStalk x) Spec_closedPoint).trans Scheme.fromSpecStalk_closedPoint
  · rintro ⟨l, hl, rfl⟩ a
    let φ : X.presheaf.stalk (l (closedPoint v.ring)) ⟶ .of v.ring := Scheme.stalkClosedPointTo l
    have hφ : φ ≫ CommRingCat.ofHom (algebraMap v.ring X.functionField) =
        X.presheaf.stalkSpecializes (genericPoint_specializes _) := by
      apply Spec.map_injective
      rw [← cancel_mono (X.fromSpecStalk _), Spec.map_comp, Category.assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
      exact hl
    have hval : algebraMap _ X.functionField a = (φ a : v.ring) := congr($hφ a).symm
    rw [hval]
    exact ⟨(φ a).2, fun ha ↦ ValuationSubring.coe_mem_nonunits_iff.2 fun hu ↦
      ha (IsLocalHom.map_nonunit (f := φ.hom) a hu)⟩

variable {f} (h : IsNodalCurve f)

include h

namespace IsNodalCurve

/-- The function field of a nodal curve is finitely generated of transcendence degree one. -/
theorem isCurveField :
    letI := functionFieldAlgebra f
    CurveField.IsCurveField ℂ X.functionField := by
  let _ := functionFieldAlgebra f
  have := h.isProper
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨x, -, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X))
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let _ := (constants f V).toAlgebra
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : Algebra.FiniteType ℂ Γ(X, V) := show (constants f V).FiniteType from
    (f.finiteType_appLE (isAffineOpen_top _) hV le_top).comp
      (.of_surjective (Scheme.ΓSpecIso (.of ℂ)).inv.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have htower : IsScalarTower ℂ Γ(X, V) X.functionField :=
    .of_algebraMap_eq fun c ↦ (germToFunctionField_constants f V c).symm
  have hdim : Ring.KrullDimLE 1 Γ(X, V) := Ring.KrullDimLE.mk₁' fun I hI hI' ↦ by
    refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨I, hI'⟩).mp ?_
    have hne : hV.fromSpec ⟨I, hI'⟩ ≠ genericPoint X := fun h ↦ hI <| by
      have hg := hV.primeIdealOf_genericPoint
      rw [genericPoint_eq_bot_of_affine] at hg
      have h2 : hV.fromSpec ⟨I, hI'⟩ = hV.fromSpec (⊥ : PrimeSpectrum Γ(X, V)) := by
        rw [h, ← hg, hV.fromSpec_primeIdealOf]
      exact congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective h2)
    have := ((h.isClosed_singleton_iff _).2 hne).preimage hV.fromSpec.continuous
    refine (congrArg IsClosed (Set.ext fun q ↦ ?_)).mp this
    exact hV.fromSpec.isOpenEmbedding.injective.eq_iff
  have hess : Algebra.EssFiniteType ℂ X.functionField :=
    have : Algebra.EssFiniteType Γ(X, V) X.functionField :=
      .of_isLocalization _ (nonZeroDivisors Γ(X, V))
    .comp ℂ Γ(X, V) X.functionField
  refine { trdeg_eq_one := le_antisymm ?_ ?_ }
  · have h1 := Algebra.FiniteType.trdeg_le_one_of_krullDimLE_one ℂ Γ(X, V)
    have h2 := trdeg_add_eq ℂ Γ(X, V) (A := X.functionField)
    have : Algebra.IsAlgebraic Γ(X, V) X.functionField :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors Γ(X, V))
    rw [trdeg_eq_zero (R := Γ(X, V)) (A := X.functionField), add_zero] at h2
    exact h2 ▸ h1
  · rw [Cardinal.one_le_iff_ne_zero, ne_eq, trdeg_eq_zero_iff]
    refine fun halg ↦ (h.isClosed_singleton_iff x).1 hx
      (surjective_algebraMap_stalk_iff.1 fun z ↦ ?_)
    obtain ⟨c, rfl⟩ :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := X.functionField)).2 z
    exact algebraMap_mem_range_stalk f x c

/-- **Each place has exactly one centre.** -/
theorem existsUnique_mem_placesAt :
    letI := functionFieldAlgebra f
    ∀ v : Place ℂ X.functionField, ∃! x, v ∈ placesAt f x := by
  let _ := functionFieldAlgebra f
  intro v
  have := h.isProper
  have hval : ValuativeCriterion f :=
    (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper f)).1.1.1
  let κ := CommRingCat.ofHom (algebraMap ℂ v.ring)
  let ι := CommRingCat.ofHom (algebraMap v.ring X.functionField)
  have hκ : CommRingCat.ofHom (algebraMap ℂ X.functionField) = κ ≫ ι := rfl
  have hmono : Mono ι := ConcreteCategory.mono_of_injective _ Subtype.val_injective
  let S : ValuativeCommSq f :=
    { R := v.ring
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := Spec.map κ
      commSq := ⟨by rw [fromSpecStalk_genericPoint_comp, hκ, Spec.map_comp]⟩ }
  obtain ⟨⟨⟨s⟩, hs⟩⟩ := hval S
  refine ⟨s.l (closedPoint v.ring), (mem_placesAt_iff_exists_extension f v).2
    ⟨s.l, s.fac_left, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨l, hl, rfl⟩ := (mem_placesAt_iff_exists_extension f v).1 hy
  have hl' : l ≫ f = Spec.map κ := by
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (l ≫ f)
    rw [← hψ]
    congr 1
    rw [← cancel_mono ι]
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, ← hκ, ← fromSpecStalk_genericPoint_comp, ← hl, Category.assoc]
  have := (hs ⟨l, hl, hl'⟩).trans (hs s).symm
  exact congrArg (fun t : S.commSq.LiftStruct ↦ t.l (closedPoint v.ring)) this

/-- The centre of a place is closed. -/
theorem isClosed_singleton_of_mem {x : X} :
    letI := functionFieldAlgebra f
    ∀ v ∈ placesAt f x, IsClosed {x} := by
  let _ := functionFieldAlgebra f
  refine fun v hv ↦ (h.isClosed_singleton_iff x).2 fun hx ↦ CurveField.ring_ne_top v ?_
  refine top_unique fun z _ ↦ ?_
  obtain ⟨a, rfl⟩ := surjective_algebraMap_stalk_iff.2 hx z
  exact (hv a).1

/-- Each closed point is the centre of a place. -/
theorem nonempty_placesAt {x : X} (hx : IsClosed {x}) : (placesAt f x).Nonempty := by
  let _ := functionFieldAlgebra f
  have := h.isCurveField
  obtain ⟨B, hB, hloc⟩ :=
    exists_factor_valuationRing (algebraMap (X.presheaf.stalk x) X.functionField)
  have hmem (a : X.presheaf.stalk x) (ha : a ∈ maximalIdeal _) :
      algebraMap _ X.functionField a ∈ B.nonunits :=
    ValuationSubring.coe_mem_nonunits_iff (a := ⟨_, hB a⟩).2 fun hu ↦ ha (hloc.map_nonunit a hu)
  have hne : B ≠ ⊤ := by
    rintro rfl
    refine (h.isClosed_singleton_iff x).1 hx (surjective_algebraMap_stalk_iff.1
      (IsFractionRing.surjective_iff_isField.2 (isField_iff_maximalIdeal_eq.2
        (eq_bot_iff.2 fun a ha ↦ ?_))))
    refine IsFractionRing.injective _ X.functionField ?_
    simpa using (ValuationSubring.mem_nonunits_iff_or ⊤).1 (hmem a ha)
  have hconst (c : ℂ) : algebraMap ℂ X.functionField c ∈ B := by
    obtain ⟨a, ha⟩ := algebraMap_mem_range_stalk f x c
    exact ha ▸ hB a
  obtain ⟨v, rfl⟩ := CurveField.exists_place_ring_eq B hconst hne
  exact ⟨v, fun a ↦ ⟨hB a, hmem a⟩⟩

/-- **A rational function is regular at a closed point** if and only if it has the same value at all
places there. -/
theorem mem_range_iff {x : X} (hx : IsClosed {x}) {z : X.functionField} :
    letI := functionFieldAlgebra f
    z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range ↔
      ∃ c : ℂ, ∀ v ∈ placesAt f x, z - algebraMap ℂ X.functionField c ∈ v.ring.nonunits := by
  let _ := functionFieldAlgebra f
  have := h.isCurveField
  refine ⟨?_, fun ⟨c, hc⟩ ↦ (h.isNodalAt x hx).mem_range z c hc⟩
  rintro ⟨a, rfl⟩
  obtain ⟨v, hv⟩ := h.nonempty_placesAt hx
  obtain ⟨c, hc⟩ := CurveField.exists_sub_algebraMap_mem_maximalIdeal v ⟨_, (hv a).1⟩
  obtain ⟨b, hb⟩ := algebraMap_mem_range_stalk f x c
  refine ⟨c, fun w hw ↦ ?_⟩
  rw [← hb, ← map_sub]
  refine (hw _).2 (mem_maximalIdeal_of_mem_placesAt f _ v hv ?_)
  rw [map_sub, hb]
  exact ValuationSubring.coe_mem_nonunits_iff.2 hc

end IsNodalCurve

end FurtherNotions.StableMap
