/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.QuasiFiniteFibres
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.QuantumRep.AnalyticSections.NormalSections
import Canon.Lemmas.FurtherProofs.TwistedModuli.ClosedImage
import Canon.Lemmas.FurtherProofs.TwistedModuli.FinitePoints
import Canon.Lemmas.ShortProofs.GoodLocus.Birational
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Lifting morphisms from normal varieties

A finite morphism of complex varieties that is bijective on complex points is an isomorphism if the
target is normal.  So a morphism from a normal variety lifts along a finite morphism that is
injective on complex points as soon as its values do.

## Main results

* `TwistedModuli.isIso_of_injective_map`
* `TwistedModuli.exists_lift`
-/

open CategoryTheory Limits AlgebraicGeometry StatementNotions SchemePoints FurtherTheory

noncomputable section

namespace TwistedModuli

/-- An element of an integral extension that is a fraction of elements of an integrally closed
domain lies in the domain. -/
theorem exists_eq_of_mul_eq {A H : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing H] [IsDomain H] {c : A →+* H} (hc : Function.Injective c) {m : H}
    (hm : c.IsIntegralElem m) {a b : A} (hb : b ≠ 0) (h : c b * m = c a) : ∃ e, c e = m := by
  let K := FractionRing A
  let L := FractionRing H
  have hj : Function.Injective ((algebraMap H L).comp c) :=
    (IsFractionRing.injective H L).comp hc
  let j : K →+* L := IsFractionRing.lift hj
  have hjA (x : A) : j (algebraMap A K x) = algebraMap H L (c x) :=
    IsFractionRing.lift_algebraMap hj x
  have hbK : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb
  have hq : j (algebraMap A K a / algebraMap A K b) = algebraMap H L m := by
    rw [map_div₀, hjA, hjA, ← h, map_mul, mul_div_cancel_left₀ _ (by
      rw [← hjA]
      exact (map_ne_zero j).2 hbK)]
  obtain ⟨P, hP, hPm⟩ := hm
  obtain ⟨e, he⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (⟨P, hP, j.injective (by
      rw [Polynomial.hom_eval₂, hq, map_zero, show j.comp (algebraMap A K) =
        (algebraMap H L).comp c from RingHom.ext hjA, ← Polynomial.hom_eval₂, hPm, map_zero])⟩ :
      IsIntegral A (algebraMap A K a / algebraMap A K b))
  exact ⟨e, IsFractionRing.injective H L (by rw [← hjA, he, hq])⟩

/-- A morphism of proper varieties that is injective on complex points is finite. -/
theorem isFinite_of_injective_map {X S : Over (Spec (CommRingCat.of ℂ))} [IsProper X.hom]
    [IsSeparated S.hom] [LocallyOfFiniteType S.hom] (m : X ⟶ S)
    (hm : Function.Injective (AnalyticPoints.map m)) : IsFinite m.left := by
  have : IsProper (m.left ≫ S.hom) := (Over.w m).symm ▸ ‹IsProper X.hom›
  have : IsProper m.left := .of_comp _ S.hom
  have h (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X) : x.left ≫ X.hom = _ :=
    (Over.w x).trans (Spec.map_id _).symm
  have : LocallyQuasiFinite m.left := (locallyQuasiFinite_iff_finite_rationalPoints m).2 fun y =>
    have : Subsingleton {x // x ≫ m = y} := ⟨fun ⟨x, hx⟩ ⟨x', hx'⟩ =>
      Subtype.ext (Over.OverMorphism.ext (congrArg Subtype.val (@hm ⟨_, h x⟩ ⟨_, h x'⟩
        (Subtype.ext (congrArg CommaMorphism.left (hx.trans hx'.symm))))))⟩
    inferInstance
  exact .of_isProper_of_locallyQuasiFinite m.left

/-- **A finite morphism onto a normal variety that is injective on complex points is an
isomorphism.** -/
theorem isIso_of_injective_map {W T : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType T.hom]
    [IsIntegral W.left] [IsIntegral T.left]
    (hT : ∀ x, IsIntegrallyClosed (T.left.presheaf.stalk x)) (p : W ⟶ T) [IsFinite p.left]
    [Surjective p.left] (hp : Function.Injective (AnalyticPoints.map p)) : IsIso p.left := by
  have : LocallyOfFiniteType W.hom := by
    rw [← Over.w p]
    infer_instance
  suffices H : ∀ V : T.left.Opens, IsAffineOpen V → IsIso (p.left.app V) by
    rw [← MorphismProperty.isomorphisms.iff, IsZariskiLocalAtTarget.iff_of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme) (fun V : T.left.affineOpens => V.1)
      (iSup_affineOpens_eq_top T.left)]
    exact fun V => (isIso_morphismRestrict_iff_isIso_app p.left V.2).2 (H V V.2)
  intro V hV
  rw [ConcreteCategory.isIso_iff_bijective]
  obtain rfl | hV0 := eq_or_ne V ⊥
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun a => ⟨0, Subsingleton.elim (α := Γ(W.left, ⊥)) _ _⟩⟩
  obtain ⟨y, hy⟩ := V.ne_bot_iff_nonempty.1 hV0
  obtain ⟨x, rfl⟩ := p.left.surjective y
  have : Nonempty V := ⟨⟨_, hy⟩⟩
  have : Nonempty (p.left ⁻¹ᵁ V : W.left.Opens) := ⟨⟨x, hy⟩⟩
  have hV' : IsAffineOpen (p.left ⁻¹ᵁ V) := hV.preimage p.left
  have := QuantumRep.AnalyticSections.isIntegrallyClosed_of_stalks hT hV
  have hc : Function.Injective (p.left.app V).hom := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    rw [← basicOpen_eq_bot_iff]
    refine TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem fun z hz => ?_)
    obtain ⟨w, rfl⟩ := p.left.surjective z
    have h1 : w ∈ W.left.basicOpen (p.left.app V b) := by
      rw [← Scheme.preimage_basicOpen]
      exact hz
    rw [show p.left.app V b = 0 from hb, Scheme.basicOpen_zero] at h1
    exact h1
  refine ⟨hc, fun m => ?_⟩
  have hconst : (p.left.app V).hom.comp (constHom V) = constHom (p.left ⁻¹ᵁ V) := by
    have h1 : T.hom.appLE ⊤ V (le_preimage_top V) ≫ p.left.app V =
        W.hom.appLE ⊤ (p.left ⁻¹ᵁ V) (le_preimage_top _) := by
      simp only [← Over.w p]
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun g => CommRingCat.Hom.hom ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ g)) h1
  let _ := (constHom V).toAlgebra
  let _ := (constHom (p.left ⁻¹ᵁ V)).toAlgebra
  let c : Γ(T.left, V) →ₐ[ℂ] Γ(W.left, p.left ⁻¹ᵁ V) :=
    { (p.left.app V).hom with commutes' := RingHom.congr_fun hconst }
  have : Algebra.FiniteType ℂ Γ(W.left, p.left ⁻¹ᵁ V) := by
    obtain ⟨n, π, hπ, hC⟩ := exists_presentation hV'
    exact .of_surjective { π with commutes' := RingHom.congr_fun hC } hπ
  obtain ⟨_, ⟨b, rfl⟩, hb, a, ha⟩ := ShortProofs.GoodLocus.exists_fraction_of_forall_eq c.range m
    fun g g' h => by
      let q (g : Γ(W.left, p.left ⁻¹ᵁ V) →ₐ[ℂ] ℂ) : analyticPoints W :=
        pointOfHom hV' g.toRingHom (RingHom.ext g.commutes)
      have hq (g) : q g ∈ pointsIn (p.left ⁻¹ᵁ V) := pointOfHom_mem hV' _ _
      have hqe (g) (f) : evalHom (q g) (hq g) f = g f :=
        RingHom.congr_fun (evalHom_pointOfHom hV' g.toRingHom (RingHom.ext g.commutes) _) f
      have h1 (g) (f) : evalHom (AnalyticPoints.map p (q g))
          (AnalyticPoints.map_mem_pointsIn.2 (hq g)) f = g (c f) :=
        (AnalyticPoints.evalHom_map p _ _ f).trans (hqe g _)
      have h2 : q g = q g' := hp (toHom_injective (by
        rw [← eq_specMap_evalHom hV _ (AnalyticPoints.map_mem_pointsIn.2 (hq g)),
          ← eq_specMap_evalHom hV _ (AnalyticPoints.map_mem_pointsIn.2 (hq g'))]
        congr 3
        exact RingHom.ext fun f => (h1 g f).trans ((h _ ⟨f, rfl⟩).trans (h1 g' f).symm)))
      rw [← hqe g, ← hqe g']
      simp only [h2]
  exact exists_eq_of_mul_eq hc (p.left.isIntegral_app V hV m) (fun h => hb (by rw [h, map_zero]))
    ha.symm

/-- **Morphisms from a normal variety lift** along finite morphisms that are injective on complex
points. -/
theorem exists_lift {T X S : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType T.hom]
    [LocallyOfFiniteType S.hom] [IsIntegral T.left]
    (hT : ∀ x, IsIntegrallyClosed (T.left.presheaf.stalk x)) (m : X ⟶ S) [IsFinite m.left]
    (hm : Function.Injective (AnalyticPoints.map m)) (f : T ⟶ S)
    (hf : ∀ t, AnalyticPoints.map f t ∈ Set.range (AnalyticPoints.map m)) :
    ∃ φ : T ⟶ X, φ ≫ m = f := by
  let q₁ : pullback f.left m.left ⟶ T.left := pullback.fst _ _
  have hs : Function.Surjective q₁ := by
    by_contra! h
    obtain ⟨t, ht⟩ : ∃ t, t ∉ Set.range q₁ := by simpa [Function.Surjective] using h
    obtain ⟨p, hp⟩ := exists_basePoint_mem
      q₁.isClosedMap.isClosed_range.isOpen_compl.isLocallyClosed ⟨t, ht⟩
    obtain ⟨x, hx⟩ := hf p
    have h1 : p.1 ≫ f.left = x.1 ≫ m.left := (congrArg Subtype.val hx).symm
    exact hp ⟨pullback.lift p.1 x.1 h1 default, (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ T.left => g default) (pullback.lift_fst _ _ h1))⟩
  obtain ⟨w, hw⟩ := hs (genericPoint T.left)
  obtain ⟨Z, i, _, _, hi⟩ := Scheme.exists_isClosedImmersion_range_eq_closure w
  let W : Over (Spec (CommRingCat.of ℂ)) := Over.mk ((i ≫ q₁) ≫ T.hom)
  let p : W ⟶ T := Over.homMk (i ≫ q₁)
  have : IsIntegral W.left := ‹IsIntegral Z›
  have : IsFinite p.left := inferInstanceAs (IsFinite (i ≫ q₁))
  have : Surjective p.left := ⟨by
    rw [← Set.range_eq_univ, ← Set.univ_subset_iff, ← genericPoint_closure]
    refine closure_minimal (Set.singleton_subset_iff.2 ?_) p.left.isClosedMap.isClosed_range
    obtain ⟨z, hz⟩ := hi.ge (subset_closure (Set.mem_singleton w))
    exact ⟨z, by
      rw [← hw, ← hz]
      exact Scheme.Hom.comp_apply i q₁ z⟩⟩
  let q : W ⟶ X := Over.homMk (i ≫ pullback.snd f.left m.left) (by
    rw [← Over.w m, ← Category.assoc, Category.assoc i, ← pullback.condition, ← Category.assoc,
      Category.assoc _ f.left, Over.w f]
    rfl)
  have hpq : p ≫ f = q ≫ m := by
    ext1
    exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)
  have hp : Function.Injective (AnalyticPoints.map p) := fun x y h => by
    have h1 : AnalyticPoints.map q x = AnalyticPoints.map q y :=
      hm (by rw [← map_comp, ← map_comp, ← hpq, map_comp, map_comp, h])
    refine Subtype.ext ((cancel_mono i).1 (pullback.hom_ext ?_ ?_))
    · exact (Category.assoc _ _ _).trans ((congrArg Subtype.val h).trans
        (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg Subtype.val h1).trans
        (Category.assoc _ _ _).symm)
  have : IsIso ((Over.forget _).map p) := isIso_of_injective_map hT p hp
  have : IsIso p := isIso_of_reflects_iso p (Over.forget _)
  exact ⟨inv p ≫ q, by rw [Category.assoc, ← hpq, IsIso.inv_hom_id_assoc]⟩

end TwistedModuli
