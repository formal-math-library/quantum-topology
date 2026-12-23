import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmallCharts

/-!
# Functors to closed parts of charts

A smooth map of quotient stacks makes the charts of its source charts of its target. A closed
substack makes the closed parts of charts its own charts. Both functors keep the étale schemes over
a chart, so their composites with these are flat.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.ClosedParts v`: the functors `v` of this kind.
* `FurtherNotions.WebsterWilliamson.ClosedParts.representablyFlat`
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack QuotientStack.Chart

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- A functor from the charts of a quotient stack to those of another whose values are closed
subschemes of the charts, compatible with base change. -/
structure ClosedParts (v : Chart S F ⥤ Chart T F) where
  /-- The restriction of functions. -/
  functions (q : Chart S F) : q.ring →+* (v.obj q).ring
  surjective (q : Chart S F) : Function.Surjective (functions q)
  map_functions {q p : Chart S F} (f : q ⟶ p) (x : p.ring) :
    (v.map f).algHom (functions p x) = functions q (f.algHom x)
  ker_le {q p : Chart S F} (f : q ⟶ p) :
    RingHom.ker (functions q) ≤ (RingHom.ker (functions p)).map f.algHom.toRingHom
  level_obj (q : Chart S F) : (v.obj q).level = q.level

namespace ClosedParts

variable (S F) in
/-- The charts as their own closed parts. -/
def id : ClosedParts (𝟭 (Chart S F)) where
  functions q := .id q.ring
  surjective _ := Function.surjective_id
  map_functions _ _ := rfl
  ker_le _ := ((RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id).trans_le bot_le
  level_obj _ := rfl

variable {v : Chart S F ⥤ Chart T F} (hv : ClosedParts v)

include hv in
theorem exists_comp_eq {q p : Chart S F} (c : q ⟶ p) {r : Chart T F} (f : r ⟶ v.obj p)
    (ψ : q.ring →+* r.ring) (h : ∀ x, ψ (c.algHom x) = f.algHom (hv.functions p x))
    (h' : r.level ≤ q.level) :
    ∃ g : r ⟶ v.obj q, g ≫ v.map c = f ∧ ∀ x, g.algHom (hv.functions q x) = ψ x := by
  have h₁ : RingHom.ker (hv.functions q) ≤ RingHom.ker ψ :=
    (hv.ker_le c).trans (Ideal.map_le_iff_le_comap.2 fun x hx ↦
      (h x).trans ((congrArg f.algHom hx).trans (map_zero _)))
  let θ := (hv.functions q).liftOfSurjective (hv.surjective q) ⟨ψ, h₁⟩
  have hθ (x) : θ (hv.functions q x) = ψ x := RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨ψ, h₁⟩ x
  have h₂ (x : (v.obj p).ring) : θ ((v.map c).algHom x) = f.algHom x := by
    obtain ⟨x, rfl⟩ := hv.surjective p x
    exact (congrArg θ (hv.map_functions c x)).trans ((hθ _).trans (h x))
  exact ⟨liftMap (v.map c) f θ h₂ (h'.trans_eq (hv.level_obj q).symm), liftMap_comp _ _ _ _ _, hθ⟩

theorem hom_ext {q p : Chart S F} (c : q ⟶ p) {r : Chart T F} {f g : r ⟶ v.obj q}
    (h : f ≫ v.map c = g ≫ v.map c)
    (h' : ∀ x, f.algHom (hv.functions q x) = g.algHom (hv.functions q x)) : f = g :=
  hom_ext_of_comp (v.map c) (AlgHom.ext fun x ↦ by
    obtain ⟨x, rfl⟩ := hv.surjective q x
    exact h' x) h

include hv in
theorem representablyFlat (p : Chart S F) : RepresentablyFlat (smallCharts p ⋙ Over.post v) where
  cofiltered Y := by
    let : Algebra p.ring Y.left.ring := (Y.hom.algHom.toRingHom.comp (hv.functions p)).toAlgebra
    refine EtaleSchemes.isCofiltered_structuredArrow (smallCharts p ⋙ Over.post v)
      (Q := Y.left.ring) ⟨Y.left.level, Y.hom.level_le.trans_eq (hv.level_obj p)⟩
      (fun {Z} f ↦ ⟨f.left.algHom.toRingHom.comp (hv.functions (etaleChart p Z)), fun c ↦ ?_⟩)
      (fun {Z} f ↦ f.left.level_le.trans_eq (hv.level_obj (etaleChart p Z)))
      (fun {Z} f g h ↦ ?_) (fun {Z} φ h ↦ ?_) fun {Z Z'} f g ↦ ?_
    · exact (congrArg f.left.algHom (hv.map_functions (etaleChartMap p Z) c)).symm.trans
        congr($(Over.w f).algHom (hv.functions p c))
    · exact Over.OverMorphism.ext (hv.hom_ext (etaleChartMap p Z) ((Over.w f).trans (Over.w g).symm)
        fun x ↦ congr($h x))
    · obtain ⟨g, hg, hg'⟩ := hv.exists_comp_eq (etaleChartMap p Z) Y.hom φ.toRingHom φ.commutes h
      exact ⟨Over.homMk g hg, AlgHom.ext hg'⟩
    · exact AlgHom.ext fun x ↦ congrArg f.left.algHom (hv.map_functions (etaleMap g) x)

/-- Étale charts over the closed part of a chart come from étale charts over the chart, if they are
étale over it. -/
theorem exists_iso {p : Chart S F} {r : Chart T F} (g : r ⟶ v.obj p)
    (hg : (g.algHom.toRingHom.comp (hv.functions p)).Etale) :
    ∃ (q : Chart S F) (f : q ⟶ p) (e : v.obj q ≅ r), f.algHom.toRingHom.Etale ∧
      e.hom ≫ g = v.map f := by
  let : Algebra p.ring r.ring := (g.algHom.toRingHom.comp (hv.functions p)).toAlgebra
  have : Algebra.Etale p.ring r.ring := hg
  let Z : EtaleSchemes p.ring p.level :=
    .of r.ring ⟨r.level, g.level_le.trans_eq (hv.level_obj p)⟩
  obtain ⟨a, ha, ha'⟩ := hv.exists_comp_eq (etaleChartMap p Z) g (RingHom.id r.ring) (fun _ ↦ rfl)
    le_rfl
  have ha'' : Function.Bijective a.algHom := by
    refine ⟨fun x y h ↦ ?_, fun x ↦ ⟨_, ha' x⟩⟩
    obtain ⟨x, rfl⟩ := hv.surjective _ x
    obtain ⟨y, rfl⟩ := hv.surjective _ y
    exact congrArg _ ((ha' x).symm.trans (h.trans (ha' y)))
  have : IsIso a := isIso_of_bijective_algHom a ha'' (hv.level_obj (etaleChart p Z)).le
  exact ⟨etaleChart p Z, etaleChartMap p Z, (asIso a).symm, etale_etaleChartMap Z,
    (Iso.inv_comp_eq (asIso a)).2 ha.symm⟩

/-- If the closed parts are the charts, the maps to étale schemes over a chart are the same. -/
theorem bijective_post_map (hi : ∀ q, Function.Injective (hv.functions q)) (p : Chart S F)
    (Z : Over p) (A : EtaleSchemes p.ring p.level) :
    Function.Bijective fun f : Z ⟶ (smallCharts p).obj A ↦ (Over.post v).map f := by
  refine ⟨fun f g h ↦ ?_, fun f ↦ ?_⟩
  · refine Over.OverMorphism.ext (hom_ext_of_comp (etaleChartMap p A) (AlgHom.ext fun x ↦ hi _ ?_)
      ((Over.w f).trans (Over.w g).symm))
    exact (hv.map_functions f.left x).symm.trans (congr(($h).left.algHom (hv.functions _ x)).trans
      (hv.map_functions g.left x))
  · let e : Z.left.ring ≃+* (v.obj Z.left).ring := .ofBijective _ ⟨hi Z.left, hv.surjective Z.left⟩
    let ψ : A.ring →+* Z.left.ring :=
      e.symm.toRingHom.comp (f.left.algHom.toRingHom.comp (hv.functions (etaleChart p A)))
    have hψ (x : A.ring) : hv.functions _ (ψ x) = f.left.algHom (hv.functions (etaleChart p A) x) :=
      e.apply_symm_apply _
    have h₁ (x : p.ring) : ψ ((etaleChartMap p A).algHom x) = Z.hom.algHom x := hi _ <| by
      refine (hψ _).trans ?_
      refine (congrArg f.left.algHom (hv.map_functions (etaleChartMap p A) x)).symm.trans ?_
      exact congr($(Over.w f).algHom (hv.functions p x)).trans (hv.map_functions Z.hom x)
    let g : Z.left ⟶ etaleChart p A := liftMap (etaleChartMap p A) Z.hom ψ h₁
      ((hv.level_obj _).symm.trans_le (f.left.level_le.trans_eq (hv.level_obj (etaleChart p A))))
    have hg : g ≫ etaleChartMap p A = Z.hom := liftMap_comp _ _ _ _ _
    refine ⟨Over.homMk g hg, Over.OverMorphism.ext (hv.hom_ext (etaleChartMap p A) ?_ fun x ↦ ?_)⟩
    · exact (v.map_comp _ _).symm.trans ((congrArg v.map hg).trans (Over.w f).symm)
    · exact (hv.map_functions g x).trans (hψ x)

end ClosedParts

end FurtherNotions.WebsterWilliamson
