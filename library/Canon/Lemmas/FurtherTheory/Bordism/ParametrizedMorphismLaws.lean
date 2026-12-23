/-
The laws of the composition of morphisms of extended surfaces with parametrised boundary.
-/
import Canon.Bordism.ParametrizedSurface
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.LinearAlgebra.WallTripleIndexCocycle
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.Manifold.HomeomorphLocalCycle
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# The laws of the composition of morphisms of surfaces with parametrised boundary

An orientation-preserving homeomorphism of closed surfaces carries fundamental cycles to
fundamental cycles, so it preserves the intersection form and carries Lagrangian subspaces to
Lagrangian subspaces.  With the cocycle identity of the Maslov index this makes the morphisms
of surfaces with parametrised boundary the morphisms of a groupoid.

## Main definitions

* `FurtherTheory.ParametrizedMorphism.inverse f`: the inverse `(f⁻¹, -n)` of a morphism `(f, n)`.

## Main results

* `FurtherTheory.ParametrizedMorphism.form_map_map`: invariance of the intersection form.
* `FurtherTheory.ParametrizedMorphism.comp_assoc`, `id_comp`, `comp_id`, `inverse_comp`,
  `comp_inverse`: the laws of the composition.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB BordismB.ParametrizedSurface Metric Set

noncomputable section

namespace FurtherTheory.ParametrizedMorphism

variable {S T U V : ParametrizedSurface}

/-! ### Representatives -/

/-- Every morphism is represented by a homeomorphism. -/
theorem exists_rep (f : Morphism S T) : ∃ h, f.IsRepresentedBy h := by
  obtain ⟨⟨h, hh⟩, e⟩ := Quot.exists_rep f.isotopyClass
  exact ⟨h, hh, e⟩

/-- A morphism is determined by its bijection of the circles, a representing homeomorphism and
its integer. -/
theorem eq_of_rep {f g : Morphism S T} (hσ : f.perm = g.perm)
    {h : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy h)
    (hg : g.IsRepresentedBy h) (hw : f.weight = g.weight) : f = g := by
  obtain ⟨σ, c, n⟩ := f
  obtain ⟨σ', c', n'⟩ := g
  obtain rfl : σ = σ' := hσ
  obtain rfl : n = n' := hw
  obtain ⟨(w : IsDiscHomeo σ h), (h1 : Quot.mk _ (⟨h, w⟩ : DiscHomeo σ) = c)⟩ := hf
  obtain ⟨(w' : IsDiscHomeo σ h), (h2 : Quot.mk _ (⟨h, w'⟩ : DiscHomeo σ) = c')⟩ := hg
  subst h1 h2
  rfl

/-- A composite is represented by the composite of representatives. -/
theorem comp_rep {g : Morphism T U} {f : Morphism S T}
    {k : T.surface.carrier ≃ₜ U.surface.carrier} {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hg : g.IsRepresentedBy k) (hf : f.IsRepresentedBy h) :
    (g.comp f).IsRepresentedBy (h.trans k) := by
  obtain ⟨hk, ek⟩ := hg
  obtain ⟨hh, eh⟩ := hf
  refine ⟨hh.trans hk, ?_⟩
  change _ = Morphism.compClass g f
  rw [Morphism.compClass, ← ek, ← eh]
  rfl

/-- The identity morphism is represented by the identity. -/
theorem id_rep (S : ParametrizedSurface) :
    (Morphism.id S).IsRepresentedBy (Homeomorph.refl S.surface.carrier) :=
  ⟨isDiscHomeo_refl, rfl⟩

/-- The inverse of a homeomorphism respecting the parametrised discs respects them. -/
theorem isDiscHomeo_symm {σ : S.index ≃ T.index} {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hh : IsDiscHomeo σ h) : IsDiscHomeo σ.symm h.symm := by
  refine ⟨hh.1.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun j z hz => ?_⟩
  have e := hh.2 (σ.symm j) z hz
  rw [σ.apply_symm_apply] at e
  rw [← e, h.symm_apply_apply]

/-- The inverses of isotopic homeomorphisms are isotopic: a path of homeomorphisms of compact
surfaces has a continuous path of inverses. -/
theorem isotopic_symm {σ : S.index ≃ T.index} {f g : DiscHomeo σ} (hfg : Isotopic f g) :
    Isotopic (σ := σ.symm) ⟨f.1.symm, isDiscHomeo_symm f.2⟩ ⟨g.1.symm, isDiscHomeo_symm g.2⟩ := by
  obtain ⟨H, h0, h1, ht⟩ := hfg
  choose k hk using ht
  let Φ : unitInterval × S.surface.carrier ≃ unitInterval × T.surface.carrier :=
    { toFun := fun p => (p.1, (k p.1).1 p.2)
      invFun := fun p => (p.1, (k p.1).1.symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hΦ : Continuous Φ := by
    have e : (Φ : unitInterval × S.surface.carrier → _) = fun p => (p.1, H p) :=
      funext fun p => Prod.ext rfl (hk p.1 p.2).symm
    rw [e]
    exact continuous_fst.prodMk H.continuous
  have hΨ : Continuous Φ.symm := (Continuous.homeoOfEquivCompactToT2 hΦ).continuous_invFun
  refine ⟨⟨fun p => (Φ.symm p).2, continuous_snd.comp hΨ⟩, fun y => ?_, fun y => ?_,
    fun t => ⟨⟨(k t).1.symm, isDiscHomeo_symm (k t).2⟩, fun _ => rfl⟩⟩
  · change (k 0).1.symm y = f.1.symm y
    rw [Homeomorph.symm_apply_eq, ← hk, h0, Homeomorph.apply_symm_apply]
  · change (k 1).1.symm y = g.1.symm y
    rw [Homeomorph.symm_apply_eq, ← hk, h1, Homeomorph.apply_symm_apply]

/-- The inverse `(f⁻¹, -n)` of a morphism `(f, n)`. -/
def inverse (f : Morphism S T) : Morphism T S where
  perm := f.perm.symm
  isotopyClass := Quot.map (fun h => ⟨h.1.symm, isDiscHomeo_symm h.2⟩)
    (fun _ _ h => isotopic_symm h) f.isotopyClass
  weight := -f.weight

/-- The inverse morphism is represented by the inverse homeomorphism. -/
theorem inverse_rep {f : Morphism S T} {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hf : f.IsRepresentedBy h) : (inverse f).IsRepresentedBy h.symm := by
  obtain ⟨hh, e⟩ := hf
  refine ⟨isDiscHomeo_symm hh, ?_⟩
  simp only [inverse, ← e]; rfl

/-! ### The intersection form -/

/-- An orientation-preserving homeomorphism of closed surfaces preserves the intersection
form. -/
theorem form_map_map (h : S.surface.carrier ≃ₜ T.surface.carrier)
    (hh : S.surface.orientation.HomeomorphPreserves T.surface.orientation h)
    (a b : singularCohomologyB ℝ T.surface.carrier ℝ 1) :
    S.form (singularCohomologyB.map ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)) a)
      (singularCohomologyB.map ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)) b) =
      T.form a b := by
  have hS : S.surface.IsCupPairing (p := 1) (q := 1) ℝ S.form := S.isLagrangian.choose_spec.1
  have hT : T.surface.IsCupPairing (p := 1) (q := 1) ℝ T.form := T.isLagrangian.choose_spec.1
  let φ := singularCohomologyB.map ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier))
  have hc : T.surface.IsCupPairing (p := 1) (q := 1) ℝ (S.form.compl₁₂ φ φ) := by
    obtain ⟨z, hz, hv⟩ := hS
    refine ⟨singularChainPush 2 (h : C(S.surface.carrier, T.surface.carrier)) z,
      hz.push_homeomorphPreserves h hh (by simp)
        (fun x => iff_of_true BoundarylessManifold.isInteriorPoint
          BoundarylessManifold.isInteriorPoint), fun α η => ?_⟩
    refine (hv (singularCocycleMap ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)) α)
      (singularCocycleMap ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)) η)).trans ?_
    rw [linearCombination_singularChainPush, coe_singularCocycleMap, coe_singularCocycleMap,
      ← singularCochainMap_cochainCup]
    rfl
  have e := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hc hT
  rw [← e]
  rfl

/-- Pull-back along a homeomorphism is bijective on first cohomology. -/
theorem map_bijective (h : S.surface.carrier ≃ₜ T.surface.carrier) :
    Function.Bijective (singularCohomologyB.map ℝ ℝ 1
      (h : C(S.surface.carrier, T.surface.carrier))) := by
  have h₁ : (h : C(S.surface.carrier, T.surface.carrier)).comp
      (h.symm : C(T.surface.carrier, S.surface.carrier)) = ContinuousMap.id _ :=
    ContinuousMap.ext h.apply_symm_apply
  have h₂ : (h.symm : C(T.surface.carrier, S.surface.carrier)).comp
      (h : C(S.surface.carrier, T.surface.carrier)) = ContinuousMap.id _ :=
    ContinuousMap.ext h.symm_apply_apply
  refine ⟨Function.LeftInverse.injective
    (g := singularCohomologyB.map ℝ ℝ 1 (h.symm : C(T.surface.carrier, S.surface.carrier)))
    fun c => ?_, fun c => ⟨singularCohomologyB.map ℝ ℝ 1
      (h.symm : C(T.surface.carrier, S.surface.carrier)) c, ?_⟩⟩
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h₁, singularCohomologyB.map_id,
      LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h₂, singularCohomologyB.map_id,
      LinearMap.id_apply]

/-- The image of a subspace, in a representative. -/
theorem push_eq_comap {f : Morphism S T} {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hf : f.IsRepresentedBy h) (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    f.push L = L.comap (singularCohomologyB.map ℝ ℝ 1
      (h : C(S.surface.carrier, T.surface.carrier))) := by
  obtain ⟨hh, e⟩ := hf
  unfold Morphism.push
  rw [← e]

/-- Images are carried along composites. -/
theorem comp_push (g : Morphism T U) (f : Morphism S T)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    (g.comp f).push L = g.push (f.push L) := by
  obtain ⟨k, hk⟩ := exists_rep g
  obtain ⟨h, hh⟩ := exists_rep f
  rw [push_eq_comap (comp_rep hk hh), push_eq_comap hk, push_eq_comap hh,
    ← Submodule.comap_comp, ← singularCohomologyB.map_comp]
  rfl

/-- The identity carries every subspace to itself. -/
theorem id_push (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    (Morphism.id S).push L = L := by
  change L.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id S.surface.carrier)) = L
  rw [singularCohomologyB.map_id, Submodule.comap_id]

/-- The chosen form makes the Lagrangian subspace Lagrangian. -/
theorem isLagrangianB_lagrangian (S : ParametrizedSurface) :
    S.form.IsLagrangianB S.lagrangian :=
  S.isLagrangian.choose_spec.2

/-- The image of a Lagrangian subspace is Lagrangian. -/
theorem isLagrangianB_push (f : Morphism S T)
    {L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hL : S.form.IsLagrangianB L) : T.form.IsLagrangianB (f.push L) := by
  obtain ⟨h, hf⟩ := exists_rep f
  rw [push_eq_comap hf]
  refine ⟨fun a ha b hb => ?_, fun L' hL' hiso a ha => ?_⟩
  · rw [← form_map_map h hf.1.1]
    exact hL.1 _ ha _ hb
  · refine hL.2 (L'.map (singularCohomologyB.map ℝ ℝ 1
      (h : C(S.surface.carrier, T.surface.carrier)))) (fun x hx => ?_) ?_ ⟨a, ha, rfl⟩
    · obtain ⟨y, rfl⟩ := (map_bijective h).2 x
      exact ⟨y, hL' hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (form_map_map h hf.1.1 x y).trans (hiso x hx y hy)

/-- The Maslov index of Lagrangian subspaces is carried along morphisms. -/
theorem maslov_push (f : Morphism S T)
    {A B C : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hA : S.form.IsLagrangianB A) (hB : S.form.IsLagrangianB B) (hC : S.form.IsLagrangianB C) :
    S.form.maslovIndexB A B C = T.form.maslovIndexB (f.push A) (f.push B) (f.push C) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S.surface.carrier
  have : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) T.surface.carrier
  obtain ⟨h, hf⟩ := exists_rep f
  have hA' := (isLagrangianB_push f hA).1
  have hB' := (isLagrangianB_push f hB).1
  have hC' := (isLagrangianB_push f hC).1
  rw [push_eq_comap hf] at hA' hB' hC'
  rw [push_eq_comap hf, push_eq_comap hf, push_eq_comap hf,
    LinearMap.BilinForm.maslovIndexB_eq_wallTripleIndex hB.1 hA.1 hC.1,
    LinearMap.BilinForm.maslovIndexB_eq_wallTripleIndex hB' hA' hC']
  exact (LinearMap.BilinForm.wallTripleIndex_comap _ (map_bijective h)
    (form_map_map h hf.1.1) hB.1 hA.1 hC.1 _ _ _).symm

/-- The intersection form is alternating. -/
theorem form_isAlt (S : ParametrizedSurface) : S.form.IsAlt :=
  ClosedOrientedManifold.IsCupPairing.isAlt S.isLagrangian.choose_spec.1

/-- The integer of a composite. -/
theorem comp_weight (g : Morphism T U) (f : Morphism S T) :
    (g.comp f).weight = g.weight + f.weight -
      U.form.maslovIndexB (g.push (f.push S.lagrangian)) (g.push T.lagrangian) U.lagrangian :=
  rfl

/-! ### The laws -/

/-- The integers add when the first factor carries the Lagrangian subspace onto the next one. -/
theorem comp_weight_of_push_eq (g : Morphism T U) (f : Morphism S T)
    (h : g.push T.lagrangian = U.lagrangian) : (g.comp f).weight = g.weight + f.weight := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ U.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) U.surface.carrier
  rw [comp_weight, h, LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _
    (isLagrangianB_lagrangian U).1, sub_zero]

/-- The integers add when the second factor carries the Lagrangian subspace onto the next one. -/
theorem comp_weight_of_push_eq_right (g : Morphism T U) (f : Morphism S T)
    (h : f.push S.lagrangian = T.lagrangian) : (g.comp f).weight = g.weight + f.weight := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ U.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) U.surface.carrier
  have hB := isLagrangianB_push g (isLagrangianB_lagrangian T)
  have hC := isLagrangianB_lagrangian U
  rw [comp_weight, h, LinearMap.BilinForm.maslovIndexB_rotate (form_isAlt U) hC hB hB,
    LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ hB.1, sub_zero]

/-- The identity is a left unit. -/
theorem id_comp (f : Morphism S T) : (Morphism.id T).comp f = f := by
  obtain ⟨h, hf⟩ := exists_rep f
  refine eq_of_rep (h := h.trans (Homeomorph.refl _)) rfl (comp_rep (id_rep T) hf) hf ?_
  rw [comp_weight_of_push_eq _ _ (id_push _)]
  exact zero_add _

/-- The identity is a right unit. -/
theorem comp_id (f : Morphism S T) : f.comp (Morphism.id S) = f := by
  obtain ⟨h, hf⟩ := exists_rep f
  refine eq_of_rep (h := (Homeomorph.refl _).trans h) rfl (comp_rep hf (id_rep S)) hf ?_
  rw [comp_weight_of_push_eq_right _ _ (id_push _)]
  exact add_zero _

/-- The inverse is a left inverse. -/
theorem inverse_comp (f : Morphism S T) : (inverse f).comp f = Morphism.id S := by
  obtain ⟨h, hf⟩ := exists_rep f
  have hr : ((inverse f).comp f).IsRepresentedBy (Homeomorph.refl S.surface.carrier) := by
    have := comp_rep (inverse_rep hf) hf
    rwa [Homeomorph.self_trans_symm] at this
  have hp : (inverse f).push (f.push S.lagrangian) = S.lagrangian := by
    rw [← comp_push, push_eq_comap hr, ← push_eq_comap (id_rep S), id_push]
  refine eq_of_rep f.perm.self_trans_symm hr (id_rep S) ?_
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S.surface.carrier
  have hL := isLagrangianB_lagrangian S
  have hB := isLagrangianB_push (inverse f) (isLagrangianB_lagrangian T)
  rw [comp_weight, hp, LinearMap.BilinForm.maslovIndexB_rotate (form_isAlt S) hL hL hB,
    LinearMap.BilinForm.maslovIndexB_rotate (form_isAlt S) hB hL hL,
    LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ hL.1, sub_zero]
  exact neg_add_cancel _

/-- The composition is associative: the integers agree by the cocycle identity of the Maslov
index. -/
theorem comp_assoc (h : Morphism U V) (g : Morphism T U) (f : Morphism S T) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  obtain ⟨a, ha⟩ := exists_rep h
  obtain ⟨b, hb⟩ := exists_rep g
  obtain ⟨c, hc⟩ := exists_rep f
  refine eq_of_rep (h := c.trans (b.trans a)) rfl (comp_rep (comp_rep ha hb) hc)
    ((Homeomorph.ext fun _ => rfl : (c.trans b).trans a = c.trans (b.trans a)) ▸
      comp_rep ha (comp_rep hb hc)) ?_
  have : FiniteDimensional ℝ (singularCohomologyB ℝ V.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) V.surface.carrier
  have KA := isLagrangianB_push g (isLagrangianB_push f (isLagrangianB_lagrangian S))
  have KB := isLagrangianB_push g (isLagrangianB_lagrangian T)
  have KC := isLagrangianB_lagrangian U
  have hμ := LinearMap.BilinForm.maslovIndexB_cocycle (form_isAlt V) (isLagrangianB_push h KA)
    (isLagrangianB_push h KB) (isLagrangianB_push h KC) (isLagrangianB_lagrangian V)
  simp only [comp_weight, comp_push]
  rw [maslov_push h KA KB KC]
  omega

/-- The inverse is a right inverse. -/
theorem comp_inverse (f : Morphism S T) : f.comp (inverse f) = Morphism.id T :=
  calc f.comp (inverse f)
      = ((inverse (inverse f)).comp (inverse f)).comp (f.comp (inverse f)) := by
        rw [inverse_comp, id_comp]
    _ = (inverse (inverse f)).comp (((inverse f).comp f).comp (inverse f)) := by
        rw [comp_assoc, comp_assoc]
    _ = Morphism.id T := by rw [inverse_comp, id_comp, inverse_comp]

end FurtherTheory.ParametrizedMorphism
