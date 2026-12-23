/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Holomorphic
import Canon.Lemmas.StatementNotions.ChernForm.ComplexStructure
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Holomorphic maps to the complex points of a scheme

A map of a manifold to the complex points of a scheme is holomorphic at a point if the regular
functions near its image are defined and holomorphic along it.  It suffices to know this for
generators of the functions on an affine open, so maps to products and to closed subschemes are
holomorphic when the maps to the factors and to the ambient scheme are.

## Main definitions and results

* `TwistedModuli.IsHolomorphicPointAt`: holomorphic maps.
* `TwistedModuli.IsHolomorphicPointAt.of_isPullback`: maps to a product.
* `TwistedModuli.IsHolomorphicPointAt.of_isClosedImmersion`: maps to a closed subscheme.
-/

open CategoryTheory AlgebraicGeometry Scheme.ValuedPoints Filter Topology
open StatementNotions StatementNotions.SchemePoints FurtherTheory FurtherTheory.Faithful
open scoped Manifold ContDiff

noncomputable section

namespace TwistedModuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : M → E → E} {X Y Z : Over (Spec (CommRingCat.of ℂ))} {j : M → analyticPoints X} {m : M}

variable (I J) in
/-- The map `j` to the complex points is holomorphic at `m`: the regular functions near `j m` are
defined along `j` near `m`, and holomorphic at `m`. -/
def IsHolomorphicPointAt (j : M → analyticPoints X) (m : M) : Prop :=
  ∀ (W : X.left.Opens) (f : Γ(X.left, W)), j m ∈ pointsIn W →
    (∀ᶠ x in 𝓝 m, j x ∈ pointsIn W) ∧ IsHolomorphicFunctionAt I J (fun x => evalOrZero f (j x)) m

/-- The images of two rings generate their pushout. -/
theorem closure_eq_top_of_isPushout {R A B C : CommRingCat.{0}} {f : R ⟶ A} {g : R ⟶ B} {a : A ⟶ C}
    {b : B ⟶ C} (h : IsPushout f g a b) : Subring.closure (Set.range a ∪ Set.range b) = ⊤ := by
  let S := Subring.closure (Set.range a ∪ Set.range b)
  let a' : A ⟶ CommRingCat.of S := CommRingCat.ofHom
    (a.hom.codRestrict S fun x => Subring.subset_closure (.inl ⟨x, rfl⟩))
  let b' : B ⟶ CommRingCat.of S := CommRingCat.ofHom
    (b.hom.codRestrict S fun x => Subring.subset_closure (.inr ⟨x, rfl⟩))
  have hab : f ≫ a' = g ≫ b' := CommRingCat.hom_ext (RingHom.ext fun x =>
    Subtype.ext (congrArg (fun φ => φ.hom x) h.w))
  have h1 : h.desc a' b' hab ≫ CommRingCat.ofHom S.subtype = 𝟙 C := h.hom_ext
    (by rw [h.inl_desc_assoc]; rfl) (by rw [h.inr_desc_assoc]; rfl)
  refine top_unique fun x _ => ?_
  have h2 : ((h.desc a' b' hab).hom x).1 = x := congrArg (fun φ => φ.hom x) h1
  exact h2 ▸ ((h.desc a' b' hab).hom x).2

namespace IsHolomorphicPointAt

/-- A holomorphic map is continuous. -/
theorem continuous (h : ∀ m, IsHolomorphicPointAt I J j m) : Continuous j := by
  refine continuous_of_isOpen fun V f O hO => isOpen_iff_mem_nhds.2 ?_
  rintro m ⟨hV, hm⟩
  obtain ⟨h1, h2⟩ := h m V f hV
  rw [← evalOrZero_of_mem f hV] at hm
  filter_upwards [h1, h2.1.continuousAt.eventually (hO.mem_nhds hm)] with x hx hxO
  exact ⟨hx, by rwa [← evalOrZero_of_mem f hx]⟩

/-- Generators of the functions on an affine open suffice. -/
theorem of_generators {U : X.left.Opens} (hU : IsAffineOpen U) (hm : j m ∈ pointsIn U)
    (hj : ∀ᶠ x in 𝓝 m, j x ∈ pointsIn U) {G : Set Γ(X.left, U)} (hG : Subring.closure G = ⊤)
    (h : ∀ g ∈ G, IsHolomorphicFunctionAt I J (fun x => evalOrZero g (j x)) m) :
    IsHolomorphicPointAt I J j m := by
  have hall (s : Γ(X.left, U)) :
      IsHolomorphicFunctionAt I J (fun x => evalOrZero s (j x)) m := by
    have hs : s ∈ Subring.closure G := hG ▸ trivial
    induction hs using Subring.closure_induction with
    | mem s hs => exact h s hs
    | zero =>
      exact (IsHolomorphicFunctionAt.const 0).congr_of_eventuallyEq
        (hj.mono fun x hx => (evalOrZero_of_mem _ hx).trans (map_zero _))
    | one =>
      exact (IsHolomorphicFunctionAt.const 1).congr_of_eventuallyEq
        (hj.mono fun x hx => (evalOrZero_of_mem _ hx).trans (map_one _))
    | add s t _ _ hs ht =>
      refine (hs.add ht).congr_of_eventuallyEq (hj.mono fun x hx => ?_)
      simp only [evalOrZero_of_mem _ hx, map_add]
    | neg s _ hs =>
      refine (hs.const_mul (-1)).congr_of_eventuallyEq (hj.mono fun x hx => ?_)
      simp only [evalOrZero_of_mem _ hx, map_neg, neg_one_mul]
    | mul s t _ _ hs ht =>
      refine (hs.mul ht).congr_of_eventuallyEq (hj.mono fun x hx => ?_)
      simp only [evalOrZero_of_mem _ hx, map_mul]
  intro W f hW
  obtain ⟨a, b, hb, hab⟩ := exists_eq_div hU f hm hW
  have hb0 : evalOrZero b (j m) ≠ 0 := by rwa [evalOrZero_of_mem b hm]
  have hev := (hall b).1.continuousAt.eventually_ne hb0
  have hab' : ∀ᶠ x in 𝓝 m, ∃ hx : j x ∈ pointsIn W,
      evalOrZero f (j x) = evalOrZero a (j x) * (evalOrZero b (j x))⁻¹ := by
    filter_upwards [hev, hj] with x hx hxU
    obtain ⟨h1, h2⟩ := hab (j x) hxU (by rwa [← evalOrZero_of_mem b hxU])
    exact ⟨h1, by rw [evalOrZero_of_mem f h1, h2, evalOrZero_of_mem a hxU, evalOrZero_of_mem b hxU,
      div_eq_mul_inv]⟩
  exact ⟨hab'.mono fun _ => Exists.fst, ((hall a).mul ((hall b).inv hb0)).congr_of_eventuallyEq
    (hab'.mono fun _ => Exists.snd)⟩

/-- A holomorphic map composed with a morphism of schemes is holomorphic. -/
theorem map (h : IsHolomorphicPointAt I J j m) (f : X ⟶ Y) :
    IsHolomorphicPointAt I J (fun x => AnalyticPoints.map f (j x)) m := fun W s hs => by
  obtain ⟨h1, h2⟩ := h _ (f.left.app W s) (AnalyticPoints.map_mem_pointsIn.1 hs)
  refine ⟨h1, h2.congr_of_eventuallyEq (h1.mono fun x hx => ?_)⟩
  exact (evalOrZero_of_mem s (AnalyticPoints.map_mem_pointsIn.2 hx)).trans
    ((AnalyticPoints.evalHom_map f (j x) _ s).trans (evalOrZero_of_mem _ hx).symm)

/-- **A map to a closed subscheme** is holomorphic if it is to the ambient scheme. -/
theorem of_isClosedImmersion (f : X ⟶ Y) [IsClosedImmersion f.left]
    (h : IsHolomorphicPointAt I J (fun x => AnalyticPoints.map f (j x)) m) :
    IsHolomorphicPointAt I J j m := by
  obtain ⟨U, hU, hmU, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y.left) (x := basePoint (AnalyticPoints.map f (j m))) (U := ⊤) trivial
  have hm := mem_pointsIn_iff.2 hmU
  refine of_generators (hU.preimage f.left) (AnalyticPoints.map_mem_pointsIn.1 hm)
    (h U 0 hm).1 (G := Set.univ) (Subring.closure_eq ⊤) fun g _ => ?_
  obtain ⟨s, rfl⟩ := f.left.app_surjective U hU g
  obtain ⟨h1, h2⟩ := h U s hm
  refine h2.congr_of_eventuallyEq (h1.mono fun x hx => ?_)
  exact (evalOrZero_of_mem _ (AnalyticPoints.map_mem_pointsIn.1 hx)).trans
    ((AnalyticPoints.evalHom_map f (j x) hx s).symm.trans (evalOrZero_of_mem s hx).symm)

/-- The values of the pull-back of a regular function. -/
theorem evalOrZero_appLE (p : Z ⟶ X) {U : X.left.Opens} {W : Z.left.Opens} (i : W ≤ p.left ⁻¹ᵁ U)
    (s : Γ(X.left, U)) {z : analyticPoints Z} (hz : z ∈ pointsIn W) :
    evalOrZero (p.left.appLE U W i s) z = evalOrZero s (AnalyticPoints.map p z) := by
  have h := pointsIn_mono i hz
  rw [evalOrZero_of_mem s (AnalyticPoints.map_mem_pointsIn.2 h), AnalyticPoints.evalHom_map,
    ← evalHom_res i z hz]
  exact evalOrZero_of_mem _ hz

/-- **A map to a product** is holomorphic if the maps to the factors are. -/
theorem of_isPullback (p : Z ⟶ X) (q : Z ⟶ Y) (hpq : IsPullback p.left q.left X.hom Y.hom)
    {j : M → analyticPoints Z}
    (hp : IsHolomorphicPointAt I J (fun x => AnalyticPoints.map p (j x)) m)
    (hq : IsHolomorphicPointAt I J (fun x => AnalyticPoints.map q (j x)) m) :
    IsHolomorphicPointAt I J j m := by
  obtain ⟨U, hU, hmU, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := X.left) (x := basePoint (AnalyticPoints.map p (j m))) (U := ⊤) trivial
  obtain ⟨V, hV, hmV, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y.left) (x := basePoint (AnalyticPoints.map q (j m))) (U := ⊤) trivial
  let W := p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V
  have hW : IsAffineOpen W := by
    have : IsAffine _ := hU
    have : IsAffine _ := hV
    have : IsAffine _ := isAffineOpen_top (Spec (CommRingCat.of ℂ))
    exact .of_isIso (Scheme.Hom.isPullback_resLE hpq (US := ⊤) le_top le_top rfl).isoPullback.hom
  have hpo := (isIso_pushoutSection_iff hpq (US := ⊤) (UT := V) (UX := U) le_top le_top rfl).1
    (isIso_pushoutSection_of_isAffineOpen hpq le_top le_top rfl (isAffineOpen_top _) hV hU)
  have hWj : ∀ x, j x ∈ pointsIn W ↔ AnalyticPoints.map p (j x) ∈ pointsIn U ∧
      AnalyticPoints.map q (j x) ∈ pointsIn V := fun x => by
    rw [pointsIn_inf]
    rfl
  have hj : ∀ᶠ x in 𝓝 m, j x ∈ pointsIn W := by
    filter_upwards [(hp U 0 (mem_pointsIn_iff.2 hmU)).1, (hq V 0 (mem_pointsIn_iff.2 hmV)).1] with
      x h1 h2 using (hWj x).2 ⟨h1, h2⟩
  refine of_generators hW hj.self_of_nhds hj (closure_eq_top_of_isPushout hpo) ?_
  rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
  · exact (hp U s (mem_pointsIn_iff.2 hmU)).2.congr_of_eventuallyEq
      (hj.mono fun x hx => evalOrZero_appLE p _ s hx)
  · exact (hq V s (mem_pointsIn_iff.2 hmV)).2.congr_of_eventuallyEq
      (hj.mono fun x hx => evalOrZero_appLE q _ s hx)

/-- The inclusion of the smooth points is holomorphic. -/
theorem of_isComplexStructure {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (h : IsComplexStructure I j J) (m : M) : IsHolomorphicPointAt I (fun x => J x) j m :=
  fun W f hm => ⟨h.1.continuous.continuousAt.eventually_mem ((isOpen_pointsIn W).mem_nhds hm),
    h.contMDiffAt f hm, fun v => (h.2.1 f).2 m hm v⟩

section Comp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {J' : M' → E' → E'} {τ : M → M'} {j' : M' → analyticPoints X}

/-- The differential of a function along a smooth map. -/
theorem dComplex_comp_map {φ : M' → ℂ} (hφ : ContMDiffAt I' 𝓘(ℝ, ℂ) ∞ φ (τ m))
    (hτ : ContMDiffAt I I' ∞ τ m) (v : E) : dComplex I (fun x => φ (τ x)) m v =
      dComplex I' φ (τ m) (mfderiv I I' τ m v) :=
  congrArg (fun L : E →L[ℝ] ℂ => L v)
    (mfderiv_comp m (hφ.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp)))

/-- A holomorphic map to the complex points composed with a holomorphic map of manifolds. -/
theorem comp (h : IsHolomorphicPointAt I' J' j' (τ m)) (hτ : ContMDiffAt I I' ∞ τ m)
    (hJ : ∀ v : E, (mfderiv I I' τ m (J m v) : E') = J' (τ m) (mfderiv I I' τ m v)) :
    IsHolomorphicPointAt I J (fun x => j' (τ x)) m := fun W f hm => by
  obtain ⟨h1, h2⟩ := h W f hm
  refine ⟨hτ.continuousAt.eventually h1, h2.1.comp m hτ, fun v => ?_⟩
  exact (dComplex_comp_map h2.1 hτ _).trans ((congrArg _ (hJ v)).trans ((h2.2 _).trans
    (congrArg (Complex.I * ·) (dComplex_comp_map h2.1 hτ v).symm)))

end Comp

end IsHolomorphicPointAt

/-- **The complex structure of an embedded manifold**: an open embedding `j` in the complex points
of `X` that is holomorphic has the complex structure `J` if, after a morphism `p`, it is a
holomorphic immersion `τ` in the smooth points of another scheme. -/
theorem isComplexStructure_of_immersion {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M']
    {J' : ∀ x : M', TangentSpace I' x →L[ℝ] TangentSpace I' x} {j' : M' → analyticPoints Y}
    {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} (hj : IsOpenEmbedding j)
    (h : ∀ m, IsHolomorphicPointAt I (fun x => J x) j m) (hJ' : IsComplexStructure I' j' J')
    (p : X ⟶ Y) {τ : M → M'} (hp : ∀ m, AnalyticPoints.map p (j m) = j' (τ m))
    (hτ : ContMDiff I I' ∞ τ) (hinj : ∀ m, Function.Injective (mfderiv I I' τ m)) :
    IsComplexStructure I j J := by
  refine ⟨hj, fun {W} f => ⟨fun x hx => (h x W f hx).2.1.contMDiffWithinAt,
    fun x hx => (h x W f hx).2.2⟩, fun m v hv => ?_⟩
  refine (injective_iff_map_eq_zero _).1 (hinj m) v (hJ'.2.2 _ _ fun {W} f hf => ?_)
  have hW (x : M) : j x ∈ pointsIn (p.left ⁻¹ᵁ W) ↔ j' (τ x) ∈ pointsIn W := by
    rw [← hp, AnalyticPoints.map_mem_pointsIn]
  have h1 : regularFunction j (p.left.app W f) =ᶠ[𝓝 m] fun x => regularFunction j' f (τ x) := by
    filter_upwards [(h m _ (p.left.app W f) ((hW m).2 hf)).1] with x hx
    refine (evalOrZero_of_mem _ hx).trans (((AnalyticPoints.evalHom_map p (j x)
      (AnalyticPoints.map_mem_pointsIn.2 hx) f).symm.trans (evalOrZero_of_mem f _).symm).trans ?_)
    rw [hp]
    rfl
  exact (IsHolomorphicPointAt.dComplex_comp_map (hJ'.contMDiffAt f hf) (hτ m) v).symm.trans
    ((congrArg (fun L : E →L[ℝ] ℂ => L v) (dComplex_congr h1.symm)).trans
      (hv (p.left.app W f) ((hW m).2 hf)))

end TwistedModuli
