/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductRestrict
import Canon.Lemmas.KTheory.FHT.ThomInjectiveTorus
import Canon.Lemmas.KTheory.Sections.ChangeGroup

/-!
# Thom homomorphisms under a change of group

A module of spinors of a group restricts along a continuous homomorphism, and the Thom class to
the Thom class.  So the Thom homomorphisms commute with the restriction of twisted classes along
a proper map of the bases and a homomorphism, and a class is determined, up to classes that
restrict to zero on a torus, by its image under two Thom homomorphisms.

## Main results

* `KTheory.SpinorModule.comap`: the restriction of spinors.
* `KTheory.CompactOperatorBundle.restrictK0`: the restriction of twisted classes.
* `KTheory.CompactOperatorBundle.IsThomImage.restrict`: Thom homomorphisms commute with it.
* `KTheory.CompactOperatorBundle.restrictK0_eq_of_isThomImage`: restriction to a torus factors
  through the images under the Thom homomorphisms.
-/

noncomputable section

namespace KTheory

namespace SpinorModule

variable {G K V : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [MulAction K V]
  {q : V → ℝ} (S : SpinorModule G V q) (ψ : K →* G) (hψ : Continuous ψ)
  (hV : ∀ (k : K) (v : V), k • v = ψ k • v)

/-- **The restriction of a module of spinors along a homomorphism.** -/
def comap : SpinorModule K V q where
  m := S.m
  finiteDimensional := S.finiteDimensional
  finrank_eq := S.finrank_eq
  rep := S.rep.comp ψ
  continuous_rep := S.continuous_rep.comp hψ
  rep_mem_unitary k := S.rep_mem_unitary (ψ k)
  even := S.even
  rep_even k := S.rep_even (ψ k)
  clifford := S.clifford
  continuous_clifford := S.continuous_clifford
  clifford_odd := S.clifford_odd
  clifford_conjTranspose := S.clifford_conjTranspose
  clifford_mul_self := S.clifford_mul_self
  rep_clifford k v := by rw [hV]; exact S.rep_clifford (ψ k) v
  continuous_form := S.continuous_form
  tendsto_form := S.tendsto_form
  form_pos := S.form_pos

end SpinorModule

namespace CompactOperatorBundle

/-- The data of a restriction: a proper map of the bases over the target that commutes with the
actions along a homomorphism. -/
structure IsRestrictionAlong {G K X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [SMul G X] [SMul K X] [SMul G Y] [SMul K Y'] (ψ : K → G)
    (f : EquivariantMap G Y X) (f' : EquivariantMap K Y' X) (s : Y' → Y) : Prop where
  /-- The map is proper. -/
  isProperMap : IsProperMap s
  /-- It commutes with the actions along the homomorphism. -/
  map_smul : ∀ (k : K) (y : Y'), s (k • y) = ψ k • s y
  /-- It lies over the target. -/
  comp_eq : ∀ y, f.1 (s y) = f'.1 y

variable {G K X Y Y' V H P : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [MulAction K X] [ContinuousSMul K X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [MulAction K P]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [MulAction K Y'] [ContinuousSMul K Y']
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [MulAction K V] [ContinuousSMul K V]
  (τ : CompactOperatorBundle G X H P) (ψ : K →* G) (hψ : Continuous ψ)
  (hX : ∀ (k : K) (x : X), k • x = ψ k • x) (hP : ∀ (k : K) (p : P), k • p = ψ k • p)
  {f : EquivariantMap G Y X} {f' : EquivariantMap K Y' X} {s : Y' → Y}

omit [TopologicalSpace G] [TopologicalSpace K] [ContinuousSMul G X] [ContinuousSMul K X]
  [ContinuousSMul G V] [ContinuousSMul K V] [ContinuousSMul G Y] [ContinuousSMul K Y'] in
/-- A restriction times the identity of a representation is a restriction. -/
theorem IsRestrictionAlong.prod {ψ : K →* G} (h : IsRestrictionAlong ψ f f' s)
    (hV : ∀ (k : K) (v : V), k • v = ψ k • v) :
    IsRestrictionAlong ψ (compFst (V := V) f) (compFst (V := V) f') (Prod.map s id) where
  isProperMap := h.isProperMap.prodMap isProperMap_id
  map_smul k y := Prod.ext (h.map_smul k y.1) (hV k y.2)
  comp_eq y := h.comp_eq y.1

/-- The map of the frames of the pull-backs of a restriction. -/
def restrictFrame (h : IsRestrictionAlong ψ f f' s)
    (q : (τ.comapGroup ψ hψ hX hP).PullbackFrames f') : τ.PullbackFrames f :=
  ⟨(s q.1.1, q.1.2), (h.comp_eq q.1.1).trans q.2⟩

/-- The sections of a pull-back restricted along a map of the bases. -/
def restrictSections (h : IsRestrictionAlong ψ f f' s) :
    (τ.pullback f).sectionAlgebra →ₙₐ[ℂ]
      ((τ.comapGroup ψ hψ hX hP).pullback f').sectionAlgebra :=
  (τ.pullback f).sectionsComp _ h.isProperMap (τ.restrictFrame ψ hψ hX hP h)
    (((h.isProperMap.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    (fun _ => rfl) fun _ _ => rfl

/-- The restriction of sections commutes with the translations along the homomorphism. -/
theorem restrictSections_translate (h : IsRestrictionAlong ψ f f' s) (k : K)
    (a : (τ.pullback f).sectionAlgebra) :
    τ.restrictSections ψ hψ hX hP h ((τ.pullback f).translate (ψ k) a) =
      ((τ.comapGroup ψ hψ hX hP).pullback f').translate k (τ.restrictSections ψ hψ hX hP h a) :=
  sectionsComp_translate _ _ _ _ _ _ _
    (fun k q => Subtype.ext (Prod.ext (h.map_smul k q.1.1) (hP k q.1.2))) k a

/-- **The restriction of twisted classes** along a map of the bases and a homomorphism. -/
def restrictK0 (h : IsRestrictionAlong ψ f f' s) :
    equivariantK0 (τ.pullback f).action →+
      equivariantK0 ((τ.comapGroup ψ hψ hX hP).pullback f').action :=
  restrictMap (σ := (τ.pullback f).action) (f := sectionUnitMap (τ.restrictSections ψ hψ hX hP h))
    (sectionUnitMap_action_along _ (τ.restrictSections_translate ψ hψ hX hP h)) hψ

variable (hV : ∀ (k : K) (v : V), k • v = ψ k • v)

/-- The scalar functions restricted along the homomorphism. -/
def restrictScalars :
    (trivialTwisting G V ℂ).sectionAlgebra →ₙₐ[ℂ] (trivialTwisting K V ℂ).sectionAlgebra :=
  (trivialTwisting G V ℂ).sectionsComp (trivialTwisting K V ℂ) (isProperMap_id (X := V))
    (fun q => (q.1, q.2)) (continuous_fst.prodMk continuous_snd) (fun _ => rfl) fun _ _ => rfl

include hV in
/-- The restriction of scalar functions commutes with the translations along the homomorphism. -/
theorem restrictScalars_translate (k : K) (a : (trivialTwisting G V ℂ).sectionAlgebra) :
    restrictScalars ((trivialTwisting G V ℂ).translate (ψ k) a) =
      (trivialTwisting K V ℂ).translate k (restrictScalars (G := G) a) :=
  sectionsComp_translate _ _ _ _ _ _ _
    (fun k q => (congrArg (fun r : V × Frame ℂ => (r.1, r.2)) (smul_trivialTwisting k q)).trans
      ((Prod.ext (hV k q.1) rfl : (k • q.1, q.2) = (ψ k • q.1, q.2)).trans
        (smul_trivialTwisting (ψ k) (q.1, q.2)).symm)) k a

end CompactOperatorBundle

namespace SpinorModule

variable {G K V : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [MulAction K V] [ContinuousSMul K V] {q : V → ℝ} (S : SpinorModule G V q) (ψ : K →* G)
  (hψ : Continuous ψ) (hV : ∀ (k : K) (v : V), k • v = ψ k • v)

open CompactOperatorBundle in
/-- **The Thom class restricts to that of the restricted spinors.** -/
theorem restrictMap_thomClass :
    restrictMap (σ := (trivialTwisting G V ℂ).action)
        (f := sectionUnitMap (restrictScalars (G := G) (K := K) (V := V)))
        (sectionUnitMap_action_along _ (restrictScalars_translate ψ hV)) hψ S.thomClass =
      (S.comap ψ hψ hV).thomClass := by
  rw [thomClass, map_sub, restrictMap_of, restrictMap_of, thomClass]
  refine congrArg₂ (fun P Q => equivariantK0.of P - equivariantK0.of Q) ?_ ?_
  · simp only [mapIdempotent, graphIdempotent]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp [graphMatrix, sectionUnitMap, comap, Unitization.algebraMap_eq_inl]
    rfl
  · simp only [mapIdempotent, oddIdempotent]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, AlgHom.commutes]
    rfl

end SpinorModule

namespace CompactOperatorBundle

section Thom

variable {G K X Y Y' V H P : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [MulAction K X] [ContinuousSMul K X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [MulAction K P]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [MulAction K Y'] [ContinuousSMul K Y']
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [MulAction K V] [ContinuousSMul K V]
  {τ : CompactOperatorBundle G X H P} {ψ : K →* G}
  {f : EquivariantMap G Y X} {f' : EquivariantMap K Y' X} {s : Y' → Y} {q : V → ℝ}
  {S : SpinorModule G V q}

/-- **Thom homomorphisms commute with restriction.** -/
theorem IsThomImage.restrict (hψ : Continuous ψ) (hX : ∀ (k : K) (x : X), k • x = ψ k • x)
    (hP : ∀ (k : K) (p : P), k • p = ψ k • p) (hV : ∀ (k : K) (v : V), k • v = ψ k • v)
    (h : IsRestrictionAlong ψ f f' s) {x : equivariantK0 (τ.pullback f).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action} (hz : τ.IsThomImage f S x z) :
    (τ.comapGroup ψ hψ hX hP).IsThomImage f' (S.comap ψ hψ hV) (τ.restrictK0 ψ hψ hX hP h x)
      (τ.restrictK0 ψ hψ hX hP (h.prod hV) z) := by
  have hm : Pairing.IsPairingMap (τ.scalarPairing f (V := V))
      ((τ.comapGroup ψ hψ hX hP).scalarPairing f' (V := V)) (τ.restrictSections ψ hψ hX hP h)
      restrictScalars (τ.restrictSections ψ hψ hX hP (h.prod hV)) :=
    Pairing.isPairingMap_of_comp rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl
  have h' := Pairing.IsProduct.restrict hψ hm IsHomeomorph.id
    (τ.restrictSections_translate ψ hψ hX hP h) (restrictScalars_translate ψ hV)
    (τ.restrictSections_translate ψ hψ hX hP (h.prod hV)) hz
  rwa [S.restrictMap_thomClass ψ hψ hV] at h'

end Thom

section Torus

variable {G T X Y Y' V W H P : Type*} [Group G] [TopologicalSpace G] [CommGroup T]
  [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] [ConnectedSpace T]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [MulAction T X] [ContinuousSMul T X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [MulAction T P]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [MulAction T Y'] [ContinuousSMul T Y']
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] [MulAction T V] [ContinuousSMul T V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℝ W] [MulAction G W] [ContinuousSMul G W] [MulAction T W] [ContinuousSMul T W]
  {τ : CompactOperatorBundle G X H P} {ψ : T →* G}
  {f : EquivariantMap G Y X} {f' : EquivariantMap T Y' X} {s : Y' → Y} {q : V → ℝ} {q' : W → ℝ}
  {S : SpinorModule G V q} {S' : SpinorModule G W q'}

/-- **The restriction to a torus of a class is determined by its image under two Thom
homomorphisms.** -/
theorem restrictK0_eq_of_isThomImage (hψ : Continuous ψ)
    (hX : ∀ (k : T) (x : X), k • x = ψ k • x) (hP : ∀ (k : T) (p : P), k • p = ψ k • p)
    (hV : ∀ (k : T) (v : V), k • v = ψ k • v) (hW : ∀ (k : T) (w : W), k • w = ψ k • w)
    (h : IsRestrictionAlong ψ f f' s) {y y' : equivariantK0 (τ.pullback f).action}
    {yB yB' : equivariantK0 (τ.pullback (compFst (V := V) f)).action}
    {z : equivariantK0 (τ.pullback (compFst (V := W) (compFst (V := V) f))).action}
    (hy : τ.IsThomImage f S y yB) (hz : τ.IsThomImage (compFst (V := V) f) S' yB z)
    (hy' : τ.IsThomImage f S y' yB') (hz' : τ.IsThomImage (compFst (V := V) f) S' yB' z) :
    τ.restrictK0 ψ hψ hX hP h y = τ.restrictK0 ψ hψ hX hP h y' := by
  have hB : τ.restrictK0 ψ hψ hX hP (h.prod hV) yB = τ.restrictK0 ψ hψ hX hP (h.prod hV) yB' :=
    isThomImage_left_unique_of_commGroup (τ.comapGroup ψ hψ hX hP) (compFst (V := V) f')
      (S'.comap ψ hψ hW) (hz.restrict hψ hX hP hW (h.prod hV))
      (hz'.restrict hψ hX hP hW (h.prod hV))
  refine isThomImage_left_unique_of_commGroup (τ.comapGroup ψ hψ hX hP) f' (S.comap ψ hψ hV)
    (hy.restrict hψ hX hP hV h) ?_
  rw [hB]
  exact hy'.restrict hψ hX hP hV h

end Torus

end CompactOperatorBundle

end KTheory

end
