/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Families of torsors on a curve glued by a point of the group

A family of torsors on a two-chart curve with trivialisations on both charts is glued by a point
of the group on the overlap, and the maps of such families are pairs of points on the charts.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.IsTransition`: the point that compares trivialisations.
* `ClassicalLanglands.BunG.TwoChartTorsor.glue`: the family glued by a point.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isGluedBy`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsTransition.exists_hom`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsTransition.exists_points`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsGluedBy.nonempty_hom_iff`
-/

noncomputable section

universe u

open TensorProduct
open HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {B B' B'' : Type u} [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B'']

/-- A trivialisation of a torsor: a map from the group over the ground field. -/
abbrev Trivialisation (U : AffineTorsor k H B) :=
  Hom (Algebra.ofId k B) (unit k H) U

variable {U : AffineTorsor k H B} {U' : AffineTorsor k H B'} {U'' : AffineTorsor k H B''}

/-- Only the unit fixes a trivialisation. -/
theorem eq_one_of_translateLeft_eq {s : U.Trivialisation} {g : Points k H B}
    (h : translateLeft g s = s) : g = 1 :=
  (existsUnique_translateLeft_eq s s).unique h (translateLeft_one s)

/-- Trivialised torsors have exactly one map with given values on the trivialisations. -/
theorem existsUnique_hom_of_trivialisation (ψ : B →ₐ[k] B') (s : U.Trivialisation)
    (s' : U'.Trivialisation) :
    ∃! f : Hom ψ U U', f.mapTrivialisation s = s' := by
  obtain ⟨f, hf, hu⟩ := s.existsUnique_extend (χ := ψ) (fun b ↦ (ψ.commutes b).symm) s'
  exact ⟨f, Hom.ext hf, fun f' hf' ↦ hu f' (congrArg Hom.toAlgHom hf')⟩

/-- The map of trivial torsors given by a point of the group. -/
def Hom.ofPoint (ψ : B →ₐ[k] B') (g : Points k H B') : Hom ψ (trivial k H B) (trivial k H B') :=
  (existsUnique_hom_of_trivialisation ψ (trivialisation k H B)
    (translateLeft g (trivialisation k H B'))).choose

/-- The value of the map of trivial torsors on the trivialisation. -/
theorem Hom.ofPoint_trivialisation (ψ : B →ₐ[k] B') (g : Points k H B') :
    (Hom.ofPoint ψ g).mapTrivialisation (trivialisation k H B) =
      translateLeft g (trivialisation k H B') :=
  (existsUnique_hom_of_trivialisation ψ (trivialisation k H B)
    (translateLeft g (trivialisation k H B'))).choose_spec.1

end HopfAlgebra.AffineTorsor

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R R' R'' : Type u} [CommRing R]
  [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R'']

variable (H) in
/-- A map of parameters moves the points of the group over a chart. -/
abbrev paramMap (A : Type u) [CommRing A] [Algebra k A] (f : R →ₐ[k] R') :
    Points k H (R ⊗[k] A) →* Points k H (R' ⊗[k] A) :=
  pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k A))

/-- The identity of the parameters fixes all points. -/
theorem paramMap_id {A : Type u} [CommRing A] [Algebra k A] (g : Points k H (R ⊗[k] A)) :
    paramMap H A (AlgHom.id k R) g = g := by
  rw [paramMap, Algebra.TensorProduct.map_id]
  rfl

/-- Changes of the parameters compose. -/
theorem paramMap_paramMap {A : Type u} [CommRing A] [Algebra k A] (f : R →ₐ[k] R')
    (f' : R' →ₐ[k] R'') (g : Points k H (R ⊗[k] A)) :
    paramMap H A f' (paramMap H A f g) = paramMap H A (f'.comp f) g := by
  rw [paramMap, paramMap, pointsMap_pointsMap_apply, ← Algebra.TensorProduct.map_comp,
    AlgHom.comp_id]

end HopfAlgebra

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- The point `g` over the overlap carries the trivialisation on the second chart to that on the
first. -/
def IsTransition (T : TwoChartTorsor H C R) (s₀ : T.P₀.Trivialisation) (s₁ : T.P₁.Trivialisation)
    (g : Points k H (R ⊗[k] C.A)) : Prop :=
  T.ι₀.mapTrivialisation s₀ = AffineTorsor.translateLeft g (T.ι₁.mapTrivialisation s₁)

/-- Trivialisations on both charts are compared by exactly one point. -/
theorem existsUnique_isTransition (T : TwoChartTorsor H C R) (s₀ : T.P₀.Trivialisation)
    (s₁ : T.P₁.Trivialisation) : ∃! g, T.IsTransition s₀ s₁ g := by
  obtain ⟨g, hg, hu⟩ := AffineTorsor.existsUnique_translateLeft_eq
    (T.ι₁.mapTrivialisation s₁) (T.ι₀.mapTrivialisation s₀)
  exact ⟨g, hg.symm, fun g' hg' ↦ hu g' hg'.symm⟩

variable (C) in
/-- The family glued by a point of the group on the overlap. -/
def glue (g : Points k H (R ⊗[k] C.A)) : TwoChartTorsor H C R where
  P₀ := .trivial k H _
  P₁ := .trivial k H _
  P := .trivial k H _
  ι₀ := .ofPoint _ g
  ι₁ := .ofPoint _ 1

/-- The trivialisation of the glued family on the first chart. -/
def trivialisation₀ (g : Points k H (R ⊗[k] C.A)) : (glue C g).P₀.Trivialisation :=
  AffineTorsor.trivialisation k H _

/-- The trivialisation of the glued family on the second chart. -/
def trivialisation₁ (g : Points k H (R ⊗[k] C.A)) : (glue C g).P₁.Trivialisation :=
  AffineTorsor.trivialisation k H _

/-- The glued family has the given transition. -/
theorem isTransition_glue (g : Points k H (R ⊗[k] C.A)) :
    (glue C g).IsTransition (trivialisation₀ g) (trivialisation₁ g) g := by
  refine (AffineTorsor.Hom.ofPoint_trivialisation _ g).trans (congrArg _ ?_)
  exact ((AffineTorsor.Hom.ofPoint_trivialisation _ 1).trans
    (AffineTorsor.translateLeft_one _)).symm

variable {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {s₀ : T.P₀.Trivialisation}
  {s₁ : T.P₁.Trivialisation} {s₀' : T'.P₀.Trivialisation} {s₁' : T'.P₁.Trivialisation}
  {g : Points k H (R ⊗[k] C.A)} {g' : Points k H (R' ⊗[k] C.A)}

/-- Restriction to the overlap from the first chart commutes with maps of families. -/
theorem Hom.mapTrivialisation_ι₀ {f : R →ₐ[k] R'} (φ : Hom f T T') (s₀ : T.P₀.Trivialisation) :
    φ.homOverlap.mapTrivialisation (T.ι₀.mapTrivialisation s₀) =
      T'.ι₀.mapTrivialisation (φ.hom₀.mapTrivialisation s₀) :=
  AffineTorsor.Hom.ext (AlgHom.ext fun x ↦ DFunLike.congr_fun φ.comm₀ (s₀.toAlgHom x))

/-- Restriction to the overlap from the second chart commutes with maps of families. -/
theorem Hom.mapTrivialisation_ι₁ {f : R →ₐ[k] R'} (φ : Hom f T T') (s₁ : T.P₁.Trivialisation) :
    φ.homOverlap.mapTrivialisation (T.ι₁.mapTrivialisation s₁) =
      T'.ι₁.mapTrivialisation (φ.hom₁.mapTrivialisation s₁) :=
  AffineTorsor.Hom.ext (AlgHom.ext fun x ↦ DFunLike.congr_fun φ.comm₁ (s₁.toAlgHom x))

/-- The points of the group on the charts that compare trivialisations under a map of families. -/
theorem IsTransition.exists_points (h : T.IsTransition s₀ s₁ g) (h' : T'.IsTransition s₀' s₁' g')
    {f : R →ₐ[k] R'} (φ : Hom f T T') :
    ∃ (u₀ : Points k H (R' ⊗[k] C.A₀)) (u₁ : Points k H (R' ⊗[k] C.A₁)),
      φ.hom₀.mapTrivialisation s₀ = AffineTorsor.translateLeft u₀ s₀' ∧
      φ.hom₁.mapTrivialisation s₁ = AffineTorsor.translateLeft u₁ s₁' ∧
      paramMap H C.A f g *
          pointsMap k H ((C.res₁ R').restrictScalars k) u₁ =
        pointsMap k H ((C.res₀ R').restrictScalars k) u₀ * g' := by
  obtain ⟨u₀, hu₀, -⟩ := AffineTorsor.existsUnique_translateLeft_eq s₀'
    (φ.hom₀.mapTrivialisation s₀)
  obtain ⟨u₁, hu₁, -⟩ := AffineTorsor.existsUnique_translateLeft_eq s₁'
    (φ.hom₁.mapTrivialisation s₁)
  refine ⟨u₀, u₁, hu₀.symm, hu₁.symm, (AffineTorsor.existsUnique_translateLeft_eq
    (T'.ι₁.mapTrivialisation s₁') _).unique ?_ rfl⟩
  have h₀ := φ.mapTrivialisation_ι₀ s₀
  rw [← hu₀, AffineTorsor.Hom.mapTrivialisation_translateLeft, h', h,
    AffineTorsor.Hom.mapTrivialisation_translateLeft, φ.mapTrivialisation_ι₁, ← hu₁,
    AffineTorsor.Hom.mapTrivialisation_translateLeft, AffineTorsor.translateLeft_translateLeft,
    AffineTorsor.translateLeft_translateLeft] at h₀
  exact h₀

/-- Points of the group on the charts that carry one transition to another give a map of
families. -/
theorem IsTransition.exists_hom (h : T.IsTransition s₀ s₁ g) (h' : T'.IsTransition s₀' s₁' g')
    (f : R →ₐ[k] R') (u₀ : Points k H (R' ⊗[k] C.A₀)) (u₁ : Points k H (R' ⊗[k] C.A₁))
    (hu : paramMap H C.A f g *
        pointsMap k H ((C.res₁ R').restrictScalars k) u₁ =
      pointsMap k H ((C.res₀ R').restrictScalars k) u₀ * g') :
    ∃ φ : Hom f T T', φ.hom₀.mapTrivialisation s₀ = AffineTorsor.translateLeft u₀ s₀' ∧
      φ.hom₁.mapTrivialisation s₁ = AffineTorsor.translateLeft u₁ s₁' := by
  obtain ⟨φ₀, hφ₀, -⟩ := AffineTorsor.existsUnique_hom_of_trivialisation
    (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)) s₀ (AffineTorsor.translateLeft u₀ s₀')
  obtain ⟨φ₁, hφ₁, -⟩ := AffineTorsor.existsUnique_hom_of_trivialisation
    (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)) s₁ (AffineTorsor.translateLeft u₁ s₁')
  obtain ⟨φ, hφ, -⟩ := AffineTorsor.existsUnique_hom_of_trivialisation
    (Algebra.TensorProduct.map f (AlgHom.id k C.A)) (T.ι₁.mapTrivialisation s₁)
      (T'.ι₁.mapTrivialisation (φ₁.mapTrivialisation s₁))
  have e : φ.mapTrivialisation (T.ι₀.mapTrivialisation s₀) =
      T'.ι₀.mapTrivialisation (φ₀.mapTrivialisation s₀) := by
    rw [h, AffineTorsor.Hom.mapTrivialisation_translateLeft, hφ, hφ₀, hφ₁,
      AffineTorsor.Hom.mapTrivialisation_translateLeft,
      AffineTorsor.Hom.mapTrivialisation_translateLeft, h',
      AffineTorsor.translateLeft_translateLeft, AffineTorsor.translateLeft_translateLeft, hu]
  have c₀ : φ.comp T.ι₀ (χ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp
      ((C.res₀ R).restrictScalars k)) (fun _ ↦ rfl) = T'.ι₀.comp φ₀ (map_res C.i₀ f) :=
    s₀.extend_unique (congrArg AffineTorsor.Hom.toAlgHom e)
  have c₁ : φ.comp T.ι₁ (χ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp
      ((C.res₁ R).restrictScalars k)) (fun _ ↦ rfl) = T'.ι₁.comp φ₁ (map_res C.i₁ f) :=
    s₁.extend_unique (congrArg AffineTorsor.Hom.toAlgHom hφ)
  exact ⟨⟨φ₀.toAlgHom, φ₁.toAlgHom, φ.toAlgHom, φ₀.map_algebraMap, φ₁.map_algebraMap,
    φ.map_algebraMap, φ₀.isEquivariant, φ₁.isEquivariant, φ.isEquivariant,
    congrArg AffineTorsor.Hom.toAlgHom c₀, congrArg AffineTorsor.Hom.toAlgHom c₁⟩, hφ₀, hφ₁⟩

/-- A family is glued by the points that compare its trivialisations. -/
theorem isGluedBy_iff : T.IsGluedBy g ↔ ∃ s₀ s₁, T.IsTransition s₀ s₁ g :=
  exists₂_congr fun _ _ ↦ eq_comm

/-- Every point of the group over the overlap glues a family. -/
theorem exists_isGluedBy (g : Points k H (R ⊗[k] C.A)) :
    ∃ T : TwoChartTorsor H C R, T.IsGluedBy g :=
  ⟨glue C g, isGluedBy_iff.2 ⟨_, _, isTransition_glue g⟩⟩

/-- Maps of glued families are pairs of points of the group over the charts. -/
theorem IsGluedBy.nonempty_hom_iff {f : R →ₐ[k] R'} (h : T.IsGluedBy g) (h' : T'.IsGluedBy g') :
    Nonempty (Hom f T T') ↔ C.GluesSame (paramMap H C.A f g) g' := by
  obtain ⟨s₀, s₁, h⟩ := isGluedBy_iff.1 h
  obtain ⟨s₀', s₁', h'⟩ := isGluedBy_iff.1 h'
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨ε, δ, e⟩ ↦ ?_⟩
  · obtain ⟨u₀, u₁, -, -, e⟩ := h.exists_points h' φ
    exact ⟨u₀, u₁⁻¹, by rw [map_inv, eq_mul_inv_iff_mul_eq, e]⟩
  · obtain ⟨φ, -⟩ := h.exists_hom h' f ε δ⁻¹ (by rw [map_inv, mul_inv_eq_iff_eq_mul, e])
    exact ⟨φ⟩

/-- Maps of families with the same values on trivialisations are equal. -/
theorem Hom.ext_of_trivialisation {f : R →ₐ[k] R'} {φ ψ : Hom f T T'}
    (h₀ : φ.hom₀.mapTrivialisation s₀ = ψ.hom₀.mapTrivialisation s₀)
    (h₁ : φ.hom₁.mapTrivialisation s₁ = ψ.hom₁.mapTrivialisation s₁) : φ = ψ := by
  have e₀ : φ.hom₀ = ψ.hom₀ := s₀.extend_unique (congrArg AffineTorsor.Hom.toAlgHom h₀)
  have e₁ : φ.hom₁ = ψ.hom₁ := s₁.extend_unique (congrArg AffineTorsor.Hom.toAlgHom h₁)
  have e : φ.homOverlap = ψ.homOverlap := T.ι₀.extend_unique (φ.comm₀.trans
    ((congrArg (fun u : AffineTorsor.Hom _ T.P₀ T'.P₀ ↦ T'.ι₀.toAlgHom.comp u.toAlgHom) e₀).trans
      ψ.comm₀.symm))
  exact Hom.ext (congrArg AffineTorsor.Hom.toAlgHom e₀) (congrArg AffineTorsor.Hom.toAlgHom e₁)
    (congrArg AffineTorsor.Hom.toAlgHom e)

/-- A composition of maps of families is known from the trivialisations. -/
theorem Hom.comp_apply_of_trivialisation {R'' : Type u} [CommRing R''] [Algebra k R'']
    {T'' : TwoChartTorsor H C R''} {f : R →ₐ[k] R'} {f' : R' →ₐ[k] R''} {f'' : R →ₐ[k] R''}
    (hf : f'' = f'.comp f) {φ : Hom f T T'} {φ' : Hom f' T' T''} {φ'' : Hom f'' T T''}
    (h₀ : φ'.hom₀.mapTrivialisation (φ.hom₀.mapTrivialisation s₀) = φ''.hom₀.mapTrivialisation s₀)
    (h₁ : φ'.hom₁.mapTrivialisation (φ.hom₁.mapTrivialisation s₁) =
      φ''.hom₁.mapTrivialisation s₁) :
    (∀ a, φ'.map₀ (φ.map₀ a) = φ''.map₀ a) ∧ ∀ a, φ'.map₁ (φ.map₁ a) = φ''.map₁ a := by
  subst hf
  have h : φ'.comp φ = φ'' := Hom.ext_of_trivialisation (s₀ := s₀) (s₁ := s₁)
    ((AffineTorsor.Hom.ext rfl).trans h₀) ((AffineTorsor.Hom.ext rfl).trans h₁)
  exact ⟨fun a ↦ DFunLike.congr_fun (congrArg Hom.map₀ h) a,
    fun a ↦ DFunLike.congr_fun (congrArg Hom.map₁ h) a⟩

end ClassicalLanglands.BunG.TwoChartTorsor
