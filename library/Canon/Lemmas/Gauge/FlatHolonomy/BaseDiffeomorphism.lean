/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.Gauge.FlatHolonomy.Holonomy

/-!
# Flat connections carried along a diffeomorphism of the base

A diffeomorphism `f` of manifolds carries a flat connection along: the total space stays, and `f`
follows its projection.  The holonomy round a loop is then that round its inverse image.

## Main definition

* `FlatConnection.FlatBundle.mapBase`: the flat connection carried along a diffeomorphism.

## Main result

* `FlatConnection.FlatBundle.hasHolonomy_mapBase_iff`: its holonomy.
-/

open Bundle MulOpposite PrincipalBundle Set
open CharacterVariety (HomConj)
open scoped Manifold ContDiff

universe u w

noncomputable section

namespace PrincipalBundle

/-- A trivialisation followed by a homeomorphism of the base. -/
def _root_.Bundle.Trivialization.mapBase {F Z B B' : Type*} [TopologicalSpace F]
    [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace B'] {proj : Z → B}
    (e : Trivialization F proj) (f : B ≃ₜ B') : Trivialization F fun z => f (proj z) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.transHomeomorph (f.prodCongr (.refl F))
  baseSet := f.symm ⁻¹' e.baseSet
  open_baseSet := e.open_baseSet.preimage f.symm.continuous
  source_eq := e.source_eq.trans (by ext; simp)
  target_eq := (congrArg (_ ⁻¹' ·) e.target_eq).trans (by ext; simp)
  proj_toFun p hp := congrArg f (e.proj_toFun p hp)

/-- The principal bundle carried along a homeomorphism of the base. -/
@[reducible] def mapBase {G M N : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]
    [TopologicalSpace N] (P : PrincipalBundle.{u} G M) (f : M ≃ₜ N) : PrincipalBundle.{u} G N where
  E := P.E
  proj p := f (P.proj p)
  proj_smul g p := congrArg f (P.proj_smul g p)
  exists_trivialization b := by
    obtain ⟨e, hb, he⟩ := P.exists_trivialization (f.symm b)
    exact ⟨e.mapBase f, hb, he⟩

end PrincipalBundle

namespace FlatConnection.FlatBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [TopologicalSpace N] [ChartedSpace HM N] [IsManifold IM ∞ N]

/-- **A flat connection carried along a diffeomorphism** `f` of the base. -/
def mapBase (X : FlatBundle.{w} IM I G M) (f : M ≃ₘ⟮IM, IM⟯ N) : FlatBundle.{w} IM I G N where
  bundle := X.bundle.mapBase f.toHomeomorph
  chartedSpace := X.chartedSpace
  isManifold := X.isManifold
  isSmooth :=
    { contMDiff_proj := f.contMDiff.comp X.isSmooth.contMDiff_proj
      exists_trivialization := fun b => by
        obtain ⟨e, hb, he, hs, ht⟩ := X.isSmooth.exists_trivialization (f.symm b)
        refine ⟨e.mapBase f.toHomeomorph, hb, he, ?_, ?_⟩
        · exact (f.contMDiff.prodMap contMDiff_id).comp_contMDiffOn hs
        · exact ht.comp (f.symm.contMDiff.prodMap contMDiff_id).contMDiffOn fun x hx => hx
      contMDiff_smul := X.isSmooth.contMDiff_smul }
  form := X.form
  isFlat := ⟨⟨X.isFlat.1.contMDiff, X.isFlat.1.equivariant, X.isFlat.1.vertical⟩, X.isFlat.2⟩

end FlatConnection.FlatBundle

namespace FlatConnection.FlatBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.NoCorners]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {x : M} (X : FlatBundle.{w} IM I G M)

/-- **The holonomy of a flat connection carried along** the diffeomorphism `f`: the automorphism
that `f` induces through a path `γ` from `f x` to `x` carries it to the holonomy of the
connection. -/
theorem hasHolonomy_mapBase_iff (f : M ≃ₘ⟮IM, IM⟯ M) (γ : Path (f.toHomeomorph x) x)
    {φ : FundamentalGroup.Concat M x →* G} : (X.mapBase f).HasHolonomy x φ ↔
      X.HasHolonomy x (φ.comp (f.toHomeomorph.mulAutFundamentalGroup γ).toMonoidHom) := by
  obtain ⟨q, τ, hq, hτ⟩ := X.exists_transport
  have hq' (y : M) : (X.mapBase f).bundle.proj (q (f.symm y)) = y :=
    (congrArg f (hq _)).trans (f.apply_symm_apply y)
  have hτ' : IsFlatTransport IM (IM.prod I) (P := (X.mapBase f).bundle) X.form
      (fun y => q (f.symm y)) (τ.comap (f.symm.toHomeomorph : C(M, M))) := by
    intro U s hs g hg a b δ hδ
    have hs' : IsHorizontalSection IM (IM.prod I) (P := X.bundle) X.form (f ⁻¹' U) (s ∘ f) := by
      refine ⟨hs.1.preimage f.continuous, hs.2.1.comp f.contMDiff.contMDiffOn fun _ hy => hy,
        fun y hy => f.injective (hs.2.2.1 (f y) hy), fun y hy v => ?_⟩
      have e := mfderiv_comp_apply_of_eq (g := s) (f := f) y
        ((hs.2.1.contMDiffAt (hs.1.mem_nhds hy)).mdifferentiableAt (by simp))
        (f.contMDiff.mdifferentiableAt (by simp)) rfl v
      exact (congrArg (X.form (s (f y))) e).trans (hs.2.2.2 (f y) hy _)
    have h := hτ hs' (g ∘ f) (fun y hy => by
      have h := hg (f y) hy
      simp only [f.symm_apply_apply] at h
      exact h) (δ.map f.symm.continuous) fun t =>
        show f (f.symm (δ t)) ∈ U from (f.apply_symm_apply (δ t)).symm ▸ hδ t
    simp only [Function.comp_apply, f.apply_symm_apply] at h
    exact h
  let A := f.toHomeomorph.mulAutFundamentalGroup γ
  let τ' := τ.comap (f.symm.toHomeomorph : C(M, M))
  have key : HomConj.mk ((τ'.loopHom x).comp A.toMonoidHom) = HomConj.mk (τ.loopHom x) := by
    refine Quotient.sound ⟨τ.toFun (γ.map f.symm.continuous), MonoidHom.ext fun z => ?_⟩
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective z.unop
    obtain rfl : FundamentalGroup.Concat.mk a = z := congrArg op ha
    have h : τ'.loopHom x (A (FundamentalGroup.Concat.mk a)) =
        (τ.toFun (γ.map f.symm.continuous))⁻¹ *
          (τ.toFun a * τ.toFun (γ.map f.symm.continuous)) := by
      refine (congrArg _ (Homeomorph.mulAutFundamentalGroup_concatMk _ γ a)).trans
        ((τ'.map_trans _ _).trans ?_)
      rw [PathTransport.map_trans, PathTransport.toFun_symm]
      exact congrArg₂ _ rfl (congrArg (· * _) (τ.toFun_congr _ _ fun t => f.symm_apply_apply (a t)))
    show τ.toFun a = _ * τ'.loopHom x (A (FundamentalGroup.Concat.mk a)) * _
    rw [h]
    group
  rw [hasHolonomy_iff_homConj_eq hq hτ, hasHolonomy_iff_homConj_eq hq' hτ', ← key]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, hl⟩ := Quotient.exact h
    exact Quotient.sound ⟨l, congrArg (·.comp A.toMonoidHom) hl⟩
  · obtain ⟨l, hl⟩ := Quotient.exact h
    refine Quotient.sound ⟨l, MonoidHom.ext fun z => ?_⟩
    obtain ⟨y, rfl⟩ := A.surjective z
    exact DFunLike.congr_fun hl y

end FlatConnection.FlatBundle
