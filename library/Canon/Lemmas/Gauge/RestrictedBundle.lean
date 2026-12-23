/-
The part of a smooth principal bundle over an open subset of the base.
-/
import Canon.Lemmas.Gauge.ConnectionPullback

/-!
# Restriction of principal bundles to open subsets

The part of a principal bundle over an open subset of the base is a principal bundle; it is smooth
when the whole bundle is, with the structure of an open subset on its total space.

## Main definitions and results

* `PrincipalBundle.restrict P U`: the part of the bundle over the open subset `U`.
* `PrincipalBundle.IsSmooth.restrict`: it is smooth.
* `PrincipalBundle.IsConnection.restrict`: the restriction of a connection is a connection.
-/

open Bundle MulOpposite Set TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

section Restrict

variable {G : Type*} [TopologicalSpace G] [Group G] {M : Type*} [TopologicalSpace M]
  (P : PrincipalBundle.{u} G M) (U : Opens M)

/-- The part of the total space over an open subset of the base. -/
abbrev over : Opens P.E := U.comap ⟨P.proj, P.continuous_proj⟩

/-- The action of the group on the part of the total space over a subset of the base. -/
@[reducible] def overMulAction : MulAction Gᵐᵒᵖ (P.over U) where
  smul g p := ⟨g • p.1, show P.proj (g • p.1) ∈ U by rw [P.proj_smul]; exact p.2⟩
  one_smul p := Subtype.ext (one_smul _ p.1)
  mul_smul g h p := Subtype.ext (mul_smul g h p.1)

/-- The part of a principal bundle over an open subset of the base. -/
@[reducible] def restrict : PrincipalBundle.{u} G U :=
  letI := P.overMulAction U
  { E := P.over U
    continuousSMul := ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk
      fun _ => _⟩
    proj := fun p => ⟨P.proj p, p.2⟩
    proj_smul := fun g p => Subtype.ext (P.proj_smul g p)
    exists_trivialization := fun b => by
      obtain ⟨e, hb, he⟩ := P.exists_trivialization b
      exact ⟨e.restrictPreimage ⟨b, b.2, hb⟩, hb, fun p hp g => he p hp g⟩ }

end Restrict

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

omit [LieGroup I ∞ G] in
/-- The restriction of a smooth principal bundle to an open subset of the base is smooth. -/
theorem IsSmooth.restrict (hP : P.IsSmooth IM I I') (U : Opens M) :
    (P.restrict U).IsSmooth IM I I' where
  contMDiff_proj := (ContMDiff.subtypeVal_comp_iff U _).1
    (hP.contMDiff_proj.comp contMDiff_subtype_val)
  exists_trivialization b := by
    obtain ⟨e, hb, he, hs, ht⟩ := hP.exists_trivialization b
    refine ⟨e.restrictPreimage ⟨b, b.2, hb⟩, hb, fun p hp g => he p hp g, ?_, ?_⟩
    · show ContMDiffOn I' (IM.prod I) ∞
        (fun p : P.over U => ((⟨P.proj p, p.2⟩ : U), (e p).2)) (Subtype.val ⁻¹' e.source)
      exact ((ContMDiff.subtypeVal_comp_iff U _).1
        (hP.contMDiff_proj.comp contMDiff_subtype_val)).contMDiffOn.prodMk
        (contMDiff_snd.comp_contMDiffOn (hs.comp contMDiff_subtype_val.contMDiffOn fun _ hp => hp))
    · intro x hx
      refine (ContMDiffWithinAt.subtypeVal_comp_iff (P.over U) _ _ _).1 ?_
      refine ((ht.comp (contMDiff_subtype_val.prodMap contMDiff_id).contMDiffOn
        fun _ hy => hy) x hx).congr (fun y hy => ?_) ?_
      · exact congrArg Subtype.val (dif_pos hy)
      · exact congrArg Subtype.val (dif_pos hx)
  contMDiff_smul := (ContMDiff.subtypeVal_comp_iff (P.over U) _).1
    (hP.contMDiff_smul.comp ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd))

/-- The restriction of a connection to the part of the bundle over an open subset of the base is a
connection. -/
theorem IsConnection.restrict {hP : P.IsSmooth IM I I'}
    {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} (hΘ : P.IsConnection I I' hP Θ)
    (U : Opens M) : (P.restrict U).IsConnection I I' (hP.restrict U) fun p : P.over U =>
      Θ p ∘L mfderiv I' I' (Subtype.val : P.over U → P.E) p :=
  isConnection_comp_mfderiv (hP.restrict U) contMDiff_subtype_val (fun _ _ => rfl) hΘ

end PrincipalBundle
