/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.HomotopyInvariance.Identification
import Canon.Lemmas.KTheory.HomotopyInvariance.MoritaComposite
import Canon.Lemmas.KTheory.HomotopyInvariance.MoritaThom
import Canon.Lemmas.KTheory.HomotopyInvariance.Slices

/-!
# The push-forward depends on the identification over the space only

The push-forward along a `K`-oriented map `f : X → Y` uses a Morita equivalence of two twistings on
the tubular neighbourhood of `X`.  It depends only on the restriction of this Morita equivalence to
`X`, and every Morita equivalence over `X` is such a restriction, up to the isomorphisms of twisted
`K`-groups.  So the push-forward belongs to a `K`-orientation and a Morita equivalence of the two
twistings over `X` itself.

## Main results

* `KTheory.KOrientation.pushforward_eq_of_restrict`: the restriction determines the push-forward.
* `KTheory.KOrientation.existsUnique_pushforward`: the push-forward of an identification over `X`.
-/

noncomputable section

open Topology FurtherNotions.TwistedDegree

namespace KTheory.KOrientation

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b)
  (σ : CompactOperatorBundle G X H₁ P₁) (τ : CompactOperatorBundle G Y H₂ P₂)

/-- The zero section of the tubular neighbourhood. -/
def zeroSection : EquivariantMap G X (Suspended G O.normal.Total a) :=
  ⟨⟨fun x => (O.normal.zeroAt x, .mk 0), O.normal.continuous_zeroAt.prodMk continuous_const⟩,
    fun g x => Prod.ext (O.normal.smul_zeroAt g x).symm rfl⟩

omit [ContinuousSMul G Y] in
/-- The zero section and the twisting of the source. -/
theorem isBundleMap_zeroSection : IsBundleMap σ (σ.pullback (O.normal.toBase a)) O.zeroSection.1
    fun p => ⟨(O.zeroSection.1 (σ.proj p), p), rfl⟩ where
  continuous_map := ((O.zeroSection.1.continuous.comp σ.continuous_proj).prodMk
    continuous_id).subtype_mk _
  proj_map _ := rfl
  map_act p u := Subtype.ext (Prod.ext (congrArg O.zeroSection.1 (σ.proj_act p u)) rfl)
  map_smul g p := Subtype.ext (Prod.ext ((congrArg O.zeroSection.1 (σ.proj_smul g p)).trans
    (O.zeroSection.2 g _)) rfl)

/-- The zero section and the twisting of the target. -/
theorem isBundleMap_zeroSection_target : IsBundleMap (τ.pullback f) (τ.pullback O.tubeToBase)
    O.zeroSection.1 fun q => ⟨(O.zeroSection.1 q.1.1, q.1.2), (O.tube_zeroAt q.1.1).trans q.2⟩ where
  continuous_map := ((O.zeroSection.1.continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext (O.zeroSection.2 g q.1.1) rfl)

variable {σ τ}

/-- The restriction to `X` of an identification of twistings on the tubular neighbourhood. -/
def restrict (θ : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase)) :
    MoritaEquivalence σ (τ.pullback f) :=
  θ.pullbackAlong (O.isBundleMap_zeroSection σ) (O.isBundleMap_zeroSection_target τ)

/-- The contraction of the tubular neighbourhood. -/
def contraction : EquivariantMap G
    (Suspended G O.normal.Total a × WithTrivialAction G unitInterval)
    (Suspended G O.normal.Total a) :=
  ⟨⟨fun z => (O.normal.scale z.2.out z.1.1, .mk ((z.2.out : ℝ) • z.1.2.out)), by
    have hs : Continuous fun z : Suspended G O.normal.Total a × WithTrivialAction G unitInterval =>
        (z.2.out : ℝ) := continuous_subtype_val.comp continuous_snd
    have hv : Continuous fun z : Suspended G O.normal.Total a × WithTrivialAction G unitInterval =>
        z.1.2.out := continuous_snd.comp continuous_fst
    have hsv := hs.smul hv
    exact (O.normal.continuous_scale.comp (hs.prodMk (continuous_fst.comp continuous_fst))).prodMk
      hsv⟩,
    fun g z => Prod.ext (O.normal.smul_scale g _ z.1.1).symm rfl⟩

omit [ContinuousSMul G Y] in
variable (σ) in
/-- The contraction and the twisting of the source. -/
theorem isBundleMap_contraction : IsBundleMap
    ((σ.pullback (O.normal.toBase a)).prodSpace (WithTrivialAction G unitInterval))
    (σ.pullback (O.normal.toBase a)) O.contraction.1
    fun p => ⟨(O.contraction.1 (p.1.1.1, p.2), p.1.1.2), p.1.2⟩ where
  continuous_map := ((O.contraction.1.continuous.comp ((continuous_fst.comp
    (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g p := Subtype.ext (Prod.ext (O.contraction.2 g (p.1.1.1, p.2)) rfl)

variable (τ) in
/-- The contraction and the twisting of the target. -/
theorem isBundleMap_contraction_target : IsBundleMap
    (τ.pullback (homotopyMap O.tubeHomotopy O.tubeHomotopy_smul)) (τ.pullback O.tubeToBase)
    O.contraction.1 fun q => ⟨(O.contraction.1 q.1.1, q.1.2), q.2⟩ where
  continuous_map := ((O.contraction.1.continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext (O.contraction.2 g q.1.1) rfl)

variable (τ) in
/-- The end of the contraction and the twisting of the target. -/
theorem isBundleMap_end : IsBundleMap (τ.pullback O.tubeToBase)
    ((τ.pullback (homotopyMap O.tubeHomotopy O.tubeHomotopy_smul)).along (.id G))
    (slice G (Suspended G O.normal.Total a) 1).1 fun q =>
      ⟨((q.1.1, .mk 1), q.1.2), (O.tubeHomotopy.apply_one q.1.1).trans q.2⟩ where
  continuous_map := (((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

variable (τ) in
/-- The twisting of the target over the projection of the tubular neighbourhood. -/
theorem isBundleMap_projToBase : IsBundleMap ((τ.pullback f).pullback (O.normal.toBase a)) τ
    O.projToBase.1 fun q => q.1.2.1.2 where
  continuous_map := continuous_snd.comp (continuous_subtype_val.comp
    (continuous_snd.comp continuous_subtype_val))
  proj_map q := q.1.2.2.symm.trans (congrArg f.1 q.2.symm)
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- The projection of the tubular neighbourhood to its zero section. -/
def toZero : EquivariantMap G (Suspended G O.normal.Total a) (Suspended G O.normal.Total a) :=
  ⟨O.zeroSection.1.comp (O.normal.toBase a).1, fun g v =>
    (congrArg O.zeroSection.1 ((O.normal.toBase a).2 g v)).trans (O.zeroSection.2 g _)⟩

omit [ContinuousSMul G Y] in
/-- The beginning of the contraction. -/
theorem contraction_zero (v : Suspended G O.normal.Total a) :
    O.contraction.1 (v, .mk 0) = O.toZero.1 v :=
  Prod.ext (O.normal.scale_zero v.1) (zero_smul ℝ v.2.out)

omit [ContinuousSMul G Y] in
/-- The end of the contraction. -/
theorem contraction_one (v : Suspended G O.normal.Total a) : O.contraction.1 (v, .mk 1) = v :=
  Prod.ext (O.normal.scale_one v.1) (one_smul ℝ v.2.out)

omit [ContinuousSMul G Y] in
variable (σ) in
/-- The projection to the zero section and the twisting of the source. -/
theorem isBundleMap_toZero : IsBundleMap (σ.pullback (O.normal.toBase a))
    (σ.pullback (O.normal.toBase a)) O.toZero.1
    fun q => ⟨(O.zeroSection.1 (σ.proj q.1.2), q.1.2), rfl⟩ where
  continuous_map := ((O.zeroSection.1.continuous.comp (σ.continuous_proj.comp (continuous_snd.comp
    continuous_subtype_val))).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map q := congrArg O.zeroSection.1 q.2.symm
  map_act q u := Subtype.ext (Prod.ext (congrArg O.zeroSection.1 (σ.proj_act q.1.2 u)) rfl)
  map_smul g q := Subtype.ext (Prod.ext ((congrArg O.zeroSection.1 (σ.proj_smul g q.1.2)).trans
    (O.zeroSection.2 g _)) rfl)

variable (τ) in
/-- The projection to the zero section and the twisting of the target. -/
theorem isBundleMap_toZero_target : IsBundleMap ((τ.pullback f).pullback (O.normal.toBase a))
    (τ.pullback O.tubeToBase) O.toZero.1 fun q => ⟨(O.zeroSection.1 q.1.2.1.1, q.1.2.1.2),
      (O.tube_zeroAt q.1.2.1.1).trans q.1.2.2⟩ where
  continuous_map := ((O.zeroSection.1.continuous.comp (continuous_fst.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
        continuous_subtype_val)))).subtype_mk _
  proj_map q := congrArg O.zeroSection.1 q.2.symm
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext (O.zeroSection.2 g q.1.2.1.1) rfl)

/-- The restriction to `X`, pulled back to the tubular neighbourhood. -/
theorem equiv_restrict_pullback
    (θ : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase)) :
    ((O.restrict θ).pullback (O.normal.toBase a)).equiv =
      (θ.pullbackAlong (O.isBundleMap_toZero σ) (O.isBundleMap_toZero_target τ)).equiv :=
  θ.equiv_pullbackAlong_pullbackAlong (O.isBundleMap_zeroSection σ)
    (O.isBundleMap_zeroSection_target τ) (σ.isBundleMap_pullback _)
    ((τ.pullback f).isBundleMap_pullback _) (O.isBundleMap_toZero σ) (O.isBundleMap_toZero_target τ)
    (fun _ => rfl) fun _ => rfl

/-- Identifications of twistings on the tubular neighbourhood whose restrictions to `X` agree on a
class agree on it. -/
theorem equiv_eq_of_restrict
    {θ θ' : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase)}
    {z : (σ.pullback (O.normal.toBase a)).twistedK}
    (h : ((O.restrict θ).pullback (O.normal.toBase a)).equiv z =
      ((O.restrict θ').pullback (O.normal.toBase a)).equiv z) : θ.equiv z = θ'.equiv z := by
  have : LocallyCompactSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin a))) :=
    inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin a)))
  have : SigmaCompactSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin a))) :=
    inferInstanceAs (SigmaCompactSpace (EuclideanSpace ℝ (Fin a)))
  rw [O.equiv_restrict_pullback, O.equiv_restrict_pullback] at h
  exact MoritaEquivalence.equiv_eq_of_contraction (O.isBundleMap_contraction σ)
    (O.isBundleMap_contraction_target τ)
    (isBundleMap_start O.tubeHomotopy O.tubeHomotopy_smul (O.isBundleMap_projToBase τ))
    (injective_twistedMap_start τ O.tubeHomotopy O.tubeHomotopy_smul (O.isBundleMap_projToBase τ))
    (O.isBundleMap_end τ) (fun q => Subtype.ext (Prod.ext (O.contraction_one q.1.1) rfl))
    (fun q => Subtype.ext (Prod.ext (O.contraction_one q.1.1) rfl)) (O.isBundleMap_toZero σ)
    (O.isBundleMap_toZero_target τ)
    (fun q => Subtype.ext (Prod.ext ((O.contraction_zero q.1.1).trans
      (congrArg O.zeroSection.1 q.2)) rfl))
    (fun q => Subtype.ext (Prod.ext ((O.contraction_zero q.1.1).trans
      (congrArg O.zeroSection.1 q.2)) rfl)) h

variable [T2Space Y]

/-- **The push-forward depends on the identification of the twistings over `X` only.** -/
theorem pushforward_eq_of_restrict
    {θ θ' : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase)}
    (h : ((O.restrict θ).pullback
        (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv =
      ((O.restrict θ').pullback
        (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv) :
    O.pushforward σ τ θ = O.pushforward σ τ θ' := by
  have h₁ (x : σ.TwistedKDegree a) :
      θ.equiv (O.normal.thomHom a σ x) = θ'.equiv (O.normal.thomHom a σ x) :=
    O.equiv_eq_of_restrict (O.normal.equiv_thomHom_congr a h x)
  have h₂ : θ.equiv.toAddMonoidHom.comp (O.normal.thomHom a σ) =
      θ'.equiv.toAddMonoidHom.comp (O.normal.thomHom a σ) := by
    refine AddMonoidHom.ext fun x => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    exact h₁ x
  unfold KOrientation.pushforward
  congr 2

omit [T2Space Y] in
variable (τ) in
/-- The pull-back along the projection of the tubular neighbourhood, over `X`. -/
theorem isBundleMap_toBase_target : IsBundleMap (τ.pullback O.projToBase) (τ.pullback f)
    (O.normal.toBase a).1 fun q => ⟨((O.normal.toBase a).1 q.1.1, q.1.2), q.2⟩ where
  continuous_map := (((O.normal.toBase a).1.continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext ((O.normal.toBase a).2 g q.1.1) rfl)

omit [T2Space Y] in
variable (τ) in
/-- The zero section and the pull-back along the projection of the tubular neighbourhood. -/
theorem isBundleMap_zeroSection_projToBase : IsBundleMap (τ.pullback f) (τ.pullback O.projToBase)
    O.zeroSection.1 fun q => ⟨(O.zeroSection.1 q.1.1, q.1.2), q.2⟩ where
  continuous_map := ((O.zeroSection.1.continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext (O.zeroSection.2 g q.1.1) rfl)

omit [T2Space Y] in
/-- **Every identification of the twistings over `X` is the restriction** of one on the tubular
neighbourhood, up to the isomorphism of twisted `K`-groups. -/
theorem exists_restrict_eq (e : MoritaEquivalence σ (τ.pullback f)) :
    ∃ θ : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase),
      ((O.restrict θ).pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv =
        (e.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv := by
  have : LocallyCompactSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin a))) :=
    inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin a)))
  have : SigmaCompactSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin a))) :=
    inferInstanceAs (SigmaCompactSpace (EuclideanSpace ℝ (Fin a)))
  obtain ⟨e₀⟩ := τ.nonempty_moritaEquivalence_pullback_of_homotopy O.tubeHomotopy
    O.tubeHomotopy_smul
  obtain ⟨θ, hθ⟩ := MoritaEquivalence.exists_equiv_restrict_eq (σ.isBundleMap_pullback _)
    (O.isBundleMap_toBase_target τ) (O.isBundleMap_zeroSection σ)
    (O.isBundleMap_zeroSection_projToBase τ) (O.isBundleMap_zeroSection_target τ) (fun _ => rfl)
    (fun _ => rfl) e₀ e
  exact ⟨θ, hθ _ _⟩

/-- **The push-forward belongs to an identification of the twistings over `X`.**  Every Morita
equivalence `e` of `σ` and `f^*τ` over `X` comes from identifications of the two twistings on the
tubular neighbourhood, and all of them have one push-forward. -/
theorem existsUnique_pushforward (e : MoritaEquivalence σ (τ.pullback f)) :
    ∃! F : σ.TwistedKDegree a →+ τ.TwistedKDegree b,
      ∃ θ : MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase),
        ((O.restrict θ).pullback
            (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv =
          (e.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv ∧
        O.pushforward σ τ θ = F := by
  obtain ⟨θ, hθ⟩ := O.exists_restrict_eq e
  refine ⟨O.pushforward σ τ θ, ⟨θ, hθ, rfl⟩, ?_⟩
  rintro _ ⟨θ', h', rfl⟩
  exact O.pushforward_eq_of_restrict (h'.trans hθ.symm)

end KTheory.KOrientation
