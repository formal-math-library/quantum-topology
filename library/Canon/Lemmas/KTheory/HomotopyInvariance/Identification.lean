/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.PushPull
import Canon.Lemmas.KTheory.HomotopyInvariance.Pullback
import Canon.Lemmas.KTheory.HomotopyInvariance.Scaling
import Canon.Lemmas.KTheory.PushForward.MoritaPullback
import Canon.Lemmas.KTheory.PushForward.MoritaRelation

/-!
# Identifications of twistings over the middle space of a correspondence

An identification of the two twistings of a correspondence is a Morita equivalence on the tubular
neighbourhood of a `K`-orientation.  The tubular neighbourhood contracts to the middle space, and
twistings pulled back along homotopic maps are Morita equivalent.  So the two twistings are
identified exactly when their pull-backs to the middle space are Morita equivalent.

## Main results

* `KTheory.KOrientation.nonempty_identification_iff`: this equivalence.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

namespace KOrientation

variable {G K X Y Z H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b)

/-- The map that the projection of the tubular neighbourhood to `X` and `f` give. -/
def projToBase : EquivariantMap G (Suspended G O.normal.Total a) Y :=
  ⟨f.1.comp (O.normal.toBase a).1, fun g v =>
    (congrArg f.1 ((O.normal.toBase a).2 g v)).trans (f.2 g _)⟩

/-- **The tubular neighbourhood contracts to `X`.** -/
def tubeHomotopy : O.projToBase.1.Homotopy O.tubeToBase.1 where
  toFun z := O.tubeToBase.1 (O.normal.scale z.1 z.2.1, .mk ((z.1 : ℝ) • z.2.2.out))
  continuous_toFun := by
    have hs : Continuous fun z : unitInterval × Suspended G O.normal.Total a => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous fun z : unitInterval × Suspended G O.normal.Total a => z.2.2.out :=
      continuous_snd.snd
    have hsv := hs.smul hv
    exact O.tubeToBase.1.continuous.comp ((O.normal.continuous_scale.comp
      (hs.prodMk continuous_snd.fst)).prodMk hsv)
  map_zero_left v := (congrArg O.tubeToBase.1 (Prod.ext (O.normal.scale_zero v.1)
    (zero_smul ℝ v.2.out))).trans (O.tube_zeroAt v.1.1)
  map_one_left v :=
    congrArg O.tubeToBase.1 (Prod.ext (O.normal.scale_one v.1) (one_smul ℝ v.2.out))

/-- The homotopy is equivariant. -/
theorem tubeHomotopy_smul (g : G) (t : unitInterval) (v : Suspended G O.normal.Total a) :
    O.tubeHomotopy (t, g • v) = g • O.tubeHomotopy (t, v) := by
  have h : ((O.normal.scale t (g • v).1, .mk ((t : ℝ) • (g • v).2.out)) :
      Suspended G O.normal.Total a) = g • (O.normal.scale t v.1, .mk ((t : ℝ) • v.2.out)) :=
    Prod.ext (O.normal.smul_scale g t v.1).symm rfl
  exact (congrArg O.tubeToBase.1 h).trans (O.tubeToBase.2 g _)

variable [ContinuousSMul G Y] [TopologicalSpace Z] [MulAction K Z] [ContinuousSMul K Z]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction K P₁] [TopologicalSpace P₂] [MulAction G P₂] {φ : G →ₜ* K}

/-- **The twistings of a correspondence are identified exactly when their pull-backs to the middle
space are Morita equivalent.** -/
theorem nonempty_identification_iff (h : EquivariantMap G X (Along φ Z))
    (σ : CompactOperatorBundle K Z H₁ P₁) (τ : CompactOperatorBundle G Y H₂ P₂) :
    Nonempty (O.Identification h σ τ) ↔
      Nonempty (MoritaEquivalence ((σ.along φ).pullback h) (τ.pullback f)) := by
  constructor
  · rintro ⟨θ⟩
    let s : EquivariantMap G X (Suspended G O.normal.Total a) :=
      ⟨⟨fun x => (O.normal.zeroAt x, .mk 0),
        (O.normal.continuous_zeroAt).prodMk continuous_const⟩,
          fun g x => Prod.ext (O.normal.smul_zeroAt g x).symm rfl⟩
    exact ⟨MoritaEquivalence.pullbackAlong θ (f := s)
      (F := fun p => ⟨(s.1 p.1.1, p), rfl⟩)
      (F₂ := fun q => ⟨(s.1 q.1.1, q.1.2), (O.tube_zeroAt q.1.1).trans q.2⟩)
      { continuous_map := ((s.1.continuous.comp
          (continuous_fst.comp continuous_subtype_val)).prodMk continuous_id).subtype_mk _
        proj_map := fun _ => rfl
        map_act := fun _ _ => rfl
        map_smul := fun g p => Subtype.ext (Prod.ext (s.2 g p.1.1) rfl) }
      { continuous_map := ((s.1.continuous.comp (continuous_fst.comp
          continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
        proj_map := fun _ => rfl
        map_act := fun _ _ => rfl
        map_smul := fun g q => Subtype.ext (Prod.ext (s.2 g q.1.1) rfl) }⟩
  · rintro ⟨e⟩
    have : LocallyCompactSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin a))) :=
      inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin a)))
    have : SigmaCompactSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin a))) :=
      inferInstanceAs (SigmaCompactSpace (EuclideanSpace ℝ (Fin a)))
    obtain ⟨e'⟩ := τ.nonempty_moritaEquivalence_pullback_of_homotopy O.tubeHomotopy
      O.tubeHomotopy_smul
    exact (e.pullbackAlong (f := O.normal.toBase a) (F := fun p => p.1.2)
      (F₂ := fun q => ⟨((O.normal.toBase a).1 q.1.1, q.1.2), q.2⟩)
      { continuous_map := continuous_snd.comp continuous_subtype_val
        proj_map := fun q => q.2.symm
        map_act := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
      { continuous_map := (((O.normal.toBase a).1.continuous.comp (continuous_fst.comp
          continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
        proj_map := fun _ => rfl
        map_act := fun _ _ => rfl
        map_smul := fun g q => Subtype.ext (Prod.ext ((O.normal.toBase a).2 g q.1.1) rfl) }
      ).nonempty_trans e'

end KOrientation

end KTheory
