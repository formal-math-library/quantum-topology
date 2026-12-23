/-
Systems of orientations restricted to a crossed section.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedReframe
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedSum
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Restriction

/-!
# Orientations in a crossed section

The operator of a strip in a crossed section is, in the manifold, the same operator with an
invertible one added, so framings of the one are framings of the other with the same signs.  The
signs that a system of orientations of the manifold gives to them form a system for the section.

## Main results

* `SeidelSmith.IsCrossedSection.isFraming_liftBorder`: framings in the manifold.
* `SeidelSmith.IsCrossedSection.exists_isRestriction`: the system for the section.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open SingularInstanton
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith.IsCrossedSection

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}
  (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
include h

/-- **Framings in a crossed section are framings in the manifold.** -/
theorem isFraming_liftBorder {r : StripRep d Z} {b : StripBorder d}
    (hb : b.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d)) :
    (liftBorder e b).IsFraming ((crossedRep e c j N r).operator J) (stripSections m)
      (stripTargets m) (stripForms m) := by
  rw [operator_eq_fieldOperator] at hb ⊢
  exact FarFloer.Signs.isFraming_liftBorder e h.isGeneric (fun p hp => h.lead_crossedRep r hp)
    (fun _ _ => rfl) hb

/-- Their relative signs are the same. -/
theorem relSign_liftBorder {r : StripRep d Z} {b b' : StripBorder d}
    (hb : b.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d)) :
    relSign ((crossedRep e c j N r).operator J) (stripSections m) (stripTargets m) (stripForms m)
        (liftBorder e b) (liftBorder e b') =
      relSign (r.operator J') (stripSections d) (stripTargets d) (stripForms d) b b' := by
  rw [operator_eq_fieldOperator] at hb hb'
  rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
  exact FarFloer.Signs.relSign_liftBorder e h.isGeneric (fun p hp => h.lead_crossedRep r hp)
    (fun _ _ => rfl) hb hb'

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z]

/-- **A system of orientations restricts to a crossed section.** -/
theorem exists_isRestriction (hJ : J ∈ 𝒥) (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J)
    (o : CoherentOrientation 𝒥 Tα Tβ) : ∃ o', h.IsRestriction o o' := by
  refine ⟨{
    sign := fun x y φ _ r b => o.sign (x := h.point x) (y := h.point y)
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J (crossedRep e c j N r) (liftBorder e b)
    sign_eq_one_or := ?_
    sign_mul_relSign := ?_
    sign_transport := ?_
    sign_reframe := ?_
    sign_glue := ?_
    sign_sphereSum := ?_ }, fun x y φ r b => rfl⟩
  · rintro x y φ _ r b rfl hr hb
    exact o.sign_eq_one_or (x := h.point x) (y := h.point y) _ J _ _ hJ (h.isOver_crossedRep hr)
      (h.isFraming_liftBorder hb)
  · rintro x y φ _ r b b' rfl hr hb hb'
    rw [← h.relSign_liftBorder hb hb']
    exact o.sign_mul_relSign (x := h.point x) (y := h.point y) _ J _ _ _ hJ
      (h.isOver_crossedRep hr) (h.isFraming_liftBorder hb) (h.isFraming_liftBorder hb')
  · intro x y φ K r b b' σ hK _ hr hb hb' hσ
    have hKJ : ∀ τ ∈ Icc (0 : ℝ) 1, K τ = J' := fun τ hτ => (hK τ hτ).1
    rw [hKJ 0 (left_mem_Icc.2 zero_le_one)] at hb
    rw [hKJ 1 (right_mem_Icc.2 zero_le_one)] at hb'
    refine o.sign_transport (x := h.point x) (y := h.point y) _ (fun _ => J)
      (fun τ => crossedRep e c j N (r τ)) _ _ σ
      (fun τ hτ => ⟨hJ, h.isOver_crossedRep (hK τ hτ).2⟩) continuousOn_const
      (h.isContinuousFamily_crossedRep hr fun τ hτ => (hK τ hτ).2) (h.isFraming_liftBorder hb)
      (h.isFraming_liftBorder hb') ?_
    simp only [operator_eq_fieldOperator] at hσ hb hb' ⊢
    refine transportSign_liftBorder e h.isGeneric
      (A := fun τ => lead (r τ) (K τ)) (B := fun τ => (r τ).potential)
      (fun τ hτ p hp => ?_) (fun _ _ _ _ => rfl) ?_ ?_ hσ
    · rw [hKJ τ hτ]
      exact h.lead_crossedRep (r τ) hp
    · rwa [hKJ 0 (left_mem_Icc.2 zero_le_one)]
    · rwa [hKJ 1 (right_mem_Icc.2 zero_le_one)]
  · rintro x y φ _ r q b rfl hr hq hm hop hb
    rw [h.liftBorder_transport_reframe hm hb]
    exact o.sign_reframe (x := h.point x) (y := h.point y) _ J (crossedRep e c j N r)
      (crossedRep e c j N q.1, q.2) _ hJ (h.isOver_crossedRep hr) (h.isOver_crossedRep hq)
      (fun p hp => congrArg j (hm p hp))
      (fun ξ hξ p hp => h.operator_reframe_crossedRep hr hq hm hop hξ hp)
      (h.isFraming_liftBorder hb)
  · rintro x y z φ φ' _ r r' b b' R rfl hr hr' hst hst' hseam hb hb'
    have hseam' : ∀ s ∈ Icc (0 : ℝ) 1, (crossedRep e c j N r).frame (s, |R|) =
        (crossedRep e c j N r').frame (s, -|R|) := fun s hs => by
      show (crossedFrame e j N (r.map (s, |R|))).comp (blockMap e (r.frame (s, |R|)) _) =
        (crossedFrame e j N (r'.map (s, -|R|))).comp (blockMap e (r'.frame (s, -|R|)) _)
      rw [(eq_at_seam hr hr' hst hst' hseam hs le_rfl le_rfl).1, hseam s hs]
    obtain ⟨T₀, hT₀⟩ := o.sign_glue (x := h.point x) (y := h.point y) (z := h.point z)
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) (crossedClass h.mapsTo_fst h.mapsTo_snd φ') J
      (crossedRep e c j N r) (crossedRep e c j N r') (liftBorder e b) (liftBorder e b') R hJ
      (h.isOver_crossedRep hr) (h.isOver_crossedRep hr') (isStaticBeyond_crossedRep hst)
      (isStaticBeyond_crossedRep hst') hseam' (h.isFraming_liftBorder hb)
      (h.isFraming_liftBorder hb')
    refine ⟨T₀, fun T hT ψ hψ => ?_⟩
    have h1 := hT₀ T hT _ (crossedRep_glue (e := e) (c := c) (j := j) (N := N) r r' T ▸
      h.isOver_crossedRep hψ)
    rw [← crossedRep_glue, ← liftBorder_transport e (o := stripShift (-T)) (b := stripShift T)
      (o' := stripShift (-T)) (b' := stripShift T) (fun _ => rfl) (fun _ => rfl),
      ← liftBorder_transport e (o := stripShift T) (b := stripShift (-T)) (o' := stripShift T)
      (b' := stripShift (-T)) (fun _ => rfl) (fun _ => rfl), ← liftBorder_append,
      gluingSign_eq_pow fun hm => IsFraming.even_of_dim_zero hm (isLinearMap_fieldOperator _ _)
        (operator_eq_fieldOperator (crossedRep e c j N r') J ▸ h.isFraming_liftBorder hb')] at h1
    rw [gluingSign_eq_pow fun hd => IsFraming.even_of_dim_zero hd (isLinearMap_fieldOperator _ _)
      (operator_eq_fieldOperator r' _ ▸ hb')]
    exact h1
  · rintro x y φ φ' _ r r' b k M p v Q rfl hr hr' hS hQ hb hb'
    have h1 := h.isFraming_liftBorder hb'
    have h2 := liftBorder_sphereSumBorder e b M 1 Q p v
    rw [h2] at h1 ⊢
    exact o.sign_sphereSum (x := h.point x) (y := h.point y)
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) (crossedClass h.mapsTo_fst h.mapsTo_snd φ') J
      (crossedRep e c j N r) (crossedRep e c j N r') (liftBorder e b) k _ p _
      (fun u => Q (projSection e u)) hJ (h.isOver_crossedRep hr) (h.isOver_crossedRep hr')
      (h.isSphereSum_crossedRep hJa hS) (fun ξ hξ => by
        refine (congrArg Q (funext fun q => fst_blockMap _ _ _ _)).trans (hQ _ ?_)
        exact comp_mem_stripSections e.fst (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hξ)
      (h.isFraming_liftBorder hb) h1

end SeidelSmith.IsCrossedSection
