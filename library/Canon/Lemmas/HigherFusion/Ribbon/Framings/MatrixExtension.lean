import Canon.Lemmas.HigherFusion.Ribbon.Framings.Projection
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Unfolded
import Mathlib.Analysis.Complex.Tietze

/-!
# Matrices of maps of tangent vectors

A continuous map that takes the tangent spaces of a family of manifolds with walls linearly to `ℝ³`
is given by a continuous family of matrices, which may be prescribed on a closed set.  The
derivatives of a smooth map along the manifolds give such maps.

## Main results

* `HigherFusion.WalledFamily.IsManifold.exists_matrix_extension`
* `HigherFusion.WalledFamily.IsSmoothMap.exists_isTangentMap`
-/

open Set Topology TopologicalSpace
open scoped Matrix

noncomputable section

namespace HigherFusion.WalledFamily

variable {Q : ParameterSpace} {W W' : WalledFamily Q} {B C : Set Q.Point}
  {φ : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ}

/-- Matrices on a closed set that give a continuous map of the tangent vectors extend to a
continuous family of matrices that gives this map. -/
theorem IsManifold.exists_matrix_extension (hW : W.IsManifold B) (hφ : W.IsTangentMap φ)
    {S : Set (Q.Points W.dim)} (hS : IsClosed S) {M : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ}
    (hM : ContinuousOn M (W.space ∩ S)) (h : ∀ x ∈ W.tangents, x.1 ∈ S → M x.1 *ᵥ x.2 = φ x) :
    ∃ M' : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ, ContinuousOn M' W.space ∧
      (∀ w ∈ W.space, w ∈ S → M' w = M w) ∧ ∀ x ∈ W.tangents, M' x.1 *ᵥ x.2 = φ x := by
  classical
  have : MetrizableSpace Q.Point := (Function.LeftInverse.isEmbedding Q.retract_vec
    Q.continuous_retract Q.continuous_vec).metrizableSpace
  have := TietzeExtension.of_tvs ℝ (E := Matrix (Fin 3) (Fin W.dim) ℝ)
  obtain ⟨p, hp, hpT⟩ := hW.exists_projection
  obtain ⟨E, hE⟩ := ContinuousMap.exists_restrict_eq
    (hS.preimage (continuous_subtype_val (p := (· ∈ W.space))))
    ⟨fun w => M w.1.1, hM.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun w => ⟨w.1.2, w.2⟩⟩
  choose A hA using hφ.exists_matrix
  -- the extension `E` is corrected on the tangent spaces
  let E' (w : Q.Points W.dim) : Matrix (Fin 3) (Fin W.dim) ℝ :=
    if hw : w ∈ W.space then E ⟨w, hw⟩ else 0
  have hE' {w : Q.Points W.dim} (hw : w ∈ W.space) : E' w = E ⟨w, hw⟩ := dif_pos hw
  have hE'c : ContinuousOn E' W.space := continuousOn_iff_continuous_domRestrict.2 <|
    E.continuous.congr fun w => (hE' w.2).symm
  have hm {a b c : ℕ} : Continuous fun z : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ =>
    z.1 * z.2 := continuous_fst.matrix_mul continuous_snd
  refine ⟨fun w => A w * p w + (E' w - E' w * p w), ?_, fun w hw hwS => ?_, fun x hx => ?_⟩
  · refine ContinuousOn.add ?_ (hE'c.sub (hm.comp_continuousOn (hE'c.prodMk hp)))
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => ?_
    have hT (w : Q.Points W.dim) (hw : w ∈ W.space) : (w, (p w).col k) ∈ W.tangents :=
      ⟨hw, by simpa using (hpT w hw).2.2 (Pi.single k 1)⟩
    exact ((continuous_apply i).comp_continuousOn (hφ.continuousOn.comp (continuousOn_id.prodMk
      (continuousOn_pi.2 fun l => (continuous_apply_apply l k).comp_continuousOn hp)) hT)).congr
        fun w hw => (congrFun (hA w _ (hT w hw)) i).symm
  · have e : E' w = M w := (hE' hw).trans (DFunLike.congr_fun hE ⟨⟨w, hw⟩, hwS⟩)
    have e' : A w * p w = M w * p w := Matrix.toLin'.injective (LinearMap.ext fun u => by
      have hT : (w, p w *ᵥ u) ∈ W.tangents := ⟨hw, (hpT w hw).2.2 u⟩
      simpa using (hA w _ hT).symm.trans (h _ hT hwS).symm)
    change A w * p w + (E' w - E' w * p w) = M w
    rw [e, e', add_sub_cancel]
  · rw [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      (hpT x.1 hx.1).2.1 x.2 hx.2, sub_self, add_zero]
    exact (hA x.1 x.2 hx).symm

/-- The derivatives of a smooth map along the manifolds, followed by continuous families of
matrices, are a continuous map of the tangent vectors. -/
theorem IsSmoothMap.exists_isTangentMap {f : Q.Points W.dim → Fin W'.dim → ℝ}
    (hf : W.IsSmoothMap W' id C f) (hC : ∀ w ∈ W.space, w.2 ∈ C)
    {N : Q.Points W'.dim → Matrix (Fin 3) (Fin W'.dim) ℝ} (hN : ContinuousOn N W'.space)
    {J : Q.Points W.dim → Matrix (Fin 3) (Fin 3) ℝ} (hJ : ContinuousOn J W.space) :
    ∃ φ, W.IsTangentMap φ ∧ ∀ x ∈ W.tangents,
      ∀ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ),
        HasFDerivWithinAt (fun y => f (y, x.1.2)) L {y | (y, x.1.2) ∈ W.space} x.1.1 →
          φ x = J x.1 *ᵥ (N (f x.1, x.1.2) *ᵥ L x.2) := by
  have hex (w : Q.Points W.dim) : ∃ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ), w ∈ W.space →
      HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1 := by
    by_cases hw : w ∈ W.space
    · obtain ⟨O, hO, L, -, hL⟩ := hf.exists_hasFDerivWithinAt hw (hC w hw)
      exact ⟨L w, fun _ => hL w ⟨⟨hw, hC w hw⟩, mem_of_mem_nhds hO⟩⟩
    · exact ⟨0, (absurd · hw)⟩
  choose D hD using hex
  have hDL {x : Q.Points W.dim × (Fin W.dim → ℝ)} (hx : x ∈ W.tangents)
      {L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ)}
      (hL : HasFDerivWithinAt (fun y => f (y, x.1.2)) L {y | (y, x.1.2) ∈ W.space} x.1.1) :
      D x.1 x.2 = L x.2 := (hD x.1 hx.1).unique_on hL hx.2
  have hv {m n : ℕ} : Continuous fun z : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) => z.1 *ᵥ z.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have hfc : ContinuousOn (fun w : Q.Points W.dim => ((f w, w.2) : Q.Points W'.dim)) W.space :=
    (hf.continuousOn_map.mono fun z hz => ⟨hz, hC z hz⟩).prodMk continuousOn_snd
  have hm : MapsTo Prod.fst W.tangents W.space := fun x hx => hx.1
  refine ⟨W.tangents.indicator fun x => J x.1 *ᵥ (N (f x.1, x.1.2) *ᵥ D x.1 x.2),
    ⟨fun x hx => indicator_of_notMem hx _, ?_, fun w => ⟨J w * N (f w, w.2) *
      LinearMap.toMatrix' (D w).toLinearMap, fun v hv => ?_⟩⟩, fun x hx L hL => ?_⟩
  · refine ContinuousOn.congr ?_ fun x hx => indicator_of_mem hx _
    refine hv.comp_continuousOn ((hJ.comp continuousOn_fst hm).prodMk (hv.comp_continuousOn
      ((hN.comp (hfc.comp continuousOn_fst hm) fun x hx =>
        hf.mapsTo x.1 hx.1 (hC x.1 hx.1)).prodMk fun x hx => ?_)))
    obtain ⟨O, hO, L, hLc, hL⟩ := hf.exists_hasFDerivWithinAt hx.1 (hC x.1 hx.1)
    have hO' : MapsTo Prod.fst (W.tangents ∩ Prod.fst ⁻¹' O) ({z ∈ W.space | z.2 ∈ C} ∩ O) :=
      fun y hy => ⟨⟨hy.1.1, hC y.1 hy.1.1⟩, hy.2⟩
    have hxO : x ∈ W.tangents ∩ Prod.fst ⁻¹' O := ⟨hx, (mem_of_mem_nhds hO : x.1 ∈ O)⟩
    exact (continuousWithinAt_inter (continuous_fst.continuousAt hO)).1 <|
      (((hLc.comp continuousOn_fst hO').clm_apply continuousOn_snd) x hxO).congr
        (fun y hy => hDL hy.1 (hL y.1 (hO' hy))) (hDL hx (hL x.1 (hO' hxO)))
  · rw [indicator_of_mem hv]
    simp [← Matrix.mulVec_mulVec]
  · rw [indicator_of_mem hx, hDL hx hL]

end HigherFusion.WalledFamily

end
