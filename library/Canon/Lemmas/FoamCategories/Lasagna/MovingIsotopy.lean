/-
The isotopy map of a moving diagram.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.CarriedDiagram
import Canon.Lemmas.FoamCategories.Lasagna.CupMap
import Canon.Lemmas.FoamCategories.Lasagna.MovingDiamond
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.FoamCategories.Lasagna.SaddleMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamMove

/-!
# A diamond that moves

The straight foam of the web of the diamond, moved along the translation of
`FoamCat.MovingDiamond.push`, is the trace of this isotopy.

## Main results

* `FoamCat.MovingDiamond.foamSupport_moveFoam`: the points of a foam of a translation.
* `FoamCat.MovingDiamond.exists_isotopyMap`: the map of the moving diamond, injective on every
  state space.
-/

open GlFoam GlFoam.Triangulation Set

noncomputable section

namespace FoamCat.MovingDiamond

set_option maxSynthPendingDepth 3

/-- The resolution of the translated diamond is that of the diamond translated. -/
theorem resolution_facts (r : (DrawnCurves.diamond true 1 one_pos).State) (r' : target.State) :
    ∃ σ : Fin ((DrawnCurves.diamond true 1 one_pos).resolution r).numEdges ≃
        Fin (target.resolution r').numEdges,
      IsLevelMove ((DrawnCurves.diamond true 1 one_pos).resolution r) (target.resolution r') σ
        (· + offset) 0 := by
  obtain ⟨a, ha⟩ := Crossingless.exists_edgeEquiv (DrawnCurves.diamond true 1 one_pos) rfl
    (fun _ => rfl) r
  obtain ⟨b, hb⟩ := Crossingless.exists_edgeEquiv target rfl (fun _ => rfl) r'
  have hpts : ∀ p ∈ ((DrawnCurves.diamond true 1 one_pos).resolution r).points,
      ∃ j, p = DrawnCurves.corner j := fun p hp => by
    simp only [PlaneWeb.points, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
    exacts [⟨a e, (ha e).1⟩, ⟨a e + 1, (ha e).2.1⟩]
  have hc : ∀ e : Fin 4, (DrawnCurves.diamond true 1 one_pos).tail e = DrawnCurves.corner e ∧
      (DrawnCurves.diamond true 1 one_pos).head e = DrawnCurves.corner (e + 1) :=
    fun _ => ⟨rfl, rfl⟩
  refine ⟨a.trans b.symm, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i p hp' => ?_,
    fun p _ q _ => ?_⟩
  · rw [(hb _).1, (ha i).1, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  · rw [(hb _).2.1, (ha i).2.1, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  · rw [(hb _).2.2, (ha i).2.2]
  · rw [(ha i).1, (ha i).2.1]
    generalize a i = e
    fin_cases e <;> simp [PlaneWeb.level, DrawnCurves.corner]
  · obtain ⟨l, rfl⟩ := hpts p hp'
    rw [(ha i).1, (ha i).2.1]
    generalize a i = e
    fin_cases e <;> fin_cases l <;> simp [PlaneWeb.level, DrawnCurves.corner]
  · simp [PlaneWeb.level, offset]

/-- The shear of space that follows the isotopy. -/
def shear (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (p.1 + progress p.2 • offset, p.2)

/-- The affine map that the shear is on the layer `l`. -/
def layerShear (l : Fin 3) : (ℝ × ℝ) × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
  AffineMap.id ℝ ((ℝ × ℝ) × ℝ) +
    ((![0, 3, 0] l : ℝ) • (((LinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight
      ((offset, 0) : (ℝ × ℝ) × ℝ))).toAffineMap +
    AffineMap.const ℝ ((ℝ × ℝ) × ℝ) ((![0, -1, 1] l : ℝ) • ((offset, 0) : (ℝ × ℝ) × ℝ)))

theorem layerShear_apply (l : Fin 3) (p : (ℝ × ℝ) × ℝ) :
    layerShear l p = (p.1 + ((![0, 3, 0] l : ℝ) * p.2 + ![0, -1, 1] l) • offset, p.2) := by
  simp [layerShear, add_smul, mul_smul, Prod.ext_iff]

theorem layerShear_eq_shear {l : Fin 3} {p : (ℝ × ℝ) × ℝ}
    (h : p.2 ∈ Icc (moveLevel l.castSucc) (moveLevel l.succ)) : layerShear l p = shear p := by
  rw [layerShear_apply, shear]
  refine Prod.ext (congrArg (fun c : ℝ => p.1 + c • offset) ?_) rfl
  fin_cases l <;> norm_num [moveLevel] at h ⊢
  · exact (progress_of_le (by linarith [h.2])).symm
  · rw [progress_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩]
    ring
  · exact (progress_of_ge (by linarith [h.1])).symm

/-- The points of the foam of a translation: the web pushed along at every height. -/
theorem foamSupport_moveFoam {Γ Γ' : PlaneWeb} {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} {ε : ℝ}
    (h : IsLevelMove Γ Γ' σ (· + offset) ε) :
    foamSupport h.moveFoam =
      {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ push.toFun p.2 '' webSupport Γ} := by
  have hcell : ∀ i : SubdivisionCell Γ Γ,
      convexHull ℝ (range (h.moveFoam.vertex (subdivisionCell Γ Γ i))) =
        shear '' convexHull ℝ (range ((IsSubdivision.refl Γ).downFoam.vertex
          (subdivisionCell Γ Γ i))) := by
    intro i
    show convexHull ℝ (range (h.movePerm ∘ subdivisionVertex Γ Γ id false (subdivisionCell Γ Γ i))) =
      shear '' convexHull ℝ (range (subdivisionVertex Γ Γ id false (subdivisionCell Γ Γ i)))
    rw [h.movePerm_vertex, straightVertex_eq]
    generalize moveCell Γ i = c
    obtain ⟨l, e, q⟩ := c
    have hlo := moveLevel_lt l
    have hA : layerShear l ∘ Γ.stripOver id id (moveLevel l.castSucc) (moveLevel l.succ) e q =
        Γ.stripOver (layerMove (· + offset) l.castSucc) (layerMove (· + offset) l.succ)
          (moveLevel l.castSucc) (moveLevel l.succ) e q := by
      funext k
      fin_cases l <;> fin_cases q <;> fin_cases k <;>
        simp [PlaneWeb.stripOver, stripFan, quadFan, stripCorner, stripCentre, layerShear_apply,
          layerMove, moveLevel, Prod.ext_iff, offset] <;> ring_nf
    rw [← hA, range_comp, ← AffineMap.image_convexHull]
    refine image_congr fun p hp => layerShear_eq_shear ?_
    refine convexHull_min (t := {p : (ℝ × ℝ) × ℝ | p.2 ∈ Icc (moveLevel l.castSucc)
      (moveLevel l.succ)}) ?_ ((convex_Icc _ _).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) hp
    rintro _ ⟨k, rfl⟩
    rcases mem_stripFan_cases (mem_range_self (f := stripFan (Γ.head e) (Γ.tail e) (Γ.head e)
      (Γ.tail e) (moveLevel l.castSucc) (moveLevel l.succ) q) k) with ⟨j, hj⟩ | hj <;>
      simp only [PlaneWeb.stripOver, id_eq, hj, mem_ofPred_eq]
    · fin_cases j <;> simp [stripCorner, hlo.le]
    · constructor <;> simp [stripCentre] <;> linarith
  have hsupp : foamSupport h.moveFoam = shear '' (webSupport Γ ×ˢ Icc (0 : ℝ) 1) := by
    rw [← foamSupport_downFoam_refl, foamSupport, foamSupport, image_iUnion]
    refine iUnion_congr fun t => ?_
    obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ).surjective t
    exact hcell i
  rw [hsupp]
  ext ⟨x, z⟩
  constructor
  · rintro ⟨⟨y, w⟩, ⟨hy, hw⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨hw, y, hy, rfl⟩
  · rintro ⟨hz, y, hy, e⟩
    exact ⟨(y, z), ⟨hy, hz⟩, Prod.ext e rfl⟩

/-- The push carries the diamond onto the translated diamond. -/
theorem carriesDiagram_push :
    CarriesDiagram (DrawnCurves.diamond true 1 one_pos) target push (Equiv.refl (Fin 0)) :=
  carriesDiagram_of_lineMap (D := DrawnCurves.diamond true 1 one_pos) (D' := target)
    (Equiv.refl (Fin 4)) (fun c => c.elim0) (fun c => c.elim0) (fun c => c.elim0) fun e u => by
      rw [push_apply, progress_of_ge (by norm_num), one_smul]
      simp [AffineMap.lineMap_apply_module]
      module

/-- **A moving isotopy has a map.**  Pushing the diamond to the right is an isotopy from it to the
translated diamond; its map is injective on every state space. -/
theorem exists_isotopyMap (N : ℕ) :
    ∃ F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) target 0,
      IsTracingMap (D := DrawnCurves.diamond true 1 one_pos) (D' := target) push
        (Equiv.refl (Fin 0)) F ∧ ∀ r r', Function.Injective (F.component r r') := by
  classical
  let D := DrawnCurves.diamond true 1 one_pos
  choose σ hσ using fun (r : D.State) (r' : target.State) => resolution_facts r r'
  have hT := fun r r' => (hσ r r').carriesColourings (N := N)
  have hU := fun r r' => (hσ r r').symm.carriesColourings (N := N)
  have hinv : ∀ r r' (γ : Fin (D.resolution r).numEdges → Finset (Fin N)),
      (fun e' => (fun e => γ ((σ r r').symm e)) ((σ r r').symm.symm e')) = γ := fun r r' γ =>
    funext fun e => by simp
  have hdeg : ∀ r r' j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      StateSpace.foamMap N ℤ (hσ r r').moveFoam x ∈
        StateSpace.part N ℤ (target.resolution r') (j + 0) := by
    intro r r' j x hx
    by_cases hf : ∃ γ : Fin (D.resolution r).numEdges → Finset (Fin N), FoamBetween.IsFillable γ
    · obtain ⟨γ, hγ⟩ := hf
      have hd := (hT r r').degree_eq_zero hγ ((hT r r').isFillable (hU r r') hγ (hinv r r' γ))
      exact hd ▸ StateSpace.foamMap_mem_part N ℤ _ (hT r r').isHomogeneous hx
    · rw [CarriesColourings.eq_zero_of_not_fillable (k := ℤ) (not_exists.1 hf) x, map_zero]
      exact zero_mem _
  obtain ⟨F, hF⟩ := Crossingless.exists_chainMap_of_maps (D := D) (D' := target) rfl rfl
    (fun r r' => StateSpace.foamMap N ℤ (hσ r r').moveFoam) hdeg
  refine ⟨F, ⟨fun _ => rfl, fun _ => rfl, carriesDiagram_push, fun r r' =>
    ⟨fun ⟨c, _⟩ => c.elim0, fun _ => ⟨_, ⟨fun _ => rfl, foamSupport_moveFoam (hσ r r')⟩, ?_⟩⟩⟩,
    fun r r' x y e => ?_⟩
  · rw [hF, show renumberSign (D := D) (D' := target) (Equiv.refl _) r = 1 by simp [renumberSign],
      one_smul]
  · rw [hF] at e
    rw [← (hT r r').foamMap_back_sq (hU r r') (fun γ _ => hinv r r' γ) x, e,
      (hT r r').foamMap_back_sq (hU r r') (fun γ _ => hinv r r' γ) y]

end FoamCat.MovingDiamond
