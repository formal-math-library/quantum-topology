import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalBundle

/-!
# The open sets of the total space of a resolved bundle

The positions of the points of a family over the cube, with their parameters, are the coordinates of
a smooth map.  So the unzips map smoothly to the total space of a resolved bundle, and its smooth
maps give back its topology.

## Main results

* `HigherFusion.exists_plot`: the points of a family as a map of a subset of `ℝ^k`.
* `HigherFusion.WalledBundle.exists_mem_smooth`: the unzips.
* `HigherFusion.WalledBundle.isOpen_smoothSpace_iff`: the open sets.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

variable {P : ParameterSpace} [FiniteDimensional ℝ P.Vec] {n : ℕ}

open Classical in
/-- The points of a family over the cube, with their positions as coordinates, as a map of a subset
of `ℝ^k`. -/
theorem exists_plot {j : Fin (n + 1)} {N : ℕ} {S : Set ((P.prod (cube j)).Points N)}
    (hS : ∀ w ∈ S, w.2 ∈ overCube P j) (p : (P.prod (cube j)).Points N → Place) :
    ∃ (k : ℕ) (e : (Fin k → ℝ) ≃L[ℝ] (Fin N → ℝ) × (P.prod (cube j)).Vec) (c : Plot P j k),
      c.domain = {v | (P.prod (cube j)).ofVec (e v) ∈ S} ∧ ∀ v ∈ c.domain,
        (c.base v).1 = ((P.prod (cube j)).ofVec (e v)).2 ∧
          c.place v = p ((P.prod (cube j)).ofVec (e v)) := by
  have e : (Fin (Module.finrank ℝ ((Fin N → ℝ) × (P.prod (cube j)).Vec)) → ℝ) ≃L[ℝ]
    (Fin N → ℝ) × (P.prod (cube j)).Vec := (ContinuousLinearEquiv.ofFinrankEq (by simp)).symm
  have h0 : ((P.retract 0, 0) : (P.prod (cube j)).Point) ∈ overCube P j :=
    fun _ => ⟨le_rfl, zero_le_one⟩
  let b (v : Fin (Module.finrank ℝ ((Fin N → ℝ) × (P.prod (cube j)).Vec)) → ℝ) : overCube P j :=
    if h : ((P.prod (cube j)).ofVec (e v)).2 ∈ overCube P j then ⟨_, h⟩ else ⟨_, h0⟩
  have hb {v} (hv : (P.prod (cube j)).ofVec (e v) ∈ S) :
      (b v).1 = ((P.prod (cube j)).ofVec (e v)).2 := congrArg Subtype.val (dif_pos (hS _ hv))
  refine ⟨_, e, ⟨{v | (P.prod (cube j)).ofVec (e v) ∈ S}, b,
    fun v => p ((P.prod (cube j)).ofVec (e v)), ?_⟩, rfl, fun v hv => ⟨hb hv, rfl⟩⟩
  exact ((P.prod (cube j)).contDiff_vec_retract.comp
    (contDiff_snd.comp e.contDiff)).contDiffOn.congr
      fun v hv => congrArg (P.prod (cube j)).vec (hb hv)

namespace WalledBundle

variable {B : WalledBundle P n}

variable (B) in
open Classical in
/-- **The unzips map smoothly to the total space**, with the positions of their points as
coordinates. -/
theorem exists_mem_smooth (j : Fin (n + 1)) :
    ∃ (k : ℕ) (e : (Fin k → ℝ) ≃L[ℝ] (Fin (B.unzip j).dim → ℝ) × (P.prod (cube j)).Vec),
      ∃ c ∈ B.smoothSpace.smooth j k,
        c.domain = {v | (P.prod (cube j)).ofVec (e v) ∈ (B.unzip j).space} ∧
          ∀ x : (B.unzip j).space, (c.base (e.symm ((P.prod (cube j)).toVec x.1))).1 = x.1.2 ∧
            c.point (e.symm ((P.prod (cube j)).toVec x.1)) = toPlaces (toTotal x) := by
  obtain ⟨k, e, c, hd, hc⟩ := exists_plot (fun w (hw : w ∈ (B.unzip j).space) => mem_overCube hw)
    fun w => if h : w ∈ (B.unzip j).space then (toPlaces (toTotal ⟨w, h⟩)).2 else default
  have H : ∀ v ∈ c.domain, ∀ h : (P.prod (cube j)).ofVec (e v) ∈ (B.unzip j).space,
      toPlaces (toTotal ⟨_, h⟩) = c.point v := fun v hv h => by
    refine Prod.ext ((base_toTotal _).trans ?_) ((hc v hv).2.trans (dif_pos h)).symm
    exact congrArg (overSimplex j) (Subtype.ext (hc v hv).1.symm :
      (⟨_, mem_overCube h⟩ : overCube P j) = c.base v)
  refine ⟨k, e, c, fun v hv => ⟨fun v => (e v).1, c.domain, self_mem_nhdsWithin,
    (contDiff_fst.comp e.contDiff).contDiffOn, fun w hw => ?_⟩, hd, fun x => ?_⟩
  · have hw' : (P.prod (cube j)).ofVec (e w) ∈ (B.unzip j).space := (congrArg (w ∈ ·) hd).mp hw
    have e' : ((e w).1, (c.base w).1) = (P.prod (cube j)).ofVec (e w) := Prod.ext rfl (hc w hw).1
    exact ⟨e' ▸ hw', (congrArg (fun x => toPlaces (toTotal x)) (Subtype.ext e')).trans (H w hw hw')⟩
  · have hx : (P.prod (cube j)).ofVec (e (e.symm ((P.prod (cube j)).toVec x.1))) = x.1 := by
      rw [e.apply_symm_apply, ParameterSpace.ofVec_toVec]
    have hx' := (congrArg (· ∈ (B.unzip j).space) hx).mpr x.2
    have hxc := (congrArg (_ ∈ ·) hd).mpr hx'
    exact ⟨(hc _ hxc).1.trans (congrArg Prod.snd hx), (H _ hxc hx').symm.trans
      (congrArg (fun x => toPlaces (toTotal x)) (Subtype.ext hx))⟩

/-- The open sets of the total space of a resolved bundle are those of its topology. -/
theorem isOpen_smoothSpace_iff {O : Set (P.Places n)} :
    B.smoothSpace.IsOpen O ↔ IsOpen (toPlaces ⁻¹' O : Set B.TotalSpace) := by
  refine ⟨fun h => isOpen_coinduced.2 (isOpen_sigma_iff.2 fun j => ?_), fun h j k c hc v hv hO =>
    (isOpen_image_toPlaces h j k c hc v hv ?_).mono fun _ => fun ⟨_, hz, e⟩ => e ▸ hz⟩
  swap
  · obtain ⟨z, hz⟩ := B.smoothSpace.mem_space j k c hc v hv
    exact ⟨z, mem_preimage.2 (hz ▸ hO), hz⟩
  obtain ⟨k, e, c, hc, hd, H⟩ := B.exists_mem_smooth j
  have hc' : Continuous fun x : (B.unzip j).space => e.symm ((P.prod (cube j)).toVec x.1) :=
    e.symm.continuous.comp (ParameterSpace.continuous_toVec.comp continuous_subtype_val)
  have hx (x : (B.unzip j).space) : e.symm ((P.prod (cube j)).toVec x.1) ∈ c.domain := by
    rw [hd, mem_ofPred, e.apply_symm_apply, ParameterSpace.ofVec_toVec]
    exact x.2
  refine isOpen_iff_mem_nhds.2 fun x hxO => ?_
  have := h j k c hc _ (hx x) ((H x).2.symm ▸ hxO)
  exact ((tendsto_nhdsWithin_iff.2 ⟨hc'.continuousAt, .of_forall hx⟩).eventually this).mono
    fun y hy => (congrArg (· ∈ O) (H y).2).mp hy

end WalledBundle

end HigherFusion

end
