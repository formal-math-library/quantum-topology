/-
The velocities of the symmetries near a level of a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BoundedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FreeRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LevelMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearForms
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarMotions

/-!
# Symmetries near a level

Near a level of a building the velocities of the symmetries converge, at the points of the open half
plane, to those of the disc of the level.  So the equations of this disc, carried over to fields
along the discs nearby, tell the symmetries apart as they do on the disc.

## Main definitions

* `KnotContact.Gluing.MarkedDisc.levelForm`: the equations of a disc for fields along discs nearby.
* `KnotContact.FramedTarget.levelSymmetries`: the velocities of the symmetries about a point.

## Main results

* `KnotContact.FramedTarget.TendstoLevel.eventually_frame_field`
* `KnotContact.FramedTarget.TendstoLevel.tendsto_value`
* `KnotContact.FramedTarget.TendstoLevel.tendsto_det`

Role: lemma.
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact

open Compactness

/-- The equations of the disc `D` for fields along the map `u`, which is near the disc in the
coordinate `(z - β) / α` when its covectors are multiplied by `σ`; the vectors `v` give it in the
charts. -/
def Gluing.MarkedDisc.levelForm {k n : ℕ} (D : MarkedDisc k n) (N : Phase → Phase)
    (G : FramedTarget) (v : ℂ → Vec) (u : ℂ → Phase) (α β σ : ℝ) (i : Fin n) :
    (ℂ → Vec) →ₗ[ℝ] ℝ where
  toFun ξ := D.value N v (fun z => let y := β + α * z
    G.frame (scaleFibre σ (u y)) (ξ y)) i
  map_add' ξ ξ' := by simp [value, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' c ξ := by simp [value, Finsupp.sum, Finset.mul_sum]

/-- The equations of a disc read the fields only at its points. -/
theorem Gluing.MarkedDisc.levelForm_congr {k n : ℕ} {D : MarkedDisc k n} {N : Phase → Phase}
    {G : FramedTarget} {v : ℂ → Vec} {u : ℂ → Phase} {α β σ : ℝ} {ξ ξ' : ℂ → Vec}
    (h : ∀ z ∈ D.readPoints, ξ (β + α * z) = ξ' (β + α * z)) (i : Fin n) :
    D.levelForm N G v u α β σ i ξ = D.levelForm N G v u α β σ i ξ' :=
  Finset.sum_congr rfl fun z hz => by simp only [h z (mem_readPoints.2 ⟨i, hz⟩)]

/-- The velocities of the symmetries in the coordinate `(z - β) / α`, in their order. -/
def FramedTarget.levelSymmetries (F : FramedTarget) {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase)
    (α β : ℝ) (n : ℕ) (i : Fin n) : ℂ → Vec :=
  let s := F.motionField x u fun y => y - β
  if n = 3 then ![α • F.translationField x u, s, F.radialField x u] (Fin.ofNat 3 i)
  else ![s, α • F.translationField x u] (Fin.ofNat 2 i)

namespace FramedTarget

variable (F : FramedTarget) {k n : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase)

/-- The velocities of the symmetries in the given coordinate. -/
theorem levelSymmetries_one_zero : F.levelSymmetries x u 1 0 n = F.symmetries x u n := by
  funext i
  simp only [levelSymmetries, symmetries, motionField, scalingField, Complex.ofReal_zero, sub_zero,
    one_smul]

theorem snoc_symmetries_two (ξ : ℂ → Vec) :
    Fin.snoc (α := fun _ => ℂ → Vec) (F.symmetries x u 2) ξ =
      ![F.scalingField x u, F.translationField x u, ξ] := by
  funext i
  fin_cases i <;> rfl

/-- The velocity of dilation about the point `β`. -/
theorem motionField_sub (β : ℝ) :
    F.motionField x u (fun y => y - β) = F.scalingField x u - β • F.translationField x u := by
  funext z
  have h (f : ℂ →L[ℝ] Phase) : f (z - β) = f z - β • f 1 := by
    rw [map_sub, ← map_smul, Complex.real_smul, mul_one]
  simp only [motionField, scalingField, translationField, field, Pi.sub_apply, Pi.smul_apply, h]
  split_ifs <;> simp

end FramedTarget

namespace FramedTarget.TendstoLevel

variable {F G : FramedTarget} {L : Set Phase} {R C : ℝ} {K k : ℕ} {x : ℕ → Fin K → ℝ}
  {u : ℕ → ℂ → Phase} {α β σ : ℕ → ℝ} {O : ℕ → Set ℂ} {a : ℕ → Fin k → ℝ} {b : Fin k → ℝ}
  {w : ℂ → Phase} {z : ℂ}

/-- The discs converge at the points of the open half plane. -/
theorem tendsto_apply (h : F.TendstoLevel G L x u α β σ O a b w) (hz : 0 < z.im)
    (hzO : ∀ᶠ n in atTop, z ∈ O n) (hw : (w z).2 ≠ 0) :
    Tendsto (fun n => scaleFibre (σ n) (u n (β n + α n * z))) atTop (𝓝 (w z)) := by
  obtain ⟨D, hD, c, hc, h1⟩ := h.exists_tendstoDisc
  refine hD.tendsto_apply hz hw ?_
  filter_upwards [h1, hzO] with n h1 h2
  have h3 : 0 < min z.im 1 := lt_min hz one_pos
  exact (h1 z ⟨h2, hz.le⟩ _ h3 ((min_le_right _ _).trans (by linarith [norm_nonneg z]))
    (fun i => (min_le_left _ _).trans (by simpa using Complex.im_le_norm (z - a n i))) z
      ⟨mem_ball_self (mul_pos hc h3), hz.le⟩).1

/-- At a point of the open half plane the frame of the level gives back the velocities. -/
theorem eventually_frame_field (h : F.TendstoLevel G L x u α β σ O a b w) (hF : F.IsComplex)
    (hG : G.IsComplex) (hz : 0 < z.im) (hzO : ∀ᶠ n in atTop, z ∈ O n) (hw : (w z).2 ≠ 0) :
    ∀ᶠ n in atTop, ∀ X : ℂ → Phase, let y := β n + α n * z
      G.frame (scaleFibre (σ n) (u n y)) (F.field (x n) (u n) X y) = scaleFibre (σ n) (X y) := by
  filter_upwards [h.eventually_room, hzO,
    (h.tendsto_apply hz hzO hw).snd_nhds.eventually_ne hw] with n h4 h5 h6 X
  obtain ⟨ε, hε, h7⟩ := h4 z ⟨h5, hz.le⟩ fun i hi => by simp [hi] at hz
  have h8 := h7 z ⟨mem_ball_self hε, hz.le⟩
  have h9 : (u n (β n + α n * z)).2 ≠ 0 := fun h => h6 (by simp [scaleFibre, h])
  simp only [field]
  rw [if_pos ⟨by simpa [upperHalf] using (mul_pos (h.pos n).1 hz).le, h8.1⟩,
    ← h8.2.inverse_frame hF hG (h.pos n).2 h9]
  exact (hG.isInvertible h6).self_apply_inverse _

/-- The velocities of the scaling of the covectors converge. -/
theorem tendsto_radialField (h : F.TendstoLevel G L x u α β σ O a b w) (hF : F.IsComplex)
    (hG : G.IsComplex) (hz : 0 < z.im) (hzO : ∀ᶠ n in atTop, z ∈ O n) (hw : (w z).2 ≠ 0) :
    Tendsto (fun n => F.radialField (x n) (u n) (β n + α n * z)) atTop
      (𝓝 (G.radialField b w z)) := by
  have h1 := h.tendsto_apply hz hzO hw
  have h2 : ContinuousAt (fun y => (G.frame y).inverse) (w z) :=
    ((hG.contDiffOn_inverse contDiffOn_id fun _ => id).continuousOn.continuousAt
      ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hw))
  have h3 := ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto _).comp
    (Tendsto.prodMk_nhds (h2.tendsto.comp h1)
      ((tendsto_const_nhds (x := (0 : Space))).prodMk_nhds h1.snd_nhds))
  rw [radialField, field, if_pos ⟨hz.le, fun i hi => by simp [hi] at hz⟩]
  refine h3.congr' ?_
  filter_upwards [h.eventually_frame_field hF hG hz hzO hw, h1.snd_nhds.eventually_ne hw]
    with n h4 h5
  exact (congrArg _ (by simp)).trans <|
    (congrArg (G.frame _).inverse (h4 fun z => (0, (u n z).2)).symm).trans
      ((hG.isInvertible h5).inverse_apply_self _)

variable {𝒯 : Set Target} {N : Phase → Phase} {ν : Type*} {V : Cylinders ν} {m : ℕ}
  {D : Gluing.MarkedDisc k m} {v : ℕ → ℂ → Vec} {T₀ : Target} {c c₀ : ν} {e : Fin k → ν}
  {e₀ : Fin K → ν}

/-- **The equations of a level** have nearly the same values on the velocities of the symmetries. -/
theorem tendsto_value (h : F.TendstoLevel G L x u α β σ O a D.point D.map) (hF : F.IsComplex)
    (hG : G.IsTame L) (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N)
    (hT₀ : EqOn T₀.acs F.acs punctured) (hx : ∀ l, StrictMono (x l))
    (hu : ∀ l, IsEndDisc T₀ L R V (x l) c₀ e₀ (u l)) (hD : D.IsSpread) (hDp : StrictMono D.point)
    (hDT : D.target ∈ 𝒯) (hDG : EqOn D.target.acs G.acs punctured)
    (hw : IsEndDisc D.target L R V D.point c e D.map)
    (hO : ∀ z ∈ D.readPoints, ∀ᶠ l in atTop, z ∈ O l)
    (hv : ∀ z ∈ D.readPoints, Tendsto (fun l => v l z) atTop (𝓝 0)) (j : Fin m) :
    let Q l := D.levelForm N G (v l) (u l) (α l) (β l) (σ l) j
    Tendsto (fun l => α l * Q l (F.translationField (x l) (u l))) atTop
        (𝓝 (D.read G j (G.translationField D.point D.map))) ∧
      Tendsto (fun l => Q l (F.motionField (x l) (u l) fun y => y - β l)) atTop
        (𝓝 (D.read G j (G.scalingField D.point D.map))) ∧
      Tendsto (fun l => Q l (F.radialField (x l) (u l))) atTop
        (𝓝 (D.read G j (G.radialField D.point D.map))) := by
  have hG' := hG.toIsComplex
  have him {z} (hz : z ∈ D.readPoints) : 0 < z.im := by
    obtain ⟨j, hj⟩ := Gluing.MarkedDisc.mem_readPoints.1 hz
    exact (hD.form_mem j z hj).1
  have hne {z : ℂ} (hz : 0 < z.im) (i) : z ≠ D.point i := fun hi => by simp [hi] at hz
  have h0 (z) (hz : z ∈ D.readPoints) : (D.map z).2 ≠ 0 :=
    hw.isBoundedCurve.toIsCurve.mapsTo ⟨hne (him hz), (him hz).le⟩
  obtain ⟨C, hC⟩ := hw.exists_isBoundedMap hV hDT
  have hX : (G.problem D.point D.map 0).IsMarkedBy D.marks :=
    ⟨D.isMarking, fun a => D.ofReal_mem_marks.trans (exists_congr fun i => eq_comm)⟩
  have htrans {z} (hz : z ∈ D.readPoints) : Tendsto (fun l =>
      α l • F.translationField (x l) (u l) (β l + α l * z)) atTop
        (𝓝 (G.translationField D.point D.map z)) :=
    (h.tendstoUniformlyOn_translationField hF hG hV.isFamily hV.isLagrangianCone hT₀
      (fun l => (hu l).isBoundedCurve) hDT hDG hDp.injective hw.isBoundedCurve hX hC
      isCompact_singleton (fun i hi => hne (him hz) i (mem_singleton_iff.1 hi).symm)
      ((hO z hz).mono fun l => singleton_subset_iff.2)).tendsto_at ⟨rfl, (him hz).le⟩
  have key {ξ : ℕ → ℂ → Vec} {ξ₀ : ℂ → Vec}
      (hξ : ∀ z ∈ D.readPoints, Tendsto (fun l => ξ l z) atTop (𝓝 (ξ₀ z))) :=
    Gluing.MarkedDisc.tendsto_value hV.isFamily hN hDT hG' h0 hv
      (fun z hz => h.tendsto_apply (him hz) (hO z hz) (h0 z hz)) hξ j
  refine ⟨?_, ?_, key fun z hz => h.tendsto_radialField hF hG' (him hz) (hO z hz) (h0 z hz)⟩
  · refine (key fun z hz => htrans hz).congr fun l => ?_
    exact (D.levelForm N G (v l) (u l) (α l) (β l) (σ l) j).map_smul (α l) _
  · rw [scalingField, (hw.isDisc_self hDp hDG).field_fderivWithin hG']
    refine (key fun z hz => (htrans hz).const_smul z).congr fun l => ?_
    rw [motionField, ((hu l).isDisc_self (hx l) hT₀).field_fderivWithin hF]
    refine congrArg (fun ξ => D.value N (v l) ξ j) (funext fun z => congrArg _ ?_)
    change _ = (β l + α l * z - β l : ℂ) • F.translationField (x l) (u l) (β l + α l * z)
    rw [add_sub_cancel_left, mul_comm, mul_smul]
    rfl

/-- The equations of a level tell the symmetries apart as those of its disc do. -/
theorem tendsto_det (h : F.TendstoLevel G L x u α β σ O a D.point D.map) (hF : F.IsComplex)
    (hG : G.IsTame L) (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N)
    (hT₀ : EqOn T₀.acs F.acs punctured) (hx : ∀ l, StrictMono (x l))
    (hu : ∀ l, IsEndDisc T₀ L R V (x l) c₀ e₀ (u l)) (hD : D.IsSpread) (hDp : StrictMono D.point)
    (hDT : D.target ∈ 𝒯) (hDG : EqOn D.target.acs G.acs punctured)
    (hw : IsEndDisc D.target L R V D.point c e D.map)
    (hO : ∀ z ∈ D.readPoints, ∀ᶠ l in atTop, z ∈ O l)
    (hv : ∀ z ∈ D.readPoints, Tendsto (fun l => v l z) atTop (𝓝 0)) :
    Tendsto (fun l => (Matrix.of fun i j => D.levelForm N G (v l) (u l) (α l) (β l) (σ l) i
      (F.levelSymmetries (x l) (u l) (α l) (β l) m j)).det) atTop
        (𝓝 (Matrix.of fun i j => D.read G i (G.symmetries D.point D.map m j)).det) := by
  refine (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun i =>
    tendsto_pi_nhds.2 fun j => ?_)
  obtain ⟨h1, h2, h3⟩ := h.tendsto_value hF hG hV hN hT₀ hx hu hD hDp hDT hDG hw hO hv i
  simp only [← smul_eq_mul, ← map_smul] at h1
  simp only [Matrix.of_apply, levelSymmetries, symmetries]
  split_ifs with hm
  · generalize Fin.ofNat 3 (j : ℕ) = j'
    fin_cases j'
    exacts [h1, h2, h3]
  · generalize Fin.ofNat 2 (j : ℕ) = j'
    fin_cases j'
    exacts [h2, h1]

end FramedTarget.TendstoLevel

end KnotContact

end
