import Canon.Lemmas.HigherFusion.Ribbon.Bun.OpenSets
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Walls
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkSources
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.SmoothExtension

/-!
# Smooth maps of total spaces lift to the unzips

A smooth map of an open part of the total space of a resolved bundle to that of another one, over
the parameters and the simplex, lifts to smooth maps of the unzips.

## Main results

* `HigherFusion.WalledBundle.exists_isSmoothOn_lift`: the lifts.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube continuous_toVec ofVec_toVec contDiff_toVec_ofVec)

variable {P : ParameterSpace} {n : ℕ}

namespace WalledBundle

variable {B B' : WalledBundle P n} {j : Fin (n + 1)}

/-- Maps to the unzips that lift the same map to the total space are equal. -/
theorem eq_of_toTotal_eq {x : (B.unzip j).space}
    {a b : (B.unzip j).space → Fin (B'.unzip j).dim → ℝ} (ha : ContinuousAt a x)
    (hb : ContinuousAt b x) (h : ∀ᶠ y in 𝓝 x, ∃ (h₁ : (a y, y.1.2) ∈ (B'.unzip j).space)
      (h₂ : (b y, y.1.2) ∈ (B'.unzip j).space), toTotal ⟨_, h₁⟩ = toTotal ⟨_, h₂⟩) : a x = b x := by
  refine tendsto_nhds_unique (ha.mono_left nhdsWithin_le_nhds : Tendsto a (𝓝[B.inner j] x) _)
    ((hb.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y ⟨h₁, h₂, h⟩ hy
  exact congrArg (fun z => z.1.1) (injOn_toTotal (x₁ := ⟨_, h₂⟩) hy (x₂ := ⟨_, h₁⟩) hy h.symm)

variable [FiniteDimensional ℝ P.Vec] {O : Set (P.Places n)} {f : P.Places n → Place}

/-- Smooth maps of total spaces lift to the unzips near every point. -/
theorem exists_lift (hO : B.smoothSpace.IsOpen O)
    (hf : (B.smoothSpace.inter O).IsSmoothMap B'.smoothSpace f) {x : (B.unzip j).space}
    (hx : toPlaces (toTotal x) ∈ O) :
    ∃ g : (P.prod (cube j)).Points (B.unzip j).dim → Fin (B'.unzip j).dim → ℝ,
      ∃ V, IsOpen V ∧ x.1 ∈ V ∧ (P.prod (cube j)).IsSmoothOn g ((B.unzip j).space ∩ V) ∧
        ∀ y : (B.unzip j).space, y.1 ∈ V → toPlaces (toTotal y) ∈ O ∧
          ∃ h : (g y, y.1.2) ∈ (B'.unzip j).space,
            toPlaces (toTotal ⟨_, h⟩) = ((toPlaces (toTotal y)).1, f (toPlaces (toTotal y))) := by
  obtain ⟨S, hS, hSO⟩ := isOpen_induced_iff.1
    ((isOpen_smoothSpace_iff.1 hO).preimage (continuous_toTotal (j := j)))
  have hSO (y : (B.unzip j).space) : y.1 ∈ S ↔ toPlaces (toTotal y) ∈ O := Set.ext_iff.1 hSO y
  obtain ⟨k, e, c, hc, hd, H⟩ := B.exists_mem_smooth j
  let p (y : (P.prod (cube j)).Points (B.unzip j).dim) := e.symm ((P.prod (cube j)).toVec y)
  have hp : Continuous p := e.symm.continuous.comp continuous_toVec
  have hpc (y : (B.unzip j).space) : p y ∈ c.domain := by
    rw [hd, mem_ofPred, e.apply_symm_apply, ofVec_toVec]
    exact y.2
  let d : Plot P j k := ⟨{v ∈ c.domain | c.point v ∈ O}, c.base, c.place,
    c.contDiffOn.mono fun _ h => h.1⟩
  have hd' : d ∈ (B.smoothSpace.inter O).smooth j k :=
    ⟨B.smoothSpace.mem_smooth j k d fun v hv => ⟨c, hc, eventually_mem_nhdsWithin.mono fun w hw =>
      ⟨hw.1, rfl, rfl⟩⟩, fun v hv => hv.2⟩
  have hpd {y : (B.unzip j).space} (hy : toPlaces (toTotal y) ∈ O) : p y ∈ d.domain :=
    ⟨hpc y, (H y).2.symm ▸ hy⟩
  obtain ⟨F, U, hU, hF, h⟩ := hf.map_mem j k d hd' (p x) (hpd hx)
  obtain ⟨V, hV, hxV, hVU⟩ := mem_nhdsWithin.1 hU
  have hSV : IsOpen (S ∩ p ⁻¹' V) := hS.inter (hV.preimage hp)
  refine ⟨fun y => F (p y), S ∩ p ⁻¹' V, hSV, ⟨(hSO x).2 hx, hxV⟩, ?_, fun y hy => ?_⟩
  · refine (FramedFamily.isSmoothOn (W := ((B.unzip j).inter (S ∩ p ⁻¹' V)).withFrame 0)
      ((B.isManifold j).inter_isOpen hSV).exists_isChartAt (r := id) Subset.rfl
      (P.prod (cube j)).contDiff_vec_retract (mapsTo_id _) (fun _ _ => rfl) ?_).mono
        fun w hw => ⟨hw, mem_overCube hw.1⟩
    refine hF.comp (e.symm.contDiff.comp (contDiff_toVec_ofVec _ _)).contDiffOn fun v hv => ?_
    exact hVU ⟨hv.1.2.2, hpd (y := ⟨_, hv.1.1⟩) ((hSO ⟨_, hv.1.1⟩).1 hv.1.2.1)⟩
  · have hyO := (hSO y).1 hy.1
    obtain ⟨h₁, h₂⟩ := h (p y) (hVU ⟨hy.2, hpd hyO⟩)
    have e : (F (p y), (c.base (p y)).1) = (F (p y), y.1.2) := Prod.ext rfl (H y).1
    refine ⟨hyO, e ▸ h₁, (congrArg (fun z => toPlaces (toTotal z)) (Subtype.ext e.symm)).trans
      (h₂.trans ?_)⟩
    exact congrArg (fun z => (z.1, f z)) (H y).2

/-- **Smooth maps of total spaces lift to the unzips.** -/
theorem exists_isSmoothOn_lift (hO : B.smoothSpace.IsOpen O)
    (hf : (B.smoothSpace.inter O).IsSmoothMap B'.smoothSpace f) (j : Fin (n + 1)) :
    ∃ g : (P.prod (cube j)).Points (B.unzip j).dim → Fin (B'.unzip j).dim → ℝ,
      (P.prod (cube j)).IsSmoothOn g
          {w | ∃ h : w ∈ (B.unzip j).space, toPlaces (toTotal ⟨w, h⟩) ∈ O} ∧
        ∀ w : (B.unzip j).space, toPlaces (toTotal w) ∈ O →
          ∃ h : (g w, w.1.2) ∈ (B'.unzip j).space, toPlaces (toTotal ⟨_, h⟩) =
            ((toPlaces (toTotal w)).1, f (toPlaces (toTotal w))) ∧
              (w.1 ∈ (B.unzip j).wall → (g w, w.1.2) ∈ (B'.unzip j).wall) := by
  classical
  choose g V hV hxV hg hgf using fun (x : (B.unzip j).space) (hx : toPlaces (toTotal x) ∈ O) =>
    exists_lift hO hf hx
  let G (w : (P.prod (cube j)).Points (B.unzip j).dim) : Fin (B'.unzip j).dim → ℝ :=
    if h : ∃ h : w ∈ (B.unzip j).space, toPlaces (toTotal ⟨w, h⟩) ∈ O then g ⟨w, h.1⟩ h.2 w else 0
  have hc (x hx) {y : (B.unzip j).space} (hy : y.1 ∈ V x hx) :
      ContinuousAt (fun z : (B.unzip j).space => g x hx z) y :=
    (continuousWithinAt_iff_continuousAt_domRestrict _ y.2).1
      (((hg x hx).continuousOn y ⟨y.2, hy⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ ((hV x hx).mem_nhds hy)))
  have hVx (x hx) {y : (B.unzip j).space} (hy : y.1 ∈ V x hx) : ∀ᶠ z in 𝓝 y, z.1 ∈ V x hx :=
    continuous_subtype_val.continuousAt.eventually ((hV x hx).mem_nhds hy)
  have key (x hx) (y : (B.unzip j).space) (hy : y.1 ∈ V x hx) : G y = g x hx y := by
    have hy' := (hgf x hx y hy).1
    refine (dif_pos ⟨y.2, hy'⟩).trans (eq_of_toTotal_eq (hc y hy' (hxV y hy')) (hc x hx hy) ?_)
    filter_upwards [hVx y hy' (hxV y hy'), hVx x hx hy] with z h₁ h₂
    obtain ⟨-, h₁, e₁⟩ := hgf y hy' z h₁
    obtain ⟨-, h₂, e₂⟩ := hgf x hx z h₂
    exact ⟨h₁, h₂, toPlaces_injective (e₁.trans e₂.symm)⟩
  refine ⟨G, fun w ⟨hw, hwO⟩ => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk, hgk⟩ := hg ⟨w, hw⟩ hwO w ⟨hw, hxV ⟨w, hw⟩ hwO⟩
    refine ⟨k, hk, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hgk),
      nhdsWithin_le_nhds ((hV ⟨w, hw⟩ hwO).mem_nhds (hxV ⟨w, hw⟩ hwO))] with y ⟨hy, _⟩ h h'
    exact (key ⟨w, hw⟩ hwO ⟨y, hy⟩ h').trans (h ⟨hy, h'⟩)
  · obtain ⟨-, h, e⟩ := hgf x hx x (hxV x hx)
    rw [key x hx x (hxV x hx)]
    refine ⟨h, e, fun hw => ?_⟩
    -- over the open cube walls go to walls, and the walls are closed
    obtain ⟨T, hT, hTW⟩ := isClosed_induced_iff.1
      ((B'.isManifold j).isClosed_wall (isClosed_overCube P j))
    have hTW (y : (B'.unzip j).space) : y.1 ∈ T ↔ y.1 ∈ (B'.unzip j).wall := Set.ext_iff.1 hTW y
    refine (hTW ⟨_, h⟩).1 (hT.mem_of_frequently_of_tendsto (f := fun z : (B.unzip j).space =>
      (g x hx z, z.1.2)) ((((mem_wall_iff_frequently x).1 hw).and_eventually
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hVx x hx (hxV x hx))))).mono ?_)
          (((hc x hx (hxV x hx)).prodMk (by fun_prop)).mono_left nhdsWithin_le_nhds))
    rintro z ⟨hzw, hz, hzV⟩
    obtain ⟨hzO, h, e⟩ := hgf x hx z hzV
    have := hf.mapsTo_wall _ ⟨⟨_, toTotal_mem_walls hzw, rfl⟩, hzO⟩
    rw [← e] at this
    have := toPlaces_injective.mem_set_image.1 this
    rw [toTotal_eq_totalPoint (x := ⟨_, h⟩) hz] at this
    exact (hTW ⟨_, h⟩).2 this

end WalledBundle

end HigherFusion

end
