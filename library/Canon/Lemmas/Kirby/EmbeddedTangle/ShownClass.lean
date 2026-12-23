/-
Kirby tangles in the cube which show one Kirby tangle are in the same classes.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnClass
import Canon.Lemmas.Kirby.EmbeddedTangle.FamilyExtension
import Canon.Lemmas.Kirby.EmbeddedTangle.Shown

/-!
# The class of a shown Kirby tangle

Kirby tangles in the cube which show the same Kirby tangle are in the classes of the same diagrams.
The isotopy between them may move the end points.  Horizontal shears hold the end points fixed; then
the isotopy is carried along by diffeomorphisms of the cube.

## Main results

* `Kirby.CubeTangle.HasClass.of_isSmoothFamily`: families with fixed ends.
* `Kirby.CubeTangle.Shows.hasClass`: the class of a shown Kirby tangle.
-/

open Function Metric Set TangleB StatementNotions Manifold
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c m a' c' : ℕ}

theorem hasVerticalEnds_of_carrier_eq {T : TangleB a c} {T' : TangleB a' c'}
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hc : T.carrier = T'.carrier)
    (h : T.HasVerticalEnds) : T'.HasVerticalEnds := by
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hw hh hc
  exact exists_vertical_collar_of_carrier_eq hw hh hc h

/-- The half planes of the blackboard framing are determined by the points. -/
theorem halfPlanes_eq_of_isBlackboard {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (hT : T.IsBlackboard) (hT' : T'.IsBlackboard) (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) : halfPlanes T = halfPlanes T' :=
  halfPlanes_eq_of_carrier_eq hw hh hc fun _ hp => ⟨_, mem_halfPlanes_of_isBlackboard hT hp,
    mem_halfPlanes_of_isBlackboard hT' (hc.subset hp)⟩

/-- The disks do not depend on the parametrisation. -/
theorem range_image_disk_eq {K K' : KirbyTangle a c m} (h : K.IsReparam K') :
    (range fun i => K.disk i '' closedBall 0 1) = range fun i => K'.disk i '' closedBall 0 1 :=
  (range_comp (· '' closedBall 0 1) K.disk).trans
    ((congrArg _ h.2).trans (range_comp (· '' closedBall 0 1) K'.disk).symm)

namespace CubeTangle

variable {X Y X' Y' : Finset ℝ} {p q : ℕ}

/-- The class of a Kirby tangle in the cube does not change along a family with fixed ends. -/
theorem HasClass.of_isSmoothFamily {L : CubeTangle X Y} {L' : CubeTangle X' Y'}
    {T : ℝ → KirbyTangle a c m} (hT : KirbyTangle.IsSmoothFamily T)
    (hE : HasFixedEnds fun s => (T s).toTangleB) (hw : (T 0).width = 1) (hh : (T 0).height = 1)
    (h0 : (T 0).carrier = L.undotted)
    (d0 : (range fun i => (T 0).disk i '' closedBall 0 1) = L.disks)
    (h1 : (T 1).carrier = L'.undotted)
    (d1 : (range fun i => (T 1).disk i '' closedBall 0 1) = L'.disks)
    {D : KirbyDiagram p q} (h : HasClass D L) : HasClass D L' := by
  have hw1 : (T 1).width = 1 := (hT.1.1.width_eq 1 0).trans hw
  have hh1 : (T 1).height = 1 := (hT.1.1.height_eq 1 0).trans hh
  obtain ⟨P, hP, hE', r0, r1, η, ζ, hc⟩ := hT.exists_isCollared hE
    (hasVerticalEnds_of_carrier_eq (L.width_eq.trans hw.symm) (L.height_eq.trans hh.symm) h0.symm
      L.hasVerticalEnds)
    (hasVerticalEnds_of_carrier_eq (L'.width_eq.trans hw1.symm) (L'.height_eq.trans hh1.symm)
      h1.symm L'.hasVerticalEnds)
  obtain ⟨Θ, hΘ, hp, hd⟩ := KirbyTangle.exists_supportedFamily_of_isCollared hP hE' hc
  have hw0 : (P 0).width = 1 := r0.1.toTangleB.width_eq.symm.trans hw
  have hh0 : (P 0).height = 1 := r0.1.toTangleB.height_eq.symm.trans hh
  have hw1 : (P 1).width = 1 := (hP.1.1.width_eq 1 0).trans hw0
  have hh1 : (P 1).height = 1 := (hP.1.1.height_eq 1 0).trans hh0
  rw [← halfPlanes_eq_of_isBlackboard L.toKirbyTangle.isBlackboard (P 0).isBlackboard
      (L.width_eq.trans hw0.symm) (L.height_eq.trans hh0.symm)
      (h0.symm.trans r0.1.toTangleB.carrier_eq),
    ← halfPlanes_eq_of_isBlackboard L'.toKirbyTangle.isBlackboard (P 1).isBlackboard
      (L'.width_eq.trans hw1.symm) (L'.height_eq.trans hh1.symm)
      (h1.symm.trans r1.1.toTangleB.carrier_eq.symm)] at hp
  rw [hw0, hh0] at hΘ
  have hu : L'.undotted = Θ 1 '' L.undotted := by
    rw [undotted, ← image_fst_halfPlanes, ← hp, undotted, ← image_fst_halfPlanes, image_image,
      image_image]
    rfl
  have he : ∀ x z : ℝ, z ∉ Ioo 0 1 → ((x, 0, z) ∈ L.undotted ↔ (x, 0, z) ∈ L'.undotted) := by
    intro x z hz
    rw [hu, ← (hΘ.bijective 1).1.mem_set_image,
      hΘ.eq_of_notMem 1 (x := (x, 0, z)) fun h => hz h.2.2.2.2]
  obtain rfl : X = X' := by
    ext x
    rw [L.mem_source_iff, L'.mem_source_iff, he x 0 (by simp)]
  obtain rfl : Y = Y' := by
    ext x
    rw [L.mem_target_iff, L'.mem_target_iff, he x 1 (by simp)]
  refine h.of_twoEquivalent (IsIsotopic.twoEquivalent ⟨Θ, hΘ, hp, ?_⟩)
  rw [← d1, ← d0, ← range_image_disk_eq r1, range_image_disk_eq r0, ← range_comp]
  exact congrArg range (funext fun i => (hd i).symm)

/-- **Kirby tangles in the cube which show one Kirby tangle are in the same classes.** -/
theorem Shows.hasClass {K : KirbyTangle a c m} {L : CubeTangle X Y} {L' : CubeTangle X' Y'}
    (h : L.Shows K) (h' : L'.Shows K) {D : KirbyDiagram p q} (hD : HasClass D L) :
    HasClass D L' := by
  obtain ⟨M, hM, hw, hh, hc, hd⟩ := h
  obtain ⟨M', hM', hw', hh', hc', hd'⟩ := h'
  obtain ⟨T, hT, r0, r1⟩ := (hM.symm.trans hM').exists_isSmoothFamily (hw.trans hw'.symm)
    (hh.trans hh'.symm)
  obtain ⟨χ, hχ, hs, hlo, hhi, hid, hend⟩ := hT.1.1.exists_xShear_family
  have hw0 : (T 0).width = 1 := r0.1.toTangleB.width_eq.symm.trans hw
  have hh0 : (T 0).height = 1 := r0.1.toTangleB.height_eq.symm.trans hh
  rw [hh0] at hlo hhi
  have hχ0 : IsXShear (χ 0) 1 := hw0 ▸ hs 0
  have hc0 : ∃ δ > 0, (∀ x z, z ≤ δ → χ 0 (x, z) = χ 0 (x, 0)) ∧
      ∀ x z, 1 - δ ≤ z → χ 0 (x, z) = χ 0 (x, 1) :=
    ⟨1 / 3, by norm_num, hlo 0, fun x z hz => hhi 0 x z (by linarith)⟩
  have h1 : xShearMap (χ 1) = id := funext fun p => Prod.ext (hid _) rfl
  refine (hD.xShear hχ0 hc0).of_isSmoothFamily (T := fun s => (T s).xShear (hs s))
    ⟨hT.1.xShear hχ hs, fun i => ?_⟩ (HasFixedEnds.of_forall (fun s i => ?_) fun s i => ?_) hw0 hh0
    ?_ ?_ ?_ ?_
  · have hd := hT.2 i
    exact (hχ.comp (contDiff_fst.prodMk (hd.fst.prodMk hd.snd.snd))).prodMk
      (hd.snd.fst.prodMk hd.snd.snd)
  · exact (hend (i, false) s).trans (hend (i, false) 0).symm
  · exact (hend (i, true) s).trans (hend (i, true) 0).symm
  · rw [KirbyTangle.carrier_xShear, undotted_xShear, ← hc, r0.1.toTangleB.carrier_eq]
  · rw [disks_xShear, ← hd, range_image_disk_eq r0, ← range_comp]
    exact congrArg range (funext fun i => (image_image (xShearMap (χ 0)) _ _).symm)
  · rw [KirbyTangle.carrier_xShear, h1, image_id, r1.1.toTangleB.carrier_eq, hc']
  · rw [← hd', ← range_image_disk_eq r1]
    refine congrArg range (funext fun i => ?_)
    change (xShearMap (χ 1) ∘ (T 1).disk i) '' _ = _
    rw [h1, id_comp]

end CubeTangle

end Kirby

end
