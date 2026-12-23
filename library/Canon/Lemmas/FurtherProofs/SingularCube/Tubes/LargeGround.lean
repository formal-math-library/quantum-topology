/-
Grounds with larger regions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Between
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.SliceHost
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckCopy

/-!
# Grounds with larger regions

A link stands on a ground, with its closed three-orbifold.  This orbifold is the ground of all links
which are the same on a larger region.  Links and surfaces on the larger region are also links and
surfaces on the first ground.

## Main definitions

* `FurtherProofs.Orbifold.Ground.LinkSlice.ground`: the ground of a link.
* `FurtherProofs.Orbifold.Ground.LinkSlice.toGround`: links on the larger region.
* `FurtherProofs.Orbifold.Ground.LinkSlice.toSlice`: the region in two orbifolds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.Ground

open OrbifoldSpace SkeinTriangle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y}

namespace LinkSlice

/-- Over the region the slice of a link is the ground. -/
theorem agreesAt (K : G.LinkSlice FloerSlice) {x : G.Space} (hx : G.point x ∈ G.region) :
    G.frame.AgreesAt K.slice.frame (fun z => K.point.symm (G.point z)) x ∧
      G.bundle.AgreesAt K.slice.bundle.toMetricBundle (fun z => K.point.symm (G.point z)) x := by
  obtain ⟨S, B, hB, h⟩ := K.isSlice
  let p : K.slice.Space ≃ₜ ConeManifold K.link := K.point
  have h0 : p (p.symm (G.point x)) = G.point x := p.apply_symm_apply _
  have h1 : S.AgreesAt K.slice.frame p.symm (G.point x) := h0 ▸ (h (p.symm (G.point x))).1.symm
  have h2 : B.AgreesAt K.slice.bundle.toMetricBundle p.symm (G.point x) := h0 ▸
    (h (p.symm (G.point x))).2.of_comp_eq ((MetricBundle.AgreesAlong.refl _).agreesAt
      (mem_univ _)) (.of_forall p.symm_apply_apply)
  exact ⟨h1.comp (hB.isIdentification.agreesAt (x := x) ⟨trivial, hx⟩),
    h2.comp (hB.agreesAlong_part.agreesAt (x := x) ⟨trivial, hx⟩)⟩

section

variable (K : G.LinkSlice FloerSlice) {W : Set Y} (hW : IsOpen W) (hGW : G.core ⊆ W)

/-- **The ground of the link `K`**, with the region `W`. -/
abbrev ground : Ground Y where
  base := G.base
  link := K.link
  Space := K.slice.Space
  point := K.point
  isLocalDiffeomorphAt x := by
    obtain ⟨S, B, -, h⟩ := K.isSlice
    obtain ⟨i, hi, h1, h2⟩ := (h x).1
    obtain ⟨e, he⟩ := h2 x hi
    exact ⟨i, e, he.toIsLift, h1.symm⟩
  frame := K.slice.frame
  det_pos hy := by
    obtain ⟨S, B, hB, h⟩ := K.isSlice
    exact hB.isPositiveOver.det_pos (fun x => by
      obtain ⟨i, hi, h1, h2⟩ := (h x).1
      exact ⟨i, hi, h1, h2.isPositive⟩) hy
  bundle := K.slice.bundle
  core := G.core
  isClosed_core := G.isClosed_core
  region := W
  isOpen_region := hW
  core_subset := hGW
  agreesAlong := .of_forall fun x hx => by
    obtain ⟨S, B, hB, h⟩ := K.isSlice
    obtain ⟨i, hi, h1, h2⟩ := (h x).1
    let p : K.slice.Space ≃ₜ ConeManifold K.link := K.point
    have h3 : K.slice.frame.formAlgebra.AgreesAt S.formAlgebra.toMetricBundle p x :=
      ⟨i, hi, h1, h2.isPositive, h2.formAlgebra_isIdentification.isCovered⟩
    have h4 : B.AgreesAt S.formAlgebra.toMetricBundle id (p x) := hB.agreesAlong.agreesAt hx.2
    have h5 : S.formAlgebra.AgreesAt K.slice.frame.formAlgebra.toMetricBundle p.symm (p x) :=
      h3.of_comp_eq ((MetricBundle.AgreesAlong.refl _).agreesAt (mem_univ x))
        (.of_forall p.symm_apply_apply)
    exact (h5.comp (h4.comp (h x).2)).congr (.of_forall fun z => (p.symm_apply_apply z).symm)

variable {K} {hW} {hGW} {C : ConeStructure (𝓡 3) Y}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}

/-- **Bundles of links** on the larger region. -/
theorem isLink_of_ground {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle T}
    (hF : (K.ground hW hGW).IsLink F) (hR : G.region ⊆ W) : G.IsLink F := by
  let a (z : G.Space) : K.slice.Space := K.point.symm (G.point z)
  have h0 (x : G.Space) : K.point (a x) = G.point x := K.point.apply_symm_apply _
  have h1 (x : G.Space) (hx : G.point x ∈ G.region) :
      a x ∈ ((K.ground hW hGW).part C).source :=
    ⟨trivial, (congrArg (· ∈ W) (h0 x)).mpr (hR hx)⟩
  exact ⟨hF.isPositiveOver, .of_forall fun x hx =>
    (MetricFrame.AgreesAt.comp (a := a) (hF.isIdentification.agreesAt (h1 x hx.2))
      (K.agreesAt hx.2).1).congr (.of_forall fun z => (h0 z).symm), .of_forall fun x hx =>
    (MetricBundle.AgreesAt.comp (a := a) (hF.agreesAlong_part.agreesAt (h1 x hx.2))
      (K.agreesAt hx.2).2).congr (.of_forall fun z => (h0 z).symm), hF.agreesAlong⟩

/-- **Bundles of surfaces** which stand still on the larger region. -/
theorem isTotal_of_ground {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F : QuaternionBundle T} (hF : (K.ground hW hGW).IsTotal F) (hR : G.region ⊆ W) :
    G.IsTotal F := by
  let a (z : G.Space) : K.slice.Space := K.point.symm (G.point z)
  have h0 (x : G.Space) : K.point (a x) = G.point x := K.point.apply_symm_apply _
  have h1 (x : ℝ × G.Space) (hx : G.point x.2 ∈ G.region) :
      Prod.map id a x ∈ ((K.ground hW hGW).still D).source :=
    ⟨trivial, trivial, (congrArg (· ∈ W) (h0 x.2)).mpr (hR hx)⟩
  exact ⟨hF.isPositiveOver, .of_forall fun x hx =>
    (MetricFrame.AgreesAt.comp (a := Prod.map id a) (hF.isIdentification.agreesAt (h1 x hx.2.2))
      ((K.agreesAt hx.2.2).1.prodMap x.1)).congr (.of_forall fun z => Prod.ext rfl (h0 z.2).symm),
    .of_forall fun x hx =>
    (MetricBundle.AgreesAt.comp (a := Prod.map id a) (hF.agreesAlong_still.agreesAt (h1 x hx.2.2))
      ((K.agreesAt hx.2.2).2.prodMap x.1)).congr (.of_forall fun z => Prod.ext rfl (h0 z.2).symm),
    hF.agreesAlong⟩

variable (K hW hGW) in
/-- The link as one on its own ground. -/
def self : (K.ground hW hGW).LinkSlice FloerSlice where
  link := K.link
  subset_agreeSet := (subset_univ _).trans ConeStructure.agreeSet_self.ge
  slice := K.slice
  point := K.point
  isSlice := by
    obtain ⟨S, B, hB, h⟩ := K.isSlice
    exact ⟨S, B, ⟨hB.isPositiveOver, .of_forall fun x _ => (h x).1, .of_forall fun x _ => (h x).2,
      hB.agreesAlong⟩, h⟩

/-- A link on the larger region as one on the first ground. -/
def toGround (hR : G.region ⊆ W) (K' : (K.ground hW hGW).LinkSlice FloerSlice) :
    G.LinkSlice FloerSlice where
  link := K'.link
  subset_agreeSet x hx := ConeStructure.mem_agreeSet_trans (K.subset_agreeSet hx)
    (K'.subset_agreeSet (closure_mono hR hx))
  slice := K'.slice
  point := K'.point
  isSlice := by
    obtain ⟨S, B, hB, h⟩ := K'.isSlice
    exact ⟨S, B, isLink_of_ground hB hR, h⟩

/-- **Maps of surfaces** which stand still on the larger region. -/
theorem IsMap.toGround {K₁ K₂ : (K.ground hW hGW).LinkSlice FloerSlice} {D : Set (ℝ × Y)}
    {a b : ℝ} {m : K₁.slice.homology →+ K₂.slice.homology} (h : K₁.IsMap K₂ D a b m)
    (hR : G.region ⊆ W) : (toGround hR K₁).IsMap (toGround hR K₂) D a b m := by
  obtain ⟨X, ⟨hab, E, hE, hJ, hED, hX⟩, hm⟩ := h
  obtain ⟨T, F, i, hF, hc, hc', hi⟩ := hX.exists_isEmbedded
  refine ⟨X, ⟨hab, E, ⟨fun p hp => ?_, hE.early, hE.late⟩, hJ, hED, hX.disjoint, T, F, i,
    isTotal_of_ground hF hR, hc, hc', hi⟩, hm⟩
  obtain ⟨k, l, hk, hl, h1⟩ := K.subset_agreeSet hp.2
  exact ConeStructure.mem_agreeSet_trans (C := G.link.comap contMDiff_snd surjective_mfderiv_snd)
    (C' := K.link.comap contMDiff_snd surjective_mfderiv_snd)
    ⟨k, l, hk, hl, h1.comp (φ := (Prod.snd : ℝ × Y → Y)) contMDiff_snd⟩
    (hE.region ⟨trivial, closure_mono hR hp.2⟩)

end

section

variable (K K' : G.LinkSlice FloerSlice)

/-- The region in the orbifolds of two links. -/
def toSlice : OpenPartialHomeomorph K.slice.Space K'.slice.Space :=
  (K.point.trans K'.point.symm).toOpenPartialHomeomorph.restrOpen (K.point ⁻¹' G.region)
    (G.isOpen_region.preimage K.point.continuous)

theorem isCopy {A : Set K.slice.Space} (hA : A ⊆ K.point ⁻¹' G.region) :
    IsCopy K.slice K'.slice (K.toSlice K') (fun _ => .refl ℝ ℍ[ℝ]) A := by
  have h1 : K.slice.bundle.AgreesAlong K'.slice.bundle.toMetricBundle (K.toSlice K') :=
    .of_forall fun x hx => by
      let a (z : K.slice.Space) : G.Space := G.point.symm (K.point z)
      have h0 (z : K.slice.Space) : G.point (a z) = K.point z := G.point.apply_symm_apply _
      have h1 : K.slice.bundle.AgreesAt G.bundle.toMetricBundle a x := by
        have h2 := (K.agreesAt (x := a x) ((congrArg (· ∈ G.region) (h0 x)).mpr hx.2)).2
        have h3 : K.point.symm (G.point (a x)) = x := by rw [h0, K.point.symm_apply_apply]
        exact h3 ▸ h2.of_comp_eq ((MetricBundle.AgreesAlong.refl _).agreesAt (mem_univ _))
          (.of_forall fun z => by simp [a])
      exact (MetricBundle.AgreesAt.comp (a := a) (K'.agreesAt (x := a x)
        ((congrArg (· ∈ G.region) (h0 x)).mpr hx.2)).2 h1).congr
          (.of_forall fun z => congrArg K'.point.symm (h0 z).symm)
  exact ⟨h1.isPositive, fun _ _ _ => rfl, h1.isCovered, fun x hx => ⟨trivial, hA hx⟩⟩

end

end LinkSlice

end FurtherProofs.Orbifold.Ground
