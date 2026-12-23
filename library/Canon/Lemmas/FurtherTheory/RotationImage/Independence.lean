/-
The rotation depends only on the orientation of the surface.
-/
import Canon.Lemmas.FurtherTheory.RotationImage.Basic
import Canon.Lemmas.FurtherTheory.RotationImage.CommonLift
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.RotationCuspFlag
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.FaceNames

/-!
# Independence of the triangulation

On a Farey set the rotation images are the systems that have at each cusp the old flag of the cusp
that follows it along the boundary.  This condition sees the cyclic order of the cusps alone.  Two
triangulations whose faces preserve one orientation lift to one Farey set, so they have the same
rotation images.

## Main results

* `FurtherTheory.RotationImage.isRotationImage_iff_cuspFlags`: the rotation on the cusps.
* `FurtherTheory.RotationImage.isRotationImage_iff_of_alike`: independence of the triangulation.
-/

open FareySet FareySet.IdealTriangulation Surface FockGoncharov Filter Topology
open GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.RotationImage

universe u v

section Cusps

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] {P : Finset M}
  {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  {p : X → ↥((P : Set M)ᶜ)} {C : Type*} [CircularOrder C] {G : Type*} [Group G] [MulAction G C]
  [MulAction G X] {cusp : C → Filter X} {ι : Type*} {n : ℕ}
  {T : FareySet.IdealTriangulation G p cusp ι}
  {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι} {π : C × C × C → Fin n × Fin 3}

omit [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] in
/-- Two cusps that follow each other have a lifted face. -/
theorem exists_isCorner_of_isFollower (T : FareySet.IdealTriangulation G p cusp ι) {c x : C}
    (hf : IsFollower c x) : ∃ y, IsCorner T.label c x y := by
  obtain ⟨a, b, d, hab, hbd, had⟩ := T.exists_three
  obtain ⟨w, hwc, hwx⟩ : ∃ w, w ≠ c ∧ w ≠ x := by
    by_cases h1 : a ≠ c ∧ a ≠ x
    · exact ⟨a, h1⟩
    by_cases h2 : b ≠ c ∧ b ≠ x
    · exact ⟨b, h2⟩
    refine ⟨d, fun e => ?_, fun e => ?_⟩ <;> grind
  have hw : sbtw x w c := by
    rcases sbtw_or_sbtw hf.1 hwc.symm hwx.symm with h | h
    · exact h.cyclic_left
    · exact absurd h (hf.2 w)
  obtain ⟨y, hy, hxy, hyc⟩ := T.exists_face
    (show T.IsEdge s(x, c) by rw [Sym2.eq_swap]; exact hf.isEdge T) hw
  exact ⟨y, hy.cyclic_right, hf.isEdge T, hxy, hyc⟩

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
/-- The marked point at a lifted corner is the limit of its cusp. -/
theorem cornerPoint_eq_of_isCorner (hL : HasFaceLifts p cusp T.label μ π) {v x y : C}
    (h : IsCorner T.label v x y) {q : P}
    (hq : Tendsto (fun z => (p z : M)) (cusp v) (𝓝 (q : M))) :
    cornerPoint μ (π (v, x, y)) = q := by
  obtain ⟨L, -, hLp, hLv, -, -⟩ := hL v x y h
  refine (eq_cornerPoint ?_).symm
  rw [comap_single_eq]
  exact (hq.comp hLv).congr fun z => congrArg Subtype.val (hLp z)

/-- **The rotation on the cusps.**  The rotation images are the systems with the same local system
that have at each cusp the old flag of the cusp to which the rotation of the cusps sends it. -/
theorem isRotationImage_iff_cuspFlags {L L' : FramedLocalSystem K m P} (hp : Continuous p)
    (hπ : IsCornerMap G T.label μ.side π) (hL : HasFaceLifts p cusp T.label μ π) {φ : C ≃ C}
    (hφ : ∀ v x, IsFollower v x → φ v = x) (hφ' : ∀ v, φ v ≠ v → IsFollower v (φ v)) :
    IsRotationImage μ L L' ↔ L'.localSystem = L.localSystem ∧ ∀ c e Φ,
      IsCuspFlag L' hp (cusp c) e Φ ↔ IsCuspFlag L hp (cusp (φ c)) e Φ := by
  have := locallyPathConnectedSpace_cover T μ
  refine ⟨fun h => ⟨h.1, isCuspFlag_iff_of_isRotationImage hp hπ hL hφ hφ' h⟩, fun ⟨hls, h⟩ => ?_⟩
  choose H hH using fun f i => exists_isCornerFlag μ L f i triangleCentre
  choose H' hH' using fun f i => exists_isCornerFlag μ L' f i triangleCentre
  have hend := isCuspEnd_cusp T
  refine (isRotationImage_iff hH hH').2 ⟨hls, fun f i hi => ?_, fun f k hk => ?_⟩
  · obtain ⟨v, x, y, hc, hπc⟩ := hπ.surj (f, i)
    obtain ⟨l, hl, hlp, hlv, -, -⟩ := hL v x y hc
    rw [hπc] at hlp hlv
    have hfix : φ v = v := by
      by_contra hne
      have hf := hφ' v hne
      obtain ⟨y', hc'⟩ := exists_isCorner_of_isFollower T hf
      obtain ⟨q, hq⟩ := (hend v).exists_tendsto hp
      have hb := (cornerPoint_mem_boundary
        ((isFollower_iff_isBoundaryEdge T hπ hc').1 hf)).1
      rw [Prod.mk.eta, cornerPoint_eq_of_isCorner hL hc' hq,
        ← cornerPoint_eq_of_isCorner hL hc hq, hπc] at hb
      exact hi hb
    have h0 := (isCornerFlag_iff_isCuspFlag (hp := hp) (hend v) hl hlp hlv _).1 (hH' f i)
    rw [h, hfix] at h0
    exact ((isCornerFlag_iff_isCuspFlag (hp := hp) (hend v) hl hlp hlv _).2 h0).unique (hH f i)
  · obtain ⟨v, x, y, hc, hπc⟩ := hπ.surj (f, k)
    obtain ⟨l, hl, hlp, hlv, hlx, -⟩ := hL v x y hc
    rw [hπc] at hlp hlv hlx
    have hf : IsFollower v x := (isFollower_iff_isBoundaryEdge T hπ hc).2 (by rw [hπc]; exact hk)
    have h0 := (isCornerFlag_iff_isCuspFlag (hp := hp) (hend v) hl hlp hlv _).1 (hH' f k)
    rw [h, hφ v x hf] at h0
    exact ((isCornerFlag_iff_isCuspFlag (hp := hp) (hend x) hl hlp hlx _).2 h0).unique
      (hH f (k + 1))

end Cusps

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {g b : ℕ} {F F' E E' : Type*}

/-- **The rotation does not depend on the triangulation**: two triangulations of the surface whose
faces preserve one orientation have the same rotation images. -/
theorem isRotationImage_iff_of_alike (hM : Surface.IsOfType M g b 0)
    {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
    {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'}
    {D : Type u} [TopologicalSpace D] {τ : Surface.IdealTriangulation D Unit (Fin 3)}
    {o₀ : TopManifold.Orientation 2 D} {o : TopManifold.Orientation 2 M}
    {χ : F → D → ↥((P : Set M)ᶜ)} {χ' : F' → D → ↥((P : Set M)ᶜ)}
    (hχ : T.IsFaceMapFamily τ χ) (hχ' : T'.IsFaceMapFamily τ χ')
    (ho : ∀ f, o₀.PreservesOn o (fun x => (χ f x : M)) Set.univ)
    (ho' : ∀ f, o₀.PreservesOn o (fun x => (χ' f x : M)) Set.univ)
    (L L' : FramedLocalSystem K m P) : IsRotationImage T L L' ↔ IsRotationImage T' L L' := by
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOfType hM
  have := T.finite_faces
  have := T'.finite_faces
  have := Fintype.ofFinite F
  have := Fintype.ofFinite F'
  set e := (Fintype.equivFin F).symm
  set e' := (Fintype.equivFin F').symm
  rw [← isRotationImage_renamedFaces T e L L', ← isRotationImage_renamedFaces T' e' L L']
  obtain ⟨G, C, _, _, _, X, _, _, _, p, cusp, U, U', ν, π, π', hπ, hL, hπ', hL'⟩ :=
    exists_common_lift hM (μ := renamedFaces T e) (μ' := renamedFaces T' e')
      (χ := fun f => χ (e f)) (χ' := fun f => χ' (e' f)) (fun f x => hχ (e f) x)
      (fun f x => hχ' (e' f) x) (fun f => ho (e f)) fun f => ho' (e' f)
  obtain ⟨φ, -, -, hφ, hφ'⟩ := exists_boundaryRotation U
  have hp : Continuous p := U.isQuotientCoveringMap.isCoveringMap.continuous
  rw [← isRotationImage_relabel (T := renamedFaces T' e') ν.symm,
    isRotationImage_iff_cuspFlags hp hπ hL hφ hφ',
    isRotationImage_iff_cuspFlags hp hπ' hL' hφ hφ']

end FurtherTheory.RotationImage
