/-
A map of a closed four-manifold which puts a handle over each triangle at an edge.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Cell
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TorusSheet
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The twist of a product of a disc and a sphere

The function of a sheet with a handle is a map of the product of a plane and a sphere to the sphere,
the second coordinate far out.  In a product of a disc and a sphere in a closed four-manifold it
gives a map of this manifold to itself.

## Main definitions

* `HandleCalculus.Gompf.sheetMap`: the map to the sphere.
* `HandleCalculus.Gompf.twistMap`: the map of the manifold.

## Main results

* `HandleCalculus.Gompf.continuous_twistMap`: it is continuous.
* `HandleCalculus.Gompf.IsCellTube.homotopic_id`: maps which move the points of a ball are homotopic
  to the identity.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-! ### The map to the sphere -/

open Classical in
/-- The function of a sheet, with its infinite values. -/
def sheetMap (p : ℂ × OnePoint ℂ) : OnePoint ℂ :=
  p.2.elim .infty fun y =>
    if (p.1, y) ∈ sheetDomain then (sheet (p.1, y) : OnePoint ℂ) else .infty

@[simp]
theorem sheetMap_infty (x : ℂ) : sheetMap (x, .infty) = .infty :=
  rfl

theorem sheetMap_coe_of_mem {p : ℂ × ℂ} (hp : p ∈ sheetDomain) : sheetMap (p.1, p.2) = sheet p :=
  if_pos hp

theorem sheetMap_coe_of_notMem {p : ℂ × ℂ} (hp : p ∉ sheetDomain) : sheetMap (p.1, p.2) = .infty :=
  if_neg hp

/-- The finite values. -/
theorem sheetMap_eq_coe_iff {p : ℂ × OnePoint ℂ} {v : ℂ} :
    sheetMap p = v ↔ ∃ y : ℂ, p.2 = y ∧ (p.1, y) ∈ sheetDomain ∧ sheet (p.1, y) = v := by
  obtain ⟨x, z⟩ := p
  induction z using OnePoint.rec with
  | infty => simp
  | coe y =>
    by_cases h : (x, y) ∈ sheetDomain
    · simp [sheetMap_coe_of_mem h, h]
    · simp [sheetMap_coe_of_notMem h, h]

/-- The part where the map is not the second coordinate. -/
def sheetCore : Set (ℂ × OnePoint ℂ) :=
  Prod.map id (↑) '' closedBall (0 : ℂ × ℂ) 2

theorem isCompact_sheetCore : IsCompact sheetCore :=
  (isCompact_closedBall _ _).image (continuous_id.prodMap OnePoint.continuous_coe)

theorem sheetMap_eq_snd {p : ℂ × OnePoint ℂ} (hp : p ∉ sheetCore) : sheetMap p = p.2 := by
  obtain ⟨x, z⟩ := p
  induction z using OnePoint.rec with
  | infty => rfl
  | coe y =>
    have h1 : 4 ≤ gauge (x, y) := by
      have h2 : 2 < ‖(x, y)‖ := by
        by_contra h2
        exact hp ⟨(x, y), by simpa using h2, rfl⟩
      nlinarith [norm_sq_le_gauge (x, y)]
    rw [sheetMap_coe_of_mem (sheet_eq_snd h1).1, (sheet_eq_snd h1).2]

theorem continuous_sheetMap : Continuous sheetMap := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ sheetCore
  · obtain ⟨q, -, rfl⟩ := hp
    refine (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff.1 ?_
    by_cases hq : q ∈ sheetDomain
    · refine (OnePoint.continuous_coe.continuousAt.comp
        (contDiffAt_sheet hq).continuousAt).congr ?_
      filter_upwards [isOpen_sheetDomain.mem_nhds hq] with r hr
      exact (sheetMap_coe_of_mem hr).symm
    · rw [ContinuousAt, show (sheetMap ∘ Prod.map id (↑)) q = OnePoint.infty from
        sheetMap_coe_of_notMem hq, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      intro s hs
      obtain ⟨C, hC⟩ := hs.2.isBounded.exists_norm_le
      filter_upwards [eventually_lt_norm_sheet hq C] with r hr
      by_cases h : r ∈ sheetDomain
      · exact .inl ⟨sheet r, fun h1 => (hr h).not_ge (hC _ h1), (sheetMap_coe_of_mem h).symm⟩
      · exact .inr (sheetMap_coe_of_notMem h)
  · refine continuous_snd.continuousAt.congr ?_
    filter_upwards [isCompact_sheetCore.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact (sheetMap_eq_snd hq).symm

/-! ### The map of the manifold -/

section TwistMap

variable {X : Type*} {κ : ℂ × OnePoint ℂ → X} {q : X}

open Classical in
/-- The map given by the function of the sheet in the product `κ` of a disc and a sphere. -/
def twistMap (κ : ℂ × OnePoint ℂ → X) (q : X) : X :=
  if h : ∃ p, κ p = q then κ (h.choose.1, sheetMap h.choose) else q

theorem twistMap_apply (hκ : Injective κ) (p : ℂ × OnePoint ℂ) :
    twistMap κ (κ p) = κ (p.1, sheetMap p) := by
  have h : ∃ p', κ p' = κ p := ⟨p, rfl⟩
  rw [twistMap, dif_pos h, hκ h.choose_spec]

theorem twistMap_of_notMem_range (h : q ∉ range κ) : twistMap κ q = q :=
  dif_neg h

theorem twistMap_eq_self (hκ : Injective κ) (h : q ∉ κ '' sheetCore) : twistMap κ q = q := by
  by_cases hq : q ∈ range κ
  · obtain ⟨p, rfl⟩ := hq
    rw [twistMap_apply hκ, sheetMap_eq_snd fun hp => h (mem_image_of_mem κ hp)]
  · exact twistMap_of_notMem_range hq

theorem twistMap_mem_range_iff (hκ : Injective κ) : twistMap κ q ∈ range κ ↔ q ∈ range κ := by
  by_cases hq : q ∈ range κ
  · obtain ⟨p, rfl⟩ := hq
    exact iff_of_true ⟨_, (twistMap_apply hκ p).symm⟩ (mem_range_self p)
  · rw [twistMap_of_notMem_range hq]

/-- **The map is continuous.** -/
theorem continuous_twistMap [TopologicalSpace X] [T2Space X] (hκ : IsOpenEmbedding κ) :
    Continuous (twistMap κ) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q ∈ κ '' sheetCore
  · obtain ⟨p, -, rfl⟩ := hq
    refine hκ.continuousAt_iff.1 ((hκ.continuous.comp
      (continuous_fst.prodMk continuous_sheetMap)).continuousAt.congr ?_)
    exact .of_forall fun p => (twistMap_apply hκ.injective p).symm
  · refine continuousAt_id.congr ?_
    filter_upwards [(isCompact_sheetCore.image hκ.continuous).isClosed.isOpen_compl.mem_nhds hq]
      with r hr
    exact (twistMap_eq_self hκ.injective hr).symm

end TwistMap

/-- **A map which moves the points of a ball** is homotopic to the identity. -/
theorem IsCellTube.homotopic_id {N : ClosedFour} {k l : ℕ} {φ : CellModel k l → N.carrier}
    (hφ : IsCellTube N φ) {g : C(N.carrier, N.carrier)} {K : Set N.carrier} (hK : IsClosed K)
    (hKφ : K ⊆ range φ) (hg : ∀ q ∉ K, g q = q) (hgφ : MapsTo g (range φ) (range φ)) :
    (ContinuousMap.id N.carrier).Homotopic g := by
  classical
  let H : unitInterval × N.carrier → N.carrier := fun p =>
    if p.2 ∈ range φ then φ ((1 - p.1 : ℝ) • invFun φ p.2 + (p.1 : ℝ) • invFun φ (g p.2)) else p.2
  have hφi : ContinuousOn (invFun φ) (range φ) := hφ.continuousOn_invFun
  have hH0 : ∀ p, p.2 ∉ K → H p = p.2 := fun p hp => by
    by_cases h : p.2 ∈ range φ
    · rw [show H p = _ from if_pos h, hg _ hp, ← add_smul, sub_add_cancel, one_smul, invFun_eq h]
    · exact if_neg h
  have hH : Continuous H := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ range φ
    · have h1 : ContinuousAt (fun p : unitInterval × N.carrier => invFun φ p.2) p :=
        (hφi.continuousAt (hφ.isOpen_range.mem_nhds hp)).comp continuousAt_snd
      have h2 : ContinuousAt (fun p : unitInterval × N.carrier => invFun φ (g p.2)) p :=
        ContinuousAt.comp (g := invFun φ) (f := fun p : unitInterval × N.carrier => g p.2)
          (hφi.continuousAt (hφ.isOpen_range.mem_nhds (hgφ hp)))
          (g.continuous.comp continuous_snd).continuousAt
      have h3 : ContinuousAt (fun p : unitInterval × N.carrier => (p.1 : ℝ)) p :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      refine (hφ.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
        ((((continuousAt_const (y := (1 : ℝ))).sub h3).smul h1).add (h3.smul h2))).congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hφ.isOpen_range.mem_nhds hp)] with r hr
      exact (if_pos hr).symm
    · refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds fun h => hp (hKφ h))] with r hr
      exact (hH0 r hr).symm
  refine ⟨⟨⟨H, hH⟩, fun q => ?_, fun q => ?_⟩⟩
  · by_cases h : q ∈ K
    · show H (0, q) = q
      rw [show H (0, q) = _ from if_pos (hKφ h)]
      simp [invFun_eq (hKφ h)]
    · exact hH0 _ h
  · by_cases h : q ∈ K
    · show H (1, q) = g q
      rw [show H (1, q) = _ from if_pos (hKφ h)]
      simp [invFun_eq (hgφ (hKφ h))]
    · exact (hH0 _ h).trans (hg q h).symm

end HandleCalculus.Gompf
