/-
A group of Möbius transformations as a group of holomorphic maps of part of the plane.
-/
import Canon.Lemmas.Hyperbolic.SphereMoebiusAction
import Canon.Lemmas.Kleinian.Deformation.Representation
import Canon.Lemmas.Kleinian.Skinning.Tiling

/-!
# The tiling of a discontinuity set

A countable subgroup `G` of `PSL(2, ℂ)` which acts on an invariant open set `Ω` of the sphere
with finite multiplicity acts by holomorphic maps on the finite points of `Ω` off the orbit of
`∞`, and there it has a fundamental set.

## Main definitions

* `Kleinian.Skinning.planeMap`: the map of the plane of an element of `PSL(2, ℂ)`.
* `Kleinian.Skinning.finitePart`: the points of a set none of whose translates is `∞`.

## Main results

* `Kleinian.Skinning.exists_isTiling_finitePart`: the tiling.
* `Kleinian.Skinning.volume_preimage_diff_finitePart`: only a null set of points is left out.
-/

open MeasureTheory Set Topology
open Hyperbolic Kleinian.Deformation Kleinian.PoincareSeries
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Skinning

/-- The map of the plane of an element of `PSL(2, ℂ)`. -/
def planeMap (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : ℂ → ℂ :=
  moebiusMap a.out

variable (a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

/-- The action on the sphere is that of a chosen matrix. -/
theorem sphereMoebius_eq_out (x : OnePoint ℂ) :
    sphereMoebius a x = moebiusAtInfinity a.out x := by
  conv_lhs => rw [← QuotientGroup.out_eq' a]
  exact sphereMoebius_mk _ _

/-- Where the image is finite, the map of the plane gives it. -/
theorem coe_planeMap {z : ℂ} (h : sphereMoebius a (z : OnePoint ℂ) ≠ ∞) :
    ((planeMap a z : ℂ) : OnePoint ℂ) = sphereMoebius a (z : OnePoint ℂ) := by
  rw [sphereMoebius_eq_out] at h ⊢
  exact (moebiusAtInfinity_coe_of_ne (denom_ne_zero_of_ne_infty h)).symm

/-- Each element moves the sphere continuously. -/
theorem continuous_sphereMoebius : Continuous fun x => sphereMoebius a x := by
  simp only [sphereMoebius_eq_out]
  exact OnePoint.continuous_gl_smul _

/-- An element other than the identity fixes at most countably many points of the plane. -/
theorem countable_fixed (ha : a ≠ 1) :
    {z : ℂ | sphereMoebius a (z : OnePoint ℂ) = z}.Countable := by
  by_contra hc
  have hinf : {z : ℂ | sphereMoebius a (z : OnePoint ℂ) = z}.Infinite :=
    fun h => hc h.countable
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq 3
  obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := Finset.card_eq_three.1 hcard
  have hfix : ∀ p ∈ ({x, y, w} : Finset ℂ),
      moebiusAtInfinity a.out (p : OnePoint ℂ) = p := fun p hp => by
    rw [← sphereMoebius_eq_out]
    exact hs hp
  obtain ⟨g, hg0, hg1, hginf⟩ := exists_moebiusAtInfinity_three
    (OnePoint.coe_injective.ne hxy) (OnePoint.coe_injective.ne hxw) (OnePoint.coe_injective.ne hyw)
  have key : ∀ p q, moebiusAtInfinity g p = q → moebiusAtInfinity a.out p = p →
      moebiusAtInfinity (g * a.out * g⁻¹) q = q := fun p q hpq hp => by
    rw [← hpq, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hp]
  have h := eq_or_eq_neg_one_of_fixed (key _ _ hg0 (hfix x (by simp)))
    (key _ _ hg1 (hfix y (by simp))) (key _ _ hginf (hfix w (by simp)))
  apply ha
  rw [← QuotientGroup.out_eq' a]
  rcases h with h | h
  · rw [show a.out = 1 by simpa [mul_eq_one_iff_eq_inv] using h, QuotientGroup.mk_one]
  · have : a.out = -1 := by
      have h' := congrArg (fun m => g⁻¹ * m * g) h
      simpa [mul_assoc] using h'
    rw [this, coe_neg_eq, QuotientGroup.mk_one]

variable {G : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)} {Ω : Set (OnePoint ℂ)}

/-- The finite points of `Ω` none of whose translates under `G` is `∞`. -/
def finitePart (G : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
    (Ω : Set (OnePoint ℂ)) : Set ℂ :=
  {z | (z : OnePoint ℂ) ∈ Ω ∧ ∀ a ∈ G, sphereMoebius a (z : OnePoint ℂ) ≠ ∞}

/-- On the finite part the maps of the plane give the action. -/
theorem coe_planeMap_of_mem {z : ℂ} (hz : z ∈ finitePart G Ω) (a : G) :
    ((planeMap a z : ℂ) : OnePoint ℂ) = sphereMoebius a (z : OnePoint ℂ) :=
  coe_planeMap _ (hz.2 a a.2)

/-- The finite part leaves out a null set. -/
theorem volume_preimage_diff_finitePart [Countable G] :
    volume ((((↑) : ℂ → OnePoint ℂ) ⁻¹' Ω) \ finitePart G Ω) = 0 := by
  refine measure_mono_null (t := ⋃ a : G, {z : ℂ | sphereMoebius a (z : OnePoint ℂ) = ∞})
    (fun z hz => ?_) (measure_iUnion_null fun a => ?_)
  · obtain ⟨a, ha, he⟩ : ∃ a ∈ G, sphereMoebius a (z : OnePoint ℂ) = ∞ := by
      by_contra h
      push Not at h
      exact hz.2 ⟨hz.1, h⟩
    exact mem_iUnion.2 ⟨⟨a, ha⟩, he⟩
  · exact (Set.Subsingleton.measure_zero (fun x hx y hy =>
      OnePoint.coe_injective ((sphereMoebius (a : _)).injective (hx.trans hy.symm))) _)

/-- **The tiling of a discontinuity set.** -/
theorem exists_isTiling_finitePart [Countable G] (hΩ : IsOpen Ω)
    (hinv : ∀ a ∈ G, ∀ x ∈ Ω, sphereMoebius a x ∈ Ω)
    (hfin : ∀ x ∈ Ω, ∃ V ∈ 𝓝 x, {a : G | (sphereMoebius a '' V ∩ V).Nonempty}.Finite) :
    ∃ F, IsTiling (fun a : G => planeMap a) (finitePart G Ω) F := by
  have hmem : ∀ a : G, MapsTo (planeMap a) (finitePart G Ω) (finitePart G Ω) := fun a z hz => by
    refine ⟨?_, fun b hb => ?_⟩
    · rw [coe_planeMap_of_mem hz]; exact hinv a a.2 _ hz.1
    · rw [coe_planeMap_of_mem hz, ← Equiv.Perm.mul_apply, ← map_mul]
      exact hz.2 _ (mul_mem hb a.2)
  refine exists_isTiling ?_ (fun a z hz => ?_) hmem (fun z hz => ?_) (fun a b z hz => ?_)
    (fun c hc => ?_) fun a ha => ?_
  · -- orbit points of `∞` do not accumulate in `Ω`
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨V, hV, hfinV⟩ := hfin _ hz.1
    by_cases hex : ∃ b : G, sphereMoebius b ∞ ∈ V
    · obtain ⟨b, hb⟩ := hex
      set O := (fun c : G => sphereMoebius (c * b) ∞) ''
        {c : G | (sphereMoebius c '' V ∩ V).Nonempty}
      have hzO : (z : OnePoint ℂ) ∉ O := by
        rintro ⟨c, -, hc⟩
        refine hz.2 _ (inv_mem (c * b).2) ?_
        rw [← hc, map_inv]
        exact Equiv.Perm.inv_eq_iff_eq.2 rfl
      filter_upwards [OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (Filter.inter_mem
        (Filter.inter_mem hV (hΩ.mem_nhds hz.1)) ((hfinV.image _).isClosed.isOpen_compl.mem_nhds
          hzO))] with w hw
      refine ⟨hw.1.2, fun a ha he => hw.2 ⟨⟨a, ha⟩⁻¹ * b⁻¹, ?_, ?_⟩⟩
      · refine ⟨_, ⟨_, hb, rfl⟩, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← map_mul, ← Subgroup.coe_mul, inv_mul_cancel_right]
        rw [InvMemClass.coe_inv, map_inv, ← he, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact hw.1.1
      · change sphereMoebius _ ∞ = _
        rw [← Subgroup.coe_mul, inv_mul_cancel_right, InvMemClass.coe_inv, map_inv, ← he,
          Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    · filter_upwards [OnePoint.continuous_coe.continuousAt.preimage_mem_nhds
        (Filter.inter_mem hV (hΩ.mem_nhds hz.1))] with w hw
      refine ⟨hw.2, fun a ha he => hex ⟨⟨a, ha⟩⁻¹, ?_⟩⟩
      rw [InvMemClass.coe_inv, map_inv, ← he, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
      exact hw.1
  · refine (differentiableAt_moebiusMap (denom_ne_zero_of_ne_infty ?_)).differentiableWithinAt
    rw [← sphereMoebius_eq_out]
    exact hz.2 a a.2
  · refine OnePoint.coe_injective ?_
    rw [coe_planeMap_of_mem hz]
    simp
  · refine OnePoint.coe_injective ?_
    rw [coe_planeMap_of_mem hz, coe_planeMap_of_mem (hmem b hz), coe_planeMap_of_mem hz]
    simp
  · obtain ⟨V, hV, hfinV⟩ := hfin _ hc.1
    refine ⟨_, OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hV,
      hfinV.subset fun a ha => ?_⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hq⟩ := ha
    exact ⟨_, ⟨_, hw.1, rfl⟩, coe_planeMap_of_mem hw.2 a ▸ hq⟩
  · refine ((countable_fixed _ fun h => ha (Subtype.ext h)).mono fun z hz => ?_).measure_zero _
    change sphereMoebius _ _ = _
    rw [← coe_planeMap_of_mem hz.1, hz.2]

end Kleinian.Skinning
