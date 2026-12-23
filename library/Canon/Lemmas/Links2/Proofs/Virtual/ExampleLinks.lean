/-
The example links in the thickened sphere and in the thickened torus.
-/
import Canon.Lemmas.Virtual.ExampleLinks
import Canon.Published2.VirtualLink.Hopf
import Canon.Published2.VirtualLink.Latitudes

/-!
# Trivial links and the virtual Hopf link

The proofs use three links in thickened surfaces: the equator of the sphere, two circles of latitude
of the sphere, and a meridian above a longitude of the torus.  They are the official trivial links
and the official virtual Hopf link, for particular latitudes and heights.

## Main results

* `Published2.Links.Virtual.link_hopf_eq_virtualHopf`: the virtual Hopf links are equal.
* `Published2.Links.Virtual.link_latitudes_eq_unknotS2`: the trivial knots are equal.
* `Published2.Links.Virtual.link_latitudes_eq_splitS2`: the trivial links of two components are
  equal.
-/

open Virtual.Witnesses

namespace Published2.Links.Virtual

/-- **The virtual Hopf links agree**: the official one with the meridian at the height `2/3` and the
longitude at the height `1/3` is `Virtual.Witnesses.virtualHopf`. -/
theorem link_hopf_eq_virtualHopf :
    (VirtualLink.hopf twoThirds_mem_Ioo third_mem_Ioo third_ne_twoThirds.symm).link =
      virtualHopf :=
  Knot.Link.ext <| Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩

/-- The components of the official trivial links are the circles of latitude of the proofs, at the
height `1/2`. -/
theorem link_latitudes_apply {n : ℕ} [NeZero n] (c : Fin n ↪ Set.Ioo (-1 : ℝ) 1) (i : Fin n) (t : ℝ)
    {r z : ℝ} (hr : 0 ≤ r) (hz : (c i : ℝ) = z) (h : r ^ 2 + z ^ 2 = 1) :
    (VirtualLink.latitudes c).link i t = (latitude r z h t, half) := by
  have hr : √(1 - (c i : ℝ) ^ 2) = r := by
    rw [sub_eq_of_eq_add (hz.symm ▸ h.symm), Real.sqrt_sq hr]
  refine Prod.ext (Subtype.ext ?_) rfl
  change !₂[√(1 - (c i : ℝ) ^ 2) * Real.cos t, √(1 - (c i : ℝ) ^ 2) * Real.sin t, (c i : ℝ)] = _
  rw [hr, hz, latitude_coe]

/-- **The trivial knots agree**: the official trivial link with one circle, of the latitude `0`, is
`Virtual.Witnesses.unknotS2`. -/
theorem link_latitudes_eq_unknotS2 {c : Fin 1 ↪ Set.Ioo (-1 : ℝ) 1} (hc : (c 0 : ℝ) = 0) :
    (VirtualLink.latitudes c).link = unknotS2 :=
  Knot.Link.ext <| Fin.forall_fin_one.2 fun t => link_latitudes_apply c 0 t zero_le_one hc (by simp)

/-- **The trivial links of two components agree**: the official one with the latitudes `3/5` and
`-3/5` is `Virtual.Witnesses.splitS2`. -/
theorem link_latitudes_eq_splitS2 {c : Fin 2 ↪ Set.Ioo (-1 : ℝ) 1}
    (hc : ∀ i, (c i : ℝ) = splitHeight i) : (VirtualLink.latitudes c).link = splitS2 :=
  Knot.Link.ext fun i t => link_latitudes_apply c i t (by norm_num) (hc i) (splitHeight_sq i)

end Published2.Links.Virtual
