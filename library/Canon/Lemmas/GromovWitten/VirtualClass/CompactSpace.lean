/-
The moduli space of stable maps is compact.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Compact.LimitFibreMap
import Canon.Lemmas.GromovWitten.VirtualClass.FibreTopology
import Canon.Lemmas.GromovWitten.VirtualClass.ModelParameters
import Canon.Lemmas.GromovWitten.VirtualClass.UniformValues
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact

/-!
# The space of stable maps is compact

Along an ultrafilter of stable maps there are three points `q i` of the sphere with neighbourhoods
over which the maps are unramified.  The domains of the maps, marked by the fibres over the points
`q i`, converge to a stable curve, which is the domain of a limit of the maps.

## Main results

* `GromovWitten.FixedMaps.StableMap.compactSpace_stableMaps`.
-/

open Filter Function Set Topology StableMappingClass.Moduli

namespace GromovWitten.FixedMaps.StableMap

/-- **The moduli space of stable maps is compact.** -/
theorem compactSpace_stableMaps {g n d : ℕ} (hd : 0 < d) : CompactSpace (Moduli g n d) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun u _ => ?_⟩
  choose f hf using fun x : Moduli g n d => Quotient.exists_rep x
  obtain ⟨q, V, hq, hV, hfV⟩ := exists_nhds_isRegularValue hd u f
  have hex : ∀ᶠ x in (u : Filter (Moduli g n d)), ∃ D, IsFibreCurve (f x) q D :=
    hfV.mono fun x hx => (f x).exists_isFibreCurve hd hq fun i => hx i _ (mem_of_mem_nhds (hV i))
  obtain ⟨_, D₀, -⟩ := hex.exists
  have : Nonempty (StableNodalCurve g (n + 3 * d)) := ⟨D₀⟩
  obtain ⟨D, hD⟩ := hex.choice
  have := StableMappingClass.Moduli.compactSpace_moduli g (n + 3 * d)
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds
    (u.map fun x => StableNodalCurve.Moduli.mk (D x)) (by simp)
  obtain ⟨C, rfl⟩ := exists_mk_eq y
  obtain ⟨F, hN, hC, hF⟩ := exists_tendsto_param C
  obtain ⟨w, hw, hw0, hwD⟩ := hF hy
  obtain ⟨f₀, hf₀⟩ := exists_isFibreCurve_of_tendsto hw0 (by simp) hq hd
    (hD.mp (hwD.mono fun a ha hDa => hDa.of_mk_eq (mk_eq_mk_iff.2 ha))) hV hfV
  refine ⟨f₀.toModuli, mem_univ _, ?_⟩
  exact tendsto_id'.1 ((funext hf : (fun x => (f x).toModuli) = id) ▸
    tendsto_toModuli hq hd (hf₀.of_mk_eq (mk_eq_mk_iff.2 hC)) hD hy)

end GromovWitten.FixedMaps.StableMap
