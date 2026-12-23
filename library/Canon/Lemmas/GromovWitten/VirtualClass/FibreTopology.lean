/-
The topology of the space of stable maps by domains with marked fibres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChangeFibres
import Canon.Lemmas.GromovWitten.VirtualClass.Hausdorff

/-!
# Stable maps and their marked domains

The class of the domain of a stable map, marked by the fibres over three points `q i`, determines
the stable map.  For all such classes this is a continuous and open map to the space of stable maps.
Its fibres are the renumberings of the marked points, and the images for all `q` cover the space.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.fibreClasses`: the classes of marked domains.
* `GromovWitten.FixedMaps.StableMap.ofFibreClass`: the stable maps with these domains.

## Main results

* `GromovWitten.FixedMaps.StableMap.continuous_ofFibreClass`,
  `GromovWitten.FixedMaps.StableMap.isOpenMap_ofFibreClass`,
  `GromovWitten.FixedMaps.StableMap.ofFibreClass_eq_iff`,
  `GromovWitten.FixedMaps.StableMap.exists_ofFibreClass_eq`.
* `GromovWitten.FixedMaps.StableMap.tendsto_toModuli`: stable maps converge when their marked
  domains converge.
-/

open Filter Function Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} {f : StableMap g n d} {q : Fin 3 → OnePoint ℂ}
  {C : StableNodalCurve g (n + 3 * d)}

/-- **The neighbourhoods of a stable map** are those of its domain, marked by three fibres. -/
theorem nhds_toModuli_eq (hq : Injective q) (hd : 0 < d) (hC : IsFibreCurve f q C) :
    𝓝 f.toModuli = (𝓝 (StableNodalCurve.Moduli.mk C)).lift' fun O =>
      {x | ∃ f₁ C₁, toModuli f₁ = x ∧ IsFibreCurve f₁ q C₁ ∧
        StableNodalCurve.Moduli.mk C₁ ∈ O} := by
  refine le_antisymm (le_iInf₂ fun O hO => le_principal_iff.2 ?_) ?_
  · obtain ⟨O', hO'O, hO', hCO'⟩ := mem_nhds_iff.1 hO
    refine mem_of_superset ((isOpen_setOf_isFibreCurve hq hO').mem_nhds ⟨f, C, rfl, hC, hCO'⟩) ?_
    exact fun x ⟨f₁, C₁, h₁, h₂, hO₁⟩ => ⟨f₁, C₁, h₁, h₂, hO'O hO₁⟩
  · rw [TopologicalSpace.nhds_generateFrom]
    refine le_iInf₂ fun S hS => le_principal_iff.2 ?_
    obtain ⟨hfS, q', O', hq', hO', rfl⟩ := hS
    obtain ⟨f', C', hf', hC', hCO'⟩ := hfS
    obtain ⟨O, hO, hCO, hev⟩ :=
      followsFibres hd f hq hq' hC (hC'.of_toModuli_eq hf') O' hO' hCO'
    refine mem_of_superset (mem_lift' (hO.mem_nhds hCO)) ?_
    rintro _ ⟨f₁, C₁, rfl, h₁, hO₁⟩
    obtain ⟨C₁', h₁', hO₁'⟩ := hev.self_of_nhds f₁ C₁ h₁ hO₁
    exact ⟨f₁, C₁', rfl, h₁', hO₁'⟩

/-- **Stable maps converge when their domains, marked by three fibres, converge.** -/
theorem tendsto_toModuli (hq : Injective q) (hd : 0 < d) (hC : IsFibreCurve f q C) {α : Type*}
    {l : Filter α} {φ : α → StableMap g n d} {D : α → StableNodalCurve g (n + 3 * d)}
    (hD : ∀ᶠ a in l, IsFibreCurve (φ a) q (D a))
    (h : Tendsto (fun a => StableNodalCurve.Moduli.mk (D a)) l (𝓝 (StableNodalCurve.Moduli.mk C))) :
    Tendsto (fun a => (φ a).toModuli) l (𝓝 f.toModuli) := by
  rw [nhds_toModuli_eq hq hd hC]
  refine tendsto_lift'.2 fun O hO => ?_
  filter_upwards [hD, h.eventually hO] with a ha haO
  exact ⟨φ a, D a, rfl, ha, haO⟩

/-- The classes of the domains of stable maps, marked by the fibres over the points `q i`. -/
def fibreClasses (g n d : ℕ) (q : Fin 3 → OnePoint ℂ) :
    Set (StableNodalCurve.Moduli g (n + 3 * d)) :=
  {c | ∃ (f : StableMap g n d) (C : StableNodalCurve g (n + 3 * d)),
    IsFibreCurve f q C ∧ StableNodalCurve.Moduli.mk C = c}

/-- The stable map whose domain, marked by the fibres over the points `q i`, has a given class. -/
def ofFibreClass (q : Fin 3 → OnePoint ℂ) (c : fibreClasses g n d q) : Moduli g n d :=
  toModuli c.2.choose

/-- The class of the domain, marked by three fibres, determines the stable map. -/
theorem ofFibreClass_eq (hq : Injective q) (hd : 0 < d) (hC : IsFibreCurve f q C)
    {c : fibreClasses g n d q} (hc : StableNodalCurve.Moduli.mk C = c) :
    ofFibreClass q c = f.toModuli := by
  obtain ⟨C', hC', h⟩ := c.2.choose_spec
  exact hC'.toModuli_eq hq hd hC (h.trans hc.symm)

/-- The map from the classes of marked domains to stable maps is continuous. -/
theorem continuous_ofFibreClass (hq : Injective q) (hd : 0 < d) :
    Continuous (ofFibreClass (g := g) (n := n) (d := d) q) := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  obtain ⟨f, C, hC, hc⟩ := c.2
  rw [ContinuousAt, ofFibreClass_eq hq hd hC hc, nhds_toModuli_eq hq hd hC]
  refine tendsto_lift'.2 fun O hO => ?_
  filter_upwards [continuousAt_subtype_val.preimage_mem_nhds (hc ▸ hO)] with c' hc'
  obtain ⟨f', C', hC', h⟩ := c'.2
  exact ⟨f', C', (ofFibreClass_eq hq hd hC' h).symm, hC', h ▸ hc'⟩

/-- The map from the classes of marked domains to stable maps is open. -/
theorem isOpenMap_ofFibreClass (hq : Injective q) (hd : 0 < d) :
    IsOpenMap (ofFibreClass (g := g) (n := n) (d := d) q) := by
  rintro _ ⟨O, hO, rfl⟩
  convert isOpen_setOf_isFibreCurve (n := n) (d := d) hq hO
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨f, C, hC, h⟩ := c.2
    exact ⟨f, C, (ofFibreClass_eq hq hd hC h).symm, hC, h ▸ hc⟩
  · rintro ⟨f, C, rfl, hC, hCO⟩
    exact ⟨⟨_, f, C, hC, rfl⟩, hCO, ofFibreClass_eq hq hd hC rfl⟩

/-- Marked domains belong to the same stable map exactly if they differ by the numbering of the
fibres. -/
theorem ofFibreClass_eq_iff (hq : Injective q) (hd : 0 < d) {c c' : fibreClasses g n d q} :
    ofFibreClass q c = ofFibreClass q c' ↔
      ∃ σ : Equiv.Perm (Fin (n + 3 * d)), RenumbersFibres σ ∧ relabelMap g σ.symm c = c' := by
  obtain ⟨f, C, hC, hc⟩ := c.2
  obtain ⟨f', C', hC', hc'⟩ := c'.2
  rw [ofFibreClass_eq hq hd hC hc, ofFibreClass_eq hq hd hC' hc', ← hc, ← hc']
  refine ⟨fun h => ?_, fun ⟨σ, hσ, h⟩ => ?_⟩
  · obtain ⟨σ, hσ, h'⟩ := hC.exists_keepsMarks hC' h
    exact ⟨σ, hσ, keepsMarks_iff.1 h'⟩
  · exact (hC.of_keepsMarks hσ (keepsMarks_iff.2 h)).toModuli_eq hq hd hC' rfl

/-- Every stable map of positive degree is given by its domain, marked by the fibres over three
points. -/
theorem exists_ofFibreClass_eq (hd : 0 < d) (x : Moduli g n d) :
    ∃ q : Fin 3 → OnePoint ℂ, Injective q ∧ x ∈ range (ofFibreClass q) := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, hq, h⟩ := exists_common_isRegularValue f f
  obtain ⟨C, hC⟩ := f.exists_isFibreCurve hd hq fun i => (h i).1
  exact ⟨q, hq, ⟨_, f, C, hC, rfl⟩, ofFibreClass_eq hq hd hC rfl⟩

/-- A map out of the space of stable maps is continuous exactly if it is continuous on all classes
of marked domains. -/
theorem continuous_iff_comp_ofFibreClass (hd : 0 < d) {Z : Type*} [TopologicalSpace Z]
    {F : Moduli g n d → Z} :
    Continuous F ↔ ∀ q, Injective q → Continuous fun c => F (ofFibreClass q c) := by
  refine ⟨fun h q hq => h.comp (continuous_ofFibreClass hq hd), fun h => ?_⟩
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨q, hq, c, rfl⟩ := exists_ofFibreClass_eq hd x
  exact Tendsto.mono_left (tendsto_map'_iff.2 (h q hq).continuousAt)
    ((isOpenMap_ofFibreClass hq hd).nhds_le c)

end GromovWitten.FixedMaps.StableMap
