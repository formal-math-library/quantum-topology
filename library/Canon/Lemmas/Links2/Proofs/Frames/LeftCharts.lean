/-
A family of charts with left multiplication is a choice of charts of a principal bundle.
-/
import Canon.Bordism.Higher.StructureGroup.Proofs.AssociatedBundle
import Canon.Topology.PrincipalBundle

/-!
# Charts with left multiplication and principal bundles

`CobordismGeneral.StructureGroup.LeftCharts G pr` chooses, around each point of the base of
`pr : P → X`, a trivialisation of `pr` with fibre `G` in which `g` acts by left multiplication by
`g`.  The official `IsPrincipalBundle G pr` asks for a trivialisation around each point in which `g`
acts by right multiplication by `g⁻¹`.  The inversion of the fibre `G` exchanges the two kinds of
trivialisation.

## Main results

* `Published2.Links.Frames.nonempty_leftCharts_iff`: the charts exist exactly when `pr` is a
  principal bundle.
* `Published2.Links.Frames.leftChartsEquiv`: they correspond to the choices of the trivialisations
  that the official definition asks for.
-/

open CobordismGeneral.StructureGroup Bundle

namespace Published2.Links.Frames

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] {P X : Type*}
  [TopologicalSpace P] [TopologicalSpace X]

/-- A trivialisation with fibre `G`, followed by the inversion of `G`. -/
def invChart {pr : P → X} (e : Trivialization G pr) : Trivialization G pr :=
  e.transFiberHomeomorph (Homeomorph.inv G)

/-- The value of an inverted trivialisation. -/
theorem invChart_apply {pr : P → X} (e : Trivialization G pr) (p : P) :
    invChart e p = ((e p).1, (e p).2⁻¹) :=
  rfl

/-- Inverting a trivialisation twice gives it back. -/
theorem invChart_invChart {pr : P → X} (e : Trivialization G pr) : invChart (invChart e) = e := by
  ext q
  · simp [invChart]
  · simp [invChart]
  · change e.toOpenPartialHomeomorph.symm (q.1, q.2⁻¹⁻¹) = e.toOpenPartialHomeomorph.symm q
    rw [inv_inv]
  · rfl
  · rfl

variable [MulAction G P] {pr : P → X}

/-- **Charts with left multiplication are charts of a principal bundle**: for a group with
continuous inversion, a family `LeftCharts G pr` exists exactly when `pr` is a principal `G`-bundle
in the sense of `IsPrincipalBundle`. -/
theorem nonempty_leftCharts_iff : Nonempty (LeftCharts G pr) ↔ IsPrincipalBundle G pr := by
  constructor
  · rintro ⟨T⟩
    exact .of_leftChart fun x => ⟨T.chart x, T.mem x, T.smul x⟩
  · intro h
    choose e hx he using h.exists_leftChart
    exact ⟨⟨e, hx, he⟩⟩

variable (G pr) in
/-- For a group with continuous inversion, the families `LeftCharts G pr` correspond to the choices,
for each point of the base, of a trivialisation with the property in the definition of
`IsPrincipalBundle`: the fibre coordinate is inverted. -/
def leftChartsEquiv : LeftCharts G pr ≃ {e : X → Trivialization G pr // ∀ x, x ∈ (e x).baseSet ∧
    ∀ p ∈ (e x).source, ∀ g : G, g • p ∈ (e x).source ∧
      e x (g • p) = ((e x p).1, (e x p).2 * g⁻¹)} where
  toFun T := ⟨fun x => invChart (T.chart x), fun x => ⟨T.mem x, fun p hp g => by
    obtain ⟨h₁, h₂⟩ := T.smul x p hp g
    exact ⟨h₁, by simp [invChart_apply, h₂]⟩⟩⟩
  invFun e := ⟨fun x => invChart (e.1 x), fun x => (e.2 x).1, fun x p hp g => by
    obtain ⟨h₁, h₂⟩ := (e.2 x).2 p hp g
    exact ⟨h₁, by simp [invChart_apply, h₂]⟩⟩
  left_inv T := by
    obtain ⟨c, _, _⟩ := T
    simp [invChart_invChart]
  right_inv e := Subtype.ext (funext fun x => invChart_invChart (e.1 x))

end Published2.Links.Frames
