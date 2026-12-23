/-
`(G, X)`-structures on orbit spaces, defined by an equivariant local homeomorphism.
-/
import Canon.Geometry.GX.Structure
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# `(G, X)`-structures defined by an equivariant local homeomorphism

Let `p : E → M` be a quotient covering map for the action of a group `Γ` on `E`, let a group `G`
act on `X`, and let `D : E → X` be a local homeomorphism with `D (γ • e) = ρ γ • D e` for a
homomorphism `ρ : Γ →* G`. The local inverses of `p` followed by `D` are then charts of `M` with
values in `X`, any two of which differ near each point by an element `ρ γ` of `G`, so they form a
`(G, X)`-atlas of `M`.

## Main definitions and results

* `GX.developingCharts p D`: the charts of `M` that are a local inverse of `p` followed by `D`.
* `GX.isAtlas_developingCharts`: they form a `(G, X)`-atlas.
* `GX.Structure.ofDeveloping`: the `(G, X)`-structure on `M` that they define.
* `GX.exists_mem_developingCharts_eventually_eq`: near each point of `E` the map `D` is one of
  these charts after `p`.
* `GX.Structure.eventually_eq_smul_of_mem_atlas_ofDeveloping`: near each point of `E` the map
  `D` is any given chart of the structure after `p`, followed by an element of `G`.
* `GX.Structure.ofLocalHomeomorph G hf`: the `(G, X)`-structure on `M` pulled back by a local
  homeomorphism `f : M → X`, the case of the identity covering of `M`.
* `GX.Structure.trans_homeomorphSMul_mem_atlas`: a chart followed by an element of `G` is a
  chart.
-/

namespace GX

open Topology Set Filter

variable {G X M E Γ : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace E] [Group Γ] [MulAction Γ E]

/-- The charts of `M` with values in `X` obtained from maps `p : E → M` and `D : E → X`: a local
inverse of `p` followed by `D`, where `f` and `g` are restrictions of `p` and of `D` to open
subsets of `E` that they map homeomorphically onto open sets. -/
def developingCharts (p : E → M) (D : E → X) : Set (OpenPartialHomeomorph M X) :=
  {φ | ∃ (f : OpenPartialHomeomorph E M) (g : OpenPartialHomeomorph E X),
    EqOn f p f.source ∧ EqOn g D g.source ∧ φ = f.symm.trans g}

/-- Near each point `e` of `E`, a local homeomorphism `D : E → X` is a chart of
`developingCharts p D` after the local homeomorphism `p`. -/
theorem exists_mem_developingCharts_eventually_eq {p : E → M} {D : E → X}
    (hp : IsLocalHomeomorph p) (hD : IsLocalHomeomorph D) (e : E) :
    ∃ φ ∈ developingCharts p D, p e ∈ φ.source ∧ ∀ᶠ e' in 𝓝 e, D e' = φ (p e') := by
  obtain ⟨f, hef, rfl⟩ := hp e
  obtain ⟨g, heg, rfl⟩ := hD e
  refine ⟨f.symm.trans g, ⟨f, g, fun _ _ => rfl, fun _ _ => rfl, rfl⟩, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨f.map_source hef, by rwa [mem_preimage, f.left_inv hef]⟩
  · filter_upwards [f.open_source.mem_nhds hef] with e' he'
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, f.left_inv he']

/-- The charts of `developingCharts p D` form a `(G, X)`-atlas of `M` when `p` is a quotient
covering map for the action of a group `Γ` and the local homeomorphism `D` is equivariant for a
homomorphism `ρ : Γ →* G`: two local inverses of `p` differ near a point by an element `γ` of
`Γ`, and the two charts by `ρ γ`. -/
theorem isAtlas_developingCharts {p : E → M} {D : E → X} (hp : IsQuotientCoveringMap p Γ)
    (hD : IsLocalHomeomorph D) (ρ : Γ →* G) (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e) :
    IsAtlas G (developingCharts p D) := by
  have := hp.toContinuousConstSMul
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := hp.surjective x
    obtain ⟨φ, hφ, he, -⟩ :=
      exists_mem_developingCharts_eventually_eq hp.isCoveringMap.isLocalHomeomorph hD e
    exact ⟨φ, hφ, he⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩ x ⟨hx, hx'⟩
    rw [OpenPartialHomeomorph.trans_source] at hx hx'
    have he : f.symm x ∈ f.source := f.map_target hx.1
    have he' : f'.symm x ∈ f'.source := f'.map_target hx'.1
    have hpe : p (f'.symm x) = p (f.symm x) := by
      rw [← hf he, ← hf' he', f.right_inv hx.1, f'.right_inv hx'.1]
    obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 hpe
    have hγ' : γ • f.symm x = f'.symm x := hγ
    refine ⟨ρ γ, ?_⟩
    have hcont : ContinuousAt (fun y => γ • f.symm y) x :=
      (f.symm.continuousAt hx.1).const_smul γ
    have hmem : ∀ᶠ y in 𝓝 x, γ • f.symm y ∈ f'.source :=
      hcont.eventually (f'.open_source.mem_nhds (by
        change γ • f.symm x ∈ f'.source
        rw [hγ']
        exact he'))
    have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (f.symm.trans g).source ∩ (f'.symm.trans g').source :=
      ((f.symm.trans g).open_source.inter (f'.symm.trans g').open_source).mem_nhds
        ⟨by rw [OpenPartialHomeomorph.trans_source]; exact hx,
          by rw [OpenPartialHomeomorph.trans_source]; exact hx'⟩
    filter_upwards [hmem, hsrc] with y hy hys
    obtain ⟨hy1, hy2⟩ := hys
    rw [OpenPartialHomeomorph.trans_source] at hy1 hy2
    have ha : f'.symm y ∈ f'.source := f'.map_target hy2.1
    have hfy : f (f.symm y) = y := f.right_inv hy1.1
    have hab : f'.symm y = γ • f.symm y := by
      refine f'.injOn ha hy ?_
      rw [f'.right_inv hy2.1, hf' hy, hp.map_smul, ← hf (f.map_target hy1.1), hfy]
    rw [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      Function.comp_apply, hg' hy2.2, hab, hρ, hg hy1.2]

/-- The `(G, X)`-structure on the orbit space `M` of a quotient covering map `p : E → M` for a
group `Γ` that is defined by a local homeomorphism `D : E → X`, equivariant for a homomorphism
`ρ : Γ →* G`: its charts are the charts compatible with the local inverses of `p` followed by
`D`. -/
def Structure.ofDeveloping {p : E → M} {D : E → X} (hp : IsQuotientCoveringMap p Γ)
    (hD : IsLocalHomeomorph D) (ρ : Γ →* G) (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e) :
    Structure G X M :=
  Structure.ofAtlas (isAtlas_developingCharts hp hD ρ hρ)

/-- A local inverse of `p` followed by `D` is a chart of the structure that `D` defines. -/
theorem Structure.developingCharts_subset_atlas_ofDeveloping {p : E → M} {D : E → X}
    (hp : IsQuotientCoveringMap p Γ) (hD : IsLocalHomeomorph D) (ρ : Γ →* G)
    (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e) :
    developingCharts p D ⊆ (Structure.ofDeveloping hp hD ρ hρ).atlas :=
  fun φ hφ ψ hψ x hx => (isAtlas_developingCharts hp hD ρ hρ).2 ψ hψ φ hφ x ⟨hx.2, hx.1⟩

/-- Near each point `e` of `E`, the map `D` is any chart `φ` of the structure that it defines
whose domain contains `p e`, after `p` and followed by the action of an element of `G`. -/
theorem Structure.eventually_eq_smul_of_mem_atlas_ofDeveloping {p : E → M} {D : E → X}
    (hp : IsQuotientCoveringMap p Γ) (hD : IsLocalHomeomorph D) (ρ : Γ →* G)
    (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e) (e : E)
    {φ : OpenPartialHomeomorph M X} (hφ : φ ∈ (Structure.ofDeveloping hp hD ρ hρ).atlas)
    (he : p e ∈ φ.source) : ∃ g : G, ∀ᶠ e' in 𝓝 e, D e' = g • φ (p e') := by
  obtain ⟨ψ, hψ, heψ, hDψ⟩ :=
    exists_mem_developingCharts_eventually_eq hp.isCoveringMap.isLocalHomeomorph hD e
  obtain ⟨g, hg⟩ := hφ ψ hψ (p e) ⟨he, heψ⟩
  refine ⟨g⁻¹, ?_⟩
  filter_upwards [hDψ, hp.isCoveringMap.continuous.continuousAt.eventually hg] with e' h1 h2
  rw [h2, inv_smul_smul, h1]

/-- A chart of a `(G, X)`-structure followed by the action of an element of `G` is a chart of the
structure, when `G` acts on `X` by homeomorphisms. -/
theorem Structure.trans_homeomorphSMul_mem_atlas [ContinuousConstSMul G X] (S : Structure G X M)
    (g : G) {φ : OpenPartialHomeomorph M X} (hφ : φ ∈ S.atlas) :
    φ.trans (Homeomorph.smul g).toOpenPartialHomeomorph ∈ S.atlas := by
  refine S.maximal _ fun ψ hψ x hx => ?_
  have hxφ : x ∈ φ.source := by
    have := hx.1
    rw [OpenPartialHomeomorph.trans_source] at this
    exact this.1
  obtain ⟨h, hh⟩ := S.compatible ψ hψ φ hφ x ⟨hx.2, hxφ⟩
  refine ⟨g * h, hh.mono fun y hy => ?_⟩
  change g • φ y = (g * h) • ψ y
  rw [hy, mul_smul]

/-- The identity of a space is a quotient covering map for the trivial group of permutations of
the space. -/
theorem isQuotientCoveringMap_id_bot :
    IsQuotientCoveringMap (id : E → E) (⊥ : Subgroup (Equiv.Perm E)) where
  toIsQuotientMap := IsQuotientMap.id
  continuous_const_smul γ := by
    have hγ : γ = 1 := Subsingleton.elim γ 1
    rw [hγ]
    exact continuous_id.congr fun e => (one_smul _ e).symm
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · rintro rfl
      exact MulAction.mem_orbit_self _
    · rintro ⟨γ, rfl⟩
      have hγ : γ = 1 := Subsingleton.elim γ 1
      change γ • e₂ = e₂
      rw [hγ, one_smul]
  disjoint e := ⟨univ, univ_mem, fun γ _ => Subsingleton.elim γ 1⟩

/-- The `(G, X)`-structure on `M` pulled back by a local homeomorphism `f : M → X`: its charts are
the charts compatible with the restrictions of `f` to the open sets that `f` maps
homeomorphically onto open sets. -/
def Structure.ofLocalHomeomorph (G : Type*) [Group G] [MulAction G X] {f : M → X}
    (hf : IsLocalHomeomorph f) : Structure G X M :=
  Structure.ofDeveloping (G := G) (isQuotientCoveringMap_id_bot (E := M)) hf 1 fun γ e => by
    have hγ : γ = 1 := Subsingleton.elim γ 1
    rw [hγ, one_smul, map_one, one_smul]

/-- Near each point of its domain, a chart of the structure pulled back by a local
homeomorphism `f` is `f` followed by the action of an element of `G`. -/
theorem Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph {f : M → X}
    (hf : IsLocalHomeomorph f) {φ : OpenPartialHomeomorph M X}
    (hφ : φ ∈ (Structure.ofLocalHomeomorph G hf).atlas) {y : M} (hy : y ∈ φ.source) :
    ∃ g : G, ∀ᶠ y' in 𝓝 y, f y' = g • φ y' :=
  Structure.eventually_eq_smul_of_mem_atlas_ofDeveloping (G := G)
    (isQuotientCoveringMap_id_bot (E := M)) hf 1 _ y hφ hy

/-- A restriction of a local homeomorphism `f` to an open set that it maps homeomorphically onto
an open set is a chart of the structure pulled back by `f`. -/
theorem Structure.mem_atlas_ofLocalHomeomorph {f : M → X} (hf : IsLocalHomeomorph f)
    {φ : OpenPartialHomeomorph M X} (hφ : EqOn φ f φ.source) :
    φ ∈ (Structure.ofLocalHomeomorph G hf).atlas := by
  refine Structure.developingCharts_subset_atlas_ofDeveloping (G := G)
    (isQuotientCoveringMap_id_bot (E := M)) hf 1 _ ?_
  refine ⟨OpenPartialHomeomorph.refl M, φ, fun _ _ => rfl, hφ, ?_⟩
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]

end GX
