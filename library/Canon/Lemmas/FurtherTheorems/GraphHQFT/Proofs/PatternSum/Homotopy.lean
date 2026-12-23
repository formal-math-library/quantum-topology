/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Part

/-!
# Parts by homotopies

An embedding of a region into another is a part if the maps off the graphs agree up to a homotopy
and the paths to the base point at the vertices of the triangles agree along it.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Part.ofHomotopy`: parts by homotopies.
* `FurtherTheorems.GraphHQFT.Region.Part.ofEq`: parts by equal maps.
-/

open Function Set HQFT HQFT.StateSum DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem
  AlgebraicTopology FurtherProofs.HQFTComparison

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The degree of a path for other paths to the base point. -/
theorem holonomy_eq_gauge {M : Type} [TopologicalSpace M] (g : C(M, X)) {a b : M}
    (γa γa' : Path (g a) x) (γb γb' : Path (g b) x) (p : Path a b) :
    holonomy φ g γa' γb' p = (holonomy φ g γa γa' (Path.refl a))⁻¹ * holonomy φ g γa γb p *
      holonomy φ g γb γb' (Path.refl b) := by
  have h : (holonomy φ g γa γa' (Path.refl a))⁻¹ = holonomy φ g γa' γa (Path.refl a) := by
    rw [inv_eq_iff_mul_eq_one, ← holonomy_trans,
      holonomy_congr φ g (.refl _) (.refl _) (Path.Homotopic.trans_refl _), holonomy_refl]
  rw [h, ← holonomy_trans, ← holonomy_trans]
  exact holonomy_congr φ g (.refl _) (.refl _)
    ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans p)).symm

/-- The points of a region off the graph. -/
abbrev Off (Q : Region X x) : Type :=
  {q : Q.around.W // q ∈ Q.carrier ∧ q ∉ Q.graph}

variable {Q P : Region X x}

/-- A map off the graph, on the points of the region. -/
def offInclusion : C(Q.Off, ↥Q.graphᶜ) :=
  ⟨fun q => ⟨q.1, q.2.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- A map of regions off the graphs. -/
def offMap {f : Q.around.W → P.around.W} (hf : ContinuousOn f Q.carrier)
    (hg : ∀ q ∈ Q.carrier, q ∉ Q.graph → f q ∉ P.graph) : C(Q.Off, ↥P.graphᶜ) :=
  ⟨fun q => ⟨f q.1, hg q.1 q.2.1 q.2.2⟩,
    (hf.comp_continuous continuous_subtype_val fun q => q.2.1).subtype_mk _⟩

section

variable {f : Q.around.W → P.around.W} {hf : ContinuousOn f Q.carrier}
  {hg : ∀ q ∈ Q.carrier, q ∉ Q.graph → f q ∉ P.graph}
  (H : (Q.map.comp offInclusion).Homotopy (P.map.comp (offMap hf hg)))

/-- The gauge of a homotopy: the loops by the paths to the base point and the homotopy. -/
def offGauge (q : Q.Off) : G :=
  holonomy φ (Q.map.comp offInclusion) (Q.path (offInclusion q))
    ((H.evalAt q).trans (P.path (offMap hf hg q))) (Path.refl q)

/-- The degrees for homotopic maps agree up to the gauge of the homotopy. -/
theorem deg_eq_offGauge {a b : Q.Off} (r : Path a b) {a' b' : ↥P.graphᶜ} (p' : Path a' b')
    (hp' : ∀ s, (p' s : P.around.W) = f (r s)) {a₀ b₀ : ↥Q.graphᶜ} (p : Path a₀ b₀)
    (hp : ∀ s, (p s : Q.around.W) = r s) :
    (pathsDegree φ P.map P.path).deg p' = (offGauge φ H a)⁻¹ *
      (pathsDegree φ Q.map Q.path).deg p * offGauge φ H b := by
  have ha' : (a' : P.around.W) = f a := by simpa using hp' 0
  have hb' : (b' : P.around.W) = f b := by simpa using hp' 1
  have ha₀ : (a₀ : Q.around.W) = a := by simpa using hp 0
  have hb₀ : (b₀ : Q.around.W) = b := by simpa using hp 1
  obtain rfl : a' = offMap hf hg a := Subtype.ext ha'
  obtain rfl : b' = offMap hf hg b := Subtype.ext hb'
  obtain rfl : a₀ = offInclusion a := Subtype.ext ha₀
  obtain rfl : b₀ = offInclusion b := Subtype.ext hb₀
  have h₁ : holonomy φ P.map (P.path (offMap hf hg a)) (P.path (offMap hf hg b)) p' =
      holonomy φ (P.map.comp (offMap hf hg)) (P.path (offMap hf hg a))
        (P.path (offMap hf hg b)) r :=
    holonomy_comp φ (offMap hf hg) P.map rfl rfl _ _ _ _ ⟨rfl, .refl _⟩ ⟨rfl, .refl _⟩ r p'
      fun s => Subtype.ext (hp' s)
  have h₂ : holonomy φ Q.map (Q.path (offInclusion a)) (Q.path (offInclusion b)) p =
      holonomy φ (Q.map.comp offInclusion) (Q.path (offInclusion a)) (Q.path (offInclusion b)) r :=
    holonomy_comp φ offInclusion Q.map rfl rfl _ _ _ _ ⟨rfl, .refl _⟩ ⟨rfl, .refl _⟩ r p
      fun s => Subtype.ext (hp s)
  have h₃ := holonomy_eq_of_homotopy (φ := φ) H (γa' := P.path (offMap hf hg a))
    (γb' := P.path (offMap hf hg b)) (.refl _) (.refl _) r
  have h₄ := holonomy_eq_gauge φ (Q.map.comp offInclusion) (Q.path (offInclusion a))
    ((H.evalAt a).trans (P.path (offMap hf hg a))) (Q.path (offInclusion b))
    ((H.evalAt b).trans (P.path (offMap hf hg b))) r
  rw [← h₂] at h₄
  exact h₁.trans (h₃.symm.trans h₄)

end

variable {φ}

open scoped Classical in
/-- **A part by a homotopy** of the maps off the graphs, along which the paths to the base point
agree at the vertices of the triangles. -/
@[simps map]
def Part.ofHomotopy (f : Q.around.W → P.around.W) (hf : ContinuousOn f Q.carrier)
    (hi : InjOn f Q.carrier) (hm : MapsTo f Q.carrier P.carrier)
    (hl : ∀ q : Q.carrier, (q : Q.around.W) ∉ Q.rim → ∀ c : singularChain Q.carrier 3,
      Manifold.IsLocalCycleAt Q.around.orientation.toOrientation
          (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) q →
        Manifold.IsLocalCycleAt P.around.orientation.toOrientation
          (singularChainPush 3 ⟨Q.carrier.domRestrict f, hf.domRestrict⟩ c) (f q))
    (hg : ∀ q ∈ Q.carrier, q ∉ Q.graph → f q ∉ P.graph)
    (H : (Q.map.comp offInclusion).Homotopy (P.map.comp (offMap hf hg)))
    (hv : ∀ (q : Q.Off) i l, q.1 = Q.face i (stdSimplex.vertex l) →
      (Q.path (offInclusion q)).Homotopic ((H.evalAt q).trans (P.path (offMap hf hg q)))) :
    Q.Part P φ where
  map := f
  continuousOn := hf
  injOn := hi
  mapsTo := hm
  isLocalCycleAt := hl
  notMem_graph := hg
  gauge q := if h : q ∈ Q.carrier ∧ q ∉ Q.graph then offGauge φ H ⟨q, h⟩ else 1
  gauge_vertex i l := by
    split_ifs with h
    · exact (holonomy_congr φ (Q.map.comp offInclusion) (hv ⟨_, h⟩ i l rfl) (.refl _)
        (.refl _)).trans (holonomy_refl φ _ _)
    · rfl
  deg_eq {a b a' b'} p p' hp hp' := by
    have ha : a.1 ∈ Q.carrier ∧ a.1 ∉ Q.graph := ⟨by simpa using hp 0, a.2⟩
    have hb : b.1 ∈ Q.carrier ∧ b.1 ∉ Q.graph := ⟨by simpa using hp 1, b.2⟩
    rw [dif_pos ha, dif_pos hb]
    exact deg_eq_offGauge φ H (a := ⟨a.1, ha⟩) (b := ⟨b.1, hb⟩)
      { toFun := fun s => ⟨(p s).1, hp s, (p s).2⟩
        continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) } p' hp' p fun s => rfl

/-- Equal maps are homotopic by constant paths. -/
theorem exists_homotopy_of_eq {M : Type} [TopologicalSpace M] {g g' : C(M, X)}
    (e : ∀ q, g q = g' q) : ∃ H : g.Homotopy g', ∀ q (p : Path (g' q) x),
      ((H.evalAt q).trans p).Homotopic (p.cast (e q) rfl) := by
  obtain rfl := ContinuousMap.ext e
  exact ⟨.refl g, fun q p => Path.Homotopic.refl_trans p⟩

/-- **A part by equal maps** off the graphs, with paths to the base point that agree at the vertices
of the triangles. -/
@[simps! map]
def Part.ofEq (f : Q.around.W → P.around.W) (hf : ContinuousOn f Q.carrier)
    (hi : InjOn f Q.carrier) (hm : MapsTo f Q.carrier P.carrier)
    (hl : ∀ q : Q.carrier, (q : Q.around.W) ∉ Q.rim → ∀ c : singularChain Q.carrier 3,
      Manifold.IsLocalCycleAt Q.around.orientation.toOrientation
          (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) q →
        Manifold.IsLocalCycleAt P.around.orientation.toOrientation
          (singularChainPush 3 ⟨Q.carrier.domRestrict f, hf.domRestrict⟩ c) (f q))
    (hg : ∀ q ∈ Q.carrier, q ∉ Q.graph → f q ∉ P.graph)
    (e : ∀ q, Q.map (offInclusion q) = P.map (offMap hf hg q))
    (hv : ∀ (q : Q.Off) i l, q.1 = Q.face i (stdSimplex.vertex l) →
      (Q.path (offInclusion q)).Homotopic ((P.path (offMap hf hg q)).cast (e q) rfl)) :
    Q.Part P φ :=
  have E := exists_homotopy_of_eq (x := x) (g := Q.map.comp offInclusion)
    (g' := P.map.comp (offMap hf hg)) e
  .ofHomotopy f hf hi hm hl hg E.choose fun q i l h => (hv q i l h).trans
    (E.choose_spec q (P.path (offMap hf hg q))).symm

end FurtherTheorems.GraphHQFT.Region

end
