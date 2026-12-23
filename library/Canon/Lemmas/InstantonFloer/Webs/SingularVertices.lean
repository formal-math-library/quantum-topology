/-
Singular vertices of foams as points of a cell complex.
-/
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Atlas
import Canon.Lemmas.InstantonFloer.Webs.ConeHomeomorph
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamAxes

/-!
# Singular vertices of foams

A foam is a cell complex of dimension two.  Its singular vertices are the points near which it is
homeomorphic to the cone on the 1-skeleton of a tetrahedron.  These are its tetrahedral points: near
the other points it is a surface, or the points near which it is not a surface form a curve.

## Main definition

* `InstantonWeb.Foam.singularVertices`: the singular vertices of a foam.

## Main results

* `InstantonWeb.Foam.singularVertices_eq`: they are the tetrahedral points.
* `InstantonWeb.Foam.regularTetrahedralPoints_eq_singularVertices`: if all tetrahedral points are
  regular, these are the singular vertices.
-/

open Set Filter FoamBifolds
open scoped Topology

noncomputable section

namespace InstantonWeb

/-- The singular vertices of the foam: the points with a neighbourhood in the foam that is
homeomorphic to a neighbourhood of the apex in the cone on the 1-skeleton of a tetrahedron.

See more: mww-invariants-4-manifolds p.9 -/
def Foam.singularVertices {K₀ K₁ : Web} (F : Foam K₀ K₁) : Set SpaceTime :=
  {q | ∃ (h : q ∈ F.carrier) (e : OpenPartialHomeomorph F.carrier tetrahedralCone),
    (⟨q, h⟩ : F.carrier) ∈ e.source ∧ (e ⟨q, h⟩ : SpaceTime) = 0}

end InstantonWeb

section Subtypes

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  {S S' : Set X} {T : Set X'} {p : X}

/-- A partial homeomorphism which carries one set to another one is one of these sets. -/
theorem OpenPartialHomeomorph.exists_subtype (φ : OpenPartialHomeomorph X X')
    (h : ∀ x ∈ φ.source, x ∈ S ↔ φ x ∈ T) {x₀ : S} (hx₀ : (x₀ : X) ∈ φ.source) :
    ∃ e : OpenPartialHomeomorph S T, x₀ ∈ e.source ∧ ∀ x ∈ e.source, (e x : X') = φ x := by
  classical
  have h' (y) (hy : y ∈ φ.target) : y ∈ T ↔ φ.symm y ∈ S := by
    rw [h _ (φ.map_target hy), φ.right_inv hy]
  let f (x : S) : T := if hx : (x : X) ∈ φ.source then ⟨φ x, (h x hx).1 x.2⟩ else
    ⟨φ x₀, (h x₀ hx₀).1 x₀.2⟩
  let g (y : T) : S := if hy : (y : X') ∈ φ.target then ⟨φ.symm y, (h' y hy).1 y.2⟩ else x₀
  have hf {x : S} (hx : (x : X) ∈ φ.source) : (f x : X') = φ x := by simp [f, hx]
  have hg {y : T} (hy : (y : X') ∈ φ.target) : (g y : X) = φ.symm y := by simp [g, hy]
  refine ⟨{ toFun := f
            invFun := g
            source := Subtype.val ⁻¹' φ.source
            target := Subtype.val ⁻¹' φ.target
            map_source' := fun x hx => by
              rw [mem_preimage, hf hx]
              exact φ.map_source hx
            map_target' := fun y hy => by
              rw [mem_preimage, hg hy]
              exact φ.map_target hy
            left_inv' := fun x hx => Subtype.ext (by
              rw [hg (by rw [hf hx]; exact φ.map_source hx), hf hx, φ.left_inv hx])
            right_inv' := fun y hy => Subtype.ext (by
              rw [hf (by rw [hg hy]; exact φ.map_target hy), hg hy, φ.right_inv hy])
            open_source := φ.open_source.preimage continuous_subtype_val
            open_target := φ.open_target.preimage continuous_subtype_val
            continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
              ((φ.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx).congr
                fun x hx => hf hx)
            continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
              ((φ.symm.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx).congr
                fun x hx => hg hx) }, hx₀, fun x hx => hf hx⟩

namespace FoamBifolds

/-- Smaller sets inject as well. -/
theorem InjectsAt.mono (h : InjectsAt Y S' p) (hS : ∀ᶠ r in 𝓝 p, r ∈ S → r ∈ S') :
    InjectsAt Y S p := by
  obtain ⟨U, hU, f, hf, hi⟩ := h
  have h1 : U ∩ {r | r ∈ S → r ∈ S'} ∩ S ⊆ U ∩ S' := fun r hr => ⟨hr.1.1, hr.1.2 hr.2⟩
  exact ⟨_, inter_mem hU hS, f, hf.mono h1, hi.mono h1⟩

/-- Smaller sets have smaller spines. -/
theorem eventually_mem_spine (hS : ∀ᶠ r in 𝓝 p, r ∈ S → r ∈ S') :
    ∀ᶠ r in 𝓝 p, r ∈ spine S → r ∈ spine S' := by
  filter_upwards [hS.eventually_nhds] with r h1 h2
  exact ⟨h1.self_of_nhds h2.1, fun h => h2.2 (h.mono h1)⟩

/-- Whether a part of a set injects is seen in the set. -/
theorem injectsAt_image_val {P : Set S} {x : S} :
    InjectsAt Y (Subtype.val '' P) (x : X) ↔ InjectsAt Y P x := by
  classical
  constructor
  · rintro ⟨U, hU, f, hf, hi⟩
    have h1 : MapsTo Subtype.val (Subtype.val ⁻¹' U ∩ P) (U ∩ Subtype.val '' P) :=
      fun y hy => ⟨hy.1, y, hy.2, rfl⟩
    exact ⟨_, continuous_subtype_val.continuousAt hU, f ∘ Subtype.val,
      hf.comp continuous_subtype_val.continuousOn h1, hi.comp Subtype.val_injective.injOn h1⟩
  · rintro ⟨U, hU, f, hf, hi⟩
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
    let g (r : X) : Y := if h : r ∈ S then f ⟨r, h⟩ else f x
    have hg (y : S) : g y = f y := dif_pos y.2
    have h1 : Subtype.val ⁻¹' V ∩ P ⊆ U ∩ P := inter_subset_inter_left P hVU
    refine ⟨V, hV, g, ?_, ?_⟩
    · rintro _ ⟨hyV, y, hy, rfl⟩
      rw [ContinuousWithinAt, ← image_preimage_inter,
        ← Topology.IsInducing.subtypeVal.map_nhdsWithin_eq, tendsto_map'_iff]
      exact ((hf y ⟨hVU hyV, hy⟩).mono h1).congr (fun z _ => hg z) (hg y)
    · rintro _ ⟨hyV, y, hy, rfl⟩ _ ⟨hzV, z, hz, rfl⟩ h
      rw [hg, hg] at h
      exact congrArg Subtype.val (hi ⟨hVU hyV, hy⟩ ⟨hVU hzV, hz⟩ h)

/-- Whether a set injects is seen in the set. -/
theorem injectsAt_univ {x : S} : InjectsAt Y (univ : Set S) x ↔ InjectsAt Y S (x : X) := by
  rw [← injectsAt_image_val, image_univ, Subtype.range_coe]

/-- Whether the spine of a set injects is seen in the set. -/
theorem injectsAt_spine_univ {x : S} :
    InjectsAt Y (spine (univ : Set S)) x ↔ InjectsAt Y (spine S) (x : X) := by
  have h : Subtype.val '' spine (univ : Set S) = spine S := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, fun h => hx.2 (injectsAt_univ.2 h)⟩
    · rintro ⟨hr, h⟩
      exact ⟨⟨r, hr⟩, ⟨mem_univ _, fun h' => h (injectsAt_univ.1 h')⟩, rfl⟩
  rw [← injectsAt_image_val, h]

/-- The apex of the cone on the edges of a tetrahedron: the cone is not a surface there, and the
points at which it is not a surface do not form a curve. -/
theorem not_injectsAt_apex : ¬ InjectsAt (ℝ × ℝ) tetrahedralCone 0 ∧
    ¬ InjectsAt ℝ (spine tetrahedralCone) 0 := by
  have h := card_axes_eq (A := GaugeAnalysis.TetrahedralCone.atlas) (i := ()) (x := 0) (mem_univ _) (by
    rw [GaugeAnalysis.TetrahedralCone.chart_zero]
    exact ⟨rfl, 0, 0, 0, 0, le_rfl, le_rfl, by simp⟩)
  have h1 : (Finset.filter (fun k : Fin 4 => (0 : InstantonWeb.Coord 4) k = 0)
      (GaugeAnalysis.TetrahedralCone.atlas.axes ())).card = 4 := by
    simp [GaugeAnalysis.TetrahedralCone.atlas]
  rw [h1, GaugeAnalysis.TetrahedralCone.chart_zero] at h
  constructor <;> intro h2
  · simp [h2] at h
  · split_ifs at h <;> simp_all

end FoamBifolds

end Subtypes

namespace InstantonWeb.Foam

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {q : SpaceTime}

/-- At a singular vertex the foam is not a surface, and the points at which it is not a surface do
not form a curve. -/
theorem not_injectsAt_of_mem_singularVertices (hq : q ∈ F.singularVertices) :
    ¬ InjectsAt (ℝ × ℝ) F.carrier q ∧ ¬ InjectsAt ℝ (spine F.carrier) q := by
  obtain ⟨h, e, he, h0⟩ := hq
  have h1 : ∀ x ∈ e.source, x ∈ (univ : Set F.carrier) ↔ e x ∈ (univ : Set tetrahedralCone) :=
    fun _ _ => by simp
  obtain ⟨h2, h3⟩ := not_injectsAt_apex
  rw [← h0] at h2 h3
  exact ⟨fun h4 => h2 (injectsAt_univ.1 ((injectsAt_iff h1 he).1 (injectsAt_univ.2 h4))),
    fun h4 => h3 (injectsAt_spine_univ.1 ((injectsAt_iff (fun _ hx => mem_spine_iff h1 hx) he).1
      (injectsAt_spine_univ.2 h4)))⟩

/-- **The singular vertices** are the tetrahedral points. -/
theorem singularVertices_eq (F : Foam K₀ K₁) : F.singularVertices = F.tetrahedralPoints := by
  apply subset_antisymm
  · intro q hq
    obtain ⟨h1, h2⟩ := not_injectsAt_of_mem_singularVertices hq
    have key {S : Set SpaceTime} (hS : ∀ᶠ r in 𝓝 q, r ∈ F.carrier → r ∈ S) :
        ¬ (IsSurfaceAt S q ∨ ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
          (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ HasLocalModel S q (seamModel d)) := by
      rintro (h | ⟨d, hd, hd', h⟩)
      · exact h1 (h.injectsAt.mono hS)
      · exact h2 ((isSeamAt_of_seamModel hd hd' h).injectsAt_spine.mono (eventually_mem_spine hS))
    have hqF := hq.choose
    obtain ⟨ε, hε, hF⟩ := F.exists_collar
    have h3 {K : Web} (h : ∀ᶠ r in 𝓝 q, r ∈ F.carrier → r.2 ∈ K.carrier) : False :=
      key (S := {r | r.2 ∈ K.carrier}) h
        (isSurfaceAt_or_seamModel_of_web (K := K) (h.self_of_nhds hqF) (.of_forall fun _ => .rfl))
    have h4 : q.1 ∈ Ioo 0 1 := by
      constructor <;> by_contra! h4
      · refine h3 (K := K₀) ?_
        filter_upwards [continuousAt_fst (Iio_mem_nhds (h4.trans_lt hε))] with r hr hrF
        exact ((hF r.1 r.2).1 (F.subset_slab hrF).1.1 hr).1 hrF
      · refine h3 (K := K₁) ?_
        filter_upwards [continuousAt_fst (Ioi_mem_nhds ((sub_lt_self 1 hε).trans_le h4))]
          with r hr hrF
        exact ((hF r.1 r.2).2 hr (F.subset_slab hrF).1.2).1 hrF
    have h5 : ∀ᶠ r in 𝓝 q, r ∈ F.carrier → r ∈ F.carrier := .of_forall fun _ h => h
    obtain h | h | h := F.model q hqF h4.1 h4.2
    · exact (key h5 (.inl (isSurfaceAt_of_facetModel h))).elim
    · exact (key h5 (.inr h)).elim
    · exact ⟨hqF, h4, h⟩
  · rintro q ⟨hq, -, v, mid, hv, φ, h1, h2, -, -, h3⟩
    obtain ⟨e, he, he'⟩ := φ.exists_subtype h3 (x₀ := ⟨q, hq⟩) h1
    obtain ⟨e', he0⟩ := StandardPosition.exists_homeomorph_tetrahedralCone hv
    exact ⟨hq, e.trans e'.toOpenPartialHomeomorph, ⟨he, trivial⟩, he0 _ ((he' _ he).trans h2)⟩

/-- **The regular tetrahedral points** are the singular vertices, if all tetrahedral points are
regular. -/
theorem regularTetrahedralPoints_eq_singularVertices
    (h : F.tetrahedralPoints ⊆ F.regularTetrahedralPoints) :
    F.regularTetrahedralPoints = F.singularVertices := by
  rw [singularVertices_eq]
  exact subset_antisymm (fun q hq => ⟨hq.1, hq.2.1, _, _,
    Supplements.FoamVertices.isTetrahedralData_corner,
    StandardPosition.tetrahedralModel_corner ▸ hq.2.2⟩) h

end InstantonWeb.Foam
