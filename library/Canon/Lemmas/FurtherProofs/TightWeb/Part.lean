/-
A part of a web is a web with fewer edges.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.GaugeAnalysis.WebGraph

/-!
# Parts of webs

## Main results

* `FurtherProofs.TightWeb.exists_part`: a closed part of a web is a web with fewer edges.
-/

noncomputable section

open Set

namespace FurtherProofs.TightWeb

open InstantonWeb

/-- The local picture of a set is that of its part in an open set. -/
theorem _root_.InstantonWeb.HasLocalModel.inter {K S V : Set Space} {p : Space}
    (h : HasLocalModel K p S) (hV : IsOpen V) (hp : p ∈ V) : HasLocalModel (K ∩ V) p S := by
  obtain ⟨φ, hs, h0, hφ, hφ', h⟩ := h
  refine ⟨φ.restrOpen V hV, ⟨hs, hp⟩, h0, hφ.mono inter_subset_left,
    hφ'.mono inter_subset_left, fun x hx ↦ ?_⟩
  exact (and_iff_left hx.2).trans (h x hx.1)

/-- The part of a web in an open set of the 3-sphere is a web with fewer edges, if it is closed and
not the whole web. -/
theorem exists_part (K : Web) {U : Set ThreeSphere} (hU : IsOpen U)
    (hc : IsClosed (toSphere '' K.carrier ∩ U)) (hne : (toSphere '' K.carrier \ U).Nonempty) :
    ∃ K₁ : Web, toSphere '' K₁.carrier = toSphere '' K.carrier ∩ U ∧
      toSphere '' K₁.vertices = toSphere '' K.vertices ∩ U ∧
        Nat.card K₁.Edge < Nat.card K.Edge := by
  have hT : Continuous toSphere :=
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
      .div (by fin_cases k <;> simp <;> fun_prop) (by fun_prop) fun x ↦ by positivity)) _
  let V := toSphere ⁻¹' U
  have hV : IsOpen V := hU.preimage hT
  have hK : IsCompact (K.carrier ∩ V) := by
    have : K.carrier ∩ V = K.carrier ∩ toSphere ⁻¹' (toSphere '' K.carrier ∩ U) := by
      ext x
      exact and_congr_right fun h ↦ (and_iff_right (mem_image_of_mem _ h)).symm
    exact this ▸ K.isCompact_carrier.inter_right (hc.preimage hT)
  let K₁ : Web :=
    { carrier := K.carrier ∩ V
      vertices := K.vertices ∩ V
      isCompact_carrier := hK
      finite_vertices := K.finite_vertices.inter_of_left _
      vertices_subset := inter_subset_inter_left _ K.vertices_subset
      smooth_edge := fun p hp ↦
        (K.smooth_edge p ⟨hp.1.1, fun h ↦ hp.2 ⟨h, hp.1.2⟩⟩).inter hV hp.1.2
      planar_vertex := fun v hv ↦ by
        obtain ⟨d, h, h', h'', hd⟩ := K.planar_vertex v hv.1
        exact ⟨d, h, h', h'', hd.inter hV hv.2⟩ }
  refine ⟨K₁, image_inter_preimage .., image_inter_preimage .., ?_⟩
  let A := K.carrier \ K.vertices
  have hA : K₁.carrier \ K₁.vertices ⊆ A := fun x hx ↦ ⟨hx.1.1, fun h ↦ hx.2 ⟨h, hx.1.2⟩⟩
  have hsub {x} (hx : x ∈ K₁.carrier \ K₁.vertices) : connectedComponentIn A x ⊆ V := by
    refine (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn V
      (K.carrier ∩ V)ᶜ hV hK.isClosed.isOpen_compl (fun y hy ↦ ?_) ?_).resolve_right fun h ↦
        h (mem_connectedComponentIn (hA hx)) hx.1
    · by_cases h : y ∈ V
      · exact .inl h
      · exact .inr fun h' ↦ h h'.2
    · exact eq_empty_of_forall_notMem fun y hy ↦
        hy.2.2 ⟨(connectedComponentIn_subset _ _ hy.1).1, hy.2.1⟩
  have heq {x} (hx : x ∈ K₁.carrier \ K₁.vertices) :
      connectedComponentIn (K₁.carrier \ K₁.vertices) x = connectedComponentIn A x := by
    refine (connectedComponentIn_mono x hA).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hA hx)) fun y hy ↦ ?_)
    have := connectedComponentIn_subset _ _ hy
    exact ⟨⟨this.1, hsub hx hy⟩, fun h ↦ this.2 h.1⟩
  obtain ⟨y, hy, hyV⟩ : ∃ y ∈ A, y ∉ V := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hyU⟩ := hne
    by_cases hv : y ∈ K.vertices
    · let W := (K.carrier ∩ V)ᶜ ∩ (K.vertices \ {y})ᶜ
      obtain ⟨σ⟩ := GaugeAnalysis.WebGraph.exists_star (W := W)
        (GaugeAnalysis.WebGraph.hasStarModel_of_mem_vertices K hv)
        (hK.isClosed.isOpen_compl.inter K.finite_vertices.sdiff.isClosed.isOpen_compl)
        ⟨fun h ↦ hyU h.2, by simp⟩
      have h := σ.mapsTo 0 (right_mem_Icc.2 zero_le_one)
      have h' : σ.arc 0 1 ≠ y := fun h ↦ one_ne_zero (σ.injOn 0 (right_mem_Icc.2 zero_le_one)
        (left_mem_Icc.2 zero_le_one) (h.trans (σ.start 0).symm))
      exact ⟨_, ⟨h.1, fun hv' ↦ h.2.2 ⟨hv', h'⟩⟩, fun h'' ↦ h.2.1 ⟨h.1, h''⟩⟩
    · exact ⟨y, ⟨hy, hv⟩, hyU⟩
  refine Set.ncard_lt_ncard ((ssubset_iff_of_subset ?_).2 ⟨_, mem_image_of_mem _ hy, ?_⟩)
    (@toFinite _ _ (GaugeAnalysis.WebGraph.finite_edge K))
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hA hx, (heq hx).symm⟩
  · rintro ⟨x, hx, h⟩
    exact hyV (hsub hx (((heq hx).symm.trans h).symm ▸ mem_connectedComponentIn hy))

end FurtherProofs.TightWeb
