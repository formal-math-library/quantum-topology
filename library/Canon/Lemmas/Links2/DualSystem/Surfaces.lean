/-
Surfaces dual to an action on a tree: the notion for all spaces and the one for 3-manifolds.
-/
import Canon.Lemmas.Links.Manifold3.DualSurface
import Canon.Lemmas.Links2.DualSystem.Lift
import Canon.Published2.DualSystem.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Dual surfaces

A surface in a 3-manifold is dual to an action of the fundamental group on a tree in two ways: as a
subset of a space, through labels of the points of a universal covering, and as a surface, through
an equivariant map from the classes of paths to the metric tree.  Both say the same.

## Main results

* `Published2.Links.DualSystem.isDual_iff_isDualSurface`: the comparison.
-/

open Filter Hyperbolic Set Topology

namespace Published2.Links.DualSystem

open Published.Manifold3

/-- The line is embedded as an open subset of any neighbourhood of the middle of `[-1, 1]`. -/
theorem exists_isOpenEmbedding_line {N : Set (Icc (-1 : ℝ) 1)}
    (hN : N ∈ 𝓝 (⟨0, by simp⟩ : Icc (-1 : ℝ) 1)) :
    ∃ g : ℝ → Icc (-1 : ℝ) 1, IsOpenEmbedding g ∧ (g 0 : ℝ) = 0 ∧ range g ⊆ N := by
  obtain ⟨δ, hδ, hN⟩ := Metric.mem_nhds_iff.1 hN
  have hr : 0 < min δ 1 := lt_min hδ one_pos
  let φ := OpenPartialHomeomorph.univBall (0 : ℝ) (min δ 1)
  have hφ : IsOpenEmbedding φ := φ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hm : ∀ s, |φ s| < min δ 1 := fun s => by
    have h := φ.map_source (x := s) (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rwa [OpenPartialHomeomorph.univBall_target _ hr, mem_ball_zero_iff] at h
  have hI : ∀ s, φ s ∈ Icc (-1 : ℝ) 1 := fun s =>
    abs_le.1 ((hm s).le.trans (min_le_right _ _))
  refine ⟨fun s => ⟨φ s, hI s⟩, ⟨.of_comp (hφ.continuous.subtype_mk _) continuous_subtype_val
    hφ.isEmbedding, ?_⟩, OpenPartialHomeomorph.univBall_apply_zero _ _, ?_⟩
  · convert hφ.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ Icc (-1 : ℝ) 1)))
    ext t
    simp [Subtype.ext_iff]
  · rintro _ ⟨s, rfl⟩
    refine hN ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
    exact (hm s).trans_le (min_le_left _ _)

/-- A two-sided subset is locally bicollared. -/
theorem isLocallyBicollared_of_isTwoSidedRel {M : Type*} [TopologicalSpace M] {B S : Set M}
    (h : Manifold3.IsTwoSidedRel B S) : LocallyFlat.IsLocallyBicollared S := by
  obtain ⟨h, he, h0, hn, -⟩ := h
  intro x hx
  have hW : h ⁻¹' interior (range h) ∈ 𝓝 ((⟨x, hx⟩, ⟨0, by simp⟩) : S × Icc (-1 : ℝ) 1) :=
    he.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by
      rw [h0 _ _ rfl]
      exact subset_interior_iff_mem_nhdsSet.2 hn hx))
  obtain ⟨V, hV, N, hN, hVN⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨V', hV'V, hV', hxV'⟩ := mem_nhds_iff.1 hV
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hV'
  obtain ⟨g, hg, hg0, hgN⟩ := exists_isOpenEmbedding_line hN
  let i : (S ∩ U : Set M) → S := fun y => ⟨y, y.2.1⟩
  have hi : IsOpenEmbedding i := by
    refine ⟨.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      .subtypeVal, ?_⟩
    convert hV'
    ext y
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2.2, fun hy => ⟨⟨y, y.2, hy⟩, rfl⟩⟩
  have hig := hi.prodMap hg
  have hsub : range (Prod.map i g) ⊆ h ⁻¹' interior (range h) := by
    rintro _ ⟨p, rfl⟩
    exact hVN ⟨hV'V p.1.2.2, hgN ⟨_, rfl⟩⟩
  have hc : IsOpenEmbedding (h ∘ Prod.map i g) := by
    refine ⟨he.comp hig.isEmbedding, ?_⟩
    obtain ⟨O, hO, hOr⟩ := he.isInducing.isOpen_iff.1 hig.isOpen_range
    have : range (h ∘ Prod.map i g) = O ∩ interior (range h) := by
      rw [range_comp, ← hOr]
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hp, hsub (hOr ▸ hp)⟩
      · rintro ⟨hy, hyr⟩
        obtain ⟨p, rfl⟩ := interior_subset hyr
        exact ⟨p, hy, rfl⟩
    rw [this]
    exact hO.inter isOpen_interior
  exact ⟨U, hU, hxV', ⟨⟨⟨_, hc.continuous⟩, hc, fun y => h0 _ _ hg0⟩⟩⟩

/-- The values of `f` along a filter are eventually in the set `s`, and each point of `s` is a value
again and again, exactly if the image of the filter is the principal filter of `s`. -/
theorem map_eq_principal_iff {A V : Type*} {f : A → V} {l : Filter A} {s : Set V} :
    map f l = 𝓟 s ↔ (∀ᶠ y in l, f y ∈ s) ∧ ∀ v ∈ s, ∃ᶠ y in l, f y = v := by
  rw [le_antisymm_iff, ← tendsto_principal]
  refine and_congr_right fun _ => ⟨fun h v hv hc => ?_, fun h => le_map_iff.2 fun W hW v hv => ?_⟩
  · exact (mem_principal.1 (h (show {v}ᶜ ∈ map f l from hc))) hv rfl
  · obtain ⟨y, hy, hyW⟩ := ((h v hv).and_eventually hW).exists
    exact ⟨y, hyW, hy⟩

variable {M V : Type*} [TopologicalSpace M] {T : SimpleGraph V} {S : Set M}

/-- The labels near a point are the two ends of an edge, each of which occurs again and again. -/
theorem exists_edge_iff {x₀ : M} {f : UniversalCover M x₀ → V} {z : UniversalCover M x₀} :
    (∃ e ∈ T.edgeSet, (∀ᶠ y in 𝓝 z, y.proj ∉ S → f y ∈ e) ∧
      ∀ v ∈ e, ∃ᶠ y in 𝓝 z, y.proj ∉ S ∧ f y = v) ↔
    ∃ a b, T.Adj a b ∧ map f (𝓝[UniversalCover.proj ⁻¹' Sᶜ] z) = 𝓟 {a, b} := by
  simp only [map_eq_principal_iff, eventually_nhdsWithin_iff, frequently_nhdsWithin_iff]
  constructor
  · rintro ⟨e, he, h⟩
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, b, he, by simpa [and_comm] using h⟩
  · rintro ⟨a, b, hab, h⟩
    exact ⟨s(a, b), hab, by simpa [and_comm] using h⟩

variable (U : UniversalCovering M) (e₀ : U.E)

attribute [local instance] UniversalCovering.simplyConnectedSpace

/-- The lift of a constant path ends where it starts. -/
theorem endPoint_refl : endPoint U e₀ (.refl (U.proj e₀)) = e₀ := by
  rw [endPoint, IsCoveringMap.monodromy_refl]
  rfl

/-- A covering transformation moves the ends of the paths in the covering when its loop is put in
front of them. -/
theorem endPoint_loopClass_trans (g : U.Γ) {x : M} (p : Path.Homotopic.Quotient (U.proj e₀) x) :
    endPoint U e₀ ((loopClass U e₀ g).toPath.trans p) = g • endPoint U e₀ p := by
  obtain ⟨γ, hγ, h⟩ := exists_loopClass_eq U e₀ (loopClass U e₀ g)
  have key : ∀ g : U.Γ, endPoint U e₀ (loopClass U e₀ g).toPath = g • e₀ := fun g => by
    let γ := PathConnectedSpace.somePath e₀ (g • e₀)
    have := endPoint_trans U e₀ (.refl (U.proj e₀)) (γ.cast (endPoint_refl U e₀) rfl)
      ((γ.map (isCoveringMap_proj U).continuous).cast rfl (proj_smul U g e₀).symm) fun _ => rfl
    rw [Path.Homotopic.Quotient.refl_trans] at this
    exact this
  have h1 : γ • e₀ = g • e₀ := by rw [← key, ← key, hγ]
  have := (isQuotientCoveringMap_proj U).isCancelSMul
  rw [h, IsCancelSMul.right_cancel _ _ _ h1]

variable [MulAction U.Γ V]

/-- Labels that are equivariant off the surface can be changed over the surface so that they are
equivariant everywhere. -/
theorem exists_equivariant [Nonempty V] (f : U.E → V)
    (hf : ∀ (g : U.Γ) (x : U.E), U.proj x ∉ S → f (g • x) = g • f x) :
    ∃ ℓ : U.E → V, (∀ (g : U.Γ) (x : U.E), ℓ (g • x) = g • ℓ x) ∧
      ∀ x, U.proj x ∉ S → ℓ x = f x := by
  classical
  have hp := isQuotientCoveringMap_proj U
  choose s hs using hp.surjective
  have hg : ∀ x : U.E, ∃ g : U.Γ, g • s (U.proj x) = x := fun x =>
    hp.apply_eq_iff_mem_orbit.1 (hs (U.proj x)).symm
  choose g hg using hg
  have := hp.isCancelSMul
  refine ⟨fun x => if U.proj x ∈ S then g x • Classical.arbitrary V else f x, fun a x => ?_,
    fun x hx => if_neg hx⟩
  have h := proj_smul U a x
  simp only [h]
  split_ifs with hx
  · rw [smul_smul]
    congr 1
    refine IsCancelSMul.right_cancel _ _ (s (U.proj x)) ?_
    rw [mul_smul, hg, ← h, hg]
  · exact hf a x hx

/-- **Dual surfaces.** The fundamental group of a connected 3-manifold acts on a tree by `ρ`, and
the group of a universal covering acts on it in the same way, without inversions.  A properly
embedded two-sided surface is dual to the action as a subset of the space exactly if it is a dual
surface. -/
theorem isDual_iff_isDualSurface [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {ρ : FundamentalGroup.Concat M (U.proj e₀) →* (T ≃g T)}
    (hρ : ∀ (g : U.Γ) (v : V), ρ (.op (loopClass U e₀ g)) v = g • v) (hT : T.IsTree)
    (hinv : ∀ (g : U.Γ) (a b : V), T.Adj a b → ¬ (g • a = b ∧ g • b = a))
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (h2 : _root_.Manifold3.IsTwoSided S) :
    Published2.DualSystem.IsDual U T S ↔ IsDualSurface T ρ S := by
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  obtain ⟨φ, hφ⟩ := UniversalCover.exists_homeomorph_of_simplyConnectedSpace
    hM.semilocallySimplyConnected (isCoveringMap_proj U) (e₀ := e₀) rfl
  have hφ : ∀ z, φ z = endPoint U e₀ z.2 := hφ
  have hproj : ∀ z, U.proj (φ z) = z.proj := fun z => by rw [hφ, proj_endPoint]; rfl
  have hφg : ∀ (g : U.Γ) z, φ (z.loopTrans (.op (loopClass U e₀ g))) = g • φ z := fun g z => by
    rw [hφ, hφ]
    exact endPoint_loopClass_trans U e₀ g z.2
  have hmap : ∀ (ℓ : U.E → V) z, map ℓ (𝓝[U.proj ⁻¹' Sᶜ] (φ z)) =
      map (ℓ ∘ φ) (𝓝[UniversalCover.proj ⁻¹' Sᶜ] z) := fun ℓ z => by
    rw [← map_map, φ.isEmbedding.map_nhdsWithin_eq, ← φ.image_preimage (U.proj ⁻¹' Sᶜ)]
    congr 4
    ext y
    simp [hproj]
  rw [isDualSurface_iff_exists_isDualLabelling]
  constructor
  · intro h
    obtain ⟨ℓ, hℓ, hout, hin⟩ := h.exists_label
    refine ⟨hM, hS, h2, ℓ ∘ φ, fun g z _ => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨γ, hγ, -⟩ := exists_loopClass_eq U e₀ g.unop
      obtain rfl : g = .op (loopClass U e₀ γ) := by rw [hγ, MulOpposite.op_unop]
      simp only [Function.comp_apply, hφg, hℓ, hρ]
    · exact (φ.continuous.tendsto z).eventually ((hout (φ z) (by rwa [hproj])).mono fun _ h => h.2)
    · rw [exists_edge_iff, ← hmap]
      exact hin _ (by rwa [hproj])
  · rintro ⟨-, -, -, f, hf⟩
    have := hT.1.nonempty
    obtain ⟨ℓ, hℓ, hℓf⟩ := exists_equivariant U (S := S) (f ∘ φ.symm) fun g x hx => by
      obtain ⟨z, rfl⟩ := φ.surjective x
      rw [← hφg]
      simp only [Function.comp_apply, φ.symm_apply_apply]
      rw [hf.map_loopTrans _ _ (by rwa [← hproj]), hρ]
    have hO : IsOpen (U.proj ⁻¹' Sᶜ) :=
      hS.2.1.isOpen_compl.preimage (isCoveringMap_proj U).continuous
    refine ⟨hT, fun g a b h => ?_, hinv, ?_, ℓ, hℓ, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← hρ, ← hρ]
      exact (ρ _).map_adj_iff.2 h
    · exact isLocallyBicollared_of_isTwoSidedRel h2
    · obtain ⟨z, rfl⟩ := φ.surjective x
      filter_upwards [hO.mem_nhds hx, (φ.symm.continuous.tendsto (φ z)).eventually
        (by simpa using hf.eventually_eq z (by rwa [← hproj]))] with y hy hyz
      refine ⟨hy, ?_⟩
      rw [hℓf _ hy, hℓf _ hx]
      simpa using hyz
    · obtain ⟨z, rfl⟩ := φ.surjective x
      obtain ⟨a, b, hab, h⟩ := exists_edge_iff.1 (hf.exists_edge z (by rwa [← hproj]))
      refine ⟨a, b, hab, ?_⟩
      rw [← h, hmap]
      refine map_congr (eventually_nhdsWithin_of_forall fun y hy => ?_)
      rw [Function.comp_apply, hℓf _ (by simpa [hproj] using hy)]
      simp

end Published2.Links.DualSystem
