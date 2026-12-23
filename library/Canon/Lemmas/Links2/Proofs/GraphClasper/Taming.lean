/-
Surgery on a graph clasper realised inside the manifold: that of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Clasper.CarriedGluing
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Shrunk
import Canon.Lemmas.Links2.Proofs.GraphClasper.Surgery

/-!
# Surgery on a graph clasper realised inside the manifold

A graph clasper in an oriented 3-manifold `M` is tame when surgery on it gives back `M` by a map
which is the identity away from the clasper; the image of a link under this map is the result of
surgery on the link.  The proofs have such maps in `Canon.GraphClasper.IsTamingMap`, the official
version is `Clasper.GraphClasper.IsSurgeryMap`.  The map of the proofs is the identity off the
region of the clasper, the official one off a compact subset of a slightly larger neighbourhood.
This file shows that apart from this both kinds of maps have the same values on the link.

## Main results

* `Published2.Links.GraphClasper.exists_isSurgeryMap_iff`: the official maps in terms of the
  claspers of the proofs.
* `Published2.Links.GraphClasper.exists_isSurgeryMap_of_isTamingMap`: a taming map gives an official
  one with the same values on the link.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A gluing on a framed link that `Φ` carries onto the link of a clasper of the proofs gives one on
the latter, with the map `f ∘ Φ⁻¹` on a given closed set that misses the link. -/
theorem exists_gluing_of_isCarriedLink {o : Canon.ManifoldOrientation (𝓡 3) M}
    {P : Canon.GraphClasper o} {κ : Type*} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {e : κ ≃ Fin P.numEdges × Bool} {η σ : κ → Circle × ℂ → M} {f : M → M}
    (h : P.IsCarriedLink Φ e η) (hΦ : Canon.IsOrientationPreserving o o Φ)
    (g : Canon.IsFramedSurgeryGluing o o η σ f) {ρ : Fin P.numEdges × Bool → Circle × ℂ → M}
    (hρ : P.IsSurgeryLink ρ) {A : Set M} (hA : IsClosed A)
    (hd : ∀ i, Disjoint (P.halfEdgeImage i Canon.Clasper.hairpin) A) :
    ∃ σ' ψ, Canon.IsFramedSurgeryGluing o o ρ σ' ψ ∧ ∀ x ∈ A, ψ x = f (Φ.symm x) :=
  Canon.GraphClasper.exists_gluing_eqOn ((g.comp_diffeomorph Φ hΦ).reindex e.symm)
    (fun i => (h.core (e.symm i)).trans (by rw [e.apply_symm_apply]))
    (fun i z => by simpa only [comp_apply, e.apply_symm_apply] using h.plane (e.symm i) z) hρ.1
    (fun i => (hρ.2 i).2.1) (fun i z => by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      exact (hρ.2 i).2.2 z t ht) hA hd

omit [T2Space M] in
/-- If `Φ` carries the tubes `τ` onto the link of a clasper of the proofs, it does so with the tubes
which the solid tori `κ` give, when these agree with `τ`. -/
theorem isCarriedLink_openTube {o : Manifold.Orientation (𝓡 3) M} {P : Canon.GraphClasper o.toOther}
    {ι : Type*} {Φ : M → M} {e : ι ≃ Fin P.numEdges × Bool} {τ : ι → Circle × ℂ → M}
    {κ : ι → ℝ × ℂ → M} (h : P.IsCarriedLink Φ e τ) (hκ : Clasper.IsFramedTubes o κ)
    (hτ : ∀ i (z : Circle) w, ‖w‖ ≤ 1 → κ i (Complex.arg (z : ℂ), w) = τ i (z, w)) :
    P.IsCarriedLink Φ e (FramedSurgery.openTube κ) := by
  have key : ∀ i z w, FramedSurgery.openTube κ i (z, w) =
      τ i (z, Canon.BorromeanTubes.squeeze 1 w) := fun i z w =>
    hτ i z _ (Canon.BorromeanTubes.norm_squeeze_lt one_pos w).le
  refine ⟨FramedSurgery.isFramedLinkTubes_openTube hκ, fun i => ?_, fun i z => ?_⟩
  · rw [← h.core i]
    refine congrArg range (funext fun z => congrArg Φ ?_)
    rw [key, Canon.BorromeanTubes.squeeze_zero]
  · have h1 : Tendsto (fun t : ℝ => (√(1 + t ^ 2))⁻¹ * t) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => (√(1 + t ^ 2))⁻¹ * t :=
        ((continuous_const.add (continuous_id.pow 2)).sqrt.inv₀ fun t =>
          (Real.sqrt_pos.2 (show 0 < 1 + t ^ 2 by positivity)).ne').mul continuous_id
      simpa using this.tendsto 0
    filter_upwards [h1.eventually (h.plane i z)] with t ht
    rw [key]
    convert ht using 4
    simp [Canon.BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply,
      Complex.real_smul, Complex.norm_real]

omit [T2Space M] in
/-- The link of the clasper of the proofs given by an atlas misses the set for which the official
clasper is one, if a diffeomorphism which fixes this set carries the official framed link onto it.
-/
theorem disjoint_hairpin {o : Manifold.Orientation (𝓡 3) M} {γ U : Set M}
    {G : Clasper.GraphClasper o γ} {P : Canon.GraphClasper o.toOther}
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M}
    (hG : G.IsSurgeryTube U fun i => Canon.solidTorusCover (τ i)) {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ∀ x ∈ γ, Φ x = x) {e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool}
    (hc : P.IsCarriedLink Φ e τ) (i : Fin P.numEdges × Bool) :
    Disjoint (P.halfEdgeImage i Canon.Clasper.hairpin) γ := by
  rw [← e.apply_symm_apply i, ← hc.core, disjoint_left]
  rintro _ ⟨z, rfl⟩ hx
  have h1 : τ (e.symm i) (z, 0) ∈ γ := by
    have := Φ.injective (hΦ _ hx)
    exact this ▸ hx
  refine hG.subset_compl_tubeCores h1 (mem_iUnion.2 ⟨e.symm i, Complex.arg (z : ℂ), ?_⟩)
  simp [Canon.solidTorusCover, Circle.exp_arg]

/-- **Official surgery maps in terms of the claspers of the proofs.**  Let `G` be an official graph
clasper for a closed set `γ` in an oriented 3-manifold.  The official surgery maps of `G` have on
`γ` the same values as the maps `ψ` of the following kind: for some atlas of `G`, the map `ψ` glues
the manifold back after surgery on the framed link of the clasper of the proofs given by the atlas,
and is the identity off a compact subset of the neighbourhood which the atlas covers.  Taming maps
of the proofs are the maps `ψ` which are the identity off the region of that clasper. -/
theorem exists_isSurgeryMap_iff {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} (hγ : IsClosed γ)
    (G : Clasper.GraphClasper o γ) (r : M → M) :
    (∃ f, G.IsSurgeryMap f ∧ EqOn f r γ) ↔
      ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
          Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
        (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M)
        (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ),
        ∃ ρ σ ψ, (h.toOtherClasper Clasper.ModelBridge.forthModel).IsSurgeryLink ρ ∧
          Canon.IsFramedSurgeryGluing o.toOther o.toOther ρ σ ψ ∧
          (∃ K, IsCompact K ∧ K ⊆ (⋃ c, χ c '' Clasper.chartDomain c) ∧ ∀ x ∉ K, ψ x = x) ∧
          EqOn ψ r γ := by
  constructor
  · rintro ⟨f, ⟨U, κ, ν, ⟨ends, twist, χ, h, rfl, hκ⟩, ⟨K, hK, hKU, hid⟩, hs⟩, hfr⟩
    obtain ⟨τ, hl, hτ⟩ := exists_isFramedLinkTubes h
    obtain ⟨Φ, hΦ, -, hΦγ, ⟨K', hK', hKU', hid'⟩, hc⟩ :=
      h.exists_isCarriedLink_toOtherClasper Clasper.ModelBridge.forthModel hl hτ
    set P := h.toOtherClasper Clasper.ModelBridge.forthModel
    have hc' := isCarriedLink_openTube hc hs.1 fun i z w hw => by
      obtain ⟨x, rfl⟩ := ends.surjective i
      rw [hκ x _ w hw, ← hτ x _ w hw, Circle.exp_arg]
    obtain ⟨ρ, hρ, -⟩ := P.exists_canonicalLink
    set L := P.region ∪ (K ∪ K')
    have hd : ∀ i, Disjoint (P.halfEdgeImage i Canon.Clasper.hairpin) (γ ∪ (interior L)ᶜ) :=
      fun i => disjoint_union_right.2 ⟨disjoint_hairpin ⟨ends, twist, χ, h, rfl, hτ⟩ hΦγ hc i, by
        rw [← (hρ.2 i).2.1]
        exact disjoint_compl_right.mono_left ((Canon.coreCircle_subset_range _).trans
          ((hρ.2 i).1.trans (interior_mono subset_union_left)))⟩
    obtain ⟨σ, ψ, g, hψ⟩ := exists_gluing_of_isCarriedLink hc' hΦ
      (FramedSurgery.isFramedSurgeryGluing_openTube hs fun _ _ hp =>
        absurd hp (Canon.not_isBoundaryPoint _)) hρ
      (hγ.union isOpen_interior.isClosed_compl) hd
    have hsymm : ∀ {x}, Φ x = x → Φ.symm x = x := fun {x} hx => by
      conv_lhs => rw [← hx]
      exact Φ.symm_apply_apply x
    refine ⟨ends, twist, χ, h, ρ, σ, ψ, hρ, g, ⟨L, P.isCompact_region.union (hK.union hK'),
      union_subset (h.region_toOtherClasper_subset _) (union_subset hKU hKU'), fun x hx => ?_⟩,
      fun x hx => ?_⟩
    · rw [hψ x (.inr fun hi => hx (interior_subset hi)),
        hsymm (hid' x fun h' => hx (.inr (.inr h'))), hid x fun h' => hx (.inr (.inl h'))]
    · rw [hψ x (.inl hx), hsymm (hΦγ x hx), hfr hx]
  · rintro ⟨ends, twist, χ, h, ρ, σ, ψ, hρ, g, ⟨K, hK, hKU, hid⟩, hψr⟩
    obtain ⟨τ, hl, hτ⟩ := exists_isFramedLinkTubes h
    obtain ⟨Φ, hΦ, -, hΦγ, ⟨K', hK', hKU', hid'⟩, hc⟩ :=
      h.exists_isCarriedLink_toOtherClasper Clasper.ModelBridge.forthModel hl hτ
    set P := h.toOtherClasper Clasper.ModelBridge.forthModel
    have hG : G.IsSurgeryTube (⋃ c, χ c '' Clasper.chartDomain c)
        fun i => Canon.solidTorusCover (τ i) := ⟨ends, twist, χ, h, rfl, hτ⟩
    set L := P.region ∪ (K ∪ K')
    have hd : ∀ i, Disjoint (P.halfEdgeImage i Canon.Clasper.hairpin) (γ ∪ (interior L)ᶜ) :=
      fun i => disjoint_union_right.2 ⟨disjoint_hairpin hG hΦγ hc i, by
        rw [← (hρ.2 i).2.1]
        exact disjoint_compl_right.mono_left ((Canon.coreCircle_subset_range _).trans
          ((hρ.2 i).1.trans (interior_mono subset_union_left)))⟩
    obtain ⟨σ', f, g', hf⟩ := hc.exists_gluing hΦ hρ g
      (hγ.union isOpen_interior.isClosed_compl) hd
    refine ⟨f, ⟨_, _, _, hG, ⟨L, P.isCompact_region.union (hK.union hK'),
      union_subset (h.region_toOtherClasper_subset _) (union_subset hKU hKU'), fun x hx => ?_⟩,
      FramedSurgery.isFramedSurgery g'⟩, fun x hx => ?_⟩
    · have h1 := hid' x fun h' => hx (.inr (.inr h'))
      rw [hf x (h1.symm ▸ .inr fun hi => hx (interior_subset hi)), h1,
        hid x fun h' => hx (.inr (.inl h'))]
    · rw [hf x ((hΦγ x hx).symm ▸ .inl hx), hΦγ x hx, hψr hx]

/-- **A taming map is an official surgery map.**  Let `G` be an official graph clasper for a closed
set `γ`, and `h` any atlas for it.  For every taming map `ψ` of the clasper of the proofs given by
`h` there is an official surgery map of `G` with the same values on `γ`: the results of surgery on
links agree. -/
theorem exists_isSurgeryMap_of_isTamingMap {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
    (hγ : IsClosed γ) {G : Clasper.GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) {ψ : M → M}
    (hψ : (h.toOtherClasper Clasper.ModelBridge.forthModel).IsTamingMap ψ) :
    ∃ f, G.IsSurgeryMap f ∧ EqOn f ψ γ := by
  obtain ⟨ρ, σ, hρ, g, hid⟩ := hψ
  exact (exists_isSurgeryMap_iff hγ G ψ).2 ⟨ends, twist, χ, h, ρ, σ, ψ, hρ, g,
    ⟨_, Canon.GraphClasper.isCompact_region _, h.region_toOtherClasper_subset _, hid⟩,
    fun _ _ => rfl⟩

end Published2.Links.GraphClasper
