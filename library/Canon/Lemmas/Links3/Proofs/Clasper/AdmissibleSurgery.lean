import Canon.Lemmas.Clasper.TreeSurgery.FingerIsotopy
import Canon.Lemmas.Links3.Proofs.Clasper.RegionAvoidance
import Canon.Lemmas.Links3.Proofs.Clasper.StarClasper
import Canon.Lemmas.Links3.Proofs.Clasper.TameAdmissible
import Canon.Lemmas.Links3.Proofs.Clasper.TreeSurgeryResult

/-!
# Surgery on admissible claspers in star charts and in hairpin charts

In a 3-manifold without boundary, admissible claspers of the two kinds realise the same changes of
links.  A graph clasper in star charts has a clasper in hairpin charts inside its neighbourhood, and
an admissible clasper in hairpin charts has one in star charts inside its region; the maps which
realise surgery agree on the link.  Two taming maps of one clasper differ by a diffeomorphism that
moves only points of the region, and on a one-dimensional set this is an isotopy, since the set can
be moved off the region.

## Main results

* `Published3.Links.ClasperSurgery.exists_isotopy_of_isTamingMap`: two taming maps of one clasper.
* `Published3.Links.ClasperSurgery.exists_isTamingMap_isSurgeryMap`: from star charts to hairpin
  charts.
* `Published3.Links.ClasperSurgery.exists_isSurgeryMap_isotopy`: from hairpin charts to star charts.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ClasperSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- A diffeomorphism that fixes the outside of the region of a clasper acts on one-dimensional
closed sets as an isotopy. -/
theorem exists_isotopy_eqOn {P : Canon.GraphClasper o.toOther} {E : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hE : ∀ x ∉ P.region, E x = x) {Γ : Set M} (hΓ : IsClosed Γ) {n : ℕ} {c : Fin n → ℝ → M}
    {D : Fin n → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i)) (hcov : Γ ⊆ ⋃ i, c i '' D i) :
    ∃ B : Clasper.SupportedIsotopy (𝓡 3) M, ∀ x ∈ Γ, B.toFun 1 x = E x := by
  obtain ⟨A, hA⟩ := exists_isotopy_disjoint_region P hΓ hD hc hcov
  obtain ⟨B, -, hB⟩ := Clasper.TreeSurgery.exists_conjugationPath A.symm E P.isCompact_region
    (fun x _ => BoundarylessManifold.isInteriorPoint) hE
  exact ⟨B, fun x hx => hB x (disjoint_left.1 hA (mem_image_of_mem _ hx))⟩

/-- The hairpins of a clasper miss the link it is for and the outside of its region. -/
theorem disjoint_hairpin (P : Canon.GraphClasper o.toOther) (hP : P.IsFor γ)
    (i : Fin P.numEdges × Bool) : Disjoint (P.halfEdgeImage i Canon.Clasper.hairpin)
      (γ ∪ (interior P.region)ᶜ) := by
  obtain ⟨τ, hτ, -⟩ := P.exists_canonicalLink
  rw [disjoint_union_right]
  constructor
  · exact disjoint_left.2 fun p hp => Canon.GraphClasper.notMem_halfEdgeImage_hairpin hP i hp
  · rw [← (hτ.2 i).2.1]
    exact disjoint_compl_right.mono_left ((Canon.coreCircle_subset_range _).trans (hτ.2 i).1)

/-- **Two taming maps of one clasper differ by an isotopy** on a one-dimensional closed set. -/
theorem exists_isotopy_of_isTamingMap {P : Canon.GraphClasper o.toOther} {ψ ψ' : M → M}
    (h : P.IsTamingMap ψ) (h' : P.IsTamingMap ψ') (hγ : IsClosed γ) (hP : P.IsFor γ) {n : ℕ}
    {c : Fin n → ℝ → M} {D : Fin n → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i)) (hcov : γ ⊆ ⋃ i, c i '' D i) :
    ∃ B : Clasper.SupportedIsotopy (𝓡 3) M, ∀ x ∈ γ, B.toFun 1 (ψ x) = ψ' x := by
  obtain ⟨E, hE, hEψ⟩ := h.exists_diffeomorph h' (hγ.union isOpen_interior.isClosed_compl)
    (disjoint_hairpin P hP)
  have hout : ∀ {χ : M → M}, P.IsTamingMap χ → ∀ x ∉ P.region, χ x = x :=
    fun ⟨_, _, _, _, hχ⟩ => hχ
  have hfix : ∀ x ∉ P.region, E x = x := fun x hx => by
    have := hEψ x (.inr fun hi => hx (interior_subset hi))
    rwa [hout h x hx, hout h' x hx] at this
  obtain ⟨τ, σ, hτ, g, hψ⟩ := id h
  set C : Set M := ⋃ i, Canon.coreCircle (τ i)
  have hCo : IsOpen Cᶜ := g.isOpen_compl_core
  have hcC : ∀ x ∈ γ ∪ (interior P.region)ᶜ, x ∈ Cᶜ := fun x hx hC => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hC
    rw [(hτ.2 i).2.1] at hi
    exact disjoint_left.1 (disjoint_hairpin P hP i) hi hx
  have hcont : ContinuousOn ψ Cᶜ := g.contMDiffOn.continuousOn
  have hfr : ∀ x ∉ interior P.region, ψ x = x := by
    intro x hx
    have : (𝓝[P.regionᶜ] x).NeBot := by
      rwa [← mem_closure_iff_nhdsWithin_neBot, closure_compl]
    have hsub : P.regionᶜ ⊆ Cᶜ := fun y hy => hcC y (.inr fun hi => hy (interior_subset hi))
    have hx' := ((hcont x (hcC x (.inr hx))).mono hsub).tendsto
    exact tendsto_nhds_unique_of_eventuallyEq hx' (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hψ)
  have hΓ : IsClosed (ψ '' γ) := by
    have e : ψ '' γ = ψ '' (γ ∩ P.region) ∪ γ ∩ (interior P.region)ᶜ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxr : x ∈ P.region
        · exact .inl ⟨x, ⟨hx, hxr⟩, rfl⟩
        · rw [hψ x hxr]
          exact .inr ⟨hx, fun hi => hxr (interior_subset hi)⟩
      · rintro (⟨x, ⟨hx, -⟩, rfl⟩ | ⟨hy, hyi⟩)
        · exact ⟨x, hx, rfl⟩
        · exact ⟨y, hy, hfr y hyi⟩
    rw [e]
    exact ((P.isCompact_region.inter_left hγ).image_of_continuousOn
      (hcont.mono fun x hx => hcC x (.inl hx.1))).isClosed.union
        (hγ.inter isOpen_interior.isClosed_compl)
  obtain ⟨B, hB⟩ := exists_isotopy_eqOn hfix hΓ (c := fun i => ψ ∘ c i)
    (D := fun i => D i ∩ c i ⁻¹' Cᶜ)
    (fun i => (hc i).continuousOn.isOpen_inter_preimage (hD i) hCo)
    (fun i => g.contMDiffOn.comp ((hc i).mono inter_subset_left) fun t ht => ht.2) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hcov hx)
      exact mem_iUnion.2 ⟨i, t, ⟨ht, hcC _ (.inl hx)⟩, rfl⟩)
  exact ⟨B, fun x hx => (hB _ (mem_image_of_mem _ hx)).trans (hEψ x (.inl hx))⟩

/-- A framed link carried onto the link of a clasper and reglued inside its region gives a taming
map of the clasper with the same values on a set which the carrying map fixes. -/
theorem exists_isTamingMap_of_gluing {P : Canon.GraphClasper o.toOther} {ι : Type*}
    {τ : ι → Circle × ℂ → M} {D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {e : ι ≃ Fin P.numEdges × Bool}
    (hD : Canon.IsOrientationPreserving o.toOther o.toOther D) (hc : P.IsCarriedLink D e τ)
    (hDP : ∀ x ∉ P.region, D x = x) (hDγ : ∀ x ∈ γ, D x = x) (hγ : IsClosed γ) (hP : P.IsFor γ)
    {σ : ι → Circle × ℂ → M} {f : M → M}
    (g : Canon.IsFramedSurgeryGluing o.toOther o.toOther τ σ f) (hf : ∀ x ∉ P.region, f x = x) :
    ∃ ψ, P.IsTamingMap ψ ∧ ∀ x ∈ γ, ψ x = f x := by
  obtain ⟨ρ, hρ, -⟩ := P.exists_canonicalLink
  have g' := (g.comp_diffeomorph D hD).reindex e.symm
  obtain ⟨σ', ψ, gψ, hψ⟩ := Canon.GraphClasper.exists_gluing_eqOn g'
    (fun i => by simpa only [comp_apply, e.apply_symm_apply] using hc.core (e.symm i))
    (fun i z => by simpa only [comp_apply, e.apply_symm_apply] using hc.plane (e.symm i) z)
    hρ.1 (fun i => (hρ.2 i).2.1)
    (fun i z => by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      exact (hρ.2 i).2.2 z t ht)
    (hγ.union isOpen_interior.isClosed_compl) (disjoint_hairpin P hP)
  have hsymm : ∀ x, D x = x → D.symm x = x := fun x hx => by
    conv_lhs => rw [← hx]
    exact D.symm_apply_apply x
  refine ⟨ψ, ⟨ρ, σ', hρ, gψ, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [hψ x (.inr fun hi => hx (interior_subset hi))]
    show f (D.symm x) = x
    rw [hsymm x (hDP x hx), hf x hx]
  · rw [hψ x (.inl hx)]
    exact congrArg f (hsymm x (hDγ x hx))

/-- An admissible clasper in hairpin charts has an admissible graph clasper with the same A-degree
and with a map that realises surgery on it and agrees on the given set with a taming map. -/
theorem exists_isSurgeryMap_isTamingMap (P : Canon.GraphClasper o.toOther) (hA : P.IsAdmissible)
    (hs : P.IsFor γ) (hγ : IsClosed γ) :
    ∃ (G : Clasper.GraphClasper o γ) (f ψ : M → M), G.IsAdmissible ∧ G.aDegree = P.aDegree ∧
      G.IsSurgeryMap f ∧ P.IsTamingMap ψ ∧ ∀ x ∈ γ, ψ x = f x := by
  obtain ⟨G, U, τ, D, e, hG, hGd, hU, hUP, hD, hDP, hDγ, hc⟩ := exists_starClasper P hA hs
  obtain ⟨Q, -, hQA, -, -, hQ⟩ := exists_boxClasper_gluing hγ hU hc.link
  obtain ⟨χ, hχ⟩ := exists_isTamingMap_of_isAdmissible (hQA.1 hG)
  obtain ⟨σ, f, g, ⟨K, hK, hKU, hfK⟩, -⟩ := hQ χ hχ
  obtain ⟨ψ, hψ, hψf⟩ := exists_isTamingMap_of_gluing hD hc hDP hDγ hγ hs g
    fun x hx => hfK x fun h => hx (hUP (hKU h))
  exact ⟨G, f, ψ, hG, hGd, ⟨U, _, _, hU, ⟨K, hK, hKU, hfK⟩, g.isFramedSurgery⟩, hψ, hψf⟩

/-- An admissible graph clasper has an admissible clasper in hairpin charts with the same A-degree
and with a taming map that agrees on the given set with a map that realises surgery on it. -/
theorem exists_isTamingMap_isSurgeryMap (G : Clasper.GraphClasper o γ) (hG : G.IsAdmissible)
    (hγ : IsClosed γ) :
    ∃ (P : Canon.GraphClasper o.toOther) (f ψ : M → M), P.IsAdmissible ∧ P.aDegree = G.aDegree ∧
      P.IsFor γ ∧ G.IsSurgeryMap f ∧ P.IsTamingMap ψ ∧ ∀ x ∈ γ, f x = ψ x := by
  obtain ⟨P, -, hA, hd, hP, h⟩ := exists_boxClasper hγ G
  obtain ⟨ψ, hψ⟩ := exists_isTamingMap_of_isAdmissible (hA.1 hG)
  obtain ⟨f, hf, hfψ⟩ := h ψ hψ
  exact ⟨P, f, ψ, hA.1 hG, hd.symm, hP, hf, hψ, hfψ⟩

/-- An admissible clasper in hairpin charts has an admissible graph clasper with the same A-degree
and with a map that realises surgery on it and differs from each taming map by an isotopy on the
given one-dimensional set. -/
theorem exists_isSurgeryMap_isotopy {P : Canon.GraphClasper o.toOther} (hA : P.IsAdmissible)
    (hP : P.IsFor γ) (hγ : IsClosed γ) {n : ℕ} {c : Fin n → ℝ → M} {D : Fin n → Set ℝ}
    (hD : ∀ i, IsOpen (D i)) (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i))
    (hcov : γ ⊆ ⋃ i, c i '' D i) :
    ∃ (G : Clasper.GraphClasper o γ) (f : M → M), G.IsAdmissible ∧ G.aDegree = P.aDegree ∧
      G.IsSurgeryMap f ∧ ∀ ψ, P.IsTamingMap ψ →
        ∃ B : Clasper.SupportedIsotopy (𝓡 3) M, ∀ x ∈ γ, B.toFun 1 (ψ x) = f x := by
  obtain ⟨G, f, ψ', hG, hGd, hf, hψ', hff⟩ := exists_isSurgeryMap_isTamingMap P hA hP hγ
  refine ⟨G, f, hG, hGd, hf, fun ψ hψ => ?_⟩
  obtain ⟨B, hB⟩ := exists_isotopy_of_isTamingMap hψ hψ' hγ hP hD hc hcov
  exact ⟨B, fun x hx => (hB x hx).trans (hff x hx)⟩

end Published3.Links.ClasperSurgery
