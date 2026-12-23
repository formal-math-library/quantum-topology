import Canon.Bridge.Proofs.Clasper.CarriedGluing
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Bridge.Proofs.Clasper.LinkIsotopy
import Canon.Bridge.Proofs.Clasper.Model.ForthTame
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Lemmas.Clasper.LinkSurgeryIndependence

/-!
# Surgery on links along claspers in star charts and in hairpin charts

A graph clasper in star charts has a clasper in hairpin charts inside its neighbourhood, with the
same incidences, and a diffeomorphism that fixes the link carries the framed link of the first onto
that of the second.  So each map that tames the second clasper agrees on the link with a map that
realises surgery on the first, and the two claspers have the same results of surgery as soon as the
second is tame.  Tree claspers with a disk-leaf are.

## Main results

* `Published3.Links.ClasperSurgery.exists_boxClasper_gluing`,
  `Published3.Links.ClasperSurgery.exists_boxClasper`: the clasper in hairpin charts.
* `Published3.Links.ClasperSurgery.isSurgeryResult_iff`: the results of surgery on tame claspers.
* `Published3.Links.ClasperSurgery.exists_isSurgeryResult_iff_isSurgery`: surgery on tree claspers.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ClasperSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- Every graph clasper has solid tori about its framed link that are read on the circle. -/
theorem exists_isFramedLinkTubes (G : Clasper.GraphClasper o γ) :
    ∃ (U : Set M) (τ : Fin G.numEdges × Bool → Circle × ℂ → M),
      G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧
        Canon.IsFramedLinkTubes o.toOther τ := by
  obtain ⟨U, κ, hκ, c, e, L, T, hT, hTo⟩ := G.exists_isSurgeryTube_tube
  refine ⟨U, Clasper.tubeCircleForm κ, ?_, ?_⟩
  · obtain ⟨ends, twist, χ, hχ, hN, hf⟩ := hκ.exists_isAtlas_circleForm
    exact ⟨ends, twist, χ, hχ, hN, fun x t w hw => hf x t w hw⟩
  · have hl := T.isFramedLinkTubes_circleTube hTo
    have he : (fun i => T.circleTube (e.symm i)) = Clasper.tubeCircleForm κ := by
      funext i p
      show T (e.symm i) _ = κ i _
      rw [hT, e.apply_symm_apply]
    rw [← he]
    exact ⟨fun i => hl.tube _, fun i j hij => hl.disjoint (e.symm.injective.ne hij), inferInstance⟩

/-- Solid tori about the framed link of a graph clasper have a clasper in hairpin charts inside
their neighbourhood with the same incidences: every taming map of it gives a regluing of the solid
tori which moves only points of a compact set in the neighbourhood and agrees with the taming map
on the given set. -/
theorem exists_boxClasper_gluing (hγ : IsClosed γ) {G : Clasper.GraphClasper o γ} {U : Set M}
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M}
    (hU : G.IsSurgeryTube U fun i => Canon.solidTorusCover (τ i))
    (hl : Canon.IsFramedLinkTubes o.toOther τ) :
    ∃ P : Canon.GraphClasper o.toOther, (G.IsTree ↔ P.IsTree) ∧
      (G.IsAdmissible ↔ P.IsAdmissible) ∧ G.aDegree = P.aDegree ∧ P.IsFor γ ∧
      ∀ ψ, P.IsTamingMap ψ → ∃ σ f, Canon.IsFramedSurgeryGluing o.toOther o.toOther τ σ f ∧
        (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, f x = x) ∧ ∀ x ∈ γ, f x = ψ x := by
  obtain ⟨ends, twist, χ, hχ, hN, hτ⟩ := hU
  obtain ⟨P, e, i, Φ, hk, hne, -, hadj, hfor, -, hreg, hor, -, hfixγ, ⟨K, hK, hKN, hfix⟩, hcar⟩ :=
    hχ.exists_toOther Clasper.ModelBridge.forthModel hl hτ
  refine ⟨P, G.isTree_iff_other P hχ (fun v w _ => hadj v w) hne.symm,
    G.isAdmissible_iff_other P hχ (fun v => ?_) fun v w _ => hadj v w,
    G.aDegree_eq_other P hχ (fun v => ?_) fun v w _ => hadj v w, hfor, ?_⟩
  · rw [hk]
    cases e v with
    | inl l => simp [Clasper.kindOf]
    | inr c => cases c <;> simp [Clasper.kindOf]
  · rw [hk]
    cases e v with
    | inl l => simp [Clasper.kindOf]
    | inr c => cases c <;> simp [Clasper.kindOf]
  rintro ψ ⟨ρ, σ, hρ, g, hψ⟩
  set C : Set M := P.region ∪ K
  have hd : ∀ j, Disjoint (P.halfEdgeImage j Canon.Clasper.hairpin) (γ ∪ (interior C)ᶜ) := by
    intro j
    rw [disjoint_union_right]
    constructor
    · exact disjoint_left.2 fun p hp => Canon.GraphClasper.notMem_halfEdgeImage_hairpin hfor j hp
    · rw [← (hρ.2 j).2.1]
      exact disjoint_compl_right.mono_left ((Canon.coreCircle_subset_range _).trans
        ((hρ.2 j).1.trans (interior_mono subset_union_left)))
  obtain ⟨σ', f, gf, hf⟩ := hcar.exists_gluing hor hρ g
    (hγ.union isOpen_interior.isClosed_compl) hd
  refine ⟨σ', f, gf, ⟨C, P.isCompact_region.union hK, hN ▸ union_subset hreg hKN,
    fun x hx => ?_⟩, fun x hx => ?_⟩
  · have hΦ : Φ x = x := hfix x fun h => hx (.inr h)
    rw [hf x (by rw [hΦ]; exact .inr fun hi => hx (interior_subset hi)), hΦ]
    exact hψ x fun hi => hx (.inl hi)
  · rw [hf x (by rw [hfixγ x hx]; exact .inl hx), hfixγ x hx]

/-- A graph clasper has a clasper in hairpin charts inside its neighbourhood with the same
incidences, whose taming maps agree on the given set with maps that realise surgery on the first
clasper. -/
theorem exists_boxClasper (hγ : IsClosed γ) (G : Clasper.GraphClasper o γ) :
    ∃ P : Canon.GraphClasper o.toOther, (G.IsTree ↔ P.IsTree) ∧
      (G.IsAdmissible ↔ P.IsAdmissible) ∧ G.aDegree = P.aDegree ∧ P.IsFor γ ∧
      ∀ ψ, P.IsTamingMap ψ → ∃ f, G.IsSurgeryMap f ∧ ∀ x ∈ γ, f x = ψ x := by
  obtain ⟨U, τ, hU, hl⟩ := exists_isFramedLinkTubes G
  obtain ⟨P, hT, hA, hd, hfor, h⟩ := exists_boxClasper_gluing hγ hU hl
  refine ⟨P, hT, hA, hd, hfor, fun ψ hψ => ?_⟩
  obtain ⟨σ, f, g, hK, hf⟩ := h ψ hψ
  exact ⟨f, ⟨U, _, _, hU, hK, g.isFramedSurgery⟩, hf⟩

variable {a c : ℕ} {P₀ : Fin a × Bool → M}

/-- If a clasper in hairpin charts is tame, and its taming maps agree on the link with maps that
realise surgery on a graph clasper, then both claspers have the same results of surgery. -/
theorem isSurgeryResult_iff {γ : Clasper.Link (𝓡 3) M P₀ c} {G : Clasper.GraphClasper o γ.carrier}
    {Q : Canon.GraphClasper o.toOther} (hfor : Q.IsFor γ.carrier)
    (hmap : ∀ ψ, Q.IsTamingMap ψ → ∃ f, G.IsSurgeryMap f ∧ ∀ x ∈ γ.carrier, f x = ψ x)
    (hψ : ∃ ψ, Q.IsTamingMap ψ) (γ' : Clasper.Link (𝓡 3) M P₀ c) :
    Q.IsSurgeryResult γ.toProperLink γ'.toProperLink ↔
      ∃ γ₁, γ.IsSurgery G γ₁ ∧ γ₁.Equivalent γ' := by
  have hcirc : ∀ {f ψ : M → M} {γ₁ : Clasper.Link (𝓡 3) M P₀ c},
      (∀ x ∈ γ.carrier, f x = ψ x) → (∀ j s, γ₁.toFun j s = f (γ.toFun j s)) →
      ∀ j t, γ₁.toProperLink.circle j t = ψ (γ.toProperLink.circle j t) := by
    intro f ψ γ₁ hf h j t
    rw [Clasper.Link.toProperLink_circle, Clasper.Link.toProperLink_circle, h,
      hf _ (γ.circle_mem_carrier _ _)]
  have harc : ∀ {f ψ : M → M} {γ₁ : Clasper.Link (𝓡 3) M P₀ c},
      (∀ x ∈ γ.carrier, f x = ψ x) → (∀ i t, γ₁.arc i t = f (γ.arc i t)) →
      ∀ i t, γ₁.toProperLink.arc i t = ψ (γ.toProperLink.arc i t) := by
    intro f ψ γ₁ hf h i t
    rw [Clasper.Link.toProperLink_arc, Clasper.Link.toProperLink_arc, h,
      hf _ (γ.arc_mem_carrier _ _)]
  constructor
  · rintro ⟨-, ψ, hψ, L, hLc, hLa, hL⟩
    obtain ⟨f, hf, hfψ⟩ := hmap ψ hψ
    obtain ⟨γ₁, h₁, h₁a, h₁c⟩ := Clasper.Link.exists_isSurgery_of_isSurgeryMap hf
    refine ⟨γ₁, h₁, Clasper.Link.equivalent_iff_isIsotopic.2 ?_⟩
    refine .trans _ _ _ (Canon.ProperLink.isIsotopic_of_eqOn (fun j t => ?_) fun i t ht => ?_) hL
    · rw [hcirc hfψ h₁c, hLc]
    · rw [harc hfψ h₁a, hLa i t ht]
  · rintro ⟨γ₁, h₁, h⟩
    obtain ⟨ψ, hψ⟩ := hψ
    obtain ⟨f, hf, hfψ⟩ := hmap ψ hψ
    obtain ⟨γ₂, h₂, h₂a, h₂c⟩ := Clasper.Link.exists_isSurgery_of_isSurgeryMap hf
    refine ⟨by rwa [Clasper.Link.image_toProperLink], ψ, hψ, γ₂.toProperLink, hcirc hfψ h₂c,
      fun i t _ => harc hfψ h₂a i t, ?_⟩
    exact Clasper.Link.equivalent_iff_isIsotopic.1 ((h₂.equivalent h₁).trans h)

/-- A link covers a closed set. -/
theorem isClosed_carrier {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [T2Space N]
    [ChartedSpace H N] {P₁ : Fin a × Bool → N} (γ : Clasper.Link J N P₁ c) : IsClosed γ.carrier :=
  ((isCompact_iUnion fun i => isCompact_range (γ.continuous_arc i)).union
    γ.toLink.isCompact_carrier).isClosed

/-- **Surgery on tree claspers is the same in both parts of the library**, in manifolds without boundary:
every admissible tree clasper in star charts has an admissible tree clasper in hairpin charts of
the same A-degree with the same results of surgery on links. -/
theorem exists_isSurgeryResult_iff_isSurgery (γ : Clasper.Link (𝓡 3) M P₀ c)
    (G : Clasper.GraphClasper o γ.carrier) (hT : G.IsTree) (hA : G.IsAdmissible) :
    ∃ Q : Canon.GraphClasper o.toOther, Q.IsTree ∧ Q.IsAdmissible ∧ Q.aDegree = G.aDegree ∧
      ∀ γ' : Clasper.Link (𝓡 3) M P₀ c,
        Q.IsSurgeryResult γ.toProperLink γ'.toProperLink ↔
          ∃ γ₁, γ.IsSurgery G γ₁ ∧ γ₁.Equivalent γ' := by
  obtain ⟨Q, hQT, hQA, hQd, hfor, hmap⟩ := exists_boxClasper (isClosed_carrier γ) G
  exact ⟨Q, hQT.1 hT, hQA.1 hA, hQd.symm, fun γ' => isSurgeryResult_iff hfor hmap
    (Canon.GraphClasper.exists_isTamingMap_of_isAdmissible (hQT.1 hT) (hQA.1 hA)) γ'⟩

end Published3.Links.ClasperSurgery
