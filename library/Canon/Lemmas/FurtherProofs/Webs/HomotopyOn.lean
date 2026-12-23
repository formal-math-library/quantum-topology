/-
The homotopy law for the instantons on one marked bundle.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionRegion
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.CarriedComparison
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwoAtlases
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Vertices
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Webs.ChainMapOn
import Canon.Lemmas.FurtherProofs.Webs.EndTerms
import Canon.Lemmas.FurtherProofs.Webs.OrbitEntries
import Canon.Lemmas.FurtherProofs.Webs.RegularDatum

/-!
# The homotopy law on one marked bundle

Two cobordisms of webs have the same foam and the same ends, but other metrics, perturbations and
charts.  The instantons on one marked bundle give a map of chains for each of them.  These maps are
homotopic.

## Main result

* `InstantonWeb.CylinderCobordism.exists_homotopy_chainMapOn`
-/

open scoped Manifold ContDiff Quaternion
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}

local instance : BorelSpace M := ⟨rfl⟩

variable
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  (haf : Official.IsFree a) (hbf : Official.IsFree b)
  (hX : ∀ i, Convex ℝ (X.atlas.domain i)) {C : Set (Bifold X.atlas)} (hC : X.IsMarkedRegion C)
  (hM : HasIndexStep 2 𝓘(ℝ, Coord 4) (Bifold X.atlas))
include ha hb haf hbf hX hC hM

variable (hY : ∀ i, Convex ℝ (Y.atlas.domain i)) {h : X.atlas.HasLifts Y.atlas}
  {h' : Y.atlas.HasLifts X.atlas} (hI : ∀ x : Bifold X.atlas, ¬IsClopenOnStrata 𝓘(ℝ, Coord 4) {x})
include hY hI

/-- **The homotopy law on one marked bundle** in the charts of two atlases. -/
theorem exists_homotopy_chainMapOn (hg : X.IsGoodUpTo 0) (hg' : Y.IsGoodUpTo 0)
    {c : MarkedConnection X.atlas U₄ w₄} {d : MarkedConnection Y.atlas U₄ w₄}
    {R : MarkedConnection (X.atlas.union Y.atlas h h') U₄ w₄} (hc : c.IsPart R Sum.inl)
    (hd : d.IsPart R Sum.inr) {α : MarkedConnection a.atlas U w}
    {β : MarkedConnection b.atlas U' w'}
    (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2))
    (hα' : Y.left.IsAsymptotic d α (Iic (-1))) (hβ' : Y.right.IsAsymptotic d β (Ici 2))
    (hRα : ∀ i x t, a.atlas.IsRegularPoint i x → t < 0 →
      R.bundle.transition (.inl (X.left.index i)) (.inr (Y.left.index i)) (timeCons t x)
        (timeCons t x) = 1)
    (hRβ : ∀ i x t, b.atlas.IsRegularPoint i x → 1 < t →
      R.bundle.transition (.inl (X.right.index i)) (.inr (Y.right.index i)) (timeCons t x)
        (timeCons t x) = 1) :
    ∃ H, X.chainMapOn c + Y.chainMapOn d = H ∘ₗ a.differential + b.differential ∘ₗ H := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨T, T', hT, hT', hN, δ₁, hδ₁, h1⟩ := X.exists_isTermOf ha hb α β
  obtain ⟨δ₂, hδ₂, h2⟩ := Y.exists_cutoff_eq_zero
  obtain ⟨δ, hδ, h3, h4⟩ : ∃ δ > 0, δ + δ ≤ δ₁ + δ₁ ∧ δ + δ ≤ δ₂ :=
    ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂), add_le_add (min_le_left _ _) (min_le_left _ _),
      (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq (add_halves δ₂)⟩
  obtain ⟨m⟩ := (X.bifoldEnds ha hb hα hβ).nonempty_model (ho := X.isOriented) (hA := hX)
    (S := X.sliceTerm ha hb T T') c.isConnection hδ
  obtain ⟨m'⟩ := (Y.bifoldEnds ha hb hα' hβ').nonempty_model (ho := Y.isOriented) (hA := hY)
    (S := Y.sliceTerm ha hb T T') d.isConnection hδ
  have hC' : Y.IsMarkedRegion C := .of_hasLifts hC h h'
  obtain ⟨Q, hQ1, hQt, -, -, hQ⟩ := X.exists_isRegularDatum haf hbf hg hα hβ hT hT' hN hδ hδ
    (fun s hs => h1 s (hs.trans h3)) m hC
  obtain ⟨Q', hQ1', hQt', hQw, hQl, hQ'⟩ := Y.exists_isRegularDatum haf hbf hg' hα' hβ' hT hT' hN hδ
    hδ (fun s hs => h2 s (hs.trans h4)) m' hC'
  have h5 := X.hasEntries_chainMapOn hα hβ hC.exists_motion hT hT' hN hδ
    (fun s hs => h1 s (by linarith)) m hQ1 hQ.isCylindrical hQt haf hbf hg
  have h6 := Y.hasEntries_chainMapOn hα' hβ' hC.exists_motion hT hT' hN hδ
    (fun s hs => h2 s (by linarith)) m' hQ1' hQ'.isCylindrical hQt' haf hbf hg'
  refine X.exists_homotopy_of_hasEntries haf hbf hT hT' hN
    (n := fun s => m.bundle.orbitNumber (m.ends.symmetries (X.endGroup ha hb α β))
      (Q.problem fun _ _ => ()) {z | z.2 ∈ m.ends.withOrbits (X.endGroup ha hb α β) s} 1)
    (n' := fun s => m'.bundle.orbitNumber (m'.ends.symmetries (Y.endGroup ha hb α β))
      (Q'.problem fun _ _ => ()) {z | z.2 ∈ m'.ends.withOrbits (Y.endGroup ha hb α β) s} 1) h5 h6 ?_
  by_cases hne : ∀ e, Nonempty ((hN e).slice.datum.CriticalClass)
  swap
  · obtain ⟨e, he⟩ := not_forall.1 hne
    exact ⟨0, fun s => (he (s e).exists_rep.nonempty).elim⟩
  have : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  have hXc : PreconnectedSpace (Bifold X.atlas) := inferInstanceAs (PreconnectedSpace (ℝ × M))
  obtain ⟨y₀⟩ : Nonempty (X.slices ha hb α β (.inr 0)).Slice := inferInstanceAs (Nonempty M)
  have h0 : (0 : ℝ) < 1 * 1 := by norm_num
  have h7 := h0.trans_eq (m'.ends.isEndSystem.apply_map (.inr 0) (1, y₀)
    (((m'.ends.endAt _).mem_source_map _).2 h0)).symm
  obtain ⟨h8, U, h9⟩ := m.exists_isEquivalence m' hδ.le ⟨_, h7⟩ hc.bundle hd.bundle
    (fun e => by rcases e with e | e <;> exact fun _ _ => rfl) (fun e i x t hx ht => by
      rcases e with e | e
      · exact hRα i x t hx (by linarith [show 0 < -1 * t from ht])
      · exact hRβ i x t hx (by linarith [show 1 < 1 * t from ht]))
  have hG := X.isSymmetryGroup_endGroup haf hbf hT hT'
  have hGd (e) : ((hN e).slice.datum).IsDetected (X.endGroup ha hb α β e) := by
    have h1 : ConnectedSpace (hN e).slice.datum.Slice := by
      rcases e with e | e <;> exact inferInstanceAs (ConnectedSpace M)
    have h2 : Finite (hN e).slice.datum.CriticalClass :=
      inferInstanceAs (Finite (hN e).slice.Generator)
    have h3 := hne e
    exact SliceDatum.IsSymmetryGroup.isDetected (N := (hN e).slice.datum)
      (isSlight_compl_regular (X.slices ha hb α β e).atlas) (hG e) le_rfl
  have hK : ∀ x ∈ identity Y.atlas X.atlas '' {x | m'.ends.time x ≤ 0}, m.ends.time x ≤ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra! h
    obtain ⟨e, p, hp, hpx⟩ := m.ends.isEndSystem.exists_map_eq h
    have h1 := ((m.ends.endAt e).mem_source_map p).1 hp
    have h2 : (m'.ends.endAt e).map p = x := (h8 e p.1 p.2 h1).trans hpx
    exact (h1.trans_eq (m'.ends.isEndSystem.apply_map e p
      (((m'.ends.endAt e).mem_source_map p).2 h1)).symm).not_ge (h2 ▸ hx)
  obtain ⟨f, hf⟩ := ModTwoSlice.exists_orbitBoundary_eq_of_isEquivalence
    (N := fun e => (hN e).slice) (W₁ := m.ends) hM one_lt_two (isSharp _)
    (fun x _ => hasSignChart _ x)
    (fun V hV hV' => (hV.eq_univ hV').symm ▸ ⟨.inr 0, hG _, hGd _, (1, y₀), h0, trivial⟩)
    (fun x hx => hC.hasOuterExtension hδ.le m hx) hI (fun e => (hG e).isUniformGroup)
    (fun e => isSlight_compl_regular (X.slices ha hb α β e).atlas) hQ' hQ h9.symm
    (fun k t y ht => (h8 k t y ht).symm) hK hδ hQw hQ1' hQl
  exact ⟨f, fun s => (add_comm _ _).trans (hf s)⟩

end InstantonWeb.CylinderCobordism
