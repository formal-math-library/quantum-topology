/-
The product cobordism of a web gives the identity up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.ChangedLimits
import Canon.Lemmas.FurtherProofs.FoamMaps.ProductBundle
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.EquivalentCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detected
import Canon.Lemmas.FurtherProofs.Webs.ChainLaw
import Canon.Lemmas.FurtherProofs.Webs.MarkedBundles
import Canon.Lemmas.FurtherProofs.Webs.OrbitEntries
import Canon.Lemmas.FurtherProofs.Webs.ProductModel
import Canon.Lemmas.FurtherProofs.Webs.ProductRegion
import Canon.Lemmas.FurtherProofs.Webs.SumOfParts

/-!
# The product cobordism gives the identity

The product cobordism of the data of a web gives a map of chains which is homotopic to the identity.
It is a sum over the marked bundles which carry critical connections.  On each of them the numbers
of instantons are those of a cylinder over an orbifold.

## Main results

* `InstantonWeb.FloerData.exists_homotopy_chainMapOn_marked`: the instantons on one marked bundle.
* `InstantonWeb.FloerData.exists_homotopy_chainMap_product`: **the product cobordism**.
-/

open scoped Manifold ContDiff
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official GaugeAnalysis.WebProductCylinder
open GaugeAnalysis.Marking (carries_carriedForm isConnection_carriedForm)

noncomputable section

namespace InstantonWeb.FloerData

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w : Set M}
  {a : FloerData (𝓡 3) S U w} {l r : CollarPerturbation a.atlas U w}

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Isomorphisms of marked bundles over the product give isomorphisms of the slices. -/
private theorem sameBundle_of_marked {α β : MarkedConnection a.atlas U w}
    (h : (marked α).SameBundle (marked β)) : α.SameBundle β := by
  obtain ⟨τ, h1, h2⟩ := h
  let e := productEnd a.metric (some false)
  have h3 (γ : MarkedConnection a.atlas U w) : e.IsAsymptotic (marked γ) γ (Iio 0) :=
    isAsymptotic_marked (some false) subset_rfl
  have h4 : (-1 : ℝ) ∈ Iio (0 : ℝ) := mem_Iio.2 neg_one_lt_zero
  exact ⟨_, (e.isPiece isOpen_Iio).isBundleIso_slice (h3 α).1 (h3 β).1 h1 h4,
    e.isCompatible_slice isOpen_Iio (h3 β).1 ⟨(h3 α).2.1, (h3 α).2.2.1⟩
      ⟨(h3 β).2.1, (h3 β).2.2.1⟩ h1 h4 (by simp) h2⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- Each instanton over the product cobordism lives on exactly one marked bundle. -/
private theorem existsUnique_sameBundle {s : Finset (MarkedConnection a.atlas U w)}
    (hs : ∀ α ∈ s, α.IsReduced) (hs₁ : ∀ α ∈ s, ∀ β ∈ s, α.SameBundle β → α = β)
    (hs₂ : ∀ c : a.CriticalPoint, ∃ α ∈ s, α.SameBundle c.1) {I : (a.product l r).Triple}
    (hI : (a.product l r).IsInstanton I) : ∃! α, α ∈ s ∧ (marked α).SameBundle I.1 := by
  obtain ⟨α, hα, hαI⟩ := hs₂ ⟨I.2.1, hI.1⟩
  obtain ⟨σ, h1, h2⟩ := hαI.symm
  obtain ⟨c, τ, hc, h3⟩ := (a.product l r).exists_isIso_left
    ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1⟩ (α := α.withForm ⟨_, isConnection_carriedForm h1
      I.2.1.isConnection⟩) ⟨h1, carries_carriedForm h1, h2⟩ ⟨(hs α hα).1, (hs α hα).2⟩
  have h4 : MarkedConnection.SameBundle (marked _) c := exists_isBundleIso_marked h3.2.2.1
  have h5 : (marked α).SameBundle I.1 := h4.trans (.symm ⟨_, hc.1, hc.2.2⟩)
  exact ⟨α, ⟨hα, h5⟩, fun β ⟨hβ, hβI⟩ => hs₁ β hβ α hα (sameBundle_of_marked (hβI.trans h5.symm))⟩

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The marked bundles over the product are asymptotic to their slices. -/
private theorem isAsymptotic_ends (α : MarkedConnection a.atlas U w) :
    (a.product l r).left.IsAsymptotic (marked α) α (Iic (-1)) ∧
      (a.product l r).right.IsAsymptotic (marked α) α (Ici 2) :=
  ⟨isAsymptotic_marked (some false) fun t (ht : t ≤ -1) => show t < 0 by linarith,
    isAsymptotic_marked (some true) fun t (ht : 2 ≤ t) => show 1 < t by linarith⟩

local instance : BorelSpace M := ⟨rfl⟩

variable (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (haf : Official.IsFree a)
include ha haf

open Classical in
/-- **The instantons on one marked bundle** over the product cobordism give the identity on the
classes of this bundle, up to homotopy. -/
theorem exists_homotopy_chainMapOn_marked (hg : (a.product l r).IsGoodUpTo 0)
    {α : MarkedConnection a.atlas U w}
    {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hN : ((markedSlice a.metric a.isOriented ha α).datum T).IsRegularModTwo)
    {p : (a.CriticalClass →₀ ZMod 2) →ₗ[ZMod 2] a.CriticalClass →₀ ZMod 2}
    (hp : HasEntries (toClass hT) (toClass hT) p fun x y =>
      if toClass hT x = toClass hT y then 1 else 0) :
    ∃ h, (a.product l r).chainMapOn (marked α) + p = h ∘ₗ a.differential + a.differential ∘ₗ h := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨hα, hβ⟩ := isAsymptotic_ends (l := l) (r := r) α
  have hN' (e) : (((a.product l r).slices ha ha α α e).datum
      ((a.product l r).sliceTerm ha ha T T e)).IsRegularModTwo := by
    obtain i | i := e
    all_goals exact hN
  have hX (i) : Convex ℝ ((a.product l r).atlas.domain i) :=
    GaugeAnalysis.WebProductCylinder.convex_domain a.atlas ha i
  obtain ⟨δ, hδ, h0⟩ : ∃ δ > 0, ∀ s ≤ δ + δ, (l.cutoff s = 0 ∧ l.bump s = 0) ∧ r.cutoff s = 0 ∧
      r.bump s = 0 := by
    obtain ⟨δ₁, h₁, h₁'⟩ := l.collar
    obtain ⟨δ₂, h₂, h₂'⟩ := r.collar
    refine ⟨min δ₁ δ₂ / 2, by positivity, fun s hs => ?_⟩
    rw [add_halves] at hs
    exact ⟨(h₁' s).1 (hs.trans (min_le_left _ _)), (h₂' s).1 (hs.trans (min_le_right _ _))⟩
  obtain ⟨m⟩ := ((a.product l r).bifoldEnds ha ha hα hβ).nonempty_model
    (ho := (a.product l r).isOriented) (hA := hX) (S := (a.product l r).sliceTerm ha ha T T)
    (marked α).isConnection hδ
  have hC : (a.product l r).IsMarkedRegion univ := isMarkedRegion_product
  obtain ⟨Q, hQ1, hQt, hQw, hQl, hQ⟩ := (a.product l r).exists_isRegularDatum haf haf hg hα hβ hT hT
    hN' hδ hδ (fun s hs => ⟨(h0 s hs).1.1, (h0 s hs).1.2, (h0 s hs).2⟩) m hC
  obtain ⟨W, j, V, hW, hj, e⟩ := exists_isEquivalence_cylinder hδ m
  have h1 := (a.product l r).hasEntries_chainMapOn hα hβ hC.exists_motion hT hT hN'
    hδ (fun s hs => ⟨(h0 s (hs.trans (by linarith))).1.1, (h0 s (hs.trans (by linarith))).1.2,
      (h0 s (hs.trans (by linarith))).2⟩) m hQ1 hQ.isCylindrical hQt haf haf hg
  have hG (e) : (hN' e).slice.datum.IsSymmetryGroup ((a.product l r).endGroup ha ha α α e) := by
    obtain i | i := e
    all_goals exact haf.isSymmetryGroup.isSymmetryGroup_turnGroup hT
  refine (a.product l r).exists_homotopy_of_hasEntries haf haf hT hT hN'
    (n := fun s => m.bundle.orbitNumber (m.ends.symmetries ((a.product l r).endGroup ha ha α α))
      (Q.problem fun _ _ => ()) {z | z.2 ∈ m.ends.withOrbits _ s} 1)
    (n' := fun s => if s (.inl 0) ≍ s (.inr 0) then 1 else 0) h1 ?_ ?_
  · convert hp using 3 with x y
    exact if_congr (heq_iff_eq.trans (toClass_eq_iff haf hT x y).symm) rfl rfl
  obtain h | h := isEmpty_or_nonempty T.CriticalClass
  · exact ⟨0, fun s => h.elim (s (.inl 0)).out⟩
  have i₂ : ConnectedSpace (hN' (.inl 0)).slice.datum.Slice := hN.connectedSpace
  have i₃ : Nonempty (hN' (.inl 0)).slice.datum.CriticalClass := h
  have i₄ : Finite (hN' (.inl 0)).slice.datum.CriticalClass := hN.slice.isMorse.finite
  exact ModTwoSlice.exists_orbitBoundary_eq_one_of_isEquivalence (N := hN.slice)
    (N' := fun e => (hN' e).slice) (by rintro (i | i) <;> rfl) hW hG .rfl
    ((hG (.inl 0)).isDetected (isSlight_compl_regular a.atlas) le_rfl) hQ e hj
    (fun x hx => hx) hδ hQw hQ1 hQl

/-- **The product cobordism** gives the identity, up to homotopy. -/
theorem exists_homotopy_chainMap_product [Finite a.CriticalClass]
    (hg : (a.product l r).IsGoodUpTo 1)
    (hM : HasIndexStep 2 𝓘(ℝ, Coord 4) (Bifold (a.product l r).atlas)) :
    ∃ h, (a.product l r).chainMap + LinearMap.id =
      h ∘ₗ a.differential + a.differential ∘ₗ h := by
  classical
  obtain ⟨s, hs, hs₁, hs₂⟩ := a.exists_finset_sameBundle
  choose T hT hN _ using exists_isRegularModTwo a ha (isSlight_compl_regular a.atlas)
  have i₁ (α) : Finite (T α).CriticalClass := (hN α).slice.isMorse.finite
  choose p hp using fun α => exists_hasEntries (toClass (hT α)) (toClass (hT α))
    (n := fun x y => if toClass (hT α) x = toClass (hT α) y then 1 else 0)
    fun x x' y y' hx hy => by rw [hx, hy]
  choose h hh using fun α => exists_homotopy_chainMapOn_marked ha haf (l := l) (r := r)
    (fun I hI d hd => hg I hI d (hd.trans zero_le_one)) (hT α) (hN α) (hp α)
  have hC : (a.product l r).IsMarkedRegion univ := isMarkedRegion_product
  have hf (α) := ((a.product l r).chainMapOn_comp_differential_of_isGoodUpTo ha ha haf haf
    (GaugeAnalysis.WebProductCylinder.convex_domain a.atlas ha) hC hM (fun x hx => by
      obtain ⟨y, rfl, h⟩ := hC.exists_lt _ (mem_univ x) hx rfl
      exact h.false) hg (isAsymptotic_ends α).1 (isAsymptotic_ends α).2).1
  have h1 : (a.product l r).chainMap = ∑ α ∈ s, (a.product l r).chainMapOn (marked α) :=
    (a.product l r).chainMap_eq_sum (fun I hI _ => existsUnique_sameBundle hs hs₁ hs₂ hI)
      fun α _ => hf α
  refine ⟨∑ α ∈ s, h α, ?_⟩
  rw [h1, ← sum_eq_id hs₁ hs₂ hT hp, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun α _ => hh α]
  refine LinearMap.ext fun x => ?_
  simp [LinearMap.sum_apply, Finset.sum_add_distrib]

end InstantonWeb.FloerData
