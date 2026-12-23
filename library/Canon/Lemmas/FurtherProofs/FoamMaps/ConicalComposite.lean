/-
The composite law for foams with tetrahedral points.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.FilledPairs
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedLists
import Canon.Lemmas.FurtherProofs.FoamMaps.SplitBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.IsometricParts

/-!
# The composite law with tetrahedral points

Two cobordisms between webs with tetrahedral points make up a third one.  If the metrics are cones
near these points, then the map of the composite is homotopic to the composite of the maps.

The instantons are counted on finitely many marked bundles with given limits.  These fall into
classes: two of them belong together if they are isomorphic without the tetrahedral points.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_homotopy_chainMap`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set TopologicalSpace InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.InstantonKnot (AllAvoid)
open OrbifoldSpace QuaternionBundle.Ends InstantonWeb.CylinderCobordism

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {d : FloerData (𝓡 3) S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation d.metric d.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation d.metric d.perturbation S₃ U₃ w₃}
  {h : Composite X Y Z}

/-- Sums of maps which are homotopic to zero. -/
private theorem exists_sum_eq_homotopy {R M N ι : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {f : M →ₗ[R] M} {g : N →ₗ[R] N} {s : Finset ι}
    {L : ι → M →ₗ[R] N} (h : ∀ i ∈ s, ∃ H, L i = H ∘ₗ f + g ∘ₗ H) :
    ∃ H, ∑ i ∈ s, L i = H ∘ₗ f + g ∘ₗ H := by
  choose! H hH using h
  refine ⟨∑ i ∈ s, H i, (Finset.sum_congr rfl hH).trans ?_⟩
  ext x
  simp [Finset.sum_add_distrib, LinearMap.sum_apply, map_sum]

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **Each marked bundle** over a composite is isomorphic to one with static connections which
consists of two others. -/
private theorem exists_isJoined_isAsymptotic
    (hw : ∀ m ∈ (w' ∩ U') \ S', IsCodimTwoAt 3 (U' \ S') w' m) {c : MarkedConnection Z.atlas U₃ w₃}
    {α : MarkedConnection a.atlas U w} {γ : MarkedConnection d.atlas U'' w''}
    (hα : Z.left.IsAsymptotic c α (Iic (-1))) (hγ : Z.right.IsAsymptotic c γ (Ici 2)) :
    ∃ c₁ β c₂ e, c.SameBundle e ∧ h.IsJoined c₁ β c₂ e ∧ X.left.IsAsymptotic c₁ α (Iic (-1)) ∧
      X.right.IsAsymptotic c₁ β (Ici 2) ∧ Y.left.IsAsymptotic c₂ β (Iic (-1)) ∧
      Y.right.IsAsymptotic c₂ γ (Ici 2) ∧ Z.left.IsAsymptotic e α (Iic (-1)) ∧
      Z.right.IsAsymptotic e γ (Ici 2) := by
  obtain ⟨c₁, β, c₂, e, τ, h1, h2, hc, h4, h5, h6, h7⟩ := h.exists_isJoined_of hw
    ⟨hα.1, hα.2.1, hα.2.2.1⟩ ⟨hγ.1, hγ.2.1, hγ.2.2.1⟩
  obtain ⟨B₁, k1, k2⟩ := X.exists_isAsymptotic_withForm h4 h5
  obtain ⟨B₂, k3, k4⟩ := Y.exists_isAsymptotic_withForm h6 h7
  obtain ⟨B, hc, k5, k6⟩ := hc.exists_isAsymptotic_withForm h4 h7
  exact ⟨c₁.withForm B₁, β, c₂.withForm B₂, e.withForm B, ⟨τ, h1, h2⟩,
    ⟨⟨hc.1.1, hc.1.2, hc.1.3⟩, ⟨hc.2.1, hc.2.2, hc.2.3⟩, hc.3, hc.4, hc.5⟩, k1, k2, k3, k4, k5, k6⟩

local instance : BorelSpace M := ⟨rfl⟩

variable (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  (hd : ∀ i, Convex ℝ (d.atlas.domain i)) {hX : ∀ i, Convex ℝ (X.atlas.domain i)}
  {hY : ∀ i, Convex ℝ (Y.atlas.domain i)} {hZ : ∀ i, Convex ℝ (Z.atlas.domain i)}
  -- the points
  {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {N₀ : ModTwoSlice} {q₁ : ι₁ → Bifold X.atlas}
  {q₂ : ι₂ → Bifold Y.atlas}
  {e : ι₁ ⊕ ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Z.atlas)} {r : ι₁ ⊕ ι₂ → ℝ}
  {e₁ : ι₁ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r₁ : ι₁ → ℝ}
  {e₂ : ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Y.atlas)} {r₂ : ι₂ → ℝ}
  {O : Opens (Bifold Z.atlas)} {O₁ : Opens (Bifold X.atlas)} {O₂ : Opens (Bifold Y.atlas)}
  {C V : Set (Bifold Z.atlas)} {C₁ : Set (Bifold X.atlas)} {C₂ : Set (Bifold Y.atlas)}
  (haf : Official.IsFree a) (hbf : Official.IsFree b) (hdf : Official.IsFree d)
  (hcX : X.IsConical hX N₀ q₁ e₁ r₁ O₁ C₁ 2) (hcY : Y.IsConical hY N₀ q₂ e₂ r₂ O₂ C₂ 2)
  (hcZ : Z.IsConical hZ N₀ (Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)) e r O C 2)
  (hV : IsOpen V) (hqV : ∀ i, Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂) i ∈ V)
  (hVX : (metricFrame X.metric X.isOriented hX).IsIsometry (metricFrame Z.metric Z.isOriented hZ)
    (h.isPart_early.map.trans (.ofSet V hV)))
  (hVY : (metricFrame Y.metric Y.isOriented hY).IsIsometry (metricFrame Z.metric Z.isOriented hZ)
    (h.isPart_late.map.trans (.ofSet V hV)))
  (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
  (hg₁ : X.IsGoodUpTo 0) (hg₂ : Y.IsGoodUpTo 0) (hg : Z.IsGoodUpTo 0) {s₀ : ℝ} (hs₀ : 0 < s₀)
  (h₁ : ∀ s ≤ 1 + s₀, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (h₂ : ∀ s ≤ 1 + s₀, Y.leftEnd.cutoff s = 0 ∧ Y.leftEnd.bump s = 0 ∧
    Y.rightEnd.cutoff s = 0 ∧ Y.rightEnd.bump s = 0)
  (h₃ : ∀ s ≤ 1 + s₀, Z.leftEnd.cutoff s = 0 ∧ Z.leftEnd.bump s = 0 ∧
    Z.rightEnd.cutoff s = 0 ∧ Z.rightEnd.bump s = 0)
  {B : Set M} (hB : IsClosed B) (hbB : AllAvoid b.perturbation Bᶜ)
  (hXB : AllAvoid X.rightEnd.auxiliary Bᶜ) (hYB : AllAvoid Y.leftEnd.auxiliary Bᶜ)
  (hCB : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y, (h.middle s, y) ∈ (C : Set (ℝ × M)) ↔ y ∈ B)
  (hw : ∀ m ∈ (w' ∩ U') \ S', IsCodimTwoAt 3 (U' \ S') w' m)
include ha hb hd haf hbf hdf hcX hcY hcZ hqV hVX hVY hN₀ hg₁ hg₂ hg hs₀ h₁ h₂ h₃ hB hbB hXB hYB hCB
  hw

/-- **A class of marked bundles over a composite** which are isomorphic without the tetrahedral
points: the instantons on them are homotopic to the pairs of instantons which make them up. -/
private theorem exists_homotopy_of_areIsomorphicOver
    {α : MarkedConnection a.atlas U w} {γ : MarkedConnection d.atlas U'' w''}
    {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    {T'' : SliceTerm (markedSlice d.metric d.isOriented hd γ).quaternions}
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT'' : IsTermOf d.metric d.isOriented hd d.perturbation γ.spin γ.isConnection T'')
    (hN : ∀ e, ((Z.slices ha hd α γ e).datum (Z.sliceTerm ha hd T T'' e)).IsRegularModTwo)
    {c₀ : MarkedConnection Z.atlas U₃ w₃} {hα₀ : Z.left.IsAsymptotic c₀ α (Iic (-1))}
    {hγ₀ : Z.right.IsAsymptotic c₀ γ (Ici 2)}
    (m₀ : (Z.bifoldEnds ha hd hα₀ hγ₀).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1)
    {κ : Type} [Fintype κ] {x : κ → MarkedConnection Z.atlas U₃ w₃}
    {hxα : ∀ k, Z.left.IsAsymptotic (x k) α (Iic (-1))}
    {hxγ : ∀ k, Z.right.IsAsymptotic (x k) γ (Ici 2)}
    (m' : ∀ k,
      (Z.bifoldEnds ha hd (hxα k) (hxγ k)).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1)
    (hf : ∀ k, (m' k).frame.IsIdentification m₀.frame (.refl _))
    (hm' : ∀ k, (m' k).ends.AreIsomorphicOver m₀.ends (Z.endGroup ha hd α γ) O)
    (hx : ∀ k l, (x k).SameBundle (x l) → k = l)
    (hI : ∀ {c} {hα : Z.left.IsAsymptotic c α (Iic (-1))} {hγ : Z.right.IsAsymptotic c γ (Ici 2)}
      {n : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1},
      n.frame.IsIdentification m₀.frame (.refl _) → n.ends.AreIsomorphicOver m₀.ends
        (Z.endGroup ha hd α γ) O → ∀ {I}, Z.IsInstanton I → Z.HasIndex I 0 → Z.IsOn c I →
          ∃ k, (x k).SameBundle c)
    (hJ : ∀ {c} {hα : Z.left.IsAsymptotic c α (Iic (-1))} {hγ : Z.right.IsAsymptotic c γ (Ici 2)}
      {n : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1},
      n.frame.IsIdentification m₀.frame (.refl _) → n.ends.AreIsomorphicOver m₀.ends
        (Z.endGroup ha hd α γ) O → ∀ {s t u} (p : X.ModuliSpace s t) (p' : Y.ModuliSpace t u),
          h.JoinOn c p p' → ∃ k, (x k).SameBundle c) :
    ∃ H, ∑ k, Z.chainMapOn (x k) + ∑ k, h.chainMapOn (x k) =
      H ∘ₗ a.differential + d.differential ∘ₗ H := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hC := hcZ.isMarkedRegion
  -- the marked bundle is joined
  obtain ⟨c₁, β, c₂, c, hc₀, hj, hα₁, hβ₁, hβ₂, hγ₂, hα, hγ⟩ :=
    exists_isJoined_isAsymptotic (h := h) hw hα₀ hγ₀
  obtain ⟨T', ⟨hTs', hTB⟩, hT'⟩ := exists_isSmoothTerm b.metric b.isOriented hb b.perturbation
    β.spin β.isConnection
  have hN' := (isRegularModTwo_markedSlice (isSlight_compl_regular b.atlas) hT' hTs').1
  -- the bundles over the orbifolds
  obtain ⟨m₁⟩ : Nonempty ((X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX
    (X.sliceTerm ha hb T T') 1) := BifoldEnds.nonempty_model c₁.isConnection one_pos
  obtain ⟨m₂⟩ : Nonempty ((Y.bifoldEnds hb hd hβ₂ hγ₂).Model Y.isOriented hY
    (Y.sliceTerm hb hd T' T'') 1) := BifoldEnds.nonempty_model c₂.isConnection one_pos
  obtain ⟨m₃, hm₁, hm₂, hm₃⟩ :=
    hj.exists_model m₁ m₂ one_pos le_rfl (hα := hα) (hγ := hγ) (hZ := hZ)
  obtain ⟨(m : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1), hmm,
    hmf⟩ := BifoldEnds.Model.exists_isIdentification
    (D := Z.bifoldEnds ha hd hα₀ hγ₀) (hQ := (Z.bifoldEnds ha hd hα hγ).isPullBack) m₃ m₀
  replace hm₁ := hm₁.of_agreesOn hmm fun _ => trivial
  replace hm₂ := hm₂.of_agreesOn hmm fun _ => trivial
  replace hm₃ : IsPiece.IsProduct (N' := markedSlice b.metric b.isOriented hb β) h.isPiece_middle
    m := ⟨(hm₃.agreesAlong.trans hmm.agreesAlong).of_eqOn (fun _ h => ⟨h, trivial⟩) fun _ _ => rfl,
      fun hσ hq => (hmm.readSection_eq hσ trivial).trans (hm₃.readSection_map hσ hq)⟩
  obtain ⟨W₁, hW₁⟩ := m₁.ends.exists_isReindexed (Equiv.sumComm _ _)
    (N' := Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice a.metric a.isOriented ha α).datum T)
    (ε' := Sum.elim (fun _ => 1) fun _ => -1) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl)
  obtain ⟨W₂, hW₂⟩ := m₂.ends.exists_isReindexed (.refl _)
    (N' := Sum.elim (fun _ : Fin 1 => (markedSlice b.metric b.isOriented hb β).datum T')
      fun _ : Fin 1 => (markedSlice d.metric d.isOriented hd γ).datum T'')
    (ε' := Sum.elim (fun _ => -1) fun _ => 1) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hJ' := Composite.isJoin hm₁ hm₂ hm₃ hW₁ hW₂
  have hm₀ := ((sameBundle_iff_areIsomorphic hC haf hdf m m₀ hmf).1 hc₀.symm).areIsomorphicOver O
  have hmC₁ (x) (hx : 0 < m₁.ends.time x) : x ∈ C₁ :=
    hcX.isMarkedRegion.mem_of_time_pos zero_le_one m₁ hx
  have hmC₂ (x) (hx : 0 < m₂.ends.time x) : x ∈ C₂ :=
    hcY.isMarkedRegion.mem_of_time_pos zero_le_one m₂ hx
  have hmC (x) (hx : 0 < m.ends.time x) : x ∈ C := hC.mem_of_time_pos zero_le_one m hx
  have hWC₁ (x) (hx : 0 < W₁.time x) : x ∈ C₁ := hmC₁ x (hW₁.time_eq ▸ hx)
  have hWC₂ (x) (hx : 0 < W₂.time x) : x ∈ C₂ := hmC₂ x (hW₂.time_eq ▸ hx)
  -- a neighbourhood of the points
  have he (x : Bifold X.atlas) : x ∈ h.isPart_early.map.source := trivial
  have hl (x : Bifold Y.atlas) : x ∈ h.isPart_late.map.source := trivial
  let V' := V ∩ Cᶜ ∩ (h.isPart_early.map '' C₁ᶜ ∪ h.isPart_late.map '' C₂ᶜ)
  have hV' : IsOpen V' := (hV.inter hC.isClosed.isOpen_compl).inter
    ((h.isPart_early.map.isOpen_image_of_subset_source
      hcX.isMarkedRegion.isClosed.isOpen_compl fun x _ => he x).union
        (h.isPart_late.map.isOpen_image_of_subset_source
          hcY.isMarkedRegion.isClosed.isOpen_compl fun x _ => hl x))
  have hqV' (i) : Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂) i ∈ V' :=
    ⟨⟨hqV i, hcZ.notMem i⟩, i.rec (fun i => .inl ⟨_, hcX.notMem i, rfl⟩) fun i =>
      .inr ⟨_, hcY.notMem i, rfl⟩⟩
  have hV₁ (x) (hx : h.isPart_early.map x ∈ V') : x ∉ C₁ := by
    obtain ⟨-, ⟨x', hx', e⟩ | ⟨x', -, e⟩⟩ := hx
    · exact h.isPart_early.map.injOn (he x') (he x) e ▸ hx'
    · exact (disjoint_left.1 hJ'.disjoint (h.isPart_early.map.map_source (he x))
        (e ▸ h.isPart_late.map.map_source (hl x'))).elim
  have hV₂ (x) (hx : h.isPart_late.map x ∈ V') : x ∉ C₂ := by
    obtain ⟨-, ⟨x', -, e⟩ | ⟨x', hx', e⟩⟩ := hx
    · exact (disjoint_left.1 hJ'.disjoint (h.isPart_early.map.map_source (he x'))
        (e ▸ h.isPart_late.map.map_source (hl x))).elim
    · exact h.isPart_late.map.injOn (hl x') (hl x) e ▸ hx'
  have hTX : m₁.frame.IsIsometry m.frame (h.isPart_early.map.trans (.ofSet V' hV')) :=
    .of_forall fun x hx => ⟨((OpenPartialHomeomorph.refl _).trans (h.isPart_early.map.trans
      (.ofSet V hV))).trans (OpenPartialHomeomorph.refl _).symm,
        ⟨⟨trivial, hx.1, hx.2.1.1⟩, trivial⟩, .rfl,
          (m₁.isIsometry.trans hVX).trans (MetricFrame.IsIsometry.symm m.isIsometry)⟩
  have hTY : m₂.frame.IsIsometry m.frame (h.isPart_late.map.trans (.ofSet V' hV')) :=
    .of_forall fun x hx => ⟨((OpenPartialHomeomorph.refl _).trans (h.isPart_late.map.trans
      (.ofSet V hV))).trans (OpenPartialHomeomorph.refl _).symm,
        ⟨⟨trivial, hx.1, hx.2.1.1⟩, trivial⟩, .rfl,
          (m₂.isIsometry.trans hVY).trans (MetricFrame.IsIsometry.symm m.isIsometry)⟩
  obtain ⟨K, K₁, K₂, j, j₁, j₂, T₀, T₁', T₂', F₀, F₁', F₂', W₀, V₁, V₂, hj₀, hj₁, hj₂, hKV, hK₁V,
    hK₂V, ⟨p⟩, ⟨p₁⟩, ⟨p₂⟩, hV₁j, hV₂j, i₁, i₂, c', hi₁, hi₂, hc', hJ'⟩ :=
    hJ'.exists_puncture_of_isIsometry (W := m.ends) (N₀ := fun _ => N₀.datum) hcX.injective
      hcY.injective (hcZ.isConeAt m.isConnection m.isIsometry m.isBundleMap) hcZ.mem_iff hcX.mem_iff
        hcY.mem_iff hV' hqV' hTX hTY (fun x hx => not_lt.1 fun h => hx.1.2 (hmC x h))
          (fun x hx => not_lt.1 fun h => hV₁ x hx (hWC₁ x h))
            fun x hx => not_lt.1 fun h => hV₂ x hx (hWC₂ x h)
  have hCK : Disjoint C K := disjoint_left.2 fun x hx hxK => (hKV hxK).1.2 hx
  have hCK₁ : Disjoint C₁ K₁ := disjoint_left.2 fun x hx hxK => hV₁ x (hK₁V hxK) hx
  have hCK₂ : Disjoint C₂ K₂ := disjoint_left.2 fun x hx hxK => hV₂ x (hK₂V hxK) hx
  have hK₁ : Disjoint C₁ (h.isPart_early.map ⁻¹' K) :=
    disjoint_left.2 fun x hx hxK => hV₁ x (hKV hxK) hx
  have hK₂ : Disjoint C₂ (h.isPart_late.map ⁻¹' K) :=
    disjoint_left.2 fun x hx hxK => hV₂ x (hKV hxK) hx
  have hK (y) : h.isPiece_middle.map (0, y) ∉ K := fun hy => by
    obtain ⟨-, ⟨x, -, e⟩ | ⟨x, -, e⟩⟩ := hKV hy
    · exact lt_irrefl (h.middle 0) (h.range_early.subset ⟨x.1, congrArg Prod.fst e⟩)
    · exact lt_irrefl (h.middle 0) (h.range_late.subset ⟨x.1, congrArg Prod.fst e⟩)
  refine exists_homotopy_of_puncture haf hbf hdf hcX hcY hcZ hj hm₃ hW₁ hW₂ p p₁ p₂ hj₀ hj₁ hj₂ hCK
    hCK₁ hCK₂ hK hmC₁ hWC₁ hmC₂ hWC₂ hN₀ hg₁ hg₂ hg hs₀ h₁ h₂ h₃ hB hXB hYB hCB hT hT' hT'' hN hN'
    (compl_compl B ▸ hTB _ hbB) hmC hi₁ hi₂ hc' hV₁j hV₂j hJ' hm₁ hm₂ hK₁ hK₂ m'
    (fun k => by simpa using (hf k).trans hmf.symm) (fun k => (hm' k).trans hm₀.symm) hx
    (fun {c hα hγ n} h1 h2 => hI (n := n) (by simpa using h1.trans hmf) (h2.trans hm₀))
    fun {c hα hγ n} h1 h2 => hJ (n := n) (by simpa using h1.trans hmf) (h2.trans hm₀)

/-- The composite law for the marked bundles with given limits. -/
private theorem exists_homotopy_sum {α : MarkedConnection a.atlas U w}
    {γ : MarkedConnection d.atlas U'' w''} {κ : Type} [Fintype κ]
    {c : κ → MarkedConnection Z.atlas U₃ w₃}
    (hc : ∀ i, Z.left.IsAsymptotic (c i) α (Iic (-1)) ∧ Z.right.IsAsymptotic (c i) γ (Ici 2))
    (hc' : ∀ i k, (c i).SameBundle (c k) → i = k)
    (hI : ∀ {e}, Z.left.IsAsymptotic e α (Iic (-1)) → Z.right.IsAsymptotic e γ (Ici 2) →
      ∀ {I}, Z.IsInstanton I → Z.HasIndex I 0 → Z.IsOn e I → ∃ i, (c i).SameBundle e)
    (hJ : ∀ {e}, Z.left.IsAsymptotic e α (Iic (-1)) → Z.right.IsAsymptotic e γ (Ici 2) →
      ∀ {s t u} (p : X.ModuliSpace s t) (p' : Y.ModuliSpace t u), h.JoinOn e p p' →
        ∃ i, (c i).SameBundle e) :
    ∃ H, ∑ i, Z.chainMapOn (c i) + ∑ i, h.chainMapOn (c i) =
      H ∘ₗ a.differential + d.differential ∘ₗ H := by
  classical
  obtain hκ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty κ
  · exact ⟨0, by simp⟩
  obtain ⟨T, T'', hT, hT'', hN, -⟩ := Z.exists_isTermOf ha hd α γ
  have hC := hcZ.isMarkedRegion
  -- models with the same frames
  obtain ⟨m₀⟩ := (Z.bifoldEnds ha hd (hc i₀).1 (hc i₀).2).nonempty_model (ho := Z.isOriented)
    (hA := hZ) (S := Z.sliceTerm ha hd T T'') (c i₀).isConnection one_pos
  have hm {e} (hα : Z.left.IsAsymptotic e α (Iic (-1))) (hγ : Z.right.IsAsymptotic e γ (Ici 2)) :
      ∃ m : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1,
        m.frame.IsIdentification m₀.frame (.refl _) := by
    obtain ⟨m'⟩ := (Z.bifoldEnds ha hd hα hγ).nonempty_model (ho := Z.isOriented) (hA := hZ)
      (S := Z.sliceTerm ha hd T T'') e.isConnection one_pos
    obtain ⟨m, -, hm⟩ := BifoldEnds.Model.exists_isIdentification
      (D := Z.bifoldEnds ha hd (hc i₀).1 (hc i₀).2)
      (hQ := (Z.bifoldEnds ha hd hα hγ).isPullBack) m' m₀
    exact ⟨m, hm⟩
  choose m hm using fun i => hm (hc i).1 (hc i).2
  -- the classes
  let R : Setoid κ := ⟨fun i k => (m i).ends.AreIsomorphicOver (m k).ends (Z.endGroup ha hd α γ) O,
    fun _ => QuaternionBundle.Ends.areIsomorphic_refl.areIsomorphicOver O, .symm, .trans⟩
  rw [Finset.sum_partition R, Finset.sum_partition R, ← Finset.sum_add_distrib]
  refine exists_sum_eq_homotopy fun x hx => ?_
  obtain ⟨l, rfl⟩ := Quotient.exists_rep x
  rw [Finset.sum_subtype (p := fun i => R i l) _ fun i => by simp [Quotient.eq],
    Finset.sum_subtype (p := fun i => R i l) _ fun i => by simp [Quotient.eq]]
  have key {e} {hα : Z.left.IsAsymptotic e α (Iic (-1))} {hγ : Z.right.IsAsymptotic e γ (Ici 2)}
      {n : (Z.bifoldEnds ha hd hα hγ).Model Z.isOriented hZ (Z.sliceTerm ha hd T T'') 1}
      (h1 : n.frame.IsIdentification (m l).frame (.refl _))
      (h2 : n.ends.AreIsomorphicOver (m l).ends (Z.endGroup ha hd α γ) O)
      (h3 : ∃ i, (c i).SameBundle e) : ∃ i : {i // R i l}, (c i).SameBundle e := by
    obtain ⟨i, hi⟩ := h3
    have h4 := (sameBundle_iff_areIsomorphic hC haf hdf (m i) n
      (by simpa using ((hm i).trans (hm l).symm).trans h1.symm)).1 hi
    exact ⟨⟨i, (h4.areIsomorphicOver O).trans h2⟩, hi⟩
  exact exists_homotopy_of_areIsomorphicOver ha hb hd haf hbf hdf hcX hcY hcZ hV hqV hVX hVY hN₀ hg₁
    hg₂ hg hs₀ h₁ h₂ h₃ hB hbB hXB hYB hCB hw hT hT'' hN (m l) (fun i : {i // R i l} => m i)
    (fun i => by simpa using (hm i).trans (hm l).symm) (fun i => i.2)
    (fun i k hik => Subtype.ext (hc' _ _ hik))
    (fun {e hα hγ n} h1 h2 I h3 h4 h5 => key h1 h2 (hI hα hγ h3 h4 h5))
    fun {e hα hγ n} h1 h2 s t u p p' hp => key h1 h2 (hJ hα hγ p p' hp)

/-- **The composite law** for good data on a composite of two cobordisms of foams with tetrahedral
points. -/
theorem exists_homotopy_chainMap [Finite a.CriticalClass] [Finite b.CriticalClass]
    [Finite d.CriticalClass] (hfX : ∀ x y, Finite (X.ModuliSpace x y))
    (hfY : ∀ x y, Finite (Y.ModuliSpace x y)) :
    ∃ H, Z.chainMap + Y.chainMap ∘ₗ X.chainMap = H ∘ₗ a.differential + d.differential ∘ₗ H := by
  have hC := hcZ.isMarkedRegion
  obtain ⟨A, hA⟩ := a.exists_finset_sameBundle
  obtain ⟨D, hD⟩ := d.exists_finset_sameBundle
  choose s hs hs' hI using hcZ.exists_finset ha hd haf hdf hg
  choose t ht ht' hst hJ using fun α γ => h.exists_finset_joinOn hbf hC hfX hfY (hs α γ)
  have hc (α γ) (c : t α γ) := ht α γ c c.2
  have hc' (α γ) (c d : t α γ) (h : c.1.SameBundle d) : c = d :=
    Subtype.ext (ht' α γ c c.2 d d.2 h)
  have hI (α γ) {e} (h1 : Z.left.IsAsymptotic e α (Iic (-1)))
      (h2 : Z.right.IsAsymptotic e γ (Ici 2)) {I} (h3 : Z.IsInstanton I) (h4 : Z.HasIndex I 0)
      (h5 : Z.IsOn e I) : ∃ c : t α γ, c.1.SameBundle e :=
    have ⟨c, hc, h6⟩ := hI α γ h1 h2 h3 h4 h5
    have ⟨c', hc', h7⟩ := hst α γ c hc
    ⟨⟨c', hc'⟩, h7.trans h6⟩
  have hJ (α γ) {e} (h1 : Z.left.IsAsymptotic e α (Iic (-1)))
      (h2 : Z.right.IsAsymptotic e γ (Ici 2)) {x y z} (p : X.ModuliSpace x y)
      (p' : Y.ModuliSpace y z) (h3 : h.JoinOn e p p') : ∃ c : t α γ, c.1.SameBundle e :=
    have ⟨c, hc, h4⟩ := hJ α γ h1 h2 p p' h3
    ⟨⟨c, hc⟩, h4⟩
  rw [(chainMap_eq_sum_sum ha hd hZ hA hD (fun α γ => hc α γ) (fun α γ => hc' α γ)
    (fun α γ => hI α γ) fun α γ c => hcZ.finite_onBundle haf hdf hg ha hd (hc α γ c).1
      (hc α γ c).2).2, h.chainMap_comp_eq_sum_sum hbf hC hfX hfY ha hd hZ hA hD
        (fun α γ => hc α γ) (fun α γ => hc' α γ) fun α γ => hJ α γ, ← Finset.sum_add_distrib]
  refine exists_sum_eq_homotopy fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  exact exists_sum_eq_homotopy fun γ _ => exists_homotopy_sum ha hb hd haf hbf hdf hcX hcY hcZ hV
    hqV hVX hVY hN₀ hg₁ hg₂ hg hs₀ h₁ h₂ h₃ hB hbB hXB hYB hCB hw (hc α γ) (hc' α γ) (hI α γ)
      (hJ α γ)

end FurtherProofs.FoamMaps.Composite
