/-
The map of a cobordism of foams with tetrahedral points is a chain map.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RelatedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.FiniteSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.TotalNumbers
import Canon.Lemmas.FurtherProofs.Webs.ClassTotals
import Canon.Lemmas.FurtherProofs.Webs.ConicalBundles
import Canon.Lemmas.FurtherProofs.Webs.ConicalPoints
import Canon.Lemmas.FurtherProofs.Webs.EndTerms
import Canon.Lemmas.FurtherProofs.Webs.RegularDatum
import Canon.Lemmas.FurtherProofs.Webs.SumOverLimits

/-!
# The chain law for cobordisms of foams with tetrahedral points

The marked bundles with given limits which carry instantons of index zero are finite in number.
They fall into classes of bundles which are the same near the marked region.  The sum of the maps of
chains over a class commutes with the differentials: it counts the solutions on all bundles over the
orbifold which are the same near this region.

## Main results

* `InstantonWeb.CylinderCobordism.IsConical.finite_onBundle`: finitely many instantons on each
  marked bundle.
* `InstantonWeb.CylinderCobordism.IsConical.chainMap_comp_differential`: **the chain law**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

open OrbifoldSpace

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)} {ι : Type}
  [Finite ι] {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {N₀ : ModTwoSlice} {q : ι → Bifold X.atlas}
  {e : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r : ι → ℝ}
  {O : Opens (Bifold X.atlas)} {C : Set (Bifold X.atlas)} {ha : ∀ i, Convex ℝ (a.atlas.domain i)}
  {hb : ∀ i, Convex ℝ (b.atlas.domain i)} {α : MarkedConnection a.atlas U w}
  {β : MarkedConnection b.atlas U' w'}

local instance : BorelSpace M := ⟨rfl⟩

section Class

variable {c : MarkedConnection X.atlas U₄ w₄} {hα : X.left.IsAsymptotic c α (Iic (-1))}
  {hβ : X.right.IsAsymptotic c β (Ici 2)}
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
  (h : X.IsConical hX N₀ q e r O C 2)
  (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ) (haf : Official.IsFree a)
  (hbf : Official.IsFree b) (hg : X.IsGoodUpTo 1)
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hN : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo)
  (hδ : 0 < δ) (h0 : ∀ s ≤ δ + δ, X.leftEnd.cutoff s = 0 ∧
    X.leftEnd.bump s = 0 ∧ X.rightEnd.cutoff s = 0 ∧
      X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {κ : Type} [Fintype κ] {d : κ → MarkedConnection X.atlas U₄ w₄}
  {hdα : ∀ i, X.left.IsAsymptotic (d i) α (Iic (-1))}
  {hdβ : ∀ i, X.right.IsAsymptotic (d i) β (Ici 2)}
  (m' : ∀ i, (X.bifoldEnds ha hb (hdα i) (hdβ i)).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
include h hN₀ haf hbf hg hT hT' hN hδ h0

/-- The chain law for a class of related marked bundles. -/
private theorem sum_comp_differential_of_areRelated
    (hm : ∀ i, (m' i).ends.AreRelated m.ends (X.endGroup ha hb α β) C)
    (hd : ∀ i j, (d i).SameBundle (d j) → i = j)
    (hI : ∀ {c₁} (hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1)))
      (hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2))
      (m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ),
        m₁.ends.AreRelated m.ends (X.endGroup ha hb α β) C →
          ∀ {I}, X.IsInstanton I → X.HasIndex I 0 → X.IsOn c₁ I → ∃ i, (d i).SameBundle c₁) :
    (∑ i, X.chainMapOn (d i)) ∘ₗ a.differential = b.differential ∘ₗ ∑ i, X.chainMapOn (d i) := by
  have := Fintype.ofFinite ι
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  have hg0 : X.IsGoodUpTo 0 := fun I hI k hk => hg I hI k (hk.trans zero_le_one)
  have hC := h.isMarkedRegion
  have hc := h.isConical_bundle haf hbf hT hT' hN hδ.le m
  choose hW T₁ F₁ hF hm using hm
  obtain ⟨Q, hQ1, hQt, -, -, hQ⟩ :=
    X.exists_isRegularDatum haf hbf hg0 hα hβ hT hT' hN hδ hδ h0 m hC
  have hQb : Q.IsRegularBelow m.ends C univ 1 := X.isRegularBelow ha hb hX hg hα hβ hT hT'
    (hN (.inl 0)).isRegular (hN (.inr 0)).isRegular hδ (fun s hs => h0 s (hs.trans
      (le_add_of_nonneg_left hδ.le))) m hQ1 hQt hC.isClosed (fun _ => hC.mem_of_lt) hC.subset
        hQ.isRegularBelow.isWithin
  have h1 := areAllBundles hC haf hbf hT hT' hN hδ (fun s hs => h0 s (hs.trans
    (le_add_of_nonneg_left hδ.le))) m hQ1 hQt hQb.isWithin hc.mem m' hm hd hI
  have h2 := hasEntries_totalNumber hC haf hbf hT hT' hN hδ (fun s hs => h0 s (hs.trans
    (le_add_of_nonneg_left hδ.le))) m hQ1 hQ.isCylindrical hQt hQb.isWithin hc.mem m' hm hg0
  have h3 := hc.orbitBoundary_totalNumber one_lt_two (Sum.rec (fun _ =>
    isSlight_compl_regular a.atlas) fun _ => isSlight_compl_regular b.atlas) hN₀ (hF := hF)
      (fun i => ?_) hQ.isCylindrical
    (X.isSlicewise_of_isTermOf haf hbf hδ.le hQt) (fun i => ?_) hQb.isWithin hQb h1
  · have h4 := X.eq_of_hasEntries_orbitBoundary haf hbf hT hT' hN (L' := 0) h2
      ⟨fun x y => (h3 _).symm, fun _ => rfl, fun _ _ _ => rfl⟩
    exact (eq_neg_of_add_eq_zero_left h4.symm).trans (ZModModule.neg_eq_self _)
  · obtain ⟨c₁, hα₁, hβ₁, m₁, h4⟩ := X.exists_model_eq ha hb hX hα hβ m hδ.le
      (fun _ => hC.mem_of_lt) hC.subset hc.mem (hF i)
    have h5 := h.isConeAt m₁.isConnection m₁.isIsometry m₁.isBundleMap
    generalize T₁ i = T₁, F₁ i = F₁, hF i = hF at h4 ⊢
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h4
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h4)
    exact h5
  · exact .of_forall fun x => by rw [hQ1]; rfl

end Class

variable (h : X.IsConical hX N₀ q e r O C 2) (haf : Official.IsFree a) (hbf : Official.IsFree b)
include h haf hbf

/-- **Finitely many instantons of index zero** on each marked bundle with limits. -/
theorem IsConical.finite_onBundle (hg : X.IsGoodUpTo 0) (ha : ∀ i, Convex ℝ (a.atlas.domain i))
    (hb : ∀ i, Convex ℝ (b.atlas.domain i)) {c : MarkedConnection X.atlas U₄ w₄}
    (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2))
    (x : a.CriticalClass) (y : b.CriticalClass) :
    Finite {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1} := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  obtain ⟨T, T', hT, hT', hN, δ, hδ, h0⟩ := X.exists_isTermOf ha hb α β
  obtain ⟨m⟩ := (X.bifoldEnds ha hb hα hβ).nonempty_model (ho := X.isOriented) (hA := hX)
    (S := X.sliceTerm ha hb T T') c.isConnection hδ
  obtain ⟨Q, hQ1, hQt, -, -, hQ⟩ :=
    X.exists_isRegularDatum haf hbf hg hα hβ hT hT' hN hδ hδ h0 m h.isMarkedRegion
  exact X.finite_onBundle _ _ h.isMarkedRegion.exists_motion hT hT' hN hδ
    (fun s hs => h0 s (hs.trans (le_add_of_nonneg_left hδ.le))) _ hQ1 hQt haf hbf
      ((h.isConical_bundle haf hbf hT hT' hN hδ.le m).finite_quotient two_pos hQ.isCylindrical
        (fun i => .of_forall fun x => by rw [hQ1]; rfl) hQ.isRegularBelow) x y

variable (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
  (hg : X.IsGoodUpTo 1)
include hN₀ hg

/-- The chain law for the marked bundles with given limits. -/
private theorem sum_comp_differential (ha : ∀ i, Convex ℝ (a.atlas.domain i))
    (hb : ∀ i, Convex ℝ (b.atlas.domain i)) {κ : Type} [Fintype κ]
    {c : κ → MarkedConnection X.atlas U₄ w₄}
    (hc : ∀ i, X.left.IsAsymptotic (c i) α (Iic (-1)) ∧ X.right.IsAsymptotic (c i) β (Ici 2))
    (hc' : ∀ i k, (c i).SameBundle (c k) → i = k)
    (hI : ∀ {d}, X.left.IsAsymptotic d α (Iic (-1)) → X.right.IsAsymptotic d β (Ici 2) →
      ∀ {I}, X.IsInstanton I → X.HasIndex I 0 → X.IsOn d I → ∃ i, (c i).SameBundle d) :
    (∑ i, X.chainMapOn (c i)) ∘ₗ a.differential = b.differential ∘ₗ ∑ i, X.chainMapOn (c i) := by
  classical
  obtain hκ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty κ
  · simp
  obtain ⟨T, T', hT, hT', hN, δ, hδ, h0⟩ := X.exists_isTermOf ha hb α β
  have hC := h.isMarkedRegion
  -- models with the same frames
  obtain ⟨m₀, hm₀⟩ := (X.bifoldEnds ha hb (hc i₀).1 (hc i₀).2).exists_model_isRelative
    X.isOriented hX (X.sliceTerm ha hb T T') hδ (c i₀).isConnection
  have hm (i) : ∃ m : (X.bifoldEnds ha hb (hc i).1 (hc i).2).Model X.isOriented hX
      (X.sliceTerm ha hb T T') δ, m.bundle.IsRelative m₀.bundle {x | 0 ≤ m₀.ends.time x} :=
    have ⟨m, h, _⟩ := hm₀ _ (X.bifoldEnds ha hb (hc i).1 (hc i).2).isPullBack _ (c i).isConnection
    ⟨m, h⟩
  choose m hF using hm
  have hW (i) (x) (hx : 0 < (m i).ends.time x) : x ∈ C := hC.mem_of_time_pos hδ.le (m i) hx
  -- the classes
  let R : Setoid κ := ⟨fun i k => (m i).ends.AreRelated (m k).ends (X.endGroup ha hb α β) C,
    fun i => QuaternionBundle.Ends.areRelated_refl (hW i),
    fun {i _} h => h.symm hC.isClosed (hW i), fun h h' => h.trans h' hC.isClosed⟩
  rw [Finset.sum_partition R]
  refine LinearMap.sum_comp_eq_comp_sum fun x hx => ?_
  obtain ⟨l, rfl⟩ := Quotient.exists_rep x
  rw [Finset.sum_subtype (p := fun i => R i l) _ fun i => by simp [Quotient.eq]]
  refine sum_comp_differential_of_areRelated h hN₀ haf hbf hg hT hT' hN hδ h0 (m l)
    (fun i : {i // R i l} => m i) (fun i => i.2) (fun i k hik => Subtype.ext (hc' _ _ hik))
      fun {d} hα hβ m₁ h1 I h2 h3 h4 => ?_
  obtain ⟨i, h5⟩ := hI hα hβ h2 h3 h4
  obtain ⟨hWl, T₁, F₁, h6, h7⟩ := h1
  have h8 := (sameBundle_iff_areIsomorphic hC haf hbf (m i) m₁ ?_).1 h5
  · exact ⟨⟨i, hWl, T₁, F₁, h6, h7.trans h8.symm⟩, h5⟩
  · obtain ⟨U, b, hU, -⟩ := h7
    simpa using (((hF i).isIdentification_frame.trans (hF l).isIdentification_frame.symm).trans
      h6.isIdentification_frame.symm).trans (hU.isIdentification_frame fun _ _ => rfl)

/-- **The chain law** for good data on a cobordism of foams with tetrahedral points. -/
theorem IsConical.chainMap_comp_differential [Finite a.CriticalClass] [Finite b.CriticalClass]
    (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i)) :
    (∀ x y, Finite (X.ModuliSpace x y)) ∧
      X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap := by
  have hg0 : X.IsGoodUpTo 0 := fun I hI k hk => hg I hI k (hk.trans zero_le_one)
  obtain ⟨A, hA⟩ := a.exists_finset_sameBundle
  obtain ⟨B, hB⟩ := b.exists_finset_sameBundle
  choose s hs hs' hI using h.exists_finset ha hb haf hbf hg0
  have hc (α β) (c : s α β) := hs α β c c.2
  have hc' (α β) (c d : s α β) (h : c.1.SameBundle d) : c = d :=
    Subtype.ext (hs' α β c c.2 d d.2 h)
  have hI (α β) {d} (h1 : X.left.IsAsymptotic d α (Iic (-1)))
      (h2 : X.right.IsAsymptotic d β (Ici 2)) {I} (h3 : X.IsInstanton I) (h4 : X.HasIndex I 0)
      (h5 : X.IsOn d I) : ∃ c : s α β, c.1.SameBundle d :=
    have ⟨c, hc, h6⟩ := hI α β h1 h2 h3 h4 h5
    ⟨⟨c, hc⟩, h6⟩
  obtain ⟨hf, h1⟩ := chainMap_eq_sum_sum ha hb hX hA hB (fun α β => hc α β) (fun α β => hc' α β)
    (fun α β => hI α β) fun α β c => h.finite_onBundle haf hbf hg0 ha hb (hc α β c).1 (hc α β c).2
  refine ⟨hf, ?_⟩
  rw [h1]
  exact LinearMap.sum_comp_eq_comp_sum fun α _ => LinearMap.sum_comp_eq_comp_sum fun β _ =>
    sum_comp_differential h haf hbf hN₀ hg ha hb (hc α β) (hc' α β) (hI α β)

end InstantonWeb.CylinderCobordism
