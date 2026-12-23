/-
The map of a cobordism of foams with good data is a chain map.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Vertices
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Webs.ChainMapOn
import Canon.Lemmas.FurtherProofs.Webs.EndTerms
import Canon.Lemmas.FurtherProofs.Webs.FiniteBundles
import Canon.Lemmas.FurtherProofs.Webs.RegularDatum
import Canon.Lemmas.FurtherProofs.Webs.SumOfParts

/-!
# The chain law for cobordisms of foams

The map of chains of a cobordism of foams is the sum over finitely many marked bundles.  Each part
commutes with the differentials.

## Main results

* `InstantonWeb.CylinderCobordism.chainMapOn_comp_differential_of_isGoodUpTo`: the chain law on
  **one marked bundle**.
* `InstantonWeb.CylinderCobordism.chainMap_comp_differential`: **the chain law**.
-/

open scoped Manifold ContDiff Quaternion
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}

/-- **One marked bundle of each kind** is enough. -/
theorem exists_subset_existsUnique {s : Finset (MarkedConnection X.atlas U₄ w₄)}
    {p : X.Triple → Prop} (hs : ∀ T, p T → ∃ c ∈ s, X.IsOn c T) :
    ∃ t ⊆ s, ∀ T, p T → ∃! c, c ∈ t ∧ X.IsOn c T := by
  classical
  obtain ⟨t, hts, ht⟩ := exists_minimal_le_of_wellFoundedLT
    (fun t : Finset (MarkedConnection X.atlas U₄ w₄) => ∀ T, p T → ∃ c ∈ t, X.IsOn c T) s hs
  refine ⟨t, hts, fun T hT => ?_⟩
  obtain ⟨c, hc, hcT⟩ := ht.prop T hT
  refine ⟨c, ⟨hc, hcT⟩, fun d ⟨hd, hdT⟩ => by_contra fun hcd => ?_⟩
  refine ht.not_prop_of_lt (Finset.erase_ssubset hd) fun T' hT' => ?_
  obtain ⟨e, he, heT⟩ := ht.prop T' hT'
  by_cases hed : e = d
  · exact ⟨c, Finset.mem_erase.2 ⟨Ne.symm hcd, hc⟩, MarkedConnection.SameBundle.trans hcT
      (MarkedConnection.SameBundle.trans (MarkedConnection.SameBundle.symm hdT) (hed ▸ heT))⟩
  · exact ⟨e, Finset.mem_erase.2 ⟨hed, he⟩, heT⟩

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  (haf : Official.IsFree a) (hbf : Official.IsFree b)
  (hX : ∀ i, Convex ℝ (X.atlas.domain i)) {C : Set (Bifold X.atlas)} (hC : X.IsMarkedRegion C)
  (hM : HasIndexStep 2 𝓘(ℝ, Coord 4) (Bifold X.atlas))
  (hI : ∀ x : Bifold X.atlas, ¬IsClopenOnStrata 𝓘(ℝ, Coord 4) {x}) (hg : X.IsGoodUpTo 1)
include ha hb haf hbf hX hC hM hI hg

attribute [local instance] borel in
/-- **The chain law** for the instantons on one marked bundle. -/
theorem chainMapOn_comp_differential_of_isGoodUpTo {c : MarkedConnection X.atlas U₄ w₄}
    {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
    (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2)) :
    (∀ x y, Finite {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1}) ∧
      X.chainMapOn c ∘ₗ a.differential = b.differential ∘ₗ X.chainMapOn c := by
  have : BorelSpace M := ⟨rfl⟩
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨T, T', hT, hT', h2, δ, hδ, h0⟩ := X.exists_isTermOf ha hb α β
  obtain ⟨m⟩ : Nonempty ((X.bifoldEnds ha hb hα hβ).Model X.isOriented hX
    (X.sliceTerm ha hb T T') δ) := BifoldEnds.nonempty_model c.isConnection hδ
  obtain ⟨Q, hQ1, hQt, -, -, hQ⟩ := X.exists_isRegularDatum haf hbf
    (fun T hT d hd => hg T hT d (hd.trans zero_le_one)) hα hβ hT hT' h2 hδ hδ h0 m hC
  refine X.chainMapOn_comp_differential hα hβ hC.exists_motion hT hT' h2 hδ
    (fun s hs => h0 s (hs.trans (le_add_of_nonneg_left hδ.le))) m hQ1 hQ.isCylindrical hQt haf hbf
      hg ?_
  have h3 : ∀ e, ConnectedSpace (X.slices ha hb α β e).Slice
    | .inl _ => inferInstanceAs (ConnectedSpace M)
    | .inr _ => inferInstanceAs (ConnectedSpace M)
  have h4 : ConnectedSpace (Bifold X.atlas) := inferInstanceAs (ConnectedSpace (ℝ × M))
  have h5 : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  refine (hQ.isRegularBelow.hasDimensionsBelow (by norm_num)).hasRegluedDimensions.hasInnerLimits hM
    hQ.isCylindrical (fun e => (h2 e).slice.isRegular) (isSharp X.atlas) (fun V hV hV' => ?_)
      (fun x hx => hC.hasOuterExtension hδ.le m hx) hI fun x _ => hasSignChart X.atlas x
  obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
  rw [hV.eq_univ hV']
  have h6 : 1 + δ < 1 * (2 + δ) := by linarith
  exact ⟨_, mem_univ _, (m.time_collar_pos_iff hδ.le (.inr 0) (p := (2 + δ, x))
    ((le_add_of_nonneg_right hδ.le).trans_lt h6)).2 h6⟩

/-- **The chain law** for good data on a cobordism of foams. -/
theorem chainMap_comp_differential [Finite a.CriticalClass] [Finite b.CriticalClass] :
    (∀ x y, Finite (X.ModuliSpace x y)) ∧
      X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap := by
  obtain ⟨s, hs, hsI⟩ := exists_finset ha hb hX hC hM hI
    fun T hT d hd => hg T hT d (hd.trans zero_le_one)
  obtain ⟨t, hts, ht⟩ := X.exists_subset_existsUnique (p := fun T => X.IsInstanton T ∧
    X.HasIndex T 0) fun T hT => hsI T hT.1 hT.2
  have key : ∀ c ∈ t,
      (∀ x y, Finite {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn c I.1}) ∧
        X.chainMapOn c ∘ₗ a.differential = b.differential ∘ₗ X.chainMapOn c := fun c hc => by
    obtain ⟨α, β, -, -, hα, hβ⟩ := hs c (hts hc)
    exact chainMapOn_comp_differential_of_isGoodUpTo ha hb haf hbf hX hC hM hI hg hα hβ
  refine ⟨fun x y => X.finite_moduliSpace (s := t) (fun T hT h0 => (ht T ⟨hT, h0⟩).exists.imp
    fun _ => id) fun c hc => (key c hc).1 x y, ?_⟩
  rw [X.chainMap_eq_sum (fun T hT h0 => ht T ⟨hT, h0⟩) fun c hc => (key c hc).1]
  exact LinearMap.sum_comp_eq_comp_sum fun c hc => (key c hc).2

end InstantonWeb.CylinderCobordism
