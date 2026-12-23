/-
The map of a cobordism of foams as a sum over marked bundles with given limits.
-/
import Canon.Lemmas.FurtherProofs.Webs.GoodCobordism
import Canon.Lemmas.FurtherProofs.Webs.MarkedBundles
import Canon.Lemmas.FurtherProofs.Webs.StaticInstantons
import Canon.Lemmas.FurtherProofs.Webs.SumOfParts

/-!
# The map of chains as a sum over marked bundles with given limits

* `InstantonWeb.CylinderCobordism.existsUnique_isOn`: each connection with limits lives on exactly
  one marked bundle of a list with one bundle of each kind for each pair of limits.
* `InstantonWeb.CylinderCobordism.chainMap_eq_sum_sum`: if the marked bundles with given limits
  which carry instantons of index zero are finite in number, and so are these instantons on each of
  them, then the map of chains of a cobordism of foams is the sum of the parts.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
include ha hb

/-- The limits of the connections on a marked bundle. -/
theorem sameBundle_of_isOn {c : MarkedConnection X.atlas U₄ w₄} {α : MarkedConnection a.atlas U w}
    {β : MarkedConnection b.atlas U' w'} (hα : X.left.IsAsymptotic c α (Iic (-1)))
    (hβ : X.right.IsAsymptotic c β (Ici 2)) {T : X.Triple} (hT : X.IsOverEnds T)
    (hc : X.IsOn c T) : α.SameBundle T.2.1 ∧ β.SameBundle T.2.2 :=
  have ⟨_, _, _, _, _, _, h⟩ := exists_isStaticIso ha hb hα hβ hT hc
  ⟨⟨_, h.isIso_left.1, h.isIso_left.2.2⟩, _, h.isIso_right.1, h.isIso_right.2.2⟩

variable (hX : ∀ i, Convex ℝ (X.atlas.domain i)) {A : Finset (MarkedConnection a.atlas U w)}
  (hA : (∀ α ∈ A, α.IsReduced) ∧ (∀ α ∈ A, ∀ α' ∈ A, α.SameBundle α' → α = α') ∧
    ∀ c : a.CriticalPoint, ∃ α ∈ A, α.SameBundle c.1)
  {B : Finset (MarkedConnection b.atlas U' w')}
  (hB : (∀ β ∈ B, β.IsReduced) ∧ (∀ β ∈ B, ∀ β' ∈ B, β.SameBundle β' → β = β') ∧
    ∀ c : b.CriticalPoint, ∃ β ∈ B, β.SameBundle c.1)
  {κ : A → B → Type*} {c : ∀ α β, κ α β → MarkedConnection X.atlas U₄ w₄}
  (hc : ∀ α β i, X.left.IsAsymptotic (c α β i) α.1 (Iic (-1)) ∧
    X.right.IsAsymptotic (c α β i) β.1 (Ici 2))
  (hc' : ∀ α β i k, (c α β i).SameBundle (c α β k) → i = k)
include hX hA hB hc hc'

/-- **A connection with limits** lives on one marked bundle of the list. -/
theorem existsUnique_isOn {T : X.Triple} (hT : X.HasLimits T)
    (h : ∀ α β {d}, X.left.IsAsymptotic d α.1 (Iic (-1)) → X.right.IsAsymptotic d β.1 (Ici 2) →
      X.IsOn d T → ∃ i, (c α β i).SameBundle d) :
    ∃! i : Σ α, Σ β, κ α β, X.IsOn (c _ _ i.2.2) T := by
  obtain ⟨α, hα, h3⟩ := hA.2.2 ⟨T.2.1, hT.1⟩
  obtain ⟨β, hβ, h4⟩ := hB.2.2 ⟨T.2.2, hT.2.1⟩
  obtain ⟨d, C, α₁, β₁, τ, h5, h6, h7, -⟩ := X.exists_hasLimits_withForm ha hb hX hT (hA.1 α hα)
    (hB.1 β hβ) h3 h4
  have h8 : X.IsOn d T := MarkedConnection.SameBundle.symm (c := T.1) ⟨τ, h7.1, h7.2.2⟩
  obtain ⟨i, h9⟩ := h ⟨α, hα⟩ ⟨β, hβ⟩ h5 h6 h8
  have h9 := MarkedConnection.SameBundle.trans h9 h8
  refine ⟨⟨⟨α, hα⟩, ⟨β, hβ⟩, i⟩, h9, ?_⟩
  rintro ⟨⟨α', hα'⟩, ⟨β', hβ'⟩, k⟩ h10
  obtain ⟨h11, h12⟩ := sameBundle_of_isOn ha hb (hc _ _ k).1 (hc _ _ k).2 hT.isOverEnds h10
  obtain rfl := hA.2.1 _ hα' _ hα (h11.trans h3.symm)
  obtain rfl := hB.2.1 _ hβ' _ hβ (h12.trans h4.symm)
  rw [hc' _ _ k i (MarkedConnection.SameBundle.trans h10 (MarkedConnection.SameBundle.symm h9))]

/-- **The map of chains** is the sum over the marked bundles with given limits. -/
theorem chainMap_eq_sum_sum [Finite b.CriticalClass] [∀ α β, Fintype (κ α β)]
    (hI : ∀ α β {d}, X.left.IsAsymptotic d α.1 (Iic (-1)) → X.right.IsAsymptotic d β.1 (Ici 2) →
      ∀ {I}, X.IsInstanton I → X.HasIndex I 0 → X.IsOn d I → ∃ i, (c α β i).SameBundle d)
    (hf : ∀ α β i x y,
      Finite {q : X.ModuliSpace x y // ∃ I, Quot.mk _ I = q ∧ X.IsOn (c α β i) I.1}) :
    (∀ x y, Finite (X.ModuliSpace x y)) ∧
      X.chainMap = ∑ α, ∑ β, ∑ i, X.chainMapOn (c α β i) := by
  have hu (I) (h1 : X.IsInstanton I) (h2 : X.HasIndex I 0) :
      ∃! i : Σ α : A, Σ β : B, κ α β, i ∈ Finset.univ ∧ X.IsOn (c _ _ i.2.2) I := by
    simpa using existsUnique_isOn ha hb hX hA hB hc hc' h2.1 fun α β {d} h3 h4 => hI α β h3 h4 h1 h2
  refine ⟨fun x y => X.finite_moduliSpace (fun I h1 h2 => (hu I h1 h2).exists)
    fun i _ => hf _ _ _ x y, (X.chainMap_eq_sum hu fun i _ => hf _ _ _).trans ?_⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun α _ => Fintype.sum_sigma _

end InstantonWeb.CylinderCobordism
