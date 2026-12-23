/-
Marked bundles with given limits over a composite of two cobordisms.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedClasses
import Canon.Lemmas.FurtherProofs.FoamMaps.StaticJoined
import Canon.Lemmas.FurtherProofs.FoamMaps.SumOfPairs
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion
import Canon.Lemmas.FurtherProofs.Webs.SumOverLimits

/-!
# Marked bundles with given limits over a composite

Pairs of instantons of index zero on two cobordisms make up finitely many marked bundles with given
limits over their composite.  The composite of the maps of chains is the sum over these bundles.

## Main results

* `FurtherProofs.FoamMaps.Composite.exists_finset_joinOn`: finitely many marked bundles.
* `FurtherProofs.FoamMaps.Composite.chainMap_comp_eq_sum_sum`: the sum over them.
-/

open scoped Manifold ContDiff
open Set InstantonWeb FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.FoamMaps.Composite

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {d : FloerData (𝓡 3) S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation d.metric d.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation d.metric d.perturbation S₃ U₃ w₃}
  {C : Set (Bifold Z.atlas)}

/-- The marked bundle of two instantons carries a connection with their outer limits. -/
theorem JoinOn.exists_hasLimits {h : Composite X Y Z} {c : MarkedConnection Z.atlas U₃ w₃}
    {x : a.CriticalClass} {y : b.CriticalClass} {z : d.CriticalClass} {q : X.ModuliSpace x y}
    {q' : Y.ModuliSpace y z} (hc : h.JoinOn c q q') : ∃ T, Z.HasLimits T ∧ Z.IsOn c T := by
  obtain ⟨T, T', c', -, -, h1, h2, h3⟩ := hc
  obtain ⟨h4, -, h5, -⟩ := T.2.2.1.1
  obtain ⟨-, h6, -, h7⟩ := T'.2.2.1.1
  obtain ⟨B, -, h8, h9⟩ := h2.exists_isAsymptotic_withForm ⟨h5.1, h5.2.1, h5.2.2.1⟩
    ⟨h7.1, h7.2.1, h7.2.2.1⟩
  exact ⟨(c'.withForm B, T.1.2.1, T'.1.2.2), ⟨h4, h6, h8, h9⟩, h3⟩

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Finite b.CriticalClass]
  [Finite d.CriticalClass] (h : Composite X Y Z) (hb : IsFree b) (hC : Z.IsMarkedRegion C)
  (hX : ∀ x y, Finite (X.ModuliSpace x y)) (hY : ∀ y z, Finite (Y.ModuliSpace y z))
include hb hC hX hY

/-- **Finitely many marked bundles** with the limits `α` and `γ`, one of each kind, carry all pairs
of instantons.  The bundles in `s` are among them. -/
theorem exists_finset_joinOn [Finite a.CriticalClass] {α : MarkedConnection a.atlas U w}
    {γ : MarkedConnection d.atlas U'' w''} {s : Finset (MarkedConnection Z.atlas U₃ w₃)}
    (hs : ∀ c ∈ s, Z.left.IsAsymptotic c α (Iic (-1)) ∧ Z.right.IsAsymptotic c γ (Ici 2)) :
    ∃ t : Finset (MarkedConnection Z.atlas U₃ w₃),
      (∀ c ∈ t, Z.left.IsAsymptotic c α (Iic (-1)) ∧ Z.right.IsAsymptotic c γ (Ici 2)) ∧
      (∀ c ∈ t, ∀ c' ∈ t, c.SameBundle c' → c = c') ∧ (∀ c ∈ s, ∃ c' ∈ t, c'.SameBundle c) ∧
      ∀ {c}, Z.left.IsAsymptotic c α (Iic (-1)) → Z.right.IsAsymptotic c γ (Ici 2) →
        ∀ {x y z} (q : X.ModuliSpace x y) (q' : Y.ModuliSpace y z), h.JoinOn c q q' →
          ∃ c' ∈ t, c'.SameBundle c := by
  choose e he using fun i : Σ (x : a.CriticalClass) (y : b.CriticalClass) (z : d.CriticalClass),
    X.ModuliSpace x y × Y.ModuliSpace y z =>
      h.exists_joinOn hb hC.exists_motion i.2.2.2.1 i.2.2.2.2
  let r : Setoid (MarkedConnection Z.atlas U₃ w₃) :=
    ⟨MarkedConnection.SameBundle, .refl, .symm, .trans⟩
  let P : Set (MarkedConnection Z.atlas U₃ w₃) := {c | (Z.left.IsAsymptotic c α (Iic (-1)) ∧
    Z.right.IsAsymptotic c γ (Ici 2)) ∧ (Quotient.mk r c ∈ Quotient.mk r '' s ∪ range fun i =>
      Quotient.mk r (e i))}
  -- one bundle of each kind
  obtain ⟨t, ht, h1, h2, h3⟩ := Set.exists_subset_bijOn P (Quotient.mk r)
  have h4 : t.Finite := .of_finite_image (((s.finite_toSet.image _).union (finite_range _)).subset
    (h1.image_subset.trans (image_subset_iff.2 fun c hc => hc.2))) h2
  have h5 {c} (hc : c ∈ P) : ∃ c' ∈ h4.toFinset, c'.SameBundle c :=
    (h3 (mem_image_of_mem _ hc)).imp fun _ hc' => ⟨h4.mem_toFinset.2 hc'.1, Quotient.exact hc'.2⟩
  exact ⟨h4.toFinset, fun c hc => (ht (h4.mem_toFinset.1 hc)).1,
    fun c hc c' hc' h => h2 (h4.mem_toFinset.1 hc) (h4.mem_toFinset.1 hc') (Quotient.sound h),
    fun c hc => h5 ⟨hs c hc, .inl (mem_image_of_mem _ hc)⟩, fun {c} hα hγ x y z q q' hq =>
      h5 ⟨⟨hα, hγ⟩, .inr ⟨⟨x, y, z, q, q'⟩, Quotient.sound ((he ⟨x, y, z, q, q'⟩ c).1 hq).symm⟩⟩⟩

/-- **The composite of the maps of chains** is the sum over the marked bundles with given limits. -/
theorem chainMap_comp_eq_sum_sum [ConnectedSpace M] (ha : ∀ i, Convex ℝ (a.atlas.domain i))
    (hd : ∀ i, Convex ℝ (d.atlas.domain i)) (hZ : ∀ i, Convex ℝ (Z.atlas.domain i))
    {A : Finset (MarkedConnection a.atlas U w)} (hA : (∀ α ∈ A, α.IsReduced) ∧
      (∀ α ∈ A, ∀ α' ∈ A, α.SameBundle α' → α = α') ∧
        ∀ c : a.CriticalPoint, ∃ α ∈ A, α.SameBundle c.1)
    {D : Finset (MarkedConnection d.atlas U'' w'')} (hD : (∀ γ ∈ D, γ.IsReduced) ∧
      (∀ γ ∈ D, ∀ γ' ∈ D, γ.SameBundle γ' → γ = γ') ∧
        ∀ c : d.CriticalPoint, ∃ γ ∈ D, γ.SameBundle c.1)
    {κ : A → D → Type*} [∀ α γ, Fintype (κ α γ)]
    {c : ∀ α γ, κ α γ → MarkedConnection Z.atlas U₃ w₃}
    (hc : ∀ α γ i, Z.left.IsAsymptotic (c α γ i) α.1 (Iic (-1)) ∧
      Z.right.IsAsymptotic (c α γ i) γ.1 (Ici 2))
    (hc' : ∀ α γ i k, (c α γ i).SameBundle (c α γ k) → i = k)
    (hq : ∀ α γ {e}, Z.left.IsAsymptotic e α.1 (Iic (-1)) → Z.right.IsAsymptotic e γ.1 (Ici 2) →
      ∀ {x y z} (q : X.ModuliSpace x y) (q' : Y.ModuliSpace y z), h.JoinOn e q q' →
        ∃ i, (c α γ i).SameBundle e) :
    Y.chainMap ∘ₗ X.chainMap = ∑ α, ∑ γ, ∑ i, h.chainMapOn (c α γ i) := by
  refine (h.chainMap_comp_eq_sum (d := fun i : Σ α, Σ γ, κ α γ => c _ _ i.2.2)
    (s := Finset.univ) (fun {x y z} q q' => ?_) hX hY).trans ?_
  · obtain ⟨e, he⟩ := h.exists_joinOn hb hC.exists_motion q q'
    obtain ⟨T, hT, heT : e.SameBundle T.1⟩ := ((he e).2 (.refl e)).exists_hasLimits
    have h1 (c' : MarkedConnection Z.atlas U₃ w₃) : Z.IsOn c' T ↔ h.JoinOn c' q q' :=
      ⟨fun h2 : c'.SameBundle T.1 => (he c').2 (h2.trans heT.symm),
        fun h2 => ((he c').1 h2).trans heT⟩
    simpa [← h1] using CylinderCobordism.existsUnique_isOn ha hd hZ hA hD hc hc' hT
      fun α γ e hα hγ h2 => hq α γ hα hγ q q' ((h1 e).1 h2)
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun α _ => Fintype.sum_sigma _

end FurtherProofs.FoamMaps.Composite
