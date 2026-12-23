/-
The marked bundles which carry critical connections of a web.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.FoamMaps.TurnedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ClassNumbers
import Canon.Lemmas.FurtherProofs.Webs.Entries

/-!
# Marked bundles with critical connections

The generators of the instanton complex of a web live on different marked bundles.  If they are
finite in number, so are these bundles up to isomorphism.

## Main results

* `InstantonWeb.FloerData.exists_finset_sameBundle`: one connection on each marked bundle.
* `InstantonWeb.FloerData.sum_eq_id`: the generators are the union of those on the bundles.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold
open FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.FloerData

section Bundles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}

/-- **One connection on each marked bundle** which carries critical connections. -/
theorem exists_finset_sameBundle (a : FloerData I S U w) [Finite a.CriticalClass] :
    ∃ s : Finset (MarkedConnection a.atlas U w), (∀ α ∈ s, α.IsReduced) ∧
      (∀ α ∈ s, ∀ β ∈ s, α.SameBundle β → α = β) ∧
        ∀ c : a.CriticalPoint, ∃ α ∈ s, α.SameBundle c.1 := by
  classical
  have := Fintype.ofFinite a.CriticalClass
  choose r τ hr hr' using fun x : a.CriticalClass => (Quot.out x).1.exists_isReduced
  let e : Setoid a.CriticalClass := ⟨fun x y => (r x).SameBundle (r y),
    fun x => .refl (r x), fun h => h.symm, fun h h' => h.trans h'⟩
  refine ⟨Finset.univ.image fun x => r (Quotient.mk e x).out, ?_, ?_, fun c => ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun x _ => hr' _
  · simp only [Finset.forall_mem_image]
    intro x _ y _ h
    have h1 : (Quotient.mk e x).out ≈ (Quotient.mk e y).out := h
    rw [Quotient.out_equiv_out.1 h1]
  · let x : a.CriticalClass := Quot.mk _ c
    have h1 : (r (Quotient.mk e x).out).SameBundle (r x) := Quotient.mk_out (s := e) x
    obtain ⟨σ, hσ⟩ := (criticalClass_eq_iff a _ _).1 (Quot.out_eq x)
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x),
      h1.trans (.trans (.symm ⟨_, (hr x).1, (hr x).2.2⟩) ⟨_, hσ.1, hσ.2.2⟩)⟩

end Bundles

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w : Set M}
  {a : FloerData (𝓡 3) S U w} {ha : ∀ i, Convex ℝ (a.atlas.domain i)}

attribute [local instance] borel

local instance : BorelSpace M := ⟨rfl⟩

/-- The generators on one marked bundle. -/
private theorem mem_range_toClass_iff {α : MarkedConnection a.atlas U w}
    {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (c : a.CriticalPoint) :
    (Quot.mk _ c : a.CriticalClass) ∈ range (toClass hT) ↔ α.SameBundle c.1 := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun h => ?_⟩
  · obtain ⟨b, rfl⟩ := Quotient.exists_rep s
    rw [toClass_mk] at hs
    obtain ⟨τ, hτ⟩ := (criticalClass_eq_iff a _ _).1 hs
    exact ⟨τ, hτ.1, hτ.2.2⟩
  · obtain ⟨τ, hτ, hτ'⟩ := h.symm
    obtain ⟨b, -, hb⟩ := exists_carries hT hτ hτ' c.2
    exact ⟨_, hb⟩

open Classical in
/-- **The generators on all marked bundles** are all generators. -/
theorem sum_eq_id {s : Finset (MarkedConnection a.atlas U w)}
    (hs : ∀ α ∈ s, ∀ β ∈ s, α.SameBundle β → α = β)
    (hs' : ∀ c : a.CriticalPoint, ∃ α ∈ s, α.SameBundle c.1)
    {T : ∀ α : MarkedConnection a.atlas U w,
      SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    (hT : ∀ α : MarkedConnection a.atlas U w,
      IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection (T α))
    {p : MarkedConnection a.atlas U w →
      (a.CriticalClass →₀ ZMod 2) →ₗ[ZMod 2] a.CriticalClass →₀ ZMod 2}
    (hp : ∀ α, HasEntries (toClass (hT α)) (toClass (hT α)) (p α) fun x y =>
      if toClass (hT α) x = toClass (hT α) y then 1 else 0) :
    ∑ α ∈ s, p α = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨c, rfl⟩ := Quot.exists_rep x
  obtain ⟨α, hα, hαc⟩ := hs' c
  have h1 (β) (hβ : β ∈ s) (hne : β ≠ α) : p β (.single (Quot.mk _ c) 1) = 0 :=
    (hp β).apply_eq_zero fun h =>
      hne (hs β hβ α hα (((mem_range_toClass_iff (hT β) c).1 h).trans hαc.symm))
  have h2 : p α (.single (Quot.mk _ c) 1) = .single (Quot.mk _ c) 1 := by
    obtain ⟨x, hx⟩ := (mem_range_toClass_iff (hT α) c).2 hαc
    rw [← hx]
    ext y
    by_cases hy : y ∈ range (toClass (hT α))
    · obtain ⟨y, rfl⟩ := hy
      rw [(hp α).apply_apply, Finsupp.single_apply]
    · rw [(hp α).apply_apply_eq_zero _ hy, Finsupp.single_eq_of_ne]
      exact fun h => hy ⟨x, h.symm⟩
  change (∑ α ∈ s, p α) (.single (Quot.mk _ c) 1) = .single (Quot.mk _ c) 1
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem α hα h1, h2]

end InstantonWeb.FloerData
