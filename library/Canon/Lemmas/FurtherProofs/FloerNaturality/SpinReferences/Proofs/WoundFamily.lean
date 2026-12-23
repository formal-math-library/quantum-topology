/-
Families of circles wound in the complement of others, with the track of the isotopy.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.WoundSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedFamilies

/-!
# Wound families that follow a given one

A system of circles is isotopic, off a finite set, to one that is wound often near the basepoint in
the complement of finitely many other systems.  Along the isotopy the cut functions change by real
functions that account for the difference at the points of the finite set.

## Main results

* `FurtherProofs.FloerNaturality.follows_comap`: cuts follow an isotopy.
* `FurtherProofs.FloerNaturality.exists_wound_follows`: the wound family.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open HeegaardFloer.CurveFamily FloerAnalysis.MOV
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Follows

variable {X : Type} [TopologicalSpace X] {ι : Type*} [Fintype ι] {F F' F'' : CutFamily X ι}
  {Z : Set X}

/-- Following is transitive. -/
theorem Follows.trans (h : Follows F F' Z) (h' : Follows F' F'' Z) : Follows F F'' Z := fun n => by
  obtain ⟨g, hg, hgZ⟩ := h n
  obtain ⟨g', hg', hgZ'⟩ := h' n
  refine ⟨g' + g, fun x => ?_, fun z hz => ?_⟩
  · rw [hg', AddCircle.coe_add, hg, ← AddCircle.coe_add, ContinuousMap.add_apply, add_assoc]
  · rw [hgZ' z hz, hgZ z hz, ContinuousMap.add_apply, add_assoc]

/-- **Cuts follow an isotopy** from the identity at the points that it fixes. -/
theorem follows_comap {e : unitInterval → X ≃ₜ X}
    (he : Continuous fun p : unitInterval × X => e p.1 p.2) (he0 : ∀ z, e 0 z = z)
    (hZ : ∀ z ∈ Z, ∀ t, e t z = z) : Follows F (F.comap (e 1)) Z := by
  intro n
  let K : C(unitInterval × X, AddCircle (1 : ℝ)) :=
    ⟨fun p => (F.combo n (e p.1 p.2) : AddCircle (1 : ℝ)) - (F.combo n p.2 : AddCircle (1 : ℝ)),
      ((F.continuous_coe_combo n).comp he).sub ((F.continuous_coe_combo n).comp continuous_snd)⟩
  have K0 : ∀ x, K (0, x) = ((ContinuousMap.const X (0 : ℝ)) x : AddCircle (1 : ℝ)) := fun x => by
    simp [K, he0]
  set cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  set L := cov.liftHomotopy K (ContinuousMap.const X (0 : ℝ)) K0 with hL
  have hlift : ∀ p, (L p : AddCircle (1 : ℝ)) = K p := congrFun (cov.liftHomotopy_lifts K _ K0)
  refine ⟨⟨fun x => L (1, x), L.continuous.comp (Continuous.prodMk_right 1)⟩, fun x => ?_,
    fun z hz => ?_⟩
  · show (F.combo n (e 1 x) : AddCircle (1 : ℝ)) = _
    rw [ContinuousMap.coe_mk, AddCircle.coe_add, hlift]
    simp [K]
  · have h := eq_of_forall_exists_int (v := fun t : unitInterval => L (t, z))
      (L.continuous.comp (Continuous.prodMk_left z)) (fun t => by
        obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1
          (show ((L (t, z) : ℝ) : AddCircle (1 : ℝ)) = 0 by
            rw [hlift]
            simp [K, hZ z hz t])
        exact ⟨k, by simpa using hk.symm⟩) 1 0
    have h0 : L (0, z) = 0 := cov.liftHomotopy_zero K _ K0 z
    show F.combo n (e 1 z) = L (1, z) + F.combo n z
    rw [hZ z hz, h, h0, zero_add]

end Follows

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {n : ℕ}

/-- **A wound family that follows a given one** off a finite set. -/
theorem exists_wound_follows {κ : Type*} [Finite κ] {avoid : Set X} (hfin : avoid.Finite) {w : X}
    (hw : w ∈ avoid) {β : Fin n → Circle → X} (hβ : IsSystem avoid β)
    {α : κ → Fin n → Circle → X} (hα : ∀ k, IsSystem {w} (α k)) {P : Set X} (hP : P.Finite)
    {F : CutFamily X (Fin n)} (hF : ∀ i, F.curve i = range (β i)) (N : ℕ) :
    ∃ (β' : Fin n → Circle → X) (F' : CutFamily X (Fin n)) (Q : Set X),
      IsSystem avoid β' ∧ IsSmoothCircleIsotopy avoid β β' ∧ (∀ i, F'.curve i = range (β' i)) ∧
      Follows F F' avoid ∧ (∀ k, Crosses (α k) β') ∧ Disjoint P (Manifold3.circleSet β') ∧
      Q ⊆ (⋃ k, Manifold3.circleSet (α k))ᶜ ∧ Disjoint Q F'.union ∧
      HasWindingPaths F' w (⋃ k, Manifold3.circleSet (α k))ᶜ Q N := by
  have hlc : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hlp : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hFu : F.union = ⋃ i, range (β i) := by simp only [CutFamily.union, hF]
  set U : Set X := (⋃ k, Manifold3.circleSet (α k))ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hα k).isSmoothEmbedding i).isEmbedding.continuous).isClosed).isOpen_compl
  have hwU : w ∈ U := by
    simp only [hU, mem_compl_iff, mem_iUnion, Manifold3.circleSet, not_exists]
    exact fun k i hi => disjoint_left.1 ((hα k).disjoint_avoid i) hi rfl
  obtain ⟨A, Q, hQf, -, hQF, hQU, hpaths⟩ := exists_windingFingers (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) F hfin
    (disjoint_left.2 fun x hx h => by
      rw [hFu] at h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hβ.disjoint_avoid i) hi hx)
    (by rw [hFu]; exact hβ.isPreconnected_compl) hw hUo hwU N
  -- the family after the fingers
  set β₁ : Fin n → Circle → X := fun i => A.map 1 ∘ β i with hβ₁
  have hA : A.map 1 '' avoid = avoid :=
    (image_congr fun z hz => A.map_eq_self 1 z hz).trans (image_id avoid)
  have hβ₁s : IsSystem avoid β₁ := hA ▸ hβ.map (A.map 1)
  have hiso₁ : IsSmoothCircleIsotopy avoid β β₁ := by
    refine ⟨fun i p => A.map p.1 (β i p.2), fun i => A.contMDiff_map.comp
      (contMDiff_fst.prodMk ((hβ.isSmoothEmbedding i).contMDiff.comp contMDiff_snd)), ?_, rfl,
      fun t _ => ⟨fun i => ⟨(hβ.isSmoothEmbedding i).diffeomorph_comp (A.map t), ?_⟩,
        fun i j hij => ?_⟩⟩
    · simp only [A.map_zero]
      rfl
    · rw [disjoint_left]
      rintro _ ⟨u, rfl⟩ hu
      have h := (A.map t).injective (A.map_eq_self t _ hu).symm
      exact disjoint_left.1 (hβ.disjoint_avoid i) ⟨u, rfl⟩ (h ▸ hu)
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact disjoint_left.1 (hβ.disjoint hij) ⟨u, rfl⟩ ⟨v, (A.map t).injective hv⟩
  set F₁ := F.comap (A.back 1) with hF₁
  have hF₁c : ∀ i, F₁.curve i = range (β₁ i) := fun i => by
    ext x
    show A.back 1 x ∈ F.curve i ↔ _
    rw [hF]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show A.map 1 (β i u) = x; rw [hu, A.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (A.back_one_map _).symm⟩⟩
  -- the translate off the given points
  have hcK : ∀ i, Disjoint (range (β₁ i)) (avoid ∪ Q) := fun i =>
    disjoint_union_right.2 ⟨hβ₁s.disjoint_avoid i, (hQF.mono_right
      ((hF₁c i).symm.subset.trans (subset_iUnion F₁.curve i))).symm⟩
  have : Finite P := hP.to_subtype
  obtain ⟨β', e, hemb, hdis, hK, hiso₂, htr, he, he0, heK, he1⟩ :=
    exists_transverse_translate hβ₁s.isSmoothEmbedding hβ₁s.disjoint (hfin.union hQf).isClosed hcK
      (b := Sum.elim (fun p : κ × Fin n => α p.1 p.2) fun p : P => fun _ => (p : X)) fun p => by
        cases p with
        | inl p => exact ((hα p.1).isSmoothEmbedding p.2).contMDiff
        | inr p => exact contMDiff_const
  have hsys : IsSystem avoid β' := ⟨hemb, hdis, fun i => (hK i).mono_right subset_union_left, by
    rw [show (⋃ i, range (β' i)) = e 1 '' ⋃ i, range (β₁ i) by simp only [image_iUnion, he1],
      ← image_compl_eq (e 1).bijective]
    exact hβ₁s.isPreconnected_compl.image _ (e 1).continuous.continuousOn⟩
  have hinv : Continuous fun p : unitInterval × X => (e p.1).symm p.2 := by
    let Φ : unitInterval × X ≃ₜ unitInterval × X := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.prodCongrRight fun t => (e t).toEquiv) (continuous_fst.prodMk he)
    exact continuous_snd.comp Φ.symm.continuous
  have hback : ∀ x, (e 0).symm x = x := fun x => (Homeomorph.symm_apply_eq (e 0)).2 (he0 x).symm
  have hfix : ∀ z ∈ avoid ∪ Q, ∀ t, (e t).symm z = z := fun z hz t =>
    (Homeomorph.symm_apply_eq (e t)).2 (heK t z hz).symm
  have hF' : ∀ i, (F₁.comap (e 1).symm).curve i = range (β' i) := fun i => by
    rw [← he1, ← hF₁c]
    exact ((e 1).image_eq_preimage_symm (F₁.curve i)).symm
  refine ⟨β', F₁.comap (e 1).symm, Q, hsys, isSmoothCircleIsotopy_trans hiso₁
    (isSmoothCircleIsotopy_mono hiso₂ subset_union_left), hF',
    (follows_comap A.continuous_back A.back_zero fun z hz t => A.back_eq_self t hz).trans
      (follows_comap (e := fun t => (e t).symm) hinv hback fun z hz => hfix z (.inl hz)),
    fun k i j s t hst => ?_, disjoint_left.2 fun p hp hm => ?_, hQU,
    disjoint_left.2 fun q hq hm => ?_, ?_⟩
  · exact crosses_symm (fun i j s t hst => htr i (.inl (k, j)) s t hst) i j s t hst
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hm
    exact htr i (.inr ⟨_, hp⟩) s 1 rfl (by simp [HeegaardFloer.velocity])
  · rw [CutFamily.union, mem_iUnion] at hm
    obtain ⟨i, hi⟩ := hm
    rw [hF'] at hi
    exact disjoint_left.1 (hK i) hi (Or.inr hq)
  · intro i s hs
    obtain ⟨y, hy, γ, hγ, h1, h2⟩ := hpaths i s hs
    have hkeep : ∀ j, crossing ((F₁.comap (e 1).symm).isCut j) γ = crossing (F₁.isCut j) γ :=
      fun j => crossing_comp_eq_self (e := fun t => (e t).symm) hinv hback (F₁.isCut j)
        (hfix w (.inl hw)) (hfix y (.inr hy)) γ
    exact ⟨y, hy, γ, hγ, (hkeep i).trans h1, fun j hj => (hkeep j).trans (h2 j hj)⟩

end FurtherProofs.FloerNaturality
