/-
Curves on tori with holes.
-/
import Canon.Lemmas.FurtherTheory.CutGraphExamples
import Canon.Lemmas.FurtherNotions.CutComplex.ESurfaces
import Canon.Lemmas.FurtherNotions.CutComplex.Planar
import Canon.Lemmas.FurtherNotions.CutComplex.SmallCircles
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeHandle

/-!
# Curves on tori with holes

Finitely many curves of the torus leave room for any number of holes, so they are curves of a torus
with boundary, and cut systems there if they do not separate the torus.

## Main results

* `FurtherNotions.CutComplex.exists_holedTorus`
* `FurtherNotions.CutComplex.exists_triple`: three cuts that cross each other once.
* `FurtherNotions.CutComplex.exists_parallel`: two disjoint cuts and one that crosses both once.
* `FurtherNotions.CutComplex.exists_not_crossOnce`: two cuts that no isotopies make cross once.
-/

open Set Metric Topology Surface Canon.CutGraphExamples
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CutComplex

/-- Finitely many curves of the torus lie on a torus with `n` boundary circles inside it. -/
theorem exists_holedTorus {m : ℕ} {c : Fin m → Set (Circle × Circle)}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (n : ℕ) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) ∞ F) (X : ESurface (𝓡∂ 2) F) (j : F → Circle × Circle),
      IsOfType F 1 n 0 ∧ IsEmbedding j ∧ (∀ i, c i ⊆ range j) ∧
      (∀ i, IsConnected (c i)ᶜ → X.IsCutSystem {j ⁻¹' c i}) ∧
      ∀ i i', CrossOnce (c i) (c i') → CrossOnce (j ⁻¹' c i) (j ⁻¹' c i') := by
  obtain ⟨e, he, hoff⟩ := exists_disc_off_curves isOfType_torus hc
  obtain ⟨D, hD, hdisj, hr⟩ := exists_discs_range_subset he.isOpen_range (mem_range_self 0)
    (isPlanarAt_circle_prod_circle _) n
  set K : Set (Circle × Circle) := (⋃ j, D j '' ball 0 1)ᶜ with hK
  have hKt : IsOfType K 1 n 0 := by
    obtain ⟨k⟩ := nonempty_homeomorph_of_isOfType isOfType_torus
      (isOfType_of_homeomorph_standard (.refl _))
    refine ⟨fun j => k ∘ D j, ∅, fun j => k.isOpenEmbedding.comp (hD j), fun i j hij => ?_, by simp,
      rfl, ⟨(k.image K).trans (Homeomorph.setCongr ?_)⟩⟩
    · change Disjoint (k ∘ D i '' _) (k ∘ D j '' _)
      rw [image_comp, image_comp, disjoint_image_iff k.injective]
      exact hdisj hij
    · simp only [hK, k.image_compl, image_iUnion, image_comp, Finset.coe_empty, union_empty]
  set O : Set (Circle × Circle) := (⋃ j, D j '' closedBall 0 1)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun j =>
    ((isCompact_closedBall 0 1).image (hD j).continuous).isClosed).isOpen_compl
  have hOK : O ⊆ K := compl_subset_compl.2 (iUnion_mono fun j => image_mono ball_subset_closedBall)
  have hcO : ∀ i, c i ⊆ O := fun i => by
    rw [hO, subset_compl_iff_disjoint_right, disjoint_iUnion_right]
    exact fun j => (hoff i).mono_right ((image_subset_range _ _).trans (hr j))
  obtain ⟨N, W, ⟨f⟩⟩ := hKt.exists_bordism
  obtain ⟨X, -⟩ := exists_orientation_eq (by simp) W.orientation
  let j : W.carrier → Circle × Circle := fun x => f x
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp f.isEmbedding
  have hs : ∀ i, IsSimpleClosedCurve (j ⁻¹' c i) := fun i => by
    obtain ⟨γ, hγ, h⟩ := hc i
    have hγK : ∀ z, γ z ∈ K := fun z => hOK (hcO i (h ▸ mem_range_self z))
    refine ⟨fun z => f.symm ⟨γ z, hγK z⟩, f.symm.isEmbedding.comp (hγ.codRestrict K hγK), ?_⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      simp [j, ← h]
    · intro hx
      obtain ⟨z, hz⟩ := h ▸ hx
      exact ⟨z, f.symm_apply_eq.2 (Subtype.ext hz)⟩
  refine ⟨W.carrier, _, _, W.isManifold, X, j, hKt.of_homeomorph f.symm, hj,
    fun i x hx => ⟨f.symm ⟨x, hOK (hcO i hx)⟩, by simp [j]⟩, ?_, ?_⟩
  · intro i hi
    refine ⟨finite_singleton _, by simpa using hs i, ?_, pairwise_singleton _ _, fun x hx => ?_⟩
    · rintro _ rfl
      rw [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) X.finrank_eq_two]
      refine disjoint_left.2 fun x hx hn => hn ?_
      rw [← isPlanarAt_homeomorph_iff f]
      have hx' : (f x : Circle × Circle) ∈ interior K :=
        interior_maximal hOK hOo (hcO i hx)
      exact IsPlanarAt.of_mem_interior hx' (isPlanarAt_circle_prod_circle _)
    · rw [sUnion_singleton] at hx ⊢
      obtain ⟨k, hk⟩ := (torus_isCutSystem torus (hc i) hi).planar (j x) (by simpa using hx)
      have hm : MapsTo j (connectedComponentIn (j ⁻¹' c i)ᶜ x)
          (connectedComponentIn (⋃₀ {c i})ᶜ (j x)) := by
        rw [mapsTo_iff_image_subset, sUnion_singleton]
        refine (isPreconnected_connectedComponentIn.image j
          hj.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_
        rw [image_subset_iff]
        exact connectedComponentIn_subset _ _
      exact ⟨_, hk.comp ((hj.comp IsEmbedding.subtypeVal).codRestrict _ fun y => hm y.2)⟩
  · intro i i' h
    let ψ : O → W.carrier := fun p => f.symm ⟨p, hOK p.2⟩
    have hψ : IsOpenEmbedding ψ := by
      refine f.symm.isOpenEmbedding.comp ⟨IsEmbedding.inclusion hOK, ?_⟩
      rw [show (fun p : O => (⟨p, hOK p.2⟩ : K)) = inclusion hOK from rfl, range_inclusion]
      exact hOo.preimage continuous_subtype_val
    have hjψ : ∀ i, ψ ⁻¹' (j ⁻¹' c i) = Subtype.val ⁻¹' c i := fun i => by
      ext p
      simp [ψ, j]
    have h2 : CrossOnce (ψ ⁻¹' (j ⁻¹' c i)) (ψ ⁻¹' (j ⁻¹' c i')) := by
      rw [hjψ, hjψ]
      exact (crossOnce_preimage_iff hOo.isOpenEmbedding_subtypeVal (by
        rw [Subtype.range_coe]
        exact inter_subset_left.trans (hcO i))).2 h
    exact (crossOnce_preimage_iff hψ fun x hx => ⟨⟨j x, hcO i hx.1⟩, by simp [ψ, j]⟩).1 h2

/-- On a torus with boundary circles there are three cuts that cross each other once. -/
theorem exists_triple (n : ℕ) : ∃ (F : Type) (_ : TopologicalSpace F)
    (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F) (X : ESurface (𝓡∂ 2) F)
    (a b c : Set F), IsOfType F 1 n 0 ∧ X.IsCutSystem {a} ∧ X.IsCutSystem {b} ∧ X.IsCutSystem {c} ∧
      CrossOnce a b ∧ CrossOnce b c ∧ CrossOnce c a := by
  have hs : ∀ i : Fin 3, IsCoprime (![1, 0, 1] i : ℤ) (![0, 1, 1] i) := by
    intro i
    fin_cases i
    exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_left]
  have hc := fun i => isConnected_compl_slope (hs i)
  obtain ⟨F, _, _, _, X, j, hF, -, -, hd, hx⟩ :=
    exists_holedTorus (fun i => isSimpleClosedCurve_slope (hs i)) n
  exact ⟨F, _, _, _, X, _, _, _, hF, hd 0 (hc 0), hd 1 (hc 1), hd 2 (hc 2),
    hx 0 1 (crossOnce_slope (by decide)), hx 1 2 (crossOnce_slope (by decide)),
    hx 2 0 (crossOnce_slope (by decide))⟩

/-- On a torus with boundary circles there are two disjoint cuts and one that crosses both once. -/
theorem exists_parallel (n : ℕ) : ∃ (F : Type) (_ : TopologicalSpace F)
    (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F) (X : ESurface (𝓡∂ 2) F)
    (a b c : Set F), IsOfType F 1 n 0 ∧ X.IsCutSystem {a} ∧ X.IsCutSystem {b} ∧ X.IsCutSystem {c} ∧
      Disjoint a b ∧ CrossOnce a c ∧ CrossOnce b c := by
  let k : Circle × Circle ≃ₜ Circle × Circle :=
    (Homeomorph.refl _).prodCongr (Homeomorph.mulLeft (-1))
  have hk : k '' slopeSet 0 1 = slopeSet 0 1 := by
    have h : k ∘ (fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ))) =
        (fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ))) ∘ Equiv.neg Circle := by
      ext z : 1
      simp [k]
    rw [slopeSet, ← range_comp, h, (Equiv.neg Circle).surjective.range_comp]
  have hc : ∀ i : Fin 3, IsSimpleClosedCurve (![slopeSet 1 0, k '' slopeSet 1 0, slopeSet 0 1] i) ∧
      IsConnected (![slopeSet 1 0, k '' slopeSet 1 0, slopeSet 0 1] i)ᶜ := by
    have h := isSimpleClosedCurve_slope (p := 1) (q := 0) isCoprime_one_left
    have h' := isConnected_compl_slope (p := 1) (q := 0) isCoprime_one_left
    intro i
    fin_cases i
    exacts [⟨h, h'⟩,
      ⟨h.image k.isEmbedding, k.image_compl _ ▸ h'.image k k.continuous.continuousOn⟩,
      ⟨isSimpleClosedCurve_slope isCoprime_one_right, isConnected_compl_slope isCoprime_one_right⟩]
  have hx : CrossOnce (slopeSet 1 0) (slopeSet 0 1) := crossOnce_slope (by decide)
  obtain ⟨F, _, _, _, X, j, hF, -, -, hd, hx'⟩ := exists_holedTorus (fun i => (hc i).1) n
  refine ⟨F, _, _, _, X, _, _, _, hF, hd 0 (hc 0).2, hd 1 (hc 1).2, hd 2 (hc 2).2,
    Disjoint.preimage j ?_, hx' 0 2 hx, hx' 1 2 (hk ▸ (crossOnce_image_homeomorph k).2 hx)⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ ⟨_, ⟨w, rfl⟩, h⟩
  exact Circle.neg_ne_self 1 (by simpa [k] using congrArg Prod.snd h)

/-- Inside the torus, isotopies of a subsurface leave as many crossings of two slopes as their
determinant says. -/
private theorem natAbs_le_encard_inter {F : Type*} [TopologicalSpace F] {j : F → Circle × Circle}
    (hj : IsEmbedding j) {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (h : slopeSet p q ⊆ range j) (h' : slopeSet r s ⊆ range j) {a b : Set F}
    (ha : IsotopicWithCompactSupport (j ⁻¹' slopeSet p q) a)
    (hb : IsotopicWithCompactSupport (j ⁻¹' slopeSet r s) b) :
    ((p * s - q * r).natAbs : ℕ∞) ≤ (a ∩ b).encard := by
  have loop : ∀ {p q : ℤ}, IsCoprime p q → slopeSet p q ⊆ range j → ∃ γ : C(Circle, F),
      Function.Injective γ ∧ (∀ z, j (γ z) = (z ^ p, z ^ q)) ∧ range γ = j ⁻¹' slopeSet p q := by
    intro p q hpq h
    have hγ : ∀ z, j (hj.toHomeomorph.symm ⟨(z ^ p, z ^ q), h (mem_range_self z)⟩) =
        (z ^ p, z ^ q) := fun z => congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)
    refine ⟨⟨_, hj.toHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk (by fun_prop) fun z => h (mem_range_self z))⟩, fun z w e => ?_, hγ, ?_⟩
    · exact Torus.slopeMap_injective hpq ((hγ z).symm.trans ((congrArg j e).trans (hγ w)))
    refine Subset.antisymm (range_subset_iff.2 fun z => ⟨z, (hγ z).symm⟩) ?_
    rintro x ⟨z, hz⟩
    exact ⟨z, hj.injective ((hγ z).trans hz)⟩
  obtain ⟨γ, hγi, hγ, hγr⟩ := loop hpq h
  obtain ⟨δ, hδi, hδ, hδr⟩ := loop hrs h'
  obtain ⟨k, hk, hk0, -, rfl⟩ := ha
  obtain ⟨l, hl, hl0, -, rfl⟩ := hb
  have key := Torus.natAbs_le_encard_of_homotopy (p := p) (q := q) (r := r) (s := s)
    (A := fun x => j (k x.1 (γ x.2))) (B := fun x => j (l x.1 (δ x.2)))
    (hj.continuous.comp (hk.comp (continuous_fst.prodMk (by fun_prop))))
    (hj.continuous.comp (hl.comp (continuous_fst.prodMk (by fun_prop))))
    (fun z => by simp [hk0, hγ]) (fun z => by simp [hl0, hδ]) hpq
    (hj.injective.comp ((k 1).injective.comp hγi)) (hj.injective.comp ((l 1).injective.comp hδi))
  rw [← hγr, ← hδr, ← hj.injective.encard_image, image_inter hj.injective]
  simp only [← range_comp]
  exact key

/-- On a torus with boundary circles, which needs a cut, there are two cuts that are not isotopic
and that no isotopies make cross once. -/
theorem exists_not_crossOnce (n : ℕ) : ∃ (F : Type) (_ : TopologicalSpace F)
    (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F) (X : ESurface (𝓡∂ 2) F)
    (a b : Set F), IsOfType F 1 n 0 ∧ ¬ X.IsCutSystem ∅ ∧ X.IsCutSystem {a} ∧ X.IsCutSystem {b} ∧
      ¬ IsotopicWithCompactSupport a b ∧ ∀ a' b', IsotopicWithCompactSupport a a' →
        IsotopicWithCompactSupport b b' → ¬ CrossOnce a' b' := by
  have hs : ∀ i : Fin 3, IsCoprime (![1, 1, 2] i : ℤ) (![0, 2, 1] i) := by
    intro i
    fin_cases i
    exacts [isCoprime_one_left, isCoprime_one_left, isCoprime_one_right]
  have hc := fun i => isConnected_compl_slope (hs i)
  obtain ⟨F, _, _, _, X, j, hF, hj, hr, hd, hx⟩ :=
    exists_holedTorus (fun i => isSimpleClosedCurve_slope (hs i)) n
  have h02 := hx 0 2 (crossOnce_slope (by decide))
  refine ⟨F, _, _, _, X, _, _, hF, fun h => not_crossOnce h
    ((hd 0 (hc 0)).isSimpleClosedCurve _ rfl) ((hd 2 (hc 2)).isSimpleClosedCurve _ rfl) h02,
    hd 0 (hc 0), hd 1 (hc 1), fun h => ?_, fun a b ha hb hab => ?_⟩
  · have h1 := natAbs_le_encard_inter hj (hs 1) (hs 2) (hr 1) (hr 2) h.symm (.refl _)
    rw [h02.encard_inter] at h1
    exact absurd h1 (by decide)
  · have h1 := natAbs_le_encard_inter hj (hs 0) (hs 1) (hr 0) (hr 1) ha hb
    rw [hab.encard_inter] at h1
    exact absurd h1 (by decide)

end FurtherNotions.CutComplex
