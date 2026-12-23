/-
Pushed pairs extended over a surface.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.PairsExtend
import Canon.Lemmas.Port.Manifold.PL.SingularDisc
import Canon.Lemmas.Jordan.Arc
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Pushed pairs on a surface

Pushed pairs given near a closed part of a two-dimensional complex, which is mapped elsewhere
into the disc points, extend to all of it but finitely many singular points: the complex is
subdivided into faces lying in patches, and the pairs are extended face by face, with one singular
point in a triangle.

## Main results

* `HandleCalculus.LineField.exists_pairs_complex`: the extension over faces lying in patches.
* `HandleCalculus.LineField.exists_pairs_extension`: the extension.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

section Triangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A triangle without one inner point retracts onto its rim. -/
theorem exists_retraction_rim [DecidableEq V] {a : Finset V} (ha : a.card = 3)
    (hind : AffineIndependent ℝ ((↑) : a → V)) :
    ∃ c ∈ convexHull ℝ (a : Set V), (∀ x ∈ a, c ∉ convexHull ℝ (a.erase x : Set V)) ∧
      ∃ r : V → V, ContinuousOn r (convexHull ℝ (a : Set V) \ {c}) ∧
        MapsTo r (convexHull ℝ (a : Set V) \ {c})
          (⋃ x ∈ a, convexHull ℝ (a.erase x : Set V)) ∧
        ∀ x ∈ a, ∀ z ∈ convexHull ℝ (a.erase x : Set V), r z = z := by
  classical
  let e : Fin 3 ≃ a := (finCongr ha.symm).trans a.equivFin.symm
  let p : Fin 3 → V := fun i ↦ (e i : V)
  let Φ : (Fin 3 → ℝ) → V := fun w ↦ ∑ i, w i • p i
  have hp : AffineIndependent ℝ p := hind.comp_embedding e.toEmbedding
  have hp' : Injective p := hp.injective
  have himg : ∀ x : Fin 3, ((a.erase (p x) : Finset V) : Set V) = p '' {i | i ≠ x} := by
    intro x
    ext z
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_singleton_iff, mem_image,
      mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hzx⟩
      exact ⟨e.symm ⟨z, hz⟩, fun h ↦ hzx (by simp [← h, p]), by simp [p]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(e i).2, fun h ↦ hi (hp' h)⟩
  have hΦhull : Φ '' stdSimplex ℝ (Fin 3) = convexHull ℝ (a : Set V) := by
    have hrange : (a : Set V) = range p := by
      ext z
      exact ⟨fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp [p]⟩, fun ⟨i, hi⟩ ↦ hi ▸ (e i).2⟩
    rw [hrange, convexHull_range_eq_exists_affineCombination]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Finset.univ, w, fun i _ ↦ hw.1 i, hw.2,
        by rw [Finset.affineCombination_eq_linear_combination _ _ _ hw.2]⟩
    · rintro ⟨s, w, hw0, hw1, rfl⟩
      refine ⟨fun i ↦ if i ∈ s then w i else 0, ⟨fun i ↦ ?_, by simpa using hw1⟩, ?_⟩
      · by_cases h : i ∈ s <;> simp [h, hw0]
      · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
        simp [Φ, ite_smul]
  have hΦinj : InjOn Φ (stdSimplex ℝ (Fin 3)) := by
    intro w hw w' hw' hww'
    have := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p).1 hp w w' hw.2 hw'.2
      (by rw [Finset.affineCombination_eq_linear_combination _ _ _ hw.2,
        Finset.affineCombination_eq_linear_combination _ _ _ hw'.2]; exact hww')
    exact this
  have hΦc : Continuous Φ := continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).smul continuous_const
  let k := invFunOn Φ (stdSimplex ℝ (Fin 3))
  have hkc : ContinuousOn k (convexHull ℝ (a : Set V)) := hΦhull ▸
    Jordan.continuousOn_invFunOn (isCompact_stdSimplex ℝ (Fin 3)) hΦc.continuousOn hΦinj
  have hk : ∀ z ∈ convexHull ℝ (a : Set V), k z ∈ stdSimplex ℝ (Fin 3) ∧ Φ (k z) = z :=
    fun z hz ↦ by
      obtain ⟨w, hw, rfl⟩ := hΦhull.superset hz
      rw [show k (Φ w) = w from hΦinj.leftInvOn_invFunOn hw]
      exact ⟨hw, rfl⟩
  have hzero : ∀ x : Fin 3, ∀ z ∈ convexHull ℝ (a.erase (p x) : Set V),
      z ∈ convexHull ℝ (a : Set V) ∧ k z x = 0 := by
    intro x z hz
    refine ⟨convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) hz, ?_⟩
    have hs : {i : Fin 3 | i ≠ x} = ↑(Finset.univ.erase x) := by ext i; simp
    rw [himg, hs, ← Finset.coe_image, Finset.convexHull_eq] at hz
    obtain ⟨w, hw0, hw1, hz⟩ := hz
    rw [Finset.sum_image hp'.injOn] at hw1
    have hw : (fun i ↦ if i = x then 0 else w (p i)) ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases h : i = x
        · simp [h]
        · simpa [h] using hw0 _ (Finset.mem_image_of_mem _ (by simp [h]))
      · rw [← hw1, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne']
    have hz' : Φ (fun i ↦ if i = x then 0 else w (p i)) = z := by
      rw [← hz, Finset.centerMass_eq_of_sum_1 _ _ (by rw [Finset.sum_image hp'.injOn]; exact hw1),
        Finset.sum_image hp'.injOn]
      simp [Φ, ite_smul, Finset.sum_ite, Finset.filter_ne']
    have := hΦinj.leftInvOn_invFunOn hw
    rw [hz'] at this
    simp [k, this]
  let c : V := Φ fun _ ↦ 1 / 3
  have hw0 : (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∈ stdSimplex ℝ (Fin 3) :=
    ⟨fun _ ↦ by norm_num, by simp⟩
  have hc : c ∈ convexHull ℝ (a : Set V) := hΦhull ▸ mem_image_of_mem Φ hw0
  have hkcw : k c = fun _ ↦ (1 / 3 : ℝ) := hΦinj.leftInvOn_invFunOn hw0
  have hsurj : ∀ x ∈ a, ∃ i, p i = x := fun x hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [p]⟩
  let μ : (Fin 3 → ℝ) → ℝ := fun w ↦ 1 - 3 * min (w 0) (min (w 1) (w 2))
  let ρ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w i ↦ 1 / 3 + (w i - 1 / 3) / μ w
  have hμ : ∀ z ∈ convexHull ℝ (a : Set V) \ {c}, 0 < μ (k z) := by
    intro z hz
    have h3 := (hk z hz.1).1.2
    rw [Fin.sum_univ_three] at h3
    by_contra h
    simp only [μ, sub_pos, not_lt] at h
    refine hz.2 (?_ : z = c)
    rw [← (hk z hz.1).2]
    refine congrArg Φ (funext fun i ↦ ?_)
    have h1 := min_le_left (k z 0) (min (k z 1) (k z 2))
    have h2 := (min_le_right (k z 0) _).trans (min_le_left (k z 1) (k z 2))
    have h2' := (min_le_right (k z 0) _).trans (min_le_right (k z 1) (k z 2))
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hρ : ∀ z ∈ convexHull ℝ (a : Set V) \ {c},
      ρ (k z) ∈ stdSimplex ℝ (Fin 3) ∧ ∃ i, ρ (k z) i = 0 := by
    intro z hz
    have hm := hμ z hz
    have h3 := (hk z hz.1).1.2
    rw [Fin.sum_univ_three] at h3
    obtain ⟨i, hi, hle⟩ : ∃ i, min (k z 0) (min (k z 1) (k z 2)) = k z i ∧
        ∀ j, k z i ≤ k z j := by
      rcases le_total (k z 0) (min (k z 1) (k z 2)) with h | h
      · exact ⟨0, min_eq_left h, fun j ↦ by
          fin_cases j <;> simp [h.trans (min_le_left _ _), h.trans (min_le_right _ _)]⟩
      · rcases le_total (k z 1) (k z 2) with h' | h'
        · rw [min_eq_left h'] at h
          exact ⟨1, by rw [min_eq_left h', min_eq_right h], fun j ↦ by fin_cases j <;> simp [h, h']⟩
        · rw [min_eq_right h'] at h
          exact ⟨2, by rw [min_eq_right h', min_eq_right h],
            fun j ↦ by fin_cases j <;> simp [h, h']⟩
    have hμi : μ (k z) = 1 - 3 * k z i := by simp [μ, hi]
    refine ⟨⟨fun j ↦ ?_, ?_⟩, i, ?_⟩
    · have hj := hle j
      simp only [ρ]
      rw [show (1 / 3 : ℝ) + (k z j - 1 / 3) / μ (k z) =
        (μ (k z) / 3 + (k z j - 1 / 3)) / μ (k z) by field_simp]
      exact div_nonneg (by linarith) hm.le
    · simp only [ρ, Fin.sum_univ_three]
      field_simp
      linarith
    · simp only [ρ]
      rw [hμi] at hm ⊢
      field_simp
      ring
  refine ⟨c, hc, fun x hx hcx ↦ ?_, fun z ↦ Φ (ρ (k z)), ?_, fun z hz ↦ ?_, fun x hx z hz ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hsurj x hx
    have h0 := (hzero i c hcx).2
    rw [hkcw] at h0
    norm_num at h0
  · have hkc' : ContinuousOn k (convexHull ℝ (a : Set V) \ {c}) := hkc.mono sdiff_subset
    have hki : ∀ i, ContinuousOn (fun z ↦ k z i) (convexHull ℝ (a : Set V) \ {c}) :=
      fun i ↦ (continuous_apply i).comp_continuousOn hkc'
    refine hΦc.comp_continuousOn (continuousOn_pi.2 fun i ↦ continuousOn_const.add
      (((hki i).sub continuousOn_const).div ?_ fun z hz ↦ (hμ z hz).ne'))
    have hμc : Continuous μ := by fun_prop
    exact hμc.comp_continuousOn hkc'
  · obtain ⟨hw, i, hi⟩ := hρ z hz
    refine mem_iUnion₂.2 ⟨p i, (e i).2, ?_⟩
    rw [himg]
    have hsum : Φ (ρ (k z)) = ∑ j ∈ Finset.univ.erase i, ρ (k z) j • p j := by
      simp only [Φ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, zero_smul, zero_add]
    rw [show (fun z ↦ Φ (ρ (k z))) z = Φ (ρ (k z)) from rfl, hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw.1 j) ?_
      fun j hj ↦ subset_convexHull ℝ _ ⟨j, Finset.ne_of_mem_erase hj, rfl⟩
    have h2 := hw.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, zero_add] at h2
    exact h2
  · obtain ⟨i, rfl⟩ := hsurj x hx
    obtain ⟨hza, hz0⟩ := hzero i z hz
    have h := (hk z hza).1.1
    have hmin : min (k z 0) (min (k z 1) (k z 2)) = 0 := by
      refine le_antisymm ?_ (le_min (h 0) (le_min (h 1) (h 2)))
      fin_cases i
      · exact (min_le_left _ _).trans hz0.le
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans hz0.le
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans hz0.le
    have : ρ (k z) = k z := funext fun j ↦ by simp [ρ, μ, hmin]
    show Φ (ρ (k z)) = z
    rw [this]
    exact (hk z hza).2

end Triangle

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {W X : Set E} {f : V → E} {B : Set V} {P₀ : V → ℝ → Sym2 E}
  {C : SimplicialComplex ℝ V}

/-- A face meets a family of faces, closed under subfaces and not containing it, in proper
subfaces. -/
theorem exists_ssubset_mem [DecidableEq V] {a : Finset V} (ha : a ∈ C.faces)
    {F : Set (Finset V)} (hF : F ⊆ C.faces)
    (hdown : ∀ t ∈ F, ∀ u ⊆ t, u.Nonempty → u ∈ F) (haF : a ∉ F) {z : V}
    (hz : z ∈ convexHull ℝ (a : Set V)) {t : Finset V} (ht : t ∈ F)
    (hzt : z ∈ convexHull ℝ (t : Set V)) :
    ∃ x ∈ a, z ∈ convexHull ℝ (a.erase x : Set V) ∧ x ∉ t := by
  obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 fun h ↦
    haF (hdown t ht a h (C.nonempty_of_mem_faces ha))
  refine ⟨x, hx, convexHull_mono ?_ (C.inter_subset_convexHull ha (hF ht) ⟨hz, hzt⟩), hxt⟩
  rintro w ⟨hwa, hwt⟩
  exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h ↦ hxt (h ▸ hwt), hwa⟩)

/-- Pushed pairs on a family of faces extend over the other faces, each lying in a patch, with
finitely many singular points, none on an edge. -/
theorem exists_pairs_complex (hC : C.faces.Finite) (hcard : ∀ t ∈ C.faces, t.card ≤ 3)
    (hXW : X ⊆ W) (hf : ContinuousOn f C.space) {F₀ : Set (Finset V)} (hF₀ : F₀ ⊆ C.faces)
    (hdown : ∀ t ∈ F₀, ∀ u ⊆ t, u.Nonempty → u ∈ F₀)
    (hpatch : ∀ t ∈ C.faces, t ∉ F₀ → Disjoint (convexHull ℝ (t : Set V)) B ∧
      ∃ g O, IsPatch W X g O ∧ MapsTo f (convexHull ℝ (t : Set V)) (O ∩ X))
    (h₀ : ∀ y ∈ ⋃ t ∈ F₀, convexHull ℝ (t : Set V), y ∉ B →
      HasPairs W X f (⋃ t ∈ F₀, convexHull ℝ (t : Set V)) P₀ y) :
    ∃ (P : V → ℝ → Sym2 E) (S : Finset V), EqOn P P₀ (⋃ t ∈ F₀, convexHull ℝ (t : Set V)) ∧
      ↑S ⊆ C.space \ (B ∪ ⋃ t ∈ F₀, convexHull ℝ (t : Set V)) ∧
      (∀ z ∈ S, ∀ t ∈ C.faces, t.card ≤ 2 → z ∉ convexHull ℝ (t : Set V)) ∧
        ∀ y ∈ C.space, y ∉ B → y ∉ S → HasPairs W X f C.space P y := by
  classical
  have hfin : (C.faces \ F₀).Finite := hC.subset sdiff_subset
  have hclosed : ∀ F : Set (Finset V), F ⊆ C.faces →
      IsClosed (⋃ t ∈ F, convexHull ℝ (t : Set V)) := fun F hF ↦
    (hC.subset hF).isClosed_biUnion fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
  suffices key : ∀ L : Finset (Finset V), ↑L ⊆ C.faces \ F₀ →
      (∀ t ∈ F₀ ∪ ↑L, ∀ u ⊆ t, u.Nonempty → u ∈ F₀ ∪ (↑L : Set (Finset V))) →
      ∃ (P : V → ℝ → Sym2 E) (S : Finset V),
        EqOn P P₀ (⋃ t ∈ F₀, convexHull ℝ (t : Set V)) ∧
        ↑S ⊆ C.space \ (B ∪ ⋃ t ∈ F₀, convexHull ℝ (t : Set V)) ∧
        (∀ z ∈ S, ∀ t ∈ C.faces, t.card ≤ 2 → z ∉ convexHull ℝ (t : Set V)) ∧
        ∀ y ∈ ⋃ t ∈ F₀ ∪ ↑L, convexHull ℝ (t : Set V), y ∉ B ∪ ↑S →
          HasPairs W X f (⋃ t ∈ F₀ ∪ ↑L, convexHull ℝ (t : Set V)) P y by
    have hall : F₀ ∪ ↑hfin.toFinset = C.faces := by
      rw [hfin.coe_toFinset, union_sdiff_cancel hF₀]
    obtain ⟨P, S, hP, hS, hS2, h⟩ := key hfin.toFinset (by simp) fun t ht u hu hne ↦ by
      rw [hall] at ht ⊢
      exact C.down_closed ht hu hne
    rw [hall, show ⋃ t ∈ C.faces, convexHull ℝ (t : Set V) = C.space from rfl] at h
    exact ⟨P, S, hP, hS, hS2, fun y hy hyB hyS ↦ h y hy fun hy' ↦ hy'.elim hyB hyS⟩
  intro L
  induction L using Finset.induction_on_max_value (fun t : Finset V ↦ t.card) with
  | empty =>
    refine fun _ _ ↦ ⟨P₀, ∅, eqOn_refl _ _, by simp, by simp, fun y hy hyS ↦ ?_⟩
    simp only [Finset.coe_empty, union_empty] at hy hyS ⊢
    exact h₀ y hy hyS
  | insert a s has hmax ih =>
  intro hL hdn
  simp only [Finset.coe_insert, insert_subset_iff] at hL
  obtain ⟨⟨ha, haF₀⟩, hs⟩ := hL
  set F : Set (Finset V) := F₀ ∪ ↑s with hFdef
  have hFC : F ⊆ C.faces := union_subset hF₀ (hs.trans sdiff_subset)
  have hFd : ∀ t ∈ F, ∀ u ⊆ t, u.Nonempty → u ∈ F := by
    rintro t (ht | ht) u hu hne
    · exact Or.inl (hdown t ht u hu hne)
    · rcases hdn t (Or.inr (Finset.mem_coe.2 (Finset.mem_insert_of_mem ht))) u hu hne with h | h
      · exact Or.inl h
      · rcases Finset.mem_insert.1 h with rfl | h
        · have hle := hmax t ht
          exact absurd (Finset.eq_of_subset_of_card_le hu hle ▸ ht) has
        · exact Or.inr h
  have haF : a ∉ F := by rintro (h | h) <;> [exact haF₀ h; exact has h]
  obtain ⟨P, S, hP, hSsub, hS2, hPS⟩ := ih hs hFd
  have hins : F₀ ∪ (↑(insert a s) : Set (Finset V)) = insert a F := by
    rw [Finset.coe_insert, union_insert]
  rw [hins, biUnion_insert]
  set K : Set V := ⋃ t ∈ F, convexHull ℝ (t : Set V) with hKdef
  have hK : IsClosed K := hclosed F hFC
  have hK₀ : (⋃ t ∈ F₀, convexHull ℝ (t : Set V)) ⊆ K :=
    biUnion_subset_biUnion_left subset_union_left
  obtain ⟨haB, g, O, hg, hfa⟩ := hpatch a ha haF₀
  have hfc : ContinuousOn f (convexHull ℝ (a : Set V)) := hf.mono (C.convexHull_subset_space ha)
  have hsub : ∀ x ∈ a, 2 ≤ a.card → convexHull ℝ (a.erase x : Set V) ⊆ K := by
    intro x hx h2
    have hne : (a.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
    have hmem := hdn a (Or.inr (Finset.mem_coe.2 (Finset.mem_insert_self a s))) _
      (Finset.erase_subset x a) hne
    rw [hins] at hmem
    rcases hmem with h | h
    · exact absurd (h.symm.subset hx) (Finset.notMem_erase x a)
    · exact subset_biUnion_of_mem (u := fun t : Finset V ↦ convexHull ℝ (t : Set V)) h
  have hmeet : ∀ z ∈ K, z ∈ convexHull ℝ (a : Set V) →
      ∃ x ∈ a, z ∈ convexHull ℝ (a.erase x : Set V) := fun z hz hza ↦ by
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
    obtain ⟨x, hx, hzx, -⟩ := exists_ssubset_mem ha hFC hFd haF hza ht hzt
    exact ⟨x, hx, hzx⟩
  have havoid : ∀ z ∈ K, z ∈ convexHull ℝ (a : Set V) → z ∉ B ∪ ↑S := by
    intro z hz hza
    obtain ⟨x, hx, hzx⟩ := hmeet z hz hza
    rintro (hzB | hzS)
    · exact disjoint_left.1 haB hza hzB
    · refine hS2 z hzS _ (C.down_closed ha (Finset.erase_subset x a) ?_) ?_ hzx
      · exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨z, hzx⟩)
      · have := hcard a ha
        rw [Finset.card_erase_of_mem hx]; omega
  have hpos := (C.nonempty_of_mem_faces ha).card_pos
  obtain h1 | h2 | h3 : a.card = 1 ∨ a.card = 2 ∨ a.card = 3 := by
    have := hcard a ha; omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    have hvK : v ∉ K := fun hv ↦ by
      obtain ⟨x, hx, hvx⟩ := hmeet v hv (subset_convexHull ℝ _ (by simp))
      obtain rfl := Finset.mem_singleton.1 hx
      simp at hvx
    obtain ⟨P', hPP, h'⟩ := exists_pairs_point hg hXW hK hvK
      (hfa (subset_convexHull ℝ _ (by simp))) hPS
    refine ⟨P', S, fun z hz ↦ (hPP (hK₀ hz)).trans (hP hz), hSsub, hS2, fun y hy hyS ↦ ?_⟩
    simp only [Finset.coe_singleton, convexHull_singleton, singleton_union] at hy ⊢
    exact h' y hy hyS
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h2
    simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hfc hfa hmeet havoid ⊢
    have huK : u ∈ K := hsub v (by simp) (by rw [h2]) (subset_convexHull ℝ _ (by simp [huv]))
    have hvK : v ∈ K := hsub u (by simp) (by rw [h2]) (subset_convexHull ℝ _ (by simp [huv.symm]))
    have hKT : K ∩ segment ℝ u v = {u, v} := by
      refine Subset.antisymm (fun z hz ↦ ?_) ?_
      · obtain ⟨x, hx, hzx⟩ := hmeet z hz.1 hz.2
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [Finset.erase_insert (by simpa using huv), Finset.coe_singleton,
            convexHull_singleton] at hzx
          exact Or.inr hzx
        · obtain rfl := Finset.mem_singleton.1 hx
          rw [Finset.pair_comm, Finset.erase_insert (by simpa using huv.symm),
            Finset.coe_singleton, convexHull_singleton] at hzx
          exact Or.inl hzx
      · rintro z (rfl | rfl)
        exacts [⟨huK, left_mem_segment _ _ _⟩, ⟨hvK, right_mem_segment _ _ _⟩]
    obtain ⟨P', hPP, h'⟩ := exists_pairs_segment hg hXW hK huv hKT hfc hfa
      (havoid u huK (left_mem_segment _ _ _)) (havoid v hvK (right_mem_segment _ _ _)) hPS
    refine ⟨P', S, fun z hz ↦ (hPP (hK₀ hz)).trans (hP hz), hSsub, hS2, fun y hy hyS ↦ ?_⟩
    rw [union_comm] at hy ⊢
    exact h' y hy hyS
  · obtain ⟨c, hc, hcne, r, hr, hrm, hrid⟩ := exists_retraction_rim h3 (C.indep ha)
    have hcK : c ∉ K := fun h ↦ by
      obtain ⟨x, hx, hcx⟩ := hmeet c h hc
      exact hcne x hx hcx
    have hrm' : MapsTo r (convexHull ℝ (a : Set V) \ {c}) (K ∩ convexHull ℝ (a : Set V)) :=
      fun z hz ↦ by
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hrm hz)
        exact ⟨hsub x hx (by omega) hzx,
          convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) hzx⟩
    obtain ⟨P', hPP, h'⟩ := exists_pairs_retract hg hXW hK (a.finite_toSet.isClosed_convexHull ℝ)
      hfc hfa hr hrm' (fun z hz ↦ by
        obtain ⟨x, hx, hzx⟩ := hmeet z hz.1 hz.2
        exact hrid x hx z hzx) (fun z hz ↦ havoid z hz.1 hz.2) hPS
    refine ⟨P', insert c S, fun z hz ↦ (hPP (hK₀ hz)).trans (hP hz), ?_, ?_, fun y hy hyS ↦ ?_⟩
    · rw [Finset.coe_insert, insert_subset_iff]
      refine ⟨⟨C.convexHull_subset_space ha hc, ?_⟩, hSsub⟩
      rintro (hcB | hcK₀)
      exacts [disjoint_left.1 haB hc hcB, hcK (hK₀ hcK₀)]
    · intro z hz t ht ht2
      rcases Finset.mem_insert.1 hz with rfl | hz
      · intro hzt
        obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 fun h ↦
          absurd (Finset.card_le_card h) (by omega : ¬a.card ≤ t.card)
        refine hcne x hx (convexHull_mono ?_ (C.inter_subset_convexHull ha ht ⟨hc, hzt⟩))
        rintro w ⟨hwa, hwt⟩
        exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h ↦ hxt (h ▸ hwt), hwa⟩)
      · exact hS2 z hz t ht ht2
    · rw [union_comm] at hy ⊢
      rw [Finset.coe_insert] at hyS
      exact h' y hy (fun h ↦ hyS (h.imp id Or.inr)) fun h ↦ hyS (Or.inr (Or.inl h))

/-- Pushed pairs near a closed part of a two-dimensional complex that is mapped elsewhere into the
disc points extend over the complex, away from finitely many points. -/
theorem exists_pairs_extension [FiniteDimensional ℝ V] (hX : IsFlatSimpleSubpolyhedron X W)
    (hC : C.faces.Finite) (hcard : ∀ t ∈ C.faces, t.card ≤ 3) (hXW : X ⊆ W)
    (hf : ContinuousOn f C.space) (hfX : MapsTo f (C.space \ B) (discPoints X))
    (hB : IsClosed B) (hBC : B ⊆ C.space) {U : Set V} (hU : IsOpen U) (hBU : B ⊆ U)
    (h₀ : ∀ y ∈ C.space ∩ U, y ∉ B → HasPairs W X f C.space P₀ y) :
    ∃ (P : V → ℝ → Sym2 E) (S : Finset V), ↑S ⊆ C.space \ B ∧
      (∀ y ∈ B, ∀ᶠ z in 𝓝[C.space] y, P z = P₀ z) ∧
        ∀ y ∈ C.space, y ∉ B → y ∉ S → HasPairs W X f C.space P y := by
  classical
  have hcpt : IsCompact C.space :=
    hC.isCompact_biUnion fun t _ ↦ t.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨η, hη, hηU⟩ := (hcpt.of_isClosed_subset hB hBC).exists_thickening_subset_open hU hBU
  have hR : IsCompact (C.space \ Metric.thickening (η / 2) B) :=
    hcpt.diff Metric.isOpen_thickening
  have hpt : ∀ y : ↥(C.space \ Metric.thickening (η / 2) B), ∃ O : Set V, IsOpen O ∧ ↑y ∈ O ∧
      ∃ g O', IsPatch W X g O' ∧ MapsTo f (C.space ∩ O) O' := by
    rintro ⟨y, hy, hyB⟩
    obtain ⟨g, O', hg, hyO⟩ := exists_isPatch hX
      (hfX ⟨hy, fun h ↦ hyB (Metric.self_subset_thickening (half_pos hη) B h)⟩)
    obtain ⟨O, hO, hOpre⟩ := continuousOn_iff'.1 hf O' hg.isOpen
    have hyO' : y ∈ O := (hOpre.subset ⟨hyO, hy⟩).1
    exact ⟨O, hO, hyO', g, O', hg, fun z hz ↦ (hOpre.superset ⟨hz.2, hz.1⟩).1⟩
  choose O hO hmemO gO OO hgO hfO using hpt
  obtain ⟨δ, hδ, hδO⟩ := lebesgue_number_lemma_of_metric hR hO
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hmemO _⟩
  obtain ⟨C', hC', hsub, hmesh⟩ := Port.exists_isSubdivision_dist_le hC
    (lt_min (half_pos (half_pos hη)) (half_pos hδ))
  have hcard' : ∀ t ∈ C'.faces, t.card ≤ 3 := fun t ht ↦ by
    obtain ⟨s, hs, hts⟩ := hsub.exists_face t ht
    exact ((C'.indep ht).card_le_card_of_subset_affineSpan
      (hts.trans (convexHull_subset_affineSpan _))).trans (hcard s hs)
  let F₀ : Set (Finset V) := {t ∈ C'.faces | convexHull ℝ (t : Set V) ⊆ U}
  have hK₀ : ⋃ t ∈ F₀, convexHull ℝ (t : Set V) ⊆ C.space ∩ U :=
    iUnion₂_subset fun t ht ↦ subset_inter (hsub.space_eq ▸ C'.convexHull_subset_space ht.1) ht.2
  have hp : ∀ t ∈ C'.faces, t ∉ F₀ → Disjoint (convexHull ℝ (t : Set V)) B ∧
      ∃ g O, IsPatch W X g O ∧ MapsTo f (convexHull ℝ (t : Set V)) (O ∩ X) := by
    intro t ht htF
    obtain ⟨w, hw, hwU⟩ := not_subset.1 fun h ↦ htF ⟨ht, h⟩
    have hwC : w ∈ C.space := hsub.space_eq ▸ C'.convexHull_subset_space ht hw
    have hdisj : Disjoint (convexHull ℝ (t : Set V)) B := disjoint_left.2 fun z hz hzB ↦
      hwU (hηU (Metric.mem_thickening_iff.2 ⟨z, hzB,
        ((hmesh t ht w hw z hz).trans (min_le_left _ _)).trans_lt (by linarith)⟩))
    obtain ⟨i, hi⟩ := hδO w ⟨hwC, fun h ↦
      hwU (hηU (Metric.thickening_mono (by linarith) B h))⟩
    refine ⟨hdisj, gO i, OO i, hgO i, fun z hz ↦ ?_⟩
    have hzC : z ∈ C.space := hsub.space_eq ▸ C'.convexHull_subset_space ht hz
    refine ⟨hfO i ⟨hzC, hi (Metric.mem_ball.2 ?_)⟩,
      (hfX ⟨hzC, disjoint_left.1 hdisj hz⟩).1⟩
    exact ((hmesh t ht z hz w hw).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have h₀' : ∀ y ∈ ⋃ t ∈ F₀, convexHull ℝ (t : Set V), y ∉ B →
      HasPairs W X f (⋃ t ∈ F₀, convexHull ℝ (t : Set V)) P₀ y := by
    intro y hy hyB
    obtain ⟨hyC, hyU⟩ := hK₀ hy
    obtain ⟨N, hN, h⟩ := h₀ y ⟨hyC, hyU⟩ hyB
    exact ⟨N, nhdsWithin_mono y (hK₀.trans inter_subset_left) hN, h⟩
  obtain ⟨P, S, hP, hS, -, h⟩ := exists_pairs_complex (C := C') (B := B) (P₀ := P₀) hC' hcard' hXW
    (hsub.space_eq.symm ▸ hf) (F₀ := F₀) (fun t ht ↦ ht.1)
    (fun t ht u hu hne ↦ ⟨C'.down_closed ht.1 hu hne,
      (convexHull_mono (Finset.coe_subset.2 hu)).trans ht.2⟩) hp h₀'
  rw [hsub.space_eq] at hS h
  refine ⟨P, S, fun z hz ↦ ⟨(hS hz).1, fun hzB ↦ (hS hz).2 (Or.inl hzB)⟩,
    fun y hy ↦ eventually_nhdsWithin_iff.2 ?_, h⟩
  filter_upwards [Metric.ball_mem_nhds y (half_pos hη)] with z hz hzC
  refine hP ?_
  rw [← hsub.space_eq] at hzC
  obtain ⟨t, ht, hzt⟩ := mem_space_iff.1 hzC
  refine mem_iUnion₂.2 ⟨t, ⟨ht, fun w hw ↦ hηU ?_⟩, hzt⟩
  refine Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩
  linarith [dist_triangle w z y, (hmesh t ht w hw z hzt).trans (min_le_left _ _),
    Metric.mem_ball.1 hz]

end HandleCalculus.LineField

end
