/-
Replacing the sector blocks of a chart at the surface.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.LocallyTrisected
import Canon.Lemmas.HandleCalculus.AdaptedBall.Moves
import Canon.Lemmas.Manifold.SphereBall
import Canon.Manifold.Orientation.Sphere

/-!
# Replacing the sector blocks of a chart

Read by an embedding onto the sphere without the centre of a negative chart, the pieces of a
triple of the sphere can be put in the place of the sector blocks of a positive chart of another
triple; this is the sum along the two charts.

## Main results

* `HandleCalculus.localReplace`: the replacement.
* `HandleCalculus.exists_sumData_localReplace`: replacements are sums.
-/

open Set Function Metric Filter Manifold Module Topology
open scoped Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

/-- The standard orientation of the vector space `ℝ⁴`. -/
def stdOrientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :=
  _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

variable {M : Type*}

/-- The sets obtained from `T` by putting the sets `Q` in place of the blocks of the chart `φ`. -/
def localReplace (T : Fin 3 → Set M) (φ : EuclideanSpace ℝ (Fin 4) → M)
    (Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))) (c : Fin 3) : Set M :=
  (T c \ range φ) ∪ φ '' Q c

theorem apply_mem_localReplace_iff {T : Fin 3 → Set M} {φ : EuclideanSpace ℝ (Fin 4) → M}
    (hφ : Injective φ) {Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))} {c : Fin 3}
    (z : EuclideanSpace ℝ (Fin 4)) : φ z ∈ localReplace T φ Q c ↔ z ∈ Q c := by
  simp [localReplace, hφ.mem_set_image]

theorem mem_localReplace_iff_of_notMem {T : Fin 3 → Set M} {φ : EuclideanSpace ℝ (Fin 4) → M}
    {Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))} {c : Fin 3} {x : M} (hx : x ∉ range φ) :
    x ∈ localReplace T φ Q c ↔ x ∈ T c := by
  refine ⟨fun h => h.elim And.left fun h => absurd (image_subset_range _ _ h) hx,
    fun h => Or.inl ⟨h, hx⟩⟩

/-- Replacements in disjoint charts commute. -/
theorem localReplace_comm {T : Fin 3 → Set M} {φ φ' : EuclideanSpace ℝ (Fin 4) → M}
    (Q Q' : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))) (hd : Disjoint (range φ) (range φ')) :
    localReplace (localReplace T φ Q) φ' Q' = localReplace (localReplace T φ' Q') φ Q := by
  funext c
  ext x
  by_cases hx : x ∈ range φ
  · have hx' : x ∉ range φ' := disjoint_left.1 hd hx
    obtain ⟨z, rfl⟩ := hx
    rw [mem_localReplace_iff_of_notMem hx']
    simp only [localReplace, mem_union, Set.mem_sdiff, mem_range_self, not_true, and_false]
  · rw [mem_localReplace_iff_of_notMem (T := localReplace T φ' Q') hx]
    simp only [localReplace, mem_union, Set.mem_sdiff]
    exact ⟨fun h => h.imp_left fun h =>
      ⟨(h.1.resolve_right fun h => hx (image_subset_range _ _ h)).1,
        h.2⟩, fun h => h.imp_left fun h => ⟨Or.inl ⟨h.1, hx⟩, h.2⟩⟩

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A chart away from a replacement is a chart after it. -/
theorem IsTrisectionChart.localReplace {T : Fin 3 → Set M} {φ φ' : EuclideanSpace ℝ (Fin 4) → M}
    {Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))} (hφ' : IsTrisectionChart T φ')
    (hd : Disjoint (range φ) (range φ')) : IsTrisectionChart (localReplace T φ Q) φ' :=
  ⟨hφ'.1, hφ'.2.1, fun c => by
    ext z
    exact (mem_localReplace_iff_of_notMem (disjoint_right.1 hd (mem_range_self z))).trans
      (Set.ext_iff.1 (hφ'.2.2 c) z)⟩

/-- The embedding onto the complement of the centre of a negative chart preserves orientation. -/
theorem preserves_complementEmbedding
    {ψ K : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hψ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ψ)
    (hψo : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Reverses
      (Manifold.sphereOrientation 4) ψ)
    (hK : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ K) (hKψ : ∀ z, 1 < ‖z‖ → K z = ψ (inv₄ z)) :
    (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves
      (Manifold.sphereOrientation 4) K := by
  let z₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 2
  have hz₀ : 1 < ‖z₀‖ := by simp [z₀]
  have hev : ψ ∘ inv₄ =ᶠ[𝓝 z₀] K :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz₀) fun z hz =>
      (hKψ z hz).symm
  have h0 : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).PreservesAt
      (Manifold.sphereOrientation 4) K z₀ := by
    have h1 := Manifold.Orientation.PreservesAt.comp_inversion
      (norm_pos_iff.1 (zero_lt_one.trans hz₀)) (hψo (inv₄ z₀))
      ((hψ _).contMDiffAt.mdifferentiableAt (by simp))
    rw [Manifold.Orientation.neg_neg] at h1
    exact h1.congr_of_eventuallyEq hev
  exact fun z => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun w _ => hK w) (mem_univ _) (mem_univ z)

/-- Two ball charts of the sphere about antipodal points which are matched by the inversion, the
one about `v` reversing the orientation. -/
theorem exists_matched_sphereBalls (v : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    ∃ σ κ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ σ ∧ Injective σ ∧
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves
        (-Manifold.sphereOrientation 4) σ ∧ σ 0 = v ∧ range σ = {-v}ᶜ ∧
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ κ ∧ Injective κ ∧ range κ = {v}ᶜ ∧
      ∀ x, x ≠ 0 → κ x = σ (inv₄ x) := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨oE, h⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (Manifold.isLocalDiffeomorph_sphereBall' (n := 4) v) (-Manifold.sphereOrientation 4)
  rcases _root_.Orientation.eq_or_eq_neg stdOrientation oE (Fintype.card_fin _) with e | e
  · exact ⟨_, _, Manifold.isLocalDiffeomorph_sphereBall' v, Manifold.injective_sphereBall' v,
      e ▸ h, Manifold.sphereBall'_zero v, Manifold.range_sphereBall' v,
      Manifold.isLocalDiffeomorph_sphereBall v, Manifold.injective_sphereBall v,
      Manifold.range_sphereBall v,
      fun x hx => Manifold.sphereBall_eq_sphereBall'_inversion v hx⟩
  · refine ⟨Manifold.sphereBall' v ∘ reflect, Manifold.sphereBall v ∘ reflect,
      fun x => IsLocalDiffeomorphAt.comp _ _
        (reflect.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x)
        (Manifold.isLocalDiffeomorph_sphereBall' v _),
      (Manifold.injective_sphereBall' v).comp reflect.injective,
      e ▸ preserves_comp_reflect (Manifold.isLocalDiffeomorph_sphereBall' v) h,
      by simp [Manifold.sphereBall'_zero],
      by rw [range_comp, reflect.surjective.range_eq, image_univ, Manifold.range_sphereBall'],
      fun x => IsLocalDiffeomorphAt.comp _ _
        (reflect.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x)
        (Manifold.isLocalDiffeomorph_sphereBall v _),
      (Manifold.injective_sphereBall v).comp reflect.injective,
      by rw [range_comp, reflect.surjective.range_eq, image_univ, Manifold.range_sphereBall],
      fun x hx => ?_⟩
    rw [comp_apply, comp_apply, ← inv₄_reflect]
    exact Manifold.sphereBall_eq_sphereBall'_inversion v
      fun e => hx (reflect.injective (by simpa using e))

variable [T2Space M] {o : Manifold.Orientation (𝓡 4) M} {T T' : Fin 3 → Set M}

open Classical in
/-- The replacement of the blocks read by an embedding onto the complement of the centre of a
negative chart is the sum along the two charts. -/
theorem exists_sumData_localReplace
    {T₀ : Fin 3 → Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
    {φ : EuclideanSpace ℝ (Fin 4) → M}
    {ψ K : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hφ : IsTrisectionChart T φ) (hψ : IsTrisectionChart T₀ ψ)
    (hφo : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves o φ)
    (hψo : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Reverses
      (Manifold.sphereOrientation 4) ψ)
    (hK : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ K) (hKi : Injective K) (hKr : range K = {ψ 0}ᶜ)
    (hKψ : ∀ z, 1 < ‖z‖ → K z = ψ (inv₄ z)) :
    ∃ j j₀, IsSumData o (Manifold.sphereOrientation 4) T T₀
      (localReplace T φ fun c => K ⁻¹' T₀ c) φ ψ j j₀ ∧
      (∀ x, x ∉ range φ → j x = x) ∧ ∀ z, j₀ (K z) = φ z := by
  let L := invFunOn K univ
  have hL : ∀ z, L (K z) = z := fun z => hKi.injOn.leftInvOn_invFunOn (mem_univ z)
  have hsurj : ∀ y, y ≠ ψ 0 → ∃ z, K z = y := fun y hy => (hKr.symm.subset hy : y ∈ range K)
  have hψne : ∀ {z}, z ≠ 0 → ψ (inv₄ z) ≠ ψ 0 := fun hz e => inv₄_ne_zero hz (hψ.1.injective e)
  have hKne : ∀ z, K z ≠ ψ 0 := fun z => hKr.subset (mem_range_self z)
  let h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z => L (ψ (inv₄ z))
  have hh : ∀ {z}, z ≠ 0 → K (h z) = ψ (inv₄ z) := fun {z} hz => by
    obtain ⟨w, hw⟩ := hsurj _ (hψne hz)
    simp only [h, ← hw, hL]
  let j : M → M := fun x => if x ∈ range φ then φ (h (invFunOn φ univ x)) else x
  let j₀ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → M := fun y => φ (L y)
  have hjφ : ∀ z, j (φ z) = φ (h z) := fun z => by
    simp only [j, if_pos (mem_range_self z), hφ.injective.injOn.leftInvOn_invFunOn (mem_univ z)]
  have hjout : ∀ x, x ∉ range φ → j x = x := fun x hx => if_neg hx
  have hj₀ : ∀ z, j₀ (K z) = φ z := fun z => congrArg φ (hL z)
  have hfar : ∀ x ∉ φ '' closedBall 0 1, j x = x := fun x hx => by
    by_cases hr : x ∈ range φ
    · obtain ⟨z, rfl⟩ := hr
      have hz : 1 < ‖z‖ := lt_of_not_ge fun hle => hx ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩
      rw [hjφ, show h z = z by simp only [h]; rw [← hKψ z hz, hL]]
    · exact hjout x hr
  have hKo := preserves_complementEmbedding hψ.2.1 hψo hK hKψ
  have hs₀ : ∀ z, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j₀ (K z) ∧
      (Manifold.sphereOrientation 4).PreservesAt o j₀ (K z) := fun z => by
    have hev : φ =ᶠ[𝓝 z] j₀ ∘ K := Eventually.of_forall fun w => (hj₀ w).symm
    have h1 := Manifold.isLocalDiffeomorphAt_of_comp_right (hK z)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hφ.2.1 z) hev)
    exact ⟨h1, Manifold.Orientation.PreservesAt.of_comp_right (hKo z)
      ((hφo z).congr_of_eventuallyEq hev) (h1.contMDiffAt.mdifferentiableAt (by simp))
      ((hK z).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hs : ∀ x, x ≠ φ 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x ∧ o.PreservesAt o j x := by
    intro x hx
    by_cases hr : x ∈ range φ
    · obtain ⟨z, rfl⟩ := hr
      have hz : z ≠ 0 := fun e => hx (congrArg φ e)
      have hev : (j₀ ∘ ψ) ∘ inv₄ =ᶠ[𝓝 z] j ∘ φ :=
        Eventually.of_forall fun w => (hjφ w).symm
      obtain ⟨hl₀, ho₀⟩ := hh hz ▸ hs₀ (h z)
      have hg : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (j₀ ∘ ψ) (inv₄ z) :=
        IsLocalDiffeomorphAt.comp _ _ (hψ.2.1 _) hl₀
      have hcomp := Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp _ _ (BordismB.isLocalDiffeomorphAt_inversion_zero hz) hg) hev
      have hl := Manifold.isLocalDiffeomorphAt_of_comp_right (hφ.2.1 z) hcomp
      have hgo : (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).PreservesAt (-o) (j₀ ∘ ψ)
          (inv₄ z) :=
        ho₀.neg.comp (hψo (inv₄ z)) (hl₀.contMDiffAt.mdifferentiableAt (by simp))
          ((hψ.2.1 _).contMDiffAt.mdifferentiableAt (by simp))
      have hco := hgo.comp_inversion hz (hg.contMDiffAt.mdifferentiableAt (by simp))
      rw [Manifold.Orientation.neg_neg] at hco
      exact ⟨hl, Manifold.Orientation.PreservesAt.of_comp_right (hφo z)
        (hco.congr_of_eventuallyEq hev)
        (hl.contMDiffAt.mdifferentiableAt (by simp))
        ((hφ.2.1 z).contMDiffAt.mdifferentiableAt (by simp))⟩
    · have hout : x ∉ φ '' closedBall 0 1 := fun h => hr (image_subset_range _ _ h)
      have hev : id =ᶠ[𝓝 x] j :=
        eventually_of_mem (((isCompact_closedBall _ _).image hφ.1.continuous).isClosed.isOpen_compl
          |>.mem_nhds hout) fun y hy => (hfar y hy).symm
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((Diffeomorph.refl (𝓡 4) M ∞).isLocalDiffeomorph x) hev,
        (o.preservesAt_id x).congr_of_eventuallyEq hev⟩
  refine ⟨j, j₀, ⟨hφ, hψ, ⟨_, hφo, hψo⟩, fun x => (hs x.1 x.2).1, ?_, fun y => ?_, ?_,
    fun x hx => (hs x hx).2, fun y hy => ?_, ?_, ?_, fun z hz => ?_, fun c => ?_⟩, hjout, hj₀⟩
  · intro a ha b hb e
    by_cases har : a ∈ range φ <;> by_cases hbr : b ∈ range φ
    · obtain ⟨u, rfl⟩ := har
      obtain ⟨w, rfl⟩ := hbr
      rw [hjφ, hjφ] at e
      have hu : u ≠ 0 := fun e => ha (congrArg φ e)
      have hw : w ≠ 0 := fun e => hb (congrArg φ e)
      have e' := congrArg K (hφ.1.injective e)
      rw [hh hu, hh hw] at e'
      rw [← inv₄_inv₄ u, hψ.1.injective e', inv₄_inv₄]
    · obtain ⟨u, rfl⟩ := har
      rw [hjφ, hjout b hbr] at e
      exact absurd (e ▸ mem_range_self (h u)) hbr
    · obtain ⟨w, rfl⟩ := hbr
      rw [hjφ, hjout a har] at e
      exact absurd (e.symm ▸ mem_range_self (h w)) har
    · rwa [hjout a har, hjout b hbr] at e
  · obtain ⟨z, hz⟩ := hsurj y.1 y.2
    exact hz ▸ (hs₀ z).1
  · intro a ha b hb e
    obtain ⟨u, rfl⟩ := hsurj a ha
    obtain ⟨w, rfl⟩ := hsurj b hb
    rw [hj₀, hj₀] at e
    rw [hφ.1.injective e]
  · obtain ⟨z, rfl⟩ := hsurj y hy
    exact (hs₀ z).2
  · refine eq_univ_of_forall fun x => ?_
    by_cases hr : x ∈ range φ
    · obtain ⟨z, rfl⟩ := hr
      exact Or.inr ⟨K z, hKne z, hj₀ z⟩
    · exact Or.inl ⟨x, fun e => hr (e ▸ mem_range_self 0), hjout x hr⟩
  · ext x
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, y, -, e⟩
      by_cases har : a ∈ range φ
      · obtain ⟨u, rfl⟩ := har
        exact ⟨φ u, ⟨u, fun e => ha (congrArg φ e), rfl⟩, rfl⟩
      · exact absurd (hjout a har ▸ e ▸ mem_range_self (L y)) har
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨⟨φ u, fun e => hu (hφ.1.injective e), rfl⟩, ψ (inv₄ u), hψne hu, (hjφ u).symm⟩
  · exact hjφ z
  · ext x
    constructor
    · rintro (⟨hx, hr⟩ | ⟨w, hw, rfl⟩)
      · exact Or.inl ⟨x, ⟨hx, fun e => hr (e ▸ mem_range_self 0)⟩, hjout x hr⟩
      · exact Or.inr ⟨K w, ⟨hw, hKne w⟩, hj₀ w⟩
    · rintro (⟨a, ⟨ha, ha0⟩, rfl⟩ | ⟨y, ⟨hy, hy0⟩, rfl⟩)
      · by_cases har : a ∈ range φ
        · obtain ⟨u, rfl⟩ := har
          have hu : u ≠ 0 := fun e => ha0 (congrArg φ e)
          refine Or.inr ⟨h u, ?_, (hjφ u).symm⟩
          show K (h u) ∈ T₀ c
          rw [hh hu]
          exact (Set.ext_iff.1 (hψ.2.2 c) _).2
            ((inv₄_mem_sectorBlock_iff hu).2 ((Set.ext_iff.1 (hφ.2.2 c) u).1 ha))
        · exact Or.inl ⟨(hjout a har).symm ▸ ha, (hjout a har).symm ▸ har⟩
      · obtain ⟨w, rfl⟩ := hsurj y hy0
        exact Or.inr ⟨w, hy, (hj₀ w).symm⟩

end HandleCalculus
