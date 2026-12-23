/-
The subgroup of the knot group carried by a tubular neighbourhood does not depend on it.
-/
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.Knot.OpenTubeMeridian

/-!
# The peripheral subgroup of a tube

An open tube around a subset `K` of a space `M` is an open embedding of `S¹ × ℂ` into `M` that maps
the core `S¹ × {0}` onto `K`.  The part of the tube off the core gives a subgroup of the fundamental
group of the complement of `K`.  Two tubes around the same subset give the same subgroup, up to the
choice of a path between the base points.

## Main results

* `Published2.OpenTube.peripheralSubgroup_le_of_homotopy`: a motion of a subset that keeps the base
  point does not leave the subgroup.
* `Published2.OpenTube.exists_path_peripheralSubgroup_eq`: the comparison of two tubes.
-/

open Set Topology FundamentalGroup
open scoped unitInterval

namespace Published2.OpenTube

/-- If the inclusion of the subset `A` can be deformed to a map into the subset `B` so that the
point `a` does not move, then the subgroup carried by `A` at `a` lies in that carried by `B`. -/
theorem peripheralSubgroup_le_of_homotopy {X : Type*} [TopologicalSpace X] {A B : Set X} {a x : X}
    (haA : a ∈ A) (haB : a ∈ B) (H : C(I × A, X)) (h₀ : ∀ y, H (0, y) = y) (h₁ : ∀ y, H (1, y) ∈ B)
    (ha : ∀ t, H (t, ⟨a, haA⟩) = a) (γ : Path a x) :
    peripheralSubgroupB A ⟨a, haA⟩ γ ≤ peripheralSubgroupB B ⟨a, haB⟩ γ := by
  intro g hg
  obtain ⟨l, rfl⟩ := mem_peripheralSubgroup_iff.1 hg
  induction l using Quotient.inductionOn with
  | _ l =>
    let q : Path (⟨a, haB⟩ : B) ⟨a, haB⟩ :=
      { toFun := fun t => ⟨H (1, l t), h₁ _⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [ha])
        target' := Subtype.ext (by simp [ha]) }
    refine mem_peripheralSubgroup_iff.2 ⟨fromPath (Path.Homotopic.Quotient.mk q), ?_⟩
    have h : (l.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val) :=
      ⟨{ toFun := fun z => H (z.1, l z.2)
         continuous_toFun := by fun_prop
         map_zero_left := fun t => h₀ _
         map_one_left := fun t => rfl
         prop' := fun s t ht => by
           rcases ht with rfl | rfl
           · simp [ha]
           · simp [ha] }⟩
    exact congrArg (fun g => fundamentalGroupMulEquivOfPath γ (fromPath g)) (Quotient.sound h).symm

variable {M : Type*} [TopologicalSpace M] {K : Set M} {ν ν' : Circle × ℂ → M}

/-- A point of a tube lies off the core subset exactly when its disc coordinate is not zero. -/
theorem apply_mem_compl_iff (hν : IsOpenEmbedding ν) (hK : ν '' {p | p.2 = 0} = K)
    (p : Circle × ℂ) : ν p ∈ Kᶜ ↔ p.2 ≠ 0 := by
  rw [← hK]
  exact not_congr ⟨fun ⟨q, hq, hqp⟩ => hν.injective hqp ▸ hq, fun h => ⟨p, h, rfl⟩⟩

/-- The subgroup carried by a tube off its core is carried by the torus through the base point. -/
theorem peripheralSubgroup_range_le (hν : IsOpenEmbedding ν) (hK : ν '' {p | p.2 = 0} = K)
    {p₀ : Circle × ℂ} {a : ↥Kᶜ} (ha : ν p₀ = a) {B : Set ↥Kᶜ} (haB : a ∈ B)
    (hB : ∀ p, ‖p.2‖ = ‖p₀.2‖ → ∀ h : ν p ∈ Kᶜ, (⟨ν p, h⟩ : ↥Kᶜ) ∈ B) {x : ↥Kᶜ} (γ : Path a x) :
    peripheralSubgroupB (Subtype.val ⁻¹' range ν) ⟨a, p₀, ha⟩ γ ≤
      peripheralSubgroupB B ⟨a, haB⟩ γ := by
  have h₀ : ν p₀ ∈ Kᶜ := ha ▸ a.2
  obtain rfl : a = ⟨ν p₀, h₀⟩ := Subtype.ext ha.symm
  have hp₀ : p₀.2 ≠ 0 := (apply_mem_compl_iff hν hK p₀).1 h₀
  let e := hν.isEmbedding.toHomeomorph
  let c : (Subtype.val ⁻¹' range ν : Set ↥Kᶜ) → Circle × ℂ := fun y => e.symm ⟨y, y.2⟩
  have hc : Continuous c := e.symm.continuous.comp (by fun_prop)
  have hνc : ∀ y, ν (c y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply ⟨y, y.2⟩)
  have hc0 : ∀ y, (c y).2 ≠ 0 := fun y =>
    (apply_mem_compl_iff hν hK _).1 ((hνc y).symm ▸ y.1.2)
  have hc₀ : c ⟨⟨ν p₀, h₀⟩, mem_range_self p₀⟩ = p₀ := hν.injective (hνc _)
  let r : I × (Subtype.val ⁻¹' range ν : Set ↥Kᶜ) → ℝ := fun q =>
    (1 - (q.1 : ℝ)) + q.1 * (‖p₀.2‖ / ‖(c q.2).2‖)
  have hr : ∀ q, 0 < r q := fun q => by
    have h1 : 0 < ‖p₀.2‖ / ‖(c q.2).2‖ := div_pos (norm_pos_iff.2 hp₀) (norm_pos_iff.2 (hc0 _))
    rcases q.1.2.1.eq_or_lt with h | h
    · simp [r, ← h]
    · have := q.1.2.2
      have := mul_pos h h1
      simp only [r]
      linarith
  have hrc : Continuous r := by
    refine (continuous_const.sub (by fun_prop)).add (Continuous.mul (by fun_prop) ?_)
    exact continuous_const.div (by fun_prop) fun q => norm_ne_zero_iff.2 (hc0 _)
  let H : C(I × (Subtype.val ⁻¹' range ν : Set ↥Kᶜ), ↥Kᶜ) :=
    ⟨fun q => ⟨ν ((c q.2).1, r q • (c q.2).2),
      (apply_mem_compl_iff hν hK _).2 (smul_ne_zero (hr q).ne' (hc0 _))⟩,
      (hν.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine peripheralSubgroup_le_of_homotopy _ _ H (fun y => Subtype.ext ?_) (fun y => ?_)
    (fun t => Subtype.ext ?_) γ
  · simp [H, r, hνc]
  · refine hB _ ?_ _
    simp [r, hc0]
  · simp [H, r, hc₀, hp₀]

/-- A neighbourhood of the core subset contains the tori of small radius. -/
theorem exists_forall_mem (hν : Continuous ν) {U : Set M} (hU : IsOpen U)
    (hKU : ν '' {p | p.2 = 0} ⊆ U) : ∃ r > 0, ∀ p : Circle × ℂ, ‖p.2‖ < r → ν p ∈ U := by
  obtain ⟨V, W, -, hW, hV, h0, hVW⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℂ))) (hU.preimage hν) (by
      rintro ⟨z, w⟩ ⟨-, rfl⟩
      exact hKU ⟨_, rfl, rfl⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW 0 (h0 rfl)
  exact ⟨r, hr, fun p hp => hVW ⟨hV (mem_univ p.1), hball (mem_ball_zero_iff.2 hp)⟩⟩

/-- Two tubes around the same subset carry the same subgroup at some common point off the subset. -/
theorem exists_peripheralSubgroup_eq (hν : IsOpenEmbedding ν) (hK : ν '' {p | p.2 = 0} = K)
    (hν' : IsOpenEmbedding ν') (hK' : ν' '' {p | p.2 = 0} = K) :
    ∃ (a : ↥Kᶜ) (h : (a : M) ∈ range ν) (h' : (a : M) ∈ range ν'), ∀ (x : ↥Kᶜ) (γ : Path a x),
      peripheralSubgroupB (Subtype.val ⁻¹' range ν) ⟨a, h⟩ γ =
        peripheralSubgroupB (Subtype.val ⁻¹' range ν') ⟨a, h'⟩ γ := by
  have hsub : K ⊆ range ν := hK ▸ image_subset_range _ _
  have hsub' : K ⊆ range ν' := hK' ▸ image_subset_range _ _
  obtain ⟨r, hr, hrU⟩ := exists_forall_mem hν.continuous hν'.isOpen_range (hK.trans_subset hsub')
  obtain ⟨r', hr', hrU'⟩ := exists_forall_mem hν'.continuous hν.isOpen_range (hK'.trans_subset hsub)
  -- a point in both small tubes
  have hopen : IsOpen (ν' '' {p | ‖p.2‖ < r'}) :=
    hν'.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨s, hs, hsU⟩ := exists_forall_mem hν.continuous hopen (hK.trans_subset (hK' ▸ image_mono
    fun p hp => (by simpa [show p.2 = 0 from hp] using hr')))
  obtain ⟨t, ht, hts⟩ := exists_between (lt_min hr hs)
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  obtain ⟨p', hp', hpp'⟩ := hsU (1, (t : ℂ)) (htn.trans_lt (hts.trans_le (min_le_right _ _)))
  have ha : ν (1, (t : ℂ)) ∈ Kᶜ :=
    (apply_mem_compl_iff hν hK _).2 (Complex.ofReal_ne_zero.2 ht.ne')
  exact ⟨⟨ν (1, (t : ℂ)), ha⟩, mem_range_self _, ⟨p', hpp'⟩, fun x γ => le_antisymm
    (peripheralSubgroup_range_le hν hK rfl _ (fun p hp h =>
      hrU p (hp.trans_lt (htn.trans_lt (hts.trans_le (min_le_left _ _))))) γ)
    (peripheralSubgroup_range_le hν' hK' hpp' _ (fun p hp h => hrU' p (hp.trans_lt hp')) γ)⟩

/-- A tube without its core is path connected. -/
theorem pathConnectedSpace_preimage_range (hν : IsOpenEmbedding ν) (hK : ν '' {p | p.2 = 0} = K) :
    PathConnectedSpace ↥(Subtype.val ⁻¹' range ν : Set ↥Kᶜ) := by
  rw [← isPathConnected_iff_pathConnectedSpace, IsInducing.subtypeVal.isPathConnected_iff,
    Subtype.image_preimage_coe, ← hK]
  exact Knot.OpenTube.isPathConnected_compl_core_inter_range hν.continuous hν.injective

/-- **The peripheral subgroup does not depend on the tube.**  For two tubes around the same subset,
and a point of each off the subset, some path between the points carries the subgroup of the one
tube to that of the other. -/
theorem exists_path_peripheralSubgroup_eq (hν : IsOpenEmbedding ν) (hK : ν '' {p | p.2 = 0} = K)
    (hν' : IsOpenEmbedding ν') (hK' : ν' '' {p | p.2 = 0} = K) {b b' : ↥Kᶜ}
    (hb : (b : M) ∈ range ν) (hb' : (b' : M) ∈ range ν') : ∃ γ : Path b b',
    peripheralSubgroupB (Subtype.val ⁻¹' range ν) ⟨b, hb⟩ γ =
      peripheralSubgroupB (Subtype.val ⁻¹' range ν') ⟨b', hb'⟩ (Path.refl b') := by
  have := pathConnectedSpace_preimage_range hν hK
  have := pathConnectedSpace_preimage_range hν' hK'
  obtain ⟨a, h, h', hP⟩ := exists_peripheralSubgroup_eq hν hK hν' hK'
  let δ : Path (⟨b, hb⟩ : (Subtype.val ⁻¹' range ν : Set ↥Kᶜ)) ⟨a, h⟩ :=
    PathConnectedSpace.somePath _ _
  let δ' : Path (⟨a, h'⟩ : (Subtype.val ⁻¹' range ν' : Set ↥Kᶜ)) ⟨b', hb'⟩ :=
    PathConnectedSpace.somePath _ _
  refine ⟨(δ.map continuous_subtype_val).trans
    ((δ'.map continuous_subtype_val).trans (Path.refl b')), ?_⟩
  rw [peripheralSubgroup_path_in _ δ, hP, peripheralSubgroup_path_in _ δ']

end Published2.OpenTube
