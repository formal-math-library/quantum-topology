/-
A ball in whose slab some branch is alone on a circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Loops.Configurations
import Canon.Other.Proofs.Lemmas.Knot.Alexander.SphereCircles

/-!
# Some branch is alone

If no branch of a section is alone on its circle, all four lie on one circle over and one circle
under the slab, and the middle section has two circles, each through both boxes.  The boundary
of the ball stays connected without one of these two, against the separation of the sphere by
circles.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.exists_isAlone`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

open Canon.Alexander (roundSphere)

/-- A set without a part is preconnected if it holds a connected piece with all points near that
part. -/
theorem isPreconnected_sdiff_of_nbhd {α : Type*} [TopologicalSpace α] {S Γ U N : Set α}
    (hS : IsPreconnected S) (hΓ : IsClosed Γ) (hN : IsOpen N) (hΓN : Γ ⊆ N)
    (hU : IsPreconnected U) (hUS : U ⊆ S \ Γ) (hNU : N ∩ (S \ Γ) ⊆ U) (hUne : U.Nonempty) :
    IsPreconnected (S \ Γ) := by
  have key : ∀ u v : Set α, IsOpen u → IsOpen v → S \ Γ ⊆ u ∪ v → (U ∩ u).Nonempty →
      ((S \ Γ) ∩ v).Nonempty → ((S \ Γ) ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv hcov hUu ⟨y, hy, hyv⟩
    obtain ⟨z, hz⟩ := hUu
    obtain ⟨x, hxS, hxu, hxv, hxΓ⟩ := hS (u ∪ N) (v \ Γ) (hu.union hN) (hv.sdiff hΓ)
      (fun x hx => (em (x ∈ Γ)).elim (fun h => Or.inl (Or.inr (hΓN h))) fun h =>
        (hcov ⟨hx, h⟩).imp Or.inl fun h' => ⟨h', h⟩)
      ⟨z, (hUS hz.1).1, Or.inl hz.2⟩ ⟨y, hy.1, hyv, hy.2⟩
    rcases hxu with hxu | hxN
    · exact ⟨x, ⟨hxS, hxΓ⟩, hxu, hxv⟩
    · exact (hU u v hu hv (hUS.trans hcov) ⟨z, hz⟩ ⟨x, hNU ⟨hxN, hxS, hxΓ⟩, hxv⟩).mono
        (inter_subset_inter_left _ hUS)
  intro u v hu hv hcov hSu hSv
  obtain ⟨z, hz⟩ := hUne
  rcases hcov (hUS hz) with h | h
  · exact key u v hu hv hcov ⟨z, hz, h⟩ hSv
  · rw [inter_comm u v]
    exact key v u hv hu (union_comm u v ▸ hcov) ⟨z, hz, h⟩ hSu

namespace SaddlePair

variable (X : SaddlePair)

theorem saddleWeight_sub_of_le {ζ : ℝ} (h : ζ ≤ 1) : saddleWeight (ζ - 3 / 2) = -(1 / 100) :=
  saddleWeight_of_le (by linarith)

theorem neg_saddleWeight_of_ge {ζ : ℝ} (h : -1 ≤ ζ) :
    -saddleWeight (ζ - -(3 / 2)) = -(1 / 100) := by
  rw [saddleWeight_of_ge (by linarith)]

/-- The middle circle through `a` and `c` leaves the boundary connected. -/
theorem false_of_sheet {B : Set (ℂ × ℝ)} (hB : X.IsBandBall (3 / 2) (-(3 / 2)) B) {a b c d : ℂ}
    (hab : (a ∈ X.box 1 ∧ a ∉ X.box 0) ∧ b ∈ X.box 1 ∧ b ∉ X.box 0)
    (hcd : (c ∈ X.box 0 ∧ c ∉ X.box 1) ∧ d ∈ X.box 0 ∧ d ∉ X.box 1)
    (hc : c ∈ X.sectionZeros midWeight) (hd : d ∈ X.sectionZeros midWeight)
    (ha : a ∈ X.circleAt midWeight c) (hb : b ∈ X.circleAt midWeight d)
    (hne : d ∉ X.circleAt midWeight c) (htop : b ∈ X.circleAt topWeight a)
    (hbot : c ∈ X.circleAt bottomWeight d) : False := by
  obtain ⟨ψ, hψ, N, hN, hNe⟩ := X.exists_circleAt isWeight_midWeight hc
  set D := X.circleAt midWeight c
  set D' := X.circleAt midWeight d
  have hbD : b ∉ D := fun h => hne (by
    show d ∈ X.circleAt midWeight c
    rw [← X.circleAt_eq h, X.circleAt_eq hb]; exact mem_connectedComponentIn hd)
  have hD' : ∀ v ∈ D', v ∉ D := fun v hv hv' => hne (by
    show d ∈ X.circleAt midWeight c
    rw [← X.circleAt_eq hv', X.circleAt_eq hv]; exact mem_connectedComponentIn hd)
  set lift : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, X.level + p.2 * X.unit) with hlift
  have hliftc : Continuous lift := by fun_prop
  have hrel : ∀ p, X.relHeight (lift p) = p.2 := fun p => by
    simp [relHeight, lift, mul_div_cancel_right₀ _ X.unit_ne_zero]
  have hlifti : Injective lift := fun p q e =>
    Prod.ext (congrArg Prod.fst e :) (by rw [← hrel p, e, hrel q])
  set S := frontier B
  have hSiff : ∀ p, |X.relHeight p| < 4 → (p ∈ S ↔ X.slabFun (3 / 2) (-(3 / 2)) p = 0) :=
    fun p hp => IsSlabBall.mem_frontier_iff (X.isBandBall_iff.1 hB) hp
  -- the piece over, the piece across and the piece under the middle level
  set U₁ := lift '' (D ×ˢ Ioc (0 : ℝ) 1 ∪ {a} ×ˢ Ioc (0 : ℝ) 3 ∪
    X.circleAt topWeight a ×ˢ {3}) with hU₁
  set U₂ := lift '' (({b} : Set ℂ) ×ˢ Icc (0 : ℝ) 3 ∪ D' ×ˢ Icc (-1 : ℝ) 1 ∪
    {d} ×ˢ Icc (-3 : ℝ) 0) with hU₂
  set U₃ := lift '' (X.circleAt bottomWeight d ×ˢ {-3} ∪ {c} ×ˢ Ico (-3 : ℝ) 0 ∪
    D ×ˢ Ico (-1 : ℝ) 0) with hU₃
  have hpc : ∀ (Z : Set ℂ) (T : Set ℝ), IsPreconnected Z → IsPreconnected T →
      IsPreconnected (Z ×ˢ T) := fun Z T hZ hT => hZ.prod hT
  have hcirc : ∀ w v, IsPreconnected (X.circleAt w v) := fun w v =>
    isPreconnected_connectedComponentIn
  have hc' : c ∈ D := mem_connectedComponentIn hc
  have hd' : d ∈ D' := mem_connectedComponentIn hd
  have haT : a ∈ X.sectionZeros topWeight := by
    show X.sectionFun (topWeight 0) (topWeight 1) a = 0
    rw [X.sectionFun_congr (c' := midWeight) fun i hi => ?_]
    · exact connectedComponentIn_subset (X.sectionZeros midWeight) _ ha
    · fin_cases i
      · exact absurd hi hab.1.2
      · rfl
  have hdB : d ∈ X.sectionZeros bottomWeight := by
    show X.sectionFun (bottomWeight 0) (bottomWeight 1) d = 0
    rw [X.sectionFun_congr (c' := midWeight) fun i hi => ?_]
    · exact hd
    · fin_cases i
      · rfl
      · exact absurd hi hcd.2.2
  have hP₁ : IsPreconnected U₁ := by
    refine IsPreconnected.image ?_ _ hliftc.continuousOn
    refine ((hpc _ _ (hcirc _ _) isPreconnected_Ioc).union (a, (1 : ℝ)) ?_ ?_
      (hpc _ _ isPreconnected_singleton isPreconnected_Ioc)).union (a, (3 : ℝ)) ?_ ?_
      (hpc _ _ (hcirc _ _) isPreconnected_singleton)
    · exact mk_mem_prod ha (right_mem_Ioc.2 one_pos)
    · exact mk_mem_prod rfl ⟨one_pos, by norm_num⟩
    · exact Or.inr (mk_mem_prod rfl (right_mem_Ioc.2 three_pos))
    · exact mk_mem_prod (mem_connectedComponentIn haT) rfl
  have hP₂ : IsPreconnected U₂ := by
    refine IsPreconnected.image ?_ _ hliftc.continuousOn
    refine ((hpc _ _ isPreconnected_singleton isPreconnected_Icc).union (b, (0 : ℝ)) ?_ ?_
      (hpc _ _ (hcirc _ _) isPreconnected_Icc)).union (d, (0 : ℝ)) ?_ ?_
      (hpc _ _ isPreconnected_singleton isPreconnected_Icc)
    · exact mk_mem_prod rfl (left_mem_Icc.2 (by norm_num))
    · exact mk_mem_prod hb ⟨by norm_num, zero_le_one⟩
    · exact Or.inr (mk_mem_prod hd' ⟨by norm_num, zero_le_one⟩)
    · exact mk_mem_prod rfl (right_mem_Icc.2 (by norm_num))
  have hP₃ : IsPreconnected U₃ := by
    refine IsPreconnected.image ?_ _ hliftc.continuousOn
    refine ((hpc _ _ (hcirc _ _) isPreconnected_singleton).union (c, (-3 : ℝ)) ?_ ?_
      (hpc _ _ isPreconnected_singleton isPreconnected_Ico)).union (c, (-1 : ℝ)) ?_ ?_
      (hpc _ _ (hcirc _ _) isPreconnected_Ico)
    · exact mk_mem_prod hbot rfl
    · exact mk_mem_prod rfl (left_mem_Ico.2 (by norm_num))
    · exact Or.inr (mk_mem_prod rfl ⟨by norm_num, by norm_num⟩)
    · exact mk_mem_prod hc' (left_mem_Ico.2 (by norm_num))
  set U := U₁ ∪ U₂ ∪ U₃
  have hUc : IsPreconnected U := by
    refine (hP₁.union (lift (b, 3)) ?_ ?_ hP₂).union (lift (d, -3)) ?_ ?_ hP₃
    · exact mem_image_of_mem _ (Or.inr (mk_mem_prod htop rfl))
    · exact mem_image_of_mem _ (Or.inl (Or.inl (mk_mem_prod rfl (right_mem_Icc.2 (by norm_num)))))
    · exact Or.inr (mem_image_of_mem _ (Or.inr (mk_mem_prod rfl (left_mem_Icc.2 (by norm_num)))))
    · exact mem_image_of_mem _ (Or.inl (Or.inl (mk_mem_prod (mem_connectedComponentIn hdB) rfl)))
  set Γ := lift '' (D ×ˢ {(0 : ℝ)})
  have hzero : ∀ (v : ℂ) (ζ : ℝ) (w : Fin 2 → ℝ), v ∈ X.sectionZeros w → |ζ| < 4 →
      (v ∈ X.box 0 → saddleWeight (ζ - 3 / 2) = w 0) →
      (v ∈ X.box 1 → -saddleWeight (ζ - -(3 / 2)) = w 1) → lift (v, ζ) ∈ S := by
    intro v ζ w hv hζ h0 h1
    rw [hSiff _ (by rw [hrel]; exact hζ), slabFun, hrel]
    show X.side * X.sectionFun (saddleWeight (ζ - 3 / 2)) (-saddleWeight (ζ - -(3 / 2))) v = 0
    rw [show X.sectionFun (saddleWeight (ζ - 3 / 2)) (-saddleWeight (ζ - -(3 / 2))) v = 0 from
      (X.sectionFun_congr (c := ![saddleWeight (ζ - 3 / 2), -saddleWeight (ζ - -(3 / 2))]) (c' := w)
        (Fin.forall_fin_two.2 ⟨h0, h1⟩)).trans hv, mul_zero]
  have hsub : ∀ v : ℂ, ∀ ζ : ℝ, v ∈ X.sectionZeros midWeight → ζ ∈ Icc (-1 : ℝ) 1 →
      lift (v, ζ) ∈ S := fun v ζ hv hζ => hzero v ζ midWeight hv
    (by rw [abs_lt]; constructor <;> linarith [hζ.1, hζ.2])
    (fun _ => (saddleWeight_sub_of_le hζ.2).trans rfl)
    (fun _ => (neg_saddleWeight_of_ge hζ.1).trans rfl)
  have hup : ∀ v : ℂ, ∀ ζ : ℝ, v ∈ X.box 1 ∧ v ∉ X.box 0 → v ∈ X.sectionZeros midWeight →
      ζ ∈ Icc (0 : ℝ) 3 → lift (v, ζ) ∈ S := fun v ζ hv hv0 hζ => hzero v ζ midWeight hv0
    (by rw [abs_lt]; constructor <;> linarith [hζ.1, hζ.2]) (fun h => absurd h hv.2)
    (fun _ => (neg_saddleWeight_of_ge (by linarith [hζ.1])).trans rfl)
  have hdown : ∀ v : ℂ, ∀ ζ : ℝ, v ∈ X.box 0 ∧ v ∉ X.box 1 → v ∈ X.sectionZeros midWeight →
      ζ ∈ Icc (-3 : ℝ) 0 → lift (v, ζ) ∈ S := fun v ζ hv hv0 hζ => hzero v ζ midWeight hv0
    (by rw [abs_lt]; constructor <;> linarith [hζ.1, hζ.2])
    (fun _ => (saddleWeight_sub_of_le (by linarith [hζ.2])).trans rfl) (fun h => absurd h hv.2)
  have hend : ∀ v, (v ∈ X.sectionZeros topWeight → lift (v, 3) ∈ S) ∧
      (v ∈ X.sectionZeros bottomWeight → lift (v, -3) ∈ S) := fun v =>
    ⟨fun hv => hzero v 3 topWeight hv (by norm_num)
      (fun _ => by rw [saddleWeight_of_ge (by norm_num)]; rfl)
      (fun _ => by rw [saddleWeight_of_ge (by norm_num)]; rfl),
    fun hv => hzero v (-3) bottomWeight hv (by norm_num)
      (fun _ => by rw [saddleWeight_of_le (by norm_num)]; rfl)
      (fun _ => by rw [saddleWeight_of_le (by norm_num), neg_neg]; rfl)⟩
  have hmid : ∀ v, v ∈ D ∨ v ∈ D' → v ∈ X.sectionZeros midWeight := fun v hv =>
    hv.elim (fun h => connectedComponentIn_subset _ _ h) fun h => connectedComponentIn_subset _ _ h
  have havoid : ∀ (v : ℂ) (ζ : ℝ), (v ∈ D → ζ ≠ 0) → lift (v, ζ) ∉ Γ := fun v ζ h hΓ => by
    obtain ⟨⟨v', ζ'⟩, ⟨hv', hζ'⟩, e⟩ := hΓ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hlifti e)
    exact h hv' hζ'
  have hUS : U ⊆ S \ Γ := by
    rintro _ ((⟨⟨v, ζ⟩, hm, rfl⟩ | ⟨⟨v, ζ⟩, hm, rfl⟩) | ⟨⟨v, ζ⟩, hm, rfl⟩) <;>
      rcases hm with (⟨hv, hζ⟩ | ⟨hv, hζ⟩) | ⟨hv, hζ⟩
    · exact ⟨hsub v ζ (hmid v (Or.inl hv)) ⟨by linarith [hζ.1], hζ.2⟩,
        havoid v ζ fun _ => hζ.1.ne'⟩
    · obtain rfl : v = a := hv
      exact ⟨hup v ζ hab.1 (hmid v (Or.inl ha)) ⟨hζ.1.le, hζ.2⟩, havoid v ζ fun _ => hζ.1.ne'⟩
    · obtain rfl : ζ = 3 := hζ
      exact ⟨(hend v).1 (connectedComponentIn_subset _ _ hv), havoid v 3 fun _ => three_ne_zero⟩
    · obtain rfl : v = b := hv
      exact ⟨hup v ζ hab.2 (hmid v (Or.inr hb)) hζ, havoid v ζ fun h => absurd h hbD⟩
    · exact ⟨hsub v ζ (hmid v (Or.inr hv)) hζ, havoid v ζ fun h => absurd h (hD' v hv)⟩
    · obtain rfl : v = d := hv
      exact ⟨hdown v ζ hcd.2 hd hζ, havoid v ζ fun h => absurd h hne⟩
    · obtain rfl : ζ = -3 := hζ
      exact ⟨(hend v).2 (connectedComponentIn_subset _ _ hv),
        havoid v (-3) fun _ => by norm_num⟩
    · obtain rfl : v = c := hv
      exact ⟨hdown v ζ hcd.1 hc ⟨hζ.1, hζ.2.le⟩, havoid v ζ fun _ => hζ.2.ne⟩
    · exact ⟨hsub v ζ (hmid v (Or.inl hv)) ⟨hζ.1, by linarith [hζ.2]⟩,
        havoid v ζ fun _ => hζ.2.ne⟩
  -- the circle separates the boundary
  obtain ⟨φ, -, hφ⟩ := hB.1
  have hSeq : S = φ '' roundSphere := by
    show frontier B = _
    rw [← hφ, frontier_image]
  have hsep : Canon.Alexander.SeparatedByCircles S := hSeq ▸
    Canon.Alexander.separatedByCircles_image φ.continuous.continuousOn φ.injective.injOn
  have hSconn : IsPreconnected S := hSeq ▸
    (Canon.Alexander.isConnected_roundSphere.image _ φ.continuous.continuousOn).isPreconnected
  have hγ : (fun z => lift (ψ z, 0)) '' sphere 0 1 = Γ := by
    rw [show (fun z => lift (ψ z, 0)) = lift ∘ (fun v => (v, (0 : ℝ))) ∘ ψ from rfl, image_comp,
      image_comp, hψ]
    simp only [Γ, prod_singleton]
  refine hsep (fun z => lift (ψ z, 0))
    (hliftc.comp (ψ.continuous.prodMk continuous_const)).continuousOn
    (fun z _ w _ e => ψ.injective (congrArg Prod.fst (hlifti e) :)) ?_ (hγ ▸ ?_)
  · rw [hγ]
    rintro _ ⟨⟨v, ζ⟩, ⟨hv, hζ⟩, rfl⟩
    obtain rfl : ζ = 0 := hζ
    exact hsub v 0 (hmid v (Or.inl hv)) ⟨by norm_num, zero_le_one⟩
  have hΓc : IsCompact Γ := by
    rw [← hγ]
    exact (isCompact_sphere _ _).image (hliftc.comp (ψ.continuous.prodMk continuous_const))
  refine isPreconnected_sdiff_of_nbhd hSconn hΓc.isClosed
    (N := {p | p.1 ∈ N ∧ |X.relHeight p| < 1})
    ((hN.preimage continuous_fst).inter
      (isOpen_lt X.contDiff_relHeight.continuous.abs continuous_const)) ?_ hUc hUS ?_
    ⟨lift (b, 3), Or.inl (Or.inl (mem_image_of_mem _ (Or.inr (mk_mem_prod htop rfl))))⟩
  · rintro _ ⟨⟨v, ζ⟩, ⟨hv, hζ⟩, rfl⟩
    obtain rfl : ζ = 0 := hζ
    exact ⟨(hNe.symm.subset hv).1, by rw [hrel]; norm_num⟩
  rintro p ⟨⟨hpN, hpζ⟩, hpS, hpΓ⟩
  have hp : lift (p.1, X.relHeight p) = p := by
    refine Prod.ext rfl ?_
    simp [lift, relHeight, div_mul_cancel₀ _ X.unit_ne_zero]
  obtain ⟨h1, h2⟩ := abs_lt.1 hpζ
  have h0 := (mul_eq_zero.1 ((hSiff p (by linarith)).1 hpS)).resolve_left X.side_ne_zero
  rw [saddleWeight_sub_of_le h2.le, neg_saddleWeight_of_ge h1.le] at h0
  have hpD : p.1 ∈ D := hNe.subset ⟨hpN, h0⟩
  rcases lt_trichotomy (X.relHeight p) 0 with h | h | h
  · exact Or.inr ⟨_, Or.inr (mk_mem_prod hpD ⟨h1.le, h⟩), hp⟩
  · exact absurd ⟨_, mk_mem_prod hpD h, hp⟩ hpΓ
  · exact Or.inl (Or.inl ⟨_, Or.inl (Or.inl (mk_mem_prod hpD ⟨h, h2.le⟩)), hp⟩)

/-- If no branch is alone, the branches at the first saddle share a circle of the top section. -/
theorem mem_circleAt_top_of_forall (h : ∀ Y, X.IsRenaming Y → ¬ Y.IsAlone) :
    X.vertex 0 1 ∈ X.circleAt topWeight (X.vertex 0 (-1)) := by
  by_contra hR
  have hq0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight) norm_one sq_one_topWeight
  set C := X.circleAt topWeight (X.vertex 0 (-1))
  set C' := X.circleAt topWeight (X.vertex 0 1)
  have hne : ∀ v ∈ C, v ∉ C' := fun v hv hv' => hR (by
    show X.vertex 0 1 ∈ C
    rw [← show X.circleAt topWeight v = C from X.circleAt_eq hv, X.circleAt_eq hv']
    exact mem_connectedComponentIn hq0)
  have h1 := h X (IsRenaming.refl X)
  have h2 := h _ (X.isRenaming_flipNode 0)
  have hflip : (X.flipNode 0).vertex 0 (-1) = X.vertex 0 1 ∧
      (X.flipNode 0).vertex 0 1 = X.vertex 0 (-1) := by simp [vertex_flipNode_self]
  simp only [IsAlone, circleAt_flipNode, hflip,
    X.vertex_flipNode_ne (show (1 : Fin 2) ≠ 0 by decide)] at h1 h2
  have hL : X.vertex 0 (-1) ∉ C' := fun hh => hR (X.circleAt_symm hq0 hh)
  have hX' := (X.flipNode 1).false_of_pairs
  simp only [circleAt_flipNode, vertex_flipNode_self, neg_neg,
    X.vertex_flipNode_ne (show (0 : Fin 2) ≠ 1 by decide)] at hX'
  by_cases ha : X.vertex 1 Complex.I ∈ C
  · refine X.false_of_pairs hR ha (Classical.byContradiction fun hb => h2 ⟨hL, hne _ ha, hb⟩)
  · have hb : X.vertex 1 (-Complex.I) ∈ C := Classical.byContradiction fun hb => h1 ⟨hR, ha, hb⟩
    exact hX' hR hb (Classical.byContradiction fun ha' => h2 ⟨hL, ha', hne _ hb⟩)

/-- Some branch of some section is alone on its circle. -/
theorem exists_isAlone {B : Set (ℂ × ℝ)} (hB : X.IsBandBall (3 / 2) (-(3 / 2)) B) :
    ∃ Y : SaddlePair, X.IsRenaming Y ∧ Y.IsAlone := by
  by_contra hcon
  have h : ∀ Y, X.IsRenaming Y → ¬ Y.IsAlone := fun Y hY hal => hcon ⟨Y, hY, hal⟩
  have htop := X.mem_circleAt_top_of_forall h
  have hbot := X.turnOver.mem_circleAt_top_of_forall fun Y hY =>
    h Y (X.isRenaming_turnOver.trans hY)
  simp only [circleAt_turnOver, vertex_turnOver, mul_one, mul_neg] at hbot
  have hsw := X.vertex_notMem_circleAt_mid htop
  have hI := sq_I_midWeight 0
  have hnI : ‖-Complex.I‖ = 1 := (norm_neg _).trans Complex.norm_I
  have hc := X.vertex_mem_sectionZeros (i := 0) Complex.norm_I hI
  have hd := X.vertex_mem_sectionZeros (i := 0) hnI (by rwa [neg_sq])
  set D := X.circleAt midWeight (X.vertex 0 Complex.I)
  set D' := X.circleAt midWeight (X.vertex 0 (-Complex.I))
  have hne : ∀ v ∈ D, v ∉ D' := fun v hv hv' => hsw (by
    show X.vertex 0 (-Complex.I) ∈ D
    rw [← show X.circleAt midWeight v = D from X.circleAt_eq hv, X.circleAt_eq hv']
    exact mem_connectedComponentIn hd)
  have h1 : X.vertex 1 Complex.I ∈ D ∨ X.vertex 1 (-Complex.I) ∈ D := by
    by_contra hh
    push Not at hh
    exact h _ (X.isRenaming_turnOver.trans (isRenaming_flipNode _ _))
      (X.isAlone_of_mid hsw hh.1 hh.2)
  have h2 : X.vertex 1 Complex.I ∈ D' ∨ X.vertex 1 (-Complex.I) ∈ D' := by
    by_contra hh
    push Not at hh
    refine h _ (((X.isRenaming_flipNode 0).trans (isRenaming_turnOver _)).trans
      (isRenaming_flipNode _ _)) ((X.flipNode 0).isAlone_of_mid ?_ ?_ ?_)
    all_goals simp only [circleAt_flipNode, vertex_flipNode_self, neg_neg,
      X.vertex_flipNode_ne (show (1 : Fin 2) ≠ 0 by decide)]
    exacts [fun hh' => hsw (X.circleAt_symm hd hh'), hh.1, hh.2]
  have hbox : ∀ u : ℂ, ‖u‖ = 1 → (X.vertex 1 u ∈ X.box 1 ∧ X.vertex 1 u ∉ X.box 0) :=
    fun u hu => ⟨X.vertex_mem_box 1 hu, X.vertex_notMem_box (by decide) hu⟩
  have hbox0 : ∀ u : ℂ, ‖u‖ = 1 → (X.vertex 0 u ∈ X.box 0 ∧ X.vertex 0 u ∉ X.box 1) :=
    fun u hu => ⟨X.vertex_mem_box 0 hu, X.vertex_notMem_box (by decide) hu⟩
  -- a branch at the second saddle shares the top circle
  have hC : ∀ u : ℂ, ‖u‖ = 1 → u ^ 2 = ((100 * topWeight 1 : ℝ) : ℂ) →
      (X.vertex 1 u ∈ D ∨ X.vertex 1 u ∈ D') →
      X.circleAt topWeight (X.vertex 1 u) = X.circleAt topWeight (X.vertex 0 (-1)) := by
    intro u hu hu2 hu'
    have hv := X.vertex_mem_sectionZeros (i := 1) hu hu2
    by_contra hCne
    have hno : ∀ v ∈ X.circleAt topWeight (X.vertex 1 u),
        v ∉ X.circleAt topWeight (X.vertex 0 (-1)) := fun v hv1 hv2 =>
      hCne ((X.circleAt_eq hv1).symm.trans (X.circleAt_eq hv2))
    have hp0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight)
      ((norm_neg _).trans norm_one) sq_neg_one_topWeight
    have hav := X.circleAt_notMem_box norm_one sq_one_topWeight (isWeight_topWeight 0)
      (fun hh => hno _ hh htop) (fun hh => hno _ hh (mem_connectedComponentIn hp0))
    have hcc := X.circleAt_congr (c' := midWeight) (i := 0) isWeight_topWeight
      (fun j hj => by fin_cases j <;> [exact absurd rfl hj; rfl]) hv hav
    rcases hu' with hu' | hu'
    · exact hav _ (hcc ▸ X.circleAt_symm hc hu') (hbox0 _ Complex.norm_I).1
    · exact hav _ (hcc ▸ X.circleAt_symm hd hu') (hbox0 _ hnI).1
  have hvI := X.vertex_mem_sectionZeros (i := 1) Complex.norm_I sq_I_topWeight
  have hvnI := X.vertex_mem_sectionZeros (i := 1) (c := topWeight) hnI
    (by rw [neg_sq]; exact sq_I_topWeight)
  rcases h1 with h1 | h1
  · have h2' := h2.resolve_left (hne _ h1)
    refine X.false_of_sheet hB ⟨hbox _ Complex.norm_I, hbox _ hnI⟩
      ⟨hbox0 _ Complex.norm_I, hbox0 _ hnI⟩ hc hd h1 h2' hsw ?_ hbot
    rw [hC _ Complex.norm_I sq_I_topWeight (Or.inl h1), ← hC _ hnI
      (by rw [neg_sq]; exact sq_I_topWeight) (Or.inr h2')]
    exact mem_connectedComponentIn hvnI
  · have h2' := h2.resolve_right (hne _ h1)
    refine X.false_of_sheet hB ⟨hbox _ hnI, hbox _ Complex.norm_I⟩
      ⟨hbox0 _ Complex.norm_I, hbox0 _ hnI⟩ hc hd h1 h2' hsw ?_ hbot
    rw [hC _ hnI (by rw [neg_sq]; exact sq_I_topWeight) (Or.inl h1),
      ← hC _ Complex.norm_I sq_I_topWeight (Or.inr h2')]
    exact mem_connectedComponentIn hvI

end SaddlePair

end HandleCalculus.Gamma4

end
