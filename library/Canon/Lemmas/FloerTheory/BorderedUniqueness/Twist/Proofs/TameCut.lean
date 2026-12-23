/-
The ball left by the discs and annuli of a tame compression body.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Column
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.TameProduct
import Canon.Lemmas.TopManifold.DomainImage
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The ball cut out of a tame compression body

A tame compression body without its surface, its boundary, the middle discs of its slabs and the
product over the axes is the product over the open square with half a slab standing on each open
face in the top.  The columns of the square are stretched into the half slabs, so that this is an
open box.

## Main results

* `FloerTheory.BorderedUniqueness.IsTameCompressionBody.nonempty_homeomorph_cut`: **the ball**.
-/

open Set Metric Topology Filter BorderedFloer
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

namespace IsTameCompressionBody

/-- The open box. -/
private def openBox : Set (ℂ × ℝ) :=
  {q | q.1.re ∈ Ioo (0 : ℝ) 1 ∧ q.1.im ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1}

private theorem isOpen_openBox : IsOpen openBox :=
  (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
    ((isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_Ioo.preimage continuous_snd))

/-- An injective image of the open box in a three-manifold is a ball. -/
private theorem nonempty_homeomorph_of_openBox {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {Ψ : ℂ × ℝ → M} {S : Set M}
    (hc : ContinuousOn Ψ openBox) (hi : InjOn Ψ openBox) (hS : Ψ '' openBox = S) :
    Nonempty (S ≃ₜ ball (0 : ℂ × ℝ) 1) := by
  let Λ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  have hemb : IsEmbedding (openBox.domRestrict Ψ) := by
    refine IsOpenEmbedding.isEmbedding (.of_continuous_injective_isOpenMap hc.domRestrict
      hi.injective fun V hV => ?_)
    have hV' : IsOpen (Subtype.val '' V) := isOpen_openBox.isOpenMap_subtype_val V hV
    rw [show openBox.domRestrict Ψ '' V = (Ψ ∘ Λ) '' (Λ ⁻¹' (Subtype.val '' V)) by
      rw [image_comp, image_preimage_eq _ Λ.surjective, image_image]
      rfl]
    have hsub : Λ ⁻¹' (Subtype.val '' V) ⊆ Λ ⁻¹' openBox :=
      preimage_mono (Subtype.coe_image_subset openBox V)
    exact (TopManifold.isOpen_image_and_exists_chart_of_injOn hM (hV'.preimage Λ.continuous)
      ((hc.comp Λ.continuous.continuousOn fun x hx => hx).mono hsub)
      ((hi.comp Λ.injective.injOn fun x hx => hx).mono hsub)).1
  have hconv : Convex ℝ openBox :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))).inter
      (((convex_Ioo (0 : ℝ) 1).linear_preimage (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ))).inter
        ((convex_Ioo (0 : ℝ) 1).linear_preimage (LinearMap.snd ℝ ℂ ℝ)))
  have hbdd : Bornology.IsBounded openBox := by
    refine (isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 2)).subset fun q hq => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    refine ⟨(Complex.norm_le_abs_re_add_abs_im q.1).trans ?_, ?_⟩
    · rw [abs_of_pos hq.1.1, abs_of_pos hq.2.1.1]
      linarith [hq.1.2, hq.2.1.2]
    · rw [abs_of_pos hq.2.2.1]
      linarith [hq.2.2.2]
  have hne : (interior openBox).Nonempty := by
    rw [isOpen_openBox.interior_eq]
    exact ⟨(⟨1 / 2, 1 / 2⟩, 1 / 2), by norm_num [openBox]⟩
  obtain ⟨η, hη, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hbdd
  rw [isOpen_openBox.interior_eq] at hη
  exact ⟨((hemb.toHomeomorph.trans (Homeomorph.setCongr
    ((range_domRestrict Ψ openBox).trans hS))).symm).trans
    ((η.image openBox).trans (Homeomorph.setCongr hη))⟩

/-- Two points of the open square differing by a lattice vector agree. -/
private theorem eq_of_sub_int {x y : ℝ × ℝ} (hx : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) {i j : ℤ} (h : x = y + ((i : ℝ), (j : ℝ))) :
    x = y := by
  have key : ∀ (n : ℤ) (u v : ℝ), u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 → u = v + n → u = v := by
    intro n u v hu hv e
    have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hu.1, hv.2]
    have h2 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith [hu.2, hv.1]
    obtain rfl : n = 0 := by
      have h1' := Int.cast_lt.1 h1
      have h2' := Int.cast_lt.1 h2
      omega
    simpa using e
  exact Prod.ext (key i _ _ hx.1 hy.1 (by rw [h]; simp)) (key j _ _ hx.2 hy.2 (by rw [h]; simp))

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {g : ℕ}
  {C U : Set M} {a : Fin g → Circle → M} {l : Fin 2 → Circle → M}
  {e : Fin g → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M} {P : (ℝ × ℝ) × ℝ → M}
  (hB : IsTameCompressionBody bd φ C U a l e P) (hφ : IsBorderedStructure bd φ)

include hB hφ

/-- **The piece off its surface, its boundary, the middle discs and the product over the axes is
a ball.** -/
theorem nonempty_homeomorph_cut (hU : IsClosed U) :
    Nonempty (↥(C \ (U ∪ bd ∪ (⋃ i, e i '' {w | (w.2 : ℝ) = 0}) ∪
        ⋃ s, P '' (range (axisPoint s) ×ˢ Icc (0 : ℝ) 1))) ≃ₜ ball (0 : ℂ × ℝ) 1) := by
  classical
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htop : Continuous fun x : ℝ × ℝ => P (x, 1) :=
    hB.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => mk_mem_prod (mem_univ x) h1
  set Q : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  set T : Set (ℝ × ℝ) := Q ∩ (fun x => P (x, 1)) ⁻¹' Uᶜ
  have hT : IsOpen T := (isOpen_Ioo.prod isOpen_Ioo).inter (hU.isOpen_compl.preimage htop)
  have hne : Tᶜ.Nonempty := ⟨(0, 0), fun hm => lt_irrefl (0 : ℝ) hm.1.1.1⟩
  -- the faces over the open part
  have hface : ∀ x : T, ∃ p : Fin g × (closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1),
      |(p.2.2 : ℝ)| = 1 ∧ ‖(p.2.1 : ℂ)‖ ≠ 1 ∧ e p.1 p.2 = P (x, 1) := fun x => by
    rcases (hB.top_iff x 1 h1).2 rfl with h | ⟨i, w, hw, he⟩
    · exact absurd h x.2.2
    · refine ⟨(i, w), hw, fun h => x.2.2 ?_, he⟩
      show P (x, 1) ∈ U
      exact he ▸ (hB.slab_mem_iff i w).2 h
  choose fc hfc1 hfc2 hfc3 using hface
  have hfcx : ∀ x : T, ‖((fc x).2.1 : ℂ)‖ < 1 := fun x =>
    (mem_closedBall_zero_iff.1 (fc x).2.1.2).lt_of_ne (hfc2 x)
  set clip : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  set L : T × ℝ → M := fun p => e (fc p.1).1 ((fc p.1).2.1, clip (p.2 * (fc p.1).2.2))
  have hLc : Continuous L := by
    refine continuous_iff_continuousAt.2 fun ⟨x₀, s₀⟩ => ?_
    set i₀ := (fc x₀).1
    set N : Set M := (⋃ k : {k : Fin g // k ≠ i₀}, range (e k))ᶜ
    have hN : IsOpen N := (isClosed_iUnion_of_finite fun k : {k : Fin g // k ≠ i₀} =>
      (isCompact_range (hB.slab_isEmbedding k).1.continuous).isClosed).isOpen_compl
    have htopT : Continuous fun x : T => P (x, 1) := htop.comp continuous_subtype_val
    have hev : ∀ᶠ x in 𝓝 x₀, (fc x).1 = i₀ := by
      refine (htopT.continuousAt.eventually (hN.eventually_mem ?_)).mono fun x hx => ?_
      · simp only [N, mem_compl_iff, mem_iUnion, not_exists]
        rintro ⟨k, hk⟩ hm
        exact disjoint_left.1 (hB.slab_disjoint hk) hm ⟨_, hfc3 x₀⟩
      · by_contra hne'
        exact hx (mem_iUnion.2 ⟨⟨_, hne'⟩, _, hfc3 x⟩)
    have hwc : ContinuousAt (fun x => (fc x).2) x₀ :=
      (hB.slab_isEmbedding i₀).1.isInducing.continuousAt_iff.2
        (htopT.continuousAt.congr (hev.mono fun x hx => by
          show P (x, 1) = e i₀ (fc x).2
          rw [← hfc3 x, hx]))
    have hg : ContinuousAt (fun p : T × ℝ =>
        e i₀ ((fc p.1).2.1, clip (p.2 * ((fc p.1).2.2 : ℝ)))) (x₀, s₀) := by
      have hw : ContinuousAt (fun p : T × ℝ => (fc p.1).2) (x₀, s₀) :=
        ContinuousAt.comp (f := fun p : T × ℝ => p.1) (g := fun x => (fc x).2) hwc continuousAt_fst
      exact (hB.slab_isEmbedding i₀).1.continuous.continuousAt.comp
        (hw.fst.prodMk (continuous_projIcc.continuousAt.comp
          (continuousAt_snd.mul (continuous_subtype_val.continuousAt.comp hw.snd))))
    refine hg.congr ?_
    filter_upwards [(continuousAt_fst (p := (x₀, s₀))).eventually hev] with p hp
    show _ = e (fc p.1).1 _
    rw [hp]
  have hlevel : ∀ (x : T) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      (clip (s * (fc x).2.2) : ℝ) = s * (fc x).2.2 := fun x s hs => by
    have hmem : s * ((fc x).2.2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_mul, hfc1 x, mul_one, abs_of_nonneg hs.1]
      exact hs.2
    simp only [clip, projIcc_of_mem _ hmem]
  have hLabs : ∀ (x : T) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      |(clip (s * (fc x).2.2) : ℝ)| = s := fun x s hs => by
    rw [hlevel x hs, abs_mul, hfc1 x, mul_one, abs_of_nonneg hs.1]
  have hLone : ∀ x : T, L (x, 1) = P (x, 1) := fun x => by
    rw [← hfc3 x]
    refine congrArg (e (fc x).1) (Prod.ext rfl (Subtype.ext ?_))
    rw [hlevel x h1, one_mul]
  -- the box stretched into the half slabs
  set pr : ℂ × ℝ → ℝ × ℝ := fun q => (q.1.re, q.1.im)
  have hprc : Continuous pr := by fun_prop
  have hQ : ∀ q ∈ openBox, pr q ∈ Q := fun q hq => ⟨hq.1, hq.2.1⟩
  set ν : ℂ × ℝ → ℝ := fun q => stretch T (pr q) q.2 with hνdef
  have hνc : ContinuousOn ν openBox := (continuousOn_stretch (P := T)).comp
    (hprc.prodMk continuous_snd).continuousOn fun q hq => ⟨mem_univ _, hq.2.2.2⟩
  have hν : ∀ q ∈ openBox, 0 < ν q ∧ ν q < 2 ∧ (1 ≤ ν q → pr q ∈ T) := fun q hq => by
    obtain ⟨h2, h3⟩ := stretch_lt hT hne (x := pr q) hq.2.2.2
    exact ⟨hq.2.2.1.trans_le (le_stretch _ _), h2,
      fun hle => by_contra fun hn => (h3 hn).not_ge hle⟩
  set Ψ : ℂ × ℝ → M := fun q => if ν q ≤ 1 then P (pr q, ν q) else
    if hq : pr q ∈ T then L (⟨pr q, hq⟩, 2 - ν q) else P (0, 0) with hΨdef
  have hlow : ∀ q ∈ openBox, ν q ≤ 1 → Ψ q = P (pr q, ν q) ∧ ν q ∈ Icc (0 : ℝ) 1 :=
    fun q hq hle => ⟨if_pos hle, (hν q hq).1.le, hle⟩
  have hhigh : ∀ q ∈ openBox, ¬ν q ≤ 1 → ∃ x : T, (x : ℝ × ℝ) = pr q ∧
      Ψ q = L (x, 2 - ν q) ∧ 2 - ν q ∈ Ioo (0 : ℝ) 1 := fun q hq hgt => by
    have hx := (hν q hq).2.2 (not_le.1 hgt).le
    exact ⟨⟨_, hx⟩, rfl, by simp only [hΨdef, if_neg hgt, dif_pos hx],
      by linarith [(hν q hq).2.1], by linarith [not_le.1 hgt]⟩
  have hΨc : ContinuousOn Ψ openBox := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hp : Continuous fun q : openBox => pr q := hprc.comp continuous_subtype_val
    refine continuous_if_le hνc.domRestrict continuous_const ?_ ?_ ?_
    · exact hB.continuousOn.comp (hp.prodMk hνc.domRestrict).continuousOn
        fun q hq => ⟨mem_univ _, (hν q q.2).1.le, hq⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hLc.comp (Continuous.prodMk ((hp.comp continuous_subtype_val).subtype_mk
        fun q => (hν q.1 q.1.2).2.2 q.2) ((continuous_const (y := (2 : ℝ))).sub
          (hνc.domRestrict.comp continuous_subtype_val)))).congr fun q => ?_
      show _ = dite _ _ _
      rw [dif_pos ((hν q.1 q.1.2).2.2 q.2)]
      rfl
    · intro q hq
      have hx := (hν q q.2).2.2 (show 1 ≤ ν q from hq.ge)
      show P (pr q, ν q) = dite _ _ _
      rw [dif_pos hx, show ν q = 1 from hq, show (2 : ℝ) - 1 = 1 by norm_num, hLone]
  have hslab : ∀ (x : T) {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → ∀ (y : ℝ × ℝ) (r : ℝ),
      r ∈ Icc (0 : ℝ) 1 → L (x, s) ≠ P (y, r) := fun x s hs y r hr he => by
    have := (hB.face_of_prod_eq hr he).1
    rw [hLabs x (Ico_subset_Icc_self hs)] at this
    exact hs.2.ne this
  have hΨi : InjOn Ψ openBox := by
    intro q hq q' hq' he
    suffices hx : pr q = pr q' ∧ ν q = ν q' by
      have h2 : q.2 = q'.2 := (strictMono_stretch (P := T) (pr q)).injective (by
        show ν q = stretch T (pr q) q'.2
        rw [hx.2, hνdef, hx.1])
      exact Prod.ext (Complex.ext (congrArg Prod.fst hx.1 :) (congrArg Prod.snd hx.1 :)) h2
    by_cases hle : ν q ≤ 1 <;> by_cases hle' : ν q' ≤ 1
    · obtain ⟨hqe, hI⟩ := hlow q hq hle
      obtain ⟨hqe', hI'⟩ := hlow q' hq' hle'
      rw [hqe, hqe'] at he
      obtain ⟨h2, i, j, h3⟩ := (hB.prod_eq_iff hφ hI hI').1 he
      exact ⟨eq_of_sub_int (hQ q hq) (hQ q' hq') h3, h2⟩
    · obtain ⟨hqe, hI⟩ := hlow q hq hle
      obtain ⟨x, -, hqe', hs⟩ := hhigh q' hq' hle'
      exact absurd (hqe'.symm.trans (he.symm.trans hqe)) (hslab x (Ioo_subset_Ico_self hs) _ _ hI)
    · obtain ⟨hqe', hI⟩ := hlow q' hq' hle'
      obtain ⟨x, -, hqe, hs⟩ := hhigh q hq hle
      exact absurd (hqe.symm.trans (he.trans hqe')) (hslab x (Ioo_subset_Ico_self hs) _ _ hI)
    · obtain ⟨x, hx, hqe, hs⟩ := hhigh q hq hle
      obtain ⟨x', hx', hqe', hs'⟩ := hhigh q' hq' hle'
      rw [hqe, hqe'] at he
      have hi : (fc x).1 = (fc x').1 := by_contra fun hn => disjoint_left.1 (hB.slab_disjoint hn)
        (mem_range_self _) ⟨_, he.symm⟩
      have he' : e (fc x).1 ((fc x).2.1, clip ((2 - ν q) * ((fc x).2.2 : ℝ))) =
          e (fc x).1 ((fc x').2.1, clip ((2 - ν q') * ((fc x').2.2 : ℝ))) := by
        simpa only [L, ← hi] using he
      obtain ⟨hz, hc⟩ := Prod.ext_iff.1 ((hB.slab_isEmbedding _).1.injective he')
      dsimp only at hz hc
      have hc' : (2 - ν q) * ((fc x).2.2 : ℝ) = (2 - ν q') * ((fc x').2.2 : ℝ) := by
        rw [← hlevel x (Ioo_subset_Icc_self hs), ← hlevel x' (Ioo_subset_Icc_self hs'), hc]
      have hss : 2 - ν q = 2 - ν q' := by
        rw [← hLabs x (Ioo_subset_Icc_self hs), ← hLabs x' (Ioo_subset_Icc_self hs'), hc]
      have hw : (fc x).2 = (fc x').2 :=
        Prod.ext hz (Subtype.ext (mul_left_cancel₀ hs.1.ne' (by rw [hc', hss])))
      have hP : P (x, 1) = P (x', 1) := by rw [← hfc3 x, ← hfc3 x', hi, hw]
      obtain ⟨-, i, j, h3⟩ := (hB.prod_eq_iff hφ h1 h1).1 hP
      exact ⟨by rw [← hx, ← hx']; exact eq_of_sub_int x.2.1 x'.2.1 h3, by linarith⟩
  refine nonempty_homeomorph_of_openBox hφ.isTopologicalManifold hΨc hΨi (Subset.antisymm ?_ ?_)
  · -- into the complement of the cuts
    rintro _ ⟨q, hq, rfl⟩
    by_cases hle : ν q ≤ 1
    · obtain ⟨hqe, hI⟩ := hlow q hq hle
      rw [hqe]
      refine ⟨hB.prod_mem _ hI, ?_⟩
      rintro (((hm | hm) | hm) | hm)
      · obtain ⟨h2, -⟩ := (hB.prod_mem_upper_iff hI).1 hm
        exact ((hν q hq).2.2 h2.ge).2 (show P (pr q, 1) ∈ U from h2 ▸ hm)
      · exact (hν q hq).1.ne' ((hB.prod_mem_boundary_iff hφ hI).1 hm)
      · obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hm
        have := (hB.face_of_prod_eq hI he).1
        rw [show (w.2 : ℝ) = 0 from hw, abs_zero] at this
        exact zero_ne_one this
      · obtain ⟨s, ⟨y, r⟩, ⟨⟨t, rfl⟩, hr⟩, he⟩ := mem_iUnion.1 hm
        obtain ⟨-, i, j, h3⟩ := (hB.prod_eq_iff hφ hI hr).1 he.symm
        exact ne_axisPoint_add (hQ q hq) s t i j h3
    · obtain ⟨x, -, hqe, hs⟩ := hhigh q hq hle
      rw [hqe]
      refine ⟨((hB.slab_isEmbedding _).2 (mem_range_self _)).1, ?_⟩
      rintro (((hm | hm) | hm) | hm)
      · exact hfc2 x ((hB.slab_mem_iff (fc x).1
          ((fc x).2.1, clip ((2 - ν q) * ((fc x).2.2 : ℝ)))).1 hm)
      · exact ((hB.slab_isEmbedding _).2 (mem_range_self _)).2 hm
      · obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hm
        obtain rfl : i = (fc x).1 := by_contra fun hn =>
          disjoint_left.1 (hB.slab_disjoint hn) (mem_range_self w) ⟨_, he.symm⟩
        have := hLabs x (Ioo_subset_Icc_self hs)
        have hwe : w = ((fc x).2.1, clip ((2 - ν q) * ((fc x).2.2 : ℝ))) :=
          (hB.slab_isEmbedding _).1.injective he
        have hw2 : w.2 = clip ((2 - ν q) * ((fc x).2.2 : ℝ)) := congrArg Prod.snd hwe
        rw [← hw2, show (w.2 : ℝ) = 0 from hw, abs_zero] at this
        exact hs.1.ne this
      · obtain ⟨s, ⟨y, r⟩, ⟨-, hr⟩, he⟩ := mem_iUnion.1 hm
        exact hslab x (Ioo_subset_Ico_self hs) y r hr he.symm
  · -- onto it
    rintro p ⟨hC, hn⟩
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
    obtain ⟨⟨⟨hpU, hpb⟩, hpD⟩, hpA⟩ := hn
    have reach : ∀ x ∈ Q, ∀ {v : ℝ}, 0 < v → v < 2 → (x ∉ T → v < 1) →
        ∃ q ∈ openBox, pr q = x ∧ ν q = v := fun x hx v h0 h2 h3 => by
      obtain ⟨μ, hμ, e'⟩ := exists_stretch_eq hT hne h0 h2 h3
      exact ⟨(⟨x.1, x.2⟩, μ), ⟨hx.1, hx.2, hμ⟩, rfl, e'⟩
    have hmemQ : ∀ y ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
        (∀ s, y ∉ range (axisPoint s)) → y ∈ Q := fun y => mem_square_of_notMem_axis
    by_cases hS : p ∈ ⋃ i, e i '' {w | |(w.2 : ℝ)| < 1}
    · obtain ⟨i, ⟨z, v⟩, hv, rfl⟩ := mem_iUnion.1 hS
      have hv1 : |(v : ℝ)| < 1 := hv
      have hv0 : (v : ℝ) ≠ 0 := fun h => hpD i ⟨(z, v), h, rfl⟩
      have hz : ‖(z : ℂ)‖ ≠ 1 := fun h => hpU ((hB.slab_mem_iff i (z, v)).2 h)
      set σ : Icc (-1 : ℝ) 1 := if 0 < (v : ℝ) then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩
      have hσ : |(σ : ℝ)| = 1 ∧ |(v : ℝ)| * σ = v := by
        simp only [σ]
        split_ifs with h
        · simp [abs_of_pos h]
        · simp [abs_of_nonpos (not_lt.1 h)]
      have hfaceC : e i (z, σ) ∈ C \ ⋃ k, e k '' {w | |(w.2 : ℝ)| < 1} := by
        refine ⟨((hB.slab_isEmbedding i).2 (mem_range_self _)).1, fun hm => ?_⟩
        obtain ⟨k, w, hw, he⟩ := mem_iUnion.1 hm
        obtain rfl : k = i := by_contra fun hne' =>
          disjoint_left.1 (hB.slab_disjoint hne') (mem_range_self w) ⟨_, he.symm⟩
        obtain rfl := (hB.slab_isEmbedding _).1.injective he
        exact (show |(σ : ℝ)| < 1 from hw).ne hσ.1
      obtain ⟨⟨x', r⟩, ⟨-, hr⟩, hxe⟩ := hB.image_eq.ge hfaceC
      obtain rfl := (hB.face_of_prod_eq hr hxe.symm).2
      obtain ⟨y, hy, hye⟩ := hB.exists_prod_fract hφ x' h1
      have hey : e i (z, σ) = P (y, 1) := hxe.symm.trans hye.symm
      have hyQ : y ∈ Q := hmemQ y hy fun s ⟨t, ht⟩ =>
        hB.prod_axis_notMem_slab s t h1 i ⟨_, hey.trans (by rw [ht])⟩
      have hyT : y ∈ T :=
        ⟨hyQ, fun hm => hz ((hB.slab_mem_iff i (z, σ)).1 (hey ▸ hm))⟩
      obtain ⟨q, hq, hq1, hq2⟩ := reach y hyQ (v := 2 - |(v : ℝ)|) (by linarith)
        (by linarith [abs_pos.2 hv0]) fun hn => absurd hyT hn
      obtain ⟨x, hx, hqe, -⟩ := hhigh q hq (by linarith)
      have hfe : e (fc x).1 (fc x).2 = e i (z, σ) := by rw [hfc3, hey, hx, hq1]
      have hi : (fc x).1 = i := by_contra fun hne' =>
        disjoint_left.1 (hB.slab_disjoint hne') (mem_range_self _) ⟨_, hfe.symm⟩
      have hw : (fc x).2 = (z, σ) := (hB.slab_isEmbedding i).1.injective (by rw [← hfe, hi])
      refine ⟨q, hq, ?_⟩
      have habs : |(v : ℝ)| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.2 v.2⟩
      rw [hqe, hq2, sub_sub_cancel]
      show e (fc x).1 _ = _
      rw [hi]
      refine congrArg (e i) (Prod.ext ?_ (Subtype.ext ?_))
      · show (fc x).2.1 = z
        rw [hw]
      · show (clip (|(v : ℝ)| * ((fc x).2.2 : ℝ)) : ℝ) = v
        rw [hlevel x habs, hw, hσ.2]
    · obtain ⟨⟨x', r⟩, ⟨-, hr⟩, rfl⟩ := hB.image_eq.ge (show p ∈ C \ _ from ⟨hC, hS⟩)
      obtain ⟨y, hy, hye⟩ := hB.exists_prod_fract hφ x' hr
      rw [← hye] at hpU hpb hpA ⊢
      have hyQ : y ∈ Q := hmemQ y hy fun s hs => hpA s ⟨_, mk_mem_prod hs hr, rfl⟩
      have hr0 : 0 < r :=
        hr.1.lt_of_ne' fun h => hpb ((hB.prod_mem_boundary_iff hφ hr).2 h)
      have hT1 : y ∉ T → r < 1 := fun hy' => hr.2.lt_of_ne fun h => hy'
        ⟨hyQ, by rwa [mem_preimage, mem_compl_iff, ← h]⟩
      obtain ⟨q, hq, hq1, hq2⟩ := reach y hyQ hr0 (by linarith [hr.2]) hT1
      exact ⟨q, hq, by rw [(hlow q hq (hq2.le.trans hr.2)).1, hq1, hq2]⟩

end IsTameCompressionBody

end FloerTheory.BorderedUniqueness

end
