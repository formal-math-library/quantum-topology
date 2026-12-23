/-
Columns round the coupons of a graph exist.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameTubes
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexChart
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.GraphFrame

/-!
# Columns round the coupons exist

The coupons of a graph have disjoint neighbourhoods, in which only the first parts of their legs
meet them, and so the charts of the vertices are columns round them.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.nonempty_couponColumns`.
-/

open CategoryTheory DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open TangleB (revParam revParam_revParam revParam_contDiff)
open scoped ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

private theorem heightAt_heightAt (top : Bool) (z : ℝ) : heightAt top (heightAt top z) = z := by
  cases top <;> simp [heightAt]

private theorem hasDerivAt_heightAt (top : Bool) (z : ℝ) :
    HasDerivAt (heightAt top) (outward top) z := by
  cases top
  · exact ((hasDerivAt_id' z).const_sub 1).congr_deriv (by simp [outward])
  · exact (hasDerivAt_id' z).congr_deriv (by simp [outward])

private theorem heightAt_mem {top : Bool} {z : ℝ} (hz : z ∈ legHeights top) :
    heightAt top z ∈ Icc (2 / 3 : ℝ) 2 := by
  cases top <;> simp only [legHeights, heightAt, if_true, Bool.false_eq_true, if_false] at hz ⊢ <;>
    constructor <;> linarith [hz.1, hz.2]

private theorem mem_legHeights {top : Bool} {z : ℝ} (hz : z ∈ Icc (2 / 3 : ℝ) 2) :
    heightAt top z ∈ legHeights top := by
  cases top <;> simp only [legHeights, heightAt, if_true, Bool.false_eq_true, if_false] <;>
    constructor <;> linarith [hz.1, hz.2]

/-- The point of a leg of a coupon at the distance `t` from its base. -/
private def legAt (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool)
    (i : Fin (D.graph.legs c top).length) (t : ℝ) : ℝ × ℝ × ℝ :=
  D.strand ((D.graph.legs c top).get i).1 (revParam ((D.graph.legs c top).get i).2 t)

/-- **Columns round the coupons exist.** -/
theorem nonempty_couponColumns {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hcube : O ⊆ openCube)
    (hD : ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∈ O) : Nonempty (CouponColumns D O) := by
  classical
  -- where a short part of a leg meets a coupon
  have hshort : ∀ c top i, ∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ c', ∀ q ∈ unitSquare,
      legAt D c top i t = D.plaque c' q → t = 0 := by
    intro c top i t ht c' q hq e
    obtain ⟨e', top', -, hs, -⟩ := D.strand_plaque _ c' _ q
      (revParam_mem_Icc_iff.2 ⟨ht.1, ht.2.trans (by norm_num)⟩) hq e
    revert hs
    cases ((D.graph.legs c top).get i).2 <;> cases e' <;>
      simp only [revParam, level, Bool.false_eq_true, if_false, if_true] <;> intro hs <;>
      linarith [ht.1, ht.2]
  -- disjoint neighbourhoods of the coupons
  obtain ⟨N, hNo, hKN, hNd⟩ := exists_pairwise_disjoint_open
    (K := fun c => D.plaque c '' unitSquare)
    (fun c => (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous)
    (fun c c' hne => Set.disjoint_left.2 fun p hp hp' => by
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨q', hq', e⟩ := hp'
      exact hne (D.plaque_injective c c' q q' hq hq' e.symm).1)
  -- the rest of the diagram
  set J : Fin D.graph.coupons → Fin D.graph.ribbons → Set ℝ :=
    fun c r => {s | ∃ top, ∃ i : Fin (D.graph.legs c top).length,
      ((D.graph.legs c top).get i).1 = r ∧
        revParam ((D.graph.legs c top).get i).2 s < 1 / 4} with hJ
  have hJo : ∀ c r, IsOpen (J c r) := fun c r => by
    have : J c r = ⋃ top, ⋃ i ∈ {i : Fin (D.graph.legs c top).length |
        ((D.graph.legs c top).get i).1 = r},
        revParam ((D.graph.legs c top).get i).2 ⁻¹' Iio (1 / 4) := by
      ext s
      simp only [J, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Iio, exists_prop]
    rw [this]
    exact isOpen_iUnion fun top => isOpen_biUnion fun i _ =>
      isOpen_Iio.preimage (revParam_contDiff _).continuous
  set rest : Fin D.graph.coupons → Set (ℝ × ℝ × ℝ) := fun c =>
    (⋃ c' ∈ {c' | c' ≠ c}, D.plaque c' '' unitSquare) ∪
      ⋃ r, D.strand r '' (Icc 0 1 \ J c r) with hrest
  have hrestc : ∀ c, IsClosed (rest c) := fun c =>
    (IsCompact.union ((Set.toFinite _).isCompact_biUnion fun c' _ =>
      (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c').continuous)
      (isCompact_iUnion fun r =>
        (isCompact_Icc.diff (hJo c r)).image (D.strand_contDiff r).continuous)).isClosed
  have hPO : ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∈ O ∩ N c ∩ (rest c)ᶜ := by
    intro c q hq
    refine ⟨⟨hD c q hq, hKN c (mem_image_of_mem _ hq)⟩, ?_⟩
    rintro (h | h)
    · obtain ⟨c', hne, q', hq', e⟩ := mem_iUnion₂.1 h
      exact hne (D.plaque_injective c' c q' q hq' hq e).1
    · obtain ⟨r, s, ⟨hs, hsJ⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨e', top, hl, hs', -⟩ := D.strand_plaque r c s q hs hq e
      obtain ⟨i, hi⟩ := List.get_of_mem hl
      refine hsJ ⟨top, i, by rw [hi], ?_⟩
      rw [hi, hs']
      cases e' <;> norm_num [revParam, level]
  -- the positions of the legs
  have hxs : ∀ c top, ∃ x : Fin (D.graph.legs c top).length → ℝ, StrictMono x ∧
      (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ ∀ i, IsLegAt
        (D.strand ((D.graph.legs c top).get i).1) (D.framing ((D.graph.legs c top).get i).1)
        (D.plaque c) ((D.graph.legs c top).get i).2 top (x i) := by
    intro c top
    obtain ⟨xs, hsort, hmem, hF⟩ := D.legs_attached c top
    rw [List.forall₂_iff_get] at hF
    refine ⟨fun i => xs.get (i.cast hF.1), fun i i' h => List.SortedLT.strictMono_get hsort h,
      fun i => hmem _ (List.get_mem _ _), fun i => hF.2 i.1 i.2 (hF.1 ▸ i.2)⟩
  choose x hx hxm hleg using hxs
  have hrow : ∀ n, StrictMono (legPlace n) ∧ ∀ i : Fin n, legPlace n i ∈ Ioo (0 : ℝ) 1 := fun n =>
    ⟨fun i j h => RibbonDiagramB.strictMono_rowY _ h, fun i => RibbonDiagramB.rowY_mem _ _⟩
  -- the columns
  have hchart := fun c => exists_couponChart
    (O := O ∩ N c ∩ (rest c)ᶜ) ((hO.inter (hNo c)).inter (hrestc c).isOpen_compl)
    (D.plaque_contDiff c) (D.plaque_immersion c)
    (fun q hq q' hq' e => (D.plaque_injective c c q q' hq hq' e).2) (hPO c)
    (γ := fun top i => legAt D c top i)
    (ν := fun top i t => D.framing ((D.graph.legs c top).get i).1
      (revParam ((D.graph.legs c top).get i).2 t))
    (fun top i => (D.strand_contDiff _).comp (revParam_contDiff _))
    (fun top i => (D.framing_contDiff _).comp (revParam_contDiff _))
    (hx c) (fun top => (hrow _).1) (hxm c) (fun top => (hrow _).2)
    (fun top i => by
      obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := hleg c top i
      have e0 : revParam ((D.graph.legs c top).get i).2 0 =
          level ((D.graph.legs c top).get i).2 := by
        cases ((D.graph.legs c top).get i).2 <;> simp [revParam, level]
      have hd := (((D.strand_contDiff ((D.graph.legs c top).get i).1).differentiable (by simp)
          (revParam ((D.graph.legs c top).get i).2 0)).hasDerivAt).scomp 0
        (hasDerivAt_revParam ((D.graph.legs c top).get i).2 0)
      refine ⟨?_, ⟨a, b, hb, ?_⟩, ?_⟩
      · show legAt D c top i (level false) = _
        rw [legAt, show level false = 0 from if_neg Bool.false_ne_true, e0]
        exact h1
      · rw [show level false = 0 from if_neg Bool.false_ne_true,
          show legAt D c top i = D.strand ((D.graph.legs c top).get i).1 ∘
            revParam ((D.graph.legs c top).get i).2 from rfl, hd.deriv, e0, ← h2]
        simp [outward]
      · simp only [show level false = 0 from if_neg Bool.false_ne_true, e0]
        exact h3)
    (η := 1 / 4) (by norm_num)
    (fun top i t ht ⟨q, hq, e⟩ =>
      ht.1.ne' (hshort c top i t ⟨ht.1.le, ht.2⟩ c q hq e.symm))
  choose δ₀ U Ψ fa fb fs τ hδ₀ hδ₀' hUo hcolU hΨ hinj hmaps hdet hsq hlegs using hchart
  choose hsmooth hatt hval hord hstr hlast using hlegs
  obtain ⟨δ, hδ, hδ3, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 3 ∧ ∀ c, δ ≤ δ₀ c := by
    have hne : (insert (1 / 4 : ℝ) (Finset.univ.image δ₀)).Nonempty := Finset.insert_nonempty _ _
    refine ⟨Finset.min' _ hne, (Finset.lt_min'_iff _ hne).2 fun y hy => ?_,
      lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) (by norm_num),
      fun c => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_univ c)))⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      exact hδ₀ c
  have hmono : ∀ c top i, StrictMonoOn (τ c top i) (Icc (2 / 3) 2) := fun c top i =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hsmooth c top i).2.2.2.continuous.continuousOn
      fun z hz => (hval c top i z (interior_subset hz)).2.2.2.1
  have hHs : ∀ top, ContDiff ℝ ∞ (heightAt top) := by
    rintro (_ | _)
    · exact contDiff_const.sub contDiff_id
    · exact contDiff_id
  have hside : ∀ top, ∀ z ∈ Icc (2 / 3 : ℝ) 2, heightAt top z ∈ Icc (-1 : ℝ) 2 := by
    rintro (_ | _) z hz <;> constructor <;> simp only [heightAt, if_true, Bool.false_eq_true,
      if_false] <;> linarith [hz.1, hz.2]
  have hcolmem : ∀ c top i, ∀ z ∈ Icc (2 / 3 : ℝ) 2,
      ((fa c top i z, fb c top i z, heightAt top z) : ℝ × ℝ × ℝ) ∈ column := fun c top i z hz =>
    ⟨⟨Ioo_subset_Icc_self (hval c top i z hz).1, Ioo_subset_Icc_self (hval c top i z hz).2.1⟩,
      hside top z hz⟩
  -- a point of the diagram in a column is on a leg
  have hstrand : ∀ c, ∀ p ∈ column, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      Ψ c p = D.strand r s → ∃ top i, ∃ z ∈ Icc (2 / 3 : ℝ) 2,
        ((D.graph.legs c top).get i).1 = r ∧
        s = revParam ((D.graph.legs c top).get i).2 (τ c top i z) ∧
        p = (fa c top i z, fb c top i z, heightAt top z) := by
    intro c p hp r s hs e
    obtain ⟨top, i, rfl, hi⟩ : s ∈ J c r := by
      by_contra h
      exact (hmaps c (hcolU c hp)).2 (Or.inr (mem_iUnion.2 ⟨r, s, ⟨hs, h⟩, e.symm⟩))
    have ht := (revParam_mem_Icc_iff (e := ((D.graph.legs c top).get i).2)).2 hs
    have hγ : legAt D c top i (revParam ((D.graph.legs c top).get i).2 s) = Ψ c p := by
      rw [legAt, revParam_revParam, e]
    obtain ⟨z, hz, hτ⟩ := hlast c top i _ ⟨ht.1, hi.le⟩ ⟨p, hp, hγ.symm⟩
    refine ⟨top, i, z, hz, rfl, by rw [hτ, revParam_revParam], hinj c (hcolU c hp)
      (hcolU c (hcolmem c top i z hz)) ?_⟩
    rw [← (hval c top i z hz).2.2.2.2.1, hτ, hγ]
  refine ⟨⟨δ, Ψ, U, fun c top i z => fa c top i (heightAt top z),
    fun c top i z => fb c top i (heightAt top z), fun c top i z => fs c top i (heightAt top z),
    hδ, hδ3, fun c => ⟨hUo c, hcolU c, hΨ c, hinj c, fun p hp => (hmaps c hp).1.1, hdet c⟩, ?_, hsq,
    fun c top i => ⟨(hsmooth c top i).1.comp (hHs top), (hsmooth c top i).2.1.comp (hHs top),
      (hsmooth c top i).2.2.1.comp (hHs top)⟩, fun c top i => ?_,
    fun c top i z hz =>
      ⟨(hval c top i _ (heightAt_mem hz)).1, (hval c top i _ (heightAt_mem hz)).2.1⟩,
    fun c top z hz => hord c top _ (heightAt_mem hz), fun c top i z hz => hstr c top i _ ?_, ?_⟩⟩
  · -- the columns are disjoint
    refine fun c c' hne => Set.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨a', ha', e⟩ := hp'
    exact Set.disjoint_left.1 (hNd hne) (hmaps c (hcolU c ha)).1.2
      (e ▸ (hmaps c' (hcolU c' ha')).1.2)
  · have e : heightAt top (1 / 3 + level top / 3) = 2 / 3 := by
      cases top <;> norm_num [heightAt, level]
    obtain ⟨h1, h2⟩ := hxm c top i
    refine ⟨by rw [e]; exact (hatt c top i).1, ?_, by
      rw [e, (hatt c top i).2.2.1]
      constructor <;> linarith⟩
    have h := ((hsmooth c top i).1.differentiable (by simp) _).hasDerivAt.comp _
      (hasDerivAt_heightAt top (1 / 3 + level top / 3))
    rw [e, (hatt c top i).2.1, zero_mul] at h
    exact h.deriv
  · have h := hδc c
    cases top <;>
      simp only [endHeights, heightAt, if_true, Bool.false_eq_true, if_false] at hz ⊢ <;>
      constructor <;> linarith [hz.1, hz.2]
  · -- the shape
    intro c
    have hΨd : ∀ p ∈ U c, DifferentiableAt ℝ (Ψ c) p := fun p hp =>
      ((hΨ c).contDiffAt ((hUo c).mem_nhds hp)).differentiableAt (by simp)
    have hin : ∀ top i, ∀ z ∈ legHeights top,
        ((fa c top i (heightAt top z), fb c top i (heightAt top z), z) : ℝ × ℝ × ℝ) ∈ U c :=
      fun top i z hz => by
        have h := hcolU c (hcolmem c top i _ (heightAt_mem hz))
        rwa [heightAt_heightAt] at h
    have hγ : ∀ top i, ∀ z ∈ legHeights top,
        Ψ c (fa c top i (heightAt top z), fb c top i (heightAt top z), z) =
          legAt D c top i (τ c top i (heightAt top z)) := fun top i z hz => by
      have h := (hval c top i _ (heightAt_mem hz)).2.2.2.2.1
      rw [heightAt_heightAt] at h
      exact h.symm
    have hder : ∀ top i, ∀ z ∈ legHeights top,
        fderiv ℝ (Ψ c) (fa c top i (heightAt top z), fb c top i (heightAt top z), z)
            (deriv (fun z => fa c top i (heightAt top z)) z,
              deriv (fun z => fb c top i (heightAt top z)) z, 1) =
          (deriv (τ c top i) (heightAt top z) * outward top *
            -outward ((D.graph.legs c top).get i).2) •
            deriv (D.strand ((D.graph.legs c top).get i).1)
              (revParam ((D.graph.legs c top).get i).2 (τ c top i (heightAt top z))) := by
      intro top i z hz
      obtain ⟨h1, h2, -, h4⟩ := hsmooth c top i
      have hl := (hΨd _ (hin top i z hz)).hasFDerivAt.comp_hasDerivAt z
        ((((h1.comp (hHs top)).differentiable (by simp) z).hasDerivAt).prodMk
          ((((h2.comp (hHs top)).differentiable (by simp) z).hasDerivAt).prodMk (hasDerivAt_id' z)))
      have hr := (((D.strand_contDiff ((D.graph.legs c top).get i).1).differentiable (by simp)
          _).hasDerivAt).scomp z
        ((hasDerivAt_revParam ((D.graph.legs c top).get i).2 (τ c top i (heightAt top z))).comp z
          ((h4.differentiable (by simp) _).hasDerivAt.comp z (hasDerivAt_heightAt top z)))
      have hu : UniqueDiffOn ℝ (legHeights top) := by
        cases top
        · exact uniqueDiffOn_Icc (by norm_num)
        · exact uniqueDiffOn_Icc (by norm_num)
      refine ((hu z hz).eq_deriv _ hl.hasDerivWithinAt
        (hr.hasDerivWithinAt.congr (fun w hw => hγ top i w hw) (hγ top i z hz))).trans ?_
      rw [mul_comm]
      rfl
    have hframe : ∀ top i, ∀ z ∈ legHeights top, ∃ μ > (0 : ℝ), ∃ k : ℝ,
        fderiv ℝ (Ψ c) (fa c top i (heightAt top z), fb c top i (heightAt top z), z)
            (1, fs c top i (heightAt top z), 0) =
          μ • D.framing ((D.graph.legs c top).get i).1
            (revParam ((D.graph.legs c top).get i).2 (τ c top i (heightAt top z))) +
          k • deriv (D.strand ((D.graph.legs c top).get i).1)
            (revParam ((D.graph.legs c top).get i).2 (τ c top i (heightAt top z))) := by
      intro top i z hz
      obtain ⟨μ, hμ, k, hk⟩ := (hval c top i _ (heightAt_mem hz)).2.2.2.2.2
      refine ⟨μ, hμ, k * -outward ((D.graph.legs c top).get i).2, ?_⟩
      rw [heightAt_heightAt] at hk
      rw [hk, show legAt D c top i = D.strand ((D.graph.legs c top).get i).1 ∘
            revParam ((D.graph.legs c top).get i).2 from rfl,
        ((((D.strand_contDiff _).differentiable (by simp) _).hasDerivAt).scomp _
          (hasDerivAt_revParam _ _)).deriv, smul_smul]
    have hdir : ∀ top (b : Fin D.graph.ribbons × Bool), outward (D.graph.upward b !top) *
        (outward top * -outward b.2) = outward (D.graph.dir b.1) := fun top b => by
      unfold RibbonGraphB.upward
      cases top <;> cases b.2 <;> cases D.graph.dir b.1 <;> norm_num [outward]
    ext w
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨hw, r, s, hs, x', hx', y', hy', k, rfl⟩, p, hp, e⟩
      obtain ⟨top, i, ζ, hζ, rfl, rfl, rfl⟩ :=
        hstrand c p (columnSlab_subset_column hp) r s hs e
      obtain ⟨z, rfl⟩ : ∃ z, ζ = heightAt top z := ⟨_, (heightAt_heightAt top ζ).symm⟩
      have hz : z ∈ legHeights top := heightAt_heightAt top z ▸ mem_legHeights hζ
      rw [heightAt_heightAt] at hp e
      obtain ⟨μ, hμ, k₀, hk₀⟩ := hframe top i z hz
      have hτ' := (hval c top i _ hζ).2.2.2.1
      have hne : deriv (τ c top i) (heightAt top z) * outward top *
          -outward ((D.graph.legs c top).get i).2 ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero hτ'.ne' ?_) ?_
        · cases top <;> norm_num [outward]
        · cases ((D.graph.legs c top).get i).2 <;> norm_num [outward]
      refine ⟨_, ⟨top, i, z, ⟨hz, hp.2⟩, x' / deriv (τ c top i) (heightAt top z), div_pos hx' hτ',
        y' / μ, div_pos hy' hμ, (k - y' / μ * k₀) / (deriv (τ c top i) (heightAt top z) *
          outward top * -outward ((D.graph.legs c top).get i).2), rfl⟩, ?_⟩
      simp only [push, e, map_add, map_smul, hder top i z hz, hk₀, smul_smul, Prod.mk.injEq,
        true_and, and_true]
      refine ⟨?_, ?_⟩
      · congr 1
        rw [← hdir top]
        field_simp
      · rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ y' hμ.ne', div_mul_cancel₀ _ hne,
          add_assoc, ← add_smul]
        congr 2
        ring
    · rintro ⟨_, ⟨top, i, z, ⟨hz, hz2⟩, x', hx', y', hy', k, rfl⟩, rfl⟩
      obtain ⟨μ, hμ, k₀, hk₀⟩ := hframe top i z hz
      obtain ⟨hfa, hfb, hτ, hτ', -, -⟩ := hval c top i _ (heightAt_mem hz)
      refine ⟨⟨hcube (hmaps c (hin top i z hz)).1.1, ((D.graph.legs c top).get i).1,
        revParam ((D.graph.legs c top).get i).2 (τ c top i (heightAt top z)),
        revParam_mem_Icc_iff.2 ⟨hτ.1, hτ.2.trans (by norm_num)⟩,
        x' * deriv (τ c top i) (heightAt top z), mul_pos hx' hτ', y' * μ, mul_pos hy' hμ,
        y' * k₀ + k * (deriv (τ c top i) (heightAt top z) * outward top *
          -outward ((D.graph.legs c top).get i).2), ?_⟩, _,
        ⟨⟨Ioo_subset_Icc_self hfa, Ioo_subset_Icc_self hfb⟩, hz2⟩, rfl⟩
      simp only [push, hγ top i z hz, legAt, map_add, map_smul, hder top i z hz, hk₀, smul_smul,
        Prod.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩
      · congr 1
        rw [← hdir top]
        ring
      · rw [smul_add, smul_smul, smul_smul, add_smul, add_assoc]

end FurtherTheorems.GeneralisedOrbifolds

end
