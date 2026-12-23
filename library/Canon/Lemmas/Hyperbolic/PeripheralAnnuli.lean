/-
The peripheral subgroups of a punctured surface and the annuli about its punctures.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.Surface.PuncturedDisc

/-!
# Peripheral subgroups and the annuli about the punctures

Let `M` be a compact surface and `P` its set of punctures.  Choose disjoint open discs about the
punctures; without the punctures they are annuli.  The subgroups of the fundamental group of `M`
without `P` that these annuli carry are the peripheral subgroups, whatever the annuli are.

## Main results

* `Hyperbolic.isPeripheralSubgroup_iff_exists_annulus`
-/

open Set Metric Function Topology unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- The subgroup carried by `A` along `γ` consists of the classes of the loops `γ⁻¹ · l · γ`, for
`l` a loop of the space that runs in `A`. -/
theorem mem_peripheralSubgroup_iff_exists_loop_mem {A : Set X} {x : X} {a : A}
    {γ : Path (a : X) x} {c : FundamentalGroup X x} :
    c ∈ peripheralSubgroupB A a γ ↔ ∃ l : Path (a : X) a, (∀ t, l t ∈ A) ∧
      c = fromPath (qmk (γ.symm.trans (l.trans γ))) := by
  rw [mem_peripheralSubgroup_iff_exists_loop]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l.map continuous_subtype_val, fun t => (l t).2, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨⟨fun t => ⟨l t, hl t⟩, l.continuous.subtype_mk _⟩, Subtype.ext l.source,
      Subtype.ext l.target⟩, rfl⟩

/-- A set and a part of it carry the same subgroups along the paths from the part, if every loop of
the set at the part can be pushed into the part. -/
theorem peripheralSubgroup_eq_of_subset {A B : Set X} (h : A ⊆ B) {x : X} {a : A}
    (γ : Path (a : X) x) (hl : ∀ l : Path (a : X) a, (∀ t, l t ∈ B) →
      ∃ l' : Path (a : X) a, (∀ t, l' t ∈ A) ∧ l.Homotopic l') :
    peripheralSubgroupB A a γ = peripheralSubgroupB B ⟨a, h a.2⟩ γ := by
  refine (peripheralSubgroup_mono h a γ).antisymm fun c hc => ?_
  obtain ⟨l, hlB, rfl⟩ := mem_peripheralSubgroup_iff_exists_loop_mem.1 hc
  obtain ⟨l', hlA, hll'⟩ := hl l hlB
  exact mem_peripheralSubgroup_iff_exists_loop_mem.2 ⟨l', hlA, congrArg fromPath
    (Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.refl _).hcomp (hll'.hcomp (.refl _))))⟩

end FundamentalGroup

open FundamentalGroup

namespace Hyperbolic

/-- Shrinking an annulus towards its puncture does not change the subgroups that it carries. -/
theorem peripheralSubgroup_image_eq_range {X : Type*} [TopologicalSpace X] {E : Set ℂ} {g : E → X}
    (h0 : (0 : ℂ) ∉ E) (hE : ∀ z ∈ E, ∀ t ∈ Ioc (0 : ℝ) 1, (t : ℂ) * z ∈ E) (hg : IsEmbedding g)
    {ε : ℝ} (hε : 0 < ε) {x a : X} (ha : a ∈ g '' {w | ‖(w : ℂ)‖ ≤ ε}) (γ : Path a x) :
    peripheralSubgroupB (g '' {w | ‖(w : ℂ)‖ ≤ ε}) ⟨a, ha⟩ γ =
      peripheralSubgroupB (range g) ⟨a, image_subset_range g _ ha⟩ γ := by
  obtain ⟨z, hz, rfl⟩ := ha
  refine peripheralSubgroup_eq_of_subset (a := ⟨g z, mem_image_of_mem g hz⟩)
    (image_subset_range g _) γ fun l hl => ?_
  have hpos (w : E) : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 fun h => h0 (h ▸ w.2)
  have ht (w : E) (t : I) : 1 - t * (1 - min 1 (ε / ‖(w : ℂ)‖)) ∈ Ioc (0 : ℝ) 1 := by
    have h1 : 0 < min 1 (ε / ‖(w : ℂ)‖) := lt_min one_pos (div_pos hε (hpos w))
    have h2 : min 1 (ε / ‖(w : ℂ)‖) ≤ 1 := min_le_left _ _
    constructor <;> nlinarith [t.2.1, t.2.2]
  let r : C(I × E, E) := ⟨fun q => ⟨((1 - q.1 * (1 - min 1 (ε / ‖(q.2 : ℂ)‖)) : ℝ) : ℂ) * q.2,
    hE _ q.2.2 _ (ht q.2 q.1)⟩, by
      have : Continuous fun q : I × E => ε / ‖(q.2 : ℂ)‖ :=
        continuous_const.div (by fun_prop) fun q => (hpos q.2).ne'
      fun_prop⟩
  have hr0 (w : E) : r (0, w) = w := Subtype.ext (by simp [r])
  have hrz (t : I) : r (t, z) = z := Subtype.ext (by
    simp [r, min_eq_left ((one_le_div (hpos z)).2 hz)])
  have hr1 (w : E) : ‖(r (1, w) : ℂ)‖ ≤ ε := by
    have h : (r (1, w) : ℂ) = (min 1 (ε / ‖(w : ℂ)‖) : ℝ) * w := by simp [r]
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_min zero_le_one
      (div_pos hε (hpos w)).le)]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_eq
      (div_mul_cancel₀ _ (hpos w).ne')
  let e := hg.toHomeomorph
  have hel (t : I) : g (e.symm ⟨l t, hl t⟩) = l t :=
    congrArg Subtype.val (e.apply_symm_apply ⟨l t, hl t⟩)
  let ζ : Path z z := ⟨⟨fun t => e.symm ⟨l t, hl t⟩, by fun_prop⟩,
    hg.injective ((hel 0).trans l.source), hg.injective ((hel 1).trans l.target)⟩
  let ζ' : Path z z := ⟨⟨fun t => r (1, ζ t), by fun_prop⟩, by simp [hrz], by simp [hrz]⟩
  have hζ : ζ.Homotopic ζ' := ⟨
    { toFun := fun q => r (q.1, ζ q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => hr0 _
      map_one_left := fun t => rfl
      prop' := by
        rintro t _ (rfl | rfl)
        · exact ((congrArg (fun w => r (t, w)) ζ.source).trans (hrz t)).trans ζ.source.symm
        · exact ((congrArg (fun w => r (t, w)) ζ.target).trans (hrz t)).trans ζ.target.symm }⟩
  refine ⟨ζ'.map hg.continuous, fun t => mem_image_of_mem g (hr1 _), ?_⟩
  have hl' : ζ.map hg.continuous = l := Path.ext (funext hel)
  exact hl' ▸ hζ.map ⟨g, hg.continuous⟩

variable {M : Type*} [TopologicalSpace M] {P : Set M}

/-- Near its centre a punctured disc that is closed in the surface lies close to the punctures. -/
theorem exists_forall_mem_of_isClosedEmbedding [CompactSpace M] {U : Set M} (hU : IsOpen U)
    (hP : P ⊆ U) {f : ↥(closedBall (0 : ℂ) 1 \ {0}) → (Pᶜ : Set M)} (hf : IsClosedEmbedding f) :
    ∃ ε ∈ Ioc (0 : ℝ) 1,
      ∀ u : ↥(closedBall (0 : ℂ) 1 \ {0}), ‖(u : ℂ)‖ ≤ ε → (f u : M) ∈ U := by
  have hK : IsCompact (Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' Uᶜ))) :=
    (hf.isCompact_preimage ((IsInducing.subtypeVal.isCompact_preimage_iff (by
      rw [Subtype.range_coe]
      exact compl_subset_compl.2 hP)).2 hU.isClosed_compl.isCompact)).image continuous_subtype_val
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds
    (show (0 : ℂ) ∉ Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' Uᶜ)) from
      fun ⟨u, _, hu⟩ => u.2.2 hu))
  refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, fun u hu => ?_⟩
  by_contra h
  refine hball (mem_ball_zero_iff.2 ?_) ⟨u, h, rfl⟩
  linarith [hu.trans (min_le_left _ _)]

/-- A punctured disc that comes arbitrarily close to the puncture of an annulus contains a smaller
annulus. -/
theorem exists_annulus_subset {X : Type*} [TopologicalSpace X] {g : ({0}ᶜ : Set ℂ) → X}
    (hg : IsOpenEmbedding g) {f : ↥(closedBall (0 : ℂ) 1 \ {0}) → X} (hf : IsClosedEmbedding f)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hfg : ∀ u : ↥(closedBall (0 : ℂ) 1 \ {0}), ‖(u : ℂ)‖ ≤ ε → f u ∈ range g)
    (hcl : ∀ δ > 0, ∃ (u : ↥(closedBall (0 : ℂ) 1 \ {0})) (z : ({0}ᶜ : Set ℂ)),
      ‖(u : ℂ)‖ < ε ∧ ‖(z : ℂ)‖ < δ ∧ f u = g z) :
    ∃ δ > 0, g '' {z | ‖(z : ℂ)‖ ≤ δ} ⊆ f '' {u | ‖(u : ℂ)‖ ≤ ε} := by
  have hsub (u : ↥(ball (0 : ℂ) ε \ {0})) : (u : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} :=
    ⟨mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 u.2.1).le.trans hε.2), u.2.2⟩
  have hlt (u : ↥(ball (0 : ℂ) ε \ {0})) : ‖(u : ℂ)‖ < ε := mem_ball_zero_iff.1 u.2.1
  -- the interior of the disc in the coordinate of the annulus
  let e := hg.isEmbedding.toHomeomorph
  let h : ↥(ball (0 : ℂ) ε \ {0}) → ℂ := fun u =>
    e.symm ⟨f ⟨u, hsub u⟩, hfg ⟨u, hsub u⟩ (hlt u).le⟩
  have hh (u : ↥(ball (0 : ℂ) ε \ {0})) :
      g (e.symm ⟨f ⟨u, hsub u⟩, hfg ⟨u, hsub u⟩ (hlt u).le⟩) = f ⟨u, hsub u⟩ :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hV : IsOpen (range h) := by
    have : Nonempty ↥(ball (0 : ℂ) ε \ {0}) := by
      obtain ⟨u, -, hu, -⟩ := hcl 1 one_pos
      exact ⟨⟨u, mem_ball_zero_iff.2 hu, u.2.2⟩⟩
    refine (Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ) (F := ℂ) rfl continuous_id
      injective_id (fun q => ⟨(isOpen_ball.sdiff isClosed_singleton).isOpenEmbedding_subtypeVal
        |>.toOpenPartialHomeomorph _, mem_univ q⟩)
      (fun q => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ q⟩) ?_ fun u v huv => ?_).isOpen_range
    · exact continuous_subtype_val.comp (e.symm.continuous.comp
        ((hf.continuous.comp (by fun_prop)).subtype_mk _))
    · exact Subtype.ext (Subtype.mk.inj (hf.injective ((hh u).symm.trans
        ((congrArg g (Subtype.ext huv)).trans (hh v)))))
  have hW : IsOpen (Subtype.val '' (g ⁻¹' (f '' {u | ‖(u : ℂ)‖ ≤ ε})ᶜ) : Set ℂ) :=
    isOpen_compl_singleton.isOpenMap_subtype_val _ ((hf.isClosedMap _ (isClosed_le
      (by fun_prop) continuous_const)).isOpen_compl.preimage hg.continuous)
  -- the rim stays away from the puncture
  have hK : IsCompact (Subtype.val '' (g ⁻¹' (f '' {u | ‖(u : ℂ)‖ = ε})) : Set ℂ) := by
    refine ((hg.isEmbedding.isInducing.isCompact_preimage_iff ?_).2 (IsCompact.image ?_
      hf.continuous)).image continuous_subtype_val
    · rintro _ ⟨u, hu, rfl⟩
      exact hfg u hu.le
    · rw [IsInducing.subtypeVal.isCompact_iff]
      convert isCompact_sphere (0 : ℂ) ε
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨u, hu, rfl⟩
        exact mem_sphere_zero_iff_norm.2 hu
      · rw [mem_sphere_zero_iff_norm] at hz
        exact ⟨⟨z, mem_closedBall_zero_iff.2 (hz.le.trans hε.2), norm_pos_iff.1 (hz ▸ hε.1)⟩,
          hz, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds
    (show (0 : ℂ) ∉ _ from fun ⟨z, _, hz⟩ => z.2 hz))
  have hcov := (PuncturedDisc.isPreconnected_punctured_closedBall (δ / 2))
    |>.subset_left_of_subset_union hV hW ?_ ?_ ?_
  · refine ⟨δ / 2, half_pos hδ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu⟩ := hcov ⟨norm_pos_iff.2 z.2, hz⟩
    exact ⟨⟨u, hsub u⟩, (hlt u).le, (hh u).symm.trans (congrArg g (Subtype.ext hu))⟩
  · rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨z, hz, hzu⟩
    exact hz ⟨⟨u, hsub u⟩, (hlt u).le, (hh u).symm.trans (congrArg g (Subtype.ext hzu.symm))⟩
  · rintro z ⟨hz, hzδ⟩
    by_cases hzT : g ⟨z, norm_pos_iff.1 hz⟩ ∈ f '' {u | ‖(u : ℂ)‖ ≤ ε}
    · obtain ⟨u, hu, huz⟩ := hzT
      have hu' : ‖(u : ℂ)‖ < ε := lt_of_le_of_ne hu fun h => hball
        (mem_ball_zero_iff.2 (by linarith)) ⟨⟨z, norm_pos_iff.1 hz⟩, ⟨u, h, huz⟩, rfl⟩
      have hzu := hg.injective ((hh ⟨u, mem_ball_zero_iff.2 hu', u.2.2⟩).trans huz)
      exact .inl ⟨_, congrArg Subtype.val hzu⟩
    · exact .inr ⟨_, hzT, rfl⟩
  · obtain ⟨u, z, hu, hz, huz⟩ := hcl (δ / 2) (half_pos hδ)
    exact ⟨z, ⟨norm_pos_iff.2 z.2, hz.le⟩, ⟨u, mem_ball_zero_iff.2 hu, u.2.2⟩, congrArg Subtype.val
      (hg.injective ((hh _).trans huz))⟩

/-- The punctured closed unit disc is path connected. -/
theorem pathConnectedSpace_puncturedDisc :
    PathConnectedSpace ↥(closedBall (0 : ℂ) 1 \ {0}) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  have h : closedBall (0 : ℂ) 1 \ {0} = Complex.exp '' {w | w.re ≤ 0} := by
    ext z
    refine ⟨fun hz => ⟨Complex.log z, ?_, Complex.exp_log hz.2⟩, ?_⟩
    · exact (Complex.log_re z).trans_le (Real.log_nonpos (norm_nonneg _)
        (mem_closedBall_zero_iff.1 hz.1))
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_closedBall_zero_iff.2 ((Complex.norm_exp w).trans_le (Real.exp_le_one_iff.2 hw)),
        Complex.exp_ne_zero w⟩
  rw [h]
  exact ((convex_halfSpace_re_le 0).isPathConnected ⟨0, le_refl (0 : ℝ)⟩).image
    Complex.continuous_exp

section Annuli

variable {d : M → ℂ → M} (hd : ∀ p ∈ P, IsOpenEmbedding (d p)) (h0 : ∀ p ∈ P, d p 0 = p)
  (hP : P.PairwiseDisjoint fun p => range (d p)) {p : M} (hp : p ∈ P)
include hd hP hp

/-- A disc about a puncture is an annulus in the surface. -/
theorem exists_annulus (h0 : ∀ p ∈ P, d p 0 = p) : ∃ g : ({0}ᶜ : Set ℂ) → (Pᶜ : Set M),
    IsOpenEmbedding g ∧ (∀ z, (g z : M) = d p z) ∧ range g = Subtype.val ⁻¹' range (d p) := by
  have hdP (z : ({0}ᶜ : Set ℂ)) : d p z ∈ Pᶜ := fun h => z.2 <| (hd p hp).injective <|
    (hP.elim_set hp h (d p z) ⟨z, rfl⟩ ⟨0, h0 _ h⟩).symm.trans (h0 p hp).symm
  let g : ({0}ᶜ : Set ℂ) → (Pᶜ : Set M) := fun z => ⟨d p z, hdP z⟩
  have hr : range g = Subtype.val ⁻¹' range (d p) := by
    refine Subset.antisymm (by rintro _ ⟨z, rfl⟩; exact ⟨z, rfl⟩) fun x ⟨z, hz⟩ => ?_
    have : z ≠ 0 := fun h => x.2 (hz ▸ h ▸ (h0 p hp).symm ▸ hp)
    exact ⟨⟨z, this⟩, Subtype.ext hz⟩
  have hg : Subtype.val ∘ g = d p ∘ Subtype.val := rfl
  exact ⟨g, ⟨.of_comp (((hd p hp).continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val (hg ▸ (hd p hp).isEmbedding.comp .subtypeVal),
    hr ▸ (hd p hp).isOpen_range.preimage continuous_subtype_val⟩, fun z => rfl, hr⟩

/-- A connected part of the discs about the punctures lies in one of them. -/
theorem subset_range_of_isPreconnected {S : Set M} (hS : IsPreconnected S)
    (hSd : S ⊆ ⋃ p ∈ P, range (d p)) (hSp : (S ∩ range (d p)).Nonempty) : S ⊆ range (d p) := by
  refine hS.subset_left_of_subset_union (hd p hp).isOpen_range
    (isOpen_biUnion fun q (hq : q ∈ P \ {p}) => (hd q hq.1).isOpen_range) ?_ (fun x hx => ?_) hSp
  · exact disjoint_iUnion₂_right.2 fun q hq => hP hp hq.1 (Ne.symm hq.2)
  · obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 (hSd hx)
    by_cases hqp : q = p
    · exact .inl (hqp ▸ h)
    · exact .inr (mem_iUnion₂.2 ⟨q, ⟨hq, hqp⟩, h⟩)

/-- One annulus carries the same subgroups as all of them. -/
theorem peripheralSubgroup_annulus {a x : (Pᶜ : Set M)} (ha : (a : M) ∈ range (d p))
    (γ : Path a x) : peripheralSubgroupB (Subtype.val ⁻¹' range (d p)) ⟨a, ha⟩ γ =
      peripheralSubgroupB (Subtype.val ⁻¹' ⋃ p ∈ P, range (d p)) ⟨a, mem_biUnion hp ha⟩ γ :=
  peripheralSubgroup_eq_of_subset (a := ⟨a, ha⟩)
    (preimage_mono (subset_biUnion_of_mem (u := fun p => range (d p)) hp)) γ fun l hl =>
      ⟨l, fun t => subset_range_of_isPreconnected hd hP hp
        (isPreconnected_range (f := fun t => (l t : M)) (by fun_prop)) (range_subset_iff.2 hl)
        ⟨_, ⟨0, congrArg Subtype.val l.source⟩, ha⟩ (mem_range_self t), .refl l⟩

omit hp
include h0

/-- Near its centre a punctured disc that is closed in the surface lies in one of the annuli. -/
theorem exists_forall_mem_range [CompactSpace M]
    {f : ↥(closedBall (0 : ℂ) 1 \ {0}) → (Pᶜ : Set M)} (hf : IsClosedEmbedding f) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ p ∈ P,
      ∀ u : ↥(closedBall (0 : ℂ) 1 \ {0}), ‖(u : ℂ)‖ ≤ ε → (f u : M) ∈ range (d p) := by
  obtain ⟨ε, hε, hU⟩ := exists_forall_mem_of_isClosedEmbedding
    (isOpen_biUnion fun p hp => (hd p hp).isOpen_range)
    (fun p hp => mem_biUnion hp ⟨0, h0 p hp⟩) hf
  have hA : IsPreconnected ((fun u => (f u : M)) '' {u | ‖(u : ℂ)‖ ≤ ε}) := by
    refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp hf.continuous).continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert PuncturedDisc.isPreconnected_punctured_closedBall ε using 1
    ext z
    refine ⟨?_, fun hz => ⟨⟨z, mem_closedBall_zero_iff.2 (hz.2.trans hε.2),
      norm_pos_iff.1 hz.1⟩, hz.2, rfl⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact ⟨norm_pos_iff.2 u.2.2, hu⟩
  have hu₀ : ‖((ε : ℝ) : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le]
  let u₀ : ↥(closedBall (0 : ℂ) 1 \ {0}) := ⟨ε, mem_closedBall_zero_iff.2 (hu₀.le.trans hε.2),
    Complex.ofReal_ne_zero.2 hε.1.ne'⟩
  obtain ⟨p, hp, hp₀⟩ := mem_iUnion₂.1 (hU u₀ hu₀.le)
  exact ⟨ε, hε, p, hp, fun u hu => subset_range_of_isPreconnected hd hP hp hA (by
    rintro _ ⟨v, hv, rfl⟩
    exact hU v hv) ⟨_, mem_image_of_mem _ hu₀.le, hp₀⟩ (mem_image_of_mem _ hu)⟩

variable {x₀ : (Pᶜ : Set M)} [CompactSpace M]

/-- The annuli carry the peripheral subgroups. -/
theorem exists_eq_of_isPeripheralSubgroup {π : Subgroup (FundamentalGroup (Pᶜ : Set M) x₀)}
    (hπ : IsPeripheralSubgroup x₀ π) :
    ∃ (a : (Subtype.val ⁻¹' ⋃ p ∈ P, range (d p) : Set (Pᶜ : Set M)))
      (γ : Path (a : (Pᶜ : Set M)) x₀),
      π = peripheralSubgroupB (Subtype.val ⁻¹' ⋃ p ∈ P, range (d p)) a γ := by
  obtain ⟨f, hf, ⟨_, w, rfl⟩, γ, rfl⟩ := hπ
  obtain ⟨ε, hε, p, hp, hfp⟩ := exists_forall_mem_range hd h0 hP hf
  obtain ⟨g, hg, hgd, hgr⟩ := exists_annulus hd hP hp h0
  obtain ⟨δ, hδ, hsub⟩ := exists_annulus_subset hg hf hε (fun u hu => hgr ▸ hfp u hu)
    fun δ hδ => by
      obtain ⟨ε', hε', hU⟩ := exists_forall_mem_of_isClosedEmbedding
        (isOpen_biUnion fun p hp => (hd p hp).isOpenMap _ isOpen_ball)
        (fun p hp => mem_biUnion hp ⟨0, mem_ball_self hδ, h0 p hp⟩) hf
      have hr : 0 < min ε' (ε / 2) := lt_min hε'.1 (half_pos hε.1)
      have hr' : ‖((min ε' (ε / 2) : ℝ) : ℂ)‖ = min ε' (ε / 2) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
      let u : ↥(closedBall (0 : ℂ) 1 \ {0}) := ⟨(min ε' (ε / 2) : ℝ), mem_closedBall_zero_iff.2
        (hr'.le.trans ((min_le_left _ _).trans hε'.2)), Complex.ofReal_ne_zero.2 hr.ne'⟩
      have hu : ‖(u : ℂ)‖ < ε := (hr'.le.trans (min_le_right _ _)).trans_lt (half_lt_self hε.1)
      obtain ⟨q, hq, z, hz, hzu⟩ := mem_iUnion₂.1 (hU u (hr'.le.trans (min_le_left _ _)))
      obtain rfl := hP.elim_set hp hq _ (hfp u hu.le) ⟨z, hzu⟩
      obtain ⟨z', hz'⟩ : f u ∈ range g := hgr ▸ hfp u hu.le
      have : (z' : ℂ) = z := (hd p hp).injective ((hgd z').symm.trans
        ((congrArg Subtype.val hz').trans hzu.symm))
      exact ⟨u, z', hu, this ▸ mem_ball_zero_iff.1 hz, hz'.symm⟩
  have hδ' : ‖((δ : ℝ) : ℂ)‖ ≤ δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ.le]
  obtain ⟨u, hu, hub⟩ := hsub ⟨⟨δ, Complex.ofReal_ne_zero.2 hδ.ne'⟩, hδ', rfl⟩
  have hu' : f u ∈ g '' {z | ‖(z : ℂ)‖ ≤ δ} := hub ▸ ⟨_, hδ', rfl⟩
  have := pathConnectedSpace_puncturedDisc
  let β : Path (⟨f u, u, rfl⟩ : range f) ⟨f w, w, rfl⟩ :=
    (PathConnectedSpace.somePath u w).map (f := fun v => (⟨f v, v, rfl⟩ : range f))
      (hf.continuous.subtype_mk _)
  refine ⟨⟨f u, mem_biUnion hp (hfp u hu)⟩, (β.map continuous_subtype_val).trans γ, ?_⟩
  rw [← peripheralSubgroup_path_in (range f) β γ, ← peripheralSubgroup_annulus hd hP hp (hfp u hu)]
  have h1 := peripheralSubgroup_image_eq_range (E := closedBall 0 1 \ {0}) (fun h => h.2 rfl)
    (fun z hz t ht => ⟨mem_closedBall_zero_iff.2 ((norm_mul_le_of_le ((Complex.norm_real t).trans_le
      ((Real.norm_of_nonneg ht.1.le).trans_le ht.2)) (mem_closedBall_zero_iff.1 hz.1)).trans_eq
      (one_mul 1)), mul_ne_zero (Complex.ofReal_ne_zero.2 ht.1.ne') hz.2⟩)
    hf.isEmbedding hε.1 ⟨u, hu, rfl⟩ ((β.map continuous_subtype_val).trans γ)
  have h2 := peripheralSubgroup_image_eq_range (E := {0}ᶜ) (fun h => h rfl) (fun z hz t ht =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 ht.1.ne') hz) hg.isEmbedding hδ hu'
    ((β.map continuous_subtype_val).trans γ)
  refine le_antisymm (h1.ge.trans (peripheralSubgroup_mono ?_ ⟨f u, _⟩ _))
    ((peripheralSubgroup_mono hgr.ge ⟨f u, hfp u hu⟩ _).trans (h2.ge.trans
      ((peripheralSubgroup_mono hsub ⟨f u, hu'⟩ _).trans h1.le)))
  rintro _ ⟨v, hv, rfl⟩
  exact hfp v hv

/-- **The peripheral subgroups of a punctured surface** are the subgroups that annuli about the
punctures carry, for any one choice of disjoint annuli. -/
theorem isPeripheralSubgroup_iff_exists_annulus [T2Space M]
    {π : Subgroup (FundamentalGroup (Pᶜ : Set M) x₀)} :
    IsPeripheralSubgroup x₀ π ↔
      ∃ (a : (Subtype.val ⁻¹' ⋃ p ∈ P, range (d p) : Set (Pᶜ : Set M)))
        (γ : Path (a : (Pᶜ : Set M)) x₀),
        π = peripheralSubgroupB (Subtype.val ⁻¹' ⋃ p ∈ P, range (d p)) a γ := by
  refine ⟨exists_eq_of_isPeripheralSubgroup hd h0 hP, ?_⟩
  rintro ⟨⟨a, ha⟩, γ, rfl⟩
  obtain ⟨p, hp, hap⟩ := mem_iUnion₂.1 ha
  obtain ⟨g, hg, hgd, hgr⟩ := exists_annulus hd hP hp h0
  obtain ⟨z, rfl⟩ : a ∈ range g := hgr ▸ hap
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2
  have hz' : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
  let f : ↥(closedBall (0 : ℂ) 1 \ {0}) → (Pᶜ : Set M) := fun u =>
    g ⟨(‖(z : ℂ)‖ : ℝ) * u, mul_ne_zero hz' u.2.2⟩
  have hfr : range f = g '' {w | ‖(w : ℂ)‖ ≤ ‖(z : ℂ)‖} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [mem_ofPred_eq, norm_mul, Complex.norm_real, norm_norm]
      exact mul_le_of_le_one_right hz.le (mem_closedBall_zero_iff.1 u.2.1)
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨⟨w / (‖(z : ℂ)‖ : ℝ), ?_, div_ne_zero w.2 hz'⟩,
        congrArg g (Subtype.ext (mul_div_cancel₀ _ hz'))⟩
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, norm_norm]
      exact (div_le_one hz).2 hw
  have hf : IsClosedEmbedding f := by
    refine ⟨hg.isEmbedding.comp (.of_comp (by fun_prop) continuous_subtype_val
      ((Homeomorph.mulLeft₀ _ hz').isEmbedding.comp .subtypeVal)), ?_⟩
    convert ((isCompact_closedBall (0 : ℂ) ‖(z : ℂ)‖).image (hd p hp).continuous).isClosed.preimage
      (continuous_subtype_val : Continuous (Subtype.val : (Pᶜ : Set M) → M)) using 1
    rw [hfr]
    ext x
    refine ⟨fun ⟨w, hw, hwx⟩ => ⟨w, mem_closedBall_zero_iff.2 hw, hwx ▸ (hgd w).symm⟩,
      fun ⟨w, hw, hwx⟩ => ?_⟩
    obtain ⟨w', rfl⟩ : x ∈ range g := hgr ▸ ⟨w, hwx⟩
    obtain rfl := (hd p hp).injective (hwx.trans (hgd w'))
    exact ⟨w', mem_closedBall_zero_iff.1 hw, rfl⟩
  have hzf : g z ∈ g '' {w | ‖(w : ℂ)‖ ≤ ‖(z : ℂ)‖} := ⟨z, le_refl ‖(z : ℂ)‖, rfl⟩
  have h2 := peripheralSubgroup_image_eq_range (E := {0}ᶜ) (fun h => h rfl) (fun z hz t ht =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 ht.1.ne') hz) hg.isEmbedding hz hzf γ
  refine ⟨f, hf, ⟨g z, hfr ▸ hzf⟩, γ, ?_⟩
  rw [← peripheralSubgroup_annulus hd hP hp hap]
  exact le_antisymm ((peripheralSubgroup_mono hgr.ge ⟨g z, hap⟩ γ).trans (h2.ge.trans
    (peripheralSubgroup_mono hfr.ge ⟨g z, hzf⟩ γ))) ((peripheralSubgroup_mono hfr.le
    ⟨g z, hfr ▸ hzf⟩ γ).trans (h2.le.trans (peripheralSubgroup_mono hgr.le ⟨g z, z, rfl⟩ γ)))

end Annuli

end Hyperbolic
