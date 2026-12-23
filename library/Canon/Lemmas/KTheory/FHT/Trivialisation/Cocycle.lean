/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.SplittingFamily
import Canon.Lemmas.KTheory.Sections.FixedFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Linear lifts of the action on frames near a fixed point

Let a compact group act on a space `B` with a fixed point `b₀` and let `q` be a family of frames
of a twisting over `B`, moved by the group like a strongly continuous representation at `b₀`.  The
unitary operators that compare `g • q b` with `q (g • b)` are determined up to scalars; near `b₀`
they have continuous lifts with positive inner product against the representation, whose defect
is the exponential of a small real cocycle, and the average of that cocycle corrects the lifts to
a cocycle.

## Main results

* `KTheory.CompactOperatorBundle.exists_lift`: the normalised lifts.
* `KTheory.CompactOperatorBundle.exists_cocycle`: the cocycle.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unitary operator multiplied by a number of absolute value one. -/
def circleSmul (z : Circle) (u : unitary (H →L[ℂ] H)) : unitary (H →L[ℂ] H) :=
  ⟨(z : ℂ) • (u : H →L[ℂ] H), Unitary.mem_iff.2 ⟨by
    rw [star_smul, smul_mul_smul_comm, Unitary.star_mul_self_of_mem u.2, Complex.star_def,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul], by
    rw [star_smul, smul_mul_smul_comm, Unitary.mul_star_self_of_mem u.2, Complex.star_def,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩⟩

/-- The operator of a multiple. -/
@[simp]
theorem coe_circleSmul (z : Circle) (u : unitary (H →L[ℂ] H)) :
    (circleSmul z u : H →L[ℂ] H) = (z : ℂ) • (u : H →L[ℂ] H) := rfl

/-- A family of points near a fixed point whose translates all lie near it is a neighbourhood. -/
theorem exists_isOpen_invariant {G B : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B] {b₀ : B}
    (hb₀ : ∀ g : G, g • b₀ = b₀) {N : Set B} (hN : N ∈ 𝓝 b₀) :
    ∃ S, IsOpen S ∧ b₀ ∈ S ∧ (∀ g : G, ∀ b ∈ S, g • b ∈ S) ∧ S ⊆ N := by
  obtain ⟨O, hON, hO, hb⟩ := mem_nhds_iff.1 hN
  refine ⟨{b | ∀ g : G, g • b ∈ O}, ?_, fun g => (hb₀ g).symm ▸ hb, fun g b hb' g' => ?_,
    fun b hb' => hON (one_smul G b ▸ hb' 1)⟩
  · refine isOpen_iff_mem_nhds.2 fun b hb' => ?_
    obtain ⟨u, v, hu, hv, hGu, hbv, huv⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := b)) (hO.preimage (continuous_smul : Continuous fun z : G × B =>
        z.1 • z.2)) (fun z hz => by rw [mem_preimage, (hz.2 : z.2 = b)]; exact hb' z.1)
    exact mem_of_superset (hv.mem_nhds (hbv rfl)) fun c hc g =>
      huv (show (g, c) ∈ u ×ˢ v from ⟨hGu (mem_univ g), hc⟩)
  · rw [smul_smul]
    exact hb' _

/-- A property that holds near each point over a fixed point holds over a neighbourhood of it. -/
theorem eventually_forall_of_forall_nhds {Y B : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace B] {b₀ : B} {p : Y → B → Prop}
    (h : ∀ y, ∀ᶠ z : Y × B in 𝓝 (y, b₀), p z.1 z.2) : ∀ᶠ b in 𝓝 b₀, ∀ y, p y b := by
  have h' : {z : Y × B | p z.1 z.2} ∈ 𝓝ˢ (univ ×ˢ {b₀}) :=
    mem_nhdsSet_iff_forall.2 fun z hz => by
      rw [show z = (z.1, b₀) from Prod.ext rfl hz.2]
      exact h z.1
  obtain ⟨O, hO, hsub, hOp⟩ := mem_nhdsSet_iff_exists.1 h'
  obtain ⟨u, v, hu, hv, hGu, hbv, huv⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton (x := b₀)) hO hsub
  exact mem_of_superset (hv.mem_nhds (hbv rfl)) fun c hc y =>
    hOp (huv (show (y, c) ∈ u ×ˢ v from ⟨hGu (mem_univ y), hc⟩))

namespace CompactOperatorBundle

variable {G X P B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P]
  [MulAction G P] (τ : CompactOperatorBundle G X H P) [TopologicalSpace B] [MulAction G B]
  [ContinuousSMul G B]

omit [IsTopologicalGroup G] in
/-- The unitary operators that move the frames of a family continuously conjugate compact
operators continuously, whatever their phases. -/
theorem exists_isOpen_continuousOn_conj {b₀ : B} (hb₀ : ∀ g : G, g • b₀ = b₀) {q : B → P}
    (hq : Continuous q) (hproj : ∀ (g : G) b, τ.proj (g • q b) = τ.proj (q (g • b))) :
    ∃ (S : Set B) (u : G → B → unitary (H →L[ℂ] H)), IsOpen S ∧ b₀ ∈ S ∧
      (∀ g : G, ∀ b ∈ S, g • b ∈ S) ∧ (∀ g b, g • q b = τ.act (q (g • b)) (u g b)) ∧
      ∀ T : H →L[ℂ] H, IsCompactOperator T → ContinuousOn
        (fun z : G × B => star (u z.1 z.2 : H →L[ℂ] H) * T * (u z.1 z.2 : H →L[ℂ] H))
        (univ ×ˢ S) := by
  choose u hu using fun g b => τ.exists_act_eq (q (g • b)) (g • q b) (hproj g b).symm
  obtain ⟨U, hU, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (τ.proj (q b₀))
  obtain ⟨S, hS, hbS, hSinv, hSU⟩ := exists_isOpen_invariant hb₀
    ((hU.preimage (τ.continuous_proj.comp hq)).mem_nhds (show b₀ ∈ _ from hx))
  refine ⟨S, u, hS, hbS, hSinv, fun g b => (hu g b).symm, fun T hT => ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hm₁ : ∀ z : (univ ×ˢ S : Set (G × B)), q (z.1.1 • z.1.2) ∈ τ.proj ⁻¹' U := fun z =>
    hSU (hSinv _ _ z.2.2)
  have hm₂ : ∀ z : (univ ×ˢ S : Set (G × B)), z.1.1 • q z.1.2 ∈ τ.proj ⁻¹' U := fun z => by
    rw [mem_preimage, hproj]
    exact hm₁ z
  have h₁ : Continuous fun z : (univ ×ˢ S : Set (G × B)) => (φ ⟨_, hm₁ z⟩).2 :=
    continuous_snd.comp (φ.continuous.comp ((hq.comp ((continuous_fst.comp
      continuous_subtype_val).smul (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
  have h₂ : Continuous fun z : (univ ×ˢ S : Set (G × B)) => (φ ⟨_, hm₂ z⟩).2 :=
    continuous_snd.comp (φ.continuous.comp ((τ.continuous_smul.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (hq.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _))
  refine (Frame.continuous_apply_comp h₂ (Frame.continuous_inverse h₁ hT)
    fun z => Frame.isCompactOperator_inverse _ hT).congr fun z => ?_
  have hm : τ.act (q (z.1.1 • z.1.2)) (u z.1.1 z.1.2) ∈ τ.proj ⁻¹' U := by
    rw [hu]
    exact hm₂ z
  have he : (φ ⟨_, hm₂ z⟩).2 = (φ ⟨_, hm₁ z⟩).2.act (u z.1.1 z.1.2) := by
    rw [← hφ₂ ⟨_, hm₁ z⟩ (u z.1.1 z.1.2) hm]
    congr 2
    exact Subtype.ext (hu _ _).symm
  rw [he, Frame.act_apply, Frame.apply_inverse]
  rfl

variable {π : G →* unitary (H →L[ℂ] H)} (hπ : ∀ v, Continuous fun g => (π g : H →L[ℂ] H) v)

omit [IsTopologicalGroup G] in
include hπ in
/-- **Near a fixed point the comparison of the frames has continuous lifts**, the representation
at the point. -/
theorem exists_lift {b₀ : B} (hb₀ : ∀ g : G, g • b₀ = b₀) {q : B → P} (hq : Continuous q)
    (hproj : ∀ (g : G) b, τ.proj (g • q b) = τ.proj (q (g • b)))
    (hp : ∀ g, g • q b₀ = τ.act (q b₀) (π g)) :
    ∃ (S : Set B) (U : G → B → unitary (H →L[ℂ] H)), IsOpen S ∧ b₀ ∈ S ∧
      (∀ g : G, ∀ b ∈ S, g • b ∈ S) ∧
      (∀ v, ContinuousOn (fun z : G × B => (U z.1 z.2 : H →L[ℂ] H) v) (univ ×ˢ S)) ∧
      (∀ g b, g • q b = τ.act (q (g • b)) (U g b)) ∧ ∀ g, U g b₀ = π g := by
  classical
  obtain ⟨S₁, u, hS₁, hb₁, hS₁inv, hu, hconj⟩ := τ.exists_isOpen_continuousOn_conj hb₀ hq hproj
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  have hu₀ : ∀ g, ∃ a : ℂ, ‖a‖ = 1 ∧ (u g b₀ : H →L[ℂ] H) = a • (π g : H →L[ℂ] H) := fun g => by
    obtain ⟨a, ha⟩ := (τ.act_eq_act_iff (q b₀) _ _).1
      (((congrArg (fun b => τ.act (q b) (u g b₀)) (hb₀ g)).symm.trans (hu g b₀).symm).trans (hp g))
    refine ⟨a, ?_, ha⟩
    have h := congrArg (fun A : H →L[ℂ] H => ‖A v‖) ha
    simpa [norm_smul, hv, Unitary.norm_map] using h.symm
  let c : G → B → ℂ := fun g b => inner ℂ ((π g : H →L[ℂ] H) v) ((u g b : H →L[ℂ] H) v)
  -- limits of the operators along ultrafilters
  have hlim : ∀ (z₀ : G × B), z₀.2 ∈ S₁ → ∀ l : Ultrafilter (G × B),
      (l : Filter (G × B)) ≤ 𝓝[univ ×ˢ S₁] z₀ → ∃ a : ℂ, ‖a‖ = 1 ∧
        (∀ x, Tendsto (fun z : G × B => (u z.1 z.2 : H →L[ℂ] H) x) l
          (𝓝 (a • (u z₀.1 z₀.2 : H →L[ℂ] H) x))) ∧
        Tendsto (fun z : G × B => c z.1 z.2) l (𝓝 (a * c z₀.1 z₀.2)) := by
    intro z₀ hz₀ l hl
    obtain ⟨w, ⟨a, ha⟩, hw⟩ := exists_tendsto_apply l (u := fun z : G × B => u z.1 z.2)
      (u₀ := u z₀.1 z₀.2) fun T hT => ((hconj T hT) z₀ ⟨mem_univ _, hz₀⟩).mono_left hl
    refine ⟨a, ?_, fun x => by simpa [ha] using hw x, ?_⟩
    · have h := congrArg (fun A : H →L[ℂ] H => ‖A v‖) ha
      simpa [norm_smul, hv, Unitary.norm_map] using h.symm
    · have h := ((((hπ v).comp continuous_fst).tendsto z₀).mono_left
        (hl.trans nhdsWithin_le_nhds)).inner (𝕜 := ℂ) (hw v)
      simpa [c, ha, inner_smul_right] using h
  have hne : ∀ g, ∀ᶠ z : G × B in 𝓝 (g, b₀), c z.1 z.2 ≠ 0 := fun g => by
    by_contra hcon
    rw [not_eventually] at hcon
    have hne' : (𝓝[univ ×ˢ S₁] (g, b₀) ⊓ 𝓟 {z | ¬ c z.1 z.2 ≠ 0}).NeBot := by
      rw [← frequently_mem_iff_neBot, nhdsWithin_eq_nhds.2
        ((isOpen_univ.prod hS₁).mem_nhds (show (g, b₀) ∈ univ ×ˢ S₁ from ⟨mem_univ _, hb₁⟩))]
      exact hcon
    obtain ⟨l, hl⟩ := Ultrafilter.exists_le (𝓝[univ ×ˢ S₁] (g, b₀) ⊓ 𝓟 {z | ¬ c z.1 z.2 ≠ 0})
    obtain ⟨a, ha, -, hc⟩ := hlim (g, b₀) hb₁ l (hl.trans inf_le_left)
    have h0 : Tendsto (fun z : G × B => c z.1 z.2) l (𝓝 0) :=
      tendsto_nhds_of_eventually_eq (mem_of_superset (hl.trans inf_le_right (mem_principal_self _))
        fun z hz => not_not.1 hz)
    obtain ⟨a', ha', hu'⟩ := hu₀ g
    have h := congrArg norm (tendsto_nhds_unique hc h0)
    simp [c, hu', hv, ha, ha', Unitary.norm_map] at h
  obtain ⟨S, hS, hbS, hSinv, hSsub⟩ := exists_isOpen_invariant hb₀
    (inter_mem (hS₁.mem_nhds hb₁)
      (eventually_forall_of_forall_nhds (p := fun g b => c g b ≠ 0) hne))
  let ε : G → B → Circle := fun g b => if h : c g b = 0 then 1 else
    ⟨(starRingEnd ℂ) (c g b) / (‖c g b‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.2 h)])⟩
  have hεv : ∀ g b, c g b ≠ 0 →
      (ε g b : ℂ) = (starRingEnd ℂ) (c g b) / (‖c g b‖ : ℂ) := fun g b h =>
    congrArg Subtype.val (dif_neg h)
  have hεc : ∀ g b, c g b ≠ 0 → (ε g b : ℂ) * c g b = (‖c g b‖ : ℂ) := fun g b h => by
    rw [hεv g b h, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
    ring
  refine ⟨S, fun g b => circleSmul (ε g b) (u g b), hS, hbS, hSinv, fun x => ?_, fun g b => ?_,
    fun g => ?_⟩
  · intro z₀ hz₀
    refine (tendsto_iff_ultrafilter _ _ _).2 fun l hl => ?_
    have hsub : ∀ z ∈ (univ ×ˢ S : Set (G × B)), z.2 ∈ S₁ ∧ c z.1 z.2 ≠ 0 := fun z hz =>
      ⟨(hSsub hz.2).1, (hSsub hz.2).2 z.1⟩
    obtain ⟨a, ha, hux, hc⟩ := hlim z₀ (hsub z₀ hz₀).1 l
      (hl.trans (nhdsWithin_mono _ fun z hz => ⟨hz.1, (hsub z hz).1⟩))
    have hev : ∀ᶠ z in (l : Filter (G × B)),
        (ε z.1 z.2 : ℂ) = (starRingEnd ℂ) (c z.1 z.2) / (‖c z.1 z.2‖ : ℂ) :=
      mem_of_superset (hl self_mem_nhdsWithin) fun z hz => hεv _ _ (hsub z hz).2
    have hc0 := (hsub z₀ hz₀).2
    have hε : Tendsto (fun z : G × B => (ε z.1 z.2 : ℂ)) l
        (𝓝 ((starRingEnd ℂ) (a * c z₀.1 z₀.2) / (‖a * c z₀.1 z₀.2‖ : ℂ))) := by
      refine (Tendsto.div ((Complex.continuous_conj.tendsto _).comp hc)
        ((Complex.continuous_ofReal.tendsto _).comp hc.norm) ?_).congr'
        (hev.mono fun z hz => hz.symm)
      rw [norm_mul, ha, one_mul]
      exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc0)
    have h := hε.smul (hux x)
    simp only [coe_circleSmul, FunLike.coe_smul, Pi.smul_apply]
    convert! h using 2
    rw [smul_smul, map_mul, norm_mul, ha, one_mul]
    congr 1
    rw [hεv _ _ hc0]
    rw [div_mul_eq_mul_div, mul_comm _ a, ← mul_assoc, Complex.mul_conj', ha]
    simp
  · rw [hu g b]
    exact ((τ.act_eq_act_iff _ _ _).2 ⟨_, rfl⟩).symm
  · obtain ⟨a, ha, hg⟩ := hu₀ g
    have hc' : c g b₀ = a := by simp [c, hg, hv, Unitary.norm_map]
    refine Subtype.ext ?_
    rw [coe_circleSmul, hg, smul_smul]
    have h := hεc g b₀ (by rw [hc', ← norm_ne_zero_iff, ha]; exact one_ne_zero)
    rw [hc', ha] at h
    rw [h, Complex.ofReal_one, one_smul]

include hπ in
/-- **Near a fixed point the comparison of the frames is a cocycle**, the representation at the
point. -/
theorem exists_cocycle {b₀ : B} (hb₀ : ∀ g : G, g • b₀ = b₀) {q : B → P} (hq : Continuous q)
    (hproj : ∀ (g : G) b, τ.proj (g • q b) = τ.proj (q (g • b)))
    (hp : ∀ g, g • q b₀ = τ.act (q b₀) (π g)) :
    ∃ (S : Set B) (U : G → B → unitary (H →L[ℂ] H)), IsOpen S ∧ b₀ ∈ S ∧
      (∀ g : G, ∀ b ∈ S, g • b ∈ S) ∧
      (∀ v, ContinuousOn (fun z : G × B => (U z.1 z.2 : H →L[ℂ] H) v) (univ ×ˢ S)) ∧
      (∀ g h, ∀ b ∈ S, U (g * h) b = U g (h • b) * U h b) ∧
      (∀ g b, g • q b = τ.act (q (g • b)) (U g b)) ∧ ∀ g, U g b₀ = π g := by
  classical
  obtain ⟨S₁, U, hS₁, hb₁, hS₁inv, hUc, hUq, hU₀⟩ := τ.exists_lift hπ hb₀ hq hproj hp
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  -- the defect
  let z : G → G → B → ℂ := fun g h b =>
    inner ℂ ((U (g * h) b : H →L[ℂ] H) v) ((U g (h • b) : H →L[ℂ] H) ((U h b : H →L[ℂ] H) v))
  have hz : ∀ g h b, ‖z g h b‖ = 1 ∧
      (U g (h • b) : H →L[ℂ] H) * (U h b : H →L[ℂ] H) = z g h b • (U (g * h) b : H →L[ℂ] H) := by
    intro g h b
    have e : τ.act (q ((g * h) • b)) (U g (h • b) * U h b) =
        τ.act (q ((g * h) • b)) (U (g * h) b) := by
      rw [← τ.act_mul, mul_smul, ← hUq, ← τ.smul_act, ← hUq, smul_smul, hUq (g * h) b, mul_smul]
    obtain ⟨a, ha⟩ := (τ.act_eq_act_iff _ _ _).1 e
    rw [Submonoid.coe_mul] at ha
    have hza : z g h b = a := by
      show inner ℂ _ (((U g (h • b) : H →L[ℂ] H) * (U h b : H →L[ℂ] H)) v) = a
      rw [ha, FunLike.coe_smul, Pi.smul_apply, inner_smul_right, inner_self_eq_one_of_norm_eq_one
        (by rw [Unitary.norm_map, hv]), mul_one]
    refine ⟨?_, hza ▸ ha⟩
    have h' := congrArg (fun A : H →L[ℂ] H => ‖A v‖) ha
    simp only [mul_apply_eq_comp, FunLike.coe_smul, Pi.smul_apply, norm_smul, Unitary.norm_map,
      hv, mul_one] at h'
    rw [hza, ← h']
  let T₁ : Set ((G × G) × B) := univ ×ˢ S₁
  have hT₁ : IsOpen T₁ := isOpen_univ.prod hS₁
  have hUat : ∀ {Y : Type _} [TopologicalSpace Y] {f : Y → G} {e : Y → B} {x : Y → H},
      Continuous f → Continuous e → (∀ y, e y ∈ S₁) → Continuous x →
      Continuous fun y => (U (f y) (e y) : H →L[ℂ] H) (x y) := fun hf he hm hx =>
    continuous_unitary_apply (fun w => (hUc w).comp_continuous (hf.prodMk he)
      fun y => ⟨mem_univ _, hm y⟩) hx
  have hzc : ContinuousOn (fun w : (G × G) × B => z w.1.1 w.1.2 w.2) T₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hb : Continuous fun w : T₁ => w.1.2 := continuous_snd.comp continuous_subtype_val
    have hg : Continuous fun w : T₁ => w.1.1.1 :=
      continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
    have hh : Continuous fun w : T₁ => w.1.1.2 :=
      continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
    exact Continuous.inner (hUat (hg.mul hh) hb (fun w => w.2.2) continuous_const)
      (hUat hg (hh.smul hb) (fun w => hS₁inv _ _ w.2.2)
        (hUat hh hb (fun w => w.2.2) continuous_const))
  have hz₀ : ∀ g h, z g h b₀ = 1 := fun g h => by
    simp only [z, hb₀, hU₀, map_mul, Submonoid.coe_mul, mul_apply_eq_comp]
    exact inner_self_eq_one_of_norm_eq_one (by rw [Unitary.norm_map, Unitary.norm_map, hv])
  have hsmall : ∀ gh : G × G, ∀ᶠ w : (G × G) × B in 𝓝 (gh, b₀),
      z w.1.1 w.1.2 w.2 ∈ Complex.slitPlane ∧ |Complex.arg (z w.1.1 w.1.2 w.2)| < Real.pi / 4 := by
    intro gh
    have hcont := (hzc.continuousAt (hT₁.mem_nhds (show (gh, b₀) ∈ T₁ from ⟨mem_univ _, hb₁⟩)))
    have h1 : z gh.1 gh.2 b₀ ∈ Complex.slitPlane := by rw [hz₀]; exact Complex.one_mem_slitPlane
    refine (hcont.eventually (Complex.isOpen_slitPlane.mem_nhds h1)).and ?_
    refine (ContinuousAt.comp (f := fun w : (G × G) × B => z w.1.1 w.1.2 w.2) (x := (gh, b₀))
      (Complex.continuousAt_arg h1) hcont).abs.eventually_lt continuousAt_const ?_
    simp [hz₀, Real.pi_pos]
  obtain ⟨S, hS, hbS, hSinv, hSsub⟩ := exists_isOpen_invariant hb₀
    (inter_mem (hS₁.mem_nhds hb₁) (eventually_forall_of_forall_nhds (p := fun (gh : G × G) b =>
      z gh.1 gh.2 b ∈ Complex.slitPlane ∧ |Complex.arg (z gh.1 gh.2 b)| < Real.pi / 4) hsmall))
  let L : G → G → B → ℝ := fun g h b => Complex.arg (z g h b)
  have hexp : ∀ g h b, (Circle.exp (L g h b) : ℂ) = z g h b := fun g h b => by
    rw [Circle.coe_exp]
    simpa [(hz g h b).1] using Complex.norm_mul_exp_arg_mul_I (z g h b)
  have hcoc : ∀ g h k, ∀ b ∈ S,
      L g h (k • b) + L (g * h) k b = L h k b + L g (h * k) b := by
    intro g h k b hb
    have hzz : z g h (k • b) * z (g * h) k b = z h k b * z g (h * k) b := by
      have e₁ : (U g ((h * k) • b) : H →L[ℂ] H) * (U h (k • b) : H →L[ℂ] H) *
          (U k b : H →L[ℂ] H) =
          (z g h (k • b) * z (g * h) k b) • (U (g * h * k) b : H →L[ℂ] H) := by
        rw [mul_smul h k b, (hz g h (k • b)).2, smul_mul_assoc, (hz (g * h) k b).2, smul_smul]
      have e₂ : (U g ((h * k) • b) : H →L[ℂ] H) * (U h (k • b) : H →L[ℂ] H) *
          (U k b : H →L[ℂ] H) = (z h k b * z g (h * k) b) • (U (g * h * k) b : H →L[ℂ] H) := by
        rw [mul_assoc, (hz h k b).2, mul_smul_comm, (hz g (h * k) b).2, smul_smul, mul_assoc g h k]
      exact smul_left_injective ℂ (fun h0 => by
        simpa [h0, hv] using Unitary.norm_map (U (g * h * k) b) v)
        (e₁.symm.trans e₂)
    have he : Circle.exp (L g h (k • b) + L (g * h) k b) =
        Circle.exp (L h k b + L g (h * k) b) := Subtype.ext <| by
      rw [Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul, hexp, hexp, hexp, hexp,
        hzz]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have b₁ := (((hSsub (hSinv k b hb)).2) (g, h)).2
    have b₂ := (((hSsub hb).2) (g * h, k)).2
    have b₃ := (((hSsub hb).2) (h, k)).2
    have b₄ := (((hSsub hb).2) (g, h * k)).2
    rw [abs_lt] at b₁ b₂ b₃ b₄
    have hlt : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [Real.pi_pos]
    have hm0 : m = 0 := by
      by_contra h0
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      linarith
    simpa [hm0] using hm
  -- the average
  borelize G
  let μ : Measure G := (Measure.haarMeasure ⊤).inv
  have : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
    ⟨by rw [← TopologicalSpace.PositiveCompacts.coe_top, Measure.haarMeasure_self]⟩
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  let β : G → B → ℝ := fun k b => ∫ g, L g k b ∂μ
  have hLc : ∀ k, ∀ b ∈ S, Continuous fun g => L g k b := fun k b hb => by
    refine continuous_iff_continuousAt.2 fun g => ?_
    refine ContinuousAt.comp (f := fun g => z g k b) (x := g)
      (Complex.continuousAt_arg ((hSsub hb).2 (g, k)).1) ?_
    exact ((hzc.comp_continuous (f := fun g : G => ((g, k), b)) (by fun_prop)
      fun g => ⟨mem_univ _, (hSsub hb).1⟩)).continuousAt
  have hint : ∀ k, ∀ b ∈ S, Integrable (fun g => L g k b) μ := fun k b hb =>
    (hLc k b hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hβ : ∀ h k, ∀ b ∈ S, β h (k • b) + β k b = L h k b + β (h * k) b := by
    intro h k b hb
    have hr : ∫ g, L (g * h) k b ∂μ = β k b := integral_mul_right_eq_self (fun g => L g k b) h
    have hi := integral_congr_ae (μ := μ) (.of_forall fun g => hcoc g h k b hb)
    rw [integral_add (hint h _ (hSinv k b hb))
      ((show Continuous fun g => L (g * h) k b from
        (hLc k b hb).comp (continuous_mul_const h)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
      integral_add (integrable_const _) (hint _ b hb), hr, integral_const, probReal_univ,
      one_smul] at hi
    exact hi
  have hβc : ContinuousOn (fun w : G × B => β w.1 w.2) (univ ×ˢ S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let F : (univ ×ˢ S : Set (G × B)) → C(G, ℝ) := fun w => ⟨_, hLc w.1.1 w.1.2 w.2.2⟩
    have hF : Continuous F := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_iff_continuousAt.2
        fun w => ?_)
      refine ContinuousAt.comp (x := w)
        (f := fun w : (univ ×ˢ S : Set (G × B)) × G => z w.2 w.1.1.1 w.1.1.2)
        (Complex.continuousAt_arg ((hSsub w.1.2.2).2 (w.2, w.1.1.1)).1) ?_
      exact (hzc.comp_continuous (f := fun w : (univ ×ˢ S : Set (G × B)) × G =>
        ((w.2, w.1.1.1), w.1.1.2)) (by fun_prop)
        fun w => ⟨mem_univ _, (hSsub w.1.2.2).1⟩).continuousAt
    have hI : LipschitzWith 1 fun f : C(G, ℝ) => ∫ g, f g ∂μ := by
      refine LipschitzWith.of_dist_le_mul fun f f' => ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, ← integral_sub
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (f'.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      refine (norm_integral_le_of_norm_le_const (C := dist f f') (.of_forall fun g => ?_)).trans_eq
        (by simp)
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist g
    exact hI.continuous.comp hF
  refine ⟨S, fun g b => circleSmul (Circle.exp (-β g b)) (U g b), hS, hbS, hSinv, fun x => ?_,
    fun g h b hb => Subtype.ext ?_, fun g b => ?_, fun g => Subtype.ext ?_⟩
  · simp only [coe_circleSmul, FunLike.coe_smul, Pi.smul_apply]
    exact ((continuous_subtype_val.comp Circle.exp.continuous).comp_continuousOn hβc.neg).smul
      ((hUc x).mono (prod_mono subset_rfl fun b hb => (hSsub hb).1))
  · simp only [Submonoid.coe_mul, coe_circleSmul, smul_mul_smul_comm, (hz g h b).2, smul_smul,
      ← hexp, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    have := hβ g h b hb
    linarith
  · rw [hUq g b]
    exact ((τ.act_eq_act_iff _ _ _).2 ⟨_, rfl⟩).symm
  · have h0 : β g b₀ = 0 := by simp [β, L, hz₀]
    rw [coe_circleSmul, h0, neg_zero, Circle.exp_zero, Circle.coe_one, one_smul, hU₀]

end CompactOperatorBundle

end KTheory
