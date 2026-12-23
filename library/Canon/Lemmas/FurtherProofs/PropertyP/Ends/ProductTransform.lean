/-
Gauge transformations and constant connections on product parts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class

/-!
# Gauge transformations on product parts

Gauge transformations of a part of a framed four-manifold which is a product, and connections which
do not depend on the time, are carried from the product to the manifold.

## Main definitions

* `FurtherProofs.PropertyP.IsConstantAt R j X x t`: on the slice at the time `t` the form `X` is
  the form `x`, without a component in the direction of time.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.gaugeTransform_productForm`: transforms in the frame of
  the product.
* `FurtherProofs.PropertyP.IsProductPart.exists_isTwisted`: twisted functions.
* `FurtherProofs.PropertyP.IsProductPart.exists_isConnection`: constant connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {p : ℝ × N}
  {A : Fin 4 → M → ℍ[ℝ]}

/-- On the slice at the time `t` the form `X` is `x`, without a component in the direction of
time. -/
def IsConstantAt (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (X : Fin 4 → M → ℍ[ℝ])
    (x : Fin 3 → N → ℍ[ℝ]) (t : ℝ) : Prop :=
  ∀ y, productForm R j X 0 (t, y) = 0 ∧ ∀ i : Fin 3, productForm R j X i.succ (t, y) = x i y

namespace IsProductPart

variable (h : IsProductPart G f e S τ R j)
include h

/-- **Gauge transforms in the frame of the product.** -/
theorem gaugeTransform_productForm [IsManifold J ∞ N] [FiniteDimensional ℝ E']
    (hf : IsLocalFrameOn J E' ∞ f univ) (hp : p.1 ∈ S) {w : M → ℍ[ℝ]}
    (hw : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w (j p)) (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) :
    gaugeTransform (cylinderFrame f) (fun p => w (j p)) (productForm R j A) i p =
      productForm R j (gaugeTransform e w A) i p := by
  rw [h.productForm_eq_formIn hf, gaugeTransform_formIn, h.productForm_eq_formIn hf]
  simp only [formIn, gaugeTransform, h.frameDeriv_comp hp hw]

/-- Forms in the frame of the product have the same norm. -/
theorem norm_toForm_productForm (a : Fin 4 → M → ℍ[ℝ]) (p : ℝ × N) :
    ‖toForm (productForm R j a) p‖ = ‖toForm a (j p)‖ :=
  norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem p.2)).1 (toForm a (j p))

/-- **Twisted functions on the product** are carried to the manifold. -/
theorem exists_isTwisted {w : ℝ × N → ℍ[ℝ]}
    (hw : ∀ p : ℝ × N, p.1 ∈ S → ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ w p)
    (hwt : ∀ t ∈ S, ∀ (g : G) y, w (t, g • y) = q g * w (t, y) * (q g)⁻¹) :
    ∃ v : M → ℍ[ℝ], IsTwisted q v ∧ (∀ x, τ x ∉ S → v x = 0) ∧
      ∀ p : ℝ × N, p.1 ∈ S → v (j p) = w p ∧ ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v (j p) := by
  set v : M → ℍ[ℝ] := j.target.indicator fun x => w (j.symm x) with hv
  have h1 : ∀ p : ℝ × N, p.1 ∈ S → v (j p) = w p := fun p hp => by
    rw [hv, indicator_of_mem (j.map_source (h.mem_source hp)), j.left_inv (h.mem_source hp)]
  have h0 : ∀ x, τ x ∉ S → v x = 0 := fun x hx =>
    indicator_of_notMem (fun hx' => hx (h.target_eq.subset hx')) _
  have hsmul : ∀ (g : G) x, τ x ∈ S → τ (g • x) ∈ S := fun g x hx => by
    obtain ⟨y, hy⟩ := h.exists_eq hx
    rw [← hy, ← h.smul g _ y hx, h.height _ hx]
    exact hx
  refine ⟨v, fun g x => ?_, h0, fun p hp => ⟨h1 p hp, ?_⟩⟩
  · by_cases hx : τ x ∈ S
    · obtain ⟨y, hy⟩ := h.exists_eq hx
      rw [← hy, ← h.smul g _ y hx, h1 _ hx, h1 _ hx, hwt _ hx]
    · rw [h0 x hx, h0 _ fun hx' => hx (by simpa using hsmul g⁻¹ _ hx'), mul_zero, zero_mul]
  · have hp' := j.map_source (h.mem_source hp)
    have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => w (j.symm x)) (j p) :=
      ContMDiffAt.comp (j p) (by rw [j.left_inv (h.mem_source hp)]; exact hw p hp)
        (h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds hp'))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds hp'] with x hx using indicator_of_mem hx _

/-- **Constant connections on the product** are carried to the manifold, where they are held up to
some time. -/
theorem exists_isConnection [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hτ : Continuous τ) (hS : IsOpen S) {T : Set ℝ}
    (hT : IsClosed T) (hTS : T ⊆ S) {x : Fin 3 → N → ℍ[ℝ]} (hx : IsConnection J q x) :
    ∃ X : Fin 4 → M → ℍ[ℝ], IsConnection I q X ∧ ∀ t ∈ T, IsConstantAt R j X x t := by
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ)
    hS.isClosed_compl hT (disjoint_compl_left_iff_subset.2 hTS)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  choose X hXt hX0 hX using fun k => h.exists_isTwisted (q := q)
    (w := fun p => χ p.1 • ∑ i : Fin 3, R p.2 i.succ k • x i p.2)
    (fun p _ => (χ.contMDiff.comp contMDiff_fst).contMDiffAt.smul (contMDiffAt_finsetSum fun i _ =>
      ((h.contMDiff_turn i.succ k).comp contMDiff_snd).contMDiffAt.smul
        ((hx i).1.comp contMDiff_snd).contMDiffAt)) fun t hts g y => by
      simp only [h.turn_smul he ht ht' g hts, (hx _).2.2 g, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
  refine ⟨X, fun k => ⟨fun z => ?_, fun z => ?_, hXt k⟩, fun t htT y => ?_⟩
  · by_cases hz : τ z ∈ S
    · obtain ⟨y, hy⟩ := h.exists_eq hz
      exact hy ▸ (hX k (τ z, y) hz).2
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hτ.continuousAt.eventually (hχ0 _ hz)] with z' hz'
      by_cases hz1 : τ z' ∈ S
      · obtain ⟨y, hy⟩ := h.exists_eq hz1
        rw [← hy, (hX k (τ z', y) hz1).1, hz', zero_smul]
      · exact hX0 k z' hz1
  · by_cases hz : τ z ∈ S
    · obtain ⟨y, hy⟩ := h.exists_eq hz
      rw [← hy, (hX k (τ z, y) hz).1]
      refine (Quaternion.re_smul _ _).trans (mul_eq_zero_of_right _ ?_)
      exact Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb])
        rfl fun i _ => by simp [(hx i).2.1]
    · rw [hX0 k z hz, Quaternion.re_zero]
  · have h1 : ∀ k, X k (j (t, y)) = ∑ i : Fin 3, R y i.succ k • x i y := fun k => by
      rw [(hX k (t, y) (hTS htT)).1, (hχ1 t htT).self_of_nhds, one_smul]
    have h2 : ∀ l, productForm R j X l (t, y) =
        ∑ i : Fin 3, (if l = i.succ then (1 : ℝ) else 0) • x i y := fun l => by
      simp only [productForm, h1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, sum_row_mul_row (h.turn_mem y)]
    refine ⟨(h2 0).trans (Finset.sum_eq_zero fun i _ => ?_), fun i => (h2 _).trans ?_⟩
    · rw [if_neg (Fin.succ_ne_zero i).symm, zero_smul]
    · simp

end IsProductPart

end FurtherProofs.PropertyP
