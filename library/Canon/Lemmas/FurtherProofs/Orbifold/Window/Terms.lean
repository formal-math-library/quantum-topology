/-
Perturbations in windows of the ends of a four-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Combination
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Directions
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsTerms
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds

/-!
# Perturbations in windows of the ends

On the ends of a four-orbifold the equation of anti-self-duality has the perturbations of the slices
as its terms at late times.  In a window before, the terms are linear combinations of functions on
the slices.  From the end of the window on, these combinations are directions in which the equation
can be changed.

## Main definitions

* `FurtherProofs.Orbifold.IsLinearSystem S`: the functions of the slice terms `S c` are linear in
  the coefficients `c`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreWindowTerms W S φ b α β P Q`: the perturbations
  `Q c` have these terms with the weight `b` between the times `α` and `β`.

## Main results

* `FurtherProofs.Orbifold.IsLinearSystem.exists_areWindowTerms`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreWindowTerms.areDirections`
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.InstantonKnot (headForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {𝒟 : Type*} {S : (𝒟 →₀ ℝ) → ∀ k, SliceTerm (N k).bundle}
  {φ b : ℝ → ℝ} {α β : ℝ}

variable (S) in
/-- The functions of the slice terms `S c` are linear in the coefficients `c`. -/
structure IsLinearSystem : Prop where
  isSmoothTerm (c : 𝒟 →₀ ℝ) (k : κ) : (S c k).IsSmoothTerm
  function_eq (c : 𝒟 →₀ ℝ) (k : κ) {a : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    (N k).bundle.IsConnection a →
      (S c k).function a = c.sum fun D r => r * (S (Finsupp.single D 1) k).function a

namespace QuaternionBundle.Ends

variable (W S φ b α β) in
/-- The perturbation `P` consists of the terms of the slices with the weight `φ`.  The perturbations
`Q c` consist of the terms `S c` with the weight `b`, between the times `α` and `β`. -/
structure AreWindowTerms (P : Perturbation F) (Q : (𝒟 →₀ ℝ) → Perturbation F) : Prop where
  hasTerms : W.HasTerms φ (fun k => (N k).term) P
  isSmoothTerm : P.IsSmoothTerm
  isLocalOver : P.IsLocalOver W.time
  isWithin {D : Set M} : {x | α ≤ W.time x} ⊆ D → P.IsWithin D
  hasTerms_window (c : 𝒟 →₀ ℝ) : W.HasTerms b (S c) (Q c)
  support_subset (c : 𝒟 →₀ ℝ) : (Q c).support ⊆ {x | α ≤ W.time x ∧ W.time x ≤ β}
  hasSmoothBounds (c : 𝒟 →₀ ℝ) : (Q c).HasSmoothBounds
  hasCompactDomain (c : 𝒟 →₀ ℝ) : (Q c).HasCompactDomain
  isLocalOver_window (c : 𝒟 →₀ ℝ) : (Q c).IsLocalOver W.time
  isWithin_window (c : 𝒟 →₀ ℝ) {D : Set M} : {x | α ≤ W.time x} ⊆ D → (Q c).IsWithin D

omit [J.Boundaryless] [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem isCompact_window (W : F.Ends N ε) :
    IsCompact {x | α ≤ W.time x ∧ W.time x ≤ β} :=
  (W.isEndSystem.isCompact_le β).of_isClosed_subset
    (isClosed_Icc.preimage W.isEndSystem.contMDiff.continuous) fun _ hx => hx.2

/-- **Perturbations in windows exist.** -/
theorem _root_.FurtherProofs.Orbifold.IsLinearSystem.exists_areWindowTerms [T2Space M] [Finite κ]
    (hS : IsLinearSystem S) (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsSmoothTerm)
    (hφ : ContDiff ℝ ∞ φ) (hb : ContDiff ℝ ∞ b) (hα : 0 < α) (h0 : ∀ t ≤ α, φ t = 0 ∧ b t = 0)
    (h1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0) : ∃ P Q, W.AreWindowTerms S φ b α β P Q := by
  have hs {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : κ) : ContDiff ℝ ∞ fun t => ψ (ε k * t) :=
    hψ.comp (contDiff_const.mul contDiff_id)
  obtain ⟨P, hP, hPd, hPl, hPS, hPs⟩ := W.exists_isWeightedTerm (fun k => (N k).term)
    (fun _ => isClosed_univ) (fun _ => _root_.dependsOn_univ _) (hs hφ) hα
    (fun k t ht => (h0 _ ht).1) fun k t ht => (h1 _ ht).1
  have hP' := hP.trans_subset <| W.iUnion_image_subset (isClosed_Ici (a := α))
    (fun t ht => hα.trans_le ht) fun k t ht => (not_le.1 fun h => ht (h0 _ h).1).le
  choose Q hQ hQd hQl hQS hQs using fun c => W.exists_isWeightedTerm (S c)
    (fun _ => isClosed_univ) (fun _ => _root_.dependsOn_univ _) (hs hb) hα
    (fun k t ht => (h0 _ ht).2) fun k t ht => (h1 _ ht).2
  have hQ' (c) : (Q c).support ⊆ {x | α ≤ W.time x ∧ W.time x ≤ β} :=
    (hQ c).trans_subset <| W.iUnion_image_subset (isClosed_Icc (a := α) (b := β))
      (fun t ht => hα.trans_le ht.1) fun k t ht =>
        ⟨(not_le.1 fun h => ht (h0 _ h).2).le, (not_le.1 fun h => ht (h1 _ h).2).le⟩
  exact ⟨P, Q, ⟨hPS, fun _ hx => P.eq_zero fun h => (hα.trans_le (hP' h)).not_ge hx⟩,
    (hPs hN).isSmoothTerm, hPl, fun hD => ⟨hP'.trans hD, fun hfg x _ =>
      congrFun (hPd fun y hy => hfg (hD (hP' hy))) x⟩, fun c => ⟨hQS c, fun _ hx =>
        (Q c).eq_zero fun h => (hα.trans_le (hQ' c h).1).not_ge hx⟩, hQ',
    fun c => hQs c (hS.isSmoothTerm c), fun c => ⟨_, isCompact_window W, fun f h hfh =>
      hQd c fun x hx => hfh (hQ' c hx)⟩, hQl, fun c _ hD => ⟨fun x hx => hD (hQ' c hx).1,
        fun hfg x _ => congrFun (hQd c fun y hy => hfg (hD (hQ' c hy).1)) x⟩⟩

namespace AreWindowTerms

variable {P : Perturbation F} {Q : (𝒟 →₀ ℝ) → Perturbation F}
  (h : W.AreWindowTerms S φ b α β P Q)
include h

/-- **The perturbations are linear** in the coefficients. -/
theorem toFun_add (hS : IsLinearSystem S) (c c' : 𝒟 →₀ ℝ) {A : M → FormSpace}
    (hA : F.IsConnection A) : (P + Q (c + c')).toFun A =
      (P + Q c).toFun A + c'.sum fun D r => r • (Q (Finsupp.single D 1)).toFun A := by
  refine Eq.trans (congrArg (P.toFun A + ·) ?_) (add_assoc _ _ _).symm
  funext x
  rw [Finsupp.sum, Pi.add_apply, Finset.sum_apply]
  rcases le_or_gt (W.time x) 0 with hx | hx
  · rw [(h.hasTerms_window _).toFun_eq_zero hA hx, (h.hasTerms_window _).toFun_eq_zero hA hx,
      Finset.sum_eq_zero fun D _ => ?_, add_zero]
    rw [Pi.smul_apply, (h.hasTerms_window _).toFun_eq_zero hA hx, smul_zero]
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
  have ht := ((W.endAt k).mem_source_map p).1 hp
  obtain ⟨a, y, s, ha, h2⟩ : ∃ a, ∃ (y : (N k).Slice) (s : ℝ), (N k).bundle.IsConnection a ∧
      ∀ c, (Q c).toFun A ((W.endAt k).map p) = s • headForm 3 ℍ[ℝ] ((S c k).toFun a y) :=
    ⟨_, p.2, _, (W.toEnd k).isConnection_slice hA ht, fun c =>
      (h.hasTerms_window c).isWeightedTerm k A hA p.1 ht p.2⟩
  have h1 := SliceTerm.toFun_eq_add_sum (P := S (c + c') k) (S := S c k)
    (R := fun D : c'.support => S (Finsupp.single D.1 1) k) (c := fun D : c'.support => c' D)
    (fun a ha => by
      rw [hS.function_eq _ k ha, hS.function_eq c k ha, Finsupp.sum_add_index' (by simp)
        fun _ _ _ => add_mul _ _ _, Finset.sum_coe_sort c'.support fun D =>
          c' D * (S (Finsupp.single D 1) k).function a]
      rfl) ha
  refine (h2 _).trans ?_
  rw [h1, Pi.add_apply, map_add, smul_add, Finset.sum_apply, map_sum, Finset.smul_sum,
    Finset.sum_coe_sort c'.support fun D => s • headForm 3 ℍ[ℝ]
      ((c' D • (S (Finsupp.single D 1) k).toFun a) y)]
  refine congrArg₂ (· + ·) (h2 c).symm (Finset.sum_congr rfl fun D _ => ?_)
  rw [Pi.smul_apply, map_smul, smul_comm]
  exact congrArg (c' D • ·) (h2 _).symm

/-- The terms in the window are **directions** for the ends which begin at the time `β`. -/
theorem areDirections (hβ : 0 ≤ β) :
    (W.late hβ).AreDirections {x | α ≤ W.time x ∧ W.time x ≤ β}
      fun D => Q (Finsupp.single D 1) where
  isCompact := isCompact_window W
  time_le hx := sub_nonpos.2 hx.2
  support_subset _ := h.support_subset _
  hasCompactDomain _ := h.hasCompactDomain _
  isLocalOver _ := (h.isLocalOver_window _).mono fun x y hxy => by
    rw [W.time_late hβ, W.time_late hβ, hxy]

/-- From the time `β` on the terms are those of the slices. -/
theorem isCylindricalAfter (hβ : 0 ≤ β) (h1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0) (c : 𝒟 →₀ ℝ) :
    ((P + Q c).family Unit).IsCylindricalAfter (W.late hβ) 0 := by
  refine ⟨fun _ _ => .one, fun hx => hx.elim, fun k A hA t y ht => ?_,
    (h.isLocalOver.add (h.isLocalOver_window c)).mono fun x y hxy => by
      rw [W.time_late hβ, W.time_late hβ, hxy], Empty.rec⟩
  have ht : 0 < ε k * t := ht
  have h2 : ε k * (t + ε k * β) = ε k * t + β := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  have h3 : 0 < ε k * (t + ε k * β) := h2 ▸ add_pos_of_pos_of_nonneg ht hβ
  obtain ⟨h4, h5⟩ := h1 (ε k * (t + ε k * β)) (h2 ▸ le_add_of_nonneg_left ht.le)
  refine (congrArg₂ (· + ·) (h.hasTerms.isWeightedTerm k A hA _ h3 y)
    ((h.hasTerms_window c).isWeightedTerm k A hA _ h3 y)).trans ?_
  simp only [h4, h5, one_smul, zero_smul, add_zero]
  rfl

end AreWindowTerms

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
