/-
Parts of four-orbifolds which are cut along two necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NestedNecks

/-!
# Two necks in a four-orbifold

A part of a four-orbifold is a bordism.  It is cut along two necks, one inside of the other, and its
three parts are parts of the same four-orbifold.

## Main results

* `FurtherProofs.Orbifold.IsLevelNeck.trans`: necks in a larger four-orbifold.
* `FurtherProofs.Orbifold.Bordism.IsPart.exists_nested`: the three parts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (earlyEnd lateEnd)
open OrbifoldSpace SliceType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The four-orbifold may be replaced by another one which contains the neck. -/
theorem IsLevelNeck.trans {𝒮 : Type*} [SliceType 𝒮] {K : 𝒮}
    {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M} {m φ} (h : IsLevelNeck F K c m φ)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type} [TopologicalSpace M']
    [OrbifoldSpace I' M'] {T' : MetricFrame I' M' 4} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph M M'} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hj : T.IsPositive T' j)
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hF : F.IsCovered F'.toMetricBundle j U)
    (hc : c.target ⊆ j.source) {ψ : M' → ℝ} (hψ : Continuous ψ)
    (hφ : ∀ x ∈ c.target, ψ (j x) = φ x) (ht : ∀ y, ψ y ∈ Ioo (-1) 1 → y ∈ j '' c.target) :
    IsLevelNeck F' K (c.trans j) (fun p => (m p).trans (U (c p))) ψ where
  toIsMark := h.toIsMark.trans hj hU hF
  source_eq := by
    rw [OpenPartialHomeomorph.trans_source, inter_eq_left.2, h.source_eq]
    exact fun p hp => hc (c.map_source hp)
  continuous := hψ
  apply_neck t y ht := (hφ _ (c.map_source (h.source_eq.ge ⟨ht, trivial⟩))).trans
    (h.apply_neck t y ht)
  mem_target y hy := by
    obtain ⟨x, hx, rfl⟩ := ht y hy
    rw [OpenPartialHomeomorph.trans_target]
    refine ⟨j.map_source (hc hx), ?_⟩
    rwa [mem_preimage, j.left_inv (hc hx)]

/-- A bordism is a part of a four-orbifold.  A neck in this part lies in the bordism. -/
theorem Bordism.IsPart.isLevelNeck {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {V i o l l' a R} (hX : X.IsPart F V i o l l' a R) {K : FloerSlice}
    {c : OpenPartialHomeomorph (ℝ × K.Space) M} {m φ} (h : IsLevelNeck F K c m φ)
    (hV : ∀ x, φ x < 1 → x ∈ V) : IsLevelNeck X.bundle K (c.trans a.symm)
      (fun p => (m p).trans (R (a.symm (c p))).symm) (φ ∘ a) := by
  have hc : c.target ⊆ a.target := fun x hx => hX.target_eq ▸ hV x (h.mem_Ioo hx).2
  refine h.trans hX.isPositive.symm (fun x p q => (R (a.symm x)).injective ?_) hX.isCovered.symm hc
    (h.continuous.comp (continuousOn_univ.1 (hX.source_eq ▸ a.continuousOn)))
    (fun x hx => congrArg φ (a.right_inv (hc hx))) fun y hy => ⟨a y, h.mem_target _ hy,
      a.left_inv (hX.source_eq.ge trivial)⟩
  simp [hX.map_mul]

namespace Bordism

variable {N N' J K : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
  {V i o l l' a R} {c : OpenPartialHomeomorph (ℝ × J.Space) M} {m φ}
  {d : OpenPartialHomeomorph (ℝ × K.Space) M} {n ψ}

/-- **Two necks** in a four-orbifold, one inside of the other. -/
theorem IsPart.exists_nested [Nonempty J.Generator] [Nonempty K.Generator]
    (hX : X.IsPart F V i o l l' a R) (h : IsLevelNeck F J c m φ) (h' : IsLevelNeck F K d n ψ)
    (hφψ : ∀ x, φ x < 1 → ψ x ≤ -1) (hV : ∀ x, ψ x < 1 → x ∈ V)
    (hin : ∀ p, p.1 < 0 → 1 ≤ ψ (a (X.incoming () p)))
    (hout : ∀ p, 0 < p.1 → 1 ≤ ψ (a (X.outgoing () p))) :
    ∃ (A : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J))
      (B : Bordism (Sum.elim (fun _ : Unit => J) noSlice) (Sum.elim noSlice fun _ : Unit => K))
      (Z : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => K)
        (Sum.elim (fun _ : Unit => N') noSlice))
      (a₁ : _) (a₂ : _) (a₃ : _) (S₁ : _) (S₂ : _) (S₃ : _),
      A.IsPart F {x | φ x < 0} (Sum.rec (fun k => k.elim) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ => lateEnd c) (Sum.rec (fun k => k.elim) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ p => m (-(1 + p.1)⁻¹, p.2)) a₁ S₁ ∧
      B.IsPart F ({x | 0 < φ x} ∩ {x | ψ x < 0})
        (Sum.rec (fun _ => earlyEnd c) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ => lateEnd d)
        (Sum.rec (fun _ p => m ((1 - p.1)⁻¹, p.2)) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a₂ S₂ ∧
      Z.IsPart F (V ∩ {x | 0 < ψ x}) (Sum.rec (fun _ => i ()) fun _ => earlyEnd d)
        (Sum.rec (fun _ => o ()) fun k => k.elim)
        (Sum.rec (fun _ => l ()) fun _ p => n ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun _ => l' ()) fun k => k.elim) a₃ S₃ ∧
      ∀ ⦃p q r⦄, A.HasParity p → B.HasParity q → Z.HasParity r → X.HasParity (p + q + r) := by
  have hV' (x) (hx : φ x < 1) : x ∈ V := hV x ((hφψ x hx).trans_lt (by norm_num))
  obtain ⟨A, B, Z, a₁, a₂, a₃, S₁, S₂, S₃, hA, hB, hZ, hp⟩ := X.exists_nested (hX.isLevelNeck h hV')
    (hX.isLevelNeck h' hV) (fun x => hφψ (a x)) hin hout
  have hs (s : Set X.Space) : s ⊆ a.source := fun x _ => hX.source_eq.ge trivial
  have hI (s : Set M) : a '' (a ⁻¹' s) = V ∩ s := by
    rw [image_preimage_eq_range_inter, ← image_univ, ← hX.source_eq, a.image_source_eq_target,
      hX.target_eq]
  have hA' := hA.trans hX.isPositive hX.map_mul hX.isCovered (hs _)
  have hB' := hB.trans hX.isPositive hX.map_mul hX.isCovered (hs _)
  have hZ' := hZ.trans hX.isPositive hX.map_mul hX.isCovered (hs _)
  have hc {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y : J.Space) : a (a.symm (c (t, y))) = c (t, y) :=
    a.right_inv (hX.target_eq ▸ hV' _ ((h.apply_neck t y ht).trans_lt ht.2))
  have hd {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y : K.Space) : a (a.symm (d (t, y))) = d (t, y) :=
    a.right_inv (hX.target_eq ▸ hV _ ((h'.apply_neck t y ht).trans_lt ht.2))
  have hearly {t : ℝ} (ht : t < -1) : (1 - t)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := inv_lt_one_of_one_lt₀ (show 1 < 1 - t by linarith)
    have h2 := inv_pos.2 (show 0 < 1 - t by linarith)
    constructor <;> linarith
  have hlate {t : ℝ} (ht : 1 < t) : -(1 + t)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := inv_lt_one_of_one_lt₀ (show 1 < 1 + t by linarith)
    have h2 := inv_pos.2 (show 0 < 1 + t by linarith)
    constructor <;> linarith
  have hm (u v : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : (u.trans v.symm).trans v = u :=
    LinearIsometryEquiv.ext fun x => v.apply_symm_apply _
  refine ⟨A, B, Z, a₁.trans a, a₂.trans a, a₃.trans a, fun x => (S₁ x).trans (R (a₁ x)),
    fun x => (S₂ x).trans (R (a₂ x)), fun x => (S₃ x).trans (R (a₃ x)), ?_, ?_, ?_, hp⟩
  · have h1 := (hI {x | φ x < 0}).trans (inter_eq_right.2 fun x hx => hV' x (lt_trans hx one_pos))
    exact (h1 ▸ hA').of_eqOn (Sum.rec (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ p hp => hc (hlate hp) p.2)
      (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec (fun k => k.elim) fun _ _ _ _ => hm _ _)
  · have h1 := (hI ({x | 0 < φ x} ∩ {x | ψ x < 0})).trans
      (inter_eq_right.2 fun x hx => hV x (lt_trans hx.2 one_pos))
    exact (h1 ▸ hB').of_eqOn (Sum.rec (fun _ p hp => hc (hearly hp) p.2) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ p hp => hd (hlate hp) p.2)
      (Sum.rec (fun _ _ _ _ => hm _ _) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ _ _ _ => hm _ _)
  · exact (hI {x | 0 < ψ x} ▸ hZ').of_eqOn
      (Sum.rec (fun _ p hp => hX.incoming () p hp) fun _ p hp => hd (hearly hp) p.2)
      (Sum.rec (fun _ p hp => hX.outgoing () p hp) fun k => k.elim)
      (Sum.rec (fun _ z hz hp => hX.eqOn_incoming () z hz hp) fun _ _ _ _ => hm _ _)
      (Sum.rec (fun _ z hz hp => hX.eqOn_outgoing () z hz hp) fun k => k.elim)

end Bordism

end FurtherProofs.Orbifold
