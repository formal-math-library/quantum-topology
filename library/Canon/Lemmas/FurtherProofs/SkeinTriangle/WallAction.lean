/-
Necks in a four-orbifold which are walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.MarkedNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.OutsideMap
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckNumbers

/-!
# Walls with the action of a neck

A neck in the cylinder over a slice goes round some changes of a bundle over a four-orbifold, which
is this cylinder off the changes.  The bundle may be changed so that the neck is a wall.  The maps
which count solutions outside of this wall have the coefficients of the neck.

## Main definition

* `FurtherProofs.SkeinTriangle.HasNeckAction hM w K K' u q`: the maps outside of the wall `w` have
  the coefficients `u` and `q`.

## Main results

* `FurtherProofs.SkeinTriangle.IsInnerNeck.exists_wall`: the neck becomes a wall.
* `FurtherProofs.SkeinTriangle.IsInnerNeck.hasNeckAction`: its outside.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold OrbifoldSpace Bordism SingularCube

section A

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {N J : FloerSlice}

/-- The maps which count solutions between the walls `K` and `K'`, outside of the wall `w`, have the
coefficients `u` and `q`. -/
def HasNeckAction (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (w : Wall F J.datum r)
    (K K' : Wall F N.datum r) (u : J.Generator → ℤ)
    (q : J.Generator → J.Generator → J.Generator → ℤ) : Prop :=
  ∀ R : WallPart (N := slice (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice))
      (Sum.rec (Sum.rec (fun _ => K) fun _ => w) (Sum.rec (fun _ => K') fun k => k.elim))
      (endSign (Unit ⊕ Unit) (Unit ⊕ Empty)),
    ∃ B : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
        (Sum.elim (fun _ : Unit => N) noSlice),
      (∀ {s s' b}, B.IsCount s s' b → IsNeckAction u q N.boundary (neckMap b)) ∧
        ∃ i V, B.IsIsomorphism (R.ends.toBordism (hM.hasIndexStep.openPart R.part)
          R.exists_time_pos) i V

end A

variable {M : Type} [TopologicalSpace M] [T2Space M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {r : ℝ} {N J : FloerSlice}
  {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)} {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {f : ℝ × N.Space → ℝ} {β δ : ℝ} {Φ : ℝ × N.Space ≃ₜ M}
  {φ : OpenPartialHomeomorph (ℝ × N.Space) M} {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F' : QuaternionBundle T'} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **A neck in a four-orbifold becomes a wall.**  Along `φ`, a part of the homeomorphism `Φ`, the
bundle `F` is the cylinder over `N`, and `V` is an isomorphism from `F` to `F'`.  Then `F'` can be
changed near the slice `J`, so that it is a wall. -/
theorem IsInnerNeck.exists_wall (h : IsInnerNeck N J c n f β δ) (hφΦ : ∀ p ∈ φ.source, φ p = Φ p)
    (hφ : N.bundle.cylinder.AgreesAlong F.toMetricBundle φ) (hcs : c.target ⊆ φ.source)
    (hT : T'.IsPositive T (.refl M)) (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hF : F.IsCovered F'.toMetricBundle (.refl M) V) (hr : -4 < r) :
    ∃ (T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (F₁ : QuaternionBundle T₁)
      (V₁ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (D : Set M) (hD : IsOpen D) (w : Wall F₁ J.datum r),
      T₁.IsPositive T' (.refl M) ∧ (∀ x p q, V₁ x (p * q) = V₁ x p * V₁ x q) ∧
        F'.IsCovered F₁.toMetricBundle (.refl M) V₁ ∧ (∀ x ∈ D, V₁ x = .refl ℝ ℍ[ℝ]) ∧
        EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => (V (Φ (c p))).trans (V₁ (Φ (c p))))
          (fun p => (n p).symm) {p | |p.1| < 1 / 8} ∧ (∀ p, 1 / 2 ≤ |f p| → Φ p ∈ D) ∧
        F'.toMetricBundle.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet D hD) ∧
        (∀ p, w.place (Φ p) = 16 * (r + 4) * f p) ∧ (∀ p, Φ p ∈ w.core → |f p| < 1 / 2) ∧
        ∀ p ∈ w.map.source, w.map p = Φ (c (1 / (16 * (r + 4)) * p.1, p.2)) := by
  have h1 := (h.isMark.trans hφ.isPositive (fun _ _ _ => rfl) hφ.isCovered).trans hT.symm hV hF
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h1
  have hc {p : ℝ × J.Space} (hp : p ∈ c.source) : c p ∈ φ.source := hcs (c.map_source hp)
  have h2 : (c.trans φ).source = Ioo (-1) 1 ×ˢ univ :=
    (inter_eq_left.2 fun p hp => hc hp).trans h.source_eq
  have h3 {p : ℝ × J.Space} (hp : |p.1| < 1) : p ∈ c.source := h.source_eq ▸ ⟨abs_lt.1 hp, trivial⟩
  obtain ⟨T₁, F₁, V₁, D, hD, w, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h1.exists_wall h2
    (f := f ∘ Φ.symm) (h.continuous.comp Φ.symm.continuous) (fun p hp => by
      have hp' : p ∈ c.source := hp.1
      show f (Φ.symm (φ (c p))) = p.1
      rw [hφΦ _ (hc hp'), Φ.symm_apply_apply]
      exact h.apply_neck p.1 p.2 (h.source_eq ▸ hp').1) (fun x hx => by
      have hx' := h.mem_target (Φ.symm x) (abs_lt.1 hx)
      have h4 : φ (Φ.symm x) = x := (hφΦ _ (hcs hx')).trans (Φ.apply_symm_apply x)
      exact h4 ▸ ⟨φ.map_source (hcs hx'), by
        show φ.symm (φ (Φ.symm x)) ∈ c.target
        rwa [φ.left_inv (hcs hx')]⟩) hr
  refine ⟨T₁, F₁, V₁, D, hD, w, h4, h5, h6, h7, fun p hp hp' => ?_, fun p hp => h9 ?_, h10,
    fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h14 := hφΦ _ (hc (h3 (p := proj p) (lt_trans hp' (by norm_num))))
    have h15 : V₁ (φ (c (proj p))) =
        (((n (proj p)).trans (.refl ℝ ℍ[ℝ])).trans (V (φ (c (proj p))))).symm := h8 p hp hp'
    show (V (Φ (c (proj p)))).trans (V₁ (Φ (c (proj p)))) = (n (proj p)).symm
    rw [← h14, h15]
    exact LinearIsometryEquiv.ext fun x => congrArg (n (proj p)).symm
      ((V (φ (c (proj p)))).symm_apply_apply x)
  · show 1 / 2 ≤ |f (Φ.symm (Φ p))|
    rwa [Φ.symm_apply_apply]
  · rw [h11, Function.comp_apply, Φ.symm_apply_apply]
  · have h14 := h12 _ hp
    rwa [Function.comp_apply, Φ.symm_apply_apply] at h14
  · rw [h13]
    have h14 : |p.1| < r + 4 := abs_lt.2 (w.source_eq.le hp).1
    have h15 : 0 < 16 * (r + 4) := by linarith
    refine hφΦ _ (hc (h3 ?_))
    rw [abs_mul, abs_of_pos (one_div_pos.2 h15), one_div, inv_mul_lt_iff₀ h15]
    linarith

/-- **The outside of a neck** acts with the coefficients of the neck. -/
theorem IsInnerNeck.hasNeckAction [MeasurableSpace M] [BorelSpace M]
    (h : IsInnerNeck N J c n f β δ) {u : J.Generator → ℤ}
    {q : J.Generator → J.Generator → J.Generator → ℤ}
    (hup : ∀ {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)}, R.IsOuter c n f β → ∀ {s s' b}, R.IsCount s s' b →
        IsNeckAction u q N.boundary (neckMap b))
    (hφΦ : ∀ p ∈ φ.source, φ p = Φ p) (hφ : N.bundle.cylinder.AgreesAlong F.toMetricBundle φ)
    {g g' : N.Space → ℝ} (hg : IsSmoothFunction (𝓡 3) g) (hg' : IsSmoothFunction (𝓡 3) g')
    (hgg' : ∀ y, g y + 1 ≤ g' y)
    (hfg : ∀ p, f p < 1 → p.1 ∈ Icc (g p.2 + 1 / 4) (g' p.2 - 1 / 4))
    (hs : ∀ p, 0 < f p → p.1 ∈ Ioo (g p.2 - 1 / 4) (g' p.2 + 1 / 4) → p ∈ φ.source)
    (hcs : c.target ⊆ φ.source) (hT : T'.IsPositive T (.refl M))
    (hV : ∀ x p q, V x (p * q) = V x p * V x q) (hF : F.IsCovered F'.toMetricBundle (.refl M) V)
    (hVc : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => V (Φ (c p))) (fun p => (n p).symm)
      {p | |p.1| < 1 / 8})
    (hVg : ∀ p, |p.1 - g p.2| < 1 / 4 ∨ |p.1 - g' p.2| < 1 / 4 → V (Φ p) = .refl ℝ ℍ[ℝ])
    {w : Wall F' J.datum r} {K K' : Wall F' N.datum r}
    (hw : ∀ p, w.place (Φ p) = 16 * (r + 4) * f p)
    (hwc : ∀ p ∈ w.map.source, w.map p = Φ (c (1 / (16 * (r + 4)) * p.1, p.2)))
    (hK : ∀ p, K.place (Φ p) = 4 * (r + 4) * (p.1 - g p.2))
    (hKg : ∀ p ∈ K.map.source, K.map p = Φ (g p.2 + 1 / (4 * (r + 4)) * p.1, p.2))
    (hK' : ∀ p, K'.place (Φ p) = 4 * (r + 4) * (p.1 - g' p.2))
    (hKg' : ∀ p ∈ K'.map.source, K'.map p = Φ (g' p.2 + 1 / (4 * (r + 4)) * p.1, p.2)) (hr : 0 ≤ r)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) : HasNeckAction hM w K K' u q := fun X => by
  obtain ⟨_, _, R, _, _, _, _, _, _, -, -, -, hR⟩ := h.exists_isComposite
  exact ⟨R, hup hR, WallPart.exists_isIsomorphism_of_isOuter h hR hφΦ hφ hg hg' hgg' hfg hs hcs hT
    hV hF hVc hVg hw hwc hK hKg hK' hKg' hr X _⟩

end FurtherProofs.SkeinTriangle
