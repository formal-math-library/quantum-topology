/-
The closed four-manifold of a triangle of surgeries, cut along a level: the bundle on its two sides.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.LineOf
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Shrink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LatitudeOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LevelShrink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LevelSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LineCoordinate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.SideBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Sides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Traces

/-!
# The bundle on the two sides of a level

The closed four-manifold of a triangle of surgeries, cut along a level, is a sum of a cylinder and
the projective plane along a circle of latitude.  After a change of the frame, its bundle is on one
side that of the cylinder, and on the other side it is covered by that of the plane.

## Main result

* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.exists_levelBundle`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit Join

namespace IsTriangle.IsBundle

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T₀ : MetricFrame (𝓡 4) (Circuit hτ) 4} {F₀ : QuaternionBundle T₀} (hF : h.IsBundle F₀)
include hF

/-- **The bundle on the two sides** of the level `k`: far out the change of the frame is trivial,
and the ends are those of the cylinder. -/
theorem exists_levelBundle {k : Fin 3} {X : Bordism (fun _ : Unit => N k) fun _ : Unit => N k}
    {a : OpenPartialHomeomorph X.Space (Circuit hτ)}
    (hX : X.IsEmbedded F₀ (between hτ k (k + 3)) (fun _ => earlyEnd (neck hτ (h.isFilling k)))
      (fun _ => lateEnd (neck hτ (h.isFilling k))) a) {ρ : Fin 3 → ℝ}
    (hρ₀ : 0 < ρ 0) (hρ₁ : ρ 0 < ρ 1) (hρ₂ : 2 * ρ 1 ≤ ρ 2) (hρ : ρ 2 < 1 / 16) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space 4) (F : QuaternionBundle T)
      (U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (S : CircleSum (N k).Space ProjectivePlane X.Space (latitudeMap (1 / 2)) Real.pi)
      (c : ℝ → Circle), S.tube = τ' k ∧ S.radius = ρ ∧ S.size 2 = ε ∧
        IsLevelSum hτ (ψ k) k c a S ∧
        (X.frame.IsPositive T (.refl X.Space) ∧ (∀ x p q, U x (p * q) = U x p * U x q) ∧
          X.bundle.IsCovered F.toMetricBundle (.refl X.Space) U) ∧
        (latitudeFrame.IsPositive T S.inner ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
          latitudeBundle.IsCovered F.toMetricBundle S.inner V) ∧
        (N k).bundle.cylinder.IsIdentification F.toMetricBundle S.outer ∧
        ∃ r, (∀ p : ℝ × (N k).Space, p.1 < -r → X.incoming () p = S.outer (p.1 - 1, p.2) ∧
            U (X.incoming () p) = .refl ℝ ℍ[ℝ]) ∧
          ∀ p : ℝ × (N k).Space, r < p.1 → X.outgoing () p = S.outer (p.1 + 1, p.2) ∧
            U (X.outgoing () p) = .refl ℝ ℍ[ℝ] := by
  obtain ⟨c, hc, hc', hco, hc1, hc2⟩ := exists_lineCoordinate k
  obtain ⟨oC, hP, hC, hT⟩ := hF.exists_isOriented
  have ha' : a.target = {x | height hτ x ≠ -root k} :=
    hX.target_eq.trans (congrArg (height hτ ⁻¹' ·) (image_clock_Ioo_add_three k))
  obtain ⟨J, Φ, S, hSτ, hSρ, hSε, hSi, hJa, hSo, hΦa, hLS, h1, h2⟩ := exists_circleSum hτ hC
    (h.isFilling k) (fun y hy => h.preservesAt k hy) hco hP hc hc' hX.source_eq ha' hρ₀ hρ₁ hρ₂ hρ
      hε
  have hSi' {p} (hp : p ∈ J.source) : p ∈ S.inner.source ∧ a (S.inner p) = J p := by
    rw [hSi]
    exact ⟨⟨hp, hJa (J.map_source hp)⟩, a.right_inv (hJa (J.map_source hp))⟩
  have hSo' {q} (hq : q ∈ Φ.source) : q ∈ S.outer.source ∧ a (S.outer q) = Φ q := by
    rw [hSo]
    exact ⟨⟨hq, hΦa (Φ.map_source hq)⟩, a.right_inv (hΦa (Φ.map_source hq))⟩
  obtain ⟨s, hs⟩ := hLS.exists_apply_inner
  obtain ⟨l, hl, hl'⟩ := hLS.exists_apply_outer
  obtain ⟨m, hm⟩ := hLS.exists_apply_outer_eq
  rw [hSτ] at hl' hm
  have h3 (q) (hq : q ∈ Φ.source) : Φ q ∈ range (outer hτ) ∪ height hτ ⁻¹' arc k :=
    (hSo' hq).2 ▸ hLS.apply_outer_mem (hSo' hq).1
  have h4 (q) (hq : q ∈ Φ.source) := (hSo' hq).2 ▸ hm q (hSo' hq).1
  obtain ⟨W, hW, hW', hWn⟩ := hF.exists_isCovered_levels k (Φ := Φ.toOpenPartialHomeomorph)
    Φ.contMDiffOn_toFun h3 fun q hq => by
      by_cases hq' : q.2 ∈ range (τ' k)
      · obtain ⟨⟨z, w⟩, hzw⟩ := hq'
        obtain ⟨t, y⟩ := q
        obtain rfl : τ' k (z, w) = y := hzw
        exact .inr ⟨z, w, _, hl (t, ‖w‖), rfl, congrArg Prod.snd
          ((congrArg _ (hSo' hq).2.symm).trans (hl' t z w (hSo' hq).1))⟩
      · exact .inl (congrArg Prod.snd (h4 q hq (.inl hq')))
  obtain ⟨V, hV, hV'⟩ := hF.exists_isCovered_plane isOfLine_latitudeBundle
    (J := J.toOpenPartialHomeomorph) J.contMDiffOn_toFun fun p hp => by
      obtain ⟨q, hq, hq'⟩ := hs p (hSi' hp).1
      exact ⟨_, q, (hSi' hp).2.symm.trans hq, hq'⟩
  have hXa := hX.agreesAlong.symm
  have hWX : (N k).bundle.cylinder.IsCovered X.bundle.toMetricBundle S.outer W := by
    rw [hSo]
    exact (hW'.trans hXa.isCovered Φ.contMDiffOn_toFun).congr fun q _ => (W q).trans_refl.symm
  have hVX : latitudeBundle.IsCovered X.bundle.toMetricBundle S.inner V := by
    rw [hSi]
    exact (hV'.trans hXa.isCovered J.contMDiffOn_toFun).congr fun q _ => (V q).trans_refl.symm
  have hW0 : (N k).frame.cylinder.IsPositive X.frame S.outer := by
    rw [hSo]
    exact ((N k).isOriented.cylinder.isPositive (j := Φ.toOpenPartialHomeomorph) hT
      Φ.contMDiffOn_toFun Φ.contMDiffOn_invFun h2).trans hXa.isPositive
  have hV0 : latitudeFrame.IsPositive X.frame S.inner := by
    rw [hSi]
    exact (isOriented_latitudeFrame.isPositive (j := J.toOpenPartialHomeomorph) hT
      J.contMDiffOn_toFun J.contMDiffOn_invFun h1).trans hXa.isPositive
  obtain ⟨b, hb, hb'⟩ := exists_between (S.strictMono_size (by decide : (0 : Fin 3) < 1))
  obtain ⟨T, F, U, h5, h6, h7, h8, h9⟩ := S.exists_isIdentification_outer hW0 hW hWX hb
  have hu := S.source_inner ▸ S.inner.open_source
  let S' := S.shrink hb.le hb' le_rfl (S.strictMono_radius (by decide : (0 : Fin 3) < 1))
    (isOpen_compl_iff.1 hu)
  have hVT := (hVX.trans h6 hV0.contMDiffOn)
  have hVT0 := hV0.trans h5
  rw [OpenPartialHomeomorph.trans_refl] at hVT hVT0
  have hSo'' : S.outer.source ⊆ Φ.source := hSo ▸ inter_subset_left
  have hρ' (i) : ![S.radius 0, S.radius 1, S.radius 2] i = ρ i := by
    rw [← hSρ]
    fin_cases i <;> rfl
  obtain ⟨L, hL, hLs, -⟩ := exists_levels hτ (h.isFilling k)
  have key {q : ℝ × (N k).Space} {t : ℝ} (ht : t ∈ Ioo (-1) 1) (hqm : m ≤ |q.1|)
      (hqb : S.size 1 < |q.1|) (hqt : c q.1 = clock (k + t / 2)) {x : X.Space}
      (hx : a x = neck hτ (h.isFilling k) (t, q.2)) : x = S.outer q ∧ U x = .refl ℝ ℍ[ℝ] := by
    have hqS : q ∉ tubeBox S.tube b := fun hq => (hq.1.trans_lt hb').not_gt hqb
    have hqS' : q ∈ S.outer.source := S.source_outer ▸ fun hq => hqS (tubeBox_mono hb.le hq)
    have hp : (t, q.2) ∈ (neck hτ (h.isFilling k)).source :=
      (source_neck hτ (h.isFilling k)).ge ⟨ht, trivial⟩
    have h10 : Φ q = neck hτ (h.isFilling k) (t, q.2) := by
      refine L.injOn (hLs.ge (h3 q (hSo'' hqS'))) (hLs.ge (.inr ?_)) ?_
      · exact (target_neck hτ (h.isFilling k)).le ((neck hτ (h.isFilling k)).map_source hp)
      · rw [hL, hL, h4 q (hSo'' hqS') (.inr (.inl hqm)), levelMap_neck hτ (h.isFilling k) hp, hqt]
    have h11 : x = S.outer q := a.injOn (hX.source_eq.ge trivial) (hX.source_eq.ge trivial)
      (hx.trans (h10.symm.trans (hSo' (hSo'' hqS')).2.symm))
    refine ⟨h11, ?_⟩
    rw [h11, h8 q hqS, hWn q (hSo'' hqS') _ hp h10 rfl]
    rfl
  refine ⟨T, F, U, fun p => (V p).trans (U (S.inner p)), S', c, hSτ, funext hρ', hSε,
    hLS.shrink hb.le hb' le_rfl (S.strictMono_radius (by decide)) (isOpen_compl_iff.1 hu),
    ⟨h5, h7, h6⟩, ⟨hVT0.restrOpen hu, fun p x y => ?_, fun k l x hx => hVT k l x hx.1⟩, h9,
    max m (max (S.size 1) 1), fun p hp => ?_, fun p hp => ?_⟩
  · exact (congrArg _ (hV p x y)).trans (h7 _ _ _)
  · obtain ⟨h10, h11⟩ := max_lt_iff.1 (lt_neg.1 hp)
    obtain ⟨h11, h12⟩ := max_lt_iff.1 h11
    have h13 : |p.1 - 1| = 1 - p.1 := (abs_of_neg (by linarith)).trans (neg_sub _ _)
    refine key (q := (p.1 - 1, p.2)) (t := (1 - p.1)⁻¹) ⟨?_, inv_lt_one_of_one_lt₀ (by linarith)⟩
      (h13.ge.trans' (by linarith)) (h13.ge.trans_lt' (by linarith)) ?_
        (hX.incoming () p (by linarith))
    · exact neg_one_lt_zero.trans (inv_pos.2 (by linarith))
    · rw [hc1 _ (by linarith), neg_sub]
  · obtain ⟨h10, h11⟩ := max_lt_iff.1 hp
    obtain ⟨h11, h12⟩ := max_lt_iff.1 h11
    have h13 : |p.1 + 1| = 1 + p.1 := (abs_of_pos (by linarith)).trans (add_comm _ _)
    refine key (q := (p.1 + 1, p.2)) (t := -(1 + p.1)⁻¹)
      ⟨neg_lt_neg (inv_lt_one_of_one_lt₀ (by linarith)), ?_⟩
      (h13.ge.trans' (by linarith)) (h13.ge.trans_lt' (by linarith)) ?_
        (hX.outgoing () p (by linarith))
    · exact (neg_lt_zero.2 (inv_pos.2 (by linarith))).trans one_pos
    · rw [hc2 _ (by linarith), add_comm p.1, neg_div, ← sub_eq_add_neg]

end IsTriangle.IsBundle

end FurtherProofs.InstantonKnot
