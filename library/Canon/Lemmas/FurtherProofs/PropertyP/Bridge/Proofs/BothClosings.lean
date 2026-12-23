/-
Cylinders with both kinds of holes from two doubles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedDouble
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.DoubleClosing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.LateSlices
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.PairCopies
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ShiftedHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TurnedCircle

/-!
# Closed cylinders with both kinds of holes

A joined product of pants and the surface of a neck gives a cylinder with two holes along the sheet
`z` of the product of the surface and a circle.  If the frame of the surface is turned by the right
label `u`, then the same construction gives the holes along `u * z`.

## Main definition

* `FurtherProofs.PropertyP.HasLetteredDouble`: a joined product whose number is not zero.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsPolar.number_eq_number`: copies of the surface in the
  neck are insertions before the holes.
* `FurtherProofs.PropertyP.SurfaceNeck.IsTurned.exists_isClosing`: both cylinders.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {K : SurfaceNeck} {J : K × ℝ → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]} {a b : N → ℂ}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}

/-- **Copies of the surface in a neck whose outer half lies before the holes** are insertions
before the holes. -/
theorem SurfaceNeck.IsPolar.number_eq_number {L : List (ℝ × (N → ℂ))} {H : IsStack a b L}
    {X : TwistedSpace} {j : (H.cylinder hf).piece → X.toPiece}
    {k : K.piece → (X.relabel swapSigns).toPiece} {c : ℝ}
    (h : K.IsPolar J (H.cylinder hf).base j k (Ioi 1) (-1) c) (hj : (H.cylinder hf).IsIn v X j)
    (hk : Piece.IsPart k) (hX : X.IsConnected) (hc : c ∈ Ioc 0 1) (hJ : IsCircleProduct J)
    {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) (m : ℕ) :
    number (X.relabel swapSigns) (K.places hk m) =
      H.number hf number hj [] (List.replicate m ⟨z, hJ.isCircleMap hz⟩) := by
  have hc0 := hc.1
  have hc1 := hc.2
  have h1 : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨σ, hσ, -, hσb⟩ := K.exists_subNeck h1
  obtain ⟨τ, hτ, -, hτb⟩ := K.exists_subNeck h2
  have h3 := K.number_subNeck isInvariant_number (hX.relabel _) hk hσ h1 hσb (l := []) .nil
    (by simp) m
  have h4 := K.number_subNeck isInvariant_number (hX.relabel _) (hk.comp hσ) hτ h2 hτb (l := [])
    .nil (by simp) m
  rw [List.append_nil, List.append_nil] at h3 h4
  have h5 : K.IsPolar J (H.cylinder hf).base j ((k ∘ σ) ∘ τ) univ (-1 + c / 9) (c / 9) := by
    intro x _
    have h6 : K.plane (σ (τ x)) = subPlane (1 / 2) (subPlane (-1) (K.plane x)) := by
      rw [plane, hσb, plane, hτb]
    have h0 := plane_ne_zero x
    have h7 : Real.log ‖K.plane (σ (τ x))‖ = (Real.log ‖K.plane x‖ + 1) / 9 := by
      rw [h6, log_norm_subPlane (z := subPlane (-1) (K.plane x))
        (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h0), log_norm_subPlane h0]
      ring
    have h8 : K.base x ∈ K.region := range_base.subset ⟨x, rfl⟩
    have h9 := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h0)).2 h8.1
    obtain ⟨y, hy, hyb⟩ := h (σ (τ x)) ((Real.log_pos_iff (norm_nonneg _)).1 (by
      rw [h7]
      linarith))
    refine ⟨y, hy, hyb.trans (Prod.ext ?_ ?_)⟩
    · show -1 + c * Real.log ‖K.plane (σ (τ x))‖ = -1 + c / 9 + c / 9 * Real.log ‖K.plane x‖
      rw [h7]
      ring
    · show J ((K.base (σ (τ x))).2, (K.plane (σ (τ x))).arg) = J ((K.base x).2, (K.plane x).arg)
      rw [h6, subPlane, Complex.arg_real_mul _ (Real.exp_pos _), subPlane,
        Complex.arg_real_mul _ (Real.exp_pos _), hσb, hτb]
  have hε : -1 + c / 9 - c / 9 < -1 + c / 9 + c / 9 := by linarith
  have hp : ∀ t ∈ Ioo (-1 + c / 9 - c / 9) (-1 + c / 9 + c / 9), ∀ y,
      (t, y) ∈ (H.cylinder hf).part := fun t ht y =>
    H.mem_part hf (by constructor <;> linarith [ht.1, ht.2]) y
  rw [h3, h4, h5.number_eq hJ hz hj.isPart _ hX (by linarith) hε hp m]
  have hT (y : (H.cylinder hf).piece) : ((H.slab hf).map hj.isPart).time (j y) =
      (((H.cylinder hf).base y).1 - -1) / (0 - -1) := hj.isPart.injective.extend_apply _ _ y
  have hT' (y : (H.cylinder hf).piece) :
      (((H.cylinder hf).slab hε hp).map hj.isPart).time (j y) =
        (((H.cylinder hf).base y).1 - (-1 + c / 9 - c / 9)) /
          (-1 + c / 9 + c / 9 - (-1 + c / 9 - c / 9)) := hj.isPart.injective.extend_apply _ _ y
  have h6 := isInvariant_number.places_eq_of_slab hX (S := (H.slab hf).map hj.isPart)
    (S' := ((H.cylinder hf).slab hε hp).map hj.isPart) (a := 0) (r := 2 * (c / 9)) le_rfl
    (by linarith) (by linarith) (fun x => ?_) (fun x hx => ?_)
    (w := (List.replicate m ⟨z, hJ.isCircleMap hz⟩).map (H.angle hf hj))
    (w' := List.replicate m
      ⟨_, ((H.cylinder hf).isAngle_slab hε hp (hJ.isCircleMap hz)).map hj.isPart⟩)
    ?_ (k := 0) (l := []) .nil (by simp [Slab.IsFree]) (by simp [Slab.IsFree])
  · exact (h6.trans (congrArg _ (List.append_nil _))).symm
  · constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, ?_, rfl⟩, ?_⟩
      · constructor <;> linarith [hy.1, hy.2]
      · rw [hT]
        constructor <;> linarith [hy.1, hy.2]
    · rintro ⟨⟨y, hy, rfl⟩, h7⟩
      rw [hT] at h7
      exact ⟨y, by constructor <;> linarith [h7.1, h7.2], rfl⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [hT, hT', show -1 + c / 9 + c / 9 - (-1 + c / 9 - c / 9) = 2 * (c / 9) by ring]
    field_simp
    ring
  · rw [List.map_replicate]
    exact List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_replicate, List.getElem_replicate]
      exact fun _ _ => rfl⟩

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] {α α' : Fin 2 → C(R, Circle)} {n n' : Fin 3 → R → ℝ}
  {u u' : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- Two products of pants and a surface are joined to a twisted space, and its number with some
copies of the surface in the ends is not zero. -/
def HasLetteredDouble (α : Fin 2 → C(R, Circle)) (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) : Prop :=
  ∃ (Y : TwistedSpace) (ψ : ℤˣ → pantsPiece α hn → Y.toPiece) (Λ : ℝ) (l : List (Place Y.toPiece)),
    Y.IsConnected ∧ IsJoinedPants hn Y ψ Λ ∧ IsSeparated l ∧ number Y l ≠ 0 ∧ l ≠ [] ∧
      ∀ p ∈ l, ∃ (s : ℤˣ) (i : Fin 3) (t : ℝ) (v : Circle), 0 < t ∧ t < 1 / 2 ∧
        ∀ c : Y.toPiece → ℂ,
          (∀ y, pantsTime (pantsProj y).1 < Λ → c (ψ s y) = (pantsProj y).1) →
            p.IsPoint c (ψ s '' {y | pantsTime (pantsProj y).1 < Λ}) (pantsEnd i (t, v))

/-- **A lettered double gives a closing.** -/
theorem HasLetteredDouble.exists_isClosing [Nonempty R] {hn : IsStableFrame 𝓘(ℝ, ℂ) n u}
    (H : HasLetteredDouble α hn) {d : R → K} (h : K.IsCopy α n u d)
    (hJ : IsCircleProduct J) (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1)
    {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) (hac : IsCircleMap a)
    (hbc : IsCircleMap b) (ha : IsSquareTimes univ (fun y => K.right (p y)) a)
    (hb : IsSquareTimes univ (fun y => K.left (p y) * z y) b) :
    ∃ (t t' : ℝ) (H₀ : IsStack a b [(t, z), (t', z)]) (Y : TwistedSpace)
      (j : (H₀.cylinder hf).piece → Y.toPiece) (k : K.piece → (Y.relabel swapSigns).toPiece)
      (c : ℝ), t < t' ∧ K.IsClosing J hf v H₀ j k c := by
  obtain ⟨Y, ψ, Λ, l, hY, H, hl, hln, hl0, hlψ⟩ := H
  obtain ⟨q, ρ, O, hO, χ, hχ, h1⟩ := H.exists_isDouble h
  refine hχ.exists_isClosing hY hl hl0 hln (fun P hP => ?_) hJ hF hp hz (hJ.isCircleMap hz) hac hbc
    ha hb
  obtain ⟨s, i, t, v, ht, ht', h2⟩ := hlψ P hP
  have hc : ∀ y, pantsTime (pantsProj y).1 < Λ → Function.extend
      (fun y : {y : pantsPiece α hn // pantsTime (pantsProj y).1 < Λ} => ψ s y)
      (fun y => ((pantsProj y.1).1 : ℂ)) 0 (ψ s y) = (pantsProj y).1 := fun y hy =>
    Function.Injective.extend_apply (fun y y' h => Subtype.ext ((H.isPartOn s).injOn y.2 y'.2 h)) _
      _ ⟨y, hy⟩
  exact ⟨s, h1 s _ hc P i t v ht ht' (h2 _ hc)⟩

/-- **Two lettered doubles give the closings with both holes.** -/
theorem SurfaceNeck.IsTurned.exists_isClosing [Nonempty R] {K' : SurfaceNeck} {i : K' → K}
    (h : K.IsTurned K' K.right i) {hn : IsStableFrame 𝓘(ℝ, ℂ) n u}
    {hn' : IsStableFrame 𝓘(ℝ, ℂ) n' u'} (H : HasLetteredDouble α hn) (H' : HasLetteredDouble α' hn')
    {d : R → K} {d' : R → K'} (hd : K.IsCopy α n u d) (hd' : K'.IsCopy α' n' u' d')
    (hc : PropertyP.IsCrossing K.right K.left) (hJ : IsCircleProduct J) (hF : K.IsTurnedFrame J f v)
    {p : N → K} (hp : ∀ q, p (J q) = q.1) {z : N → ℂ}
    (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) (x : N → ℂ)
    (hx : x = z ∨ x = K.right ∘ p * z) :
    ∃ (t t' : ℝ) (H : IsStack (K.right ∘ p) (K.left ∘ p * z) [(t, x), (t', x)]) (Y : TwistedSpace)
      (j : (H.cylinder hf).piece → Y.toPiece) (k : K.piece → (Y.relabel swapSigns).toPiece)
      (c : ℝ), t < t' ∧ K.IsClosing J hf v H j k c := by
  have hzc := hJ.isCircleMap hz
  have hrc : IsCircleMap (K.right ∘ p) :=
    ⟨K.contMDiff_right.comp (hJ.contMDiff_proj hp), fun _ => K.norm_right _⟩
  have hlc : IsCircleMap (K.left ∘ p * z) :=
    .mul ⟨K.contMDiff_left.comp (hJ.contMDiff_proj hp), fun _ => K.norm_left _⟩ hzc
  rcases hx with rfl | rfl
  · exact H.exists_isClosing hd hJ hF hp hz hrc hlc ⟨fun _ => 1, continuousOn_const, by simp⟩
      ⟨fun _ => 1, continuousOn_const, by simp⟩
  obtain ⟨J', f', hf', p', hJ', hF', hp', hip, huz, hcyl, m, hm, hms, hmf, hmn, hma⟩ :=
    h.exists_isCircleProduct (hf := hf) hJ hF hp hz
  have hpc : ContinuousOn p' univ := (hJ'.contMDiff_proj hp').continuous.continuousOn
  have h1 : IsSquareTimes univ (fun y => K.right (p y)) fun y => K'.right (p' y) := by
    simpa only [hip] using h.right_eq.comp_univ hpc
  have h2 := (h.left_eq.comp_univ hpc).mul (F' := K.right ∘ p * z) (G' := K.right ∘ p * z)
    ⟨fun _ => 1, continuousOn_const, by simp⟩
  obtain ⟨t, t', H₀, Y, j, k, c, htt', hC⟩ := H'.exists_isClosing (hf := hf') hd' hJ' hF' hp'
    (z := K.right ∘ p * z) huz hrc hlc h1.symm (by
      refine h2.symm.trans ⟨fun _ => 1, continuousOn_const, fun y _ => ⟨one_ne_zero, ?_⟩⟩
      have h3 := Complex.conj_mul' (K.right (p y))
      rw [K.norm_right, Complex.ofReal_one, one_pow] at h3
      simp only [hip, Pi.mul_apply, Function.comp_apply]
      linear_combination -(K.left (p y) * z y) * h3)
  obtain ⟨e, he, hev, heb⟩ := hcyl H₀
  have hes : Function.Surjective e := fun y => by
    obtain ⟨x, hx⟩ := (HoledCylinder.range_base (C := H₀.cylinder hf)).ge
      (HoledCylinder.base_mem (C := H₀.cylinder hf') y)
    obtain ⟨g, hg⟩ := HoledCylinder.base_eq_iff.1 ((heb x).trans hx)
    exact ⟨g • x, (he.map_smul g x).trans hg⟩
  have hk : K.IsIn (Y.relabel swapSigns) (k ∘ m) := ⟨hC.isIn_neck.isPart.comp hm,
    hC.isIn_neck.carriesField.comp hmf hC.isIn_neck.isPart hm⟩
  have hpol {S : Set ℝ} {t ε : ℝ} (h : K'.IsPolar J' (H₀.cylinder hf').base j k S t ε) :
      K.IsPolar J (H₀.cylinder hf').base j (k ∘ m) S t ε := fun x hx => by
    obtain ⟨y, hy, hyb⟩ := h (m x) (by rwa [hmn])
    exact ⟨y, hy, hyb.trans (hma _ _ _)⟩
  have hpol' {S : Set ℝ} {t ε : ℝ} (h : K'.IsPolar J' (H₀.cylinder hf').base j k S t ε) :
      K.IsPolar J (H₀.cylinder hf).base (j ∘ e) (k ∘ m) S t ε := fun x hx => by
    obtain ⟨y, hy, hyb⟩ := hpol h x hx
    obtain ⟨y, rfl⟩ := hes y
    exact ⟨y, hy, (heb y).symm.trans hyb⟩
  refine ⟨t, t', H₀, Y, j ∘ e, k ∘ m, c, htt', {
    isConnected := hC.isConnected
    isIn := hC.isIn.comp he hev
    isIn_neck := hk
    isConnected_cut := SurfaceNeck.isConnected_cut_congr _ _ ?_ hC.isConnected_cut
    isPolar_inner := hpol' hC.isPolar_inner
    isPolar_outer := hpol' hC.isPolar_outer
    notMem := fun {x} hx ⟨y, hy⟩ => hC.notMem (x := m x) (by rwa [hmn]) ⟨e y, hy⟩
    mem_Ioc := hC.mem_Ioc
    hole_le := hC.hole_le
    exists_number_ne_zero := ?_ }⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ := hms x
      exact ⟨x, (hmn x).symm.trans hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨m x, (hmn x).trans hx, rfl⟩
  obtain ⟨r, hr⟩ := hC.exists_number_ne_zero
  refine ⟨r, fun h0 => hr ?_⟩
  rw [hC.isPolar_outer.number_eq_number (z := K.right ∘ p * z) hC.isIn hC.isIn_neck.isPart
    hC.isConnected hC.mem_Ioc hJ' huz]
  rw [(hpol hC.isPolar_outer).number_eq_number hC.isIn hk.isPart hC.isConnected hC.mem_Ioc hJ hz]
    at h0
  obtain ⟨o, -⟩ := K.exists_odd
  refine Eq.trans ?_ h0
  refine (hJ.number_replicate_eq isInvariant_number vanishesOnTori_number hp hz hzc o hc
    K.contMDiff_right K.norm_right K.contMDiff_left K.norm_left (m := 0) ?_ Even.zero _ htt' H₀
    hC.isConnected hC.isIn _).symm
  have h3 := circlePairing_swap o K.contMDiff_right K.norm_right K.contMDiff_right K.norm_right
  push_cast
  linarith

end FurtherProofs.PropertyP
