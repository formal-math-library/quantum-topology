/-
Spin-c structures over the product of an interval and a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SliceSection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialCylinder
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.HomologousConjugation

/-!
# Spin-c structures over a product

A spin-c structure over the product of an interval and a closed framed three-manifold is that of a
vector field without zeros.  For there is a spinor of length one near a slice; it turns the complex
structure into a field of imaginary units, the direction of the vector field.  The structures of two
vector fields are isomorphic if and only if the fields are homologous.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isIso_cylinderSpinors`: the vector field.
* `FurtherProofs.MonopoleKnot.exists_isIso_cylinderSpinors_iff`: isomorphic structures.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (direction imQ imQ_re imQ_imI imQ_imJ imQ_imK)

/-- Conjugate imaginary quaternions. -/
private theorem norm_mul_and_mul_eq {g r n m : ℍ[ℝ]} (hg : Quaternion.normSq g = 1) (hr1 : ‖r‖ = 1)
    (hr : r * (Complex.I : ℍ[ℝ]) = -(m * r)) (hm : m = star g * n * g) :
    ‖g * r‖ = 1 ∧ g * r * (Complex.I : ℍ[ℝ]) = -(n * (g * r)) := by
  refine ⟨?_, ?_⟩
  · rw [norm_mul, hr1, mul_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      ((sq _).trans ((Quaternion.normSq_eq_norm_mul_self _).symm.trans hg))
  · rw [mul_assoc, hr, hm, mul_neg, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      Quaternion.self_mul_star, hg, Quaternion.coe_one, one_mul, mul_assoc]

section Iso

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}
  {j : OpenPartialHomeomorph N M} {S' : SpincBundle T'} {S : SpincBundle T}

/-- Two structures are isomorphic if spinors of length one turn the complex structure into the same
field of imaginary quaternions. -/
private theorem exists_isIso_of_mul_eq (h : T'.IsIdentification T j) {φ : N → ℍ[ℝ]} {ψ : M → ℍ[ℝ]}
    {n : N → ℍ[ℝ]} (hn : ∀ x ∈ j.source, (n x).re = 0)
    (hφ : ∀ x ∈ j.source, S'.plus.IsSmoothAt φ x ∧ ‖φ x‖ = 1 ∧
      φ x * (Complex.I : ℍ[ℝ]) = -(n x * φ x))
    (hψ : ∀ x ∈ j.source, S.plus.IsSmoothAt ψ (j x) ∧ ‖ψ (j x)‖ = 1 ∧
      ψ (j x) * (Complex.I : ℍ[ℝ]) = -(n x * ψ (j x))) : ∃ g, S'.IsIso S j g := by
  choose! g hg using fun x hx => exists_star_mul_eq (hn x hx) (hψ x hx).2.2 (hφ x hx).2.2
  have h1 : ∀ x ∈ j.source, phase (g x) (ψ (j x)) = φ x := fun x hx => by
    rw [phase_apply, ← hg x hx, ← mul_assoc, Quaternion.self_mul_star, ← Quaternion.star_mul_self,
      star_mul_self_eq_one (hψ x hx).2.1, one_mul]
  refine ⟨g, SpincBundle.isIso_of_forall h (fun x hx => ?_) fun x hx => ⟨ψ, (hψ x hx).1, ?_, ?_⟩⟩
  · have h2 := congrArg norm (h1 x hx)
    rwa [norm_phase, (hψ x hx).2.1, one_mul, (hφ x hx).2.1] at h2
  · filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
    rw [← j.right_inv hy, (hψ _ (j.map_target hy)).2.1]
  · exact (hφ x hx).1.congr_of_eventuallyEq (by
      filter_upwards [j.open_source.mem_nhds hx] with y hy using h1 y hy)

end Iso

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) (h0 : ∀ y, u y ≠ 0)

omit [T2Space Y] [CompactSpace Y] in
/-- The spinors of a vector field are the multiples of one of length one. -/
private theorem exists_spinor : ∃ s : Y → ℍ[ℝ], (∀ y, ‖s y‖ = 1) ∧
    (∀ y, s y * (Complex.I : ℍ[ℝ]) = -(imQ (direction he u y) * s y)) ∧
    ∀ (Φ : ℝ × Y → ℍ[ℝ]) p, (cylinderSpinors he hu h0).plus.IsSmoothAt (fun q => Φ q * s q.2) p ↔
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ p := by
  set s := toSpinor he hu h0 1
  set F := (sliceSpinors he hu h0).toMetricBundle
  have hs : F.IsSmooth s := (isSmooth_toSpinor he hu h0).2 contMDiff_const
  have hs1 (y : Y) : ‖s y‖ = 1 := (norm_toSpinor he hu h0).trans norm_one
  refine ⟨s, hs1, fun y => ?_, fun Φ p => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := exists_toSpinor_eq he hu h0 y
    have h : s y = r := (hr' 1).trans (one_mul _)
    rw [h, hr]
  · obtain ⟨(b : Bool), hb⟩ := (sliceCover he hu h0).exists_mem_source p.2
    have hm := ((sliceCover he hu h0).toMetricFrame.cylinder.isOpen_source b).mem_nhds hb
    have h1 : (cylinderSpinors he hu h0).plus.read b (fun q => Φ q * s q.2) =ᶠ[𝓝 p]
        fun q => Φ q * F.read b s q.2 := by
      filter_upwards [hm] with q hq
      obtain ⟨z, hz⟩ := exists_sliceSpinors_turn_eq he hu h0 hq
      refine (hz _).trans (Eq.trans ?_ (congrArg (Φ q * ·) (hz (s q.2))).symm)
      rw [phase_apply, phase_apply, mul_assoc]
    have h2 (y : Y) : F.read b s y * star (F.read b s y) = 1 := by
      have h2 : ‖F.read b s y‖ = 1 := ((F.turn b y).norm_map _).trans (hs1 y)
      rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, star_mul_self_eq_one h2]
    have h3 : ContDiff ℝ ∞ fun q : ℍ[ℝ] × ℍ[ℝ] => q.1 * q.2 := contDiff_fst.mul contDiff_snd
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q => F.read b s q.2) p :=
      ((hs b).contMDiffAt (((sliceCover he hu h0).isOpen_source b).mem_nhds hb)).comp p
        contMDiffAt_snd
    rw [MetricBundle.isSmoothAt_iff (k := b) hb]
    refine ⟨fun h => ?_, fun h =>
      (h3.comp_contMDiffAt (h.prodMk_space h4)).congr_of_eventuallyEq h1⟩
    refine (h3.comp_contMDiffAt ((h.congr_of_eventuallyEq h1.symm).prodMk_space
      (SeibergWitten.starQuaternionCLM.contMDiff.contMDiffAt.comp p h4))).congr_of_eventuallyEq
        (.of_forall fun q => ?_)
    exact (by rw [mul_assoc, h2, mul_one] :
      Φ q = Φ q * F.read b s q.2 * star (F.read b s q.2))

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

omit [T2Space Y] [CompactSpace Y] in
private theorem isSmoothAt_forms_cylinder (a : ℝ × Y → PiLp 2 fun _ : Fin 4 => ℝ) (q : ℝ × Y) :
    (MetricBundle.trivial (sliceCover he hu h0).toMetricFrame.cylinder ℝ).forms.IsSmoothAt a q ↔
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞ a q :=
  iff_of_eq (congrArg (fun f => ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3))
    𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞ f q) (funext fun p => forms_turn_cylinder he hu h0 _ p (a p)))

/-- The image of the complex structure under a quaternion of length one. -/
private theorem mul_eq_and_dotProduct {p : ℍ[ℝ]} (hp : ‖p‖ = 1) {n : Fin 3 → ℝ}
    (hn : n = fun k => -spinorVector (phase Complex.I p) p k.succ) :
    p * (Complex.I : ℍ[ℝ]) = -(imQ n * p) ∧ n ⬝ᵥ n = 1 := by
  have h1 := toQuaternion_spinorVector (phase Complex.I p) p
  have h2 : imQ n = -(p * (Complex.I : ℍ[ℝ]) * star p) := by
    rw [phase_apply] at h1
    rw [hn, ← h1]
    refine QuaternionAlgebra.ext ?_ rfl rfl rfl
    rw [h1, imQ_re, Quaternion.re_neg]
    simp
    ring
  refine ⟨by rw [h2, neg_mul, neg_neg, mul_assoc, star_mul_self_eq_one hp, mul_one], ?_⟩
  have h3 := congrArg Quaternion.normSq h2
  rw [Quaternion.normSq_neg, map_mul, map_mul, Quaternion.normSq_star,
    Quaternion.normSq_eq_norm_mul_self p, hp] at h3
  simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h3
  rw [dotProduct, Fin.sum_univ_three]
  linarith

omit [T2Space Y] [CompactSpace Y] in
/-- A spinor of length one turns the complex structure into a smooth field of imaginary
quaternions. -/
private theorem exists_field {j : OpenPartialHomeomorph (ℝ × Y) M}
    (h : (sliceCover he hu h0).toMetricFrame.cylinder.IsIdentification T j) {S : SpincBundle T}
    {φ : M → ℍ[ℝ]} {s : Set (ℝ × Y)}
    (hφ : ∀ q ∈ s, q ∈ j.source ∧ S.plus.IsSmoothAt φ (j q) ∧ ‖φ (j q)‖ = 1) :
    ∃ n : ℝ × Y → Fin 3 → ℝ, ∀ q ∈ s, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ n q ∧
      φ (j q) * (Complex.I : ℍ[ℝ]) = -(imQ (n q) * φ (j q)) ∧ n q ⬝ᵥ n q = 1 := by
  refine ⟨fun q k => -spinorVector (phase Complex.I (φ (j q))) (φ (j q)) k.succ, fun q hq => ?_⟩
  obtain ⟨hj, hφ, hφ1⟩ := hφ q hq
  have h1 := ((h.trivial (V := ℝ)).forms.isSmoothAt_comp_iff
    (f := fun _ => (EuclideanSpace.single 0 1 : PiLp 2 fun _ : Fin 4 => ℝ)) hj).1
      ((isSmoothAt_forms_cylinder he hu h0 _ q).2 contMDiffAt_const)
  have h2 : S.minus.IsSmoothAt φ (j q) :=
    (S.isParallelPairing_clifford.isSmoothAt h1 hφ).congr_of_eventuallyEq
      (.of_forall fun x => (clifford_single_zero (φ x)).symm)
  have h3 := ((h.trivial (V := ℝ)).forms.isSmoothAt_comp_iff hj).2
    (S.isParallelPairing_spinorVector.isSmoothAt (S.isParallel_plus.isSmoothAt hφ) h2)
  have h4 := (isSmoothAt_forms_cylinder he hu h0 _ q).1 h3
  have h5 : ContDiff ℝ ∞ fun (a : PiLp 2 fun _ : Fin 4 => ℝ) (k : Fin 3) => -a k.succ := by
    fun_prop
  exact ⟨h5.contDiffAt.comp_contMDiffAt h4, mul_eq_and_dotProduct hφ1 rfl⟩

omit [T2Space Y] [CompactSpace Y] in
/-- Unit vectors are the directions of a vector field. -/
private theorem exists_direction_eq {n : Y → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (h1 : ∀ y, n y ⬝ᵥ n y = 1) : ∃ v : (y : Y) → TangentSpace (𝓡 3) y,
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) ∧ (∀ y, v y ≠ 0) ∧
          ∀ y, direction he v y = n y := by
  have h2 (y : Y) := SeibergWitten.direction_sum_smul he (n := n) (x := y) (by
    rw [← h1 y, dotProduct]
    exact Finset.sum_congr rfl fun k _ => sq _)
  refine ⟨fun y => ∑ k, n y k • e k y, ContMDiff.sum_section fun k _ =>
    (contMDiff_pi_space.1 hn k).smul_section (contMDiffOn_univ.1 (he.contMDiffOn k)),
      fun y h => ?_, h2⟩
  have h3 := h2 y
  have h4 := h1 y
  rw [← h3, direction] at h4
  simp [h] at h4

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- Near a slice a field of unit vectors is conjugate to its values on the slice. -/
private theorem exists_conjugating {c : ℝ} {s : Set ℝ} (hs : IsOpen s) (hc : c ∈ s)
    {n : ℝ × Y → Fin 3 → ℝ}
    (hn : ∀ q ∈ s ×ˢ univ, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ n q)
    (h1 : ∀ q ∈ s ×ˢ univ, n q ⬝ᵥ n q = 1) :
    ∃ (t : Set ℝ) (g : ℝ × Y → ℍ[ℝ]), IsOpen t ∧ c ∈ t ∧ ∀ q ∈ t ×ˢ univ, q ∈ s ×ˢ univ ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g q ∧ Quaternion.normSq (g q) = 1 ∧
        imQ (n (c, q.2)) = star (g q) * imQ (n q) * g q := by
  have hsc (y : Y) : (c, y) ∈ s ×ˢ univ := ⟨hc, mem_univ y⟩
  have hnc (q : ℝ × Y) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun q => n (c, q.2)) q :=
    (hn _ (hsc q.2)).comp q (contMDiff_const.prodMk contMDiff_snd q)
  have hd : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => 1 + p.1 ⬝ᵥ p.2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  obtain ⟨t, w, ht, -, hct, hw, htw⟩ := generalized_tube_lemma (isCompact_singleton (x := c))
    (isCompact_univ (X := Y)) (ContinuousOn.isOpen_inter_preimage
      (f := fun q => 1 + n q ⬝ᵥ n (c, q.2)) (s := s ×ˢ univ) (fun q hq =>
        (hd.continuousAt.comp ((hn q hq).continuousAt.prodMk
          (hnc q).continuousAt)).continuousWithinAt) (hs.prod isOpen_univ)
            (isOpen_Ioi (a := 0))) (by
      rintro ⟨_, y⟩ ⟨rfl, -⟩
      refine ⟨hsc y, ?_⟩
      show 0 < 1 + n (_, y) ⬝ᵥ n (_, y)
      rw [h1 _ (hsc y)]
      norm_num)
  have hts {q : ℝ × Y} (hq : q ∈ t ×ˢ univ) : q ∈ s ×ˢ univ ∧ 0 < 1 + n q ⬝ᵥ n (c, q.2) :=
    htw ⟨hq.1, hw (mem_univ _)⟩
  obtain ⟨g, hg, hgn⟩ := SeibergWitten.exists_conjugating_of_chain (W := t ×ˢ univ) (m := 1)
    (G := fun i q => if i = 0 then n q else n (c, q.2)) (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (fun i _ => by
      by_cases hi : i = 0
      · simp only [hi, if_true]
        exact ⟨fun q hq => (hn q (hts hq).1).contMDiffWithinAt, fun q hq => h1 q (hts hq).1⟩
      · simp only [hi, if_false]
        exact ⟨fun q _ => (hnc q).contMDiffWithinAt, fun q _ => h1 _ (hsc q.2)⟩)
    (fun i hi q hq => by simpa [Nat.lt_one_iff.1 hi] using (hts hq).2) 1 le_rfl
  simp only [one_ne_zero, if_false, if_true] at hgn
  exact ⟨t, g, ht, hct rfl, fun q hq =>
    ⟨(hts hq).1, hg.contMDiffAt ((ht.prod isOpen_univ).mem_nhds hq), hgn q hq⟩⟩

/-- On a product the structure comes from a vector field. -/
theorem exists_isIso_cylinderSpinors {j : OpenPartialHomeomorph (ℝ × Y) M} {O : Set ℝ}
    (hO : O.OrdConnected) (hj : j.source = O ×ˢ univ)
    (h : (sliceCover he hu h0).toMetricFrame.cylinder.IsIdentification T j) (S : SpincBundle T) :
    ∃ (v : (y : Y) → TangentSpace (𝓡 3) y)
      (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) (hv0 : ∀ y, v y ≠ 0) (g : ℝ × Y → ℂ),
      (cylinderSpinors he hv hv0).IsIso S j g := by
  rcases j.source.eq_empty_or_nonempty with h1 | ⟨⟨c, y₀⟩, hc⟩
  · exact ⟨u, hu, h0, 0, h, by simp [h1], by simp [h1]⟩
  have hc (y : Y) : (c, y) ∈ j.source := hj ▸ ⟨(hj ▸ hc : (c, y₀) ∈ O ×ˢ univ).1, mem_univ y⟩
  obtain ⟨φ, s, hs, hcs, hφ⟩ := S.plus.exists_isSmoothAt_norm_eq_one (by
    rw [finrank_euclideanSpace_fin, Quaternion.finrank_eq_four]; norm_num) h.contMDiffOn
      h.contMDiffOn_symm hc
  obtain ⟨n, hn⟩ := exists_field he hu h0 h hφ
  obtain ⟨t, g, ht, hct, hg⟩ := exists_conjugating hs hcs (fun q hq => (hn q hq).1)
    fun q hq => (hn q hq).2.2
  obtain ⟨v, hv, hv0, hvn⟩ := exists_direction_eq he (n := fun y => n (c, y)) (fun y =>
    (hn _ ⟨hcs, mem_univ y⟩).1.comp y (contMDiff_const.prodMk contMDiff_id y))
      fun y => (hn _ ⟨hcs, mem_univ y⟩).2.2
  obtain ⟨r, hr1, hr, hrs⟩ := exists_spinor he hv hv0
  have h1 := ((h.trivial (V := ℝ)).restrOpen (ht.preimage continuous_fst)).toIsIdentification
  obtain ⟨f, hf⟩ := exists_isIso_of_mul_eq (S' := cylinderSpinors he hv hv0) (S := S)
    (φ := fun q => g q * r q.2) (ψ := φ) (n := fun q => imQ (n q)) ⟨h1.1, h1.2, h1.3⟩
    (fun _ _ => imQ_re _) (fun q hq => by
      obtain ⟨-, hg, hg1, hgn⟩ := hg q ⟨hq.2, mem_univ _⟩
      exact ⟨(hrs _ _).2 hg, norm_mul_and_mul_eq hg1 (hr1 _) (hr _) (hvn q.2 ▸ hgn)⟩)
    fun q hq => by
      have hq := (hg q ⟨hq.2, mem_univ _⟩).1
      exact ⟨(hφ q hq).2.1, (hφ q hq).2.2, (hn q hq).2.1⟩
  obtain ⟨f, hf⟩ := SpincBundle.exists_isIso_cylinder
    (T := (sliceCover he hv hv0).toMetricFrame) ⟨h.1, h.2, h.3⟩ hO hj ht
      ⟨c, hct, (hj ▸ hc y₀ : (c, y₀) ∈ O ×ˢ univ).1⟩ hf
  exact ⟨v, hv, hv0, f, hf⟩

end Product

variable {v : (y : Y) → TangentSpace (𝓡 3) y}
  (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) (hv0 : ∀ y, v y ≠ 0)

/-- The structures of two vector fields agree if and only if the fields are homologous. -/
theorem exists_isIso_cylinderSpinors_iff {O : Set ℝ} (hO : IsOpen O) (hne : O.Nonempty) :
    (∃ g, (cylinderSpinors he hv hv0).IsIso (cylinderSpinors he hu h0)
      (.ofSet (O ×ˢ univ) (hO.prod isOpen_univ)) g) ↔
      SmoothEulerStructure.Homologous (𝓡 3) u v := by
  obtain ⟨r, hr1, hr, hrs⟩ := exists_spinor he hu h0
  obtain ⟨s, hs1, hs, hss⟩ := exists_spinor he hv hv0
  refine ⟨fun ⟨g, hg⟩ => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := hne
    obtain ⟨k, hk⟩ : ∃ k : ℝ × Y → ℍ[ℝ], ∀ q, k q * s q.2 = phase (g q) (r q.2) :=
      ⟨fun q => phase (g q) (r q.2) * star (s q.2), fun q => by
        rw [mul_assoc, star_mul_self_eq_one (hs1 _), mul_one]⟩
    have hk1 (y : Y) : ‖k (c, y)‖ = 1 := by
      have h1 := congrArg norm (hk (c, y))
      rwa [norm_mul, hs1, norm_phase, hr1, hg.norm_eq_one _ ⟨hc, mem_univ y⟩, mul_one, mul_one]
        at h1
    have h1 (y : Y) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ k (c, y) :=
      (hss k _).1 (((hg.isSmoothAt_iff (fun q => 1 * r q.2) (c, y) ⟨hc, mem_univ y⟩).2
        ((hrs 1 _).2 contMDiffAt_const)).congr_of_eventuallyEq (.of_forall fun q =>
          (hk q).trans (congrArg _ (one_mul _).symm)))
    refine SeibergWitten.homologous_of_conjugation he hv hv0 hu h0 (g := fun y => star (k (c, y)))
      (continuous_iff_continuousAt.2 fun y => continuous_star.continuousAt.comp
        ((h1 y).continuousAt.comp (by fun_prop))) (fun y => ?_) fun y => ?_
    · rw [Quaternion.normSq_eq_norm_mul_self, norm_star, hk1, one_mul]
    · have h2 : imQ (direction he u y) * k (c, y) = k (c, y) * imQ (direction he v y) := by
        refine mul_right_cancel₀ (norm_ne_zero_iff.1 (hs1 y ▸ one_ne_zero)) ?_
        rw [mul_assoc, hk, phase_apply, ← mul_assoc, ← neg_eq_iff_eq_neg.2 (hr y), neg_mul,
          ← phase_apply, ← phase_apply, phase_comm, ← hk, phase_apply, mul_assoc, hs, mul_neg,
          neg_neg, mul_assoc]
      rw [star_star, ← h2, mul_assoc, Quaternion.self_mul_star, ← Quaternion.star_mul_self,
        star_mul_self_eq_one (hk1 y), mul_one]
  · obtain ⟨g, hg, hg1, hgn⟩ := SeibergWitten.exists_conjugating_of_homologous he hu h0 hv hv0 h
    have h1 := ((cylinderSpinors he hu h0).plus.isIdentification_ofSet
      (hO.prod isOpen_univ)).toIsIdentification
    refine exists_isIso_of_mul_eq (n := fun q => imQ (direction he u q.2))
      (φ := fun q => g q.2 * s q.2) (ψ := fun q => 1 * r q.2) ⟨h1.1, h1.2, h1.3⟩
      (fun _ _ => imQ_re _) (fun q _ => ⟨(hss _ _).2 ((hg _).comp q contMDiffAt_snd),
        norm_mul_and_mul_eq (hg1 _) (hs1 _) (hs _) (hgn _)⟩)
      fun q _ => ⟨(hrs 1 _).2 contMDiffAt_const, by simp [hr1], by simp [hr]⟩

end FurtherProofs.MonopoleKnot
