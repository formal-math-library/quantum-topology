/-
The curvature of a joined connection between the sides of a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.InnerCharge

/-!
# Joined connections between the sides

On a sum along a circle let a connection be constant on the side of the cylinder and flat in the
tube on the other side.  Then it is flat between the sides, and on the side of the cylinder it has
no curvature in the direction of the time.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.curvature_eq_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem curvature_self {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i : Fin n) (x : M) : F.curvature A i i x = 0 := by
  have h := eq_neg_iff_add_eq_zero.1 (F.curvature_swap A i i x)
  rw [← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- A connection is flat for one metric if it is flat for another one. -/
private theorem curvature_eq_zero_of_stretch {T : MetricFrame I M 4} (F : QuaternionBundle T)
    (G : T.Stretch) {A : M → FormSpace} {x : M} (hA : F.forms.IsSmoothAt A x)
    (h : ∀ i j, (F.stretch G).curvature (G.components A) i j x = 0) (i j : Fin 4) :
    F.curvature A i j x = 0 := by
  have h1 : PropertyP.rotated (G.toFun x) (fun a b => F.curvature A a b x) = 0 :=
    funext fun i => funext fun j => (F.curvature_stretch G hA i j).symm.trans (h i j)
  have h2 := congrArg (PropertyP.rotated (G.toFun x)⁻¹) h1
  rw [PropertyP.rotated_rotated, Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit,
    PropertyP.rotated_one] at h2
  exact (congrFun₂ h2 i j).trans (by simp [PropertyP.rotated])

end Bundle

variable {N : SliceDatum (𝓡 3)} {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

private theorem curvature_pathForm_zero (hB : N.bundle.IsConnection B) (q : ℝ × N.Slice)
    (i : Fin 3) : N.bundle.cylinder.curvature (pathForm fun _ => B) 0 i.succ q = 0 := by
  rw [hB.path.curvature_pathForm_zero]
  simp [pathVelocity]

/-- **A constant path of connections which are flat at a point** is flat there. -/
theorem curvature_pathForm_eq_zero (hB : N.bundle.IsConnection B) {q : ℝ × N.Slice}
    (h : ∀ m : Fin 3, N.bundle.curvature B (m + 1) (m + 2) q.2 = 0) (i j : Fin 4) :
    N.bundle.cylinder.curvature (pathForm fun _ => B) i j q = 0 := by
  have h1 (i j : Fin 3) : N.bundle.curvature B i j q.2 = 0 := by
    have h2 : ∀ i j : Fin 3, i = j ∨ (∃ m, i = m + 1 ∧ j = m + 2) ∨ ∃ m, j = m + 1 ∧ i = m + 2 := by
      decide
    obtain rfl | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ := h2 i j
    · exact curvature_self N.bundle B i q.2
    · exact h m
    · rw [QuaternionBundle.curvature_swap, h, neg_zero]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact curvature_self N.bundle.cylinder _ 0 q
    | succ j => exact curvature_pathForm_zero hB q j
  | succ i =>
    induction j using Fin.cases with
    | zero => rw [QuaternionBundle.curvature_swap, curvature_pathForm_zero hB, neg_zero]
    | succ j =>
      exact (QuaternionBundle.curvature_cylinder_succ
        (hB.path.isConnection_pathForm.1.isDiffAt q) i j).trans (h1 i j)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [T2Space L] [CompactSpace L] [MeasurableSpace L]
  [BorelSpace L] {T' : MetricFrame I' L 4} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L}
  {ℓ c ρ r₀ r κ C : ℝ} {S : CircleSum N.Slice L M u ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A : M → FormSpace} {B' : L → FormSpace}
  {U : FlatTube T' ℓ c (-1) ρ}

/-- **The curvature of a joined connection** vanishes between the sides, and in the direction of the
time also on the side of the cylinder. -/
theorem CircleSum.IsSplit.curvature_eq_zero (h : S.IsSplit W G Q F' Q') (hu : U.map = u)
    (hℓ : 0 < ℓ) (hB' : U.IsRigid F' Q' B' r₀ κ C) (hr : S.radius 0 ≤ r) (hr' : r < S.radius 1)
    (hr₀ : S.radius 2 ≤ r₀) (hρ : r₀ < ρ) (hA : F.IsConnection A)
    (hAB' : ∀ p ∉ U.core r, G.components A (S.inner p) = B' p) (hB : N.term.IsCritical B)
    (hAB : N.bundle.cylinder.IsGaugeEquivalentOn S.outerPart (A ∘ S.outer)
      fun q => liftForm (B q.2)) :
    (∀ q ∈ S.outer.source, ∀ i : Fin 3, F.curvature A 0 i.succ (S.outer q) = 0) ∧
      ∀ x ∉ S.cylinderPart ∪ S.inner '' (U.core r₀)ᶜ, ∀ i j, F.curvature A i j x = 0 := by
  subst hu
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have h1ρ : S.radius 1 < ρ :=
    ((S.strictMono_radius (by decide : (1 : Fin 3) < 2)).trans_le hr₀).trans hρ
  have h01 : S.radius 0 < S.radius 1 := S.strictMono_radius (by decide)
  have hc : c ≠ 0 := U.scale_ne_zero hℓ (v := 0) ⟨by simp, by
    simpa using (S.radius_pos.trans h01).trans h1ρ⟩
  have hsource {s : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hs : {v | ‖v.2‖ ≤ S.radius 0} ⊆ s) :
      (U.map '' s)ᶜ ⊆ S.inner.source := by
    rw [S.source_inner, compl_subset_compl]
    exact image_mono hs
  -- the other side
  have hinner (p) (hp : p ∉ U.core r) (hp' : p ∈ U.core r₀) (i j) :
      F.curvature A i j (S.inner p) = 0 := by
    refine curvature_eq_zero_of_stretch F G (hA.1.isSmoothAt _) (fun i j => ?_) i j
    rw [← QuaternionBundle.curvature_comp (F := F.stretch G) (F' := F') h.isIdentification_inner
      (hsource (fun v hv => le_trans hv hr) hp) (((F.isConnection_components G).2 hA).1.isDiffAt _),
      ← hB'.curvature_eq_zero hp' i j]
    refine QuaternionBundle.curvature_congr ?_ i j
    filter_upwards [(U.isCompact_core hℓ neg_one_lt_zero
      (hr'.trans h1ρ)).isClosed.isOpen_compl.mem_nhds hp] with p hp using hAB' p hp
  -- the side of the cylinder
  have hO : IsOpen S.outerPart := by
    have hK : IsClosed (U.map '' {v | ‖v.2‖ < S.radius 1})ᶜ := by
      simpa only [mem_ball_zero_iff] using (U.isOpen_image_ball hc h1ρ.le).isClosed_compl
    have hKs := hsource fun v (hv : ‖v.2‖ ≤ S.radius 0) => show ‖v.2‖ < _ from hv.trans_lt h01
    convert S.outer.isOpen_inter_preimage ((hK.isCompact.image_of_continuousOn
      (S.inner.continuousOn.mono hKs)).isClosed.isOpen_compl) using 1
    ext q
    refine and_congr_right fun _ => ⟨?_, fun h p _ hpq => not_not.1 fun hp => h ⟨p, hp, hpq⟩⟩
    rintro h ⟨p, hp, hpq⟩
    exact hp (h p (hKs hp) hpq)
  obtain ⟨w, hw, hwA⟩ := hAB.symm
  have houter (q) (hq : q ∈ S.outer.source) (i j)
      (h0 : N.bundle.cylinder.curvature (pathForm fun _ => B) i j q = 0) :
      F.curvature A i j (S.outer q) = 0 := by
    by_cases hq' : q ∈ S.outerPart
    · have h2 : A ∘ S.outer =ᶠ[𝓝 q] N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) := by
        filter_upwards [hO.mem_nhds hq'] with q hq using (hwA q hq).symm
      rw [← QuaternionBundle.curvature_comp (F' := N.bundle.cylinder) h.isIdentification_outer hq
        (hA.1.isDiffAt _), QuaternionBundle.curvature_congr h2,
        QuaternionBundle.curvature_gaugeTransform (hB.1.path.isConnection_pathForm.1.isDiffAt _)
          (hw q hq').1 (norm_ne_zero_iff.1 ((hw q hq').2.trans_ne one_ne_zero)), h0, mul_zero,
        zero_mul]
    · obtain ⟨p, hpq, hp⟩ : ∃ p, S.inner p = S.outer q ∧ p ∉ U.map '' {v | ‖v.2‖ < S.radius 1} := by
        by_contra! hn
        exact hq' ⟨hq, fun p _ => hn p⟩
      rw [← hpq]
      refine hinner p (fun hr => hp (image_mono (fun v hv => lt_of_le_of_lt hv hr') hr))
        (U.core_mono hr₀ (not_not.1 fun hp => S.inner_notMem hp ?_)) i j
      exact hpq ▸ S.outer.map_source hq
  refine ⟨fun q hq i => houter q hq _ _ (curvature_pathForm_zero hB.1 q i), fun x hx i j => ?_⟩
  rcases S.exists_eq x with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
  · refine houter q ?_ i j (curvature_pathForm_eq_zero hB.1 (fun m => ?_) i j)
    · rw [S.source_outer]
      exact fun h => hq (interior_subset (S.isTube.tubeBox_subset_interior
        (S.strictMono_size (by decide)) h))
    · obtain ⟨-, p, hp, hpq⟩ : q ∈ tubeBox S.tube (S.size 2) :=
        not_not.1 fun hq => hx (.inl (mem_image_of_mem _ hq))
      have h4 := hB.2 m q.2
      rwa [← hpq, h.sliceTerm_eq_zero hB.1 hp, PiLp.zero_apply, add_zero, hpq] at h4
  · exact hinner p (fun h => hp (U.core_mono hr'.le h))
      (not_not.1 fun hp => hx (.inr (mem_image_of_mem _ hp))) i j

end FurtherProofs.InstantonKnot
