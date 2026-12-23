/-
The sum along a circle of latitude in the four-manifold of a surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.OnCircuit
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.LevelDiscs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LatitudeLevel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.Slices

/-!
# The circles of latitude in the four-manifold of a surgery triangle

The closed four-manifold of a surgery triangle, cut along one of its three levels, is joined from a
cylinder and the projective plane along a thin circle of latitude.  The lines of the plane which do
not meet the circle have reflections, and there are discs which run from the vertices to the ends.

## Main result

* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.exists_latitudeData`: the theorem.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Ends are determined by the maps and the time. -/
theorem QuaternionBundle.Ends.eq_of_map_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W W' : F.Ends N ε} (h : ∀ k, (W.endAt k).map = (W'.endAt k).map) (ht : W.time = W'.time) :
    W = W' := by
  obtain ⟨e, h1, t, h2⟩ := W
  obtain ⟨e', h1', t', h2'⟩ := W'
  obtain rfl : t = t' := ht
  obtain rfl : e = e' := funext fun k => by
    have h3 : (e k).map = (e' k).map := h k
    generalize e k = a at h3
    generalize e' k = a' at h3
    obtain ⟨m, h4, h5⟩ := a
    obtain ⟨m', h4', h5'⟩ := a'
    obtain rfl : m = m' := h3
    rfl
  rfl

namespace IsTriangle.IsBundle

open Circuit Join

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T₀ : MetricFrame (𝓡 4) (Circuit hτ) 4} {F₀ : QuaternionBundle T₀} (hF : h.IsBundle F₀)
  {b : Fin 3 → ℝ} (hb : h.IsTwisted b) [MeasurableSpace ProjectivePlane]
  [BorelSpace ProjectivePlane]
include hF hb

/-- **The sum along a circle of latitude** with its discs and reflections.  The terms vanish on a
neighbourhood `K` of the points which are moved. -/
theorem exists_latitudeData {k : Fin 3} {X₀ : Bordism (fun _ : Unit => N k) fun _ : Unit => N k}
    {a : OpenPartialHomeomorph X₀.Space (Circuit hτ)}
    (hX : X₀.IsEmbedded F₀ (between hτ k (k + 3)) (fun _ => earlyEnd (neck hτ (h.isFilling k)))
      (fun _ => lateEnd (neck hτ (h.isFilling k))) a) :
    ∃ (X : Bordism (fun _ : Unit => N k) fun _ : Unit => N k)
      (j : OpenPartialHomeomorph X₀.Space X.Space) (U : X₀.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (m : X.Model)
      (W : m.bundle.Cobordism (fun _ : Fin 1 => (N k).datum) fun _ : Fin 1 => (N k).datum)
      (D : LatitudeSum W), X₀.IsIsomorphism X j U ∧
        m.ends = QuaternionBundle.Ends.ofCobordism W ∧ D.IsThin ∧
        (∀ B, (N k).datum.term.IsCritical B →
          (N k).datum.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B) ∧
        ∀ i ≠ 2, D.HasDiscs i ∧ ∀ᶠ β : ℝ in atTop, ∃ (r : Equiv.Perm X.Space)
          (R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (C K : Set X.Space) (hC : IsCompact C)
          (hs : m.bundle.IsSymmetry (fun _ : ℝ => r) (fun _ => R) C),
            Circuit.IsReflection hτ (a ∘ j.symm) (k + 2 - i) β r ∧
            (hs.isEquivalence 0 hC).HasSign (-1) ∧ D.IsReflection i r ∧ IsCompact K ∧
              C ⊆ interior K ∧ ∀ r₀, (D.family r₀).IsOff K := by
  obtain ⟨X, j, U, m, W, c, hj, ht, hi, ho, hD⟩ :=
    hF.exists_latitudeSum (hb.pos k) (hb.dependsOn k) hX
  obtain ⟨D, hDτ, hDb, hthin, hLS, hoff⟩ := hD
  -- the embedding of `X`
  set a' := j.symm.trans a with ha'
  have has : a'.source = univ := by
    rw [ha', OpenPartialHomeomorph.trans_source, j.symm_source, hj.target_eq, hX.source_eq]
    simp
  have hat : a'.target = between hτ k (k + 3) := by
    rw [ha', OpenPartialHomeomorph.trans_target, j.symm_target, hj.source_eq, hX.target_eq]
    simp
  have ha : m.frame.IsPositive T₀ a' := by
    have h1 := m.agreesAlong.symm.isPositive.trans
      (hj.isPositive.symm.trans hX.agreesAlong.isPositive)
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1
  have hc := MetricBundle.IsCovered.trans m.agreesAlong.symm.isCovered (MetricBundle.IsCovered.trans
    (hj.isCovered.symm hj.isPositive.contMDiffOn_symm) hX.agreesAlong.isCovered
      hj.isPositive.contMDiffOn_symm) contMDiffOn_id
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at hc
  replace hLS : IsLevelSum hτ (ψ k) k c a' D.sum := hLS
  have hinj : Function.Injective a' := fun x y =>
    a'.injOn (has.ge (mem_univ x)) (has.ge (mem_univ y))
  refine ⟨X, j, U, m, W, D, hj, QuaternionBundle.Ends.eq_of_map_eq (fun e => ?_) ht.symm, hthin,
    fun B hB => ?_, fun i hi => ⟨?_, ?_⟩⟩
  · rcases e with e | e
    exacts [hi.symm, ho.symm]
  · have hs := D.sum.size_pos.trans (D.sum.strictMono_size (by decide : (0 : Fin 3) < 2))
    rw [hDτ]
    exact (hb.hasTwist k hB).anti (hDτ ▸ D.sum.isTube) hs hDb.le hB.1 fun p hp =>
      hB.curvature_eq_zero (hb.toFun_eq_zero k hB.1 hp.le)
  · exact D.hasDiscs (hDτ ▸ h.isFilling k) (a := a') hLS has
      (by rw [hat, between, image_clock_Ioo_add_three]; rfl) ha.contMDiffOn ha.contMDiffOn_symm hi
  have hline (q : planePart) (hq : share (k + 2 - i) (q : ProjectivePlane) = 0) :
      plane hτ q ∈ a'.target := by
    have h1 : ∀ k i : Fin 3, ((k : ℕ) + 2 - (i : ℕ) : ℤ) =
        ((k + 2 - i : Fin 3) : ℕ) + ((k : ℕ) + 2 - (i : ℕ)) / 3 * 3 := by decide
    have h2 : (i : ℕ) ≤ 1 := by omega
    have h3 : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h2
    rw [hat]
    exact plane_mem_between hτ hq (u := (k : ℕ) + 2 - (i : ℕ))
      (clock_eq_clock_iff.2 ⟨_, by exact_mod_cast h1 k i⟩) (by linarith)
        (by linarith [(i : ℕ).cast_nonneg (α := ℝ)])
  have h1 := (hF.eventually_exists_isReflection (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    isOriented_latitudeFrame hline has).mono fun β h =>
      h ha (fun x p q => (U (j.symm x)).injective (by simp [hj.map_mul])) hc
  have h2 : Tendsto (fun β : ℝ => β / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have h3' := Circuit.IsLevelSum.eventually_isReflection (D := D) hLS hinj hi
  have h4' := Circuit.IsLevelSum.eventually_exists_eq (D := D) hLS hinj hi
  filter_upwards [h1, h2.eventually h1, h3', h2.eventually h4'] with β ⟨r, R, hC, hs, h3, h4⟩
    ⟨_, _, hK, _⟩ h5 ⟨C, _, h6, h7⟩
  refine ⟨r, R, _, _, hC, hs, h3, h4, h5 r h3, hK, ?_, fun r₀ => ?_⟩
  · have h8 : IsOpen (plane hτ '' {q | β / 2 * share (k + 2 - i) (q : ProjectivePlane) < 1 / 5}) :=
      (isLocalDiffeomorph_plane hτ).isLocalHomeomorph.isOpenMap _ (isOpen_lt (continuous_const.mul
        ((continuous_share _).comp continuous_subtype_val)) continuous_const)
    have h9 : Continuous a' := continuousOn_univ.1 (has ▸ a'.continuousOn)
    refine Subset.trans (preimage_mono (image_mono fun q hq => ?_))
      (interior_maximal (preimage_mono (image_mono fun q hq => ?_)) (h8.preimage h9))
    · have hq : β * share (k + 2 - i) (q : ProjectivePlane) ≤ 1 / 5 := hq
      show β / 2 * share (k + 2 - i) (q : ProjectivePlane) < 1 / 5
      linarith
    · exact (show β / 2 * share (k + 2 - i) (q : ProjectivePlane) < 1 / 5 from hq).le
  · rw [h7]
    refine hoff r₀ C fun p hp => ?_
    rintro ⟨v, hv, rfl⟩
    have hv : ‖v.2‖ ≤ D.width := hv
    exact disjoint_left.1 h6 hp ⟨v, show ‖v.2‖ ≤ 4 * D.width by linarith [norm_nonneg v.2], rfl⟩

end IsTriangle.IsBundle

end FurtherProofs.InstantonKnot
