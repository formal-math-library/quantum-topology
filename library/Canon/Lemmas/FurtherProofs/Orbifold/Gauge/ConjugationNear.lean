/-
Isomorphisms of bundles over orbifolds near points where the isotropy acts on the fibres.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DownLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPair

/-!
# Isomorphisms near points with twisted fibres

Two bundles of quaternion algebras over three-dimensional orbifolds are isomorphic near points where
the isotropy acts on their fibres.  Let the constant quaternions be smooth sections of the bundles
at the regular points.  Then there is an isomorphism which is there the conjugation by a continuous
function.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConjugation_near`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X X'} {x : X}
  {e : OpenPartialHomeomorph (Cover I X) (Cover I' X')} {S : Set (Cover I X)}
  {W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {V : Set X} {p : X' → ℍ[ℝ]} {g : Cover I X → ℍ[ℝ]}

/-- An isomorphism over the lift `e` of `j` near the chosen point is one over the orbifold. -/
private theorem exists_isConjugation_of_isCovered (he : OrbifoldSpace.IsLift j x e) (hS : IsOpen S)
    (hxS : lift x ∈ S) (hW : F.cover.IsCovered F'.cover (e.restrOpen S hS) W)
    (hWmul : ∀ y p q, W y (p * q) = W y p * W y q) (hSe : S ⊆ e.source) (hp : ∀ y, ‖p y‖ = 1)
    (hSV : ∀ y ∈ S, proj y ∈ V ↔ y ∈ regular)
    (hg : ∀ y ∈ S, y ∈ regular → ContinuousAt g y ∧ ‖g y‖ = 1 ∧
      (∀ z ∈ S, proj z = proj y → W z = W y ∧ g z = g y) ∧
        ∀ q, W y q = p (j (proj y)) * g y * q * (p (j (proj y)) * g y)⁻¹) :
    ∃ (A : Set X) (hA : IsOpen A) (f : X → ℍ[ℝ]), x ∈ A ∧
      F.IsConjugation F' (j.restrOpen A hA) V f ∧
      ContinuousOn (fun y => (p (j y))⁻¹ * f y) (A ∩ V) := by
  classical
  obtain ⟨U, hU, hUW, hUS⟩ := MetricBundle.exists_isCovered_of_isLift he hS hxS hSe hW
    fun y hy hyr z hz hzy => ((hg y hy hyr).2.2.1 z hz hzy).1
  let f (a : X) : ℍ[ℝ] := if h : ∃ y ∈ S, y ∈ regular ∧ proj y = a then p (j a) * g h.choose else 1
  have hf {y} (hy : y ∈ S) (hyr : y ∈ regular) : f (proj y) = p (j (proj y)) * g y := by
    have h : ∃ z ∈ S, z ∈ regular ∧ proj z = proj y := ⟨y, hy, hyr, rfl⟩
    exact (dif_pos h).trans (congrArg _ ((hg y hy hyr).2.2.1 _ h.choose_spec.1 h.choose_spec.2.2).2)
  refine ⟨proj '' S, isOpenMap_proj S hS, f, ⟨_, hxS, proj_lift x⟩, ⟨fun a => ?_, U, hU,
    fun a b c => ?_, fun a ha q => ?_⟩, fun a ha => ?_⟩
  · by_cases h : ∃ y ∈ S, y ∈ regular ∧ proj y = a
    · obtain ⟨y, hy, hyr, rfl⟩ := h
      rw [hf hy hyr, norm_mul, hp, (hg y hy hyr).2.1, one_mul]
    · rw [show f a = 1 from dif_neg h, norm_one]
  · obtain ⟨y, hy⟩ := hUW a
    rw [hy, hWmul]
  · obtain ⟨⟨-, y, hy, rfl⟩, ha⟩ := ha
    have hyr := (hSV y hy).1 ha
    rw [hUS y hy hyr, (hg y hy hyr).2.2.2, hf hy hyr]
  · obtain ⟨⟨y, hy, rfl⟩, ha⟩ := ha
    have hyr := (hSV y hy).1 ha
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← map_proj_nhds, tendsto_map'_iff]
    have h1 : (fun a => (p (j a))⁻¹ * f a) ∘ proj =ᶠ[𝓝 y] g := by
      filter_upwards [hS.mem_nhds hy, isOpen_regular.mem_nhds hyr] with z hz hzr
      rw [Function.comp_apply, hf hz hzr, inv_mul_cancel_left₀ (norm_ne_zero_iff.1 (by simp [hp]))]
    exact ((hg y hy hyr).1.tendsto.congr' h1.symm).trans (congrArg 𝓝 h1.self_of_nhds.symm).le

/-- **Isomorphisms near a singular point.**  Two bundles on which the isotropy acts are isomorphic
near the point.  If constants are smooth sections of the first one at the regular points, and their
conjugates by `p` of the second one, then there the isomorphism is the conjugation by `p` and by
continuous unit quaternions. -/
theorem QuaternionBundle.exists_isConjugation_near [I.Boundaryless] [I'.Boundaryless]
    {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3} (h : IsLocallyDouble I X) (hX : IsSharp I X)
    (F : QuaternionBundle T) (F' : QuaternionBundle T')
    (hj : ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hV : ∀ᶠ y in 𝓝 (lift x : Cover I X), proj y ∈ V ↔ y ∈ regular)
    (hF : ∀ᶠ y in 𝓝 x, y ∈ V → ∀ q, F.IsSmoothAt (fun _ => q) y) (hp : ∀ y, ‖p y‖ = 1)
    (hF' : ∀ᶠ y in 𝓝 x, y ∈ V → ∀ q, F'.IsSmoothAt (fun z => p z * q * (p z)⁻¹) (j y))
    (h1 : F.IsTwistedAt x) (h2 : F'.IsTwistedAt (j x)) :
    ∃ (A : Set X) (hA : IsOpen A) (g : X → ℍ[ℝ]), x ∈ A ∧
      F.IsConjugation F' (j.restrOpen A hA) V g ∧
      ContinuousOn (fun y => (p (j y))⁻¹ * g y) (A ∩ V) := by
  obtain ⟨e, he⟩ := hj
  obtain ⟨m, P, C, hP⟩ := exists_isTwistedFrame h1
  obtain ⟨m', P', C', hP'⟩ := exists_isTwistedFrame h2
  have hd := h.isDoubleAt (lift x)
  choose K hK using fun y => exists_forall_eq_mul_mul_inv (hp y)
  have hp0 (y : X') : p y ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  let M (y : Cover I X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (K (proj (e y))).trans (P' (e y))
  have hproj : Tendsto proj (𝓝 (lift x : Cover I X)) (𝓝 x) := by
    simpa only [proj_lift] using continuous_proj.tendsto (lift x : Cover I X)
  have hes := e.open_source.eventually_mem he.lift_mem_source
  have hmx := tendsto_move hP.lift_mem_source hP.move_lift
  have hs : ∀ᶠ y in 𝓝 (lift x), y ∈ regular → ∀ q,
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => P w q) y ∧
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => M w q) y ∧ M (move m y) q = C' (M y q) := by
    filter_upwards [hV, hproj.eventually hF, hproj.eventually hF', hP.isSmoothAt_iff,
      he.tendsto_lift.eventually hP'.isSmoothAt_iff, he.tendsto_lift.eventually hP'.apply_move,
      hP.lift_move hd hP' he, hes, he.tendsto_lift.eventually
        ((move m').open_source.eventually_mem hP'.lift_mem_source)]
      with y hyV hyF hyF' h3 h3' h4' h5 hye hym' hyr q
    refine ⟨(h3 _).1 (MetricBundle.isSmoothAt_proj.1 (hyF (hyV.2 hyr) q)), ?_, ?_⟩
    · have h6 := hyF' (hyV.2 hyr) q
      rw [← he.proj_apply hye] at h6
      have h7 := ((h3' _).1 (MetricBundle.isSmoothAt_proj.1 h6)).comp y (he.contMDiffAt hye)
      exact h7.congr_of_eventuallyEq (.of_forall fun w => congrArg (P' (e w)) (hK _ q))
    · show P' (e (move m y)) (K (proj (e (move m y))) q) = C' (P' (e y) (K (proj (e y)) q))
      rw [h5 hyr, proj_move m' hym', h4' ((he.mem_regular_iff hye).2 hyr)]
  obtain ⟨c, g, hc, hg⟩ := hP.exists_conj hd hX (M := M) (fun y a b => by
    simp [M, hK, ← hP'.map_mul, mul_assoc, hp0]) hP'.map_mul_const hP'.exists_ne hs
  obtain ⟨L, hL⟩ := exists_forall_eq_mul_mul_inv hc
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [hc])
  let W (y : Cover I X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (P y).trans (L.trans (P' (e y)).symm)
  have hW : ∀ᶠ y in 𝓝 (lift x), y ∈ regular → ∀ q,
      W y q = p (j (proj y)) * g y * q * (p (j (proj y)) * g y)⁻¹ := by
    filter_upwards [hg, hes] with y hy hye hyr q
    refine (P' (e y)).injective ?_
    have h3 : P' (e y) (W y q) = c * P y q * c⁻¹ := by simp [W, hL]
    rw [h3, (hy hyr).2.2.2, ← he.proj_apply hye]
    simp [M, hK, mul_assoc]
  obtain ⟨D, hD, hDe⟩ := hP.exists_fibre hd
  obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.1 ((eventually_mem_set.2 hD).and
    (((move m).open_source.eventually_mem hP.lift_mem_source).and (hes.and (hV.and (hg.and (hW.and
      ((hmx.eventually hW).and (hP.isSmoothAt_iff.and
        (he.tendsto_lift.eventually hP'.isSmoothAt_iff)))))))))
  refine exists_isConjugation_of_isCovered he hSo hxS (W := W) (g := g)
    (InstantonKnot.MetricBundle.isCovered_of_forall fun f y hy hf => ?_) (fun y a b => ?_)
    (fun y hy => (hS y hy).2.2.1) hp (fun y hy => (hS y hy).2.2.2.1) fun y hy hyr => ?_
  · obtain ⟨-, -, -, -, -, -, -, h3, h4⟩ := hS y hy.2
    refine (h3 _).2 (((L.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).comp y
      (((h4 f).1 hf).comp y (he.contMDiffAt hy.1))).congr_of_eventuallyEq (.of_forall fun w => ?_))
    simp [W]
  · refine (P' (e y)).injective ?_
    simp [W, hL, hP.map_mul, hP'.map_mul, mul_assoc, hc0]
  · obtain ⟨hy', hm, -, -, h4, h5, h5', -, -⟩ := hS y hy
    refine ⟨(h4 hyr).1, (h4 hyr).2.1, fun z hz hzy => ?_, h5 hyr⟩
    obtain rfl | rfl := hDe y hy' hyr z (hS z hz).1 hzy
    · exact ⟨rfl, rfl⟩
    · refine ⟨LinearIsometryEquiv.ext fun q => ?_, (h4 hyr).2.2.1⟩
      rw [h5' ((move_mem_regular_iff m hm).2 hyr), h5 hyr, (h4 hyr).2.2.1, proj_move m hm]

end FurtherProofs.Orbifold
