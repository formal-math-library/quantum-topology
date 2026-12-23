/-
Representations of the groups of the surgeries of slope zero, from the count of solutions.
-/
import Canon.DehnSurgery.PropertyP.Proofs.Pillowcase
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Proofs.AngleCover
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Proofs.NotVisible
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Closure
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Surgery

/-!
# Surgeries of slope zero

If a number counts solutions and odd fibres are visible for it, the group of every surgery of slope
`0` on a non-trivial knot has a representation in `SU(2)` whose image is not commutative.  Otherwise
every representation of the group of the knot which is trivial on the longitude is abelian, and so
are the flat connections on the covering of the closed manifold of the knot for the labels `1` and
`waistDual`; then the fibre of the angle is not visible.

## Main results

* `FurtherProofs.PropertyP.parallelClass_mem_commutator`
* `FurtherProofs.PropertyP.CountsSolutions.exists_su2_nonabelian_zero`
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Gauge
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Counting} {c : TwistedSpace → ℝ} {α : ℝ}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A representation of the group of a knot which is trivial on the longitude and not abelian gives
one of the group of the surgery of slope zero. -/
theorem exists_su2_nonabelian_of_parallelClass {q : ℤ} (hM : DehnSurgery.IsKnotFilling T 0 q M)
    {ρ : FundamentalGroup K.complement (T.basePoint 0) →* unitary ℍ[ℝ]}
    (hρ : ρ (T.parallelClass 0) = 1) {a b : FundamentalGroup K.complement (T.basePoint 0)}
    (hab : ¬ Commute (ρ a) (ρ b)) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  refine (LowDimensionalTopology.exists_nonabelian_hom_filling_iff hM (T.torusLoop 0 1 0) (T.torusLoop 0 0 1)
    (T.coe_torusLoop_one_zero 0) (T.coe_torusLoop_zero_one 0) _ x).2
    ⟨unitaryMatrix.comp ρ, ?_, a, b, fun h => hab (unitaryMatrix_injective ?_)⟩
  · show unitaryMatrix (ρ (T.meridianClass 0)) ^ (0 : ℤ) * unitaryMatrix (ρ (T.parallelClass 0)) ^ q
      = 1
    rw [hρ, map_one, zpow_zero, one_zpow, one_mul]
  · simpa using h

/-- The longitude of a zero-framed tube is a product of commutators. -/
theorem parallelClass_mem_commutator (hT : T.IsZeroFramed) :
    T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)) := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  exact (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
    (T.coe_torusLoop_zero_one 0)).1 hT

/-- **The slope zero.** -/
theorem CountsSolutions.exists_su2_nonabelian_zero (hn : CountsSolutions n c) (hi : IsInvariant n)
    (hα : 0 < α)
    (hV : IsVisibility fun N _ _ a b E => ∀ u ∈ ({1, a} : Set (N → ℂ)), IsVisible n α N u b E)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) {q : ℤ} (hM : DehnSurgery.IsKnotFilling T 0 q M)
    (x : M) : ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  obtain ⟨k, F, τ, E, φ, L, T', g, hX, hT', hg, hF, hpos, hM'⟩ :=
    exists_isSurfaceExterior_isKnotFilling hK hM
  obtain ⟨o, -⟩ := exists_orientation T' (Manifold.sphereOrientation 3)
  have hlam := parallelClass_mem_commutator hM'.1
  by_contra H
  have Hab : ∀ ρ : FundamentalGroup L.complement (T'.basePoint 0) →* unitary ℍ[ℝ],
      ρ (T'.parallelClass 0) = 1 → ∀ a b, Commute (ρ a) (ρ b) := fun ρ hρ a b =>
    by_contra fun hab => H (exists_su2_nonabelian_of_parallelClass hM' hρ hab x)
  have := connectedSpace_closed T' hX hT'
  obtain ⟨r, hr⟩ := hV.isInductive.closedAngle T' o hX hT' hg hF hpos
  obtain ⟨_, r', _, _, -, -, -, hO, -, -⟩ := exists_isContext_closed T' hX hT' hg hF hpos
  let R : RootData (Fin 2) (Closed T') :=
    { toFun := ![1, waistDual T']
      continuous_toFun := Fin.forall_fin_two.2
        ⟨continuous_const, (contMDiff_waistDual T').continuous⟩
      ne_zero := Fin.forall_fin_two.2 ⟨fun p => one_ne_zero, fun p => norm_ne_zero_iff.1
          ((norm_waistDual T' p).trans_ne one_ne_zero)⟩ }
  borelize R.Cover
  obtain ⟨e⟩ := SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨o', f, hf⟩ := exists_orientedFrame (R.isLocalFrameOn_liftFrame e.isFrame)
  have ht : IsTwist f.toFun pairTwist := hf ▸ R.isTwist e.toFun
  obtain ⟨v, hv⟩ := exists_isNormalField_closedAngle T' o e.isFrame hX hT' hO
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : R.Cover, R.root 0 x₀ = 1 := by
    obtain ⟨p⟩ := hO.isConnected.nonempty.to_type
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (R.toFun 1 p) two_pos
    exact ⟨⟨(p, ![1, z]), Fin.forall_fin_two.2 ⟨one_pow 2, hz⟩⟩, rfl⟩
  have hψ := contMDiff_closedAngle T' hX hT'
  have hψ1 := norm_closedAngle T' hX hT'
  have hψT := closedAngle_inr T' hX hT'
  refine hn.not_isVisible_one hi (mul_pos hα (Int.cast_pos.2 (hO.complexity_pos o))) e.isFrame hv
    (R := R) rfl (u := narrowDual T' r) ⟨contMDiff_narrowDual T' r, norm_narrowDual T' r⟩ hf hx₀
    (isClopen_root_eq_one rfl) (isPreconnected_angleCover rfl rfl hψ hψ1 hψT r hx₀)
    (fun B hB hB0 => ?_) (fun A hA hA0 => exists_isAbelianOn_cover rfl rfl ht hψ hψ1 hψT hlam Hab hA
      hA0 r _ x₀) (hr 1 (.inl rfl))
  obtain ⟨k, hk⟩ := exists_chernSimons_eq_cover (a := R) rfl rfl ht hψ hψ1 hψT hlam Hab hB hB0
  exact ⟨k, by simpa using hk⟩

end FurtherProofs.PropertyP

end
