/-
The Ricci potentials of the moduli space of rank and genus two depend on the complex structure.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HandleTwist
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.FormulaGenusTwo
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.HitchinPotential.MappingClass
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.HitchinPotential.ReducibleLimit

/-!
# The Ricci potentials depend on the complex structure

The moduli space of flat `SU(2)`-connections in genus two has a complex structure for every point of
Teichmüller space, and each of them has a Ricci potential `F`, unique up to a constant.  For some
tangent vector `v` of Teichmüller space the derivative `v[F]` is not constant on the moduli space.

**The reason.**  Otherwise one function `F` would do for all complex structures, and it would not
change under mapping classes.  Take the representations that send the generators of the two handles
to the quaternions `i`, `1` and `exp (jx)`, `exp (jy)`.  Dehn twists along the second handle carry
`(x, y)` to `(x, y + x)` and to `(x + y, y)`.  So they carry `(x, 0)` to `(x, px)` and this to
`(x + 4px, px)`, which has the class of `(0, px)` if `(4p + 1)x = 2π`.  When `p` tends to infinity,
the classes of `(x, 0)` approach the reducible class of `(0, 0)`, where `F` tends to `-∞`, but those
of `(0, px)` approach the irreducible class of `(0, π/2)`.

## Main results

* `FurtherProofs.potential_sub_eq`: if all derivatives `v[F]` are constant, then the potentials of
  all complex structures agree up to constants.
* `FurtherProofs.exists_deriv_potential_ne`: **some derivative `v[F]` is not constant.**
-/

open FurtherTheory.Faithful Filter FlatConnection FurtherNotions.HitchinFormula
open FurtherNotions.HitchinOperator QuantumRep.SUn Real Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherProofs

variable {Q : QuantumModuli 2 2 0}
  {F : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → irreducibleModuli 2 2 0 → ℝ}
  {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}

/-- If all derivatives of the Ricci potentials along paths are constant on the moduli space, then
the potentials of all complex structures agree up to constants. -/
theorem potential_sub_eq (hF : Q.AreRicciPotentials F)
    (hd : ∀ c, IsSmoothMarkingCurve c → ∀ t : ℝ, ∃ x, ∀ m, deriv (fun τ => F (c τ) m) t = x)
    (hh : IsTeichmullerPoint h) {h' : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh' : IsTeichmullerPoint h') (m m' : irreducibleModuli 2 2 0) :
    F h m - F h m' = F h' m - F h' m' := by
  let := Q.charted
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  let z : ℝ → EuclideanSpace ℝ (Fin N) := fun τ => C.coord h + τ • (C.coord h' - C.coord h)
  have hz : ContDiff ℝ ∞ z := by fun_prop
  have hF' : ∀ m, Differentiable ℝ fun τ => F (C.lift (z τ)) m := fun m => by
    have h1 : ContDiff ℝ ∞ fun y => 2 * F (C.lift y) m := contMDiff_iff_contDiff.1
      ((contMDiff_two_mul_potential C hF).comp (contMDiff_id.prodMk (contMDiff_const (c := m))))
    simpa using ((h1.comp hz).differentiable (by simp)).const_mul (2 : ℝ)⁻¹
  have h1 := is_const_of_deriv_eq_zero ((hF' m).sub (hF' m')) (fun t => by
    obtain ⟨x, hx⟩ := hd (fun τ => C.lift (z τ)) ⟨fun _ => C.isTeichmullerPoint_lift _,
      fun x i j => (C.contDiff_lift x i j).comp hz⟩ t
    rw [deriv_sub (hF' m t) (hF' m' t), hx, hx, sub_self]) 0 1
  rw [potential_eq_lift C hF hh, potential_eq_lift C hF hh']
  simpa [z] using h1

/-- A Dehn twist along a curve of a handle multiplies one quaternion by the other. -/
theorem exists_quad_inv_smul_eq_update (i k : Fin 2) :
    ∃ α : SurfaceGroupExtension.centreAut 2, ∀ ρ : Tip.Rep, Tip.quad (α⁻¹ • ρ) =
      Function.update (Tip.quad ρ) (i, k) (Tip.quad ρ (i, k) * Tip.quad ρ (i, k + 1)) := by
  obtain ⟨α, hα, -⟩ := exists_handleTwist i k
  have h1 : ∀ (ρ : Tip.Rep) w, Tip.quat (extensionHom ρ (PresentedGroup.mk _
      (FreeGroup.map some w))) = quatHom ρ w := fun ρ => DFunLike.congr_fun
    (FreeGroup.ext_hom ((Tip.quat.comp ((extensionHom ρ).comp (PresentedGroup.mk _))).comp
      (FreeGroup.map some)) _ fun x => by
        simp only [MonoidHom.comp_apply, FreeGroup.map.of, quatHom_of]
        exact congrArg Tip.quat (PresentedGroup.toGroup.of ρ.2.1))
  refine ⟨α, fun ρ => funext fun x => ?_⟩
  rw [← quatHom_of, ← h1, extensionHom_inv_smul, hα, h1]
  by_cases hx : x = (i, k)
  · subst hx
    simp
  · simp [hx]

/-- The quadruples `i, 1, exp (jx), exp (jy)` of quaternions. -/
def handleQuad (z : ℝ × ℝ) : Tip.Quadruple := fun x =>
  ![![Tip.flat (0, 1, 0), Tip.flat (1, 0, 0)],
    ![Tip.flat (cos z.1, 0, sin z.1), Tip.flat (cos z.2, 0, sin z.2)]] x.1 x.2

theorem exists_quad_eq_handleQuad (z : ℝ × ℝ) : ∃ ρ : Tip.Rep, Tip.quad ρ = handleQuad z := by
  have hu : Tip.IsUnitary (handleQuad z) := fun ⟨i, j⟩ => by
    fin_cases i <;> fin_cases j <;> simp [handleQuad, Tip.norm_flat_eq_one_iff]
  have hc : ∀ i, handleQuad z (i, 0) * handleQuad z (i, 1) * star (handleQuad z (i, 0)) *
      star (handleQuad z (i, 1)) = 1 := fun i => by
    have h1 : Commute (handleQuad z (i, 0)) (handleQuad z (i, 1)) := by
      fin_cases i <;> simp [handleQuad, Tip.commute_flat_iff, mul_comm]
    rw [h1.eq, mul_assoc (handleQuad z (i, 1)), Tip.mul_star_of_norm (hu _), mul_one,
      Tip.mul_star_of_norm (hu _)]
  exact Tip.exists_quad_eq hu (by rw [Tip.relator, hc, hc, mul_one])

/-- The quadruple commutes if and only if its last two members are real. -/
theorem isCommuting_handleQuad_iff {z : ℝ × ℝ} :
    Tip.IsCommuting (handleQuad z) ↔ sin z.1 = 0 ∧ sin z.2 = 0 := by
  constructor
  · intro h
    have h1 := (Tip.commute_flat_iff _ _).1 (h (0, 0) (1, 0))
    have h2 := (Tip.commute_flat_iff _ _).1 (h (0, 0) (1, 1))
    simp only [one_mul, zero_mul] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [handleQuad, Tip.commute_flat_iff, h1, h2]

/-- The Dehn twists of the second handle add its angles. -/
theorem update_handleQuad (z : ℝ × ℝ) (k : Fin 2) :
    Function.update (handleQuad z) (1, k) (handleQuad z (1, k) * handleQuad z (1, k + 1)) =
      handleQuad (if k = 0 then (z.1 + z.2, z.2) else (z.1, z.2 + z.1)) := by
  have h1 : ∀ x y, Tip.flat (cos x, 0, sin x) * Tip.flat (cos y, 0, sin y) =
      Tip.flat (cos (x + y), 0, sin (x + y)) := fun x y => by
    rw [cos_add, sin_add]
    ext <;> simp
    ring
  funext ⟨i, j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [handleQuad, h1]

/-- **Dehn twists and limits.**  A function of the angles that does not change under the Dehn twists
of the handle, but for real quadruples, does not tend to `-∞` along the first axis. -/
theorem not_tendsto_atBot_of_forall_eq {e : ℝ × ℝ → ℝ}
    (hx : ∀ z : ℝ × ℝ, ¬ (sin z.1 = 0 ∧ sin z.2 = 0) → e (z.1 + z.2, z.2) = e z)
    (hy : ∀ z : ℝ × ℝ, ¬ (sin z.1 = 0 ∧ sin z.2 = 0) → e (z.1, z.2 + z.1) = e z)
    (h2 : ∀ y, e (2 * π, y) = e (0, y)) (hc : ContinuousAt (fun y => e (0, y)) (π / 2)) :
    ¬ Tendsto (fun x => e (x, 0)) (𝓝[>] 0) atBot := by
  intro h
  let x : ℕ → ℝ := fun p => 2 * π / (4 * p + 5)
  have hx0 : ∀ p, 0 < x p ∧ x p < π ∧ 0 < (p + 1 : ℕ) * x p ∧ (p + 1 : ℕ) * x p < π ∧
      x p + (4 : ℕ) * ((p + 1 : ℕ) * x p) = 2 * π := fun p => by
    have h1 : (0 : ℝ) < 4 * p + 5 := by positivity
    have h2 : x p * (4 * p + 5) = 2 * π := div_mul_cancel₀ _ h1.ne'
    have h3 : 0 < x p := by positivity
    push_cast
    refine ⟨h3, ?_, by positivity, ?_, by linarith⟩ <;> nlinarith [pi_pos, p.cast_nonneg (α := ℝ)]
  have hxy : ∀ p, e (x p, 0) = e (0, (p + 1 : ℕ) * x p) := fun p => by
    obtain ⟨h3, h4, h5, h6, h7⟩ := hx0 p
    have hs := (sin_pos_of_pos_of_lt_pi h3 h4).ne'
    have hs' := (sin_pos_of_pos_of_lt_pi h5 h6).ne'
    have h8 : ∀ j : ℕ, e (x p, j * x p) = e (x p, 0) := fun j => by
      induction j with
      | zero => simp
      | succ j hj =>
        rw [← hj, ← hy (x p, j * x p) fun h => hs h.1]
        push_cast
        ring_nf
    have h9 : ∀ j : ℕ, e (x p + j * ((p + 1 : ℕ) * x p), (p + 1 : ℕ) * x p) =
        e (x p, (p + 1 : ℕ) * x p) := fun j => by
      induction j with
      | zero => simp
      | succ j hj =>
        rw [← hj, ← hx (x p + j * ((p + 1 : ℕ) * x p), (p + 1 : ℕ) * x p) fun h => hs' h.2]
        push_cast
        ring_nf
    rw [← h8 (p + 1), ← h9 4, h7, h2]
  have h3 : Tendsto x atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop four_pos))
  have h4 : Tendsto (fun p : ℕ => (p + 1 : ℕ) * x p) atTop (𝓝 (π / 2)) := by
    have h5 : Tendsto (fun p => (2 * π - x p) / 4) atTop (𝓝 ((2 * π - 0) / 4)) :=
      (tendsto_const_nhds.sub h3).div_const 4
    rw [show (2 * π - 0) / 4 = π / 2 by ring] at h5
    refine h5.congr fun p => ?_
    have h6 := (hx0 p).2.2.2.2
    push_cast at h6 ⊢
    linarith
  refine not_tendsto_nhds_of_tendsto_atBot (h.comp (tendsto_nhdsWithin_iff.2
    ⟨h3, .of_forall fun p => (hx0 p).1⟩)) _ ((hc.tendsto.comp h4).congr fun p => ?_)
  exact (hxy p).symm

/-- **The Ricci potentials depend on the complex structure**: their derivative along some path is
not constant on the moduli space. -/
theorem exists_deriv_potential_ne (hF : Q.AreRicciPotentials F) :
    ∃ c, IsSmoothMarkingCurve c ∧ ∃ (t : ℝ) (m m' : irreducibleModuli 2 2 0),
      deriv (fun τ => F (c τ) m) t ≠ deriv (fun τ => F (c τ) m') t := by
  by_contra! hd
  obtain ⟨h, hh⟩ : ∃ h : SurfaceGroupExtension 2 →* SL(2, ℝ), IsTeichmullerPoint h :=
    ⟨_, (exists_isTeichmullerPoint Q.two_le_genus).choose_spec⟩
  choose R hR using exists_quad_eq_handleQuad
  let M : ℝ × ℝ → SpecialUnitaryModuli 2 2 0 := fun z => Quotient.mk'' (R z)
  have hM : ∀ {z}, M z ∈ irreducibleModuli 2 2 0 ↔ ¬ (sin z.1 = 0 ∧ sin z.2 = 0) := fun {z} => by
    rw [Tip.mk_mem_irreducibleModuli, hR, isCommuting_handleQuad_iff]
  have hMc : Continuous M := by
    refine isOpenQuotientMap_mk.continuous.comp (Tip.isInducing_quad.continuous_iff.2 ?_)
    simp only [Function.comp_def, hR]
    refine continuous_pi fun ⟨i, j⟩ => ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact Tip.flat.continuous.comp (by fun_prop)
    · exact Tip.flat.continuous.comp (by fun_prop)
  obtain ⟨E, hE⟩ : ∃ E : SpecialUnitaryModuli 2 2 0 → ℝ, ∀ m : irreducibleModuli 2 2 0,
    E m.1 = F h m := ⟨Function.extend Subtype.val (F h) 0, Subtype.val_injective.extend_apply _ _⟩
  have htwist : ∀ (k : Fin 2) (z₀ : ℝ × ℝ), M z₀ ∈ irreducibleModuli 2 2 0 →
      (if k = 0 then (z₀.1 + z₀.2, z₀.2) else (z₀.1, z₀.2 + z₀.1)) = z₀ → ∀ z,
        M z ∈ irreducibleModuli 2 2 0 →
          E (M (if k = 0 then (z.1 + z.2, z.2) else (z.1, z.2 + z.1))) = E (M z) := by
    intro k z₀ hz₀ hk z hz
    obtain ⟨α, hα⟩ := exists_quad_inv_smul_eq_update 1 k
    have h1 : ∀ z (hz : M z ∈ irreducibleModuli 2 2 0), (precompModuli α ⟨M z, hz⟩).1 =
        M (if k = 0 then (z.1 + z.2, z.2) else (z.1, z.2 + z.1)) := fun z hz =>
      congrArg Quotient.mk'' (Tip.quad_injective (by rw [hα, hR, hR, update_handleQuad]))
    obtain ⟨b, hb⟩ := exists_potential_precompModuli hF hh α
    have h2 := potential_sub_eq hF (fun c hc t => ⟨_, fun m => hd c hc t m ⟨M z₀, hz₀⟩⟩) hh
      (Marking.isTeichmullerPoint_comp hh α) (precompModuli α ⟨M z, hz⟩)
        (precompModuli α ⟨M z₀, hz₀⟩)
    rw [hb, hb, ← hE, ← hE, ← hE, ← hE, h1, h1, hk] at h2
    linarith
  have hEc : ∀ m : irreducibleModuli 2 2 0, ContinuousAt E m.1 := fun m => by
    let := Q.charted
    let := Q.isManifold
    let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
    have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
    obtain ⟨K, vol, ric, -, -, hric⟩ := hF h hh
    refine isOpen_irreducibleModuli.isOpenEmbedding_subtypeVal.continuousAt_iff.1 ?_
    exact hric.contMDiff.continuous.continuousAt.congr (.of_forall fun m => (hE m).symm)
  have h1 : ContinuousAt (fun y => E (M (0, y))) (π / 2) :=
    ContinuousAt.comp (f := fun y => M (0, y)) (hEc ⟨M (0, π / 2), hM.2 (by simp)⟩)
      (hMc.comp (by fun_prop)).continuousAt
  refine not_tendsto_atBot_of_forall_eq (e := fun z => E (M z))
    (fun z hz => htwist 0 (π / 2, 0) (hM.2 (by simp)) (by simp) z (hM.2 hz))
    (fun z hz => htwist 1 (0, π / 2) (hM.2 (by simp)) (by simp) z (hM.2 hz))
    (fun y => congrArg (fun ρ => E (Quotient.mk'' ρ)) (Tip.quad_injective ?_)) h1 ?_
  · rw [hR, hR]
    unfold handleQuad
    simp only [cos_two_pi, sin_two_pi, cos_zero, sin_zero]
  have h2 : Tendsto (fun x => M (x, 0)) (𝓝[>] 0) (map Subtype.val (comap
      (Subtype.val : irreducibleModuli 2 2 0 → _) (𝓝 (M (0, 0))))) := by
    rw [map_comap, Subtype.range_coe, tendsto_inf, tendsto_principal]
    refine ⟨((hMc.comp (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ)))).tendsto 0).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
    exact hM.2 fun h => (sin_pos_of_mem_Ioo hx).ne' h.1
  refine Tendsto.comp (g := E) (tendsto_map'_iff.2 ?_) h2
  refine (tendsto_potential_atBot hF hh ?_ fun h0 => ?_).congr fun m => (hE m).symm
  · rw [hR, isCommuting_handleQuad_iff]
    simp
  · have h3 := congrArg (·.imI) (imaginaryParts_eq_zero_iff.1 h0 (0, 0))
    simp only [hR] at h3
    exact one_ne_zero (α := ℝ) h3

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
