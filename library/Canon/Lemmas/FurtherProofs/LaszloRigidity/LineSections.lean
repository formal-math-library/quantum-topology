/-
Lines of irreducible bundles in the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LineFunctionals
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LinePolars
import Canon.Lemmas.FurtherProofs.LaszloRigidity.WordFields

/-!
# Lines of irreducible bundles in the moduli space

The modifications of a flat bundle by the loops `1 + b s⁻¹ E_p` form a projective line in the moduli
space.  Its tangent spaces are spanned by the velocities of the insertions of Laurent polynomials.
If no endomorphism of the bundle obstructs the line, the holomorphic tangent fields that vanish at
both ends are the multiples of `b ∂/∂b`.

## Main definition

* `LaszloRigidity.endomorphismPolars`: the polar parts of endomorphisms.

## Main results

* `LaszloRigidity.IsIrreducibleLine.isStandardLine`
* `LaszloRigidity.IsIrreducibleLine.isPolarVelocity`: the direction of the line.
-/

open Complex Set Filter Topology FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful LaszloHitchin LieAlgebra.SpecialLinear FurtherProofs.LaszloSection
open QuantisationTheory.ThetaGluing (loopMatrix_append)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LaszloRigidity

section Polars

variable {g N : ℕ} {d : ZMod N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {p : {p : Fin N × Fin N // p.1 ≠ p.2}} {ρ : IrreducibleRep g N d}

/-- The direction of the line. -/
theorem single_mem_linePolars :
    Finsupp.single (-1) (single p.1.1 p.1.2 p.2 1) ∈ linePolars p := by
  refine ⟨fun k hk => ?_, 0, Matrix.single p.1.2 p.1.2 1, by simp, ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
    decide
  · have h1 : Matrix.single p.1.2 p.1.2 (1 : ℂ) * Matrix.single p.1.1 p.1.2 1 = 0 :=
      Matrix.single_mul_single_of_ne (h := p.2.symm) ..
    simp [h1]

/-- The Laurent polynomials that agree, up to functions with a double zero, with traceless
endomorphisms of the flat bundle of `ρ`. -/
def endomorphismPolars (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : IrreducibleRep g N d) :
    Submodule ℂ (ℤ →₀ sl (Fin N) ℂ) where
  carrier := {X | ∃ Y : ℂ → Matrix (Fin N) (Fin N) ℂ,
    HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) 0 Y ∧ (∀ z, (Y z).trace = 0) ∧
      IsRegular fun s => (s ^ 2)⁻¹ • (Y (I + s) + laurentValue s X)}
  add_mem' := by
    rintro X X' ⟨Y, hY, hY0, hY'⟩ ⟨Z, hZ, hZ0, hZ'⟩
    refine ⟨fun z => Y z + Z z, ⟨fun i j => (hY.isHolomorphicOffOrbit i j).add
      (hZ.isHolomorphicOffOrbit i j), fun x z hz => ?_⟩, fun z => by
        rw [Matrix.trace_add, hY0, hZ0, add_zero], (hY'.add hZ').congr (.of_forall fun s => ?_)⟩
    · rw [hY.map_generator x z hz, hZ.map_generator x z hz, Pi.zero_apply]
      simp only [mul_add, add_mul, zero_add]
    · rw [← smul_add, map_add, add_add_add_comm]
  zero_mem' := ⟨fun _ => 0, ⟨fun _ _ => differentiableOn_const _, fun x z hz => by simp⟩,
    fun _ => Matrix.trace_zero _ _, (IsRegular.of_analyticAt (X := fun _ => 0)
      analyticAt_const).congr (.of_forall fun s => by simp)⟩
  smul_mem' := by
    rintro c X ⟨Y, hY, hY0, hY'⟩
    refine ⟨fun z => c • Y z, ⟨fun i j => (hY.isHolomorphicOffOrbit i j).const_smul c,
      fun x z hz => ?_⟩, fun z => by rw [Matrix.trace_smul, hY0, smul_zero],
        (hY'.smul c).congr (.of_forall fun s => ?_)⟩
    · rw [hY.map_generator x z hz, Pi.zero_apply]
      simp only [zero_add, Matrix.mul_smul, Matrix.smul_mul]
    · rw [map_smul, ← smul_add, smul_comm]

/-- When no endomorphism obstructs the line, the two spaces of polar parts are independent. -/
theorem disjoint_endomorphismPolars (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hG : HasNoLineEndomorphism (mirrorMarking h) (values (tuple ρ)) p) :
    Disjoint (endomorphismPolars h ρ) (linePolars p) := by
  refine Submodule.disjoint_def.2 fun P hP hP' => ?_
  obtain ⟨Y, hY, hY0, hr⟩ := hP
  obtain ⟨X, _, _, P', _, _, _, hP''⟩ := LaszloLoops.exists_isUniformisation_mirrorMarking hg hh
  have h1 := hG Y hY.isHolomorphicOffOrbit (fun z _ => hY0 z) (fun x z hz => by
    rw [hY.map_generator x z hz, values_tuple, Pi.zero_apply, zero_add, mul_assoc,
      mul_eq_one_comm.1 (ρ.holonomy_mul_star (FreeGroup.of x)), mul_one])
    (isLinePolar_of_mem_linePolars hP' hr)
  refine eq_zero_of_mem_linePolars hP' (hr.congr ?_)
  filter_upwards [hP''.eventually_notMem_markedOrbit] with s hs
  rw [h1 ⟨_, hs.1⟩ hs.2, zero_add]

end Polars

section Words

variable {N : ℕ} (p : {p : Fin N × Fin N // p.1 ≠ p.2})

/-- The loop of a place near the end of the line, from the end and from the other places. -/
theorem loopMatrix_endWord_append {b : ℂ} (hb : b ≠ 0) {s : ℂ} (hs : s ≠ 0) :
    loopMatrix (endWord p ++ [(p, -1, -b⁻¹)]) s = loopMatrix [(p, -1, b)] s *
      (1 + (b - 1) • Matrix.single p.1.1 p.1.1 1 + (b⁻¹ - 1) • Matrix.single p.1.2 p.1.2 1 -
        s • Matrix.single p.1.2 p.1.1 1) := by
  have hp := p.2
  have e1 : Matrix.single p.1.1 p.1.2 (1 : ℂ) * Matrix.single p.1.1 p.1.2 1 = 0 :=
    Matrix.single_mul_single_of_ne (h := p.2.symm) ..
  have e2 : Matrix.single p.1.2 p.1.1 (1 : ℂ) * Matrix.single p.1.1 p.1.2 1 =
      Matrix.single p.1.2 p.1.2 1 := by simp
  have e3 : Matrix.single p.1.1 p.1.1 (1 : ℂ) * Matrix.single p.1.1 p.1.2 1 =
      Matrix.single p.1.1 p.1.2 1 := by simp
  have e4 : Matrix.single p.1.2 p.1.2 (1 : ℂ) * Matrix.single p.1.1 p.1.2 1 = 0 :=
    Matrix.single_mul_single_of_ne (h := p.2.symm) ..
  have e5 : Matrix.single p.1.1 p.1.2 (1 : ℂ) * Matrix.single p.1.1 p.1.1 1 = 0 :=
    Matrix.single_mul_single_of_ne (h := p.2.symm) ..
  have e6 : Matrix.single p.1.1 p.1.2 (1 : ℂ) * Matrix.single p.1.2 p.1.2 1 =
      Matrix.single p.1.1 p.1.2 1 := by simp
  have e7 : Matrix.single p.1.1 p.1.2 (1 : ℂ) * Matrix.single p.1.2 p.1.1 1 =
      Matrix.single p.1.1 p.1.1 1 := by simp
  rw [loopMatrix_append, loopMatrix_endWord p hs, loopMatrix_line, loopMatrix_line]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, smul_mul_smul, Matrix.mul_smul,
    e1, e2, e3, e4, e5, e6, e7, smul_zero]
  match_scalars <;> field_simp <;> ring

/-- The conjugates of a matrix function with a double zero. -/
theorem isRegular_conj_line_of_smul {Z : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hZ : IsRegular fun s => (s ^ 2)⁻¹ • Z s) (b : ℂ) : IsRegular fun s =>
      (loopMatrix [(p, -1, b)] s).adjugate * Z s * loopMatrix [(p, -1, b)] s := by
  refine (((isRegular_smul_line p (-b)).mul hZ).mul (isRegular_smul_line p b)).congr ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [adjugate_loopMatrix_line, smul_mul_smul, smul_mul_smul]
  field_simp
  rw [one_smul]

end Words

section Velocity

variable {g N : ℕ} {d : ZMod N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {p : {p : Fin N × Fin N // p.1 ≠ p.2}}
  {ρ₀ : IrreducibleRep g N d} {ρ : ℂ → IrreducibleRep g N d}

/-- The values of the Laurent polynomial `c s⁻¹ E_p`. -/
theorem laurentValue_single (c s : ℂ) :
    laurentValue s (Finsupp.single (-1) (single p.1.1 p.1.2 p.2 c)) =
      (c * s⁻¹) • Matrix.single p.1.1 p.1.2 1 := by
  rw [laurentValue, Finsupp.lsum_single, LinearMap.smul_apply, Submodule.subtype_apply, val_single,
    Matrix.smul_single, Matrix.smul_single, smul_eq_mul, smul_eq_mul, mul_one, zpow_neg_one,
    mul_comm]

/-- The velocity of the line. -/
theorem isInsertionVelocity_velocity (Q : QuantumModuli g N d) (hh : IsTeichmullerPoint h)
    (hρ : ∀ b, ∃ A, IsModification (mirrorMarking h) (values (tuple ρ₀)) (values (tuple (ρ b)))
      (loopMatrix [(p, -1, b)]) A) (b : ℂ) : letI := Q.charted
    IsInsertionVelocity h ρ₀ [(p, -1, b)] (ρ b) (Finsupp.single (-1) (single p.1.1 p.1.2 p.2 1))
      (velocity (𝓡 (moduliDim g N)) (fun b => (ρ b).toModuli) b) := by
  let := Q.charted
  intro r A B hr hAB
  let L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ)) := [(p, -1, fun b => b)]
  have hL : ∀ f ∈ L, ContDiff ℂ ∞ f.2.2 := fun f hf => by
    rw [List.mem_singleton.1 hf]
    exact contDiff_id
  refine (isPolarVelocity_mfderiv Q hh hL (.of_forall hρ) hr hAB 1).congr
    ((IsRegular.of_analyticAt (X := fun _ => 0) analyticAt_const).congr ?_)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin]
    with s hs hs0
  have h1 : HasDerivAt (fun x => loopMatrix [(p, -1, x)] s)
      (s⁻¹ • Matrix.single p.1.1 p.1.2 1) b := by
    simp only [loopMatrix_line]
    refine HasDerivAt.const_add _ ?_
    simpa using ((hasDerivAt_id b).mul_const s⁻¹).smul_const (Matrix.single p.1.1 p.1.2 (1 : ℂ))
  have h2 : s⁻¹ • Matrix.single p.1.1 p.1.2 (1 : ℂ) =
      s⁻¹ • Matrix.single p.1.1 p.1.2 1 * loopMatrix [(p, -1, b)] s := by
    rw [loopMatrix_line, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      single_mul_single_self, smul_zero, smul_zero, add_zero]
  rw [sub_eq_zero, fderiv_apply_one_eq_deriv]
  refine Eq.trans ?_ (congrArg (fun X => B s * ((loopMatrix [(p, -1, b)] s)⁻¹ * X) * (B s)⁻¹)
    h1.deriv.symm)
  rw [hAB.eq_mul s hs hs0, h2, conj_insert (LaszloLoops.det_loopMatrix _ s ▸ isUnit_one),
    laurentValue_single, one_mul]

end Velocity

section Line

variable {g N : ℕ} {d : ZMod N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {p : {p : Fin N × Fin N // p.1 ≠ p.2}} {ρ : ℂ → IrreducibleRep g N d} {ρ' : IrreducibleRep g N d}

/-- **The direction of the line** at zero: the bundle is glued anew with the factors
`1 + ε s⁻¹ E_p`. -/
theorem IsIrreducibleLine.isPolarVelocity (Q : QuantumModuli g N d) (hh : IsTeichmullerPoint h)
    (hl : IsIrreducibleLine h p ρ ρ') : letI := Q.charted
    IsPolarVelocity h (ρ 0) (fun s => s⁻¹ • Matrix.single p.1.1 p.1.2 1)
      (velocity (𝓡 (moduliDim g N)) (fun b => (ρ b).toModuli) 0) := by
  have h1 := isInsertionVelocity_velocity Q hh hl.exists_isModification 0 1 (fun _ => 1)
    (fun _ => 1) one_pos (isModificationData_line_zero p _ 1)
  simpa [laurentValue_single] using h1

/-- **Lines of irreducible bundles are standard lines** in the moduli space, if no endomorphism of
the bundle at zero obstructs them. -/
theorem IsIrreducibleLine.isStandardLine (Q : QuantumModuli g N d) (hh : IsTeichmullerPoint h)
    (hl : IsIrreducibleLine h p ρ ρ')
    (hG : HasNoLineEndomorphism (mirrorMarking h) (values (tuple (ρ 0))) p) : letI := Q.charted
    ∃ m', IsStandardLine (𝓡 (moduliDim g N)) (fun m v => Q.complexStructure h hh m v)
      (fun b => (ρ b).toModuli) m' ∧ m' 0 = ρ'.toModuli := by
  let := Q.charted
  have := Q.isManifold
  have hN : 2 ≤ N := Fin.nontrivial_iff_two_le.1 ⟨_, _, p.2⟩
  have hg := Q.two_le_genus
  let W : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ)) := [(p, -1, fun b => b)]
  let W' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ)) :=
    ((endWord p).map fun f => (f.1, f.2.1, fun _ => f.2.2)) ++ [(p, -1, fun u => -u)]
  have hW : ∀ f ∈ W, ContDiff ℂ ∞ f.2.2 := fun f hf => by
    rw [List.mem_singleton.1 hf]
    exact contDiff_id
  have hW' : ∀ f ∈ W', ContDiff ℂ ∞ f.2.2 := fun f hf => by
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
      exact contDiff_const
    · rw [List.mem_singleton.1 hf]
      exact contDiff_neg
  have hWu : ∀ u, wordAt W' u = endWord p ++ [(p, -1, -u)] := fun u => by
    simp [W', wordAt, Function.comp_def]
  let γ : ℂ → IrreducibleRep g N d := fun u => if u = 0 then ρ' else ρ u⁻¹
  have hγ : ∀ b ≠ 0, γ b⁻¹ = ρ b := fun b hb => by
    simp only [γ, if_neg (inv_ne_zero hb), inv_inv]
  let k : ℂ → ℂ → Matrix (Fin N) (Fin N) ℂ := fun b s => 1 + (b - 1) • Matrix.single p.1.1 p.1.1 1 +
    (b⁻¹ - 1) • Matrix.single p.1.2 p.1.2 1 - s • Matrix.single p.1.2 p.1.1 1
  have hk : ∀ b i j, Differentiable ℂ fun s => k b s i j := fun b i j => by
    simp only [k, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hkb : ∀ b, b ≠ 0 → ∀ s, s ≠ 0 → loopMatrix (wordAt W' b⁻¹) s =
      loopMatrix [(p, -1, b)] s * k b s := fun b hb s hs => by
    rw [hWu, loopMatrix_endWord_append p hb hs]
  have hw : ∀ b, ∃ A, IsModification (mirrorMarking h) (values (tuple (ρ 0)))
    (values (tuple (ρ b))) (loopMatrix (wordAt W b)) A := hl.exists_isModification
  choose A hA using hw
  choose r hr B hAB using fun b => (hA b).exists_isModificationData hg hh
  have hw' : ∀ u, ∃ A, IsModification (mirrorMarking h) (values (tuple (ρ 0)))
      (values (tuple (γ u))) (loopMatrix (wordAt W' u)) A := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · rw [show γ 0 = ρ' from if_pos rfl]
      refine hl.exists_isModification_end.imp fun A hA => hA.congr fun s _ => ?_
      rw [hWu, loopMatrix_append, loopMatrix_line, neg_zero, zero_mul, zero_smul, add_zero, mul_one]
    · obtain ⟨b, hb, rfl⟩ : ∃ b : ℂ, b ≠ 0 ∧ b⁻¹ = u := ⟨u⁻¹, inv_ne_zero hu, inv_inv u⟩
      rw [hγ b hb]
      exact ⟨_, isModification_of_isModificationData (hr b)
        (isModificationData_of_eq_mul (hAB b) (hk b) (hkb b hb))⟩
  choose σ hσ hσv using exists_isHolomorphicAlong Q hh hW (fun b => ⟨_, hA b⟩) hN
  choose σ' hσ' hσv' using exists_isHolomorphicAlong Q hh hW' hw' hN
  have hm := isHolomorphicInto_toModuli Q hh hW fun b => ⟨_, hA b⟩
  have hm' := isHolomorphicInto_toModuli Q hh hW' hw'
  have hinv : ∀ b ≠ 0, (γ b⁻¹).toModuli = (ρ b).toModuli := fun b hb => by rw [hγ b hb]
  have hσl : ∀ X, IsLineField (𝓡 (moduliDim g N)) (fun m v => Q.complexStructure h hh m v)
      (fun b => (ρ b).toModuli) (fun u => (γ u).toModuli) (σ X) (σ' X) := fun X =>
    ⟨hσ X, hσ' X, fun b hb => by
      have h1 := hσv' X b⁻¹
      rw [hγ b hb] at h1
      exact ((hσv X b).eq_of_eq_mul hg hh (hr b) (hAB b) h1 (hk b) (hkb b hb)).symm⟩
  have hadd : ∀ X Y b, σ (X + Y) b = σ X b + σ Y b := fun X Y b =>
    (hσv _ b).unique hg hh (hr b) (hAB b) ((hσv X b).add (hσv Y b))
  have hsmul : ∀ (c : ℂ) X b, σ (c • X) b =
      complexMul (fun m v => Q.complexStructure h hh m v) (ρ b).toModuli c (σ X b) := fun c X b =>
    (hσv _ b).unique hg hh (hr b) (hAB b)
      ((hσv X b).smul hg hh (Q.complexStructureData h hh _).2 c)
  have hspan : ∀ b v, ∃ X, σ X b = v := fun b =>
    IsInsertionVelocity.surjective hg hh (hr b) (hAB b) fun X => hσv X b
  have hspan' : ∀ v, ∃ X, σ' X 0 = v := by
    obtain ⟨A', hA'⟩ := hw' 0
    obtain ⟨r', hr', B', hAB'⟩ := hA'.exists_isModificationData hg hh
    exact IsInsertionVelocity.surjective hg hh hr' hAB' fun X => hσv' X 0
  have hJ := (hasHolomorphicFamilies_charted
    Q.toPrequantumModuli).hasHolomorphicCoordinates.hasHolomorphicFunctionsAt hh
  have hz : ∀ b X, σ X b = 0 ↔ _ := fun b X => (hσv X b).eq_zero_iff hg hh (hr b) (hAB b)
  set E : Matrix (Fin N) (Fin N) ℂ := Matrix.single p.1.1 p.1.2 1 with hE
  let X₁ : ℤ →₀ sl (Fin N) ℂ := Finsupp.single (-1) (single p.1.1 p.1.2 p.2 1)
  have hvel : ∀ b, σ X₁ b = velocity (𝓡 (moduliDim g N)) (fun b => (ρ b).toModuli) b := fun b =>
    (hσv _ b).unique hg hh (hr b) (hAB b)
      (isInsertionVelocity_velocity Q hh hl.exists_isModification b)
  have hKW := disjoint_endomorphismPolars hg hh hG
  have hK : ∀ X ∈ endomorphismPolars h (ρ 0), ∀ b, σ X b = 0 := by
    rintro X ⟨Y, hY, hY0, hreg⟩ b
    exact (hz b X).2 ⟨Y, hY, hY0, isRegular_conj_line_of_smul p hreg b⟩
  let c : ℤ → (ℤ →₀ sl (Fin N) ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ := fun k =>
    (sl (Fin N) ℂ).toSubmodule.subtype ∘ₗ Finsupp.lapply k
  let κ₀ := (c (-1)).prod (c (-2))
  let κ₁ := (LinearMap.mulRight ℂ E ∘ₗ c 0 - LinearMap.mulLeft ℂ E ∘ₗ c 0).prod
    (LinearMap.mulRight ℂ E ∘ₗ c (-1))
  let κ₂ := (-(LinearMap.mulRight ℂ E ∘ₗ LinearMap.mulLeft ℂ E ∘ₗ c 1)).prod
    (0 : (ℤ →₀ sl (Fin N) ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  have hκb : ∀ (b : ℂ) P, κ₀ P + b • κ₁ P + b ^ 2 • κ₂ P =
      ((P (-1)).1 + b • ((P 0).1 * E - E * (P 0).1) - b ^ 2 • (E * (P 1).1 * E),
        (P (-2)).1 + b • ((P (-1)).1 * E)) := fun b P => by
    refine Prod.ext ?_ ?_
    · simp [κ₀, κ₁, κ₂, c, sub_eq_add_neg]
    · simp [κ₀, κ₁, κ₂, c]
  have hκ : ∀ b X, σ X b = 0 → ∃ P ∈ linePolars p, X - P ∈ endomorphismPolars h (ρ 0) ∧
      κ₀ P + b • κ₁ P + b ^ 2 • κ₂ P = 0 := by
    intro b X hX
    obtain ⟨Y, hY, hY0, hreg⟩ := (hz b X).1 hX
    obtain ⟨P, hP, hPreg, h2, h1⟩ := exists_mem_linePolars (p := p) hreg (.of_forall fun s => by
      rw [Matrix.trace_mul_cycle, loopMatrix_mul_adjugate, one_mul, Matrix.trace_add,
        trace_laurentValue, hY0, add_zero]) b
    refine ⟨P, hP, ⟨Y, hY, hY0, hPreg.congr (.of_forall fun s => ?_)⟩, ?_⟩
    · have h3 := loopMatrix_mul_adjugate [(p, -1, b)] s
      change _ = (s ^ 2)⁻¹ • (loopMatrix [(p, -1, b)] s * ((loopMatrix [(p, -1, b)] s).adjugate *
        _ * loopMatrix [(p, -1, b)] s) * _ - _)
      rw [mul_assoc _ (_ * _), mul_assoc (Matrix.adjugate _ * _), h3, mul_one, ← mul_assoc, h3,
        one_mul, map_sub, add_sub_assoc]
    · rw [hκb, h1, h2]
      rfl
  refine ⟨fun u => (γ u).toModuli, ⟨hm, hm', hinv, fun b f hf hd => ?_, fun f hf hd => ?_, ?_,
    fun τ τ' hτ h0 h0' => ?_⟩, congrArg IrreducibleRep.toModuli (if_pos rfl)⟩
  · ext v
    obtain ⟨X, rfl⟩ := hspan b v
    exact hd _ _ (hσl X)
  · ext v
    obtain ⟨X, rfl⟩ := hspan' v
    exact hd _ _ (hσl X)
  · intro h0
    obtain ⟨P, hP, hXP, hP0⟩ := hκ 0 X₁ ((hvel 0).trans h0)
    have h1 := Submodule.disjoint_def.1 hKW _ hXP (sub_mem single_mem_linePolars hP)
    rw [hκb, ← sub_eq_zero.1 h1] at hP0
    have h2 := congrFun₂ (congrArg Prod.fst hP0) p.1.1 p.1.2
    simp [X₁] at h2
  · obtain ⟨Y, hY⟩ := exists_mem_apply_eq_smul hJ hm hm' hinv hσl
      hadd hsmul hspan hspan' hKW hK hκ hτ h0 h0'
    refine ⟨-(Y 1).1 p.1.2 p.1.1, fun b => ?_⟩
    obtain ⟨P, hP, hPτ, hPκ⟩ := hY b
    rw [hκb] at hPκ
    have h1 : (P (-1)).1 + b • ((P 0).1 * E - E * (P 0).1) - b ^ 2 • (E * (P 1).1 * E) =
        (-(Y 1).1 p.1.2 p.1.1 * b) • E := by
      refine (congrArg Prod.fst hPκ).trans ?_
      have h3 : E * (Y 1).1 * E = (Y 1).1 p.1.2 p.1.1 • E := by
        rw [hE, Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single, smul_eq_mul,
          mul_one]
      change b • -(E * (Y 1).1 * E) = _
      rw [h3, ← neg_smul, smul_smul, mul_comm]
    have h2 : (P (-2)).1 + b • ((P (-1)).1 * E) = 0 :=
      (congrArg Prod.snd hPκ).trans (smul_zero b)
    have h3 : σ (P - (-(Y 1).1 p.1.2 p.1.1 * b) • X₁) b = 0 := by
      refine (hz b _).2 ⟨fun _ => 0, ⟨fun _ _ => differentiableOn_const _, fun x z hz => by simp⟩,
        fun _ => Matrix.trace_zero _ _, (isRegular_of_mem_linePolars hP h2 h1).congr
          (.of_forall fun s => ?_)⟩
      rw [zero_add, map_sub, map_smul, laurentValue_single, one_mul, smul_smul]
      rfl
    have h4 := hadd (P - (-(Y 1).1 p.1.2 p.1.1 * b) • X₁) ((-(Y 1).1 p.1.2 p.1.1 * b) • X₁) b
    rw [sub_add_cancel, h3, zero_add, hPτ, hsmul, hvel] at h4
    exact h4

end Line

end LaszloRigidity
