/-
Densities on the moduli space with a multiple of the metric as Levi form.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.QuantumDensity
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Data
import Canon.Lemmas.FurtherTheory.Faithful.Relator.ClosedForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Density
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.FrameFlatness
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.GramForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KernelFrame
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.MatrixFormula
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ModuliFrame
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumForm
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates

/-!
# Densities on the moduli space

The Ricci form of the metric of the moduli space of a marked surface is a multiple of the symplectic
form, up to the derivative of the constant term of the kernel that inverts `∂̄` on the surface.  So
for a smooth family of marked surfaces there are densities `exp Φ ω ^ m / m!` on the moduli space,
smooth in the parameters and the point, whose logarithms have a multiple of the metric as Levi form.

## Main results

* `FurtherTheory.Faithful.IsConnectionFrame.dHol_barPart_eq`: the Ricci form of the metric.
* `FurtherTheory.Faithful.exists_quantumDensity`: the densities.
* `FurtherTheory.Faithful.exists_isDensityFamily`: those of Hitchin's connection.
-/

open Manifold Set Filter FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n}

/-- The Levi form does not see constants. -/
theorem levi_const_add {φ : (Fin m → ℂ) → ℝ} (c : ℝ) (z : Fin m → ℂ) :
    levi (fun y => c + φ y) z = levi φ z := by
  have h : ∀ v : Fin m → ℂ, ∀ y, dHol v (fun y => ((c + φ y : ℝ) : ℂ)) y =
      dHol v (fun y => (φ y : ℂ)) y := fun v y => by
    simp only [Complex.ofReal_add]
    rw [dHol, dHol, wirtinger, wirtinger, fderiv_const_add]
  ext a b
  simp only [levi, Matrix.of_apply]
  rw [funext (h _)]

/-- A holomorphic parametrisation depends on the germ of the map. -/
theorem IsHolomorphicParam.congr {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {J : M → E → E} {τ τ' : (Fin m → ℂ) → M} {z : Fin m → ℂ} (h : IsHolomorphicParam I J τ z)
    (e : τ' =ᶠ[𝓝 z] τ) : IsHolomorphicParam I J τ' z where
  contMDiffAt := by
    filter_upwards [h.contMDiffAt, e.eventuallyEq_nhds] with w hw e using
      hw.congr_of_eventuallyEq e
  bijective := by
    rw [e.mfderiv_eq]
    exact h.bijective
  map_smul_I := by
    filter_upwards [h.map_smul_I, e.eventuallyEq_nhds] with w hw e v
    rw [e.mfderiv_eq, e.self_of_nhds]
    exact hw v

/-- **The Ricci form of the metric.** A one-form on the moduli space whose component of type
`(0, 1)` in complex coordinates is the constant term of the kernel that inverts `∂̄` has the Ricci
form of the metric as its derivative, up to a multiple of the metric. -/
theorem IsConnectionFrame.dHol_barPart_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {F : (Fin m → ℂ) → IrreducibleRep g n d} {U : Set (Fin m → ℂ)}
    {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ} (hB : IsConnectionFrame h F U B)
    (Q : QuantumModuli g n d) (hh : IsTeichmullerPoint h) {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact ι)
    {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) {N : (Fin m → ℂ) → ℂ → ℂ → MatrixVec n →L[ℂ] MatrixVec n}
    (hN : (hB.formFrame hι).IsPoleKernel χ N) {b : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 1]→L[ℝ] ℝ}
    {s : Fin m → ℂ} (hs : s ∈ U) (c : Fin m) (hb : ∀ r ∈ U, barPart b (Pi.single c 1) r =
      -kernelForm χ (fun z => N r z z) fun z => form B c (r, z)) (a : Fin m) :
    letI := Q.charted
    dHol (Pi.single a 1) (barPart b (Pi.single c 1)) s =
      (-2 * Nat.gcd n d.val : ℝ) *
          kahlerMatrix (𝓡 (moduliDim g n)) Q.form (fun q => (F q).toModuli) s a c -
        levi (fun w => Real.log (kahlerMatrix (𝓡 (moduliDim g n)) Q.form
          (fun q => (F q).toModuli) w).det.re) s a c := by
  let := Q.charted
  have hU := hB.isOpen.mem_nhds hs
  have hr : (0 : ℝ) < ampleMultiple n d := by
    have := ampleMultiple_pos Q
    linarith
  have hgcd : (ampleMultiple n d : ℝ) * Nat.gcd n d.val = n := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left n d.val)
  set r : ℝ := ampleMultiple n d / Real.pi with hr'
  have hr0 : 0 < r := by positivity
  have hK : ∀ w ∈ U, kahlerMatrix (𝓡 (moduliDim g n)) Q.form (fun q => (F q).toModuli) w =
      (r : ℂ) • formGram B χ w := fun w hw => hB.kahlerMatrix_eq Q hh hι hp hχ hw
  have h1 : levi (fun w => Real.log (kahlerMatrix (𝓡 (moduliDim g n)) Q.form
      (fun q => (F q).toModuli) w).det.re) s =
      levi (fun w => Real.log (formGram B χ w).det.re) s := by
    refine (levi_congr ?_).trans (levi_const_add (Real.log (r ^ m)) s)
    filter_upwards [hU] with w hw
    have h2 := (Complex.pos_iff.1 (hB.posDef_formGram hι hp hχ hw).det_pos).1
    rw [hK w hw, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      Real.log_mul (by positivity) h2.ne']
  have h3 : dHol (Pi.single a 1) (barPart b (Pi.single c 1)) s = -dHol (Pi.single a 1)
      (fun r => kernelForm χ (fun z => N r z z) fun z => form B c (r, z)) s := by
    rw [dHol, wirtinger_congr (eventually_of_mem hU hb), dHol, wirtinger, wirtinger, fderiv_fun_neg]
    simp
    ring
  rw [h3, hB.dHol_kernelForm hι hp hχ hN a c hs, h1, hK s hs, Matrix.smul_apply, smul_eq_mul,
    neg_add, ← sub_eq_add_neg]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hr']
  push_cast
  rw [← Complex.ofReal_natCast n, ← hgcd]
  push_cast
  field_simp

/-- The derivatives of the component of type `(0, 1)` of a one-form on the moduli space along
conjugate directions are symmetric if, in complex coordinates, this component is the constant term
of the kernel that inverts `∂̄`. -/
theorem IsConnectionFrame.dBar_barPart_symm {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {F : (Fin m → ℂ) → IrreducibleRep g n d} {U : Set (Fin m → ℂ)}
    {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ} (hB : IsConnectionFrame h F U B)
    (hg : 2 ≤ g) {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact ι)
    {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) {N : (Fin m → ℂ) → ℂ → ℂ → MatrixVec n →L[ℂ] MatrixVec n}
    (hN : (hB.formFrame hι).IsPoleKernel χ N) {b : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin 1]→L[ℝ] ℝ}
    {s : Fin m → ℂ} (hs : s ∈ U) (hb : ∀ c, ∀ r ∈ U, barPart b (Pi.single c 1) r =
      -kernelForm χ (fun z => N r z z) fun z => form B c (r, z)) (a c : Fin m) :
    dBar (Pi.single a 1) (barPart b (Pi.single c 1)) s =
      dBar (Pi.single c 1) (barPart b (Pi.single a 1)) s := by
  have key : ∀ a c, dBar (Pi.single a 1) (barPart b (Pi.single c 1)) s = -dBar (Pi.single a 1)
      (fun r => kernelForm χ (fun z => N r z z) fun z => form B c (r, z)) s := fun a c => by
    rw [dBar, wirtinger_congr (eventually_of_mem (hB.isOpen.mem_nhds hs) (hb c)), dBar, wirtinger,
      wirtinger, fderiv_fun_neg]
    simp
    ring
  rw [key, key, hB.dBar_kernelForm_symm a c hι hp hg hχ hN hs]

/-- **Densities on the moduli space** for a smooth family of marked surfaces, if closed one-forms on
the irreducible locus are exact. -/
theorem exists_quantumDensity_of_exact {Q : QuantumModuli g n d}
    [PreconnectedSpace (irreducibleModuli g n d)]
    (hexact : letI := Q.charted
      letI := Q.isManifold
      ∀ γ : (m : irreducibleModuli g n d) → TangentSpace (𝓡 (moduliDim g n)) m [⋀^Fin 1]→L[ℝ] ℝ,
        IsSmoothForm (𝓡 (moduliDim g n)) γ → Manifold.extDeriv (𝓡 (moduliDim g n)) γ = 0 →
          ∃ f : irreducibleModuli g n d → ℝ, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ∧
            ∀ m w, mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m w = γ m ![w])
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {c : V → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : ∀ y, IsTeichmullerPoint (c y))
    (hcs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (c y) x).1 i j)
    (hm : moduliDim g n = 2 * m) :
    letI := Q.charted
    ∃ Φ : V → irreducibleModuli g n d → ℝ,
      ContMDiff (𝓘(ℝ, V).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        (fun p : V × irreducibleModuli g n d => Φ p.1 p.2) ∧
      ∀ (y : V) (τ : (Fin m → ℂ) → irreducibleModuli g n d) (z : Fin m → ℂ),
        IsHolomorphicParam (𝓡 (moduliDim g n)) (Q.complexStructure (c y) (hc y)) τ z →
          levi (logDensity (𝓡 (moduliDim g n)) Q.form (Φ y) τ) z =
            ((-2 * Nat.gcd n d.val : ℝ) : ℂ) • kahlerMatrix (𝓡 (moduliDim g n)) Q.form τ z := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨β, hβ, hβF⟩ := exists_kernelFrameForm Q.smooth_iff Q.two_le_genus hc hcs
  refine exists_density (J := fun y x => (Q.complexStructureData (c y) (hc y) x).1)
    (fun y => isKahlerForm_form Q (hc y)) hexact hβ fun y x => ?_
  obtain ⟨z, hxz, hz⟩ := exists_isHolomorphicChart
    (HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
      (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates (hc y) x)
    (by rw [finrank_euclideanSpace_fin, hm])
  have hτ := hz.isHolomorphicParam (z.map_source hxz)
  obtain ⟨F, U, B, hs, hB, hF⟩ := exists_isConnectionFrame Q.smooth_iff Q.two_le_genus (hc y)
    (J := fun x => (Q.complexStructureData (c y) (hc y) x).1)
    (fun x => (Q.complexStructureData (c y) (hc y) x).2) hτ
  have hp := isProperCocompact_markingHom Q.two_le_genus (hc y)
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  obtain ⟨N, hN, hβN⟩ := hβF y _ F U B hB χ hχ
  have hι := markingHom_of Q.two_le_genus (hc y)
  exact ⟨fun q => (F q).toModuli, z x, (hF _ hs).trans (z.left_inv hxz),
    hτ.congr (eventually_of_mem (hB.isOpen.mem_nhds hs) hF), fun a b =>
      ⟨hB.dHol_barPart_eq Q (hc y) hι hp hχ hN hs b (fun r hr => hβN r hr b) a,
        hB.dBar_barPart_symm Q.two_le_genus hι hp hχ hN hs (fun c r hr => hβN r hr c) a b⟩⟩

/-- **Densities on the moduli space** for a smooth family of marked surfaces, if there are no
reducible classes. -/
theorem exists_quantumDensity {Q : QuantumModuli g n d} (hirr : irreducibleModuli g n d = univ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {c : V → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : ∀ y, IsTeichmullerPoint (c y))
    (hcs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (c y) x).1 i j)
    (hm : moduliDim g n = 2 * m) :
    letI := Q.charted
    ∃ Φ : V → irreducibleModuli g n d → ℝ,
      ContMDiff (𝓘(ℝ, V).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        (fun p : V × irreducibleModuli g n d => Φ p.1 p.2) ∧
      ∀ (y : V) (τ : (Fin m → ℂ) → irreducibleModuli g n d) (z : Fin m → ℂ),
        IsHolomorphicParam (𝓡 (moduliDim g n)) (Q.complexStructure (c y) (hc y)) τ z →
          levi (logDensity (𝓡 (moduliDim g n)) Q.form (Φ y) τ) z =
            ((-2 * Nat.gcd n d.val : ℝ) : ℂ) • kahlerMatrix (𝓡 (moduliDim g n)) Q.form τ z := by
  let := Q.charted
  have := Q.isManifold
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ isCompact_univ)
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  exact exists_quantumDensity_of_exact (fun _ hγ hγ' =>
    exists_primitive_irreducibleModuli Q.two_le_genus Q.rank_pos hirr hγ hγ') hc hcs hm

/-- **The densities of Hitchin's connection** over the coordinate space of Teichmüller space, if
there are no reducible classes. -/
theorem exists_isDensityFamily {Q : QuantumModuli g n d} (hirr : irreducibleModuli g n d = univ)
    {N : ℕ} (C : TeichmullerCoordinates g N) (hm : moduliDim g n = 2 * m) :
    ∃ φ, IsDensityFamily Q C m φ := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_quantumDensity hirr C.isTeichmullerPoint_lift C.contDiff_lift hm
  exact ⟨φ, hφ, fun y τ z hτ => (hφ' y τ z hτ).trans (by push_cast; rfl)⟩

end FurtherTheory.Faithful
