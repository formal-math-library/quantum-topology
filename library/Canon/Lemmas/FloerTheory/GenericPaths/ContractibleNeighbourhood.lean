/-
Small contractible neighbourhoods of the complex structure among nearly symmetric structures.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible

/-!
# Contractible neighbourhoods of the complex structure

Scaling the deviation of a structure from the complex structure composes by multiplying the
parameters.  So the nearly symmetric structures all of whose scalings by `0 ≤ t ≤ 1` lie in a
given open set form a relatively open set that scaling contracts to the complex structure: every
neighbourhood of the complex structure contains a contractible one.

## Main results

* `FloerTheory.GenericPaths.deviation_ofDeviation`: an anticommuting map is the deviation of its
  structure.
* `FloerTheory.GenericPaths.exists_contractible_subset`: the neighbourhood for data `(V, g)`.
* `FloerTheory.GenericPaths.exists_contractibleNeighbourhood`: the neighbourhood for a diagram.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.NearlySymmetricContractible FloerAnalysis
  FloerAnalysis.Scaling

noncomputable section

namespace FloerTheory.GenericPaths

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map that anticommutes with `i` is the deviation of the structure that it gives. -/
theorem deviation_ofDeviation {μ : E →L[ℝ] E} (hμ : mulI E * μ = -(μ * mulI E))
    (hu : IsUnit (1 + μ)) : deviation (ofDeviation μ) = μ := by
  obtain ⟨a, ha⟩ := hu
  have hI : mulI E * mulI E = -1 := mulI_mul_mulI
  let w : (E →L[ℝ] E)ˣ := ⟨(2 : ℝ) • mulI E, (-(1 / 2) : ℝ) • mulI E,
    by rw [smul_mul_assoc, mul_smul_comm, smul_smul, hI]; module,
    by rw [smul_mul_assoc, mul_smul_comm, smul_smul, hI]; module⟩
  have hmul : ofDeviation μ * (↑a : E →L[ℝ] E) = (1 + μ) * mulI E := by
    rw [ofDeviation, ← ha, Ring.inverse_unit, mul_assoc, a.inv_mul, mul_one]
  have hadd : ofDeviation μ + mulI E = ↑(w * a⁻¹) := by
    show _ = (2 : ℝ) • mulI E * (↑a⁻¹ : E →L[ℝ] E)
    rw [Units.eq_mul_inv_iff_mul_eq, add_mul, hmul, ha, add_mul, mul_add, one_mul, mul_one, hμ]
    module
  have hsub : mulI E - ofDeviation μ = (2 : ℝ) • mulI E * μ * (↑a⁻¹ : E →L[ℝ] E) := by
    rw [Units.eq_mul_inv_iff_mul_eq, sub_mul, hmul, ha, add_mul, mul_add, one_mul, mul_one, hμ,
      smul_mul_assoc, hμ]
    module
  have hinv : (↑(w * a⁻¹)⁻¹ : E →L[ℝ] E) = ↑a * ↑w⁻¹ := by
    rw [mul_inv_rev, inv_inv, Units.val_mul]
  have hcomm : (↑a : E →L[ℝ] E) * μ = μ * ↑a := by rw [ha, add_mul, mul_add, one_mul, mul_one]
  rw [deviation, hadd, hsub, Ring.inverse_unit, hinv]
  calc (↑a : E →L[ℝ] E) * ↑w⁻¹ * ((2 : ℝ) • mulI E * μ * ↑a⁻¹)
      = ↑a * ((↑w⁻¹ : E →L[ℝ] E) * ↑w) * μ * ↑a⁻¹ := by simp only [mul_assoc, w]
    _ = μ := by rw [w.inv_mul, mul_one, hcomm, mul_assoc, a.mul_inv, mul_one]

/-- Scaling twice is scaling by the product. -/
theorem scaleToI_scaleToI {t s : ℝ} {J : E →L[ℝ] E} (hJ : J * J = -1) (hu : IsUnit (J + mulI E))
    (hs : IsUnit (1 + s • deviation J)) : scaleToI t (scaleToI s J) = scaleToI (t * s) J := by
  have hμ : mulI E * (s • deviation J) = -(s • deviation J * mulI E) := by
    rw [mul_smul_comm, mulI_mul_deviation hJ hu, smul_mul_assoc, smul_neg]
  rw [scaleToI, scaleToI, scaleToI, deviation_ofDeviation hμ hs, smul_smul]

end Algebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)

include hV hg

/-- Scaling a structure twice is scaling it by the product. -/
theorem scale_scale {F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    scale t (scale s F) = scale (t * s) F := by
  funext x
  obtain ⟨h1, h2⟩ := isUnit_scaling hV hg hF x hs
  exact scaleToI_scaleToI
    (ContinuousLinearMap.ext fun v => hF.1.1 0 (left_mem_Icc.2 zero_le_one) x v) h1 h2

/-- Scaling by one gives back a nearly symmetric structure. -/
theorem scale_one {F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)}
    (hF : F ∈ structures V g) : scale 1 F = F :=
  funext fun x =>
    scaleToI_one (ContinuousLinearMap.ext fun v => hF.1.1 0 (left_mem_Icc.2 zero_le_one) x v)
      (isUnit_scaling hV hg hF x (left_mem_Icc.2 zero_le_one)).1

omit hV hg in
/-- Scaling by zero gives the complex structure. -/
theorem scale_zero (F : EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d)) :
    scale 0 F = complexStructure (SymmetricProductSpace S d) :=
  funext fun _ => scaleToI_zero _

omit hV hg in
/-- Scaling fixes the complex structure. -/
theorem scale_complexStructure (t : ℝ) :
    scale t (complexStructure (SymmetricProductSpace S d)) =
      complexStructure (SymmetricProductSpace S d) :=
  funext fun _ => scaleToI_mulI t

/-- **Every neighbourhood of the complex structure contains a contractible one**, in the space
of nearly symmetric structures for the data `(V, g)`. -/
theorem exists_contractible_subset (hne : (structures V g).Nonempty)
    {W : Set (EndomorphismField 𝓘(ℝ, Coord d) (SymmetricProductSpace S d))} (hW : IsOpen W)
    (hW0 : complexStructure (SymmetricProductSpace S d) ∈ W) :
    ∃ U, U ⊆ W ∧ (∃ W', IsOpen W' ∧ U = structures V g ∩ W') ∧
      complexStructure (SymmetricProductSpace S d) ∈ U ∧ ContractibleSpace U := by
  set U := {F | F ∈ structures V g ∧ ∀ t ∈ Icc (0 : ℝ) 1, scale t F ∈ W} with hUdef
  have hcs : complexStructure (SymmetricProductSpace S d) ∈ structures V g := by
    obtain ⟨F, hF⟩ := hne
    exact scale_zero F ▸ scale_mem hV hg hF (left_mem_Icc.2 zero_le_one)
  have hcU : complexStructure (SymmetricProductSpace S d) ∈ U :=
    ⟨hcs, fun t _ => by rw [scale_complexStructure]; exact hW0⟩
  refine ⟨U, fun F hF => scale_one hV hg hF.1 ▸ hF.2 1 (right_mem_Icc.2 zero_le_one), ?_, hcU, ?_⟩
  · have hΦ := (continuous_scale hV hg).comp
      (g := fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) => scale p.1.1 p.2.1)
      (f := fun p : ↥(structures V g) × ↥(Icc (0 : ℝ) 1) => (p.2, p.1))
      (continuous_snd.prodMk continuous_fst)
    set C := ((fun p : ↥(Icc (0 : ℝ) 1) × ↥(structures V g) => scale p.1.1 p.2.1) ∘
      fun p : ↥(structures V g) × ↥(Icc (0 : ℝ) 1) => (p.2, p.1)) ⁻¹' W
    have hout : ∀ F : ↥(structures V g),
        F ∈ (Prod.fst '' Cᶜ)ᶜ ↔ ∀ t ∈ Icc (0 : ℝ) 1, scale t F.1 ∈ W := fun F => by
      constructor
      · intro h t ht
        by_contra hn
        exact h ⟨(F, ⟨t, ht⟩), hn, rfl⟩
      · rintro h ⟨p, hp, rfl⟩
        exact hp (h p.2 p.2.2)
    have ho : IsOpen (Prod.fst '' Cᶜ)ᶜ :=
      (isClosedMap_fst_of_compactSpace _ (hW.preimage hΦ).isClosed_compl).isOpen_compl
    obtain ⟨W', hW', hW'eq⟩ := isOpen_induced_iff.1 ho
    refine ⟨W', hW', Set.ext fun F => ⟨fun hF => ⟨hF.1, ?_⟩, fun hF => ⟨hF.1, ?_⟩⟩⟩
    · exact (Set.ext_iff.1 hW'eq ⟨F, hF.1⟩).2 ((hout ⟨F, hF.1⟩).2 hF.2)
    · exact (hout ⟨F, hF.1⟩).1 ((Set.ext_iff.1 hW'eq ⟨F, hF.1⟩).1 hF.2)
  have hscale : ∀ F ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, scale t F ∈ U := fun F hF t ht =>
    ⟨scale_mem hV hg hF.1 ht, fun s hs => by
      rw [scale_scale hV hg hF.1 ht]
      exact hF.2 _ ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_, hcU⟩, ⟨⟨⟨fun p => ⟨scale (unitInterval.symm p.1).1 p.2.1,
    hscale _ p.2.2 _ (unitInterval.symm p.1).2⟩, ?_⟩, fun F => ?_, fun F => ?_⟩⟩⟩
  · exact ((continuous_scale hV hg).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk fun p => p.2.2.1))).subtype_mk _
  · refine Subtype.ext ?_
    show scale (unitInterval.symm 0).1 F.1 = F.1
    rw [unitInterval.symm_zero]
    exact scale_one hV hg F.2.1
  · refine Subtype.ext ?_
    show scale (unitInterval.symm 1).1 F.1 = _
    rw [unitInterval.symm_one]
    exact scale_zero _

omit hV hg in
/-- Every open set about the complex structure of a diagram with analytic data contains a
contractible open neighbourhood of it among the nearly symmetric structures of the diagram. -/
theorem exists_contractibleNeighbourhood {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
    {W : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)} (hW : IsOpen W)
    (hW0 : complexStructure D.SymProduct ∈ W) :
    ∃ U, U ⊆ W ∧
      (∃ W', IsOpen W' ∧ U = {F : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
        IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric F} ∩
          W') ∧
      complexStructure D.SymProduct ∈ U ∧ ContractibleSpace U := by
  obtain ⟨F₀, hd, hF₀⟩ := D.exists_isNearlySymmetric
  obtain ⟨U, hUW, ⟨W', hW', rfl⟩, hcU, hU⟩ :=
    exists_contractible_subset hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨F₀, hF₀⟩ hW hW0
  exact ⟨_, hUW, ⟨W', hW', congrArg (· ∩ W')
    (Set.ext fun F => ⟨fun h => ⟨hd, h⟩, fun h => h.2⟩)⟩, hcU, hU⟩

end FloerTheory.GenericPaths
