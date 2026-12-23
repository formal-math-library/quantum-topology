/-
Hitchin's operators are natural under the mapping class group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Lift
import Canon.Lemmas.FurtherNotions.ExplicitFormula.HeatLaws

/-!
# Naturality of Hitchin's operators

The lift of a mapping class `α` to the line bundle carries the operator of the heat equation along
the moved path to an operator with the same properties along the path.  So where the moduli space is
rigid the two differ by a scalar on holomorphic sections.

## Main result

* `FurtherTheory.Faithful.exists_operator_lift_eq`
-/

open FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {α : SurfaceGroupExtension.centreAut g}

/-- The differential of the action of a mapping class is bijective. -/
theorem bijective_dPrecomp (α : SurfaceGroupExtension.centreAut g) (m : irreducibleModuli g n d) :
    Function.Bijective (dPrecomp Q α m) := by
  let := Q.charted
  let := Q.isManifold
  have hα : ∀ α : SurfaceGroupExtension.centreAut g,
      MDifferentiable (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n))
        (precompModuli α : irreducibleModuli g n d → irreducibleModuli g n d) := fun α =>
    (IsModuliAtlas.contMDiff_precompModuli Q.smooth_iff
      (two_pos.trans_le Q.two_le_genus) α).mdifferentiable (by simp)
  have h := mfderiv_comp m (hα α⁻¹ _) (hα α m)
  rw [show precompModuli α⁻¹ ∘ precompModuli α = id from funext fun m => Subtype.ext (by
    show (α⁻¹)⁻¹ • α⁻¹ • m.1 = m.1
    rw [inv_smul_smul]), mfderiv_id] at h
  have hi : Function.Injective (dPrecomp Q α m) :=
    Function.LeftInverse.injective (g := dPrecomp Q α⁻¹ (precompModuli α m))
      fun X => (DFunLike.congr_fun h X).symm
  exact ⟨hi, LinearMap.injective_iff_surjective.1
    (show Function.Injective (dPrecomp Q α m).toLinearMap from hi)⟩

/-- The mapping classes carry the variation of the complex structure along a path to that along
the moved path. -/
theorem dPrecomp_variation
    (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ) (m : irreducibleModuli g n d) X,
      DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (hc' : IsSmoothMarkingCurve fun τ => (c τ).comp α.1.toMonoidHom) (t : ℝ)
    (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    dPrecomp Q α m (Q.complexStructureVariation c hc t m X) =
      Q.complexStructureVariation _ hc' t (precompModuli α m) (dPrecomp Q α m X) := by
  have h := ((dPrecomp Q α m).hasFDerivAt.comp_hasDerivAt t (hJ c hc t m X).hasDerivAt).deriv
  refine h.symm.trans (congrArg (fun F : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n)) => deriv F t)
    (funext fun τ => ?_))
  exact dPrecomp_complexStructure Q α (hc.1 τ) (hc'.1 τ) m X

/-- The differential of a function composed with the action of a mapping class. -/
theorem dFunction_comp_precompModuli {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
    (α : SurfaceGroupExtension.centreAut g) (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.dFunction (f ∘ precompModuli α) m X =
      Q.dFunction f (precompModuli α m) (dPrecomp Q α m X) := by
  let := Q.charted
  let := Q.isManifold
  exact congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => A X)
    (mfderiv_comp m (hf.mdifferentiable (by simp) _) ((IsModuliAtlas.contMDiff_precompModuli
      Q.smooth_iff (two_pos.trans_le Q.two_le_genus) α).mdifferentiable (by simp) m))

/-- The differential of the lift of a mapping class is onto. -/
theorem surjective_mfderiv_restrict_symm (Ψ : Q.BundleLift fun m m' => m' = α • m)
    (p : IrrTotal Q) (w : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    ∃ v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
      mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict.symm p v = w := by
  have h := mfderiv_comp (I' := 𝓡 (moduliDim g n + 1)) p
    (Ψ.contMDiff_restrict.mdifferentiableAt (by simp) (x := Ψ.restrict.symm p))
    (Ψ.contMDiff_restrict_symm.mdifferentiableAt (by simp) (x := p))
  rw [show Ψ.restrict ∘ Ψ.restrict.symm = id from funext Ψ.restrict.apply_symm_apply,
    mfderiv_id] at h
  let A : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
    mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict.symm p
  let B : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
    mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict (Ψ.restrict.symm p)
  have hi : Function.Injective A.toLinearMap :=
    Function.LeftInverse.injective (g := B) fun X => (DFunLike.congr_fun h X).symm
  exact LinearMap.injective_iff_surjective.1 hi w

/-- The covariant derivative of a section moved by the lift of a mapping class. -/
theorem cov_comp_restrict_symm (Ψ : Q.BundleLift fun m m' => m' = α • m) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) (p : IrrTotal Q)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (s ∘ Ψ.restrict.symm) p v = Q.cov k s (Ψ.restrict.symm p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict.symm p v) :=
  cov_comp_restrict (symmLift (R' := fun a b => a = α • b) (fun _ _ h => h) Ψ) hs p v

section Holomorphic

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
  (hh' : IsTeichmullerPoint (h.comp α.1.toMonoidHom))
  (Ψ : Q.BundleLift fun m m' => m' = α • m) {s : IrrTotal Q → ℂ}

/-- A section moved by the lift of a mapping class is holomorphic for `h` where the section is
holomorphic for `h ∘ α`. -/
theorem isHolomorphicAt_comp_symm_iff (hs : s ∈ Q.smoothSections k) (p : IrrTotal Q) :
    Q.IsHolomorphicAt h hh k (s ∘ Ψ.restrict.symm) p ↔
      Q.IsHolomorphicAt _ hh' k s (Ψ.restrict.symm p) := by
  constructor
  · intro H v' w' hw
    obtain ⟨v, rfl⟩ := surjective_mfderiv_restrict_symm Ψ p v'
    obtain ⟨w, rfl⟩ := surjective_mfderiv_restrict_symm Ψ p w'
    rw [dproj_restrict_symm, dproj_restrict_symm, projIrr_restrict_symm,
      ← dPrecomp_complexStructure Q α hh hh'] at hw
    have e := H v w ((bijective_dPrecomp α _).1 hw)
    change Q.cov k _ p w = Complex.I * Q.cov k _ p v at e
    rwa [cov_comp_restrict_symm Ψ hs, cov_comp_restrict_symm Ψ hs] at e
  · intro H v w hw
    change Q.cov k _ p w = Complex.I * Q.cov k _ p v
    rw [cov_comp_restrict_symm Ψ hs, cov_comp_restrict_symm Ψ hs]
    exact H _ _ (complexStructure_lift Q Ψ hh hh' p v w hw)

/-- **The lifts of the mapping classes carry the Verlinde spaces** to one another. -/
theorem comp_symm_mem_verlindeFibre_iff :
    s ∘ Ψ.restrict.symm ∈ Q.verlindeFibre k h hh ↔ s ∈ Q.verlindeFibre k _ hh' := by
  have hs : s ∘ Ψ.restrict.symm ∈ Q.smoothSections k ↔ s ∈ Q.smoothSections k :=
    ⟨fun hs => by
      have := comp_restrict_mem_smoothSections Ψ hs
      rwa [Function.comp_assoc, show Ψ.restrict.symm ∘ Ψ.restrict = id from
        funext Ψ.restrict.symm_apply_apply] at this,
      comp_restrict_mem_smoothSections (symmLift (R' := fun a b => a = α • b) (fun _ _ h => h) Ψ)⟩
  constructor
  · rintro ⟨h1, h2, F, hF, hFs⟩
    refine ⟨hs.1 h1, fun q => ?_, F ∘ Ψ.toHomeomorph, hF.comp Ψ.toHomeomorph.continuous,
      fun q => ?_⟩
    · have := (isHolomorphicAt_comp_symm_iff hh hh' Ψ (hs.1 h1) _).1 (h2 (Ψ.restrict q))
      rwa [Equiv.symm_apply_apply] at this
    · show F (Ψ.toHomeomorph q.1) = s q
      rw [← Ψ.restrict_apply, hFs, Function.comp_apply, Equiv.symm_apply_apply]
  · rintro ⟨h1, h2, F, hF, hFs⟩
    refine ⟨hs.2 h1, fun q => (isHolomorphicAt_comp_symm_iff hh hh' Ψ h1 _).2 (h2 _),
      F ∘ Ψ.toHomeomorph.symm, hF.comp Ψ.toHomeomorph.symm.continuous, fun q => ?_⟩
    refine Eq.trans (congrArg F (Ψ.toHomeomorph.injective ?_)) (hFs _)
    rw [← Ψ.restrict_apply, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]

end Holomorphic

/-- Two solutions of the deformation equation for one section differ by a holomorphic one. -/
theorem isHolomorphicAt_sub_of_deformation {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {J' : EuclideanSpace ℝ (Fin (moduliDim g n)) →
      EuclideanSpace ℝ (Fin (moduliDim g n))} {D : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) → ℂ}
    {T T' : IrrTotal Q → ℂ} (hT : T ∈ Q.smoothSections k) (hT' : T' ∈ Q.smoothSections k)
    {p : IrrTotal Q}
    (H : SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p)) J' D
      (Q.cov k T p))
    (H' : SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p)) J' D
      (Q.cov k T' p)) : Q.IsHolomorphicAt h hh k (T - T') p := fun v w hw => by
  obtain ⟨w', hw'⟩ : ∃ w', Q.dproj p w' = J' (Q.dproj p v) := Q.surjective_mfderiv_proj p _
  change Q.cov k _ p w = Complex.I * Q.cov k _ p v
  rw [cov_sub hT hT', cov_sub hT hT']
  linear_combination H v w w' hw hw' - H' v w w' hw hw'

section Operator

variable (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ) (m : irreducibleModuli g n d) X,
    DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
  (Ψ : Q.BundleLift fun m m' => m' = α • m)
  {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
  (hc' : IsSmoothMarkingCurve fun τ => (c τ).comp α.1.toMonoidHom) (t : ℝ)

include hJ in
/-- The lift of a mapping class carries solutions of the deformation equation to solutions. -/
theorem deformation_comp_symm {s T : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (hT : T ∈ Q.smoothSections k) {p : IrrTotal Q}
    (H : SatisfiesDeformationEquation (Q.dproj (Ψ.restrict.symm p))
      (Q.complexStructure _ (hc'.1 t) (Q.projIrr (Ψ.restrict.symm p)))
      (Q.complexStructureVariation _ hc' t (Q.projIrr (Ψ.restrict.symm p)))
      (Q.cov k s (Ψ.restrict.symm p)) (Q.cov k T (Ψ.restrict.symm p))) :
    SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.complexStructureVariation c hc t (Q.projIrr p)) (Q.cov k (s ∘ Ψ.restrict.symm) p)
      (Q.cov k (T ∘ Ψ.restrict.symm) p) := fun v w w' hw hw' => by
  simp only [cov_comp_restrict_symm Ψ hs, cov_comp_restrict_symm Ψ hT]
  refine H _ _ _ (complexStructure_lift Q Ψ (hc.1 t) (hc'.1 t) p v w hw) ?_
  rw [dproj_restrict_symm, dproj_restrict_symm, projIrr_restrict_symm, hw']
  exact dPrecomp_variation hJ hc hc' t _ _

variable (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
  (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ))

/-- The operator of the moved path, moved back by the lift of a mapping class, minus that of the
path. -/
def operatorDefect (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (t : ℝ) :
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ) :=
  LinearMap.funLeft ℂ ℂ Ψ.restrict.symm ∘ₗ u ((c t).comp α.1.toMonoidHom)
    (markingVelocity (fun τ => (c τ).comp α.1.toMonoidHom) t) ∘ₗ LinearMap.funLeft ℂ ℂ Ψ.restrict -
    u (c t) (markingVelocity c t)

variable {u} (hu : HasHeatLaws Q k u)

include hu hc hc'

/-- The defect keeps smooth sections. -/
theorem operatorDefect_mem_smoothSections {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    operatorDefect Ψ u c t s ∈ Q.smoothSections k :=
  sub_mem (comp_restrict_mem_smoothSections (symmLift (R' := fun a b => a = α • b)
    (fun _ _ h => h) Ψ) (hu.mem_smoothSections _ hc' t _ (comp_restrict_mem_smoothSections Ψ hs)))
    (hu.mem_smoothSections c hc t s hs)

include hJ in
/-- The defect keeps sections holomorphic on open sets. -/
theorem operatorDefect_mem_holomorphicOn {U : Set (IrrTotal Q)} (hU : IsOpen U)
    {s : IrrTotal Q → ℂ} (hs : s ∈ holomorphicOn Q k (c t) (hc.1 t) U) :
    operatorDefect Ψ u c t s ∈ holomorphicOn Q k (c t) (hc.1 t) U := by
  refine ⟨operatorDefect_mem_smoothSections Ψ hc hc' t hu hs.1, fun p hp => ?_⟩
  have hs' := comp_restrict_mem_smoothSections Ψ hs.1
  have hT := hu.mem_smoothSections _ hc' t _ hs'
  have e : (s ∘ Ψ.restrict) ∘ Ψ.restrict.symm = s := funext fun q =>
    congrArg s (Ψ.restrict.apply_symm_apply q)
  have h1 := deformation_comp_symm hJ Ψ hc hc' t hs' hT (p := p)
    (hu.solves_locally _ hc' t _ hs' (Ψ.restrict ⁻¹' U)
      (hU.preimage Ψ.contMDiff_restrict.continuous) (fun q hq => by
        rw [← Ψ.restrict.symm_apply_apply q]
        exact (isHolomorphicAt_comp_symm_iff (hc.1 t) (hc'.1 t) Ψ hs' _).1
          (e.symm ▸ hs.2 _ hq)) _ (by rwa [Set.mem_preimage, Equiv.apply_symm_apply]))
  rw [e] at h1
  exact isHolomorphicAt_sub_of_deformation
    (comp_restrict_mem_smoothSections (symmLift (R' := fun a b => a = α • b) (fun _ _ h => h) Ψ) hT)
    (hu.mem_smoothSections c hc t s hs.1) h1 (hu.solves_locally c hc t s hs.1 U hU hs.2 p hp)

include hJ in
/-- The defect keeps the Verlinde space. -/
theorem operatorDefect_mem_verlindeFibre {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre k (c t) (hc.1 t)) :
    operatorDefect Ψ u c t s ∈ Q.verlindeFibre k (c t) (hc.1 t) := by
  have h1 := operatorDefect_mem_holomorphicOn hJ Ψ hc hc' t hu isOpen_univ
    (⟨hs.1, fun q _ => hs.2.1 q⟩ : s ∈ holomorphicOn Q k (c t) (hc.1 t) Set.univ)
  have e : (s ∘ Ψ.restrict) ∘ Ψ.restrict.symm = s := funext fun q =>
    congrArg s (Ψ.restrict.apply_symm_apply q)
  obtain ⟨F, hF, hFs⟩ := hu.continuous_extension _ hc' t (s ∘ Ψ.restrict)
    ((comp_symm_mem_verlindeFibre_iff (hc.1 t) (hc'.1 t) Ψ).1 (e.symm ▸ hs))
  obtain ⟨G, hG, hGs⟩ := hu.continuous_extension c hc t s hs
  refine ⟨h1.1, fun q => h1.2 q trivial, F ∘ Ψ.toHomeomorph.symm - G,
    (hF.comp Ψ.toHomeomorph.symm.continuous).sub hG, fun q => ?_⟩
  refine congrArg₂ (· - ·) (Eq.trans (congrArg F (Ψ.toHomeomorph.injective ?_)) (hFs _)) (hGs q)
  rw [← Ψ.restrict_apply, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The defect commutes with the twists. -/
theorem operatorDefect_comp_twist {χ : Fin g × Fin 2 → ZMod n}
    (Ψ' : Q.BundleLift (QuantumModuli.IsTwist χ)) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) :
    operatorDefect Ψ u c t (s ∘ Ψ'.restrict) = operatorDefect Ψ u c t s ∘ Ψ'.restrict := by
  obtain ⟨χ', Ψ'', h⟩ := exists_conjTwist Ψ Ψ'
  have e := hu.commutesWithTwists _ hc' t χ' Ψ'' _ (comp_restrict_mem_smoothSections Ψ hs)
  have e1 : (s ∘ Ψ.restrict) ∘ Ψ''.restrict = (s ∘ Ψ'.restrict) ∘ Ψ.restrict := funext fun q => by
    simp only [Function.comp_apply, h, Equiv.apply_symm_apply]
  rw [e1] at e
  funext p
  have e2 := congrFun e (Ψ.restrict.symm p)
  have e3 := congrFun (hu.commutesWithTwists c hc t χ Ψ' s hs) p
  rw [Function.comp_apply, h, Equiv.apply_symm_apply] at e2
  exact congrArg₂ (· - ·) e2 e3

include hJ in
/-- The defect has order at most one. -/
theorem operatorDefect_sq_mul {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f) {p : IrrTotal Q}
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))} (hfp : f (Q.projIrr p) = 0)
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) :
    operatorDefect Ψ u c t (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p = 0 := by
  have hα : Q.IsSmoothFunction (f ∘ precompModuli α⁻¹) := by
    let := Q.charted
    let := Q.isManifold
    exact ContMDiff.comp hf (IsModuliAtlas.contMDiff_precompModuli Q.smooth_iff
      (two_pos.trans_le Q.two_le_genus) α⁻¹)
  have hi : ∀ m : irreducibleModuli g n d, precompModuli α⁻¹ (precompModuli α m) = m := fun m =>
    Subtype.ext (by
      show (α⁻¹)⁻¹ • α⁻¹ • m.1 = m.1
      rw [inv_smul_smul])
  have hR : ∀ q, Q.projIrr (Ψ.restrict q) = precompModuli α⁻¹ (Q.projIrr q) := fun q => by
    rw [← hi (Q.projIrr (Ψ.restrict q)), ← projIrr_restrict_symm Q Ψ, Equiv.symm_apply_apply]
  have e : (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) ∘ Ψ.restrict =
      fun q => ((f ∘ precompModuli α⁻¹) (Q.projIrr q) ^ 2 : ℝ) * (s ∘ Ψ.restrict) q :=
    funext fun q => by simp only [Function.comp_apply, hR]
  have h1 := (hu.symbol _ hc' t).2 _ (comp_restrict_mem_smoothSections Ψ hs) _ hα
    (Ψ.restrict.symm p) (dPrecomp Q α (Q.projIrr p) X)
    (by rw [Function.comp_apply, projIrr_restrict_symm, hi, hfp]) fun Y => by
      rw [projIrr_restrict_symm]
      obtain ⟨Y, rfl⟩ := (bijective_dPrecomp (Q := Q) α (Q.projIrr p)).2 Y
      rw [← dFunction_comp_precompModuli hα, Function.comp_assoc,
        show precompModuli α⁻¹ ∘ precompModuli α = id from funext hi, Function.comp_id, ← hX]
      exact congrArg _ (form_dPrecomp Q α _ X Y)
  have h2 := (hu.symbol c hc t).2 s hs f hf p X hfp hX
  refine sub_eq_zero.2 (Eq.trans ?_ h2.symm)
  refine Eq.trans (congrFun (congrArg _ e) (Ψ.restrict.symm p)) (h1.trans ?_)
  beta_reduce
  rw [Function.comp_apply, Equiv.apply_symm_apply, projIrr_restrict_symm]
  have hη : ∀ Y Z, Q.curvatureForm (precompModuli α (Q.projIrr p)) (dPrecomp Q α _ Y)
      (dPrecomp Q α _ Z) = Q.curvatureForm (Q.projIrr p) Y Z := fun Y Z =>
    congrArg _ (form_dPrecomp Q α _ Y Z)
  refine congrArg (· * s p) ?_
  simp only [hitchinSymbolValue, hitchinTensorValue]
  rw [← dPrecomp_variation hJ hc hc', ← dPrecomp_complexStructure Q α (hc.1 t) (hc'.1 t), hη, hη]

end Operator

/-- **Naturality of Hitchin's operators**: where the moduli space is rigid, the lift of a mapping
class carries the operator of the heat equation along the moved path to that along the path, up to a
scalar on holomorphic sections. -/
theorem exists_operator_lift_eq (hR : IsRigid Q k)
    (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ) (m : irreducibleModuli g n d) X,
      DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu : HasHeatLaws Q k u)
    (Ψ : Q.BundleLift fun m m' => m' = α • m)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (hc' : IsSmoothMarkingCurve fun τ => (c τ).comp α.1.toMonoidHom) (t : ℝ) :
    ∃ b : ℂ, ∀ s ∈ Q.verlindeFibre k ((c t).comp α.1.toMonoidHom) (hc'.1 t), ∀ p,
      u ((c t).comp α.1.toMonoidHom) (markingVelocity (fun τ => (c τ).comp α.1.toMonoidHom) t) s
          (Ψ.restrict.symm p) =
        u (c t) (markingVelocity c t) (s ∘ Ψ.restrict.symm) p + b * s (Ψ.restrict.symm p) := by
  obtain ⟨b, hb⟩ := hR (c t) (hc.1 t) (operatorDefect Ψ u c t)
    (fun s hs => operatorDefect_mem_verlindeFibre hJ Ψ hc hc' t hu hs)
    (fun U hU s hs => operatorDefect_mem_holomorphicOn hJ Ψ hc hc' t hu hU hs)
    (fun χ Ψ' s hs => operatorDefect_comp_twist Ψ hc hc' t hu Ψ' hs)
    fun s hs f hf p X hfp hX => operatorDefect_sq_mul hJ Ψ hc hc' t hu hs hf hfp hX
  refine ⟨b, fun s hs p => ?_⟩
  have h := congrFun (hb _ ((comp_symm_mem_verlindeFibre_iff (hc.1 t) (hc'.1 t) Ψ).2 hs)) p
  have e : (s ∘ Ψ.restrict.symm) ∘ Ψ.restrict = s := funext fun q =>
    congrArg s (Ψ.restrict.symm_apply_apply q)
  have h' : u ((c t).comp α.1.toMonoidHom) (markingVelocity (fun τ => (c τ).comp α.1.toMonoidHom) t)
      ((s ∘ Ψ.restrict.symm) ∘ Ψ.restrict) (Ψ.restrict.symm p) -
      u (c t) (markingVelocity c t) (s ∘ Ψ.restrict.symm) p = b * s (Ψ.restrict.symm p) := h
  rw [e] at h'
  rw [← h', add_sub_cancel]

end FurtherTheory.Faithful
