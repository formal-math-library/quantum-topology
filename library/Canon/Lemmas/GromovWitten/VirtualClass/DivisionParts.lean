/-
Converging differentials on marked domains of assembled maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FormLimit
import Canon.Lemmas.GromovWitten.VirtualClass.AssemblyFibres
import Canon.Lemmas.GromovWitten.VirtualClass.FibreVectors
import Canon.Lemmas.GromovWitten.VirtualClass.PullLimit

/-!
# Division by `z - z₀` on assembled maps

Let a differential with values in `f^* O(1)` be given by its quotient by `z - z₀`, on the domain of
an assembled map `f` that is marked by fibres.  On the curves at the vertices it is a multiple of
the quotient, and on a cover of degree `r` the product with `z ^ r - z₀`.  So differentials on
converging assembled maps converge when their quotients do.

## Main results

* `GromovWitten.FixedMaps.tendsToLineForm_division_symm`
-/

open Filter Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- The restriction to a part `Y` of a differential that is given by its quotient `η`. -/
theorem StableMap.IsFibreIso.divideForm_pullForm_symm {g n d : ℕ} {f : StableMap g n d}
    {C : StableNodalCurve g (n + 3 * d)} {q : Fin 3 → OnePoint ℂ} {z₀ : ℂ}
    {e : Biholomorph C.carrier f.curve.carrier} (he : f.IsFibreIso C q e) (h0 : q 0 = z₀)
    (η : poleForms C.node (C.mark '' zeroMarks n d)) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [RiemannSurface Y] {i : Y → f.curve.carrier}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) :
    divideForm (f.toFun ∘ i) z₀ (fun b => pullForm i
      (((he.division h0).symm η : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) b)) =
        pullForm (e.toEquiv.symm ∘ i) η := by
  have h1 : pullForm e.toEquiv (divideForm f.toFun z₀ ((he.division h0).symm η)) = η :=
    congrArg Subtype.val ((he.division h0).apply_symm_apply η)
  refine (divideForm_pullForm (ψ := f.toFun) (i := i) (fun _ => rfl) z₀ _).trans ?_
  rw [← h1]
  refine .trans ?_ (pullForm_comp (i := e.toEquiv) (e.mdifferentiable_invFun.comp hi)
    e.mdifferentiable_toFun (he.divideForm_mem h0 _).1)
  exact congrArg (pullForm · _) (funext fun x => (e.toEquiv.apply_symm_apply _).symm)

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {q : Fin 3 → OnePoint ℂ} {z₀ : ℂ}

/-- The restriction to the curve of a vertex of a differential that is given by its quotient. -/
theorem AssembledMap.vertexForm_division_symm (A : AssembledMap Γ m)
    {B : StableNodalCurve g (h + n + 3 * d)} {E : Biholomorph B.carrier A.map.curve.carrier}
    (hE : A.map.IsFibreIso B q E) (h0 : q 0 = z₀)
    (η : poleForms B.node (B.mark '' StableMap.zeroMarks (h + n) d)) {v : Fin a ⊕ Fin b}
    (hv : ¬ IsPoint Γ m v) :
    (A.isAssembly.vertexForm 1 hv ((hE.division h0).symm η) : atlas ℂ (A.part v).carrier → ℂ → ℂ) =
      frameSub z₀ v.isRight (endPoint v.isRight) • pullForm (E.toEquiv.symm ∘ A.curve v) η := by
  obtain ⟨h1, -, h2⟩ := A.isAssembly.curve v hv
  have h3 : endPoint v.isRight ≠ z₀ :=
    h0 ▸ A.isAssembly.endPoint_ne_of_finite (hE.fibre 0 ▸ finite_range _) hv
  rw [← hE.divideForm_pullForm_symm h0 η h1, A.isAssembly.coe_vertexForm]
  generalize (hE.division h0).symm η = θ
  funext e z
  have h4 : (A.map.toFun ∘ A.curve v) (e.1.symm z) = endPoint v.isRight := h2 _
  change _ = frameSub z₀ v.isRight (endPoint v.isRight) *
    ((A.map.toFun ∘ A.curve v) (e.1.symm z)).elim _ _
  rw [h4]
  generalize v.isRight = b at h3 ⊢
  cases b
  · have h5 : (0 : ℂ) - z₀ ≠ 0 := sub_ne_zero.2 fun h => h3 (congrArg _ h)
    exact (mul_div_cancel₀ _ h5).symm
  · have h5 : frameSub z₀ true (endPoint true) = 1 := by
      simp [frameSub, endPoint, chartInfty_apply]
    exact (h5 ▸ one_mul _).symm

/-- The restriction to a cover of a differential that is given by its quotient. -/
theorem AssembledMap.pullForm_cover_division_symm (A : AssembledMap Γ m)
    {B : StableNodalCurve g (h + n + 3 * d)} {E : Biholomorph B.carrier A.map.curve.carrier}
    (hE : A.map.IsFibreIso B q E) (h0 : q 0 = z₀)
    (η : poleForms B.node (B.mark '' StableMap.zeroMarks (h + n) d)) (i : Fin e) {z : ℂ}
    (hz : A.map.toFun (A.cover i z) ≠ z₀) :
    pullForm (A.cover i) (((hE.division h0).symm η : Bool → atlas ℂ A.map.curve.carrier → ℂ → ℂ)
      false) ⟨chartZero, chartZero_mem_atlas⟩ z = (z ^ (Γ.degree i : ℕ) - z₀) *
        pullForm (E.toEquiv.symm ∘ A.cover i) η ⟨chartZero, chartZero_mem_atlas⟩ z := by
  obtain ⟨h1, -, h2⟩ := A.isAssembly.cover i
  have h3 : (A.map.toFun ∘ A.cover i) (chartZero.symm z) = (z ^ (Γ.degree i : ℕ) : ℂ) := by
    rw [chartZero_symm_apply]
    exact h2 z
  have h4 : z ^ (Γ.degree i : ℕ) - z₀ ≠ 0 := sub_ne_zero.2 fun h => hz ((h2 z).trans (congrArg _ h))
  rw [← hE.divideForm_pullForm_symm h0 η h1]
  change _ = _ * ((A.map.toFun ∘ A.cover i) (chartZero.symm z)).elim _ _
  rw [h3]
  exact (mul_div_cancel₀ _ h4).symm

variable {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
  {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
  {B₀ : StableNodalCurve g (h + n + 3 * d)} {B : ℕ → StableNodalCurve g (h + n + 3 * d)}
  {E₀ : Biholomorph B₀.carrier A.map.curve.carrier}
  {E : ∀ k, Biholomorph (B k).carrier (D k).map.curve.carrier} {H : ∀ k, B₀.carrier → (B k).carrier}

/-- **Differentials on converging assembled maps converge** when their quotients by `z - z₀` do so
on the domains marked by fibres. -/
theorem tendsToLineForm_division_symm (h0 : q 0 = z₀)
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v))
    (hE₀ : A.map.IsFibreIso B₀ q E₀) (hE : ∀ k, (D k).map.IsFibreIso (B k) q (E k))
    (hc : ∀ k v, ¬ IsPoint Γ m v → ∀ x,
      (E k).toEquiv (H k (E₀.toEquiv.symm (A.curve v x))) = (D k).curve v (φ v k x))
    (hj : ∀ k i z, (E k).toEquiv (H k (E₀.toEquiv.symm (A.cover i z))) = (D k).cover i z)
    {η : ∀ k, poleForms (B k).node ((B k).mark '' StableMap.zeroMarks (h + n) d)}
    {η₀ : poleForms B₀.node (B₀.mark '' StableMap.zeroMarks (h + n) d)}
    (hη : TendsToForm atTop H (range (specialPoint B₀))
      (fun k => (η k : atlas ℂ (B k).carrier → ℂ → ℂ)) η₀) :
    TendsToLineForm φ (fun k => ((hE k).division h0).symm (η k)) ((hE₀.division h0).symm η₀) := by
  refine ⟨fun v hv => ?_, fun i z hz => ?_⟩
  · have hv' (A : AssembledMap Γ m) {C : StableNodalCurve g (h + n + 3 * d)}
        (E : Biholomorph C.carrier A.map.curve.carrier) :
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E.toEquiv.symm ∘ A.curve v) ∧
          IsOpenEmbedding (E.toEquiv.symm ∘ A.curve v) :=
      ⟨E.mdifferentiable_invFun.comp (A.isAssembly.curve v hv).1,
        (biholHomeomorph E).symm.isOpenEmbedding.comp (A.isAssembly.curve v hv).2.1⟩
    have := nonempty_carrier (A.part v)
    have := fun k => nonempty_carrier ((D k).part v)
    have h1 := (hη.pullForm (h := φ v) (hv' A E₀).1 (hv' A E₀).2 (fun k => (hv' (D k) (E k)).1)
      (fun k => (hv' (D k) (E k)).2) fun k x => (Equiv.eq_symm_apply _).2 (hc k v hv x)).smul
        (c := fun _ => frameSub z₀ v.isRight (endPoint v.isRight)) tendsto_const_nhds
    refine tendsToForm_of_tendsToVector (S := endMarks Γ m v _) (hφ v)
      (θ := fun k => (D k).isAssembly.vertexForm 1 hv (((hE k).division h0).symm (η k)))
      (θ₀ := A.isAssembly.vertexForm 1 hv ((hE₀.division h0).symm η₀))
      (tendsToVector_of_tendsToForm (hφ v)
        ((finite_range (specialPoint B₀)).preimage (hv' A E₀).2.injective.injOn) ?_)
    simp only [AssembledMap.vertexForm_division_symm]
    exact h1
  · have hi (A : AssembledMap Γ m) {C : StableNodalCurve g (h + n + 3 * d)}
        (E : Biholomorph C.carrier A.map.curve.carrier) :
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E.toEquiv.symm ∘ A.cover i) ∧
          IsOpenEmbedding (E.toEquiv.symm ∘ A.cover i) :=
      ⟨E.mdifferentiable_invFun.comp (A.isAssembly.cover i).1,
        (biholHomeomorph E).symm.isOpenEmbedding.comp (A.isAssembly.cover i).2.1⟩
    have hU {A : AssembledMap Γ m} {C : StableNodalCurve g (h + n + 3 * d)}
        {E : Biholomorph C.carrier A.map.curve.carrier}
        (η : poleForms C.node (C.mark '' StableMap.zeroMarks (h + n) d)) :=
      pullForm_mem_formsOn (hi A E).2 (hi A E).1 (((finite_range _).union (finite_range _)).union
        ((toFinite _).image _)).isClosed.isOpen_compl η.2.1
    have h1 := hη.pullForm (h := fun _ => id) (hi A E₀).1 (hi A E₀).2 (fun k => (hi (D k) (E k)).1)
      (fun k => (hi (D k) (E k)).2) fun k z => (Equiv.eq_symm_apply _).2 (hj k i z)
    have hfib : ((fun w : ℂ => A.cover i w) ⁻¹' (A.map.toFun ⁻¹' {q 0})).Finite :=
      (hE₀.fibre 0 ▸ finite_range _).preimage
        ((A.isAssembly.cover i).2.1.injective.comp OnePoint.coe_injective).injOn
    refine tendsto_pullForm_cover (tendsto_coeff_formPolynomial (hfib.union
      ((finite_range (specialPoint B₀)).preimage
        ((hi A E₀).2.injective.comp OnePoint.coe_injective).injOn)) fun w _ hwS => ?_) hz
    obtain ⟨h2, h3⟩ := not_or.1 hwS
    have h4 (A : AssembledMap Γ m) : A.map.toFun (A.cover i w) = (w ^ (Γ.degree i : ℕ) : ℂ) :=
      (A.isAssembly.cover i).2.2 w
    have h5 (A' : AssembledMap Γ m) : A'.map.toFun (A'.cover i w) ≠ z₀ := fun h =>
      h2 ((h4 A).trans ((h4 A').symm.trans (h.trans h0.symm)))
    simp only [AssembledMap.pullForm_cover_division_symm _ _ _ _ _ (h5 _)]
    exact (h1.tendsto_apply (fun k => hU (η k)) (hU η₀) ⟨chartZero, chartZero_mem_atlas⟩
      (by rw [chartZero_target]; trivial) (by rwa [chartZero_symm_apply])).const_mul _

end GromovWitten.FixedMaps
