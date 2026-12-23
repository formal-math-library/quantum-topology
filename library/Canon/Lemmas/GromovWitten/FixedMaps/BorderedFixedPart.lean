/-
The part of the deformation complex of a stable map with discs that the circle fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedDomain
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedSections
import Canon.Lemmas.GromovWitten.FixedMaps.DiscDifferential
import Canon.Lemmas.GromovWitten.FixedMaps.VirtualTangent

/-!
# The deformations of a map with discs that the circle fixes

Let `u : (Σ, ∂Σ) → (X, L)` be a stable map to the resolved conifold and the brane of a torus knot
that the circle fixes.  The tangent space `T¹` and the obstruction space `T²` of the space of stable
maps at `u` are given by the exact sequence
`0 → Aut Σ → H⁰(Σ) → T¹ → Def Σ → H¹(Σ) → T² → 0`,
in which `H⁰(Σ)` and `H¹(Σ)` are the cohomology groups of the sheaf of the sections of `u^*TX` with
boundary values tangent to `L`.  The circle acts on this sequence.  We describe the part that it
fixes.

The map of `Aut Σ`, the differential of `u`, is bijective there.  The deformations of `Σ` are those
of the curves at the vertices of the graph of `u`, on which `u` is constant, and a space `N`.  The
former are the tangent vectors of the space `F` of the fixed maps.  The latter consists of the
smoothings of nodes at discs that the circle fixes, and mostly is `0`.  So in weight `0` the virtual
tangent space `T¹ - T²` is `TF + N - H¹(Σ)`.

## Main definitions

* `GromovWitten.FixedMaps.joinDifferential`: the map `Aut Σ → H⁰(Σ)`.
* `GromovWitten.FixedMaps.NaturalRepresentation.discSmoothings`: the smoothings of the nodes at the
  discs.

## Main results

* `GromovWitten.FixedMaps.joinTangent_weight_zero`: the virtual tangent space in weight `0`.
-/

open Complex Function GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane RiemannSurface Set
open StableMappingClass.Moduli (toNodalCurve)

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-! ### The closed part -/

namespace AssembledMap

variable (A : AssembledMap Γ m) {t : ℂ} {α : Fin 3 → ℂ}

/-- A line bundle of negative degree has no section that the torus fixes. -/
theorem section_eq_zero {l : ℤ} (hl : l < 0) {w : ℂ}
    (hw : ∀ v : Fin a ⊕ Fin b, frameWeight t w l v.isRight ≠ 0)
    {σ : lineSections A.map.curve.node A.map.toFun l}
    (hσ : sectionAction A.map.mdifferentiable (A.isTorusField t) w l σ = 0) : σ = 0 := by
  obtain he | ⟨⟨k⟩⟩ := isEmpty_or_nonempty (Fin e)
  · refine A.isAssembly.eq_zero_of_section (fun v => ?_) isEmptyElim
    have h1 := A.isAssembly.sectionValue_sectionAction (A.isTorusField t) w σ v
    rw [hσ, map_zero, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left (hw v)
  · exact Subtype.ext ((Submodule.eq_bot_iff _).1 (A.isAssembly.lineSections_eq_bot hl k) σ σ.2)

/-- **The differential of a fixed stable map** is bijective on the parts that the torus fixes. -/
theorem bijOn_differential (ht : t ≠ 0) (h0 : α 0 = t)
    (hα : ∀ (v : Fin a ⊕ Fin b) i, conifoldWeight t α v i ≠ 0) : BijOn (A.differential t α)
      (LinearMap.ker ((NaturalRepresentation.automorphisms Γ m t).action A))
      (LinearMap.ker ((NaturalRepresentation.tangentSections Γ m t α).action A)) := by
  subst h0
  have h0 (i : Fin 3) (hi : i ≠ 0)
      {σ : (NaturalRepresentation.tangentSections Γ m (α 0) α).space A}
      (hσ : (NaturalRepresentation.tangentSections Γ m (α 0) α).action A σ = 0) : σ i = 0 :=
    A.section_eq_zero (by revert hi; fin_cases i <;> decide) (fun v => hα v i) (congrFun hσ i)
  have h4 (v i) (hi : i ≠ 0) : A.differential (α 0) α v i = 0 := Pi.single_eq_of_ne hi _
  obtain ⟨h1, h2, h3⟩ := A.isAssembly.bijOn_mapDifferential ht (A.isTorusField _) (A.isRotation _)
  refine ⟨fun v hv => funext fun i => ?_, fun v hv w hw h => h2 hv hw (congrFun h 0),
    fun σ hσ => ?_⟩
  · obtain rfl | hi := eq_or_ne i 0
    · exact h1 hv
    · exact (congrArg (sectionAction A.map.mdifferentiable (A.isTorusField _) _ _)
        (h4 v i hi)).trans (map_zero _)
  · obtain ⟨v, hv, h⟩ := h3 (congrFun hσ 0)
    refine ⟨v, hv, funext fun i => ?_⟩
    obtain rfl | hi := eq_or_ne i 0
    exacts [h, (h4 v i hi).trans (h0 i hi hσ).symm]

/-- The differential of a map sends the vector fields that vanish at a marked point to sections that
do so. -/
theorem differential_apply_mark (t : ℂ) (α : Fin 3 → ℂ)
    (v : (NaturalRepresentation.automorphisms Γ m t).space A) (i : Fin 3) (y : Fin (h + n)) :
    (A.differential t α v i).1 false (A.map.curve.mark y) = 0 := by
  obtain rfl | hi := eq_or_ne i 0
  · exact indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (v.2.2 _ (.inr ⟨y, rfl⟩)) _
  · have h1 : A.differential t α v i = 0 := Pi.single_eq_of_ne hi _
    rw [h1]
    rfl

end AssembledMap

/-! ### The discs -/

section

variable {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ)

/-- A vector field that vanishes at the centre of a disc moves the disc, but not its centre. -/
theorem centreValue_discDifferential (v : domainH0 True) :
    centreValue P Q μ ⟨(discDifferential μ hP hQ ε True v).1,
      (discDifferential μ hP hQ ε True v).2.1⟩ = 0 := by
  obtain ⟨F, hF, hv, h0⟩ := v.2.1
  have h1 := differentiable_deriv_discMap P Q μ
  refine (centreValue_eq (hF.smul h1.differentiableOn) fun t ht =>
    congrArg (· • _) (hv ht)).trans ?_
  exact (congrArg (· • deriv (discMap P Q μ) 0) (h0 trivial)).trans (zero_smul _ _)

/-- The generator of the circle is zero on the deformations of a disc that the circle fixes. -/
theorem discH0Generator_eq_zero_iff (hμ : 0 < μ) {v : discH0 P Q ε μ} :
    discH0Generator hP hQ hμ ε v = 0 ↔ v ∈ weightPart (discH0 P Q ε μ).ρ 0 := by
  have hL := deformationModes_injective hP hQ hμ ε
  rw [mem_weightPart_iff (n := fun n => n) hL (deformationModes_apply P Q ε μ),
    ← map_eq_zero_iff _ hL, funext_iff]
  refine forall_congr' fun n => ?_
  have h1 : deformationModes P Q ε μ (discH0Generator hP hQ hμ ε v) n =
      -((-n : ℤ) * I) * deformationModes P Q ε μ v n := sectionMode_discGenerator v.1 0 (-n)
  rw [h1, Pi.zero_apply, mul_eq_zero]
  simp [or_iff_not_imp_left]

end

/-! ### The map with discs -/

variable {P Q : ℕ} {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (ε : ℝ)
  (A : AssembledMap Γ m)

/-- The **differential** of a map with discs, from the infinitesimal automorphisms of its domain to
its infinitesimal deformations. -/
def joinDifferential :
    (NaturalRealRepresentation.joinAutomorphisms (Γ := Γ) (m := m) P Q).space A →ₗ[ℝ]
      (NaturalRealRepresentation.joinSections (Γ := Γ) (m := m) hP hQ hμ ε).space A :=
  (((A.differential (-(P + Q)) (braneWeights P Q 1)).restrictScalars ℝ).prodMap
    (LinearMap.pi fun j => discDifferential (μ j) hP hQ ε True ∘ₗ LinearMap.proj j)).codRestrict
      (LinearMap.ker (nodeDifference A.map P Q ε μ)) fun v => funext₂ fun j i =>
        (congrArg₂ (· - ·) (A.differential_apply_mark (-(P + Q)) (braneWeights P Q 1) v.1 i.rev _)
          (congrFun (centreValue_discDifferential hP hQ ε (v.2 j)) i)).trans (sub_zero _)

/-- The circle fixes a deformation of the map with discs if it fixes its parts. -/
theorem mem_ker_joinSections
    {p : (NaturalRealRepresentation.joinSections (Γ := Γ) (m := m) hP hQ hμ ε).space A} :
    p ∈ LinearMap.ker ((NaturalRealRepresentation.joinSections hP hQ hμ ε).generator A) ↔
      (NaturalRepresentation.tangentSections Γ m (-(P + Q)) (braneWeights P Q 1)).action A p.1.1 =
        0 ∧ ∀ j, p.1.2 j ∈ weightPart (discH0 P Q ε (μ j)).ρ 0 := by
  refine Subtype.ext_iff.trans (Prod.ext_iff.trans (and_congr (smul_eq_zero_iff_right I_ne_zero)
    (funext_iff.trans (forall_congr' fun j => ?_))))
  have h5 : (μ j : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (hμ j).ne')
  exact (smul_eq_zero_iff_right h5).trans (discH0Generator_eq_zero_iff hP hQ ε (hμ j))

/-- **The differential of a fixed map with discs** is bijective on the parts that the circle
fixes. -/
theorem bijOn_joinDifferential : BijOn (joinDifferential hP hQ hμ ε A)
    (LinearMap.ker ((NaturalRealRepresentation.joinAutomorphisms P Q).generator A))
    (LinearMap.ker ((NaturalRealRepresentation.joinSections hP hQ hμ ε).generator A)) := by
  obtain ⟨h1, h2, h3⟩ := A.bijOn_differential (α := braneWeights P Q 1)
    (sphereWeight_ne_zero (Nat.add_pos_left hP Q)) (mul_one _) fun v i => by
      have h := conifoldWeight_braneWeights_ne_zero hP hQ (one_ne_zero (α := ℂ)) v i
      rwa [mul_one] at h
  have h4 {v : (NaturalRealRepresentation.joinAutomorphisms (Γ := Γ) (m := m) P Q).space A} :
      v ∈ LinearMap.ker ((NaturalRealRepresentation.joinAutomorphisms P Q).generator A) ↔
        (NaturalRepresentation.automorphisms Γ m (-(P + Q))).action A v.1 = 0 :=
    Prod.ext_iff.trans ((and_iff_left rfl).trans (smul_eq_zero_iff_right I_ne_zero))
  refine ⟨fun v hv => (mem_ker_joinSections hP hQ hμ ε A).2 ⟨h1 (h4.1 hv), fun j =>
    (bijOn_discDifferential hP hQ ε (hμ j)).1 fun c => ?_⟩, fun v hv w hw h =>
      Prod.ext (h2 (h4.1 hv) (h4.1 hw) (congrArg (·.1.1) h)) (funext fun j =>
        discDifferential_injective hP hQ ε (hμ j) (congrArg (·.1.2 j) h)), fun p hp => ?_⟩
  · rw [domainH0_ρ_apply, domainH0_ρ_apply, ← two_smul ℝ, pow_zero, one_re, mul_one]
  · obtain ⟨h5, h6⟩ := (mem_ker_joinSections hP hQ hμ ε A).1 hp
    obtain ⟨v, hv, h7⟩ := h3 h5
    choose w hw h8 using fun j => (bijOn_discDifferential hP hQ ε (hμ j)).2.2 (h6 j)
    exact ⟨(v, w), h4.2 hv, Subtype.ext (Prod.ext h7 (funext h8))⟩

variable (Γ m) in
/-- The **smoothings of the nodes at the discs**: the tensor products of the tangent lines of the
closed part with those of the discs, on which the circle acts with the weights `1 / μ`. -/
def NaturalRepresentation.discSmoothings (P Q : ℕ) (μ : Fin h → ℕ) : NaturalRepresentation Γ m :=
  .pi fun j => (tangentLines Γ m (-(P + Q)) (j.castAdd n)).twist (1 / μ j)

include hP in
/-- **The deformations of the domain with discs** that the circle fixes are those of the curves at
the vertices and the smoothings of nodes at discs that it fixes. -/
theorem mem_ker_joinDomainDeformations
    {y : (NaturalRealRepresentation.joinDomainDeformations (Γ := Γ) (m := m) P Q μ).space A} :
    y ∈ LinearMap.ker ((NaturalRealRepresentation.joinDomainDeformations P Q μ).generator A) ↔
      y.1 ∈ LinearMap.range (IsPart.gluedDeformations A.isAssembly.isPart) ∧
        (NaturalRepresentation.discSmoothings Γ m P Q μ).action A (fun j => discCoordinate j y) =
          0 := by
  let E := A.isAssembly.fixedEquiv (A.isRotation _) (sphereWeight_ne_zero (Nat.add_pos_left hP Q))
  refine Prod.ext_iff.trans (and_congr ?_ (Prod.ext_iff.trans ((and_iff_left
    (Subsingleton.elim _ _)).trans (funext_iff.trans (Iff.trans (forall_congr' fun j => ?_)
      funext_iff.symm)))))
  · exact (smul_eq_zero_iff_right I_ne_zero).trans ⟨fun h1 => ⟨E.symm ⟨y.1, h1⟩,
      congrArg Subtype.val (E.apply_symm_apply ⟨y.1, h1⟩)⟩, fun ⟨x, hx⟩ =>
        (congrArg (deformationAction ⟨A.torusField (-(P + Q)), (A.isRotation _).mem⟩) hx).symm.trans
          (E x).2⟩
  · set w := zeroWeight (A.torusField (-(P + Q))) (A.map.curve.mark (j.castAdd n)) + 1 / μ j
    have h1 : discCoordinate j y = 0 ↔ y.2.1 j = 0 :=
      ⟨fun h => (mul'_tmul_one (y.2.1 j)).symm.trans ((congrArg (· ⊗ₜ[ℂ] (1 : ℂ)) h).trans
        (TensorProduct.zero_tmul _ _)), fun h => (congrArg _ h).trans (map_zero _)⟩
    have h2 : (I * w) • y.2.1 j = 0 ↔ w * discCoordinate j y = 0 := by
      rw [smul_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right I_ne_zero, h1]
    refine h2.trans (Eq.congr_left ?_)
    exact add_mul _ _ _

/-- **The virtual tangent space at a fixed map with discs**, in weight `0`: the differential of the
map is bijective from the part of `Aut Σ` to that of `H⁰(Σ)`, and the part of `Def Σ` is the sum of
the deformations of the curves at the vertices and of the smoothings of nodes at discs that the
circle fixes. -/
theorem joinTangent_weight_zero :
    BijOn (joinDifferential hP hQ hμ ε A)
      (LinearMap.ker ((NaturalRealRepresentation.joinAutomorphisms P Q).generator A))
      (LinearMap.ker ((NaturalRealRepresentation.joinSections hP hQ hμ ε).generator A)) ∧
    ∀ y, y ∈ LinearMap.ker ((NaturalRealRepresentation.joinDomainDeformations P Q μ).generator A) ↔
      y.1 ∈ LinearMap.range (IsPart.gluedDeformations A.isAssembly.isPart) ∧
        (NaturalRepresentation.discSmoothings Γ m P Q μ).action A (fun j => discCoordinate j y) =
          0 :=
  ⟨bijOn_joinDifferential hP hQ hμ ε A, fun _ => mem_ker_joinDomainDeformations hP A⟩

end GromovWitten.FixedMaps
