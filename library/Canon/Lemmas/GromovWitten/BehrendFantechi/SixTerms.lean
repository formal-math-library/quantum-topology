/-
The tangent spaces and the obstruction spaces of a chart of the stable maps.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.TangentObstruction
import Canon.Lemmas.GromovWitten.FixedMaps.FixedPart

/-!
# The tangent-obstruction sequence

Let `f` be a stable map from a curve `C` to the sphere with the tangent bundle `T`.  The tangent
space `T¹` and the obstruction space `T²` of the space of stable maps at `f` stand in an exact
sequence

`0 → Aut C → H⁰(C, f^*T) → T¹ → Def C → H¹(C, f^*T) → T² → 0`.

It holds at the fixed maps in every chart that carries the obstruction theory of the maps
(`GromovWitten.FixedMaps.GraphObstructionChart.TangentSequence`): `T¹` and `T²` are the kernel and
the cokernel of the derivative of its section.

## Main result

* `GromovWitten.FixedMaps.GraphObstructionChart.TangentSequence.exists_exact`.
-/

open Function RiemannSurface StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

/-- **The cokernel in an exact sequence.**  Let `A → N → O × M → H → 0` be exact, for the maps `s`
of `A` to `N`, `D` of `N` to `O`, `p` of `N` to `M`, `a` of `O` to `H` and `b` of `M` to `H`.  Then
the sequence `A → ker D → M → H → coker D → 0` is exact, also after a summand `F` is added to
`ker D` and to `M`.  The map `q` from `H` to the cokernel sends `a o` to the class of `o`. -/
theorem exists_toCokernel {R A N O H V : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup N] [Module R N] [AddCommGroup O] [Module R O] [AddCommGroup H] [Module R H]
    [AddCommGroup V] [Module R V] {M F : Submodule R V} (hM : IsCompl M F) {s : A →ₗ[R] N}
    {D : N →ₗ[R] O} {p : N →ₗ[R] M} {a : O →ₗ[R] H} {b : M →ₗ[R] H} (h₀ : Exact s (D.prod p))
    (h₁ : Exact (D.prod p) (a.coprod b)) (h₂ : Surjective (a.coprod b)) (hD : ∀ x, D (s x) = 0) :
    ∃ q : H →ₗ[R] O ⧸ LinearMap.range D, (∀ o, q (a o) = Submodule.Quotient.mk o) ∧
      Exact (LinearMap.prod (0 : A →ₗ[R] F) (s.codRestrict (LinearMap.ker D) hD))
        (F.subtype.coprod (M.subtype ∘ₗ p.domRestrict (LinearMap.ker D))) ∧
      Exact (F.subtype.coprod (M.subtype ∘ₗ p.domRestrict (LinearMap.ker D)))
        (b ∘ₗ M.projectionOnto F hM) ∧
      Exact (b ∘ₗ M.projectionOnto F hM) q ∧ Surjective q := by
  have h3 {o e} : a o + b e = 0 ↔ ∃ x, D x = o ∧ p x = e :=
    (h₁ (o, e)).trans (exists_congr fun x => Prod.ext_iff)
  have h4 {o e o' e'} (h : a o + b e = a o' + b e') :
      (Submodule.Quotient.mk o : O ⧸ LinearMap.range D) = Submodule.Quotient.mk o' := by
    obtain ⟨x, hx, -⟩ := (h3 (o := o - o') (e := e - e')).1 (by
      rw [map_sub, map_sub, ← sub_eq_zero.2 h]; abel)
    exact (Submodule.Quotient.eq _).2 ⟨x, hx⟩
  choose r hr using h₂
  have hr (y) : a (r y).1 + b (r y).2 = y := hr y
  let q : H →ₗ[R] O ⧸ LinearMap.range D := {
    toFun := fun y => Submodule.Quotient.mk (r y).1
    map_add' := fun y z => (h4 (o' := (r y).1 + (r z).1) (e' := (r y).2 + (r z).2) (by
      rw [hr, map_add, map_add, add_add_add_comm, hr, hr]))
    map_smul' := fun c y => (h4 (o' := c • (r y).1) (e' := c • (r y).2) (by
      rw [hr, map_smul, map_smul, ← smul_add, hr])) }
  have hq (o e) : q (a o + b e) = Submodule.Quotient.mk o := h4 (hr _)
  have hV (v : V) : ∃ (e : M) (u : F), e.1 + u = v := by
    obtain ⟨e, u, he, hu, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hM.codisjoint v
    exact ⟨⟨e, he⟩, ⟨u, hu⟩, rfl⟩
  have hb (e : M) (u : F) : (b ∘ₗ M.projectionOnto F hM) (e + u) = b e := by
    rw [LinearMap.comp_apply, map_add, M.projectionOnto_apply_left, M.projectionOnto_apply_right,
      add_zero]
  refine ⟨q, fun o => by rw [← hq o 0, map_zero, add_zero], fun ⟨u, x⟩ => ⟨fun hu => ?_, ?_⟩,
    fun v => ⟨fun hv => ?_, ?_⟩, fun y => ⟨fun hy => ?_, ?_⟩, fun o => ?_⟩
  · have hu : (u : V) + p x = 0 := hu
    have h5 : (u : V) = 0 := Submodule.disjoint_def.1 hM.disjoint _
      (eq_neg_of_add_eq_zero_left hu ▸ M.neg_mem (p x).2) u.2
    obtain ⟨c, hc⟩ := (h₀ x.1).1 (Prod.ext x.2 (Subtype.ext (by rwa [h5, zero_add] at hu)))
    exact ⟨c, Prod.ext (Subtype.ext h5.symm) (Subtype.ext hc)⟩
  · rintro ⟨c, hc⟩
    cases hc
    exact (zero_add _).trans
      (congrArg (fun y => (y.2 : V)) (h₀.apply_apply_eq_zero c))
  · obtain ⟨e, u, rfl⟩ := hV v
    rw [hb] at hv
    obtain ⟨x, hx, rfl⟩ := (h3 (o := 0)).1 (by rw [hv, map_zero, add_zero])
    exact ⟨(u, ⟨x, hx⟩), add_comm _ _⟩
  · rintro ⟨⟨u, x⟩, rfl⟩
    refine ((congrArg _ (add_comm _ _)).trans (hb (p x) u)).trans ?_
    simpa using (h3 (o := 0)).2 ⟨x, x.2, rfl⟩
  · obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
    refine ⟨((r y).2 - p x : M), ?_⟩
    rw [LinearMap.comp_apply, M.projectionOnto_apply_left, map_sub, sub_eq_neg_add,
      ← eq_neg_of_add_eq_zero_left (h3.2 ⟨x, hx, rfl⟩), hr]
  · rintro ⟨v, rfl⟩
    exact (congrArg q (by rw [map_zero, zero_add]; rfl)).trans (hq 0 (M.projectionOnto F hM v))
  · obtain ⟨o, rfl⟩ := Submodule.Quotient.mk_surjective _ o
    exact ⟨_, hq o 0⟩

/-- The infinitesimal deformations of a curve are the sum of those that a torus moves and of those
that it fixes. -/
theorem IsRotation.isCompl_deformationAction {n : ℕ} {C : NodalCurve n}
    {ι : Type*} [Finite ι] {j : ι → OnePoint ℂ → C.carrier} {u : ι → ℂ}
    {ξ : atlas ℂ C.carrier → ℂ → ℂ} (h : IsRotation C.specialSet j u ξ) :
    IsCompl (LinearMap.range (deformationAction ⟨ξ, h.mem⟩))
      (LinearMap.ker (deformationAction ⟨ξ, h.mem⟩)) := by
  classical
  constructor
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    rw [h.mem_range_deformationAction] at hx
    rw [h.mem_ker_deformationAction] at hx'
    exact Prod.ext hx.1 (funext fun k => (em _).elim (hx.2 k) (hx' k))
  · refine Submodule.codisjoint_iff_exists_add_eq.2 fun x => ⟨
      (0, fun k =>
        if zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2 = 0 then 0 else x.2 k),
      (x.1, fun k =>
        if zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2 = 0 then x.2 k else 0),
      ?_, ?_, ?_⟩
    · exact h.mem_range_deformationAction.2 ⟨rfl, fun k hk => if_pos hk⟩
    · exact h.mem_ker_deformationAction.2 fun k hk => if_neg hk
    · refine Prod.ext (zero_add _) (funext fun k => ?_)
      by_cases hk : zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2 = 0 <;> simp [hk]

namespace GraphObstructionChart.TangentSequence

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {hd : 0 < d} {K : GraphObstructionChart hd Γ}
  (S : K.TangentSequence) (A : AssembledMap Γ ![])

/-- The **tangent space** `T¹` of the space of stable maps at a fixed map: the kernel of the
derivative of the section of the chart.  The section is zero along the fixed maps, which have the
deformations of the domain that the torus fixes as their tangent vectors. -/
abbrev TangentSpace : Type :=
  LinearMap.ker (deformationAction ⟨A.torusField K.power, (A.isRotation K.power).mem⟩) ×
    LinearMap.ker (S.derivative A)

/-- The **obstruction space** `T²` at a fixed map: the cokernel of the derivative. -/
abbrev ObstructionSpace : Type :=
  S.obstructions.bundle.representation.space A ⧸ LinearMap.range (S.derivative A)

theorem derivative_ofSections (x) : S.derivative A (S.ofSections A x) = 0 :=
  congrArg Prod.fst ((S.exact_ofSections A).apply_apply_eq_zero x)

/-- The deformations of a map on its domain, as tangent vectors. -/
def ofSectionsTangent : lineSections A.map.curve.node A.map.toFun 2 →ₗ[ℂ] S.TangentSpace A :=
  .prod 0 ((S.ofSections A).codRestrict _ (S.derivative_ofSections A))

/-- The deformations of the domain that belong to tangent vectors. -/
def toDeformations : S.TangentSpace A →ₗ[ℂ] Deformations A.map.curve :=
  (Submodule.subtype _).coprod
    (Submodule.subtype _ ∘ₗ (S.toDomain A).domRestrict (LinearMap.ker (S.derivative A)))

variable (K) in
/-- The obstruction to extend a map to a deformation of its domain.  There is none if the torus
fixes the deformation. -/
def ofDeformations : Deformations A.map.curve →ₗ[ℂ]
    Module.Dual ℂ (lineForms A.map.curve.node A.map.toFun (-2)) :=
  domainObstruction K.power A ∘ₗ
    Submodule.projectionOnto _ _ (A.isRotation K.power).isCompl_deformationAction

/-- **The tangent-obstruction sequence of the stable maps**
(`GromovWitten.FixedMaps.GraphObstructionChart.TangentSequence`).  Let `f` be a stable map from a
curve `C` to the sphere that the torus fixes.  In every chart that carries the obstruction theory of
the maps, the kernel `T¹` and the cokernel `T²` of the derivative of the section at `f` stand in an
exact sequence

`0 → Aut C → H⁰(C, f^*T) → T¹ → Def C → H¹(C, f^*T) → T² → 0`

with the differential of `f` as its first map.  The last map `q` is given by the map from the fibre
of the obstructions of the chart to `H¹(C, f^*T)`. -/
theorem exists_exact : ∃ q : Module.Dual ℂ (lineForms A.map.curve.node A.map.toFun (-2)) →ₗ[ℂ]
      S.ObstructionSpace A, (∀ o, q (S.toObstructions A o) = Submodule.Quotient.mk o) ∧
    Injective (mapDifferential A.map.mdifferentiable (branches_subset_specialSet A.map.curve)) ∧
    Exact (mapDifferential A.map.mdifferentiable (branches_subset_specialSet A.map.curve))
      (S.ofSectionsTangent A) ∧
    Exact (S.ofSectionsTangent A) (S.toDeformations A) ∧
    Exact (S.toDeformations A) (ofDeformations K A) ∧
    Exact (ofDeformations K A) q ∧ Surjective q := by
  obtain ⟨q, h, h1, h2⟩ := exists_toCokernel (A.isRotation K.power).isCompl_deformationAction
    (S.exact_ofSections A) (S.exact_derivative A) (S.surjective A) (S.derivative_ofSections A)
  refine ⟨q, h, A.isAssembly.injective_mapDifferential, fun x => ?_, h1, h2⟩
  exact Iff.trans ⟨fun h => congrArg (fun y => y.2.1) h, fun h => Prod.ext rfl (Subtype.ext h)⟩
    (S.exact_differential A x)

end GraphObstructionChart.TangentSequence

end GromovWitten.FixedMaps
