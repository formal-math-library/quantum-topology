/-
Bases of the kernel of an operator over the cylinder and the top exterior power.
-/
import Canon.Lemmas.InstantonFloer.Admissible.FredholmOrientation
import Canon.Lemmas.InstantonFloer.Admissible.KernelBases
import Canon.Lemmas.Supplements.DeterminantLine.SolutionBases

/-!
# Bases of the kernel and the top exterior power

An operator of first order over the cylinder on a closed 3-manifold that is onto for all small
weights has the determinant line `Λ^max (ker D) ⊗ (Λ^0 0)^*`.  The orientation that a basis
`v₁, …, vₖ` of its kernel gives is that of `v₁ ∧ ⋯ ∧ vₖ`.

## Main results

* `InstantonFloer.Admissible.DetOrientation.isGivenByKernel_iff_rayOfNeZero`: the bases of the
  kernel that give an orientation.
* `InstantonFloer.Admissible.DetOrientation.IsGivenByKernel.finiteDimensional`: an operator with an
  orientation that solutions give is a Fredholm operator.
-/

open scoped Topology TensorProduct
open Set Filter Module
open InstantonWeb FurtherProofs.InstantonKnot.Official
open Supplements.DeterminantLine (kernel image Line IsInducedBy isInducedBy_gen smul_gen_ne_zero)
open FurtherNotions.OrientationTransport (gen)
open SingularInstanton (Border IsLinearOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible.DetOrientation

section Algebra

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} (hD : IsLinearMap ℝ fun u : U0 => D u) {T0 : Submodule ℝ T} {k : ℕ}
  {v : Fin k → U} {p q : Ray ℝ (Line hD T0)}

/-- The cokernel of a map that is onto is zero, and vectors whose combinations are the kernel, each
one once, are a basis of it. -/
private theorem exists_basis (hv : ∀ j, v j ∈ U0 ∧ D (v j) = 0) (h : SurjOn D U0 T0 ∧
      ∀ u ∈ U0, D u = 0 → ∃! c : Fin k → ℝ, ∑ j, c j • v j = u) :
    Subsingleton (T0 ⧸ image hD T0) ∧
      ∃ x : Basis (Fin k) ℝ (kernel hD), ∀ j, ((x j : U0) : U) = v j := by
  refine ⟨Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun f _ => ?_), ?_⟩
  · obtain ⟨u, hu, h1⟩ := h.1 f.2
    exact ⟨⟨u, hu⟩, h1⟩
  let y (j : Fin k) : kernel hD := ⟨⟨v j, (hv j).1⟩, (hv j).2⟩
  have h1 (c : Fin k → ℝ) : ((Fintype.linearCombination ℝ y c : U0) : U) = ∑ j, c j • v j := by
    simp [Fintype.linearCombination_apply, y]
  have h2 : Function.Bijective (Fintype.linearCombination ℝ y) := by
    refine (Function.bijective_iff_existsUnique _).2 fun u => ?_
    refine (existsUnique_congr fun c => ?_).1 (h.2 u u.1.2 u.2)
    rw [← h1, Subtype.coe_inj, Subtype.coe_inj]
  exact ⟨.ofEquivFun (LinearEquiv.ofBijective _ h2).symm, fun j => by simp [y]⟩

/-- Such a map has a kernel and a cokernel of finite dimension. -/
private theorem finiteDimensional_of_surjOn (hv : ∀ j, v j ∈ U0 ∧ D (v j) = 0)
    (h : SurjOn D U0 T0 ∧ ∀ u ∈ U0, D u = 0 → ∃! c : Fin k → ℝ, ∑ j, c j • v j = u) :
    FiniteDimensional ℝ (kernel hD) ∧ FiniteDimensional ℝ (T0 ⧸ image hD T0) := by
  obtain ⟨_, x, -⟩ := exists_basis hD hv h
  exact ⟨x.finiteDimensional_of_finite,
    (Basis.empty _ : Basis (Fin 0) ℝ (T0 ⧸ image hD T0)).finiteDimensional_of_finite⟩

variable (T0 v) in
/-- The vectors `v` are a basis of the kernel of a map that is onto, and the ray is that of
`v₁ ∧ ⋯ ∧ vₖ`. -/
private def IsWedge (q : Ray ℝ (Line hD T0)) : Prop :=
  ∃ (x : Basis (Fin k) ℝ (kernel hD)) (c : Basis (Fin 0) ℝ (T0 ⧸ image hD T0)) (h : gen x c ≠ 0),
    (∀ j, ((x j : U0) : U) = v j) ∧ q = rayOfNeZero ℝ (gen x c) h

/-- Framings by equations alone which are positive on a basis `v` of the kernel induce the
orientation `v₁ ∧ ⋯ ∧ vₖ` of the determinant line. -/
private theorem eq_iff_isWedge {b : Border U T} {Q0 : Set (U → ℝ)} (hb : b.IsFraming D U0 T0 Q0)
    (hm : b.m = 0) (hn : b.n = k) (hv : ∀ j, v j ∈ U0 ∧ D (v j) = 0)
    (hd : 0 < (Matrix.of fun i j => b.Q (v j) (Fin.cast hn.symm i)).det) (hp : IsInducedBy b p) :
    q = p ↔ IsWedge hD T0 v q := by
  have h := (isFraming_iff_surjOn hD hv hm hn hb.2.1
    { toFun := fun u => b.Q u
      map_add' := fun u w => hb.2.2.1 u u.2 w w.2
      map_smul' := fun c u => hb.2.2.2.1 c u u.2 } (fun _ => rfl) hd.ne').1 hb
  obtain ⟨_, x, hx⟩ := exists_basis hD hv h
  let c : Basis (Fin 0) ℝ (T0 ⧸ image hD T0) := Basis.empty _
  have hg : gen x c ≠ 0 := one_smul ℝ (gen x c) ▸ smul_gen_ne_zero x c one_ne_zero
  have hp' : p = rayOfNeZero ℝ (gen x c) hg := by
    refine hp.unique hb ?_
    obtain ⟨m, n, ψ, Q, R⟩ := b
    obtain rfl : m = 0 := hm
    obtain rfl : n = k := hn
    refine isInducedBy_gen ?_ hg
    simp only [hx]
    exact hd
  refine ⟨fun h => ⟨x, c, hg, hx, h.trans hp'⟩, ?_⟩
  rintro ⟨x', c', hg', hx', h'⟩
  obtain rfl : x' = x := Basis.eq_of_apply_eq fun j =>
    Subtype.ext (Subtype.ext ((hx' j).trans (hx j).symm))
  obtain rfl : c' = c := Basis.eq_of_apply_eq fun j => j.elim0
  exact h'.trans hp'.symm

/-- A map is onto if the cokernel has the empty basis. -/
private theorem surjOn_and_existsUnique_of_isWedge (h : IsWedge hD T0 v q) :
    SurjOn D U0 T0 ∧ ∀ u ∈ U0, D u = 0 → ∃! c : Fin k → ℝ, ∑ j, c j • v j = u := by
  obtain ⟨x, c, -, hx, -⟩ := h
  have : Subsingleton (T0 ⧸ image hD T0) := c.equivFun.injective.subsingleton
  refine ⟨fun f hf => ?_, fun u hu hu0 => ?_⟩
  · have h1 : (⟨f, hf⟩ : T0) ∈ image hD T0 :=
      Submodule.Quotient.subsingleton_iff.1 this ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := h1
    exact ⟨u, u.2, hu⟩
  · have h1 (c : Fin k → ℝ) : ((∑ j, c j • x j : kernel hD) : U) = ∑ j, c j • v j := by simp [hx]
    refine (existsUnique_congr fun c => ?_).1 (x.equivFun.symm.bijective.existsUnique
      (⟨⟨u, hu⟩, hu0⟩ : kernel hD))
    rw [← h1, x.equivFun_symm_apply, ← Subtype.coe_inj, ← Subtype.coe_inj]

end Algebra

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {D : (ℝ → FramePair A) → ℝ → FramePair A} [CompactSpace M] [T2Space M]
  {k : ℕ} {v : Fin k → ℝ → FramePair A}

/-- The orientations of the determinant line for one weight. -/
private theorem isGivenByKernel_iff_of_equiv (hD : IsCylinderOperator P D) {S : Set ℝ}
    (hS : IsPreconnected S) (hS' : S ∈ 𝓝[>] (0 : ℝ))
    (hF : ∀ ε ∈ S, FiniteDimensional ℝ (hD.Ker ε) ∧ FiniteDimensional ℝ (hD.Coker ε)) {ε : ℝ}
    (hε : ε ∈ S)
    (hv : ∀ j, v j ∈ cylinderSections P ∧ D (v j) = 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Submodule.Quotient.mk (v j) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
        extend P ε D (Submodule.Quotient.mk (v j)) = 0)
    (hv' : ∀ j, (Submodule.Quotient.mk (v j) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
      extend P ε D (Submodule.Quotient.mk (v j)) = 0)
    {e : DetOrientation P D ≃ Ray ℝ (Line (hD.isLinearMap_extend ε) (sobolevSubmodule P ε 0))}
    (h : ∀ b, IsFraming P D b → ∀ o : DetOrientation P D, o.IsGivenBy b ↔
      IsInducedBy (classBorder b) (e o)) (o : DetOrientation P D) :
    o.IsGivenByKernel v ↔ IsWedge (hD.isLinearMap_extend ε) (sobolevSubmodule P ε 0)
      (fun j => Submodule.Quotient.mk (v j)) (e o) := by
  have key {o : DetOrientation P D} (ho : o.IsGivenByKernel v) {q} :
      q = e o ↔ IsWedge (hD.isLinearMap_extend ε) (sobolevSubmodule P ε 0)
        (fun j => Submodule.Quotient.mk (v j)) q := by
    obtain ⟨-, b, hb, hm, hn, hd⟩ := ho
    have hf := (hD.isFraming_iff_of_mem hS hF hS' hε hb.1.1).1 hb.1
    refine eq_iff_isWedge (hD.isLinearMap_extend ε) hf hm hn hv' ?_ ((h _ hb.1 o).1 hb)
    simp only [hb.1.1.classBorder_mk]
    exact hd
  refine ⟨fun ho => (key ho).1 rfl, fun ho => ?_⟩
  obtain ⟨⟨b, hb⟩, -⟩ := Quot.exists_rep o
  have hf := (hD.isFraming_iff_of_mem hS hF hS' hε hb.1).1 hb
  have hl : IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) :=
    ⟨⟨sobolevSubmodule P ε 1, rfl, hD.isLinearMap_extend ε⟩, sobolevSubmodule P ε 0, rfl⟩
  have hs := surjOn_and_existsUnique_of_isWedge (hD.isLinearMap_extend ε) ho
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_coordinates hb.1 hl hf hv' hs.2
  have hQf := (hD.isFraming_iff_of_mem hS hF hS' hε hQ).2 ((hQ2 ε hl hf hv').2 hs)
  obtain ⟨o', ho'⟩ : ∃ o' : DetOrientation P D, o'.IsGivenByKernel v := ⟨Quot.mk _ ⟨_, hQf⟩, hv, _,
    ⟨hQf, rfl⟩, rfl, rfl,
    zero_lt_one.trans_eq ((congrArg Matrix.det hQ1).trans Matrix.det_one).symm⟩
  exact e.injective ((key ho').2 ho) ▸ ho'

/-- **The orientation that a basis of the kernel gives** is that of the top exterior power.  For all
small weights exactly one bijection of the orientations of the determinant line with those of the
line `Λ^max (ker D) ⊗ (Λ^max (coker D))^*` respects all framings
(`InstantonFloer.Admissible.DetOrientation.existsUnique_equiv_ray_of_fredholm`).  The solutions `v`
give an orientation if and only if the cokernel is zero, they are a basis of the kernel, and this
bijection takes the orientation to that of `v₁ ∧ ⋯ ∧ vₖ`. -/
theorem isGivenByKernel_iff_rayOfNeZero (hD : IsCylinderOperator P D)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      FiniteDimensional ℝ (hD.Ker ε) ∧ FiniteDimensional ℝ (hD.Coker ε))
    (hv : ∀ j, v j ∈ cylinderSections P ∧ D (v j) = 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Submodule.Quotient.mk (v j) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
        extend P ε D (Submodule.Quotient.mk (v j)) = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e : DetOrientation P D ≃
        Ray ℝ (⋀[ℝ]^(finrank ℝ (hD.Ker ε)) (hD.Ker ε) ⊗[ℝ]
          Dual ℝ (⋀[ℝ]^(finrank ℝ (hD.Coker ε)) (hD.Coker ε))),
      (∀ b, IsFraming P D b → ∀ o : DetOrientation P D, o.IsGivenBy b ↔
        IsInducedBy (classBorder b) (e o)) →
      ∀ o : DetOrientation P D, o.IsGivenByKernel v ↔
        ∃ (x : Basis (Fin k) ℝ (hD.Ker ε)) (c : Basis (Fin 0) ℝ (hD.Coker ε)) (h : gen x c ≠ 0),
          (∀ j, ((x j : sobolevSubmodule P ε 1) : SectionClass A) = Submodule.Quotient.mk (v j)) ∧
            e o = rayOfNeZero ℝ (gen x c) h := by
  have hS : ∃ S, IsPreconnected S ∧ S ∈ 𝓝[>] (0 : ℝ) ∧
      ∀ ε ∈ S, FiniteDimensional ℝ (hD.Ker ε) ∧ FiniteDimensional ℝ (hD.Coker ε) := by
    obtain ⟨S, hS, h⟩ := hF.exists_mem
    obtain ⟨ε₀, hε₀, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
    exact ⟨Ioo 0 ε₀, isPreconnected_Ioo, Ioo_mem_nhdsGT hε₀, fun ε hε => h ε (h1 hε)⟩
  exact hS.elim fun S h => ((eventually_mem_set.2 h.2.1).and
    (eventually_all.2 fun j => (hv j).2.2)).mono fun ε hε e he =>
      isGivenByKernel_iff_of_equiv hD h.1 h.2.1 h.2.2 hε.1 hv hε.2 he

/-- **An operator with an orientation that solutions give** is a Fredholm operator for all small
weights. -/
theorem IsGivenByKernel.finiteDimensional (hD : IsCylinderOperator P D) {o : DetOrientation P D}
    (h : o.IsGivenByKernel v) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      FiniteDimensional ℝ (hD.Ker ε) ∧ FiniteDimensional ℝ (hD.Coker ε) := by
  filter_upwards [eventually_all.2 fun j => (h.1 j).2.2, h.surjOn_and_existsUnique (.of_forall
    fun ε => ⟨⟨sobolevSubmodule P ε 1, rfl, hD.isLinearMap_extend ε⟩, sobolevSubmodule P ε 0, rfl⟩)]
    with ε hv hs
  exact finiteDimensional_of_surjOn (hD.isLinearMap_extend ε) (T0 := sobolevSubmodule P ε 0) hv hs

end InstantonFloer.Admissible.DetOrientation
