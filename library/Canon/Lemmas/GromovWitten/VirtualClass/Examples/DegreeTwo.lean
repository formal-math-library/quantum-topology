/-
The space of stable maps of genus zero and degree two.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchForm
import Canon.Lemmas.GromovWitten.VirtualClass.CompactSpace
import Canon.Lemmas.GromovWitten.VirtualClass.Divisors
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.DoubleCovers

/-!
# The space of stable maps of genus zero and degree two

A stable map of genus zero and degree two to the sphere without marked points is determined by its
two branch points, and any two points occur.  So the space of these maps is the projective plane of
the quadratic forms in two variables.

## Main results

* `GromovWitten.FixedMaps.StableMap.Moduli.isHomeomorph_branchForm`
-/

open Filter Function Set OnePoint StableMappingClass.Moduli Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- Two different points of the sphere are the images of `∞` and `0` under a Möbius
transformation. -/
theorem exists_gl_smul_eq_of_ne {p q : OnePoint ℂ} (h : p ≠ q) :
    ∃ A : GL (Fin 2) ℂ, A • p = ∞ ∧ A • q = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨r, hr⟩ := (toFinite {p, q}).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hr
  obtain ⟨A, hp, hq, -⟩ := exists_gl_smul_eq (q := ![p, q, r]) fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  exact ⟨A, hp, hq⟩

namespace StableMap

/-- The double cover `z ↦ z ^ 2` of the sphere. -/
theorem exists_branchPoints_eq :
    ∃ f : StableMap 0 0 2, f.toModuli.branchPoints = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  let f : StableMap 0 0 2 :=
    { curve :=
        { carrier := OnePoint ℂ
          nodes := 0
          node := fun k => k.elim0
          mark := fun i => i.elim0
          injective_branch := fun p => p.1.elim0
          injective_mark := fun i => i.elim0
          mark_ne_branch := fun i => i.elim0 }
      toFun := OnePoint.map (· ^ 2)
      connected := Quot.mk_surjective.connectedSpace continuous_quot_mk
      genus_eq := by
        rw [sum_genus_of_connected.1, sum_genus_of_connected.2,
          genus_eq_zero_of_homeomorph (Homeomorph.refl _)]
        rfl
      mdifferentiable := mdifferentiable_map_pow two_ne_zero
      toFun_node := fun k => k.elim0
      finite_ncard_ne := (toFinite {((0 : ℂ) : OnePoint ℂ), ∞}).subset fun q hq => by
        induction q using OnePoint.rec with
        | infty => simp
        | coe w =>
          by_contra hw
          exact hq ((ncard_preimage_eq (K := Unit) (j := fun _ => id) (δ := fun _ => 2)
            (fun _ => two_pos) (fun p p' h => Prod.ext rfl h) (fun _ _ => rfl) (by simpa using hw)
            fun x _ => ⟨(), x, rfl⟩).trans (by simp))
      stable := fun x h => by
        rw [PreconnectedSpace.connectedComponent_eq_univ] at h
        exact absurd ((h ((0 : ℂ) : OnePoint ℂ) trivial).trans (h ∞ trivial).symm) (by simp) }
  have hf {q : OnePoint ℂ} (hq : ∀ z : OnePoint ℂ, z.map (· ^ 2) = q → z = q) :
      q ∈ f.toModuli.branchPoints := by
    by_contra h
    obtain ⟨z, hz, hzq⟩ := exists_ne_of_one_lt_ncard
      (one_lt_two.trans_eq (f.ncard_preimage_of_notMem_branchPoints h).symm) q
    exact hzq (hq z hz)
  refine ⟨f, (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (by simp)).2 ?_)
    (Nat.add_right_cancel (f.toModuli.card_branchPoints two_pos)).le).symm⟩
  simp only [Multiset.insert_eq_cons, Multiset.cons_subset, Multiset.singleton_subset]
  exact ⟨hf fun z hz => by induction z using OnePoint.rec <;> simp_all,
    hf fun z hz => by induction z using OnePoint.rec <;> simp_all⟩

namespace Moduli

/-- **A map is determined by its branch points.** -/
theorem injective_branchPoints :
    Injective (branchPoints : Moduli 0 0 2 → Multiset (OnePoint ℂ)) := by
  intro x y h
  obtain ⟨p, q, hpq⟩ := Multiset.card_eq_two.1
    (Nat.add_right_cancel (x.card_branchPoints two_pos) : Multiset.card x.branchPoints = 2)
  obtain ⟨A, hA⟩ : ∃ A : GL (Fin 2) ℂ, ∀ b ∈ x.branchPoints.map (A • ·), coordinate b = 0 := by
    rw [hpq]
    obtain rfl | hne := eq_or_ne p q
    · obtain ⟨A, hA⟩ := exists_gl_smul_eq_infty p
      exact ⟨A, by simp [hA]⟩
    · obtain ⟨A, hp, hq⟩ := exists_gl_smul_eq_of_ne hne
      exact ⟨A, by simp [hp, hq]⟩
  rw [← branchPoints_gl_smul] at hA
  refine smul_left_cancel A ?_
  have hxy : (A • x).branchPoints = (A • y).branchPoints := by
    rw [branchPoints_gl_smul, branchPoints_gl_smul, h]
  obtain ⟨f, hf⟩ := Quotient.exists_rep (A • x)
  obtain ⟨f', hf'⟩ := Quotient.exists_rep (A • y)
  rw [← hf] at hA hxy ⊢
  rw [← hf'] at hxy ⊢
  exact toModuli_eq_of_branchPoints_eq hxy hA

/-- **Any two points occur** as branch points. -/
theorem surjective_branchForm :
    Surjective (branchForm (g := 0) (d := 2) (r := 2) two_pos rfl) := by
  have := compactSpace_stableMaps (g := 0) (n := 0) two_pos
  have hne {p q : OnePoint ℂ} (h : p ≠ q) :
      .ofPoints ⟨{p, q}, rfl⟩ ∈ range (branchForm (g := 0) (d := 2) (r := 2) two_pos rfl) := by
    obtain ⟨A, hp, hq⟩ := exists_gl_smul_eq_of_ne h
    obtain ⟨f, hf⟩ := exists_branchPoints_eq
    refine ⟨A⁻¹ • f.toModuli, congrArg FormSpace.ofPoints (Subtype.ext ?_)⟩
    change (A⁻¹ • f.toModuli).branchPoints = {p, q}
    rw [branchPoints_gl_smul, hf, ← hp, ← hq, Multiset.pair_comm]
    simp
  intro x
  obtain ⟨⟨B, hB⟩, rfl⟩ := FormSpace.bijective_ofPoints.2 x
  obtain ⟨p, q, rfl⟩ := Multiset.card_eq_two.1 hB
  obtain rfl | h := eq_or_ne p q
  · obtain ⟨r, hr⟩ := exists_ne p
    obtain ⟨A, -, hA⟩ := exists_gl_smul_eq_of_ne hr
    refine (isCompact_range (continuous_branchForm _ _)).isClosed.mem_of_tendsto
      (FormSpace.tendsto_ofPoints (l := 𝓝[≠] (0 : ℂ)) A
        (B := fun z => ⟨{p, A⁻¹ • (z : OnePoint ℂ)}, rfl⟩) (D := fun z => {0, z}) (D₀ := {0, 0})
        (fun z => by simp [hA]) (by simp [hA]) fun m => ?_) ?_
    · have h1 : Continuous fun z : ℂ => powerSum m {0, z} := by
        simp only [powerSum_apply, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_singleton, Multiset.sum_singleton]
        fun_prop
      exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine hne fun h => hz (OnePoint.coe_injective ?_)
      rw [← hA, h, smul_inv_smul]
  · exact hne h

/-- **The branch map is a homeomorphism** of the space of stable maps of genus zero and degree two
onto the projective plane. -/
theorem isHomeomorph_branchForm :
    IsHomeomorph (branchForm (g := 0) (d := 2) (r := 2) two_pos rfl) := by
  have := compactSpace_stableMaps (g := 0) (n := 0) two_pos
  exact isHomeomorph_iff_continuous_bijective.2 ⟨continuous_branchForm _ _,
    fun x y h => injective_branchPoints
      (congrArg Subtype.val (FormSpace.bijective_ofPoints.1 h)), surjective_branchForm⟩

end Moduli

end StableMap

end GromovWitten.FixedMaps
