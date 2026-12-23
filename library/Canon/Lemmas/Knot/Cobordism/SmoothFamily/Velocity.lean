/-
The velocity of a smooth family of link cobordisms with fixed ends.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.Cobordism.SmoothFamily.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The velocity of a smooth family of link cobordisms

When a smooth family of link cobordisms keeps its ends, there is a smooth field `X` of velocities
of space-time, one for each parameter, which vanishes outside the open slab and is tangent to the
family: `(1, X)` is tangent to the set of pairs (parameter, point of the surface).  Tangency is
an affine condition at each point, so local fields glue by a partition of unity.

## Main results

* `Knot.LinkCobordism.IsSmoothFamily.isClosed_inter`: the family is closed over an interval.
* `Knot.LinkCobordism.IsSmoothFamily.exists_velocity`: the velocity.
-/

open scoped Manifold ContDiff Topology

open Filter Set

noncomputable section

namespace Knot.LinkCobordism.IsSmoothFamily

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S : ℝ → LinkCobordism L₀ L₁}

/-- Over a bounded closed interval of parameters a smooth family with fixed ends is closed. -/
theorem isClosed_inter (hS : IsSmoothFamily S) (a b : ℝ) :
    IsClosed (familyCarrier S ∩ Icc a b ×ˢ univ) := by
  have h : familyCarrier S ∩ Icc a b ×ˢ univ =
      familyCarrier S ∩ Icc a b ×ˢ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} ∪
        Icc a b ×ˢ (L₀.carrier ×ˢ Iic (0 : ℝ)) ∪ Icc a b ×ˢ (L₁.carrier ×ˢ Ici (1 : ℝ)) := by
    ext ⟨u, x, t⟩
    obtain ⟨ε, hε, hb⟩ := (S u).bottom'
    obtain ⟨ε', hε', ht⟩ := (S u).top'
    simp only [familyCarrier, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true, mem_union,
      mem_Iic, mem_Ici]
    constructor
    · rintro ⟨hx, hu⟩
      rcases le_or_gt t 0 with h0 | h0
      · exact .inl (.inr ⟨hu, ((hb t (h0.trans_lt hε)).1 x).1 hx, h0⟩)
      rcases le_or_gt 1 t with h1 | h1
      · exact .inr ⟨hu, ((ht t (sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos h1 hε'))).1 x).1 hx, h1⟩
      · exact .inl (.inl ⟨hx, hu, h0.le, h1.le⟩)
    · rintro ((⟨hx, hu, -⟩ | ⟨hu, hx, h0⟩) | ⟨hu, hx, h1⟩)
      · exact ⟨hx, hu⟩
      · exact ⟨((hb t (h0.trans_lt hε)).1 x).2 hx, hu⟩
      · exact ⟨((ht t (sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos h1 hε'))).1 x).2 hx, hu⟩
  rw [h]
  exact ((hS.isCompact_slab a b).isClosed.union
    (isClosed_Icc.prod (L₀.isCompact_carrier.isClosed.prod isClosed_Iic))).union
    (isClosed_Icc.prod (L₁.isCompact_carrier.isClosed.prod isClosed_Ici))

/-- **The velocity of a family.** A smooth family with fixed ends is followed, over a bounded
interval of parameters, by a smooth field that vanishes outside the open slab. -/
theorem exists_velocity (hS : IsSmoothFamily S) (a b : ℝ) :
    ∃ X : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → EuclideanSpace ℝ (Fin 3) × ℝ,
      ContDiff ℝ ∞ X ∧ (∀ z, z.2.2 ≤ 0 ∨ 1 ≤ z.2.2 → X z = 0) ∧
      ∀ {I V φ}, IsFamilyChart (familyCarrier S) (fun u => (S u).coframe) I V φ →
        ∀ w ∈ I ×ˢ V, w.1 ∈ Icc a b →
          ((1 : ℝ), X (w.1, φ w)) ∈ LinearMap.range
            (fderiv ℝ (fun w => (w.1, φ w)) w :
              ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ)) := by
  obtain ⟨δ, hδ, hcol⟩ := hS.exists_uniform_collar (a - 1) (b + 1)
  let C : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → Set (EuclideanSpace ℝ (Fin 3) × ℝ) := fun z =>
    {v | (z.2.2 ≤ 0 ∨ 1 ≤ z.2.2 → v = 0) ∧
      ∀ I V φ, IsFamilyChart (familyCarrier S) (fun u => (S u).coframe) I V φ →
        ∀ w ∈ I ×ˢ V, (w.1, φ w) = z → w.1 ∈ Icc a b →
          ((1 : ℝ), v) ∈ LinearMap.range (fderiv ℝ (fun w => (w.1, φ w)) w :
            ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ))}
  have hC : ∀ z, Convex ℝ (C z) := by
    intro z v hv v' hv' α β _ _ hαβ
    refine ⟨fun hz => by rw [hv.1 hz, hv'.1 hz, smul_zero, smul_zero, add_zero],
      fun I V φ h w hw hz hu => ?_⟩
    have h1 := Submodule.add_mem _ (Submodule.smul_mem _ α (hv.2 I V φ h w hw hz hu))
      (Submodule.smul_mem _ β (hv'.2 I V φ h w hw hz hu))
    simpa [Prod.smul_mk, hαβ] using h1
  have hh : Continuous fun z : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => z.2.2 := continuous_snd.snd
  obtain ⟨X, hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ))) (n := (⊤ : ℕ∞)) hC (by
    rintro ⟨u₀, x₀, t₀⟩
    by_cases hend : t₀ < δ ∨ 1 - δ < t₀
    · -- in the collars nothing moves
      refine ⟨{z | z.2.2 < δ ∨ 1 - δ < z.2.2}, IsOpen.mem_nhds ?_ hend, fun _ => 0,
        contMDiffOn_const, fun z hz => ⟨fun _ => rfl, fun I V φ h w hw hwz hu => ?_⟩⟩
      · exact (isOpen_lt hh continuous_const).union (isOpen_lt continuous_const hh)
      subst hwz
      refine h.mem_range_of_hasDerivAt hw (γ := fun s => (s, φ w)) (s₀ := w.1) rfl
        ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 (φ w))) ?_
      have hu' : Icc (a - 1) (b + 1) ∈ 𝓝 w.1 :=
        Icc_mem_nhds (sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos hu.1 zero_lt_one))
            (lt_add_of_le_of_pos hu.2 zero_lt_one)
      filter_upwards [hu'] with s hs
      show ((φ w).1, (φ w).2) ∈ (S s).carrier
      have hw' : ((φ w).1, (φ w).2) ∈ (S w.1).carrier := h.mapsTo hw
      rcases hz with hz | hz
      · exact ((hcol s hs _ _).1 hz).2 (((hcol _ (mem_of_mem_nhds hu') _ _).1 hz).1 hw')
      · exact ((hcol s hs _ _).2 hz).2 (((hcol _ (mem_of_mem_nhds hu') _ _).2 hz).1 hw')
    rw [not_or, not_lt, not_lt] at hend
    have hslab : IsOpen {z : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) | 0 < z.2.2 ∧ z.2.2 < 1} :=
      (isOpen_lt continuous_const hh).inter (isOpen_lt hh continuous_const)
    by_cases hT : (u₀, x₀, t₀) ∈ familyCarrier S ∩ Icc a b ×ˢ univ
    · -- near a point of the family: the velocity of a family of parametrizations
      obtain ⟨I₀, V₀, φ₀, h₀, q₀, hq₀, hu₀, hp₀⟩ := hS.exists_familyChart u₀ _ hT.1
      obtain ⟨N, P, hN, hzN, hP, hTN, -⟩ := h₀.exists_leftInverse (w₀ := (u₀, q₀)) ⟨hu₀, hq₀⟩
      simp only [hp₀] at hzN
      have hO : IsOpen (N ∩ P ⁻¹' (I₀ ×ˢ V₀)) :=
        hP.continuousOn.isOpen_inter_preimage hN h₀.isOpen_prod
      refine ⟨(N ∩ P ⁻¹' (I₀ ×ˢ V₀)) ∩ {z | 0 < z.2.2 ∧ z.2.2 < 1},
        (hO.inter hslab).mem_nhds ⟨⟨hzN, (hTN _ ⟨hT.1, hzN⟩).1⟩, by constructor <;> simp <;>
          linarith [hend.1, hend.2]⟩, fun z => fderiv ℝ φ₀ (P z) (1, 0), ?_, fun z hz => ?_⟩
      · rw [contMDiffOn_iff_contDiffOn]
        exact ((h₀.contDiffOn.fderiv_of_isOpen h₀.isOpen_prod le_rfl).comp
          (hP.mono fun z hz => hz.1.1) fun z hz => hz.1.2).clm_apply contDiffOn_const
      refine ⟨fun h => h.elim (fun h => absurd hz.2.1 h.not_gt) fun h => absurd hz.2.2 h.not_gt,
        fun I V φ h w hw hwz _ => ?_⟩
      have hzT : z ∈ familyCarrier S := hwz ▸ h.mapsTo hw
      obtain ⟨hPz, hgz⟩ := hTN z ⟨hzT, hz.1.1⟩
      have := h.fderiv_graph_mem_range h₀ hw hPz (hgz.trans hwz.symm) (1, 0)
      rwa [h₀.fderiv_graph_apply hPz] at this
    · -- away from the family
      refine ⟨(familyCarrier S ∩ Icc a b ×ˢ univ)ᶜ ∩ {z | 0 < z.2.2 ∧ z.2.2 < 1},
        ((hS.isClosed_inter a b).isOpen_compl.inter hslab).mem_nhds
          ⟨hT, by constructor <;> simp <;> linarith [hend.1, hend.2]⟩,
        fun _ => 0, contMDiffOn_const, fun z hz => ⟨fun _ => rfl, fun I V φ h w hw hwz hu => ?_⟩⟩
      exact absurd ⟨hwz ▸ h.mapsTo hw, hwz ▸ ⟨hu, mem_univ _⟩⟩ hz.1)
  exact ⟨X, contMDiff_iff_contDiff.mp X.contMDiff, fun z hz => (hX z).1 hz,
    fun h w hw hu => (hX _).2 _ _ _ h w hw rfl hu⟩

end Knot.LinkCobordism.IsSmoothFamily
