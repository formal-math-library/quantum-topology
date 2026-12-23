/-
Braid cobordisms keep the bidegree.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidValue
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Canon.Lemmas.SingularHomology.EulerUnion

/-!
# The degree of a braid cobordism

The surface of a braid cobordism is homeomorphic to the product of the cable with a segment, so its
Euler characteristic is `0` and the maps keep the bidegree.

## Main results

* `Lasagna.IsBraidDiagram.eulerCharacteristic_eq_zero`, `Lasagna.IsBraidDiagram.degree_eq`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function AlgebraicTopology

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L} {σ : CablePerm k} {γ : Strand k → ℝ → ℂ}
  {E : Diagram (fun _ : Unit => cable T k) (cable T k)}

theorem mem_cable_carrier_iff (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    p ∈ (cable T k).carrier ↔ ∃ (a : Strand k) (t : ℝ), p = strandCurve T a t := by
  constructor
  · rintro ⟨v, ⟨a, t, c, -, rfl⟩, rfl⟩
    exact ⟨a, t, rfl⟩
  · rintro ⟨a, t, rfl⟩
    exact ⟨_, ⟨a, t, 1, one_pos, rfl⟩, rfl⟩

theorem IsBraidDiagram.eulerCharacteristic_eq_zero (h : IsBraidPath σ γ)
    (hE : IsBraidDiagram T γ E) : eulerCharacteristic E.surface.carrier = 0 := by
  let I' := Icc (1 / 2 : ℝ) 1
  have : CompactSpace (cable T k).carrier := by
    obtain ⟨n, ⟨e⟩⟩ := (cable T k).exists_homeomorph_carrier
    exact e.compactSpace
  have : ContractibleSpace I' :=
    (convex_Icc _ _).contractibleSpace (Set.nonempty_Icc.2 (by norm_num))
  -- the parameters of the points of the cable
  have hex : ∀ p : (cable T k).carrier, ∃ q : Strand k × ℝ, p.1 = strandCurve T q.1 q.2 := fun p => by
    obtain ⟨a, t, e⟩ := (mem_cable_carrier_iff T k).1 p.2
    exact ⟨(a, t), e⟩
  choose par hpar using hex
  let f : (cable T k).carrier × I' → EuclideanSpace ℝ (Fin 4) := fun q =>
    strandSheet T γ (par q.1).1 (q.2, (par q.1).2)
  have heq : ∀ (a : Strand k) (θ : ℝ) (p : (cable T k).carrier), p.1 = strandCurve T a θ →
      ∀ r, strandSheet T γ (par p).1 (r, (par p).2) = strandSheet T γ a (r, θ) := by
    intro a θ p hp r
    obtain ⟨hi, hw, n, hn⟩ := T.injective ((hpar p).symm.trans hp)
    obtain e : (par p).1 = a := Strand.point_injective hi hw
    rw [e] at hn ⊢
    obtain ⟨n', hn'⟩ : ∃ n' : ℤ, (par p).2 = θ + n' * (2 * Real.pi) := by
      rcases a.direction_eq with hd | hd <;> rw [hd] at hn
      · exact ⟨n, by linarith⟩
      · exact ⟨-n, by push_cast; linarith⟩
    rw [hn', strandSheet_periodic]
  -- the continuous surjection from the parameters
  let π : Strand k × Icc 0 (2 * Real.pi) × I' → (cable T k).carrier × I' := fun q =>
    (⟨strandCurve T q.1 q.2.1, (mem_cable_carrier_iff T k).2 ⟨_, _, rfl⟩⟩, q.2.2)
  let : TopologicalSpace (Strand k) := ⊥
  have : DiscreteTopology (Strand k) := ⟨rfl⟩
  have hπc : Continuous π := by
    have hsc : ∀ a : Strand k, Continuous (strandCurve T a) := fun a =>
      (Knot.Tube.contMDiff_comp_curve (c₁ := fun t => a.direction * t) (T.contMDiff a.1)
        (contDiff_const.mul contDiff_id) contDiff_const).continuous
    exact continuous_prod_of_discrete_left.2 fun a => Continuous.prodMk
      (Continuous.subtype_mk ((hsc a).comp (continuous_subtype_val.comp continuous_fst)) _)
      continuous_snd
  have hπs : Surjective π := fun ⟨p, r⟩ => by
    refine ⟨((par p).1, ⟨toIcoMod Real.two_pi_pos 0 (par p).2, ⟨(toIcoMod_mem_Ico _ _ _).1, by
      simpa using (toIcoMod_mem_Ico Real.two_pi_pos 0 (par p).2).2.le⟩⟩, r), ?_⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    show strandCurve T (par p).1 (toIcoMod Real.two_pi_pos 0 (par p).2) = p.1
    rw [hpar p, toIcoMod, zsmul_eq_mul]
    exact (periodic_strandCurve T _).sub_int_mul_eq _
  have hq : Topology.IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπs
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have e : f ∘ π = fun q => strandSheet T γ q.1 (q.2.2, q.2.1) := funext fun q =>
      heq q.1 q.2.1 _ rfl _
    rw [e]
    exact continuous_prod_of_discrete_left.2 fun a =>
      (contDiff_strandSheet T a (h.1 a)).continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
  have hinj : Injective f := fun p q hpq => by
    have hr : ∀ r : I', (0 : ℝ) < r := fun r => by linarith [r.2.1]
    obtain ⟨e, er, n, hn⟩ := strandSheet_eq T γ (par p.1).1 (hr p.2) (hr q.2)
      (fun hi he => h.eq_of_meet p.2.2 hi he) hpq
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext er)
    rw [hpar p.1, hpar q.1, e]
    have hn' : (par q.1).2 = (par p.1).2 + n * (2 * Real.pi) := hn
    rw [hn', (periodic_strandCurve T _).int_mul n]
  have hr : Set.range f = E.surface.carrier := by
    rw [hE.2.1]
    ext x
    rw [mem_strandCylinders_iff]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, _, _, q.2.2, rfl⟩
    · rintro ⟨a, r, θ, hr, rfl⟩
      exact ⟨(⟨_, (mem_cable_carrier_iff T k).2 ⟨a, θ, rfl⟩⟩, ⟨r, hr⟩), heq a θ _ rfl r⟩
  obtain ⟨N, -, hK⟩ := (cable T k).exists_isHomologyFinite_carrier
  rw [← eulerCharacteristic_eq_of_homeomorph
      (((hfc.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)),
    eulerCharacteristic_eq_of_homotopyEquiv
        ((((ContinuousMap.HomotopyEquiv.refl (cable T k).carrier).prodCongr
      (ContractibleSpace.hequiv_unit I').some)).trans
        (Homeomorph.prodPUnit (cable T k).carrier).toHomotopyEquiv)]
  exact hK

/-- **The maps of braids keep the bidegree.** -/
theorem IsBraidDiagram.degree_eq (h : IsBraidPath σ γ) (hE : IsBraidDiagram T γ E) (N : ℕ)
    (d : ℤ × ℤ) : E.surface.degree N (fun _ : Unit => d) = d := by
  simp [Surface.degree, hE.eulerCharacteristic_eq_zero h]

end Lasagna

end
