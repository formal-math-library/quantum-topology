/-
Equations and parameters of links.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold.EquationSystem

/-!
# Equations and parameters of links

A link in a closed oriented 3-manifold has a tube.  The disc coordinate of the tube is an equation
of the link, and the circle coordinate extends the parameters of its arcs.

## Main results

* `Knot.Link.exists_isEquationSystem`: the equation.
* `Knot.Link.exists_parameter`: the parameter of an arc as a smooth function near the arc.
-/

open Function Manifold Set Topology
open scoped ContDiff

namespace Knot.Link

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}

/-- **The equation of a link** in a closed oriented 3-manifold. -/
theorem exists_isEquationSystem (L : Link (𝓡 3) M n) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (O : Set M) (g : M → ℂ), L.carrier ⊆ O ∧
      IsEquationSystem (𝓡 3) L.carrier (fun _ : Unit => O) fun _ => g := by
  obtain ⟨T⟩ := L.nonempty_tube_of_compactSpace o
  have h1 (x : M) : ∃ w : ℂ, ∀ i p, T i p = x → p.2 = w := by
    by_cases hx : ∃ i p, T i p = x
    · obtain ⟨i, p, rfl⟩ := hx
      exact ⟨p.2, fun j q hq => (T.injective hq).2.1⟩
    · exact ⟨0, fun i p hp => (hx ⟨i, p, hp⟩).elim⟩
  choose g hg using h1
  have hgT (i p) : g (T i p) = p.2 := (hg _ i p rfl).symm
  have hgs (i p) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g (T i p) := by
    have h1 := T.isLocalDiffeomorphAt_self i p
    refine (contDiff_snd.contMDiff.contMDiffAt.comp _
      h1.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h1.localInverse.open_source.mem_nhds h1.localInverse_mem_source] with y hy
    rw [← h1.localInverse_right_inv hy, hgT, h1.localInverse_right_inv hy]
    rfl
  have hK (x) : x ∈ L.carrier ↔ ∃ i t, T i (t, 0) = x := by
    simp only [T.core]
    exact mem_carrier
  refine ⟨⋃ i, range (T i), g, fun x hx => ?_,
    { isOpen := fun _ => isOpen_iUnion fun i => (T.isOpenMap i).isOpen_range
      contMDiffOn := fun _ x hx => ?_
      eq_zero_iff := fun {_ x} hx => ?_
      surjective := fun {_ x} hx _ => ?_
      isConformalAt := fun _ _ => .refl g _ }⟩
  · obtain ⟨i, t, ht⟩ := (hK x).1 hx
    exact mem_iUnion.2 ⟨i, _, ht⟩
  all_goals
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
  · exact (hgs i p).contMDiffWithinAt
  · rw [hgT, hK]
    exact ⟨fun h => ⟨i, p.1, congrArg (T i) (Prod.ext rfl h.symm)⟩,
      fun ⟨j, t, h⟩ => (T.injective h).2.1.symm⟩
  · have h1 := mfderiv_comp p ((hgs i p).mdifferentiableAt (by simp))
      ((T.isLocalDiffeomorphAt_self i p).contMDiffAt.mdifferentiableAt (by simp))
    have h2 : g ∘ T i = Prod.snd := funext (hgT i)
    rw [h2, mfderiv_eq_fderiv, fderiv_snd] at h1
    exact fun w => ⟨_, (DFunLike.congr_fun h1 ((0 : ℝ), (w : ℂ))).symm⟩

/-- **The parameter of an arc** of a link extends to a smooth function near the arc, which has
derivative one along the link. -/
theorem exists_parameter (L : Link (𝓡 3) M n) (o : Manifold.Orientation (𝓡 3) M) (i : Fin n)
    {V : Set ℝ} (hV : IsOpen V) (hi : InjOn (L i) V) :
    ∃ (D : Set M) (l : M → ℝ), IsOpen D ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ l D ∧
      D ∩ L.carrier = L i '' V ∧ (∀ s ∈ V, l (L i s) = s) ∧
        ∀ j t, L j t ∈ D → HasDerivAt (fun t => l (L j t)) 1 t := by
  obtain ⟨T⟩ := L.nonempty_tube_of_compactSpace o
  have hT : ∀ p ∈ V ×ˢ (univ : Set ℂ), ∀ q ∈ V ×ˢ (univ : Set ℂ), T i p = T i q → p = q := by
    rintro ⟨s, w⟩ hs ⟨t, z⟩ ht h
    obtain ⟨-, hw, k, hk⟩ := T.injective h
    have h1 : L i s = L i t := by
      rw [show s = t + k * (2 * Real.pi) by linarith]
      exact (L.periodic i).int_mul k t
    exact Prod.ext (hi hs.1 ht.1 h1) hw
  have h1 (x : M) : ∃ s : ℝ, ∀ p ∈ V ×ˢ (univ : Set ℂ), T i p = x → p.1 = s := by
    by_cases hx : ∃ p ∈ V ×ˢ (univ : Set ℂ), T i p = x
    · obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p.1, fun q hq h => congrArg Prod.fst (hT q hq p hp h)⟩
    · exact ⟨0, fun p hp h => (hx ⟨p, hp, h⟩).elim⟩
  choose l hl using h1
  have hlT : ∀ p ∈ V ×ˢ (univ : Set ℂ), l (T i p) = p.1 := fun p hp => (hl _ p hp rfl).symm
  have hVo : IsOpen (V ×ˢ (univ : Set ℂ)) := hV.prod isOpen_univ
  refine ⟨T i '' (V ×ˢ univ), l, T.isOpenMap i _ hVo, ?_, ?_, fun s hs => ?_, fun j t ht => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := T.isLocalDiffeomorphAt_self i p
    refine ((contDiff_fst.contMDiff.contMDiffAt.comp _
      h1.localInverse_contMDiffAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
    have h2 : h1.localInverse (T i p) = p := h1.localInverse_left_inv h1.localInverse_mem_target
    filter_upwards [h1.localInverse.open_source.mem_nhds h1.localInverse_mem_source,
      h1.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hVo.mem_nhds (h2.symm ▸ hp))]
      with y hy hyV
    rw [← h1.localInverse_right_inv hy, hlT _ hyV, h1.localInverse_right_inv hy]
    rfl
  · ext x
    constructor
    · rintro ⟨⟨⟨s, w⟩, hs, rfl⟩, hx⟩
      obtain ⟨j, t, ht⟩ := mem_carrier.1 hx
      rw [← T.core] at ht
      obtain ⟨-, rfl, -⟩ := T.injective ht
      exact ⟨s, hs.1, (T.core i s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨(s, 0), ⟨hs, mem_univ _⟩, T.core i s⟩, mem_carrier.2 ⟨i, s, rfl⟩⟩
  · rw [← T.core, hlT _ ⟨hs, mem_univ _⟩]
  · obtain ⟨⟨s, w⟩, hs, h2⟩ := ht
    rw [← T.core] at h2
    obtain ⟨rfl, rfl, k, hk⟩ := T.injective h2
    refine ((hasDerivAt_id t).add_const ((k : ℝ) * (2 * Real.pi))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_add_const ((k : ℝ) * (2 * Real.pi))).continuousAt.eventually_mem
      (hV.mem_nhds (by
        rw [← hk, add_sub_cancel]
        exact hs.1))] with u hu
    rw [← (L.periodic i).int_mul k u, ← T.core, hlT _ ⟨hu, mem_univ _⟩]
    rfl

end Knot.Link
