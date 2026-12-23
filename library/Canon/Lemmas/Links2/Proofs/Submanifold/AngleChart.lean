/-
Charts of a three-manifold in which a knot is an axis, measured by the angle.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.AxisChart
import Canon.Published2.Submanifold.SliceChart

/-!
# Two notions of an angle chart of a knot

The charts `Canon.IsAxisChart` of the proofs belong to a knot parametrised by the points of the unit
circle and exclude the antipode of the given point; the official ones,
`Published2.Submanifold.IsAngleChart`, belong to a knot with a real parameter of period `2π` and say
nothing about the antipode.  Since charts are continuous it does not lie in their domains either.
So for one and the same knot both kinds of charts agree.

## Main result

* `Published2.Links.Submanifold.isAxisChart_iff_isAngleChart`
-/

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Published2.Links.Submanifold

open Canon Published2.Submanifold

/-- The angle of a point of the circle measured from another point. -/
theorem angleChart_exp_add {t s : ℝ} (hs : s ∈ Ioo (-π) π) :
    Circle.exp (t + s) ∈ (angleChart (Circle.exp t)).source ∧
      angleChart (Circle.exp t) (Circle.exp (t + s)) 0 = s := by
  have hu : WithLp.toLp 2 (fun _ => s) ∈ (angleChart (Circle.exp t)).target := hs
  have e : (angleChart (Circle.exp t)).symm (WithLp.toLp 2 fun _ => s) = Circle.exp (t + s) :=
    (Circle.exp_add t s).symm
  rw [← e]
  exact ⟨(angleChart _).map_target hu, by rw [(angleChart _).right_inv hu]⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {t : ℝ} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- The antipode of the given point does not lie in the domain of an angle chart. -/
theorem notMem_source_of_isAngleChart {K : Knot.Link (𝓡 3) M 1} (h : IsAngleChart K t φ) :
    K 0 (t + π) ∉ φ.source := by
  intro hπ
  have hK : Continuous fun s => K 0 (t + s) :=
    (K.contMDiff 0).continuous.comp (continuous_const.add continuous_id)
  have hlim : Tendsto (fun s => φ (K 0 (t + s)) 0) (𝓝 π) (𝓝 (φ (K 0 (t + π)) 0)) :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto
      _).comp ((φ.continuousAt hπ).tendsto.comp hK.continuousAt)
  have hsrc : ∀ᶠ s in 𝓝 π, K 0 (t + s) ∈ φ.source :=
    hK.continuousAt.eventually (φ.open_source.mem_nhds hπ)
  have h1 : φ (K 0 (t + π)) 0 = π := by
    refine tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds)
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] π) (𝓝 π)).congr' ?_)
    filter_upwards [hsrc.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsLT (neg_lt_self Real.pi_pos)] with s hs hs'
    exact (h.apply_zero s hs' hs).symm
  have h2 : φ (K 0 (t + π)) 0 = -π := by
    have hsub : Tendsto (fun s => s - 2 * π) (𝓝[>] π) (𝓝 (-π)) := by
      have : Tendsto (fun s => s - 2 * π) (𝓝 π) (𝓝 (π - 2 * π)) := tendsto_id.sub_const _
      rw [show π - 2 * π = -π by ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds) (hsub.congr' ?_)
    filter_upwards [hsrc.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT (show π < 3 * π by linarith [Real.pi_pos])] with s hs hs'
    have e : K 0 (t + (s - 2 * π)) = K 0 (t + s) := by
      rw [← add_sub_assoc]
      exact (K.periodic 0).sub_eq _
    rw [← e] at hs ⊢
    exact (h.apply_zero _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ hs).symm
  linarith [Real.pi_pos]

/-- **The two notions of an angle chart agree**: for a knot given with both kinds of parameters, the
axis charts of the proofs are the official angle charts. -/
theorem isAxisChart_iff_isAngleChart {K : Circle → M} {K' : Knot.Link (𝓡 3) M 1}
    (hK : ∀ t, K' 0 t = K (Circle.exp t)) :
    IsAxisChart K (Circle.exp t) φ ↔ IsAngleChart K' t φ := by
  have hcar : K'.carrier = range K := by
    ext x
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, Fin.exists_fin_one, hK]
    exact (Circle.exp_surjective.exists (p := fun z => K z = x)).symm
  have hperp : ∀ v : EuclideanSpace ℝ (Fin 3),
      MorseDynamics.perp v = 0 ↔ ∀ i ∈ ({0}ᶜ : Set (Fin 3)), v i = 0 := fun v => by
    rw [perp_eq_zero_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
    simp
  constructor
  · intro h
    refine ⟨⟨h.mem_atlas, fun x hx => ?_⟩, ?_, fun s hs hsrc => ?_⟩
    · rw [hcar, h.mem_range_iff x hx, hperp]
    · rw [hK]
      exact h.mem_source
    · rw [hK] at hsrc ⊢
      rw [h.apply_curve _ hsrc]
      simpa using (angleChart_exp_add hs).2
  · intro h
    have key : ∀ z, K z ∈ φ.source → ∃ s ∈ Ioo (-π) π, z = Circle.exp (t + s) := by
      intro z hz
      set s := Complex.arg (z / Circle.exp t : Circle) with hs
      have hz' : z = Circle.exp (t + s) := by
        rw [Circle.exp_add, hs, Circle.exp_arg, mul_div_cancel]
      refine ⟨s, ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne fun he => ?_⟩, hz'⟩
      refine notMem_source_of_isAngleChart h ?_
      rwa [hK, ← he, ← hz']
    refine ⟨h.mem_maximalAtlas, hK t ▸ h.mem_source, fun z hz => ?_, fun z hz => ?_, fun x hx => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := key z hz
      exact (angleChart_exp_add hs).1
    · obtain ⟨s, hs, rfl⟩ := key z hz
      have h0 := (h.mem_iff _ hz).1 (hcar ▸ mem_range_self _)
      rw [← hK] at hz h0 ⊢
      rw [(angleChart_exp_add hs).2]
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h.apply_zero s hs hz
      · rw [h0 i.succ (by simp)]
        simp
    · rw [← hcar, h.mem_iff x hx, hperp]

end Published2.Links.Submanifold
