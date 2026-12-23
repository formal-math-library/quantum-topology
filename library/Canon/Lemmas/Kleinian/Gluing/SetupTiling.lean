/-
The tilings of the deformed domains of the gluing setting, for discrete groups.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscTiling
import Canon.Lemmas.Kleinian.Gluing.SetupDomain

/-!
# The tilings of the deformed domains of the gluing setting

A discrete group acts with finite multiplicity on a quasidisc that its stabiliser preserves, and
the translates of the discs are separated, so each group acts with finite multiplicity off its
invariant set.  So every deformed domain has a fundamental set.

## Main results

* `Kleinian.Gluing.Setup.discreteTopology_glued`: the stabilisers are discrete.
* `Kleinian.Gluing.Setup.exists_finite_multiplicity`: the finite multiplicity.
* `Kleinian.Gluing.Setup.exists_isTiling`: the fundamental sets.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint
open Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning Kleinian.PoincareSeries

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J}

/-- **The stabilisers are discrete** if the groups are. -/
theorem discreteTopology_glued (hS : S.IsValid)
    (hdisc : ∀ i, DiscreteTopology (S.frame i).group) (j : J) :
    DiscreteTopology (S.glued j).group := by
  set m := S.chart j
  have hmem : ∀ a : (S.glued j).group,
      m⁻¹ * (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * m ∈
        (S.frame (S.piece j)).group := fun a => by
    rw [← (hS.carries j).mem_group]
    simpa [m, mul_assoc] using hS.glued_le j a.2
  let f : (S.glued j).group → (S.frame (S.piece j)).group := fun a => ⟨_, hmem a⟩
  have := hdisc (S.piece j)
  exact DiscreteTopology.of_continuous_injective (f := f)
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
    fun a b h => Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))

/-- **Finite multiplicity off the invariant sets.** -/
theorem exists_finite_multiplicity (hS : S.IsValid)
    (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
    (hdisc : ∀ i, DiscreteTopology (S.frame i).group) {i : I} {u : OnePoint ℂ}
    (hu : u ∉ (S.frame i).boundary) :
    ∃ V ∈ 𝓝 u, {a : (S.frame i).group | (sphereMoebius
      (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) '' V ∩ V).Nonempty}.Finite := by
  obtain ⟨j, rfl, g, hg, w, hw, hwu⟩ := hS.cover i u hu
  obtain ⟨c⟩ := hQ j
  have hHV : ∀ a ∈ (S.glued j).group, ∀ z ∈ S.disc j,
      ∃ w ∈ S.disc j, sphereMoebius a (z : OnePoint ℂ) = (w : OnePoint ℂ) := fun a ha z hz => by
    obtain ⟨v, hv, he⟩ := hS.mapsTo j a ha (mem_image_of_mem _ hz)
    exact ⟨v, hv, he.symm⟩
  obtain ⟨W, hW, hfin⟩ := exists_finite_disc c.differentiableOn_toFun c.injOn_toFun c.image_eq hHV
    (discreteTopology_glued hS hdisc j) hw
  set m := S.chart j * g with hm
  refine ⟨(fun v => sphereMoebius m v) ⁻¹' ((↑) '' (W ∩ S.disc j)),
    (continuous_sphereMoebius m).continuousAt.preimage_mem_nhds (by
      change (w : OnePoint ℂ) = sphereMoebius m u at hwu
      rw [← hwu]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds
        (Filter.inter_mem hW (c.isOpen.mem_nhds hw))), ?_⟩
  refine Set.Finite.of_finite_image (f := fun a : (S.frame (S.piece j)).group =>
    S.chart j * (g * (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * g⁻¹) * (S.chart j)⁻¹)
    ((hfin.image Subtype.val).subset ?_) ?_
  · rintro _ ⟨a, ⟨_, ⟨p, ⟨y, hy, hyp⟩, rfl⟩, ⟨q, hq, hqp⟩⟩, rfl⟩
    have hp' : p ∈ S.translate j (g * a) := by
      refine ⟨q, hq.2, ?_⟩
      simpa [hm, mul_assoc] using hqp
    obtain ⟨-, hb⟩ := hS.precise j j rfl (g * a * g⁻¹)
      (mul_mem (mul_mem hg a.2) (inv_mem hg))
      ⟨sphereMoebius g p, (S.mem_translate_mul).1 (by rw [one_mul]; exact ⟨y, hy.2, hyp⟩),
        (S.mem_translate_mul).1 (by rwa [inv_mul_cancel_right])⟩
    refine ⟨⟨_, hb⟩, ⟨q, ⟨y, hy, OnePoint.coe_injective ?_⟩, hq.1⟩, rfl⟩
    set b := S.chart j * (g * (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * g⁻¹) *
      (S.chart j)⁻¹
    obtain ⟨v, -, he⟩ := hHV b hb y hy.2
    rw [coe_planeMap b (he ▸ OnePoint.coe_ne_infty v), hqp, hyp]
    beta_reduce
    rw [← Equiv.Perm.mul_apply, ← map_mul, ← Equiv.Perm.mul_apply, ← map_mul]
    simp [b, hm, mul_assoc]
  · exact fun a _ b _ h => Subtype.ext
      (mul_left_cancel (mul_right_cancel (mul_left_cancel (mul_right_cancel h))))

/-- **Every deformed domain has a fundamental set.** -/
theorem exists_isTiling (hS : S.IsValid) (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
    (hdisc : ∀ i, DiscreteTopology (S.frame i).group) {i : I} (x : Deformation (S.frame i)) :
    ∃ F, IsTiling (fun b : x.deformedGroup => planeMap b) x.domain F :=
  have := hS.countable i
  x.exists_isTiling_domain (isClosed_boundary hS i)
    fun _ hu => exists_finite_multiplicity hS hQ hdisc hu

end Kleinian.Gluing.Setup
