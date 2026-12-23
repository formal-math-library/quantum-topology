import Canon.Lemmas.BandInsulator.SymmorphicBundles
import Canon.Lemmas.KTheory.KaroubiInverse
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Continuity in the group of the action of a twisting

The distinguished subgroup of a twisting acts trivially on the space. If it has finite index, as for
a crystal, the action is continuous in the element of the group for every group topology in which
that subgroup is closed, and a circle in the group acts trivially. The action on a twisted bundle is
continuous if the circle and the subgroup are open in the extended group.

## Main results

* `KTheory.EquivariantTwist.continuous_act_prod`: continuity in both variables.
* `KTheory.EquivariantTwist.act_circle`: a circle in the group acts trivially.
* `KTheory.TwistedBundle.continuous_op_prod`: continuity of the action on a twisted bundle.
-/

noncomputable section

open Bundle Topology AltlandZirnbauer

namespace KTheory

namespace EquivariantTwist

variable (τ : EquivariantTwist)

/-- **The action is continuous in both variables** for every group topology in which the
distinguished subgroup is closed. -/
theorem continuous_act_prod [τ.kernel.FiniteIndex] [TopologicalSpace τ.sym]
    [IsTopologicalGroup τ.sym] (h : IsClosed (τ.kernel : Set τ.sym)) :
    Continuous fun p : τ.sym × τ.space => τ.act p.1 p.2 := by
  have ho : IsOpen (τ.kernel : Set τ.sym) := τ.kernel.isOpen_of_isClosed_of_finiteIndex h
  refine continuous_iff_continuousAt.2 fun ⟨g, x⟩ => ?_
  have hg : {k : τ.sym | g⁻¹ * k ∈ τ.kernel} ∈ 𝓝 g :=
    (ho.preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp [τ.kernel.one_mem])
  refine ((τ.act g).continuous.comp continuous_snd).continuousAt.congr ?_
  filter_upwards [prod_mem_nhds hg Filter.univ_mem] with ⟨k, y⟩ hk
  have h := τ.act_mul g (g⁻¹ * k) y
  rw [mul_inv_cancel_left, τ.act_kernel _ hk.1] at h
  exact h.symm

/-- **A circle in the group acts trivially**: each of its elements is a power that lies in the
distinguished subgroup. -/
theorem act_circle [τ.kernel.FiniteIndex] (f : Circle →* τ.sym) (z : Circle) (x : τ.space) :
    τ.act (f z) x = x := by
  have := τ.normal
  have hn : (τ.kernel.index : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  have hz : Circle.exp (Complex.arg z / τ.kernel.index) ^ τ.kernel.index = z := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn, Circle.exp_arg]
  rw [← hz, map_pow]
  exact τ.act_kernel _ (τ.kernel.pow_index_mem _) x

end EquivariantTwist

namespace TwistedBundle

variable {τ : EquivariantTwist} (E : TwistedBundle τ)

/-- **The action on a twisted bundle is continuous in both variables**, for every group topology on
the extended group in which the circle and the distinguished subgroup form an open subgroup, if the
phases are continuous in both variables. -/
theorem continuous_op_prod [TopologicalSpace τ.extension.carrier]
    [IsTopologicalGroup τ.extension.carrier] [TopologicalSpace τ.kernel]
    (ho : IsOpenEmbedding fun p : Circle × τ.kernel => τ.extension.ext.inl p.1 * τ.lift p.2)
    (hs : Continuous fun p : τ.kernel × τ.space => τ.scalar p.1 p.2) :
    Continuous fun p : τ.extension.carrier × TotalSpace ℂ E.bundle.E =>
      (⟨τ.liftAct p.1 p.2.proj, E.op p.1 rfl p.2.snd⟩ : TotalSpace ℂ E.bundle.E) := by
  refine continuous_iff_continuousAt.2 fun ⟨e, v⟩ => ?_
  have hφ : IsOpenEmbedding fun q : (Circle × τ.kernel) × TotalSpace ℂ E.bundle.E =>
      (e * (τ.extension.ext.inl q.1.1 * τ.lift q.1.2), q.2) :=
    ((Homeomorph.mulLeft e).isOpenEmbedding.comp ho).prodMap .id
  have key : ∀ (z : Circle) (n : τ.kernel) (x : τ.space) (w : E.bundle.E x),
      (⟨τ.liftAct e x, E.op e rfl (((z : ℂ) * τ.scalar n x) • w)⟩ : TotalSpace ℂ E.bundle.E) =
        ⟨τ.liftAct (e * (τ.extension.ext.inl z * τ.lift n)) x, E.op _ rfl w⟩ := fun z n x w => by
    have h₁ := (τ.liftAct_lift n x).symm
    have h₂ := (τ.liftAct_inl z x).symm
    have h₃ : x = τ.liftAct (τ.extension.ext.inl z * τ.lift n) x := by
      rw [τ.liftAct_mul, ← h₁, ← h₂]
    have h₄ : τ.liftAct e x = τ.liftAct (e * (τ.extension.ext.inl z * τ.lift n)) x := by
      rw [τ.liftAct_mul, ← h₃]
    rw [← op_mk_eq E _ h₄, E.op_mul e _ h₃ rfl, E.op_mul _ _ h₁ h₂, E.op_lift, E.op_inl, smul_smul]
  have hc : Continuous fun q : (Circle × τ.kernel) × TotalSpace ℂ E.bundle.E =>
      (⟨q.2.proj, ((q.1.1 : ℂ) * τ.scalar q.1.2 q.2.proj) • q.2.snd⟩ :
        TotalSpace ℂ E.bundle.E) := by
    have hp := E.bundle.continuous_proj.comp
      (continuous_snd (X := Circle × τ.kernel) (Y := TotalSpace ℂ E.bundle.E))
    exact (continuous_total_lincomb E.bundle hp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_subtype_val.comp (hs.comp ((continuous_snd.comp continuous_fst).prodMk hp))))
      (continuous_const (y := (0 : ℂ))) continuous_snd continuous_snd).congr fun q =>
        congrArg (TotalSpace.mk q.2.proj) (by rw [zero_smul, add_zero]; rfl)
  have h := ((E.continuous_op e).comp hc).congr fun q => key q.1.1 q.1.2 q.2.proj q.2.snd
  have hv := (hφ.continuousAt_iff (x := ((1, 1), v)) (g := fun p : τ.extension.carrier ×
    TotalSpace ℂ E.bundle.E => (⟨τ.liftAct p.1 p.2.proj, E.op p.1 rfl p.2.snd⟩ :
      TotalSpace ℂ E.bundle.E))).1 h.continuousAt
  simpa using hv

end TwistedBundle

end KTheory

end
