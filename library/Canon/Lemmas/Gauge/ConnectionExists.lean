/-
Existence of connections on smooth principal bundles.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Existence of connections

Over a trivialising open set the Maurer–Cartan form of the coordinate in the group is a connection.  A
smooth partition of unity on the base glues these forms.

## Main results

* `PrincipalBundle.IsSmooth.nonempty_connections`: connections exist.
-/

open Bundle MulOpposite Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle.IsSmooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{0} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- Near every point of the base there is a one-form on the total space that is a connection there. -/
theorem exists_localConnection (hP : P.IsSmooth IM I I') (b : M) :
    ∃ U : Set M, IsOpen U ∧ b ∈ U ∧ ∃ Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G,
      ContMDiffOn I'.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle I' P.E => @id E (Θ v.1 v.2))
        {v | P.proj v.1 ∈ U} ∧
      ∀ p : P.E, P.proj p ∈ U →
        (∀ g v, Θ (op g • p) (mfderiv I' I' (fun q : P.E => op g • q) p v) =
          LieGroup.adjoint I G g⁻¹ (Θ p v)) ∧
        ∀ ξ : GroupLieAlgebra I G, Θ p (mfderiv I I' (fun a : G => op a • p) 1 ξ) = ξ := by
  obtain ⟨e, hb, hsm, hes, -⟩ := hP.exists_trivialization b
  have hπ := hP.contMDiff_proj
  have hV : IsOpen (P.proj ⁻¹' e.baseSet) := e.open_baseSet.preimage hπ.continuous
  have hτ : ContMDiffOn I' I ∞ (fun q => (e q).2) (P.proj ⁻¹' e.baseSet) := fun q hq =>
    contMDiffAt_snd.comp_contMDiffWithinAt q (hes.mono e.source_eq.ge q hq)
  have hd (c : G) {q : P.E} (hq : P.proj q ∈ e.baseSet) :
      MDifferentiableAt I' I (fun y => c * (e y).2) q :=
    (contMDiffAt_const.mul (hτ.contMDiffAt (hV.mem_nhds hq))).mdifferentiableAt (by simp)
  refine ⟨e.baseSet, e.open_baseSet, hb, fun q => mfderiv I' I (fun y => (e q).2⁻¹ * (e y).2) q,
    ?_, fun p hp => ⟨fun g v => ?_, fun ξ => ?_⟩⟩
  · refine ((LieGroup.contMDiff_maurerCartan I).comp_contMDiffOn
      (hτ.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hV.uniqueMDiffOn)).congr fun v hv => ?_
    refine (mfderiv_comp_apply_of_eq (g := fun h : G => (e v.1).2⁻¹ * h) (f := fun q => (e q).2)
      v.1 ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
      ((hτ.contMDiffAt (hV.mem_nhds hv)).mdifferentiableAt (by simp)) rfl v.2).trans ?_
    exact congrArg (fun L : E' →L[ℝ] E => mfderiv I I (fun h : G => (e v.1).2⁻¹ * h) (e v.1).2
      (L v.2)) (mfderivWithin_of_isOpen hV hv).symm
  · have hg : MDifferentiableAt I' I' (fun q : P.E => op g • q) p :=
      (hP.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt I I (fun h : G => g⁻¹ * h * g⁻¹⁻¹) 1 :=
      ((contMDiff_const.mul contMDiff_id).mul contMDiff_const).mdifferentiableAt
        (n := ∞) (by simp)
    refine (mfderiv_comp_apply_of_eq (g := fun y => (e (op g • p)).2⁻¹ * (e y).2)
      (f := fun q : P.E => op g • q) p (hd _ (by rwa [P.proj_smul])) hg rfl v).symm.trans ?_
    refine Eq.trans ?_ (mfderiv_comp_apply_of_eq (g := fun h : G => g⁻¹ * h * g⁻¹⁻¹)
      (f := fun y => (e p).2⁻¹ * (e y).2) p hc (hd _ hp) (inv_mul_cancel _) v)
    refine congrArg (fun L : E' →L[ℝ] E => L v) (EventuallyEq.mfderiv_eq ?_)
    filter_upwards [hV.mem_nhds hp] with y hy
    simp only [Function.comp_apply, hsm _ (e.mem_source.2 hp), hsm _ (e.mem_source.2 hy),
      mul_inv_rev, inv_inv, mul_assoc]
  · refine (mfderiv_comp_apply_of_eq (g := fun y => (e p).2⁻¹ * (e y).2)
      (f := fun a : G => op a • p) 1 (hd _ hp) ((hP.contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) (by simp) ξ).symm.trans ?_
    rw [show (fun y => (e p).2⁻¹ * (e y).2) ∘ (fun a : G => op a • p) = id from funext fun a => by
      simp [hsm _ (e.mem_source.2 hp)], mfderiv_id]
    rfl

/-- Every smooth principal bundle over a σ-compact manifold of finite dimension has a connection. -/
theorem nonempty_connections [FiniteDimensional ℝ EM] [T2Space M] [SigmaCompactSpace M]
    (hP : P.IsSmooth IM I I') :
    (P.connections I I' hP : Set (∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)).Nonempty
    := by
  choose U hU hbU A hA h using hP.exists_localConnection
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ U hU
    fun b _ => mem_iUnion.2 ⟨b, hbU b⟩
  have hmem {b x : M} (hb : b ∈ ρ.finsupport x) : x ∈ U b :=
    hρ b (subset_tsupport _ ((ρ.mem_finsupport x).1 hb))
  let Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G := fun p =>
    ∑ b ∈ ρ.finsupport (P.proj p), ρ b (P.proj p) • A b p
  have hΘ (p : P.E) (v : TangentSpace I' p) : Θ p v =
      ∑ b ∈ ρ.finsupport (P.proj p), ρ b (P.proj p) • A b p v := by
    simp [Θ]
  have hπ : ContMDiff I'.tangent IM ∞ fun v : TangentBundle I' P.E => P.proj v.1 :=
    hP.contMDiff_proj.comp (Bundle.contMDiff_proj (TangentSpace I'))
  refine ⟨Θ, fun v => ?_, fun g p v => ?_, fun p ξ => ?_⟩
  · have hs : ContMDiffAt I'.tangent 𝓘(ℝ, E) ∞ (fun w : TangentBundle I' P.E =>
        ∑ b ∈ ρ.fintsupport (P.proj v.1), ρ b (P.proj w.1) • @id E (A b w.1 w.2)) v := by
      refine ContMDiffAt.sum fun b hb => ((ρ b).contMDiff.comp hπ).contMDiffAt.smul
        ((hA b).contMDiffAt (((hU b).preimage hπ.continuous).mem_nhds
          (hρ b ((ρ.mem_fintsupport_iff _ _).1 hb))))
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hπ.continuous.continuousAt.eventually (ρ.eventually_finsupport_subset _)]
      with w hw
    refine (hΘ w.1 w.2).trans (Finset.sum_subset hw fun b _ hb => ?_)
    rw [show ρ b (P.proj w.1) = 0 from not_not.1 fun h0 => hb ((ρ.mem_finsupport _).2 h0), zero_smul]
  · rw [hΘ, hΘ, P.proj_smul, map_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [(h b p (hmem hb)).1, map_smul]
  · refine (hΘ p _).trans ((Finset.sum_congr rfl fun b hb =>
      congrArg (ρ b (P.proj p) • ·) ((h b p (hmem hb)).2 ξ)).trans ?_)
    rw [← Finset.sum_smul, ρ.sum_finsupport _ (mem_univ _), one_smul]

end PrincipalBundle.IsSmooth
