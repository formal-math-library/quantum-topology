/-
Logarithms of circle-valued maps off a disc in space.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.SingularHomology.KnotComplement
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.TietzeExtension

/-!
# Logarithms off a disc in space

The complement of a disc in the three-sphere has the homology of a point, however wildly the disc
is embedded.  So every map of it to the circle is the exponential of a real function.  A circle
map on a compact set in space which has a logarithm on the frontier off the disc extends to such a
complement; hence it has a logarithm off the disc.

* `FurtherProofs.ContactClass.DualCore.exists_log_of_isAcyclic`
* `FurtherProofs.ContactClass.DualCore.exists_log_off_disc`
-/

open Set Metric Topology

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- A circle map on a locally path connected space with the homology of a point has a
logarithm. -/
theorem exists_log_of_isAcyclic {S : Type} [TopologicalSpace S] {A : Set S}
    [LocallyPathConnectedSpace A] (h : SingularHomology.IsAcyclic (ModuleCat.of ℤ ℤ) A)
    (w : C(A, Circle)) : ∃ G : C(A, ℝ), ∀ x, Circle.exp (G x) = w x := by
  have := h.pathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty A)
  have hc : commutator (FundamentalGroup A x₀) = ⊤ :=
    (Hurewicz.subsingleton_homology_one_iff_commutator (B₀ := ModuleCat.of ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ) x₀).1 (ModuleCat.isZero_iff_subsingleton.1 (h.2 1 one_ne_zero))
  let q := (Circle.fundamentalGroupEquiv (w x₀)).toMonoidHom.comp (FundamentalGroup.map w x₀)
  refine Circle.exists_lift_of_forall_map_eq_one w x₀ fun α => ?_
  have h1 : q α = 1 := Abelianization.commutator_subset_ker q (hc ▸ Subgroup.mem_top α)
  exact (Circle.fundamentalGroupEquiv (w x₀)).injective (h1.trans (map_one _).symm)

/-- A circle map on a compact set in space that has a logarithm on the frontier off a disc has
one off the disc. -/
theorem exists_log_off_disc {P : Set (ℂ × ℝ)} (hP : IsCompact P) {F : closedBall (0 : ℂ) 1 → ℂ × ℝ}
    (hF : IsEmbedding F) (u : C(P, Circle)) {θ : ℂ × ℝ → ℝ}
    (hθ : ContinuousOn θ (frontier P \ range F))
    (hθu : ∀ x : P, (x : ℂ × ℝ) ∈ frontier P \ range F → Circle.exp (θ x) = u x) :
    ∃ L : ℂ × ℝ → ℝ, ContinuousOn L (P \ range F) ∧
      ∀ x : P, (x : ℂ × ℝ) ∉ range F → Circle.exp (L x) = u x := by
  classical
  -- space as an open part of the sphere
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let φ : OnePoint (ℂ × ℝ) ≃ₜ S := onePointEquivSphereOfFinrankEq (by simp)
  let j : ℂ × ℝ → S := fun x => φ (x : OnePoint (ℂ × ℝ))
  have hj : IsOpenEmbedding j := φ.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  let r := (hj.toOpenPartialHomeomorph j).symm
  have hr : ∀ x, r (j x) = x := fun x => (hj.toOpenPartialHomeomorph j).left_inv (mem_univ x)
  have hrc : ContinuousOn r (range j) := by
    have := (hj.toOpenPartialHomeomorph j).continuousOn_symm
    simpa using this
  -- the complement of the disc
  let h : C(closedBall (0 : ℂ) 1, S) := ⟨j ∘ F, hj.continuous.comp hF.continuous⟩
  have hh : Function.Injective h := hj.injective.comp hF.injective
  have hjF : ∀ x, j x ∈ (range h)ᶜ ↔ x ∉ range F := fun x => by
    refine not_congr ⟨fun ⟨z, hz⟩ => ⟨z, hj.injective hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg j hz⟩⟩
  obtain ⟨d⟩ := Metric.nonempty_homeomorph_closedBall_cube ℂ Complex.finrank_real_complex
  have hX : SingularHomology.IsAcyclic (ModuleCat.of ℤ ℤ) (range h)ᶜ :=
    SingularHomology.isAcyclic_compl_range_of_homeomorph_cube_of_homeomorph_sphere (n := 3)
      (ModuleCat.of ℤ ℤ) (Homeomorph.refl S) d h hh
  have hXo : IsOpen (range h)ᶜ := (isCompact_range h.continuous).isClosed.isOpen_compl
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) S
  have : LocallyPathConnectedSpace ↥(range h)ᶜ := hXo.locallyPathConnectedSpace
  -- the logarithm on the frontier extends
  have hfP : frontier P ⊆ P := hP.isClosed.frontier_subset
  have hK : IsClosed {x : ↥(range h)ᶜ | (x : S) ∈ j '' frontier P} :=
    ((hP.of_isClosed_subset isClosed_frontier hfP).image
      hj.continuous).isClosed.preimage continuous_subtype_val
  obtain ⟨Θ, hΘ⟩ := ContinuousMap.exists_restrict_eq hK
    ⟨fun x : {x : ↥(range h)ᶜ | (x : S) ∈ j '' frontier P} => θ (r x), by
      refine hθ.comp_continuous (hrc.comp_continuous (by fun_prop) fun x => ?_) fun x => ?_
      · exact (image_subset_range j _) x.2
      · obtain ⟨y, hy, hyx⟩ := x.2
        rw [← hyx, hr]
        exact ⟨hy, (hjF y).1 (hyx ▸ x.1.2)⟩⟩
  have hΘ' : ∀ (y : ℂ × ℝ) (hy : y ∉ range F), y ∈ frontier P → Θ ⟨j y, (hjF y).2 hy⟩ = θ y :=
    fun y hy hyP => by
      have := congrArg (fun f => f ⟨⟨j y, (hjF y).2 hy⟩, mem_image_of_mem j hyP⟩) hΘ
      simpa [hr] using this
  -- the circle map on the complement of the disc
  let v : ℂ × ℝ → Circle := fun x => if hx : x ∈ P then u ⟨x, hx⟩ else 1
  have hvu : ∀ x : P, v x = u x := fun x => dif_pos x.2
  have hv : ContinuousOn v P := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun x => (hvu x).symm
  let w : ↥(range h)ᶜ → Circle := fun x =>
    if (x : S) ∈ j '' P then v (r x) else Circle.exp (Θ x)
  have hw1 : ContinuousOn w {x | (x : S) ∈ j '' P} := by
    have h1 : ContinuousOn (fun x : S => v (r x)) (j '' P) :=
      hv.comp (hrc.mono (image_subset_range j P)) fun x ⟨y, hy, hyx⟩ => by rwa [← hyx, hr]
    exact (h1.comp continuous_subtype_val.continuousOn fun x hx => hx).congr fun x hx => if_pos hx
  have hw2 : ContinuousOn w {x | (x : S) ∉ j '' interior P} := by
    refine (Circle.exp.continuous.comp Θ.continuous).continuousOn.congr fun x hx => ?_
    by_cases hxP : (x : S) ∈ j '' P
    · obtain ⟨x, hxF⟩ := x
      obtain ⟨y, hy, rfl⟩ := hxP
      have hyf : y ∈ frontier P \ range F :=
        ⟨⟨subset_closure hy, fun h' => hx (mem_image_of_mem j h')⟩, (hjF y).1 hxF⟩
      show ite _ _ _ = Circle.exp (Θ _)
      rw [if_pos (mem_image_of_mem j hy), hr, hΘ' y hyf.2 hyf.1]
      exact (hvu ⟨y, hy⟩).trans (hθu ⟨y, hy⟩ hyf).symm
    · exact if_neg hxP
  have hw : Continuous w := by
    rw [← continuousOn_univ]
    refine (hw1.union_of_isClosed hw2 ?_ ?_).mono fun x _ => ?_
    · exact (hP.image hj.continuous).isClosed.preimage continuous_subtype_val
    · exact ((hj.isOpenMap _ isOpen_interior).preimage continuous_subtype_val).isClosed_compl
    · by_cases hx : (x : S) ∈ j '' P
      · exact Or.inl hx
      · exact Or.inr fun h' => hx (image_mono interior_subset h')
  obtain ⟨G, hG⟩ := exists_log_of_isAcyclic hX ⟨w, hw⟩
  let L : ℂ × ℝ → ℝ := fun x => if hx : x ∉ range F then G ⟨j x, (hjF x).2 hx⟩ else 0
  have hL : ∀ x (hx : x ∉ range F), L x = G ⟨j x, (hjF x).2 hx⟩ := fun x hx => dif_pos hx
  refine ⟨L, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (G.continuous.comp ((hj.continuous.comp continuous_subtype_val).subtype_mk
      fun x : ↥(P \ range F) => (hjF x).2 x.2.2)).congr fun x => (hL x x.2.2).symm
  · rw [hL x hx, hG]
    show ite _ _ _ = _
    rw [if_pos (mem_image_of_mem j x.2), hr]
    exact hvu x

end FurtherProofs.ContactClass.DualCore

end
