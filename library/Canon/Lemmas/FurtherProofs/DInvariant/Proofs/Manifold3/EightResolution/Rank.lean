import Canon.Bordism.Ends
import Canon.Lemmas.AlgebraicTopology.UnionRank
import Canon.Lemmas.Manifold.SpherePointCocycle
import Canon.Lemmas.Manifold3.EightResolution.Step
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.EightResolution.Bordism

/-!
# The rank of the resolution

Every stage is obtained from a plane by gluing planes along `{a ≠ 0}`, a space with the homotopy
type of a circle.  So one cycle per sphere rationally spans the `2`-cycles of a stage.

* `FurtherProofs.DInvariant.Manifold3.EightResolution.Stage.IsRankBounded`: the property.
* `FurtherProofs.DInvariant.Manifold3.EightResolution.isRankBounded_baseStage`,
  `isRankBounded_step`: it holds along the construction. -/

open Set Topology AlgebraicTopology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open FurtherProofs.DInvariant

namespace EightResolution

open _root_.Manifold3.EightResolution

/-- The part of a plane where the coordinate `a` does not vanish. -/
@[reducible] def PuncturedPlane : Type := {p : ℂ × ℂ // p.1 ≠ 0}

/-- The direction of the coordinate `a`. -/
def puncturedDirection :
    C(PuncturedPlane, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  toFun p := ⟨‖p.1.1‖⁻¹ • !₂[p.1.1.re, p.1.1.im], by
    have h : ‖!₂[p.1.1.re, p.1.1.im]‖ = ‖p.1.1‖ := by
      rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_two]
      simp
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, h,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 p.2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : PuncturedPlane => p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    exact (h1.norm.inv₀ fun p => norm_ne_zero_iff.2 p.2).smul (by fun_prop)

/-- The circle in the plane `b = 0`. -/
def puncturedCircle :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, PuncturedPlane) where
  toFun v := ⟨(⟨(v : EuclideanSpace ℝ (Fin 2)) 0, (v : EuclideanSpace ℝ (Fin 2)) 1⟩, 0), by
    intro h
    have h0 : (v : EuclideanSpace ℝ (Fin 2)) 0 = 0 := congrArg Complex.re h
    have h1 : (v : EuclideanSpace ℝ (Fin 2)) 1 = 0 := congrArg Complex.im h
    refine one_ne_zero (α := ℝ) ((norm_eq_of_mem_sphere v).symm.trans ?_)
    rw [norm_eq_zero]
    ext i
    fin_cases i
    · exact h0
    · exact h1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
    exact Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk
      ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
      ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))

/-- The punctured plane deforms onto the circle. -/
def puncturedHomotopy :
    (puncturedCircle.comp puncturedDirection).Homotopy (ContinuousMap.id PuncturedPlane) where
  toFun q := ⟨((((q.1 : ℝ) + (1 - (q.1 : ℝ)) / ‖q.2.1.1‖ : ℝ) : ℂ) * q.2.1.1,
      ((q.1 : ℝ) : ℂ) * q.2.1.2), by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) q.2.2
    have ha : 0 < ‖q.2.1.1‖ := norm_pos_iff.2 q.2.2
    rcases q.1.2.1.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg h (div_nonneg (sub_nonneg.2 q.1.2.2) ha.le)
    · rw [← h, sub_zero, zero_add]
      positivity⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have ha : Continuous fun q : unitInterval × PuncturedPlane => q.2.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous fun q : unitInterval × PuncturedPlane => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((Complex.continuous_ofReal.comp (ht.add
      ((continuous_const.sub ht).div ha.norm fun q => norm_ne_zero_iff.2 q.2.2))).mul ha).prodMk
      ((Complex.continuous_ofReal.comp ht).mul (by fun_prop))
  map_zero_left p := by
    refine Subtype.ext (Prod.ext (Complex.ext ?_ ?_) ?_) <;>
      simp [puncturedCircle, puncturedDirection, div_eq_inv_mul] <;>
      exact Or.inl (by field_simp [norm_ne_zero_iff.2 p.2])
  map_one_left p := by simp

/-- The `1`-cycles of the punctured plane are rationally multiples of one cycle. -/
theorem exists_puncturedLoop :
    ∃ γ : singularChain PuncturedPlane 1, singularChainBoundary PuncturedPlane 1 γ = 0 ∧
      ∀ e : singularChain PuncturedPlane 1, singularChainBoundary PuncturedPlane 1 e = 0 →
        ∃ (m k : ℤ) (w : singularChain PuncturedPlane 2), m ≠ 0 ∧
          singularChainBoundary PuncturedPlane 2 w = m • e - k • γ := by
  obtain ⟨μ, hμ, hgen⟩ : ∃ μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1,
      singularChainBoundary _ 1 μ = 0 ∧ ∀ e, singularChainBoundary _ 1 e = 0 →
        ∃ (m k : ℤ) (w : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 2),
          m ≠ 0 ∧ singularChainBoundary _ 2 w = m • e - k • μ := by
    by_cases h : ∃ μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1,
        singularChainBoundary _ 1 μ = 0 ∧ ∀ w, singularChainBoundary _ 2 w ≠ μ
    · obtain ⟨μ, hμ, hμ'⟩ := h
      obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv (R := ℤ)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 1) one_ne_zero
      exact ⟨μ, hμ, fun e he =>
        exists_boundary_eq_zsmul_sub_zsmul_of_linearEquiv (n := 0) f hμ hμ' he⟩
    · refine ⟨0, map_zero _, fun e he => ?_⟩
      obtain ⟨w, hw⟩ : ∃ w, singularChainBoundary _ 2 w = e := by
        by_contra hn
        exact h ⟨e, he, fun w hw => hn ⟨w, hw⟩⟩
      exact ⟨1, 0, w, one_ne_zero, by simp [hw]⟩
  refine ⟨singularChainPush 1 puncturedCircle μ,
    by rw [singularChainBoundary_singularChainPush, hμ, map_zero], fun e he => ?_⟩
  obtain ⟨m, k, w, hm, hw⟩ := hgen (singularChainPush 1 puncturedDirection e)
    (by rw [singularChainBoundary_singularChainPush, he, map_zero])
  obtain ⟨v, hv⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy puncturedHomotopy e he
  refine ⟨m, k, m • v + singularChainPush 2 puncturedCircle w, hm, ?_⟩
  have hv' : singularChainBoundary PuncturedPlane 2 v =
      singularChainPush 1 (ContinuousMap.id PuncturedPlane) e -
        singularChainPush 1 (puncturedCircle.comp puncturedDirection) e := hv
  have hid : singularChainPush 1 (ContinuousMap.id PuncturedPlane) e = e := Finsupp.mapDomain_id
  rw [map_add, map_zsmul, hv', hid, singularChainBoundary_singularChainPush, hw, map_sub,
    map_zsmul, map_zsmul, singularChainPush_comp]
  module

/-- A space that is a plane and an open part meeting along the punctured plane gains at most one
generator from the plane. -/
theorem exists_spanning_plane {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (P : C(ℂ × ℂ, X)) (hP : IsOpenEmbedding P) (f : C(Y, X)) (hf : IsOpenEmbedding f)
    (hcov : ∀ x, x ∈ range P ∨ x ∈ range f) (hov : ∀ p, P p ∈ range f ↔ p.1 ≠ 0) {l : ℕ}
    (g : Fin l → singularChain Y 2) (hg : ∀ k, singularChainBoundary Y 2 (g k) = 0)
    (hG : IsRationallySpanning (range g)) :
    ∃ g' : Fin (l + 1) → singularChain X 2, (∀ k, singularChainBoundary X 2 (g' k) = 0) ∧
      IsRationallySpanning (range g') := by
  have : ContractibleSpace (range P) := hP.isEmbedding.toHomeomorph.symm.contractibleSpace
  let Φ : C(PuncturedPlane, X) := P.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hΦ : IsEmbedding Φ := hP.isEmbedding.comp IsEmbedding.subtypeVal
  have hrange : range Φ = range P ∩ range f := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨mem_range_self _, (hov _).2 p.2⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨⟨p, (hov p).1 hp⟩, rfl⟩
  have hmem : ∀ (n : ℕ) (c : singularChain PuncturedPlane n),
      singularChainPush n Φ c ∈ singularChainsIn X (range P ∩ range f) n := fun n c =>
    hrange ▸ singularChainPush_mem_singularChainsIn_of_forall n Φ mem_range_self c
  obtain ⟨γ, hγ, hγgen⟩ := exists_puncturedLoop
  refine exists_spanning_union f hf hP.isOpen_range (eq_univ_of_forall hcov) (hmem 1 γ)
    (by rw [singularChainBoundary_singularChainPush, hγ, map_zero]) ?_ g hg hG
  intro e he he0
  rw [← hrange] at he
  obtain ⟨e', rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hΦ he
  have he' : singularChainBoundary PuncturedPlane 1 e' = 0 := by
    apply singularChainPush_injective 0 hΦ.injective
    rw [map_zero]
    exact (singularChainBoundary_singularChainPush 1 Φ e').symm.trans he0
  obtain ⟨m, k, w, hm, hw⟩ := hγgen e' he'
  refine ⟨m, k, hm, singularChainPush 2 Φ w, hmem 2 w, ?_⟩
  rw [singularChainBoundary_singularChainPush, hw, map_sub, map_zsmul, map_zsmul]

namespace Stage

/-- One cycle per sphere rationally spans the `2`-cycles of the stage. -/
def IsRankBounded (S : Stage) : Prop :=
  ∃ g : Fin (1 + ∑ i, S.m i) → singularChain S.carrier 2,
    (∀ k, singularChainBoundary S.carrier 2 (g k) = 0) ∧ IsRationallySpanning (range g)

/-- The property passes to the prolonged stage. -/
theorem isRankBounded_step (S : Stage) {i : Fin 3} (hi : S.m i < bound i)
    (h : S.IsRankBounded) : (S.step hi).IsRankBounded := by
  obtain ⟨g, hg, hG⟩ := h
  have hsum : 1 + ∑ j, (S.step hi).m j = 1 + ∑ j, S.m j + 1 := by
    have hm : (S.step hi).m = Function.update S.m i (S.m i + 1) := rfl
    rw [hm, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp [Function.update] <;> omega
  unfold IsRankBounded
  rw [hsum]
  refine exists_spanning_plane ⟨S.newPlane i, (S.isOpenEmbedding_newPlane i).continuous⟩
    (S.isOpenEmbedding_newPlane i) ⟨S.old i, (S.isOpenEmbedding_old i).continuous⟩
    (S.isOpenEmbedding_old i) (fun x => ?_) (fun p => ?_) g hg hG
  · rcases S.exists_eq_newPlane_or_old i x with ⟨p, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl (mem_range_self p)
    · exact Or.inr (mem_range_self y)
  · constructor
    · rintro ⟨y, hy⟩
      exact ((S.newPlane_eq_old_iff i).1 hy.symm).1
    · intro hp
      exact ⟨_, (S.newPlane_of_ne i hp).symm⟩

end Stage

/-- The property holds for the first stage. -/
theorem isRankBounded_baseStage : baseStage.IsRankBounded := by
  have hsum : 1 + ∑ j, baseStage.m j = 0 + 1 := by simp [baseStage]
  unfold Stage.IsRankBounded
  rw [hsum]
  refine exists_spanning_plane (X := Ruled) (Y := ℂ × ℂ)
    ⟨Ruled.inl, Ruled.isOpenEmbedding_inl.continuous⟩ Ruled.isOpenEmbedding_inl
    ⟨Ruled.inr, Ruled.isOpenEmbedding_inr.continuous⟩ Ruled.isOpenEmbedding_inr
    (fun x => ?_) (fun p => ?_) Fin.elim0 (fun k => k.elim0) fun c hc => ?_
  · obtain ⟨p, h | h⟩ := Ruled.exists_eq_inl_or_inr x
    · exact Or.inl ⟨p, h.symm⟩
    · exact Or.inr ⟨p, h.symm⟩
  · constructor
    · rintro ⟨q, hq⟩
      exact (Ruled.inl_eq_inr_iff.1 hq.symm).1
    · intro hp
      exact ⟨blowup p, (Ruled.inl_eq_inr_iff.2 ⟨hp, rfl⟩).symm⟩
  · have : ContractibleSpace (univ : Set (ℂ × ℂ)) :=
      (Homeomorph.Set.univ (ℂ × ℂ)).contractibleSpace
    exact ⟨1, one_ne_zero, Submodule.mem_sup_right (by
      rw [one_smul]
      exact mem_range_boundary_of_contractibleSpace (U := univ)
        ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _) hc)⟩

namespace Resolution

variable (T : Resolution)

/-- **The filling has second Betti number at most eight.** -/
theorem finrank_relativeCohomology_le (hR : T.stage.IsRankBounded)
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) T.boundaryLink)
    (j : W.carrier → T.stage.carrier) (hj : Continuous j) (hinj : Function.Injective j)
    (hr : range j = {x | T.stage.rho x ≤ 1})
    (hM : ∀ c : singularChain T.Link 1, singularChainBoundary T.Link 1 c = 0 →
      ∃ (n : ℤ) (d : singularChain T.Link 2), n ≠ 0 ∧ singularChainBoundary T.Link 2 d = n • c) :
    FiniteDimensional ℝ (relativeCohomology ℝ W.carrier ℝ (range W.outEnd) 2) ∧
      Module.finrank ℝ (relativeCohomology ℝ W.carrier ℝ (range W.outEnd) 2) ≤ 8 := by
  obtain ⟨g, hg, hG⟩ := hR
  have hcl : IsClosedEmbedding j := hj.isClosedEmbedding hinj
  let e := hcl.isEmbedding.toHomeomorph
  let r : C(T.stage.carrier, W.carrier) :=
    ⟨fun x => e.symm ⟨T.stage.retract x, hr ▸ T.stage.retract_mem x⟩,
      e.symm.continuous.comp (Continuous.subtype_mk T.stage.continuous_retract _)⟩
  have hrj : r.comp ⟨j, hj⟩ = ContinuousMap.id W.carrier := by
    ext w
    have h1 : T.stage.retract (j w) = j w :=
      T.stage.retract_of_le (hr.subset (mem_range_self w))
    show e.symm _ = w
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext h1
  have h8 : 1 + ∑ i, T.stage.m i = 8 := by rw [T.m_eq]; simp [bound, Fin.sum_univ_three]
  obtain ⟨h1, h2⟩ := finrank_relativeCohomology_le_of_spanning (N := T.Link) W.outEnd
    (W.outEnd.continuous.isClosedEmbedding fun _ _ h =>
      (Prod.ext_iff.1 (W.injective_outCollar h)).2).isEmbedding
    hM ⟨j, hj⟩ r hrj g hg hG
  exact ⟨h1, h2.trans h8.le⟩

end Resolution

end EightResolution

end FurtherProofs.DInvariant.Manifold3
