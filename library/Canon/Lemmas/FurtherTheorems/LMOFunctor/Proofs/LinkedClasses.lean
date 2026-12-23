/-
The classes of the leaves of flat models of linked Y-graphs.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Models
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.PushOffClasses
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedFamily

/-!
# The leaves of linked Y-graphs in flat models

The bracket of Y-graphs which are linked as a diagram is that of flat models with disjoint images,
and the parallels of the leaves of these models have the classes of the diagram.

## Main results

* `FurtherTheorems.LMOFunctor.circleClass_parallel_eq_core`: off the core of another leaf a parallel
  has the class of its core.
* `FurtherTheorems.LMOFunctor.IsLinkedFamily.isLeafBracket`: the flat models and their classes.
-/

open Set Metric Topology Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

variable {g f n m : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}

/-- Off the core of another leaf the parallel of a leaf has the class of its core. -/
theorem circleClass_parallel_eq_core {J : Fin n → ℝ × ℂ → P.space.carrier} (hJ : IsLeafModel P J)
    {s s₀ : Fin n × Fin 3} (hs : s ≠ s₀) (γ : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀}))
    (hγ : ∀ z, (γ z).1 = leafPoint P J s (leafParallelMap z)) :
    ∃ γ' : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀}),
      (∀ z, (γ' z).1 = leafPoint P J s (leafCoreMap z)) ∧ circleClass γ = circleClass γ' := by
  have hoff : ∀ p ∈ leafDomain, leafPoint P J s p ∉ leafCore P J s₀ := fun p hp ⟨z, hz⟩ =>
    hs ((hJ.leafPoint_eq_iff (leafCoreMap_mem_leafDomain z) hp).1 hz).1.symm
  have hmem : ∀ r ∈ Icc (1 : ℝ) (101 / 100), ∀ z : Circle,
      ((0, ((r * leafRadius z : ℝ) : ℂ) * z) : ℝ × ℂ) ∈ leafDomain := fun r hr z =>
    leafRadius_smul_mem_leafDomain z ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨⟨fun z => ⟨_, hoff _ (leafCoreMap_mem_leafDomain z)⟩,
    ((hJ.continuousOn_leafPoint s).comp_continuous leafCoreMap.continuous
      leafCoreMap_mem_leafDomain).subtype_mk _⟩, fun z => rfl, Eq.symm ?_⟩
  refine circleClass_eq_of_slide
    (F := fun r z => leafPoint P J s (0, ((r * leafRadius z : ℝ) : ℂ) * z))
    (a := 1) (b := 101 / 100) (by norm_num) ?_ (fun r hr z => hoff _ (hmem r hr z))
    (fun z => by simp [leafCoreMap]) hγ
  refine (hJ.continuousOn_leafPoint s).comp (Continuous.continuousOn ?_) fun q hq => hmem _ hq.1 _
  unfold leafRadius
  fun_prop

/-- **Flat models of linked Y-graphs.**  A surgery bracket of Y-graphs which are linked as the
diagram `D` is the bracket along flat models with disjoint images whose leaves have the classes of
`D`. -/
theorem IsLinkedFamily.isLeafBracket {k : Bool → Circle → Space} {ε : ℤˣ}
    (hk : LinksWith k ε) {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f}
    {S : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
      Fin (S v).numEdges × Bool}
    {χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ →
      P.space.carrier}
    {leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves} {leg : Fin m → ℝ × ℂ → P.space.carrier}
    (h : IsLinkedFamily k D col P S ends χ leafAt leg) {M₀ : LagrangianClass g f}
    {x : yGraphClass M₀ →₀ ℚ} (hx : IsSurgeryBracket M₀ P S x) : IsLeafBracket ε M₀ D col P x := by
  obtain ⟨J, R, W, hJ, hR, hW, hval⟩ :=
    exists_straightModels h.isAtlas h.bijective_leafAt h.ends_leafAt hx
  refine ⟨J, R, W, hJ, ?_, hR, hW⟩
  have hcore : ∀ (s : Fin n × Fin 3) (z : Circle), leafPoint P J s (leafCoreMap z) =
      P.map (χ s.1 (Sum.inl (leafAt s.1 s.2)) (0, (z : ℂ))) := fun s z => by
    simpa [leafPoint, leafCoreMap] using
      congrArg P.map (hval s.1 s.2 z 1 ⟨le_rfl, by norm_num⟩)
  have hparallel : ∀ (s : Fin n × Fin 3) (z : Circle), leafPoint P J s (leafParallelMap z) =
      P.map (χ s.1 (Sum.inl (leafAt s.1 s.2)) (0, ((101 / 100 : ℝ) : ℂ) * z)) := fun s z =>
    congrArg P.map (hval s.1 s.2 z _ ⟨by norm_num, le_rfl⟩)
  refine ⟨fun s s₀ l l' hl hl' m' γ hm' hγ => ?_, fun a b hab γ γ₀ hγ hγ₀ => ?_,
    fun a b s₀ hab ha hb γ hγ => ?_⟩
  · obtain ⟨c, d, hc, hc0, -, hd, hpush⟩ := h.exists_isPushOff
    have hn : ∀ r ∈ Icc (1 : ℝ) (3 / 2), ∀ z : Circle, ‖(r : ℂ) * z‖ ∈ Icc (1 : ℝ) (3 / 2) :=
      fun r hr z => by
        rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hr.1])]
    -- the core of the leaf at `s₀` is that of its push-off
    have hA : leafCore P J s₀ = range fun z : Circle => P.map (leg l' (0, (z : ℂ))) :=
      congrArg range (funext fun z => (hcore s₀ z).trans
        (congrArg P.map (h.core_leg s₀.1 s₀.2 l' hl' z)))
    have hne : ∀ r ∈ Ioc (1 : ℝ) (101 / 100), ∀ (z z' : Circle) (i : Fin m),
        leg l (0, (r : ℂ) * z) ≠ leg i (0, (z' : ℂ)) := by
      intro r hr z z' i e
      have h1 := congrArg norm (h.leg_inj l i _ _ (hn r ⟨hr.1.le, by linarith [hr.2]⟩ z)
        (by rw [Circle.norm_coe]; norm_num) e).2
      rw [norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [hr.1])] at h1
      exact hr.1.ne' h1
    have hoff : ∀ r ∈ Ioc (1 : ℝ) (101 / 100), ∀ z : Circle,
        P.map (leg l (0, (r : ℂ) * z)) ∉ leafCore P J s₀ := by
      intro r hr z hz
      rw [hA] at hz
      obtain ⟨z', e⟩ := hz
      exact hne r hr z z' l' (P.isOrientedPiece.1.injective e).symm
    have hcont : ContinuousOn (fun q : ℝ × Circle => leg l (0, (q.1 : ℂ) * q.2))
        (Icc (1 : ℝ) (3 / 2) ×ˢ univ) :=
      (h.continuousOn_leg l).comp (Continuous.continuousOn (by fun_prop)) fun q hq => hn _ hq.1 _
    obtain ⟨H, hH, hH0, hH1, hHA⟩ := h.parallel_leg s.1 s.2 l hl
    let δ : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀}) :=
      ⟨fun z => ⟨P.map (leg l (0, ((101 / 100 : ℝ) : ℂ) * z)), hoff _ (by norm_num) z⟩,
        (P.isOrientedPiece.1.continuous.comp (hcont.comp_continuous
          (f := fun z : Circle => ((101 / 100 : ℝ), z)) (by fun_prop)
          fun z => ⟨by norm_num, mem_univ _⟩)).subtype_mk _⟩
    have hγδ : circleClass γ = circleClass δ := by
      refine circleClass_eq_of_family (fun t z => P.map (H t z))
        (P.isOrientedPiece.1.continuous.comp_continuousOn hH) (fun t ht z hz => ?_)
        (fun z => by rw [hγ, hparallel, hH0]) fun z => congrArg P.map (hH1 z).symm
      rw [hA] at hz
      obtain ⟨z', e⟩ := hz
      exact hHA t ht z l' z' (P.isOrientedPiece.1.injective e).symm
    rw [hγδ]
    exact circleClass_eq_meridian_of_isPushOff hc hc0 (hd l) (hd l') (hpush l) (hpush l') hcont
      (fun z z' => hne _ (by norm_num) z z' l) hA.subset hoff m' hm' δ fun z => rfl
  · obtain ⟨φ, β, hφ, hφi, hφo, hcirc⟩ := h.core_edge a b hab
    obtain ⟨γ', hγ', e⟩ := circleClass_parallel_eq_core hJ (fun e => D.pair_ne _ (e ▸ hab)) γ hγ
    rw [e]
    exact hk P hJ b a φ β hφ hφi hφo (fun z => ⟨(hcore a z).trans (congrArg P.map (hcirc z).1),
      (hcore b z).trans (congrArg P.map (hcirc z).2)⟩) γ' γ₀ hγ' hγ₀
  · obtain ⟨d, hd, hdisj⟩ := h.disc_edge a b hab
    obtain ⟨γ', hγ', e⟩ := circleClass_parallel_eq_core hJ ha.symm γ hγ
    rw [e]
    have hoff : ∀ w, P.map (d w) ∉ leafCore P J s₀ := fun w ⟨z, hz⟩ =>
      hdisj s₀ ha hb w z (P.isOrientedPiece.1.injective (hz.symm.trans (hcore s₀ z)))
    exact circleClass_eq_zero_of_disc γ' ⟨fun w => ⟨P.map (d w), hoff w⟩,
      (P.isOrientedPiece.1.continuous.comp d.continuous).subtype_mk hoff⟩ fun z =>
        Subtype.ext ((hγ' z).trans ((hcore a z).trans (congrArg P.map (hd z).symm)))

end FurtherTheorems.LMOFunctor

end
