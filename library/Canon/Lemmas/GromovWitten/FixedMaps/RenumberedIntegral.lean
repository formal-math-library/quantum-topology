/-
Integrals over the curves at the vertices of a graph that is numbered anew.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.IntersectionData
import Canon.Lemmas.GromovWitten.FixedMaps.GraphIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.Renumbering
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Integral

/-!
# Renumberings keep the integrals

The moduli spaces of the curves at the vertices of a graph are permuted when the vertices get new
numbers, and the marked points of the curves get new numbers, too.  Integration over the product of
these spaces does not depend on the numbers.

## Main results

* `GromovWitten.FixedMaps.graphIntegral_prod_projections`: cross products in any order.
* `GromovWitten.FixedMaps.IsRenumbering.graphIntegral_pullback`
-/

open AlgebraicTopology FurtherTheory Function GromovWitten.TorusKnotBrane StableMappingClass.Recon
open StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

/-- **Relabelling keeps the integrals.** -/
theorem integral_pullback_relabelModuli {g g' n n' : ℕ} (hg : g = g') (σ : Fin n ≃ Fin n')
    (x : ComplexCohomology (Moduli g' n')) :
    DeligneMumford.integral g n (ComplexCohomology.pullback (relabelModuli hg σ : C(_, _)) x) =
      DeligneMumford.integral g' n' x := by
  subst hg
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  by_cases h : 2 < 2 * g + n
  · refine Eq.trans ?_ (integral_pullback_relabel DeligneMumford.isDeligneMumford_data h σ x)
    exact congrArg (fun f => DeligneMumford.integral g n (ComplexCohomology.pullback f x))
      (DeligneMumford.relabel_eq σ).symm
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 h)
    have := DeligneMumford.subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    exact congrArg _ (Subsingleton.elim _ _)

variable {a b : ℕ} {g n g' n' : Fin a ⊕ Fin b → ℕ}

/-- The integral of a cross product of homogeneous classes taken in any order. -/
theorem graphIntegral_prod_projections (hs : ∀ v, 2 < 2 * g v + n v)
    {x : ∀ v, ComplexCohomology (Moduli (g v) (n v))} (hx : ∀ v, ∃ k, IsPureDegree k (x v))
    {l : List (Fin a ⊕ Fin b)} (hl : l.Nodup) (hmem : ∀ v, v ∈ l) :
    graphIntegral g n (l.map fun v =>
        ComplexCohomology.pullback ⟨fun y => y v, continuous_apply v⟩ (x v)).prod =
      ∏ v, DeligneMumford.integral (g v) (n v) (x v) := by
  obtain ⟨l, rfl⟩ : ∃ l' : List (Fin (a + b)), l'.map finSumFinEquiv.symm = l :=
    ⟨l.map finSumFinEquiv, by simp⟩
  rw [graphIntegral, CurveGraph.integral, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_list_prod, List.map_map, List.map_map, ← finSumFinEquiv.symm.prod_comp]
  refine Eq.trans ?_ (productIntegral_prod_projections
    (integralFacts_of_isDeligneMumford DeligneMumford.isDeligneMumford_data)
    (gs := fun i => g (finSumFinEquiv.symm i)) (ns := fun i => n (finSumFinEquiv.symm i))
    (fun i => hs _) (.refl _) (fun i => x (finSumFinEquiv.symm i)) (fun i => hx _) (hl.of_map _)
    fun i => (List.mem_map_of_injective finSumFinEquiv.symm.injective).1
      (hmem (finSumFinEquiv.symm i)))
  refine congrArg (fun F => DeligneMumford.productIntegral _ _ (l.map F).prod) (funext fun i => ?_)
  refine (singularCohomologyRingMap_map ℂ _ _ _).trans
    (congrArg (ComplexCohomology.pullback · _) (ContinuousMap.ext fun y => ?_))
  exact Equiv.piCongrLeft_apply_apply (fun v => Moduli (g v) (n v)) finSumFinEquiv.symm y i

/-- Cross products of homogeneous classes span the classes of the product. -/
theorem exists_mem_span_prod_projections (x : ComplexCohomology (∀ v, Moduli (g v) (n v))) :
    ∃ l : List (Fin a ⊕ Fin b), l.Nodup ∧ (∀ v, v ∈ l) ∧ x ∈ Submodule.span ℂ
      {z | ∃ y : ∀ v, ComplexCohomology (Moduli (g v) (n v)), (∀ v, ∃ k, IsPureDegree k (y v)) ∧
        (l.map fun v =>
          ComplexCohomology.pullback ⟨fun u => u v, continuous_apply v⟩ (y v)).prod = z} := by
  refine ⟨(List.finRange (a + b)).map finSumFinEquiv.symm,
    (List.nodup_finRange _).map finSumFinEquiv.symm.injective,
    fun v => List.mem_map.2 ⟨finSumFinEquiv v, List.mem_finRange _, by simp⟩, ?_⟩
  let H : (∀ i : Fin (a + b), Moduli (g (finSumFinEquiv.symm i)) (n (finSumFinEquiv.symm i))) ≃ₜ
      (∀ v, Moduli (g v) (n v)) :=
    @Homeomorph.piCongrLeft _ _ (fun v => Moduli (g v) (n v)) _ finSumFinEquiv.symm
  obtain ⟨x, rfl⟩ : ∃ x', ComplexCohomology.pullback ⟨H.symm, H.symm.continuous⟩ x' = x := by
    refine ⟨ComplexCohomology.pullback ⟨H, H.continuous⟩ x,
      (singularCohomologyRingMap_map ℂ _ _ _).trans ?_⟩
    rw [show ContinuousMap.comp ⟨H, H.continuous⟩ ⟨H.symm, H.symm.continuous⟩ = .id _ from
      ContinuousMap.ext H.apply_symm_apply]
    exact DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) x
  induction mem_span_piClass (fun i k => DeligneMumford.finiteDimensional_cohomology
    (g (finSumFinEquiv.symm i)) (n (finSumFinEquiv.symm i)) k) x
      using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y, rfl⟩ : ∃ y' : ∀ v, ComplexCohomology (Moduli (g v) (n v)),
        (fun i => y' (finSumFinEquiv.symm i)) = y :=
      ⟨Equiv.piCongrLeft (fun v => ComplexCohomology (Moduli (g v) (n v))) finSumFinEquiv.symm y,
        funext fun i => Equiv.piCongrLeft_apply_apply _ _ _ _⟩
    refine Submodule.subset_span ⟨y, fun v => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.symm.surjective v
      exact hy i
    · rw [pullback_piClass, List.map_map, List.ofFn_eq_map]
      rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul t y _ hy => rw [map_smul]; exact Submodule.smul_mem _ t hy

/-- **Permuting the factors and relabelling the curves** keeps the integral over the product. -/
theorem graphIntegral_pullback (τ : Equiv.Perm (Fin a ⊕ Fin b)) (hg : ∀ v, g v = g' (τ v))
    (σ : ∀ v, Fin (n v) ≃ Fin (n' (τ v))) (x : ComplexCohomology (∀ v, Moduli (g' v) (n' v))) :
    graphIntegral g n (ComplexCohomology.pullback
      ((Homeomorph.piCongr τ fun v => relabelModuli (hg v) (σ v) :
        (∀ v, Moduli (g v) (n v)) ≃ₜ ∀ v, Moduli (g' v) (n' v)) : C(_, _)) x) =
      graphIntegral g' n' x := by
  by_cases hs : ∀ v, 2 < 2 * g' v + n' v
  swap
  · obtain ⟨v, hv⟩ := not_forall.1 hs
    have := isEmpty_moduli_of_le_two (not_lt.1 hv)
    have : IsEmpty (∀ v, Moduli (g' v) (n' v)) := ⟨fun y => isEmptyElim (y v)⟩
    have := DeligneMumford.subsingleton_cohomology_of_isEmpty (X := ∀ v, Moduli (g' v) (n' v))
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  have hs' (v) : 2 < 2 * g v + n v := by
    rw [hg, Fin.equiv_iff_eq.1 ⟨σ v⟩]
    exact hs _
  obtain ⟨l, hl, hmem, hx⟩ := exists_mem_span_prod_projections x
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    rw [graphIntegral_prod_projections hs hy hl hmem, ← Equiv.prod_comp τ]
    obtain ⟨l, rfl⟩ : ∃ l' : List (Fin a ⊕ Fin b), l'.map τ = l := ⟨l.map τ.symm, by simp⟩
    refine Eq.trans ?_ ((graphIntegral_prod_projections hs' (x := fun v =>
      ComplexCohomology.pullback ⟨relabelModuli (hg v) (σ v), (relabelModuli _ _).continuous⟩
        (y (τ v))) (fun v => (hy _).imp fun k hk => hk.pullback _) (hl.of_map _)
      fun v => (List.mem_map_of_injective τ.injective).1 (hmem (τ v))).trans
        (Finset.prod_congr rfl fun v _ => integral_pullback_relabelModuli (hg v) (σ v) _))
    rw [map_list_prod, List.map_map, List.map_map]
    refine congrArg (fun F => graphIntegral g n (l.map F).prod) (funext fun v => ?_)
    refine (singularCohomologyRingMap_map ℂ _ _ _).trans (Eq.trans ?_
      (singularCohomologyRingMap_map ℂ _ _ _).symm)
    refine congrArg (ComplexCohomology.pullback · _) (ContinuousMap.ext fun u => ?_)
    exact Equiv.piCongr_apply_apply _ _ _ _
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
  | smul t y _ hy => rw [map_smul, map_smul, map_smul, hy]

/-- **A renumbering keeps the integral** over the curves at the vertices. -/
theorem IsRenumbering.graphIntegral_pullback {g d h n e : ℕ} {Γ Γ' : FixedGraph g d h a b e}
    {m m' : Fin n → Fin a ⊕ Fin b} {ρ : Renumbering a b e} (hρ : IsRenumbering ρ Γ m Γ' m')
    (x : ComplexCohomology (∀ v, Moduli (Γ'.genus v) (numPoints Γ' m' v))) :
    graphIntegral (fun v => Γ.genus v) (numPoints Γ m)
        (ComplexCohomology.pullback (hρ.homeomorph : C(_, _)) x) =
      graphIntegral (fun v => Γ'.genus v) (numPoints Γ' m') x :=
  FixedMaps.graphIntegral_pullback ρ.vertex (fun v => congrArg Fin.val (hρ.genus v).symm)
    hρ.label x

end GromovWitten.FixedMaps
