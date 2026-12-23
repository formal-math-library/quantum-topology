/-
The abelianised group of a link in an integral homology sphere is free abelian on the meridians.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Knot.ComplementInclusion
import Canon.Lemmas.Knot.MeridianInfiniteOrder
import Canon.Lemmas.Manifold3.SurgeryOfHomologySphere
import Canon.Lemmas.FurtherTheorems.Torres.Sublink

/-!
# The abelianised group of a link in an integral homology sphere

In a 3-manifold with perfect fundamental group the meridians of a link generate the abelianised
group of the link, since a homomorphism to a commutative group that kills them factors through the
group of the manifold.  In an integral homology sphere the meridian of a component has infinite
order in the first homology of the complement of this component, so it is counted by a
homomorphism to the integers, and the abelianised group of the link is free abelian on the
meridians.

## Main results

* `FurtherTheorems.Torres.eq_one_of_killsLoop_meridianCurve`: the meridians generate.
* `FurtherTheorems.Torres.exists_monoidHom_meridianCurve`: the abelianisation.
-/

open scoped Manifold ContDiff unitInterval
open FundamentalGroup Knot

noncomputable section

namespace FurtherTheorems.Torres

section Generation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [PathConnectedSpace M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- **The meridians generate the abelianised group of a link.**  In a manifold with perfect
fundamental group a homomorphism from the group of a link to a commutative group that kills the
meridians is trivial. -/
theorem eq_one_of_killsLoop_meridianCurve (T : Tube L) {x : L.complement}
    (hM : Subsingleton (Abelianization (FundamentalGroup M (x : M)))) {A : Type*} [CommGroup A]
    {φ : FundamentalGroup L.complement x →* A} (hφ : ∀ i, KillsLoop φ (meridianCurve T i)) :
    φ = 1 := by
  let e : Fin 0 ↪ Fin n := Function.Embedding.ofIsEmpty
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_map_sublinkInclusion T e φ fun i _ => hφ i
  let h : (L.sublink e).complement ≃ₜ M :=
    (Homeomorph.setCongr (Set.eq_univ_of_forall fun y =>
      (Link.mem_complement _ _).2 fun i => i.elim0)).trans (Homeomorph.Set.univ M)
  obtain ⟨ψ', hψ'⟩ := exists_monoidHom_comp_map_homeomorph h ψ
  have h1 : ∀ y, ψ' y = 1 := fun y => by
    have hM' : Subsingleton (Abelianization (FundamentalGroup M (h (sublinkInclusion L e x)))) := hM
    rw [← Abelianization.lift_apply_of ψ' y, Subsingleton.elim (Abelianization.of y) 1, map_one]
  rw [← hψ, ← hψ']
  exact MonoidHom.ext fun y => h1 _

/-- **The homomorphism that counts the meridians of one component.**  It exists when the meridian
has infinite order in the first homology of the complement of this component. -/
theorem exists_monoidHom_meridianCurve_single (T : Tube L) {x : L.complement}
    (hM : Subsingleton (Abelianization (FundamentalGroup M (x : M)))) (j : Fin n)
    (hinj : Function.Injective fun k : ℤ => T.meridianHomology j ^ k) :
    ∃ χ : FundamentalGroup L.complement x →* Multiplicative ℤ,
      ∀ i g, RepresentsLoop g (meridianCurve T i) →
        χ g = Multiplicative.ofAdd (if i = j then 1 else 0) := by
  have hpc := T.isPathConnected_compl_range j
  have : PathConnectedSpace ↥(Set.range (L j))ᶜ := isPathConnected_iff_pathConnectedSpace.1 hpc
  -- the complement of the component alone
  have hM' : Subsingleton (Abelianization (FundamentalGroup M (T.framingBase j : M))) :=
    (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (T.framingBase j : M)
      (x : M))).abelianizationCongr.toEquiv.subsingleton
  obtain ⟨φ, -, -, hφ⟩ := Abelianization.exists_monoidHom_ker_eq_commutator_of_zpow_injective
    (T.zpowers_abelianization_meridian_of_subsingleton j hpc (T.meridianLoop j) (fun _ => rfl) hM')
    hinj
  let r := PathConnectedSpace.somePath (L.complementInclusion j x) (T.framingBase j)
  refine ⟨(φ.comp (fundamentalGroupMulEquivOfPath r).toMonoidHom).comp
    (FundamentalGroup.map (L.complementInclusion j) x), fun i g hg => ?_⟩
  have hg' := hg.map (L.complementInclusion j)
  split_ifs with hij
  · subst hij
    refine (RepresentsLoop.map_eq φ ((representsLoop_mulEquivOfPath_iff r).2 hg')
      (representsLoop_fromPath (T.meridianLoop i) _ fun s => Subtype.ext ?_)).trans hφ
    show T i (0, ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ)) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))
    rw [Circle.coe_exp]
    simp
  · rw [MonoidHom.comp_apply, hg'.eq_one_iff_nullhomotopic.2, map_one, ofAdd_zero]
    exact ((representsLoop_meridianClass T i).map _).eq_one_iff_nullhomotopic.1
      (Link.map_complementInclusion_meridianClass_of_ne T hij)

/-- **The abelianised group of a link on the meridians.**  In a manifold with perfect fundamental
group, let the meridians have infinite order in the first homology of the complements of their
components.  Then the group of the link has a homomorphism onto `ℤⁿ` with kernel the commutator
subgroup that sends the meridians of the `i`-th component to the `i`-th basis vector. -/
theorem exists_monoidHom_meridianCurve_of_injective (T : Tube L) (x : L.complement)
    (hM : Subsingleton (Abelianization (FundamentalGroup M (x : M))))
    (hinj : ∀ j, Function.Injective fun k : ℤ => T.meridianHomology j ^ k) :
    ∃ ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ),
      Function.Surjective ψ ∧ ψ.ker = commutator (FundamentalGroup L.complement x) ∧
        ∀ i g, RepresentsLoop g (meridianCurve T i) →
          ψ g = Multiplicative.ofAdd (Pi.single i 1) := by
  choose χ hχ using fun j => exists_monoidHom_meridianCurve_single T hM j (hinj j)
  have := isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  choose m hm using fun i => exists_representsLoop x (meridianCurve T i)
  let ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ) :=
    (MulEquiv.funMultiplicative (Fin n) ℤ).symm.toMonoidHom.comp (MonoidHom.pi χ)
  have hψ : ∀ i g, RepresentsLoop g (meridianCurve T i) →
      ψ g = Multiplicative.ofAdd (Pi.single i 1) := fun i g hg => by
    apply Multiplicative.toAdd.injective
    funext j
    refine (congrArg Multiplicative.toAdd (hχ j i g hg)).trans ?_
    rw [toAdd_ofAdd, toAdd_ofAdd, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  -- the class with given coordinates
  let E : Multiplicative (Fin n → ℤ) →* Abelianization (FundamentalGroup L.complement x) :=
    { toFun := fun v => ∏ i, Abelianization.of (m i) ^ (v.toAdd i)
      map_one' := by simp
      map_mul' := fun v v' => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hE : ∀ i, E (Multiplicative.ofAdd (Pi.single i 1)) = Abelianization.of (m i) := fun i => by
    show ∏ k, Abelianization.of (m k) ^ ((Pi.single i 1 : Fin n → ℤ) k) = _
    rw [Finset.prod_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zpow_zero]) (by simp),
      Pi.single_eq_same, zpow_one]
  have hEψ : Abelianization.of / E.comp ψ = 1 :=
    eq_one_of_killsLoop_meridianCurve T hM fun i => KillsLoop.of_representsLoop (hm i) (by
      rw [MonoidHom.div_apply, MonoidHom.comp_apply, hψ i _ (hm i), hE, div_self'])
  have hE' : ∀ g, Abelianization.of g = E (ψ g) := fun g =>
    div_eq_one.1 (DFunLike.congr_fun hEψ g)
  refine ⟨ψ, fun v => ?_, ?_, hψ⟩
  · obtain ⟨g, hg⟩ : ∃ g, Abelianization.of g = E v := QuotientGroup.mk_surjective _
    refine ⟨g, ?_⟩
    have h : Abelianization.lift ψ (E v) = v := by
      show Abelianization.lift ψ (∏ i, Abelianization.of (m i) ^ (v.toAdd i)) = v
      apply Multiplicative.toAdd.injective
      funext k
      simp [hψ _ _ (hm _), toAdd_prod, Finset.sum_apply, Pi.single_apply]
    rw [← Abelianization.lift_apply_of ψ g, hg, h]
  · ext g
    rw [MonoidHom.mem_ker, ← Abelianization.ker_of, MonoidHom.mem_ker]
    refine ⟨fun h => by rw [hE', h, map_one], fun h => ?_⟩
    rw [← Abelianization.lift_apply_of ψ g, h, map_one]

end Generation

/-- **The abelianised group of a link in an integral homology sphere.**  The group of the link has
a homomorphism onto `ℤⁿ` with kernel the commutator subgroup that sends the meridians of the `i`-th
component to the `i`-th basis vector. -/
theorem exists_monoidHom_meridianCurve {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M) {n : ℕ}
    {L : Link (𝓡 3) M n} (T : Tube L) (x : L.complement) :
    ∃ ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ),
      Function.Surjective ψ ∧ ψ.ker = commutator (FundamentalGroup L.complement x) ∧
        ∀ i g, RepresentsLoop g (meridianCurve T i) →
          ψ g = Multiplicative.ofAdd (Pi.single i 1) :=
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  exists_monoidHom_meridianCurve_of_injective T x
    ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv (x : M)).1 hM.2.2.2.2.2)
    fun j => T.zpow_meridianHomology_injective_of_isIntegralHomologySphere hM o j

end FurtherTheorems.Torres
