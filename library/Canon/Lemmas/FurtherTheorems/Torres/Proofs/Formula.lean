/-
The order of the Alexander module of a link in a closed 3-manifold with one variable set to one.
-/
import Canon.Lemmas.FurtherTheorems.Torres.Proofs.ClosurePresentation
import Canon.Lemmas.FurtherTheorems.Torres.Reduction

/-!
# The last variable set to one, for a link in a closed 3-manifold

Let `L` be a link in a closed connected oriented 3-manifold whose group has a surjection `ψ` onto
`ℤⁿ⁺¹` with the meridians as basis vectors and the commutator subgroup as kernel, and let `L'` be
the link without the last component, with `ψ'`.  If the last component has the class `l` under
`ψ'`, then the order of the Alexander module of `L` with the last variable set to one is that of
`L'` times `t^l - 1`, divided by `t - 1` when one variable is left.

## Main results

* `FurtherTheorems.Torres.associated_mapDomain_castSucc`
-/

open Set FundamentalGroup AddMonoidAlgebra
open scoped Manifold ContDiff
open Knot

noncomputable section

namespace FurtherTheorems.Torres

section Meridians

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {m n : ℕ} {L : Link (𝓡 3) M n}

/-- The elements that represent the meridian of a component do not depend on the tube. -/
theorem representsLoop_meridianCurve_of_tube [PathConnectedSpace L.complement]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {T T' : Tube L}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) {i : Fin n}
    {x : L.complement} {g : FundamentalGroup L.complement x}
    (h : RepresentsLoop g (meridianCurve T' i)) : RepresentsLoop g (meridianCurve T i) := by
  let γ : Path (T.basePoint i) x := PathConnectedSpace.somePath _ _
  let γ' : Path (T'.basePoint i) x := PathConnectedSpace.somePath _ _
  obtain ⟨u, hu⟩ := exists_conj_meridianClass hT hT' γ γ'
  have h1 := (representsLoop_mulEquivOfPath_iff γ).2 (representsLoop_meridianClass T i)
  have h2 := (representsLoop_mulEquivOfPath_iff γ').2 (representsLoop_meridianClass T' i)
  exact h1.iff_isConj.2 ((isConj_iff.2 ⟨u, hu.symm⟩).trans (h2.isConj h))

/-- **Leaving out the last component.**  The kernel of the map of the groups is normally generated
by any meridian of the last component. -/
theorem ker_map_sublinkInclusion_castSucc [PathConnectedSpace M] {L : Link (𝓡 3) M (n + 1)}
    (T : Tube L) {x : L.complement} {g : FundamentalGroup L.complement x}
    (hg : RepresentsLoop g (meridianCurve T (Fin.last n))) :
    (FundamentalGroup.map (sublinkInclusion L Fin.castSuccEmb) x).ker =
      Subgroup.normalClosure {g} := by
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  refine le_antisymm (fun c hc => ?_) (Subgroup.normalClosure_le_normal
    (singleton_subset_iff.2 ?_))
  · obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_map_sublinkInclusion T Fin.castSuccEmb
      (QuotientGroup.mk' (Subgroup.normalClosure {g})) fun i hi => by
        obtain rfl : i = Fin.last n := by
          by_contra h
          exact hi (Fin.exists_castSucc_eq.2 h)
        exact KillsLoop.of_representsLoop hg
          ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl))
    refine (QuotientGroup.eq_one_iff c).1 ?_
    rw [← QuotientGroup.mk'_apply, ← hψ, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hc, map_one]
  · let q : Path (T.basePoint (Fin.last n)) x := PathConnectedSpace.somePath _ _
    refine KillsLoop.of_representsLoop ((representsLoop_mulEquivOfPath_iff q).2
      (representsLoop_meridianClass T (Fin.last n))) ?_ g hg
    rw [map_fundamentalGroupMulEquivOfPath, map_sublinkInclusion_meridianClass T Fin.castSuccEmb
      fun ⟨i, hi⟩ => (Fin.castSucc_lt_last i).ne hi, map_one]

end Meridians

section Colours

variable {G G' : Type*} [Group G] [Group G'] {n : ℕ}

/-- Homomorphisms to commutative groups that agree on elements with basis vectors as classes. -/
theorem comp_eq_comp_of_forall_single {m : ℕ} {ψ : G →* Multiplicative (Fin m → ℤ)}
    (hψ : Function.Surjective ψ) (hker : ψ.ker = commutator G) {A : Type*} [AddCommGroup A]
    (φ : G →* Multiplicative A) (F : (Fin m → ℤ) →+ A)
    (h : ∀ i, ∃ g, ψ g = Multiplicative.ofAdd (Pi.single i 1) ∧
      φ g = Multiplicative.ofAdd (F (Pi.single i 1))) :
    φ = (AddMonoidHom.toMultiplicative F).comp ψ := by
  have hle : ψ.ker ≤ φ.ker := hker ▸ Abelianization.commutator_subset_ker φ
  obtain ⟨F', hF'⟩ : ∃ F' : (Fin m → ℤ) →+ A, ∀ g, (φ g).toAdd = F' (ψ g).toAdd :=
    ⟨AddMonoidHom.toMultiplicative.symm (ψ.liftOfSurjective hψ ⟨φ, hle⟩), fun g =>
      congrArg Multiplicative.toAdd (ψ.liftOfRightInverse_comp_apply _
        (Function.rightInverse_surjInv hψ) ⟨φ, hle⟩ g).symm⟩
  suffices e : F' = F from MonoidHom.ext fun g => congrArg Multiplicative.ofAdd
    ((hF' g).trans (congrArg (fun f : (Fin m → ℤ) →+ A => f (ψ g).toAdd) e))
  refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
  obtain ⟨g, hg, hφ⟩ := h i
  have h1 : F' (Pi.single i 1) = F (Pi.single i 1) := by
    have := hF' g
    rw [hg, hφ] at this
    exact this.symm
  rw [show (Pi.single i x : Fin m → ℤ) = x • Pi.single i 1 by simp [← Pi.single_smul], map_zsmul,
    map_zsmul, h1]

/-- Two vectors killed by the same homomorphisms are equal up to sign. -/
theorem eq_or_eq_neg_of_forall_eq_zero_iff {u v : Fin n → ℤ}
    (h : ∀ (A : Type) [AddCommGroup A] (φ : (Fin n → ℤ) →+ A), φ u = 0 ↔ φ v = 0) :
    u = v ∨ u = -v := by
  have key : ∀ {u v : Fin n → ℤ}, (∀ (A : Type) [AddCommGroup A] (φ : (Fin n → ℤ) →+ A),
      φ u = 0 → φ v = 0) → ∃ a : ℤ, v = a • u := fun {u v} h => by
    have h1 := h _ (QuotientAddGroup.mk' (AddSubgroup.zmultiples u))
      ((QuotientAddGroup.eq_zero_iff u).2 (AddSubgroup.mem_zmultiples u))
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff v).1 h1)
    exact ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := key fun A _ φ => (h A φ).1
  obtain ⟨b, hb⟩ := key fun A _ φ => (h A φ).2
  by_cases hu : u = 0
  · left
    rw [ha, hu, smul_zero]
  · have hab : b * a = 1 := by
      have h1 : (b * a - 1) • u = 0 := by rw [sub_smul, mul_smul, ← ha, ← hb, one_smul, sub_self]
      have := (smul_eq_zero.1 h1).resolve_right hu
      omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with rfl | rfl
    · left
      rw [hb, one_smul]
    · right
      rw [hb, neg_one_smul]

end Colours

variable {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {n : ℕ}
  {L : Link (𝓡 3) M.carrier (n + 1)} {T : Tube L} {x : L.complement}
  {ψ : FundamentalGroup L.complement x →* Multiplicative (Fin (n + 1) → ℤ)}
  {ψ' : FundamentalGroup (L.sublink Fin.castSuccEmb).complement
    (sublinkInclusion L Fin.castSuccEmb x) →* Multiplicative (Fin n → ℤ)}
  {l : Fin n → ℤ} {γ : C(Circle, (L.sublink Fin.castSuccEmb).complement)}

/-- **The last variable set to one.**  Let `ψ` and `ψ'` send the meridians to the basis vectors,
and let `l` be the value of `ψ'` on the last component.  Then the order of the Alexander module of
the link with the last variable set to one is that of the link without the last component times
`t^l - 1`, divided by `t - 1` in the case of one variable. -/
theorem associated_mapDomain_castSucc (hT : T.PreservesOrientation M.orientation) (hn : 0 < n)
    (hψ : Function.Surjective ψ) (hψker : ψ.ker = commutator _)
    (hmer : ∀ i g, RepresentsLoop g (meridianCurve T i) →
      ψ g = Multiplicative.ofAdd (Pi.single i 1))
    (hψ' : Function.Surjective ψ')
    (hmer' : ∀ i g, RepresentsLoop g (meridianCurve (T.sublink Fin.castSuccEmb) i) →
      ψ' g = Multiplicative.ofAdd (Pi.single i 1))
    (hγ : ∀ t : ℝ, (γ (Circle.exp t) : M.carrier) = L (Fin.last n) t)
    (hl : ∀ g, RepresentsLoop g γ → ψ' g = Multiplicative.ofAdd l)
    {Δ : AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ)}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ)) (Alexander.MultiModule ψ hψ) Δ)
    {Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (hΔ' : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (Alexander.MultiModule ψ' hψ') Δ') :
    (2 ≤ n → Associated (mapDomain (fun (s : Fin (n + 1) → ℤ) (i : Fin n) => s i.castSucc) Δ)
      ((single l 1 - 1) * Δ')) ∧
    (n = 1 → ∀ i : Fin n, Associated ((single (Pi.single i 1) 1 - 1) *
        mapDomain (fun (s : Fin (n + 1) → ℤ) (i : Fin n) => s i.castSucc) Δ)
      ((single l 1 - 1) * Δ')) := by
  have : PathConnectedSpace M.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  have : PathConnectedSpace (L.sublink Fin.castSuccEmb).complement :=
    isPathConnected_iff_pathConnectedSpace.1
      (Manifold3.isPathConnected_complement_of_tube (T.sublink Fin.castSuccEmb))
  obtain ⟨N, k, w, f, e, π, T', hT', hf, he, hfe, hπ, hker, hmerπ, hparπ⟩ :=
    exists_closurePresentation n.succ_pos hT x
  let ι := sublinkInclusion L Fin.castSuccEmb
  let j := FundamentalGroup.map ι x
  have hj : Function.Surjective j := map_sublinkInclusion_surjective T Fin.castSuccEmb x
  -- the values on the slots
  have hmerT : ∀ c, RepresentsLoop (π (FreeGroup.of (e c)))⁻¹ (meridianCurve T c) := fun c =>
    representsLoop_meridianCurve_of_tube hT hT' (hmerπ c)
  have hψinv : ∀ c, ψ (π (FreeGroup.of (e c)))⁻¹ = Multiplicative.ofAdd (Pi.single c 1) :=
    fun c => hmer c _ (hmerT c)
  have hψ'inv : ∀ i : Fin n, ψ' (j (π (FreeGroup.of (e i.castSucc)))⁻¹) =
      Multiplicative.ofAdd (Pi.single i 1) := fun i => hmer' i _ ((hmerT i.castSucc).map ι)
  have hψe : ∀ c, ψ (π (FreeGroup.of (e c))) = Multiplicative.ofAdd (-Pi.single c 1) := fun c => by
    have h := hψinv c
    rwa [map_inv, inv_eq_iff_eq_inv] at h
  have hψ'e : ∀ i : Fin n, ψ' (j (π (FreeGroup.of (e i.castSucc)))) =
      Multiplicative.ofAdd (-Pi.single i 1) := fun i => by
    have h := hψ'inv i
    rwa [map_inv, map_inv, inv_eq_iff_eq_inv] at h
  have hjker : j.ker = Subgroup.normalClosure {π (FreeGroup.of (e (Fin.last n)))} := by
    refine (ker_map_sublinkInclusion_castSucc T (hmerT (Fin.last n))).trans ?_
    exact le_antisymm (Subgroup.normalClosure_le_normal (singleton_subset_iff.2
      (inv_mem (Subgroup.subset_normalClosure rfl)))) (Subgroup.normalClosure_le_normal
        (singleton_subset_iff.2 (inv_mem_iff.1 (Subgroup.subset_normalClosure rfl))))
  -- the colours
  let F : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) :=
    AddMonoidHom.pi fun i => Pi.evalAddMonoidHom (fun _ : Fin (n + 1) => ℤ) i.castSucc
  have hcomp : ψ'.comp j = (AddMonoidHom.toMultiplicative F).comp ψ := by
    refine comp_eq_comp_of_forall_single hψ hψker _ F
      (Fin.lastCases ⟨_, hψinv _, ?_⟩ fun i => ⟨_, hψinv _, ?_⟩)
    · have h : j (π (FreeGroup.of (e (Fin.last n))))⁻¹ = 1 := MonoidHom.mem_ker.1
        (hjker ▸ inv_mem (Subgroup.subset_normalClosure rfl))
      rw [MonoidHom.comp_apply, h, map_one, ← ofAdd_zero]
      congr 1
      funext i
      simp [F]
    · rw [MonoidHom.comp_apply, hψ'inv]
      congr 1
      funext i'
      simp [F, Pi.single_apply, Fin.castSucc_inj]
  -- the loop word of the last component
  let v := (ψ' (j (π (Dichromatic.loopWord w (e (Fin.last n)))))).toAdd
  have hlv : l = v ∨ l = -v := eq_or_eq_neg_of_forall_eq_zero_iff fun A _ φ => by
    let Φ := (AddMonoidHom.toMultiplicative φ).comp ψ'
    have h1 : KillsLoop (Φ.comp j) (parallelCurve T' (Fin.last n)) ↔ φ v = 0 :=
      hparπ (Fin.last n) (Φ.comp j)
    have h2 := homotopic_sublinkInclusion_parallelCurve T' Fin.castSuccEmb (i := Fin.last n)
      (fun ⟨i, hi⟩ => (Fin.castSucc_lt_last i).ne hi) hγ
    have h3 : KillsLoop (Φ.comp j) (parallelCurve T' (Fin.last n)) ↔ KillsLoop Φ γ :=
      ⟨fun h => (KillsLoop.of_comp_map ι h).of_homotopic h2,
        fun h => KillsLoop.comp_map ι (h.of_homotopic h2.symm)⟩
    obtain ⟨g₀, hg₀⟩ := exists_representsLoop (ι x) γ
    have h4 : ∀ g, RepresentsLoop g γ → (Φ g = 1 ↔ φ l = 0) := fun g hg => by
      show Multiplicative.ofAdd (φ (ψ' g).toAdd) = 1 ↔ _
      rw [hl g hg]
      rfl
    rw [← h1, h3]
    exact ⟨fun h g hg => (h4 g hg).2 h, fun h => (h4 g₀ hg₀).1 (h g₀ hg₀)⟩
  have hneg : ∀ a : Fin n → ℤ, Associated (single (-a) (1 : ℤ) - 1) (single a 1 - 1) := fun a => by
    refine ⟨-Burau.monomialUnit (Multiplicative.ofAdd a), ?_⟩
    rw [Units.val_neg, Burau.monomialUnit_val, toAdd_ofAdd, sub_mul, one_mul, mul_neg,
      single_mul_single, neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def]
    ring
  have hlv' : Associated (single v (1 : ℤ) - 1) (single l 1 - 1) := by
    rcases hlv with h | h
    · rw [h]
    · rw [h]
      exact (hneg v).symm
  -- the orders
  have := isGCDMonoid_int_pi (n + 1)
  have := isNoetherianRing_int_pi (n + 1)
  have := isGCDMonoid_int_pi n
  have := isNoetherianRing_int_pi n
  have hb : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) (e (Fin.last n)) := fun i => hfe i _
  have hab : ∀ i : Fin n, ¬ (Braid.strandPerm w).SameCycle (e (Fin.last n)) (e i.castSucc) :=
    fun i h => (Fin.castSucc_lt_last i).ne' (he _ _ h)
  have hne : ∀ i : Fin n, (single (-Pi.single i (1 : ℤ)) (1 : ℤ) - 1 :
      AddMonoidAlgebra ℤ (Fin n → ℤ)) ≠ 0 := fun i h => (prime_single_sub_one i).ne_zero
    ((associated_zero_iff_eq_zero _).1 ((hneg _).symm.trans (Associated.of_eq h)))
  have hrel : ∀ i : Fin n, IsRelPrime
      (single (ψ (π (FreeGroup.of (e i.castSucc)))).toAdd (1 : ℤ) - 1 :
        AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ))
      (single (ψ (π (FreeGroup.of (e (Fin.last n))))).toAdd (1 : ℤ) - 1) := fun i => by
    rw [hψe, hψe]
    exact isRelPrime_single_neg_sub_one (Fin.castSucc_lt_last i).ne
  refine ⟨fun hn2 => ?_, fun hn1 i => ?_⟩
  · refine (associated_mapDomain_of_isRelPrime hf hπ hker hb hj hjker hψ hψ' hcomp
      (a := e (Fin.castSucc ⟨0, hn⟩)) (a' := e (Fin.castSucc ⟨1, hn2⟩)) (fun i => hfe i _) (hab _)
      (hab _) (hrel _) ?_ ?_ hΔ hΔ').trans (hlv'.mul_right Δ')
    · rw [hψ'e, hψ'e]
      exact isRelPrime_single_neg_sub_one (by simp [Fin.ext_iff])
    · rw [hψ'e]
      exact hne _
  · subst hn1
    have h := associated_mapDomain_of_generator hf hπ hker hb hj hjker hψ hψ' hcomp
      (a := e i.castSucc) (fun i => hfe i _) (hab _) (hrel _) (fun a => ⟨-a 0, by
        rw [hψ'e, toAdd_ofAdd]
        funext k
        rw [Subsingleton.elim k i, Subsingleton.elim (0 : Fin 1) i]
        simp⟩) (by rw [hψ'e]; exact hne _) hΔ hΔ'
    rw [hψ'e] at h
    exact ((hneg _).symm.mul_right _).trans (h.trans (hlv'.mul_right Δ'))

end FurtherTheorems.Torres
