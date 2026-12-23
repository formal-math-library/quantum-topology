/-
The twisted signature and the rho invariant along an injective map of groups.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Transfer
import Canon.Lemmas.TopologicalTheories.Rho.Rank
import Canon.Lemmas.TopologicalTheories.Rho.Vanishing

/-!
# Coefficient systems in a subgroup

If a coefficient system takes its values in a subgroup `H` of `Γ`, the group algebra of `Γ` is free
over that of `H` on representatives of the cosets, so the twisted cocycles over `Γ` are, on every
chain, finite combinations of those over `H`.  Hence the intersection pairing has the same
signature over both groups, and so the rho invariant is the same.

## Main results

* `FurtherTheory.Rho.hasPairingSignature_mapCochain`: the signature of the pairing.
* `FurtherTheory.Rho.isEquivariantL2Signature_comp`: the signature of a four-manifold.
* `FurtherTheory.Rho.isRhoInvariant_comp`: the rho invariant.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Function
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo
open FarTopology.Rho FarTopology.Rank
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Rho

variable {H Γ : Type} [Group H] [Group Γ] {j : H →* Γ}

/-- The coefficient, in the group algebra of `H`, of the representative `q` of a coset. -/
def cosetCoefficient (hj : Injective j) (q : Γ) (r : MonoidAlgebra ℂ Γ) : MonoidAlgebra ℂ H :=
  MonoidAlgebra.ofCoeff (r.coeff.comapDomain (fun h => j h * q)
    fun _ _ _ _ e => hj (mul_right_cancel e))

/-- The values of the coefficient. -/
theorem coeff_cosetCoefficient (hj : Injective j) (q : Γ) (r : MonoidAlgebra ℂ Γ) (h : H) :
    (cosetCoefficient hj q r).coeff h = r.coeff (j h * q) := rfl

/-- The coefficient of a representative is additive. -/
def cosetCoefficientHom (hj : Injective j) (q : Γ) : MonoidAlgebra ℂ Γ →+ MonoidAlgebra ℂ H :=
  AddMonoidHom.mk' (cosetCoefficient hj q) fun r s =>
    MonoidAlgebra.coeff_injective (Finsupp.ext fun h => by simp [coeff_cosetCoefficient])

/-- The coefficient is linear over the group elements of the subgroup. -/
theorem cosetCoefficient_single_mul (hj : Injective j) (q : Γ) (h : H) (r : MonoidAlgebra ℂ Γ) :
    cosetCoefficient hj q (MonoidAlgebra.single (j h) 1 * r) =
      MonoidAlgebra.single h 1 * cosetCoefficient hj q r := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun h' => ?_)
  rw [coeff_cosetCoefficient, MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := j (h⁻¹ * h') * q)
      fun m' _ => by rw [map_mul, map_inv, mul_assoc, eq_inv_mul_iff_mul_eq],
    MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := h⁻¹ * h')
      fun m' _ => by rw [eq_inv_mul_iff_mul_eq],
    coeff_cosetCoefficient]

variable (j) in
/-- A chosen representative of the coset of `g`. -/
def representative (g : Γ) : Γ :=
  (Quotient.mk (QuotientGroup.rightRel j.range) g).out

/-- An element is a multiple of its representative by one of the subgroup. -/
theorem exists_mul_representative (g : Γ) : ∃ h, j h * representative j g = g := by
  have h := QuotientGroup.rightRel_apply.1
    (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel j.range) g)))
  obtain ⟨h, hh⟩ := h
  exact ⟨h, by rw [hh, representative, inv_mul_cancel_right]⟩

/-- Multiples of a representative have that representative. -/
theorem representative_mul (h : H) (g : Γ) :
    representative j (j h * representative j g) = representative j g := by
  refine congrArg Quotient.out ?_
  refine Eq.trans ?_ (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel j.range) g))
  exact Quotient.sound (QuotientGroup.rightRel_apply.2 ⟨h⁻¹, by simp [representative]⟩)

/-- An element with support in a finite set is the combination of the representatives of that
set with its coefficients. -/
theorem sum_cosetCoefficient [DecidableEq Γ] (hj : Injective j) {S : Finset Γ}
    {r : MonoidAlgebra ℂ Γ} (hr : r.coeff.support ⊆ S) :
    ∑ q ∈ S.image (representative j),
      MonoidAlgebra.mapDomainRingHom ℂ j (cosetCoefficient hj q r) * MonoidAlgebra.single q 1 =
        r := by
  classical
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have h1 : ∀ (u : MonoidAlgebra ℂ H) (q : Γ), (MonoidAlgebra.mapDomainRingHom ℂ j u *
      MonoidAlgebra.single q 1).coeff g =
        if hg : ∃ h, j h * q = g then u.coeff hg.choose else 0 := fun u q => by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
      split <;> simp
    | single k c =>
      simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h2 h3 h4 h5 h6 <;> try rfl
      · exact absurd (hj (mul_right_cancel (h2.trans h3.choose_spec.symm))) h4
      · exact absurd ⟨k, h2⟩ h3
      · exact absurd (h6 ▸ h5.choose_spec) h2
  simp only [h1]
  by_cases hg : g ∈ S
  · obtain ⟨h, hh⟩ := exists_mul_representative (j := j) g
    rw [Finset.sum_eq_single (representative j g)]
    · rw [dif_pos ⟨h, hh⟩, coeff_cosetCoefficient]
      exact congrArg _ (Exists.choose_spec (p := fun h => j h * representative j g = g) ⟨h, hh⟩)
    · rintro q hq hne
      refine dif_neg fun ⟨k, hk⟩ => hne ?_
      obtain ⟨g', -, rfl⟩ := Finset.mem_image.1 hq
      rw [← hk, representative_mul]
    · exact fun hn => absurd (Finset.mem_image_of_mem _ hg) hn
  · have hg0 : r.coeff g = 0 := Finsupp.notMem_support_iff.1 fun hs => hg (hr hs)
    rw [hg0]
    refine Finset.sum_eq_zero fun q _ => ?_
    split
    · next hk => rw [coeff_cosetCoefficient, hk.choose_spec, hg0]
    · rfl

/-- An injective map of groups gives an injective map of group algebras. -/
theorem mapDomainRingHom_ne_zero (hj : Injective j) {r : MonoidAlgebra ℂ H} (hr : r ≠ 0) :
    MonoidAlgebra.mapDomainRingHom ℂ j r ≠ 0 := fun h => hr (by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  have := congrArg (fun u : MonoidAlgebra ℂ Γ => u.coeff (j g)) h
  simpa [MonoidAlgebra.mapDomainRingHom_apply, Finsupp.mapDomain_apply hj] using this)

/-! ### The pairing -/

variable {X : Type} [TopologicalSpace X] {aH : singularCochain X H 1} {z : singularChain X 4}
  {S : Set X}

/-- The pushed cochains pair to the pushed intersection numbers. -/
theorem equivariantPairing_mapCochain (φ ψ : singularCochain X (MonoidAlgebra ℂ H) 2) :
    equivariantPairing (fun σ => j (aH σ)) z (mapCochain j φ) (mapCochain j ψ) =
      MonoidAlgebra.mapDomainRingHom ℂ j (equivariantPairing aH z φ ψ) := by
  rw [equivariantPairing_eq_cupValue, equivariantPairing_eq_cupValue, cupValue_mapCochain]

/-- Pushed relative cocycles are relative cocycles. -/
theorem mapCochain_mem {φ : singularCochain X (MonoidAlgebra ℂ H) 2}
    (hφ : φ ∈ equivariantCocycles aH S) :
    mapCochain j φ ∈ equivariantCocycles (fun σ => j (aH σ)) S :=
  ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
      rw [mapCochain, mem_relativeCochains_iff_forall.1 hφ.1 σ hσ, map_zero], by
    rw [equivariantCoboundary_mapCochain, hφ.2]
    funext σ
    exact map_zero _⟩

/-- The coefficients of a relative cocycle are relative cocycles over the subgroup. -/
theorem cosetCoefficient_mem (hj : Injective j) (q : Γ)
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hφ : φ ∈ equivariantCocycles (fun σ => j (aH σ)) S) :
    (fun σ => cosetCoefficient hj q (φ σ)) ∈ equivariantCocycles aH S := by
  have h0 : cosetCoefficient hj q 0 = 0 := map_zero (cosetCoefficientHom hj q)
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
    rw [mem_relativeCochains_iff_forall.1 hφ.1 σ hσ, h0], ?_⟩
  funext σ
  have h := congrArg (cosetCoefficientHom hj q) (congrFun hφ.2 σ)
  simp only [equivariantCoboundary, map_add, map_sum, map_zsmul, Pi.zero_apply, map_zero] at h
  refine Eq.trans ?_ h
  simp only [equivariantCoboundary, cosetCoefficientHom, AddMonoidHom.mk'_apply, edgeValue]
  rw [← cosetCoefficient_single_mul]

/-- On a chain a cocycle is a finite combination of its coefficients. -/
theorem exists_finset_pairing (hj : Injective j) (z : singularChain X 4)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    ∃ F : Finset Γ, ∀ ψ, equivariantPairing (fun σ => j (aH σ)) z φ ψ =
      ∑ q ∈ F, MonoidAlgebra.single q⁻¹ 1 *
        equivariantPairing (fun σ => j (aH σ)) z
          (mapCochain j fun σ => cosetCoefficient hj q (φ σ)) ψ := by
  classical
  set front := fun σ => φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ) with hfront
  set T := z.support.biUnion fun σ => (front σ).coeff.support with hT
  refine ⟨T.image (representative j), fun ψ => ?_⟩
  simp only [equivariantPairing, Finsupp.linearCombination_apply, Finsupp.mul_sum]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  simp only [mul_smul_comm, ← mul_assoc, ← Finset.smul_sum, ← Finset.sum_mul]
  refine congrArg (fun r => z σ • (r * _ * _)) ?_
  conv_lhs => rw [← sum_cosetCoefficient hj (S := T) (r := φ _)
    (Finset.subset_biUnion_of_mem (fun σ => (front σ).coeff.support) hσ),
    ← adjointAddHom_apply, map_sum]
  simp [adjointElement_mul, mapCochain]

variable [NoZeroDivisors (MonoidAlgebra ℂ Γ)]

/-- The functions that are, up to a nonzero factor on the left, combinations of given ones are
closed under left combinations. -/
theorem exists_combination {Y ι : Type} (hF : HasFolnerSets Γ) {k : ℕ}
    (g : Fin k → Y → MonoidAlgebra ℂ Γ) (T : Finset ι) (t : ι → MonoidAlgebra ℂ Γ)
    (f : ι → Y → MonoidAlgebra ℂ Γ)
    (hf : ∀ i, ∃ r ≠ (0 : MonoidAlgebra ℂ Γ), ∃ d : Fin k → MonoidAlgebra ℂ Γ,
      ∀ w, r * f i w = ∑ l, d l * g l w) :
    ∃ r ≠ (0 : MonoidAlgebra ℂ Γ), ∃ d : Fin k → MonoidAlgebra ℂ Γ,
      ∀ w, r * ∑ i ∈ T, t i * f i w = ∑ l, d l * g l w := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, 0, fun w => by simp⟩
  | insert i T hi ih =>
    obtain ⟨R, hR, e, he⟩ := ih
    obtain ⟨r, hr, d, hd⟩ := hf i
    obtain ⟨u, v, hv, huv⟩ := exists_mul_eq_mul hF (t i) hr
    obtain ⟨u', v', hv', huv'⟩ := exists_mul_eq_mul hF v hR
    refine ⟨v' * v, mul_ne_zero hv' hv, fun l => v' * u * d l + u' * e l, fun w => ?_⟩
    have e1 : v' * v * (t i * f i w) = ∑ l, v' * u * d l * g l w := by
      rw [mul_assoc v', ← mul_assoc v, huv, mul_assoc u, hd, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
    have e2 : v' * v * ∑ i ∈ T, t i * f i w = ∑ l, u' * e l * g l w := by
      rw [huv', mul_assoc u', he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
    rw [Finset.sum_insert hi, mul_add, e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [add_mul]

/-- **The signature over a subgroup is the signature over the group.** -/
theorem hasPairingSignature_mapCochain (hj : Injective j) (hF : HasFolnerSets Γ)
    (hB : ∀ x y, cocyclePairing (fun σ => j (aH σ)) z S x y =
      adjointElement (cocyclePairing (fun σ => j (aH σ)) z S y x))
    {s : ℝ} (h : HasPairingSignature (cocyclePairing aH z S) s) :
    HasPairingSignature (cocyclePairing (fun σ => j (aH σ)) z S) s := by
  classical
  obtain ⟨k, y, hy, hs⟩ := h
  let y' : Fin k → equivariantCocycles (fun σ => j (aH σ)) S :=
    fun i => ⟨mapCochain j (y i).1, mapCochain_mem (y i).2⟩
  refine ⟨k, y', fun x => ?_, ?_⟩
  · have hg : ∀ q : Γ, ∃ r ≠ (0 : MonoidAlgebra ℂ Γ), ∃ d : Fin k → MonoidAlgebra ℂ Γ,
        ∀ w : equivariantCocycles (fun σ => j (aH σ)) S,
          r * equivariantPairing (fun σ => j (aH σ)) z
              (mapCochain j fun σ => cosetCoefficient hj q (x.1 σ)) w.1 =
            ∑ i, d i * equivariantPairing (fun σ => j (aH σ)) z (y' i).1 w.1 := fun q => by
      obtain ⟨r, hr, d, hd⟩ := hy ⟨_, cosetCoefficient_mem hj q x.2⟩
      refine ⟨_, mapDomainRingHom_ne_zero hj hr,
        fun i => MonoidAlgebra.mapDomainRingHom ℂ j (d i), fun w => ?_⟩
      obtain ⟨G, hG⟩ := exists_finset_pairing (aH := aH) hj z w.1
      have hv : ∀ v : equivariantCocycles (fun σ => j (aH σ)) S,
          equivariantPairing (fun σ => j (aH σ)) z v.1 w.1 =
            ∑ p ∈ G, equivariantPairing (fun σ => j (aH σ)) z v.1
              (mapCochain j fun σ => cosetCoefficient hj p (w.1 σ)) *
                MonoidAlgebra.single p 1 := fun v => by
        rw [show equivariantPairing (fun σ => j (aH σ)) z v.1 w.1 =
          adjointElement (equivariantPairing (fun σ => j (aH σ)) z w.1 v.1) from hB v w, hG,
          ← adjointAddHom_apply, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [adjointAddHom_apply, adjointElement_mul, adjointElement_single, map_one, inv_inv]
        exact congrArg (· * _)
          (hB v ⟨_, mapCochain_mem (cosetCoefficient_mem hj p w.2)⟩).symm
      rw [hv ⟨_, mapCochain_mem (cosetCoefficient_mem hj q x.2)⟩]
      simp only [hv (y' _), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [← mul_assoc, ← Finset.sum_mul]
      refine congrArg (· * _) ?_
      simp only [y', equivariantPairing_mapCochain, ← map_mul, ← map_sum]
      exact congrArg _ (hd ⟨_, cosetCoefficient_mem hj p w.2⟩)
    obtain ⟨F, hFx⟩ := exists_finset_pairing (aH := aH) hj z x.1
    obtain ⟨r, hr, d, hd⟩ := exists_combination hF
      (fun i w => equivariantPairing (fun σ => j (aH σ)) z (y' i).1
        (w : equivariantCocycles (fun σ => j (aH σ)) S).1)
      F (fun q => MonoidAlgebra.single q⁻¹ 1) _ hg
    exact ⟨r, hr, d, fun w => (congrArg (r * ·) (hFx w.1)).trans (hd w)⟩
  · set A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ H) :=
      fun i i' => cocyclePairing aH z S (y i) (y i')
    have hA : adjointMatrix A = A := Matrix.ext fun i i' => (hs.1 i i').symm
    have hmap := l2Signature_map j hj hA
    rw [show l2Signature A = s from l2Signature_eq (Equiv.refl _) hs] at hmap
    have hA' : adjointMatrix (A.map (MonoidAlgebra.mapDomainRingHom ℂ j)) =
        A.map (MonoidAlgebra.mapDomainRingHom ℂ j) := by
      refine Matrix.ext fun i i' => ?_
      rw [adjointMatrix_apply, Matrix.map_apply, Matrix.map_apply,
        adjointElement_mapDomainRingHom, ← hs.1 i i']
    refine (congrArg (IsL2Signature · s) (Matrix.ext fun i i' => ?_)).mpr
      (hmap ▸ isL2Signature_l2Signature hA' (Equiv.refl _))
    simp [y', A, cocyclePairing, equivariantPairing_mapCochain, Matrix.reindex]
    rfl

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- **The twisted signature of a compact four-manifold over a subgroup is the one over the
group.** -/
theorem isEquivariantL2Signature_comp (hj : Injective j) (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    {V : Type} [TopologicalSpace V] [CompactSpace V] (hV : IsTopologicalManifold 4 V)
    {a : singularCochain V H 1} (ha : IsGroupCocycle a) {z : singularChain V 4}
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3) {s : ℝ}
    (h : IsEquivariantL2Signature a z s) :
    IsGroupCocycle (fun σ => j (a σ)) ∧ IsEquivariantL2Signature (fun σ => j (a σ)) z s := by
  have := hV.t2Space
  have := hV.1
  let _ := TopologicalSpace.metrizableSpaceMetric V
  have := uniqueProds_of_isPolyTorsionFreeAbelian h.1
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have ha' : IsGroupCocycle (fun σ => j (a σ)) := fun σ => by
    simp only [edgeValue, ← map_mul]
    exact congrArg j (ha σ)
  exact ⟨ha', (isEquivariantL2Signature_iff hV hΓ ha' hz (cocyclePairing_symm ha' hz)).2
    (hasPairingSignature_mapCochain hj (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ)
      (cocyclePairing_symm ha' hz)
      ((isEquivariantL2Signature_iff hV h.1 ha hz (cocyclePairing_symm ha hz)).1 h))⟩

omit [NoZeroDivisors (MonoidAlgebra ℂ Γ)] in
/-- **The rho invariant over a subgroup is the one over the group.** -/
theorem isRhoInvariant_comp (hj : Injective j) (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {x : M}
    {φ : FundamentalGroup M x →* H} {ρ : ℝ} (h : IsRhoInvariant o φ ρ) :
    IsRhoInvariant o (j.comp φ) ρ := by
  obtain ⟨hMc, V, _, i, zM, z, b, a, hV, hc, hi, hr, hzM, hz, hb, hd, ha, hx, s, s₀, hs, hs₀, hρ⟩ :=
    h
  obtain ⟨ha', hs'⟩ := isEquivariantL2Signature_comp hj hΓ hV ha hz.1 hs
  exact ⟨hMc, V, inferInstance, i, zM, z, b, fun σ => j (a σ), hV, hc, hi, hr, hzM, hz, hb, hd,
    ha', fun γ => (congrArg j (hx γ)).trans (map_inv j _), s, s₀, hs', hs₀, hρ⟩

end FurtherTheory.Rho

end
