/-
The Alexander norm of a generator that a surface bundle over the circle induces.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.CircleFibration.CompactTotalSpace
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.FurtherTheorems.AlexanderNorm.Proofs.FibreSurface
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.TwistedAlexander.Detection.KnotCondition
import Canon.Lemmas.TwistedAlexander.FibredSpine
import Canon.Manifold3.AlexanderNorm.Proofs.RankOne

/-!
# The Alexander norm of a fibred generator

Let `M` be a compact connected oriented 3-manifold and let `φ` generate `H¹(M; ℤ)`, infinite
cyclic.  The Alexander norm of `φ` is the breadth of an order of its Alexander module.  When a
bundle of compact surfaces over the circle induces `φ`, its fibre `F` is connected and orientable
and this module is the first homology of `F`, a free abelian group of rank `1 + b₃(M) - χ(F)`, so
that the norm is this rank.  If `χ(F) ≤ 0` then `-χ(F)` is the Thurston norm.  The exceptions are
the bundles whose fibre is a sphere or a disc, which are `S¹ × S²` and `S¹ × D²`.

## Main results

* `FurtherTheorems.AlexanderNorm.alexanderNorm_realClass_eq_of_breadth_eq`: the Alexander norm of a
  generator as a breadth.
* `FurtherTheorems.AlexanderNorm.exists_isOfType_fibre_and_finrank`: the fibre and the Alexander module
  of a class that a surface bundle induces.
* `FurtherTheorems.AlexanderNorm.exists_alexanderNorm_eq_add`: the two norms of a fibred generator.
* `FurtherTheorems.AlexanderNorm.eulerCharacteristic_fibre_nonpos_iff`: the exceptions.
-/

open scoped Manifold ContDiff LaurentPolynomial
open AddMonoidAlgebra AlgebraicTopology Bundle Manifold3

namespace FurtherTheorems.AlexanderNorm

/-- If first homology modulo torsion is infinite cyclic, a generator of the integral classes is
surjective. -/
theorem surjective_of_zpowers_eq_top {X : Type} [TopologicalSpace X] {x₀ : X}
    [Module.Free ℤ (FreeFirstHomology X x₀)] [Module.Finite ℤ (FreeFirstHomology X x₀)]
    (hn : Module.finrank ℤ (FreeFirstHomology X x₀) = 1)
    {φ : FundamentalGroup X x₀ →* Multiplicative ℤ} (hφ : Subgroup.zpowers φ = ⊤) :
    Function.Surjective φ := fun a => by
  obtain ⟨e, he⟩ := exists_equiv_int_deckClass hn hφ
  obtain ⟨g, hg⟩ := deckClass_surjective (X := X) (x₀ := x₀)
    (Multiplicative.ofAdd (e.symm a.toAdd))
  exact ⟨g, Multiplicative.toAdd.injective (by rw [← he g, hg]; simp)⟩

/-- **The Alexander norm of a generator is a breadth.**  If first homology modulo torsion is
infinite cyclic and `φ` generates the integral classes, the Alexander norm of `φ` is the breadth of
every order of the Alexander module of `φ`. -/
theorem alexanderNorm_realClass_eq_of_breadth_eq {X : Type} [TopologicalSpace X] {x₀ : X}
    [Module.Free ℤ (FreeFirstHomology X x₀)] [Module.Finite ℤ (FreeFirstHomology X x₀)]
    (hn : Module.finrank ℤ (FreeFirstHomology X x₀) = 1)
    {φ : FundamentalGroup X x₀ →* Multiplicative ℤ} (hφ : Subgroup.zpowers φ = ⊤)
    (hsurj : Function.Surjective φ)
    {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)} (hΔ : IsAlexanderPolynomial x₀ Δ)
    {Δ' : ℤ[T;T⁻¹]} (hΔ' : Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hsurj) Δ') {r : ℕ}
    (hr : Δ'.breadth = r) :
    alexanderNorm hΔ (realClass φ) = r := by
  obtain ⟨e, he⟩ := exists_equiv_int_deckClass hn hφ
  have hΔφ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.Module φ hsurj)
      (mapDomainRingEquiv ℤ e Δ) :=
    (Alexander.isOrder_multiModule_congr (deckClass X x₀) deckClass_surjective φ hsurj
      (MulEquiv.refl _) e (fun g => (he g).symm) Δ).2 hΔ
  have hb : LaurentPolynomial.breadth (mapDomainRingEquiv ℤ e Δ) = r :=
    (LaurentPolynomial.breadth_congr_of_associated (hΔφ.associated hΔ')).trans hr
  have hcoeff : ∀ a, (mapDomainRingEquiv ℤ e Δ).coeff (e a) = Δ.coeff a := fun a => by
    simp
  have heval : ∀ a, freeEval (realClass φ) a = -((e a : ℤ) : ℝ) := fun a => by
    obtain ⟨g, hg⟩ := deckClass_surjective (X := X) (x₀ := x₀) (Multiplicative.ofAdd a)
    have h := neg_freeEval_deckClass (realClass φ) g
    rw [hg, AddMonoidHom.neg_apply, toAdd_ofAdd, neg_eq_iff_eq_neg] at h
    have h2 := he g
    rw [hg, toAdd_ofAdd] at h2
    rw [h, h2]
    rfl
  have h0 : mapDomainRingEquiv ℤ e Δ ≠ 0 := fun h => by
    rw [h] at hb
    simp [LaurentPolynomial.breadth] at hb
  obtain ⟨p, q, hpq, hp, hq, hall, hbr⟩ := LaurentPolynomial.exists_extremes_breadth h0
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  rw [hcoeff] at hp hq
  rw [hbr] at hb
  have hr' : e q - e p = r := by
    have := (WithBot.coe_inj.1 hb : (e q - e p).toNat = r)
    omega
  have hval : ∀ y : FreeFirstHomology X x₀ × FreeFirstHomology X x₀,
      freeEval (realClass φ) y.1 - freeEval (realClass φ) y.2 = ((e y.2 - e y.1 : ℤ) : ℝ) :=
    fun y => by rw [heval, heval]; push_cast; ring
  have hmem : (p, q) ∈ Δ.coeff.support ×ˢ Δ.coeff.support :=
    Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 hp, Finsupp.mem_support_iff.2 hq⟩
  rw [alexanderNorm, supportWidth, dif_pos ⟨p, Finsupp.mem_support_iff.2 hp⟩]
  refine le_antisymm (Finset.sup'_le _ _ fun y hy => ?_) ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hy
    have h3 := hall _ ((hcoeff _).trans_ne (Finsupp.mem_support_iff.1 h1))
    have h4 := hall _ ((hcoeff _).trans_ne (Finsupp.mem_support_iff.1 h2))
    rw [hval]
    exact_mod_cast (by omega : e y.2 - e y.1 ≤ r)
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun y : FreeFirstHomology X x₀ ×
      FreeFirstHomology X x₀ => freeEval (realClass φ) y.1 - freeEval (realClass φ) y.2) hmem)
    exact ((hval (p, q)).trans (by rw [hr', Int.cast_natCast])).symm

/-- The product of the fibre of a bundle over the circle with the line maps injectively into the
total space. -/
theorem exists_injective_fibre_prod_real {N : Type*} [TopologicalSpace N] (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) :
    ∃ q : ↥(f ⁻¹' {f x₀}) × ℝ → N, Continuous q ∧ Function.Injective q := by
  obtain ⟨Φ, _, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf x₀
  refine ⟨fun p => (Φ.symm (Real.arctan p.2, p.1)).1.1, by fun_prop, fun p p' h => ?_⟩
  have hr : ∀ (t : ℝ) (y : ↥(f ⁻¹' {f x₀})), (Φ.symm (t, y)).1.2 = t := fun t y => by
    rw [← hΦ.fst_apply, Φ.apply_symm_apply]
  have hexp : Circle.exp (Real.arctan p.2) = Circle.exp (Real.arctan p'.2) := by
    have h1 := (Φ.symm (Real.arctan p.2, p.1)).2
    have h2 := (Φ.symm (Real.arctan p'.2, p'.1)).2
    rw [hr] at h1 h2
    exact h1.symm.trans ((congrArg f h).trans h2)
  have harg := congrArg (fun z : Circle => Complex.arg z) hexp
  have hlt : ∀ t, -Real.pi < Real.arctan t ∧ Real.arctan t ≤ Real.pi := fun t =>
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]⟩
  simp only [Circle.arg_exp (hlt _).1 (hlt _).2] at harg
  have := Φ.symm.injective (Subtype.ext (Prod.ext h (by rw [hr, hr, harg])) :
    Φ.symm (Real.arctan p.2, p.1) = Φ.symm (Real.arctan p'.2, p'.1))
  exact Prod.ext (Prod.ext_iff.1 this).2 (Real.arctan_injective harg)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M}
  {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}

/-- **The fibre of a surjective class.**  Let a locally trivial map from a compact connected
oriented 3-manifold to the circle have a compact surface as fibre and induce the surjective class
`φ`.  Then the fibre `F` is connected and orientable, of some type `(g, n)`, the Thurston norm of
`φ` is the complexity of `F`, and the Alexander module of `φ`, the first homology of `F`, is a free
abelian group of rank `1 + b₃(M) - χ(F)`. -/
theorem exists_isOfType_fibre_and_finrank (o : Manifold.Orientation (𝓡∂ 3) M)
    (hφ : Function.Surjective φ) (f : C(M, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hfφ : ∀ γ : FundamentalGroup M x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hF : TopManifold.IsTopologicalManifold 2 ↥(f ⁻¹' {f x₀})) :
    connectedComponentIn (f ⁻¹' {f x₀}) x₀ = f ⁻¹' {f x₀} ∧
      (∃ g n : ℕ, Surface.IsOfType ↥(f ⁻¹' {f x₀}) g n 0 ∧
        thurstonNormOfHom φ = (Surface.chiMinusOfType g n : ℕ∞)) ∧
      Module.Free ℤ (Alexander.Module φ hφ) ∧ Module.Finite ℤ (Alexander.Module φ hφ) ∧
      (Module.finrank ℤ (Alexander.Module φ hφ) : ℤ) =
        1 + (bettiNumber 3 M).toNat - eulerCharacteristic ↥(f ⁻¹' {f x₀}) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.secondCountableTopology
  have hφ1 : φ ≠ 1 := by
    rintro rfl
    obtain ⟨γ, hγ⟩ := hφ (Multiplicative.ofAdd 1)
    exact absurd (congrArg Multiplicative.toAdd hγ) (by simp)
  obtain ⟨Φ, h, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf x₀
  obtain ⟨hcard, hopen, htrans⟩ :=
    Topology.CircleBundle.card_connectedComponents_fibre f hΦ hfφ hφ1
  rw [TwistedAlexanderB.divisibility_eq_one_of_surjective φ hφ] at hcard
  -- the fibre is connected
  have hsub : Subsingleton (ConnectedComponents ↥(f ⁻¹' {f x₀})) :=
    (Nat.card_eq_one_iff_unique.1 hcard).1
  have hconn : connectedComponentIn (f ⁻¹' {f x₀}) x₀ = f ⁻¹' {f x₀} := by
    refine (connectedComponentIn_subset _ _).antisymm fun y hy => ?_
    rw [connectedComponentIn_eq_image (F := f ⁻¹' {f x₀}) (x := x₀) rfl]
    exact ⟨⟨y, hy⟩, ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _), rfl⟩
  have : ConnectedSpace ↥(f ⁻¹' {f x₀}) :=
    isConnected_iff_connectedSpace.1 (hconn ▸ isConnected_connectedComponentIn_iff.2 rfl)
  have : CompactSpace ↥(f ⁻¹' {f x₀}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage f.continuous).isCompact
  -- the fibre is orientable
  obtain ⟨q, hq, hqi⟩ := exists_injective_fibre_prod_real f hf x₀
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  obtain ⟨oM⟩ := Export.nonempty_orientation_of_isOrientableManifold
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace (n := 3) (M := M) ⟨o⟩)
  obtain ⟨g, n, hF⟩ := exists_isOfType_of_injective_prod_real hF hM oM hq hqi
  have hC : Surface.IsOfType ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) g n 0 :=
    hF.of_homeomorph (Homeomorph.setCongr hconn.symm)
  have hnorm : thurstonNormOfHom φ = (Surface.chiMinusOfType g n : ℕ∞) := by
    refine le_antisymm
      (Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre f hf hfφ hF.hasChiMinus)
      (le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_)
    have h1 := Topology.CircleBundle.mul_chiMinusOfType_le_of_isDualSurface x₀ φ f hf hfφ hcard
      hopen (fun y z => let ⟨j, hj⟩ := htrans y z; ⟨h ^ j, hj⟩) hC hS hc
    rw [one_mul] at h1
    exact_mod_cast h1
  -- the fundamental group of the fibre is the kernel of `φ`
  obtain ⟨hinj, hrange⟩ :=
    Topology.CircleBundle.injective_map_component_and_range_eq_ker f hΦ hfφ
  obtain ⟨r, ⟨a⟩, hpos, hzero⟩ := hC.exists_addEquiv_abelianization
    ⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩
  let e : (Fin r → ℤ) ≃ₗ[ℤ] (Alexander.Module φ hφ) :=
    (a.symm.trans (MulEquiv.toAdditive ((MonoidHom.ofInjective hinj).trans
      (MulEquiv.subgroupCongr hrange)).abelianizationCongr)).toIntLinearEquiv
  refine ⟨hconn, ⟨g, n, hF, hnorm⟩, Module.Free.of_equiv e, Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin, hF.eulerCharacteristic_eq_of_compact.2]
  rcases eq_or_ne n 0 with hn | hn
  · rw [toNat_bettiNumber_three_of_boundary_eq_empty o
      ((boundary_eq_empty_iff_of_isOfType f hf x₀ hC).2 hn)]
    have := hzero hn
    omega
  · rw [toNat_bettiNumber_three_of_boundary_nonempty (Set.nonempty_iff_ne_empty.2 fun he =>
      hn ((boundary_eq_empty_iff_of_isOfType f hf x₀ hC).1 he))]
    have := hpos (Nat.pos_of_ne_zero hn)
    omega

/-- **Equality for a fibred generator.**  Let first homology modulo torsion of `M` be infinite
cyclic, let `φ` generate the integral classes, and let a locally trivial map to the circle with a
compact surface of non-positive Euler characteristic as fibre induce `φ`.  Then the Alexander norm
of `φ` is its Thurston norm plus `1 + b₃(M)`. -/
theorem exists_alexanderNorm_eq_add (o : Manifold.Orientation (𝓡∂ 3) M)
    [Module.Free ℤ (FreeFirstHomology M x₀)] [Module.Finite ℤ (FreeFirstHomology M x₀)]
    (hn : Module.finrank ℤ (FreeFirstHomology M x₀) = 1) (hφ : Subgroup.zpowers φ = ⊤)
    (f : C(M, Circle)) (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hfφ : ∀ γ : FundamentalGroup M x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hF : TopManifold.IsTopologicalManifold 2 ↥(f ⁻¹' {f x₀}))
    (hχ : eulerCharacteristic ↥(f ⁻¹' {f x₀}) ≤ 0) :
    ∃ m : ℕ, thurstonNormOfHom φ = m ∧
      ∀ {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology M x₀)} (hΔ : IsAlexanderPolynomial x₀ Δ),
        alexanderNorm hΔ (realClass φ) = (m : ℝ) + 1 + (bettiNumber 3 M).toNat := by
  have hsurj := surjective_of_zpowers_eq_top hn hφ
  obtain ⟨-, ⟨g, n, hF, hnorm⟩, _, _, hrank⟩ :=
    exists_isOfType_fibre_and_finrank o hsurj f hf hfφ hF
  obtain ⟨Δ', hΔ', -, hbr⟩ :=
    TwistedAlexanderB.exists_isOrderB_isMonic_breadth_of_free (Alexander.Module φ hsurj)
  refine ⟨_, hnorm, fun hΔ => ?_⟩
  rw [alexanderNorm_realClass_eq_of_breadth_eq hn hφ hsurj hΔ hΔ' hbr]
  rw [hF.eulerCharacteristic_eq_of_compact.2] at hχ hrank
  have key : (Module.finrank ℤ (Alexander.Module φ hsurj) : ℤ) =
      Surface.chiMinusOfType g n + 1 + (bettiNumber 3 M).toNat := by
    rw [Surface.chiMinusOfType]
    omega
  exact_mod_cast key

/-- **The exceptions.**  Let a locally trivial map from a compact connected oriented 3-manifold
bounded by tori to the circle have a compact orientable surface as fibre and induce a surjective
class.  The Euler characteristic of the fibre is non-positive exactly when the manifold is neither
`S¹ × S²` nor `S¹ × D²`. -/
theorem eulerCharacteristic_fibre_nonpos_iff (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (hbd : Nonempty (BoundaryTori M k)) (hφ : Function.Surjective φ) (f : C(M, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hfφ : ∀ γ : FundamentalGroup M x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hF : TopManifold.IsTopologicalManifold 2 ↥(f ⁻¹' {f x₀})) :
    eulerCharacteristic ↥(f ⁻¹' {f x₀}) ≤ 0 ↔
      ¬ Nonempty (M ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ Nonempty (M ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨hconn, ⟨g, n, hF, -⟩, _, _, hrank⟩ :=
    exists_isOfType_fibre_and_finrank o hφ f hf hfφ hF
  have hprod : ∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y], (M ≃ₜ Circle × Y) →
      ¬ eulerCharacteristic ↥(f ⁻¹' {f x₀}) ≤ 0 := fun Y _ _ e hχ => by
    let E := FundamentalGroup.homeoCircleProdEquiv e x₀
    let L : ℤ →ₗ[ℤ] ℤ :=
      (AddMonoidHom.toMultiplicative.symm (φ.comp E.symm.toMonoidHom)).toIntLinearMap
    have hL : Function.Injective (φ.comp E.symm.toMonoidHom) :=
      OrzechProperty.injective_of_surjective_endomorphism L (hφ.comp E.symm.surjective)
    have hinj : Function.Injective φ := fun a b hab => E.injective (hL (by simpa using hab))
    have : Subsingleton ↥φ.ker := by
      rw [(MonoidHom.ker_eq_bot_iff φ).2 hinj]
      infer_instance
    have : Subsingleton (Alexander.Module φ hφ) :=
      (QuotientGroup.mk_surjective (s := commutator ↥φ.ker)).subsingleton
    rw [Module.finrank_zero_of_subsingleton] at hrank
    omega
  constructor
  · intro hχ
    have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
    exact ⟨fun ⟨e⟩ => hprod _ e hχ, fun ⟨e⟩ => hprod _ e hχ⟩
  · rintro ⟨hS, hD⟩
    by_contra hχ
    rw [hF.eulerCharacteristic_eq_of_compact.2] at hχ
    have hC : Surface.IsOfType ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) g n 0 :=
      hF.of_homeomorph (Homeomorph.setCongr hconn.symm)
    obtain ⟨rfl, rfl | rfl⟩ : g = 0 ∧ (n = 0 ∨ n = 1) := by omega
    · exact hS (Topology.CircleBundle.nonempty_homeomorph_circle_prod_sphere o f hf x₀ hC)
    · exact hD (Topology.CircleBundle.nonempty_homeomorph_circle_prod_closedBall hbd f hf x₀ hC)

end FurtherTheorems.AlexanderNorm
