/-
The linear map of a bordism in twisted finite gauge theory: the relation of the proofs and the
official amplitude.
-/
import Canon.Lemmas.FiniteGauge.BundleClassIntegral
import Canon.Lemmas.Links2.Proofs.FiniteGauge.IsoClasses
import Canon.Lemmas.Links2.Proofs.FiniteGauge.MatrixElement
import Canon.Lemmas.Links2.Proofs.FiniteGauge.TwistedState
import Canon.Other.Proofs.TQFT.FiniteGauge.BordismMap

/-!
# The linear map of a bordism

A bordism acts on the states of its incoming end.  In the proofs the value of the image of a state
at a bundle over the outgoing end is the sum, over the isomorphism classes of bundles over the
incoming end, of the mass times the matrix element times the value of the state.  Officially it is
an integral over the flat bundles on the bordism with a given restriction to the outgoing end.  For
ends of even dimension the two linear maps agree.

## Main results

* `Published2.Links.FiniteGauge.apply_eq_finsum_matrixElement`: the amplitude by matrix elements.
* `Published2.Links.FiniteGauge.isBordismMap_iff`: the linear maps of a bordism agree.
-/

open AlgebraicTopology BordismB CategoryTheory FiniteGauge groupCohomology
open Published2.Bordism (boundaryInclusion)
open scoped Manifold

noncomputable section

namespace Published2.Links.FiniteGauge

/-- The integral over all flat bundles on a space is a sum over the isomorphism classes of
bundles, for any member of each class and any points in its fibres. -/
theorem bundleIntegral_univ_eq_finsum_mass {G M : Type} [Group G] [TopologicalSpace M]
    [LocallyPathConnectedSpace M] (hM : SemilocallySimplyConnected M) (H : PathTransport M G → ℂ)
    (hH : ∀ (ρ : PathTransport M G) (k : M → G), H (ρ.gauge k) = H ρ)
    (P : Canon.FiniteGauge.IsoClasses G M → Canon.FiniteGauge.PrincipalBundle G M)
    (hP : ∀ q, (P q).isoClass = q) (S : ∀ q x, (P q).proj ⁻¹' {x}) :
    bundleIntegral ∅ Set.univ H = ∑ᶠ q : Canon.FiniteGauge.IsoClasses G M,
      (q.mass : ℂ) * H ((official (P q)).toPathTransport (S q)) := by
  have hK : ∀ {Q Q' : PrincipalBundleB G M} (_ : IsIsomorphic Q Q') (T : ∀ x, Q.proj ⁻¹' {x})
      (T' : ∀ x, Q'.proj ⁻¹' {x}), H (Q.toPathTransport T) = H (Q'.toPathTransport T') :=
    fun h T T' => by
      obtain ⟨k, hk⟩ := PrincipalBundleB.exists_eq_gauge_of_isIsomorphic h T T'
      rw [hk, hH]
  rw [← finsum_isoClass_eq_bundleIntegral hM H hH
    (fun Q => H (Q.toPathTransport Q.nonempty_points.some)) fun Q T => hK ⟨Iso.refl Q⟩ _ T]
  refine (finsum_eq_of_bijective isoClassesEquiv isoClassesEquiv.bijective fun q => ?_).symm
  have hq : Quotient.mk (isIsomorphicSetoid _) (isoClassesEquiv q).out =
      Quotient.mk _ (official (P q)) :=
    (Quotient.out_eq _).trans (congrArg isoClassesEquiv (hP q)).symm
  have hm : q.mass = 1 / (Nat.card (Aut (isoClassesEquiv q).out) : ℚ) :=
    (isoClassMeasure_isoClassesEquiv q).symm.trans
      (congrArg isoClassMeasure (Quotient.out_eq (isoClassesEquiv q)).symm)
  rw [hK (Quotient.exact hq) _ (S q), hm, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    one_div_mul_eq_div]

variable {G : Type} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

section Matrix

variable {M N : ClosedOrientedManifold d} {V : BordismB M N} {y₀ : FundamentalCycle M}
  {y₁ : FundamentalCycle N} (w : V.FundamentalChain y₀ y₁) (f : StateSpace α hα M)
  (τ : PathTransport M.carrier G) (τ' : PathTransport N.carrier G)

/-- The matrix element times the value of a state as one integral. -/
theorem matrixElement_mul_eq_bundleIntegral :
    matrixElement α hα w τ τ' * f τ y₀.chain = bundleIntegral (Set.range (boundaryInclusion V))
      {ρ | ρ.comap (boundaryInclusion V) = PathTransport.sum τ τ'} fun ρ =>
        (chainPhase (ρ.cochain α) w.chain : ℂ) * f (ρ.comap V.inEnd) y₀.chain := by
  rw [matrixElement_eq_bundleIntegral_ends, ← bundleIntegral_mul_const]
  refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
  rw [((comap_ends_eq_sum_iff V).1 hρ).1]

/-- The matrix element times the value of a state depends only on the class of the bundle over the
incoming end. -/
theorem matrixElement_mul_gauge (h : M.carrier → G) :
    matrixElement α hα w (τ.gauge h) τ' * f (τ.gauge h) y₀.chain =
      matrixElement α hα w τ τ' * f τ y₀.chain := by
  have hF := amplitude_integrand_gauge_of_eq_one hα V f w.chain y₀.chain y₁.chain
    y₀.isFundamentalCycle y₁.isFundamentalCycle w.boundary_eq
  have hk := (injective_ends V).extend_apply (Sum.elim h 1) (1 : V.carrier → G)
  have hs : PathTransport.sum (τ.gauge h) τ' = (PathTransport.sum τ τ').gauge (Sum.elim h 1) := by
    rw [PathTransport.sum_gauge]
    exact congrArg (PathTransport.sum (τ.gauge h)) τ'.gauge_one.symm
  rw [matrixElement_mul_eq_bundleIntegral, matrixElement_mul_eq_bundleIntegral, hs,
    bundleIntegral_comap_eq_gauge (boundaryInclusion V) _ _ _ hk _ fun ρ m _ hm =>
      hF ρ m fun x ⟨z, hz⟩ => hm x ⟨Sum.inr z, hz⟩]
  refine congrArg _ (funext fun ρ => hF ρ _ ?_)
  rintro _ ⟨z, rfl⟩
  exact hk (Sum.inr z)

/-- The matrix element times the value of a state does not depend on the fundamental cycle of the
incoming end. -/
theorem matrixElement_mul_eq_of_fundamentalChain {y : FundamentalCycle M}
    (w' : V.FundamentalChain y y₁) :
    matrixElement α hα w' τ τ' * f τ y.chain = matrixElement α hα w τ τ' * f τ y₀.chain := by
  obtain ⟨a, ha⟩ := M.exists_boundary_eq_sub y₀.isFundamentalCycle y.isFundamentalCycle
  have hy : y.chain = HAdd.hAdd (β := singularChain M.carrier d) y₀.chain
      (singularChainBoundary M.carrier (d + 1) a) := by
    rw [ha]
    exact (add_sub_cancel _ _).symm
  have hb : (𝓡∂ (d + 1)).boundary V.carrier = Set.range V.inEnd ∪ Set.range V.outEnd := by
    rw [V.boundary_eq, V.image_inCollar_zero, V.image_outCollar_zero]
    rfl
  let w'' : V.FundamentalChain y y₁ :=
    { chain := w.chain - singularChainPush (d + 1) V.inEnd a
      boundary_eq := by
        have e := singularChainBoundary_singularChainPush (d + 1) V.inEnd a
        have hw : singularChainBoundary V.carrier (d + 1) w.chain =
          singularChainPush d V.outEnd y₁.chain - singularChainPush d V.inEnd y₀.chain :=
            w.boundary_eq
        change singularChainBoundary V.carrier (d + 1) _ =
          singularChainPush d V.outEnd y₁.chain - singularChainPush d V.inEnd y.chain
        rw [map_sub, e, hw, hy, map_add]
        exact sub_sub _ _ _
      isFundamentalCycle := by
        rw [sub_eq_add_neg, ← map_neg]
        exact w.isFundamentalCycle.add_of_mem_boundary
          (singularChainPush_mem_singularChainsIn_of_forall (d + 1) V.inEnd
            (fun x => hb ▸ Or.inl ⟨x, rfl⟩) (-a)) }
  rw [matrixElement_mul_eq_bundleIntegral, matrixElement_mul_eq_bundleIntegral]
  refine congrArg _ (funext fun ρ => ?_)
  rw [← chainPhase_fundamentalChain_eq w' hα w'' ρ, hy]
  exact amplitude_integrand_sub_push V f w.chain y₀.chain y₀.isFundamentalCycle a ρ

variable {f τ'}

/-- **The amplitude by matrix elements.** -/
theorem apply_eq_bundleIntegral_matrixElement {Φ : StateSpace α hα M →ₗ[ℂ] StateSpace α hα N}
    (h : IsAmplitude α hα V Φ) :
    Φ f τ' y₁.chain = bundleIntegral ∅ Set.univ fun τ =>
      matrixElement α hα w τ τ' * f τ y₀.chain := by
  rw [h f τ' w.chain y₀.chain y₁.chain w.isFundamentalCycle y₀.isFundamentalCycle
    y₁.isFundamentalCycle w.boundary_eq, bundleIntegral_outEnd_eq V τ' _ fun ρ k _ hk =>
      amplitude_integrand_gauge_of_eq_one hα V f w.chain y₀.chain y₁.chain y₀.isFundamentalCycle
        y₁.isFundamentalCycle w.boundary_eq ρ k (by rintro _ ⟨z, rfl⟩; exact hk z)]
  exact congrArg _ (funext fun τ => (matrixElement_mul_eq_bundleIntegral w f τ τ').symm)

/-- **The amplitude as a sum over the isomorphism classes of bundles** over the incoming end, for
any member of each class, any points in its fibres and any fundamental cycles. -/
theorem apply_eq_finsum_matrixElement {Φ : StateSpace α hα M →ₗ[ℂ] StateSpace α hα N}
    (h : IsAmplitude α hα V Φ)
    (P : Canon.FiniteGauge.IsoClasses G M.carrier → Canon.FiniteGauge.PrincipalBundle G M.carrier)
    (hP : ∀ q, (P q).isoClass = q) (S : ∀ q x, (P q).proj ⁻¹' {x})
    (y : Canon.FiniteGauge.IsoClasses G M.carrier → FundamentalCycle M)
    (w : ∀ q, V.FundamentalChain (y q) y₁) :
    Φ f τ' y₁.chain = ∑ᶠ q : Canon.FiniteGauge.IsoClasses G M.carrier, (q.mass : ℂ) *
      (matrixElement α hα (w q) ((official (P q)).toPathTransport (S q)) τ' *
        f ((official (P q)).toPathTransport (S q)) (y q).chain) := by
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) M.carrier
  let w' := (FundamentalChain.instNonempty V
    ⟨stateCycle M, isFundamentalCycle_stateCycle M⟩ y₁).some
  rw [apply_eq_bundleIntegral_matrixElement w' h, bundleIntegral_univ_eq_finsum_mass
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d) M.carrier) _
    (fun τ k => matrixElement_mul_gauge w' f τ τ' k) P hP S]
  exact finsum_congr fun q => congrArg (_ * ·)
    (matrixElement_mul_eq_of_fundamentalChain (w q) f _ τ' w')

end Matrix

open ClosedOrientedManifold (ofOther)

variable (hα) in
/-- The states of the proofs and the official states for a manifold of the proofs. -/
def closedStateEquiv (X : Canon.ClosedOrientedManifold d) :
    (Canon.FiniteGauge.twistedStateSpace X.orientation fun g => Additive.ofMul (α g)).1 ≃ₗ[ℂ]
      StateSpace α hα (ofOther X) :=
  twistedStateEquiv hα (ofOther X)

variable {X Y : Canon.ClosedOrientedManifold d}

/-- The value of a state at any member of an isomorphism class of bundles, for any points in its
fibres and any fundamental cycle. -/
theorem closedStateEquiv_apply
    (v : (Canon.FiniteGauge.twistedStateSpace X.orientation fun g => Additive.ofMul (α g)).1)
    {q : Canon.FiniteGauge.IsoClasses G X.carrier}
    (P : {P : Canon.FiniteGauge.PrincipalBundle G X.carrier // P.isoClass = q})
    (S : ∀ x, P.1.proj ⁻¹' {x}) (y : FundamentalCycle (ofOther X)) :
    closedStateEquiv hα X v ((official P.1).toPathTransport S) y.chain =
      v.1 q P (choiceEquiv (Y := ofOther X) P.1 (S, y)) := by
  obtain ⟨P, rfl⟩ := P
  exact twistedStateEquiv_apply hα (ofOther X) v P S y

/-- The official amplitude of a state of the proofs, as a sum over the isomorphism classes of
bundles over the incoming end. -/
theorem apply_closedStateEquiv_eq_finsum {N : ClosedOrientedManifold d} {V : BordismB (ofOther X) N}
    {Φ : StateSpace α hα (ofOther X) →ₗ[ℂ] StateSpace α hα N} (h : IsAmplitude α hα V Φ)
    (v : (Canon.FiniteGauge.twistedStateSpace X.orientation fun g => Additive.ofMul (α g)).1)
    (rep : ∀ q : Canon.FiniteGauge.IsoClasses G X.carrier,
      {P : Canon.FiniteGauge.PrincipalBundle G X.carrier // P.isoClass = q})
    (S : ∀ q x, (rep q).1.proj ⁻¹' {x})
    (y : Canon.FiniteGauge.IsoClasses G X.carrier → FundamentalCycle (ofOther X))
    (τ' : PathTransport N.carrier G) {y₁ : FundamentalCycle N}
    (w : ∀ q, V.FundamentalChain (y q) y₁) :
    Φ (closedStateEquiv hα X v) τ' y₁.chain =
      ∑ᶠ q : Canon.FiniteGauge.IsoClasses G X.carrier, (q.mass : ℂ) *
        matrixElement α hα (w q) ((official (rep q).1).toPathTransport (S q)) τ' *
          v.1 q (rep q) (choiceEquiv (Y := ofOther X) (rep q).1 (S q, y q)) := by
  refine (apply_eq_finsum_matrixElement h (fun q => (rep q).1) (fun q => (rep q).2) S y w).trans
    (finsum_congr fun q => ?_)
  rw [← closedStateEquiv_apply (hα := hα) v (rep q) (S q) (y q), mul_assoc]

/-- A linear map is the map of a bordism in the proofs exactly when the images of the states have
the values that the official amplitude gives. -/
theorem isBordismMap_iff_forall (hd : Even d) (W : Canon.Bordism X Y)
    {Φ : StateSpace α hα (ofOther X) →ₗ[ℂ] StateSpace α hα (ofOther Y)}
    (hΦ : IsAmplitude α hα (Bordism.official W) Φ)
    (L : (Canon.FiniteGauge.twistedStateSpace X.orientation fun g => Additive.ofMul (α g)).1 →ₗ[ℂ]
      (Canon.FiniteGauge.twistedStateSpace Y.orientation fun g => Additive.ofMul (α g)).1) :
    Canon.FiniteGauge.IsBordismMap (fun g => Additive.ofMul (α g)) W hd L ↔
      ∀ v (τ' : PathTransport Y.carrier G) (y₁ : FundamentalCycle (ofOther Y)),
        closedStateEquiv hα Y (L v) τ' y₁.chain =
          Φ (closedStateEquiv hα X v) τ' y₁.chain := by
  let w := fun y₀ y₁ => (FundamentalChain.instNonempty (Bordism.official W) y₀ y₁).some
  constructor
  · intro h v τ' y₁
    have : LocallyPathConnectedSpace Y.carrier :=
      ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) Y.carrier
    obtain ⟨Q, S₁, rfl⟩ := PrincipalBundleB.exists_toPathTransport_eq
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d) Y.carrier) τ'
    let rep : ∀ q : Canon.FiniteGauge.IsoClasses G X.carrier,
      {P : Canon.FiniteGauge.PrincipalBundle G X.carrier // P.isoClass = q} :=
        fun q => ⟨Quot.out q, Quot.out_eq q⟩
    let S : ∀ q x, (rep q).1.proj ⁻¹' {x} := fun q => (official (rep q).1).nonempty_points.some
    let y₀ : FundamentalCycle (ofOther X) := ⟨stateCycle _, isFundamentalCycle_stateCycle _⟩
    obtain ⟨z, hz, hL⟩ := h rep (fun q => choiceEquiv (Y := ofOther X) (rep q).1 (S q, y₀)) v
      (principalBundle.symm Q) (choiceEquiv (Y := ofOther Y) (principalBundle.symm Q) (S₁, y₁))
    refine (closedStateEquiv_apply (L v) ⟨principalBundle.symm Q, rfl⟩ S₁ y₁).trans
      (hL.trans (Eq.trans (finsum_congr fun q => ?_) (apply_closedStateEquiv_eq_finsum hΦ v rep S
        (fun _ => y₀) _ fun _ => w y₀ y₁).symm))
    rw [(isMatrixElement_iff (w y₀ y₁) hα hd).1 (hz q)]
    rfl
  · intro h rep t v Qout tout
    choose c hc using fun q => (choiceEquiv (Y := ofOther X) (rep q).1).surjective (t q)
    obtain rfl := funext hc
    obtain ⟨⟨S₁, y₁⟩, rfl⟩ := (choiceEquiv (Y := ofOther Y) Qout).surjective tout
    refine ⟨fun q => matrixElement α hα (w (c q).2 y₁)
      ((official (rep q).1).toPathTransport (c q).1) ((official Qout).toPathTransport S₁),
      fun q => (isMatrixElement_iff (w (c q).2 y₁) hα hd).2 rfl, ?_⟩
    exact (closedStateEquiv_apply (L v) ⟨Qout, rfl⟩ S₁ y₁).symm.trans ((h v _ y₁).trans
      (apply_closedStateEquiv_eq_finsum hΦ v rep (fun q => (c q).1) (fun q => (c q).2) _ fun q =>
        w (c q).2 y₁))

/-- **The linear maps of a bordism agree.**  For ends of even dimension, a linear map of the state
spaces of the ends is the map of the bordism in the proofs exactly when it is the official amplitude
of the bordism, with the state spaces identified. -/
theorem isBordismMap_iff (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (hd : Even d)
    (W : Canon.Bordism X Y)
    (L : (Canon.FiniteGauge.twistedStateSpace X.orientation fun g => Additive.ofMul (α g)).1 →ₗ[ℂ]
      (Canon.FiniteGauge.twistedStateSpace Y.orientation fun g => Additive.ofMul (α g)).1) :
    Canon.FiniteGauge.IsBordismMap (fun g => Additive.ofMul (α g)) W hd L ↔
      IsAmplitude α hα (Bordism.official W) ((closedStateEquiv hα Y).toLinearMap ∘ₗ
        L ∘ₗ (closedStateEquiv hα X).symm.toLinearMap) := by
  obtain ⟨Φ, hΦ⟩ := exists_isAmplitude_bordism (hα := hα) (Bordism.official W)
  rw [isBordismMap_iff_forall hd W hΦ]
  constructor
  · intro h
    have e : (closedStateEquiv hα Y).toLinearMap ∘ₗ L ∘ₗ (closedStateEquiv hα X).symm.toLinearMap =
        Φ := LinearMap.ext fun f => Published2.FiniteGauge.state_ext fun τ' y' hy' =>
      (h ((closedStateEquiv hα X).symm f) τ' ⟨y', hy'⟩).trans
        (congrArg (fun g => Φ g τ' y') ((closedStateEquiv hα X).apply_symm_apply f))
    rwa [e]
  · intro h v τ' y₁
    rw [← Published2.FiniteGauge.eq_of_isAmplitude h hΦ]
    exact congrArg (fun u => closedStateEquiv hα Y (L u) τ' y₁.chain)
      ((closedStateEquiv hα X).symm_apply_apply v).symm

end Published2.Links.FiniteGauge
