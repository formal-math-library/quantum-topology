/-
Knots whose groups agree with their peripheral subgroups.
-/
import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.Knot.ExteriorMarking
import Canon.Lemmas.GroupTheory.PeripheralPairEquiv
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.FibredPair
import Canon.Lemmas.Knot.PeripheralCommute
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Knot.Ambient
import Canon.Other.Proofs.Knot.GordonLuecke.Proofs
import Canon.Other.Proofs.Knot.PeripheralSystem.Proofs

/-!
# Knot groups with their peripheral subgroups determine the knots

An isomorphism of the groups of two knots that carries the subgroup of a peripheral pair onto
that of the other acts on the meridian and the longitude by an invertible integer matrix.  The
linear homeomorphism of the boundary tori with this matrix extends to a homeomorphism of the
exteriors by peripheral rigidity, and by the theorem of Gordon and Luecke the knots are then
carried onto each other by a homeomorphism of the sphere.

## Main results

* `Knot.GenusOneFibred.exists_homeomorph_knotExterior`: the extension to the exteriors.
* `Knot.GenusOneFibred.coarseEquivalent_of_peripheral_mulEquiv`: the knots are coarsely
  equivalent.
-/

noncomputable section

open scoped Manifold
open Metric Set Topology Canon Canon.Chartwise

namespace Knot.GenusOneFibred

private theorem mapOfEq_rfl' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) (α : FundamentalGroup X x) :
    FundamentalGroup.map f x α = FundamentalGroup.mapOfEq f rfl α :=
  ((FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

/-- A homeomorphism of the boundary tori of two smooth tubes along which an isomorphism of the
groups of the complements carries loops to loops extends to the exteriors. -/
theorem exists_homeomorph_knotExterior {σ σ' : SolidTorus → SphereThree} (hs : IsSmoothTube σ)
    (hs' : IsSmoothTube σ') (hσ : Canon.IsTube σ) (hσ' : Canon.IsTube σ') (L : Torus ≃ₜ Torus)
    (hL : (L : C(Torus, Torus)) 1 = 1)
    (φ : FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1) ≃*
      FundamentalGroup ↥(tubeCore σ')ᶜ (hσ'.torusToCompl 1))
    (hφ : ∀ α, φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl α) =
      FundamentalGroup.mapOfEq hσ'.torusToCompl rfl
        (FundamentalGroup.mapOfEq (L : C(Torus, Torus)) hL α)) :
    ∃ e : knotExterior σ ≃ₜ knotExterior σ',
      ∀ t, e (hσ.isTubeFamily.boundaryTorus () t) = hσ'.isTubeFamily.boundaryTorus () (L t) := by
  obtain ⟨_, h, Θ, ε, -, -, -, -, hh, -, hb, hΘ⟩ := hs.exists_exteriorSide hσ
  obtain ⟨O', h', Θ', ε', hO', hOb', hsub', hr', hh', -, hb', hΘ'⟩ := hs'.exists_exteriorSide hσ'
  have hR : IsPeripherallyRigid (EuclideanSpace ℝ (Fin 3)) h' :=
    isPeripherallyRigid_of_discsRetreat (standardOrientation 3) hO' hOb' hh' hb' hsub' hr'
  let i : C(Torus, knotExterior σ) := ⟨_, hσ.continuous_boundaryTorus⟩
  let i' : C(Torus, knotExterior σ') := ⟨_, hσ'.continuous_boundaryTorus⟩
  -- the isomorphism of the groups of the exteriors
  let e₀ := MulEquiv.ofBijective _
    (hσ.bijective_map_knotExteriorToCompl (hσ.isTubeFamily.boundaryTorus () 1))
  let e₀' := MulEquiv.ofBijective _
    (hσ'.bijective_map_knotExteriorToCompl (hσ'.isTubeFamily.boundaryTorus () 1))
  have hi : ∀ {τ : SolidTorus → SphereThree} (hτ : Canon.IsTube τ) (α : FundamentalGroup Torus 1),
      FundamentalGroup.map (knotExteriorToCompl τ) (hτ.isTubeFamily.boundaryTorus () 1)
          (FundamentalGroup.mapOfEq ⟨_, hτ.continuous_boundaryTorus⟩ rfl α) =
        FundamentalGroup.mapOfEq hτ.torusToCompl rfl α := by
    intro τ hτ α
    rw [mapOfEq_rfl']
    refine (mapOfEq_comp (knotExteriorToCompl τ) ⟨_, hτ.continuous_boundaryTorus⟩
      (z := hτ.torusToCompl 1) rfl rfl rfl α).trans ?_
    exact mapOfEq_congr (ContinuousMap.ext fun x => Subtype.ext rfl) _ _ _
  let ψ := (e₀.trans φ).trans e₀'.symm
  have hψ : ∀ α, ψ (FundamentalGroup.mapOfEq i rfl α) =
      FundamentalGroup.mapOfEq i' rfl (FundamentalGroup.mapOfEq (L : C(Torus, Torus)) hL α) :=
    fun α => e₀'.symm_apply_eq.2 (((congrArg φ (hi hσ α)).trans (hφ α)).trans (hi hσ' _).symm)
  -- the correspondence of the paths between boundary points
  set b := ε.trans (L.trans ε'.symm) with hbdef
  have : PathConnectedSpace {x // h x = 0} :=
    ε.symm.surjective.pathConnectedSpace ε.symm.continuous
  let x₀ := ε.symm 1
  have hb₀ : ε' (b x₀) = 1 := by simpa [hbdef, x₀] using hL
  have h₀ : Θ (edgeIncl h x₀) = hσ.isTubeFamily.boundaryTorus () 1 := by
    rw [hΘ, ε.apply_symm_apply]
  have h₀' : Θ' (edgeIncl h' (b x₀)) = hσ'.isTubeFamily.boundaryTorus () 1 := by
    rw [hΘ', hb₀]
  obtain ⟨e, he⟩ := exists_mulEquiv_mapOfEq Θ h₀
  obtain ⟨e', he'⟩ := exists_mulEquiv_mapOfEq Θ' h₀'
  obtain ⟨P⟩ : Nonempty (BoundaryPathIso (edgeIncl h) (edgeIncl h') (b : C(_, _))) := by
    refine nonempty_boundaryPathIso x₀ ((e.trans ψ).trans e'.symm) fun α =>
      e'.symm_apply_eq.2 ?_
    have hε : (ε : C({x // h x = 0}, Torus)) x₀ = 1 := ε.apply_symm_apply 1
    show ψ (e (FundamentalGroup.map (edgeIncl h) x₀ α)) = _
    rw [he, he', mapOfEq_rfl', mapOfEq_rfl' (edgeIncl h'),
      mapOfEq_rfl' (b : C({x // h x = 0}, {x // h' x = 0})) x₀ α]
    let εc : C({x // h x = 0}, Torus) := ε
    let εL : C({x // h x = 0}, Torus) := (L : C(Torus, Torus)).comp εc
    let bc : C({x // h x = 0}, {x // h' x = 0}) := b
    have hεL : εL x₀ = 1 := (congrArg L hε).trans hL
    have hc : (i.comp εc) x₀ = hσ.isTubeFamily.boundaryTorus () 1 := congrArg i hε
    have hc' : (i'.comp εL) x₀ = hσ'.isTubeFamily.boundaryTorus () 1 := congrArg i' hεL
    have hd : ((Θ' : C(_, knotExterior σ')).comp ((edgeIncl h').comp bc)) x₀ =
      hσ'.isTubeFamily.boundaryTorus () 1 := h₀'
    refine (congrArg ψ ((mapOfEq_comp _ _ rfl h₀ h₀ α).trans ((mapOfEq_congr
      (g := i.comp εc) (ContinuousMap.ext hΘ) _ hc α).trans
      (mapOfEq_comp i εc hε rfl hc α).symm))).trans ((hψ _).trans ?_)
    rw [mapOfEq_comp (L : C(Torus, Torus)) εc hε hL hεL α]
    refine ((mapOfEq_comp i' εL hεL rfl hc' α).trans ((mapOfEq_congr
      (ContinuousMap.ext fun x => ((hΘ' _).trans (by simp [i', εc, εL, bc, hbdef])).symm) _ hd
        α).trans ?_))
    exact ((congrArg _ (mapOfEq_comp (edgeIncl h') bc rfl rfl rfl α)).trans
      (mapOfEq_comp (Θ' : C(_, knotExterior σ')) ((edgeIncl h').comp bc) rfl h₀' hd α)).symm
  obtain ⟨H, hH, -⟩ := hR h hh hb hh.isCompact.ne_univ b P
  refine ⟨(Θ.symm.trans H).trans Θ', fun t => ?_⟩
  obtain ⟨x, rfl⟩ := ε.surjective t
  show Θ' (H (Θ.symm (hσ.isTubeFamily.boundaryTorus () (ε x)))) = _
  rw [← hΘ, Θ.symm_apply_apply, hH, hΘ']
  simp [hbdef]

/-- An invertible integer matrix as a homeomorphism of the torus. -/
theorem exists_homeomorph_torus (a b c d : ℤ) (h : IsUnit (a * d - b * c)) :
    ∃ (L : Torus ≃ₜ Torus) (hL : (L : C(Torus, Torus)) 1 = 1), ∀ p q,
      FundamentalGroup.mapOfEq (L : C(Torus, Torus)) hL (torusBaseClass p q) =
        torusBaseClass (a * p + b * q) (c * p + d * q) := by
  obtain ⟨ε, hε⟩ := h
  have hε2 : (ε : ℤ) * ε = 1 := Int.units_coe_mul_self ε
  have hinv : ∀ (A B C D A' B' C' D' : ℤ), A * A' + B * C' = 1 → A * B' + B * D' = 0 →
      C * A' + D * C' = 0 → C * B' + D * D' = 1 → ∀ x : Torus,
      torusMatrixMap A B C D (torusMatrixMap A' B' C' D' x) = x := by
    intro A B C D A' B' C' D' h1 h2 h3 h4 x
    have happ : ∀ (a b c d : ℤ) (x : Torus),
        torusMatrixMap a b c d x = (x.1 ^ a * x.2 ^ b, x.1 ^ c * x.2 ^ d) := fun _ _ _ _ _ => rfl
    rw [happ, happ]
    refine Prod.ext ?_ ?_ <;> simp only [mul_zpow, ← zpow_mul] <;>
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
    · rw [show A' * A + C' * B = 1 by linarith, show B' * A + D' * B = 0 by linarith]
      simp
    · rw [show A' * C + C' * D = 0 by linarith, show B' * C + D' * D = 1 by linarith]
      simp
  let L : Torus ≃ₜ Torus :=
    { toFun := torusMatrixMap d c b a
      invFun := torusMatrixMap (ε * a) (-(ε * c)) (-(ε * b)) (ε * d)
      left_inv := hinv _ _ _ _ d c b a (by linear_combination hε2 - (ε : ℤ) * hε)
        (by ring) (by ring) (by linear_combination hε2 - (ε : ℤ) * hε)
      right_inv := hinv d c b a _ _ _ _ (by linear_combination hε2 - (ε : ℤ) * hε)
        (by ring) (by ring) (by linear_combination hε2 - (ε : ℤ) * hε)
      continuous_toFun := (torusMatrixMap d c b a).continuous
      continuous_invFun := (torusMatrixMap _ _ _ _).continuous }
  refine ⟨L, torusMatrixMap_one d c b a, fun p q => ?_⟩
  refine (mapOfEq_congr (g := torusMatrixMap d c b a) (ContinuousMap.ext fun _ => rfl) _
    (torusMatrixMap_one d c b a) _).trans ?_
  rw [mapOfEq_torusMatrixMap]
  congr 1 <;> ring

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The straight loops of the torus in the group of the complement of the core of the solid torus
of a tube are those of the tube. -/
theorem exists_mulEquiv_torusLoop (T : Tube K) :
    ∃ j : FundamentalGroup K.complement (T.basePoint 0) ≃*
        FundamentalGroup ↥(tubeCore T.solidTorus)ᶜ (T.isTube_solidTorus.torusToCompl 1),
      ∀ p q, j (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q))) =
        FundamentalGroup.mapOfEq T.isTube_solidTorus.torusToCompl rfl (torusBaseClass p q) := by
  have hcompl : (tubeCore T.solidTorus)ᶜ = (K.complement : Set _) := by
    rw [T.tubeCore_solidTorus]
    rfl
  let h : ↥(tubeCore T.solidTorus)ᶜ ≃ₜ ↥K.complement := Homeomorph.setCongr hcompl
  let F : C(Torus, ↥K.complement) := (h : C(_, ↥K.complement)).comp T.isTube_solidTorus.torusToCompl
  have hF : ∀ x : Torus, ((F x : ↥K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) := fun x => by
    show T.circleTube 0 (x.1, (x.2 : ℂ)) = _
    conv_lhs => rw [← Circle.exp_arg x.1]
    exact T.circleTube_exp 0 _ _
  have h1 : F 1 = T.basePoint 0 := Subtype.ext ((hF 1).trans (by simp [Tube.basePoint]))
  obtain ⟨j, hj⟩ := exists_mulEquiv_mapOfEq h
    (x := T.isTube_solidTorus.torusToCompl 1) (y := T.basePoint 0) h1
  refine ⟨j.symm, fun p q => j.symm_apply_eq.2 ?_⟩
  rw [hj, ← T.mapOfEq_torusBaseClass_torusLoop F hF h1 p q]
  exact (mapOfEq_comp _ _ _ _ h1 _).symm

/-- The straight loops of the torus of a tube at the base point of a peripheral pair read along a
path from the tube: they are the products of powers of the pair. -/
theorem exists_mulEquiv_pair (T : Tube K) {x : K.complement} (γ : Path (T.basePoint 0) x) :
    ∃ J : FundamentalGroup K.complement x ≃*
        FundamentalGroup ↥(tubeCore T.solidTorus)ᶜ (T.isTube_solidTorus.torusToCompl 1),
      ∀ p q, J (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass 0) ^ p *
          FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.parallelClass 0) ^ q) =
        FundamentalGroup.mapOfEq T.isTube_solidTorus.torusToCompl rfl (torusBaseClass p q) := by
  obtain ⟨j, hj⟩ := exists_mulEquiv_torusLoop T
  have hm : j (T.meridianClass 0) =
      FundamentalGroup.mapOfEq T.isTube_solidTorus.torusToCompl rfl (torusBaseClass 1 0) := hj 1 0
  have hl : j (T.parallelClass 0) =
      FundamentalGroup.mapOfEq T.isTube_solidTorus.torusToCompl rfl (torusBaseClass 0 1) := hj 0 1
  refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.trans j, fun p q => ?_⟩
  rw [map_mul, map_zpow, map_zpow, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hm, hl, ← map_zpow, ← map_zpow,
    ← map_mul, torusBaseClass_zpow, torusBaseClass_zpow, torusBaseClass_mul]
  simp

/-- **Knots whose groups agree with their peripheral subgroups are coarsely equivalent**, provided
the longitude of the second has infinite order. -/
theorem coarseEquivalent_of_peripheral_mulEquiv {x : K.complement} {x' : K'.complement}
    {μ ℓ : FundamentalGroup K.complement x} {μ' ℓ' : FundamentalGroup K'.complement x'}
    (hp : IsPeripheralPair K μ ℓ) (hp' : IsPeripheralPair K' μ' ℓ')
    (hℓ' : ∀ j : ℤ, ℓ' ^ j = 1 → j = 0)
    (φ : FundamentalGroup K.complement x ≃* FundamentalGroup K'.complement x')
    (hφ : (Subgroup.closure {μ, ℓ}).map φ.toMonoidHom = Subgroup.closure {μ', ℓ'}) :
    CoarseEquivalent K.carrier K'.carrier := by
  have hc := commute_of_isPeripheralPair hp
  have hc' := commute_of_isPeripheralPair hp'
  have hmem : ∀ g ∈ Subgroup.closure ({μ, ℓ} : Set _), ∃ i k : ℤ, φ g = μ' ^ i * ℓ' ^ k :=
    fun g hg => Subgroup.exists_zpow_mul_zpow_of_mem_closure_pair hc'
      (hφ ▸ Subgroup.mem_map_of_mem φ.toMonoidHom hg)
  have hmem' : ∀ g ∈ Subgroup.closure ({μ', ℓ'} : Set _),
      ∃ i k : ℤ, φ (μ ^ i * ℓ ^ k) = g := fun g hg => by
    obtain ⟨y, hy, rfl⟩ := hφ.symm ▸ hg
    obtain ⟨i, k, rfl⟩ := Subgroup.exists_zpow_mul_zpow_of_mem_closure_pair hc hy
    exact ⟨i, k, rfl⟩
  obtain ⟨a, c, hμ⟩ := hmem μ (Subgroup.subset_closure (Or.inl rfl))
  obtain ⟨b, d, hℓ⟩ := hmem ℓ (Subgroup.subset_closure (Or.inr rfl))
  obtain ⟨A, C, hμA⟩ := hmem' μ' (Subgroup.subset_closure (Or.inl rfl))
  obtain ⟨B, D, hℓB⟩ := hmem' ℓ' (Subgroup.subset_closure (Or.inr rfl))
  -- coordinates in the subgroup of the second pair are unique
  have hcomb : ∀ i k : ℤ, φ (μ ^ i * ℓ ^ k) = μ' ^ (a * i + b * k) * ℓ' ^ (c * i + d * k) := by
    intro i k
    rw [map_mul, map_zpow, map_zpow, hμ, hℓ, (hc'.zpow_zpow a c).mul_zpow,
      (hc'.zpow_zpow b d).mul_zpow, zpow_add, zpow_add, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, mul_assoc, ← mul_assoc (ℓ' ^ (c * i)), ← (hc'.zpow_zpow (b * k) (c * i)).eq]
    simp only [mul_assoc]
  have hinj := (abelianization_meridian hp').2
  have huniq : ∀ i k : ℤ, μ' ^ i * ℓ' ^ k = 1 → i = 0 ∧ k = 0 := by
    intro i k h
    have h' := congrArg Abelianization.of h
    rw [map_mul, map_zpow, map_zpow, hp'.abelianization_of_eq_one, one_zpow, mul_one,
      map_one] at h'
    obtain rfl : i = 0 := hinj (by simpa using h')
    exact ⟨rfl, hℓ' k (by simpa using h)⟩
  have hsub : ∀ i k i' k' : ℤ, μ' ^ i * ℓ' ^ k = μ' ^ i' * ℓ' ^ k' → i = i' ∧ k = k' := by
    intro i k i' k' h
    obtain ⟨h1, h2⟩ := huniq (i - i') (k - k') (by
      rw [sub_eq_neg_add, zpow_add, zpow_sub, mul_assoc, ← mul_assoc (μ' ^ i), h, zpow_neg]
      group)
    constructor <;> omega
  obtain ⟨hA, hC⟩ := hsub _ _ 1 0 ((hcomb A C).symm.trans (by simpa using hμA))
  obtain ⟨hB, hD⟩ := hsub _ _ 0 1 ((hcomb B D).symm.trans (by simpa using hℓB))
  have hdet : IsUnit (a * d - b * c) :=
    IsUnit.of_mul_eq_one (A * D - B * C) (by
      linear_combination (c * B + d * D) * hA + hD - (c * A + d * C) * hB)
  -- the exteriors
  obtain ⟨L, hL, hLp⟩ := exists_homeomorph_torus a b c d hdet
  obtain ⟨T, -, -, γ, hγμ, hγℓ⟩ := hp
  obtain ⟨T', -, -, γ', hγμ', hγℓ'⟩ := hp'
  obtain ⟨J, hJ⟩ := exists_mulEquiv_pair T γ
  obtain ⟨J', hJ'⟩ := exists_mulEquiv_pair T' γ'
  rw [hγμ, hγℓ] at hJ
  rw [hγμ', hγℓ'] at hJ'
  let Φ := (J.symm.trans φ).trans J'
  have hgen : ∀ p q : ℤ, Φ (FundamentalGroup.mapOfEq T.isTube_solidTorus.torusToCompl rfl
      (torusBaseClass p q)) = FundamentalGroup.mapOfEq T'.isTube_solidTorus.torusToCompl rfl
        (torusBaseClass (a * p + b * q) (c * p + d * q)) := by
    intro p q
    rw [← hJ, ← hJ', ← hcomb]
    exact congrArg (fun g => J' (φ g)) (J.symm_apply_apply _)
  obtain ⟨e, he⟩ := exists_homeomorph_knotExterior T.isSmoothTube_solidTorus
    T'.isSmoothTube_solidTorus T.isTube_solidTorus T'.isTube_solidTorus L hL Φ fun α => by
      obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass α
      rw [hgen, hLp]
  have hGL := GordonLuecke.areHomeoEquivalent_of_exteriorHomeomorph
    areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved
    T.isTube_solidTorus T'.isTube_solidTorus e (by
      rw [← range_comp, show e ∘ T.isTube_solidTorus.isTubeFamily.boundaryTorus () =
        T'.isTube_solidTorus.isTubeFamily.boundaryTorus () ∘ L from funext he,
        L.surjective.range_comp])
  rw [T.tubeCore_solidTorus, T'.tubeCore_solidTorus] at hGL
  exact hGL

end Knot.GenusOneFibred

end
