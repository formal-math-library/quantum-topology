import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.HomologyCylinder.BoundaryLoop
import Canon.Lemmas.HomologyCylinder.OrientationClass
import Canon.Lemmas.HomologyCylinder.RealisedValues
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.LinearAlgebra.StdBasis

/-!
# Realisation of values by filling two halves with an exterior

Let two copies of the surface, glued along the boundary circle, form a space `B` with a
homomorphism `I` to a free group `F` that is one isomorphism on both halves, and exponents `χ`
that together with the abelianised `I` are onto. Suppose that for all `l a` in the term `k ≥ 1`
with `∏ l a x a l a⁻¹ = ∏ x a` modulo the term `k + 2` the space `B` bounds a 3-manifold, acyclic
above degree one, whose fundamental group maps to `F ⧸ Γ_{k+1} F` by `c ↦ I c ∏ l a ^ χ c a`,
injectively on abelianisations. Then every family of values fixing the boundary word modulo the
term `k + 2` is realised by a homology cylinder modulo the term `k + 1`.

## Main results

* `HomologyCylinder.exists_cylinder_of_exterior`: one exterior gives one cylinder and its values.
* `HomologyCylinder.exists_realisation_of_exteriors`: all values are realised.
-/

noncomputable section

open CategoryTheory AlgebraicTopology TopManifold Set
open scoped commutatorElement

namespace HomologyCylinder

variable {g m k : ℕ} {S : Surface.OneBoundary g} {X : Type} {B : Type} [TopologicalSpace B]

/-- One exterior of the two halves gives a cylinder, with the values that its map to the
nilpotent quotient prescribes. -/
theorem exists_cylinder_of_exterior
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))
    (jp jm : C(S.carrier, B)) (hjp : Topology.IsEmbedding jp) (hjm : Topology.IsEmbedding jm)
    (hcover : range jp ∪ range jm = univ) (hinter : range jp ∩ range jm = jp '' S.boundary)
    (he : ∀ x ∈ S.boundary, jp x = jm x)
    (I : FundamentalGroup B (jp S.basepoint) →* FreeGroup (Fin m))
    (J : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin m))
    (hIp : ∀ x, I (FundamentalGroup.map jp S.basepoint x) = J x)
    (hIm : ∀ x, I (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm x) = J x)
    (χ : FundamentalGroup B (jp S.basepoint) →* Multiplicative (Fin m → ℤ)) (hk : 1 ≤ k)
    (l : Fin m → (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries k)
    (Y : Type) [TopologicalSpace Y] (hY : IsTopologicalManifold 3 Y) (hYc : CompactSpace Y)
    [PathConnectedSpace Y] (Θ : C(B, Y)) (hΘ : Topology.IsEmbedding Θ)
    (hΘY : range Θ = manifoldBoundary 3 Y)
    (hYn : ∀ n, 2 ≤ n → Subsingleton ((singularChainsOver ℤ Y).homology n))
    (ψ : FundamentalGroup Y (Θ (jp S.basepoint)) →*
      FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1))
    (hψ : ∀ c, ψ (FundamentalGroup.map Θ (jp S.basepoint) c) =
      QuotientGroup.mk (I c * (FreeGroup.powProd (χ c).toAdd l).1))
    (hψi : Function.Injective (Abelianization.map ψ)) :
    ∃ M : HomologyCylinder S, ∀ x z : FundamentalGroup S.carrier S.basepoint,
      (J z)⁻¹ * (FreeGroup.powProd
          ((χ (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm x)).toAdd -
            (χ (FundamentalGroup.map jp S.basepoint x)).toAdd) l).1 ∈
        (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1) →
      (QuotientGroup.mk (M.piMinus x) :
          _ ⧸ (⊤ : Subgroup
            (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries (k + 1)) =
        QuotientGroup.mk (M.piPlus (z * x)) := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  have hS : ∀ n, 2 ≤ n → Subsingleton ((singularHomologyB ℤ n).obj (TopCat.of S.carrier)) :=
    fun n hn => (Nat.eq_or_lt_of_le hn).elim (fun h => h ▸ S.subsingleton_homology_two)
      fun h => (subsingleton_homology_univ_iff n).1 (subsingleton_homology_univ_of_lt ℤ
        (exists_halfSpace_embedding S.isTopologicalManifold) h)
  -- the two maps, in first homology and on fundamental groups
  have hab : ∀ (f : C(S.carrier, Y)) (y : Y) (hy : f S.basepoint = y)
      (ψ' : FundamentalGroup Y y →*
        FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1))
      (c : FundamentalGroup S.carrier S.basepoint →* Multiplicative (Fin m → ℤ)),
      Function.Injective (Abelianization.map ψ') →
      (∀ x, ψ' (FundamentalGroup.mapOfEq f hy x) =
        QuotientGroup.mk (J x * (FreeGroup.powProd (c x).toAdd l).1)) →
      ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) := by
    rintro f y rfl ψ' c hinj hval n
    match n with
    | 0 =>
      have : PathConnectedSpace (TopCat.of S.carrier) := ‹_›
      have : PathConnectedSpace (TopCat.of Y) := ‹_›
      exact isIso_singularHomologyFunctor_zero_map _ _
    | 1 =>
      refine FundamentalGroup.isIso_map_of_bijective_abelianization f S.basepoint
        (FundamentalGroup.bijective_abelianization_map_of_comp f S.basepoint ψ' hinj ?_)
      have heq : Abelianization.map (ψ'.comp (FundamentalGroup.map f S.basepoint)) =
          Abelianization.map ((QuotientGroup.mk' _).comp J.toMonoidHom) := by
        refine Abelianization.hom_ext _ _ (MonoidHom.ext fun x => ?_)
        have h := hval x
        rw [FundamentalGroup.mapOfEq_rfl] at h
        have hl : Abelianization.of (QuotientGroup.mk (FreeGroup.powProd (c x).toAdd l).1 :
            FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1)) =
              1 :=
          Subgroup.map_eq_one_of_mem_lowerCentralSeries
            (Abelianization.of.comp (QuotientGroup.mk' _)) hk (FreeGroup.powProd (c x).toAdd l).2
        change Abelianization.of (ψ' (FundamentalGroup.map f S.basepoint x)) =
          Abelianization.of (QuotientGroup.mk (J x))
        rw [h, QuotientGroup.mk_mul, map_mul, hl, mul_one]
      rw [heq, ← Abelianization.map_comp]
      exact (Subgroup.bijective_abelianization_map_mk'
        (Subgroup.lowerCentralSeries_le_commutator (by omega))).comp
          J.abelianizationCongr.bijective
    | n + 2 =>
      rw [ConcreteCategory.isIso_iff_bijective]
      have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S.carrier)) := hS _ (by omega)
      have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) := hYn _ (by omega)
      exact ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨0, Subsingleton.elim _ _⟩⟩
  have hp : ∀ x, ψ (FundamentalGroup.mapOfEq (Θ.comp jp) (rfl : (Θ.comp jp) S.basepoint = _) x) =
      QuotientGroup.mk (J x *
        (FreeGroup.powProd (χ (FundamentalGroup.map jp S.basepoint x)).toAdd l).1) := fun x => by
    rw [FundamentalGroup.mapOfEq_rfl]
    refine (congrArg ψ (FundamentalGroup.map_comp_apply Θ jp S.basepoint x)).trans ?_
    rw [hψ, hIp]
  have hm' : (Θ.comp jm) S.basepoint = Θ (jp S.basepoint) :=
    congrArg Θ (he _ S.basepoint_mem).symm
  have hm : ∀ x, ψ (FundamentalGroup.mapOfEq (Θ.comp jm) hm' x) =
      QuotientGroup.mk (J x * (FreeGroup.powProd
        (χ (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm x)).toAdd l).1) := fun x => by
    rw [← FundamentalGroup.mapOfEq_comp jm Θ (he _ S.basepoint_mem).symm rfl hm',
      MonoidHom.comp_apply, FundamentalGroup.mapOfEq_rfl, hψ, hIm]
  have hisop := hab (Θ.comp jp) _ rfl ψ (χ.comp (FundamentalGroup.map jp S.basepoint)) hψi hp
  have hisom := hab (Θ.comp jm) _ hm' ψ
    (χ.comp (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm)) hψi hm
  have hu : range (Θ.comp jp) ∪ range (Θ.comp jm) = manifoldBoundary 3 Y := by
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp, ← image_union,
      hcover, image_univ, hΘY]
  have hi : range (Θ.comp jp) ∩ range (Θ.comp jm) = Θ.comp jp '' S.boundary := by
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp,
      ← image_inter hΘ.injective, hinter, image_comp]
  have he' : ∀ x ∈ S.boundary, Θ.comp jp x = Θ.comp jm x := fun x hx => congrArg Θ (he x hx)
  obtain ⟨z₀, hz₀, hplus, hminus⟩ := exists_orientationClass (M := Y) S (plus := Θ.comp jp)
    (minus := Θ.comp jm) hY hu he' (hΘ.comp hjp) hi (hYn 2 le_rfl)
  let M : HomologyCylinder S :=
    { carrier := Y
      isTopologicalManifold := hY
      compactSpace := hYc
      fundamentalClass := z₀
      exists_orientation := hz₀
      plus := Θ.comp jp
      minus := Θ.comp jm
      isEmbedding_plus := hΘ.comp hjp
      isEmbedding_minus := hΘ.comp hjm
      range_union_range := hu
      range_inter_range := hi
      eq_on_boundary := he'
      orientation_plus := hplus
      orientation_minus := hminus
      isIso_plus := hisop
      isIso_minus := hisom }
  refine ⟨M, fun x z hz => ?_⟩
  exact Group.mk_eq_mk_mul_of_readout (ψ := ψ) hk M.piPlus M.piMinus
    (M.bijective_piPlus_piMinus b.repr.symm (hS 2 le_rfl) (k + 1)).1.2 J l
    (χ.comp (FundamentalGroup.map jp S.basepoint))
    (χ.comp (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm))
    (fun x => by
      have h := hp x
      rw [FundamentalGroup.mapOfEq_rfl] at h
      exact h)
    hm hz

/-- If the boundary loop is the product of the commutators of a paired basis and all admissible
conjugators have exteriors, then all values fixing that product modulo the term `k + 2` are
realised by homology cylinders. -/
theorem exists_realisation_of_exteriors
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) (e : Fin g ⊕ Fin g ≃ X)
    (γ : Path S.basepoint S.basepoint) (hγ : ∀ t, γ t ∈ S.boundary)
    (hγw : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod)
    (jp jm : C(S.carrier, B)) (hjp : Topology.IsEmbedding jp) (hjm : Topology.IsEmbedding jm)
    (hcover : range jp ∪ range jm = univ) (hinter : range jp ∩ range jm = jp '' S.boundary)
    (he : ∀ x ∈ S.boundary, jp x = jm x)
    (I : FundamentalGroup B (jp S.basepoint) →* FreeGroup (Fin m))
    (J : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin m))
    (hIp : ∀ x, I (FundamentalGroup.map jp S.basepoint x) = J x)
    (hIm : ∀ x, I (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm x) = J x)
    (χ : FundamentalGroup B (jp S.basepoint) →* Multiplicative (Fin m → ℤ))
    (hsurj : ∀ d, ∃ c, I c ∈ _root_.commutator (FreeGroup (Fin m)) ∧ χ c = d)
    (hgen : ∀ c, ∃ u v, c⁻¹ * (FundamentalGroup.map jp S.basepoint u *
        FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm v) ∈
      _root_.commutator (FundamentalGroup B (jp S.basepoint)))
    (hk : 1 ≤ k)
    (hext : ∀ l : Fin m → (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries k,
      (List.ofFn fun a => FreeGroup.of a).prod⁻¹ *
          (List.ofFn fun a => (l a).1 * FreeGroup.of a * (l a).1⁻¹).prod ∈
        (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 2) →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PathConnectedSpace Y) (Θ : C(B, Y))
        (ψ : FundamentalGroup Y (Θ (jp S.basepoint)) →*
          FreeGroup (Fin m) ⧸ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1)),
        IsTopologicalManifold 3 Y ∧ CompactSpace Y ∧ Topology.IsEmbedding Θ ∧
        range Θ = manifoldBoundary 3 Y ∧
        (∀ n, 2 ≤ n → Subsingleton ((singularChainsOver ℤ Y).homology n)) ∧
        (∀ c, ψ (FundamentalGroup.map Θ (jp S.basepoint) c) =
          QuotientGroup.mk (I c * (FreeGroup.powProd (χ c).toAdd l).1)) ∧
        Function.Injective (Abelianization.map ψ))
    (z : X → (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k)
    (hz : (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod⁻¹ *
        (List.ofFn fun i => ⁅(z (e (.inl i))).1 * b (e (.inl i)),
          (z (e (.inr i))).1 * b (e (.inr i))⁆).prod ∈
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 2)) :
    ∃ M : HomologyCylinder S, ∀ x, (QuotientGroup.mk (M.piMinus (b x)) :
        _ ⧸ (⊤ : Subgroup
          (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (M.piPlus ((z x).1 * b x)) := by
  classical
  let _ : Fintype X := Fintype.ofEquiv _ e
  -- the difference of the exponents on the two halves
  let d : FundamentalGroup S.carrier S.basepoint →* Multiplicative (Fin m → ℤ) :=
    χ.comp (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm) /
      χ.comp (FundamentalGroup.map jp S.basepoint)
  let δ : X → Fin m → ℤ := fun x => (d (b x)).toAdd
  have hd : ∀ v, ∃ u : X → ℤ, ∑ x, u x • δ x = (d v).toAdd := by
    intro v
    have h : d = (AddMonoidHom.toMultiplicative
        (Finsupp.linearCombination ℤ δ).toAddMonoidHom).comp
          ((FreeGroup.exponentVector X).comp b.repr.toMonoidHom) :=
      b.ext_hom _ _ fun x => by
        refine Multiplicative.toAdd.injective ?_
        simp [δ, FreeGroup.exponentVector, AddMonoidHom.toMultiplicative]
    refine ⟨fun x => (FreeGroup.exponentVector X (b.repr v)).toAdd x, ?_⟩
    have h' := congrArg Multiplicative.toAdd (DFunLike.congr_fun h v)
    rw [h']
    simp [AddMonoidHom.toMultiplicative, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype]
  let D : (X → ℤ) →ₗ[ℤ] (Fin m → ℤ) := Fintype.linearCombination ℤ δ
  have hD : Function.Surjective D := by
    intro w
    obtain ⟨c, hcI, hcχ⟩ := hsurj (Multiplicative.ofAdd w)
    obtain ⟨u, v, huv⟩ := hgen c
    have hker : ∀ {A : Type} [CommGroup A]
        (f : FundamentalGroup B (jp S.basepoint) →* A), f c =
          f (FundamentalGroup.map jp S.basepoint u) *
            f (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm v) := fun {A} _ f => by
      have h := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker f huv)
      rwa [map_mul, map_inv, inv_mul_eq_one, map_mul] at h
    have huv' : u * v ∈ _root_.commutator (FundamentalGroup S.carrier S.basepoint) := by
      have h := hker (Abelianization.of.comp I)
      simp only [MonoidHom.comp_apply, hIp, hIm, ← map_mul] at h
      have h' : J (u * v) ∈ _root_.commutator (FreeGroup (Fin m)) :=
        (QuotientGroup.eq_one_iff _).1 (h.symm.trans ((QuotientGroup.eq_one_iff _).2 hcI))
      rw [_root_.commutator_def, ← Subgroup.map_top_of_surjective J.toMonoidHom J.surjective,
        ← Subgroup.map_commutator] at h'
      obtain ⟨w', hw', hw''⟩ := h'
      obtain rfl := J.injective hw''
      exact hw'
    have hpu : χ (FundamentalGroup.map jp S.basepoint u) *
        χ (FundamentalGroup.map jp S.basepoint v) = 1 := by
      rw [← map_mul, ← map_mul]
      exact MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker
        (χ.comp (FundamentalGroup.map jp S.basepoint)) huv')
    obtain ⟨r, hr⟩ := hd v
    refine ⟨r, (Fintype.linearCombination_apply ℤ δ r).trans (hr.trans ?_)⟩
    have hdv : d v = Multiplicative.ofAdd w := by
      rw [← hcχ, hker χ, eq_inv_of_mul_eq_one_left hpu]
      simp [d, div_eq_mul_inv, mul_comm]
    rw [hdv]
    rfl
  -- it is invertible
  have hcard : Fintype.card X = m :=
    (Fintype.card_congr (Equiv.ofFreeGroupEquiv (b.repr.symm.trans J))).trans (Fintype.card_fin m)
  let ι : (Fin m → ℤ) ≃ₗ[ℤ] (X → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ
    ((Fintype.equivFinOfCardEq hcard))
  have hDi : Function.Injective D := fun u v h =>
    OrzechProperty.injective_of_surjective_endomorphism (ι.toLinearMap.comp D)
      (ι.surjective.comp hD) (congrArg ι h)
  let E := LinearEquiv.ofBijective D ⟨hDi, hD⟩
  let δ' : Fin m → X → ℤ := fun a => E.symm (Pi.single a 1)
  have hδ : ∀ x x', ∑ a, δ x a * δ' a x' = if x = x' then 1 else 0 := by
    intro x x'
    have h : ∑ a, δ x a • δ' a = Pi.single x 1 := by
      have hx : E (Pi.single x 1) = δ x :=
        (Fintype.linearCombination_apply_single ℤ δ x 1).trans (one_smul ℤ _)
      rw [← E.symm_apply_apply (Pi.single x 1), hx]
      conv_rhs => rw [pi_eq_sum_univ' (δ x), map_sum]
      simp only [δ', map_smul]
    have h' := congrFun h x'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h'
    rw [h']
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  -- transfer to the free group on the basis
  let θ : FreeGroup (Fin m) ≃* FreeGroup X := J.symm.trans b.repr
  let pull : (Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) →
      Fin m → (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries k := fun l a =>
    ⟨θ.symm (l a).1, Subgroup.map_mem_lowerCentralSeries θ.symm.toMonoidHom le_top (l a).2⟩
  have hw : ∀ M : HomologyCylinder S,
      M.piMinus (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod =
        M.piPlus (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod := fun M =>
    hγw ▸ M.piMinus_eq_piPlus_of_subset_boundary γ hγ
  have hcyl : ∀ l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
      (List.ofFn fun a => θ (FreeGroup.of a)).prod⁻¹ *
          (List.ofFn fun a => (l a).1 * θ (FreeGroup.of a) * (l a).1⁻¹).prod ∈
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) →
      ∃ M : HomologyCylinder S, ∀ (x : X) (w : FundamentalGroup S.carrier S.basepoint),
        (b.repr w)⁻¹ * (FreeGroup.powProd (δ x) l).1 ∈
          (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1) →
        (QuotientGroup.mk (M.piMinus (b x)) :
            _ ⧸ (⊤ : Subgroup
              (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries (k + 1)) =
          QuotientGroup.mk (M.piPlus (w * b x)) := by
    intro l hl
    have hl' := Subgroup.map_mem_lowerCentralSeries θ.symm.toMonoidHom le_top hl
    simp only [map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hl'
    obtain ⟨Y, _, _, Θ, ψ, hY, hYc, hΘ, hΘY, hYn, hψ, hψi⟩ := hext (pull l) hl'
    obtain ⟨M, hM⟩ := exists_cylinder_of_exterior b jp jm hjp hjm hcover hinter he
      I J hIp hIm χ hk (pull l) Y hY hYc Θ hΘ hΘY hYn ψ hψ hψi
    refine ⟨M, fun x w hwx => hM (b x) w ?_⟩
    have h := Subgroup.map_mem_lowerCentralSeries θ.symm.toMonoidHom le_top hwx
    rw [map_mul, map_inv, FreeGroup.map_powProd θ.symm.toMonoidHom (δ x) l (pull l) fun a => rfl]
      at h
    have hJw : θ.symm (b.repr w) = J w := by simp [θ]
    have hδx : δ x = (χ (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm (b x))).toAdd -
        (χ (FundamentalGroup.map jp S.basepoint (b x))).toAdd := rfl
    rw [MulEquiv.coe_toMonoidHom, hJw] at h
    rw [← hδx]
    exact h
  have hy : Subgroup.closure (Set.range fun a => θ (FreeGroup.of a)) = ⊤ := by
    have h := congrArg (Subgroup.map θ.toMonoidHom) (FreeGroup.closure_range_of (Fin m))
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ θ.surjective,
      ← Set.range_comp] at h
    exact h
  let u : X → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k := fun x =>
    ⟨b.repr (z x).1, Subgroup.map_mem_lowerCentralSeries b.repr.toMonoidHom le_top (z x).2⟩
  have hrepr : ∀ w : X → FundamentalGroup S.carrier S.basepoint,
      (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod⁻¹ *
          (List.ofFn fun i => ⁅w (e (.inl i)) * b (e (.inl i)),
            w (e (.inr i)) * b (e (.inr i))⁆).prod ∈
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 2) →
      (List.ofFn fun i => ⁅FreeGroup.of (e (.inl i)), FreeGroup.of (e (.inr i))⁆).prod⁻¹ *
          (List.ofFn fun i => ⁅b.repr (w (e (.inl i))) * FreeGroup.of (e (.inl i)),
            b.repr (w (e (.inr i))) * FreeGroup.of (e (.inr i))⁆).prod ∈
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) := fun w h => by
    have h' := Subgroup.map_mem_lowerCentralSeries b.repr.toMonoidHom le_top h
    simp only [map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement, MulEquiv.coe_toMonoidHom, FreeGroupBasis.repr_apply_coe] at h'
    exact h'
  obtain ⟨l, hl, hlz⟩ := FreeGroup.exists_values_of_imp e hk (fun a => θ (FreeGroup.of a)) hy δ δ'
    hδ (fun l hl => by
      obtain ⟨M, hM⟩ := hcyl l hl
      let w : X → (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k :=
        fun x => ⟨b.repr.symm (FreeGroup.powProd (δ x) l).1,
          Subgroup.map_mem_lowerCentralSeries b.repr.symm.toMonoidHom le_top
            (FreeGroup.powProd (δ x) l).2⟩
      have h := hrepr (fun x => (w x).1) (M.prod_commutator_mem_of_values S.subsingleton_homology_two b e
        (hw M) w fun x => hM x (w x).1 (by simp [w]))
      simpa [w] using h)
    u (hrepr (fun x => (z x).1) hz)
  obtain ⟨M, hM⟩ := hcyl l hl
  exact ⟨M, fun x => hM x (z x).1 (hlz x)⟩

end HomologyCylinder

end
