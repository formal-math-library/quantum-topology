/-
The Johnson homomorphism of a homology cylinder determines the Massey products of its closure.
-/
import Canon.Lemmas.AlgebraicTopology.MasseyPullback
import Canon.Lemmas.HomologyCylinder.BoundaryCircle
import Canon.Lemmas.HomologyCylinder.CylinderChains
import Canon.Lemmas.HomologyCylinder.JohnsonHom
import Canon.Lemmas.HomologyCylinder.Stallings
import Canon.Lemmas.SingularCohomology.TwoCocycleExact

/-!
# Massey products on the closure of a homology cylinder

A defining system on the closure is pulled back to the cylinder and completed there.  The
difference of the two ends of the last cochain is a cocycle of the surface, whose cap product
with the fundamental chain gives, up to sign, the Poincaré dual of the Massey product.  On a loop
it is the corner value of the bottom system at a representative of the Johnson homomorphism,
which only depends on the values of the system on loops.

A free basis of the group of the surface and the homology and duality of the closure are
hypotheses.

## Main results

* `HomologyCylinder.masseySet_nonempty`: the products of length `k + 1` are defined.
* `HomologyCylinder.masseySet_eq_of_isJohnsonPair`: they depend only on `τ_k` and the classes.
-/

open CategoryTheory AlgebraicTopology TopManifold Set Opposite Simplicial
open AlgebraicTopology.Massey (IsSystem cupSum)
open scoped commutatorElement

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} {M N : HomologyCylinder S}

/-- The bottom embedding sends the base point to the common base point. -/
theorem plus_basepoint (M : HomologyCylinder S) : M.plus S.basepoint = M.minus S.basepoint :=
  M.eq_on_boundary _ S.basepoint_mem

/-- The value of `(i₋)_*` at the class of a loop. -/
theorem piMinus_fromPath (γ : Path S.basepoint S.basepoint) :
    M.piMinus (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((γ.map M.minus.continuous).cast M.plus_basepoint M.plus_basepoint)) := by
  rw [piMinus, FundamentalGroup.mapOfEq_apply]
  rfl

/-- If two loops have the same image modulo a term of the lower central series, a system complete
up to that length takes the same values on their images. -/
theorem plus_apply_eq_minus_apply {n : ℕ} {A : ℕ → ℕ → singularCochain M.carrier ℤ 1}
    (hA : IsSystem n n A) (γ δ : Path S.basepoint S.basepoint)
    (h : (QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ n))
        (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ n)
        (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))))
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    singularCochainMap ℤ ℤ 1 M.plus (A i j) (Hurewicz.pathSimplex γ) =
      singularCochainMap ℤ ℤ 1 M.minus (A i j) (Hurewicz.pathSimplex δ) := by
  rw [QuotientGroup.map_mk, QuotientGroup.map_mk, piMinus_fromPath,
    show M.piPlus (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map M.plus.continuous)) from rfl]
    at h
  have h' := Massey.apply_eq_of_quotient_eq hA _ _ h hij hj
  rw [Hurewicz.pathSimplex_map_cast M.minus M.plus_basepoint δ,
    show γ.map M.plus.continuous = (γ.map M.plus.continuous).cast rfl rfl from rfl,
    Hurewicz.pathSimplex_map_cast M.plus rfl γ] at h'
  exact h'

/-- In level `k` the difference of the ends vanishes on loops for systems of length at most
`k`. -/
theorem endDifference_apply_eq_zero {k n : ℕ} (hM : M.InJohnsonTerm (k + 1)) (hn : 0 < n)
    (hnk : n ≤ k) {A : ℕ → ℕ → singularCochain M.carrier ℤ 1} (hA : IsSystem n n A)
    (γ : Path S.basepoint S.basepoint) :
    M.endDifference (A 0 n) (Hurewicz.pathSimplex γ) = 0 := by
  have h := DFunLike.congr_fun (Group.map_lowerCentralQuotient_eq_of_le hnk hM)
    (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  rw [endDifference, Pi.sub_apply, plus_apply_eq_minus_apply hA γ γ h hn le_rfl, sub_self]

/-- For a system of length `k + 1` that is the same on the two ends away from the corner, the
difference of the ends on a loop is the corner value of the bottom at a loop that represents the
Johnson homomorphism. -/
theorem endDifference_apply_eq {k : ℕ} {A : ℕ → ℕ → singularCochain M.carrier ℤ 1}
    (hA : IsSystem (k + 1) (k + 1) A) (γ δ : Path S.basepoint S.basepoint)
    (hδ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) ∈
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k)
    (h : (QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ (k + 1)))
        (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ (k + 1))
        (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) :
    M.endDifference (A 0 (k + 1)) (Hurewicz.pathSimplex γ) =
      singularCochainMap ℤ ℤ 1 M.minus (A 0 (k + 1)) (Hurewicz.pathSimplex δ) := by
  have hB := hA.map M.minus
  have h1 := plus_apply_eq_minus_apply hA γ (γ.trans δ) h.symm k.succ_pos le_rfl
  have h2 := Massey.apply_trans hB γ δ k.succ_pos le_rfl
  rw [Finset.sum_eq_zero fun l hl => ?_, sub_zero] at h2
  · rw [endDifference, Pi.sub_apply, h1, h2]
    ring
  · rw [Finset.mem_Ioo] at hl
    rw [Massey.apply_eq_zero_of_mem_lowerCentralSeries hB δ hδ hl.2 le_rfl (by omega), mul_zero]

/-- A homomorphism to the integers kills the terms of the lower central series after the
first. -/
theorem apply_eq_zero_of_mem_lowerCentralSeries {G : Type*} [Group G] (χ : Additive G →+ ℤ)
    {k : ℕ} (hk : 1 ≤ k) {x : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries k) :
    χ (Additive.ofMul x) = 0 := by
  have h := Abelianization.commutator_subset_ker (MonoidHom.toAdditiveLeft.symm χ)
    (Subgroup.top_lowerCentralSeries_one (G := G) ▸
      Subgroup.lowerCentralSeries_antitone _ hk hx)
  exact h

/-- A homomorphism from the group of the surface to the integers is a functional on `H`. -/
theorem exists_linearMap_apply_homologyClass
    (χ : Additive (FundamentalGroup S.carrier S.basepoint) →+ ℤ) :
    ∃ u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ,
      ∀ x, u (S.homologyClass x) = χ (Additive.ofMul x) := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  let e := Hurewicz.hurewiczAddEquiv (X := S.carrier) (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) S.basepoint
  let f : Additive (Abelianization (FundamentalGroup S.carrier S.basepoint)) →+ ℤ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift (MonoidHom.toAdditiveLeft.symm χ))
  let v : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+ ℤ := f.comp e.symm.toAddMonoidHom
  refine ⟨{ v with map_smul' := fun n h => by simpa using map_intCast_smul v ℤ ℤ n h }, fun x => ?_⟩
  have hx : e.symm (S.homologyClass x) = Additive.ofMul (Abelianization.of x) :=
    (AddEquiv.symm_apply_eq _).2 (Hurewicz.hurewiczAddEquiv_apply _ _ x).symm
  change f (e.symm (S.homologyClass x)) = _
  rw [hx]
  exact rfl

/-- The pairing on the closure is evaluation of the pull-back to the surface on loops. -/
theorem kronecker_closurePlus (φ : singularCocyclesB ℤ M.Closure ℤ 1)
    (γ : Path S.basepoint S.basepoint) :
    singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (Submodule.Quotient.mk φ)
      (M.closurePlus
        (S.homologyClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      singularCochainMap ℤ ℤ 1 (M.toClosure.comp M.plus) (φ : singularCochain M.Closure ℤ 1)
        (Hurewicz.pathSimplex γ) := by
  rw [closurePlus, Surface.OneBoundary.homologyClass]
  refine (congrArg _ (Hurewicz.loopClass_map _ _ _ _)).trans ?_
  refine (Massey.kronecker_loopClass φ (γ.map (M.toClosure.comp M.plus).continuous)).trans ?_
  exact congrArg (φ : singularCochain M.Closure ℤ 1)
    (Hurewicz.pathSimplex_map_cast (M.toClosure.comp M.plus) rfl γ)

/-- The pull-backs of a cochain of the closure along the two ends of the cylinder. -/
theorem singularCochainMap_minus_toClosure {n : ℕ} (φ : singularCochain M.Closure ℤ n) :
    singularCochainMap ℤ ℤ n M.minus (singularCochainMap ℤ ℤ n M.toClosure φ) =
      singularCochainMap ℤ ℤ n (M.toClosure.comp M.plus) φ := by
  funext σ
  change φ _ = φ _
  rw [← toSSet_map_comp_apply, M.toClosure_comp_minus]

/-- A system of the closure solved away from the corner is completed on the cylinder. -/
theorem exists_completion {α : Type} (e : FreeGroup α ≃* FundamentalGroup S.carrier S.basepoint)
    {d : ℕ} {b : ℕ → ℕ → singularCochain M.Closure ℤ 1} (hb : IsSystem (d + 1) d b) :
    ∃ A : ℕ → ℕ → singularCochain M.carrier ℤ 1, IsSystem (d + 1) (d + 1) A ∧
      singularCoboundary ℤ M.carrier ℤ 1 (A 0 (d + 1)) =
        singularCochainMap ℤ ℤ 2 M.toClosure (cupSum b 0 (d + 1)) ∧
      ∀ i j, ¬(i = 0 ∧ j = d + 1) → A i j = singularCochainMap ℤ ℤ 1 M.toClosure (b i j) := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  have := M.pathConnectedSpace_carrier
  have h2 : Subsingleton ((singularChainsOver ℤ M.carrier).homology 2) :=
    M.subsingleton_homology_two S.subsingleton_homology_two
  have hproj : Module.Projective ℤ ((singularChainsOver ℤ S.carrier).homology 1) :=
    FundamentalGroup.projective_homology_one_of_abelianization S.basepoint e.toMonoidHom
      (MulEquiv.abelianizationCongr e).bijective
  have := M.isIso_plus 1
  have : Module.Projective ℤ ((singularChainsOver ℤ M.carrier).homology 1) :=
    @Module.Projective.of_equiv' _ _ _ _ _ _ _ _ hproj
      (asIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom M.plus))).toLinearEquiv
  have ha := hb.map M.toClosure
  obtain ⟨c, hc⟩ := exists_singularCoboundary_eq_of_homology_two ℤ M.carrier ℤ h2
    (Massey.singularCoboundary_cupSum_eq_zero ha)
  obtain ⟨A, hA, rfl, hAb⟩ := ha.exists_complete hc
  exact ⟨A, hA, hc.trans (Massey.singularCochainMap_cupSum _ _ _ _).symm, hAb⟩

/-- Two cocycles of the surface that vanish on the boundary circle and agree on loops give the
same class with the fundamental chain. -/
theorem cycleClass_capChain_eq_of_apply_loop_eq
    {μ : singularChain S.carrier 2}
    (hμ : singularChainBoundary S.carrier 2 μ ∈ singularChainsIn S.carrier S.boundary 1)
    {ξ ξ' : singularCochain S.carrier ℤ 1} (hξ : singularCoboundary ℤ S.carrier ℤ 1 ξ = 0)
    (hξ' : singularCoboundary ℤ S.carrier ℤ 1 ξ' = 0)
    (hξS : singularCochainMap ℤ ℤ 1 ((ContinuousMap.id S.carrier).restrict S.boundary) ξ = 0)
    (hξ'S : singularCochainMap ℤ ℤ 1 ((ContinuousMap.id S.carrier).restrict S.boundary) ξ' = 0)
    (hc : singularChainBoundary S.carrier 1 (capChain 1 1 2 ξ μ) = 0)
    (hc' : singularChainBoundary S.carrier 1 (capChain 1 1 2 ξ' μ) = 0)
    (h : ∀ γ : Path S.basepoint S.basepoint,
      ξ (Hurewicz.pathSimplex γ) = ξ' (Hurewicz.pathSimplex γ)) :
    cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 ξ μ)) =
      cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 ξ' μ)) := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  obtain ⟨a, ha⟩ := exists_singularChainBoundary_eq_capChain_of_apply_loop_eq_zero
    S.isPathConnected_boundary
    S.basepoint_mem (φ := ξ - ξ') (by rw [map_sub, hξ, hξ', sub_self])
    (by rw [map_sub, hξS, hξ'S, sub_self])
    (fun γ => by rw [Pi.sub_apply, h γ, sub_self]) hμ
  exact (cycleClass_symm_eq_iff _ _ hc hc').2 ⟨a, ha.trans (capChain_sub_left 1 1 2 ξ ξ' μ)⟩

/-- A chain that represents the fundamental class of the surface. -/
theorem exists_fundamentalChain (S : Surface.OneBoundary g) :
    ∃ μ : singularChain S.carrier 2,
      singularChainBoundary S.carrier 2 μ ∈ singularChainsIn S.carrier S.boundary 1 ∧
        relChainClass S.boundary 2 μ = S.fundamentalClass :=
  exists_relChainClass_eq S.boundary 1 S.fundamentalClass

/-- A class of degree two dual to zero vanishes: the last sum of a system of length at most `k`
on the closure of a cylinder of level `k` is exact. -/
theorem exists_primitive_cupSum {α : Type}
    (e : FreeGroup α ≃* FundamentalGroup S.carrier S.basepoint)
    (hcap : ∀ w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure), M.IsClosureClass w →
      (∀ m, ∃! y, IsCapProduct (p := 1) (q := 2) m w y) ∧
        ∀ y, ∃! m, IsCapProduct (p := 1) (q := 2) m w y)
    {k : ℕ} (hM : M.InJohnsonTerm (k + 1)) {d : ℕ} (hd : d + 1 ≤ k)
    {b : ℕ → ℕ → singularCochain M.Closure ℤ 1} (hb : IsSystem (d + 1) d b) :
    ∃ ψ, singularCoboundary ℤ M.Closure ℤ 1 ψ = cupSum b 0 (d + 1) := by
  let β : singularCocyclesB ℤ M.Closure ℤ 2 :=
    ⟨_, mem_singularCocycles_iff.2 (Massey.singularCoboundary_cupSum_eq_zero hb)⟩
  obtain ⟨A, hA, hAc, -⟩ := exists_completion e hb
  obtain ⟨μ, hμ, hμc⟩ := exists_fundamentalChain S
  obtain ⟨w, hw, -⟩ := M.existsUnique_isClosureClass
  obtain ⟨y, hy, -⟩ := (hcap w hw).1 (Submodule.Quotient.mk β)
  obtain ⟨y₀, hy₀, -⟩ := (hcap w hw).1 (Submodule.Quotient.mk 0)
  obtain ⟨hc, rfl⟩ := M.eq_neg_closurePlus_of_isCapProduct hμ hμc β hAc hw hy
  obtain ⟨hc₀, rfl⟩ := M.eq_neg_closurePlus_of_isCapProduct hμ hμc 0
    (c := 0) (by simp) hw hy₀
  rw [cycleClass_capChain_eq_of_apply_loop_eq hμ (M.singularCoboundary_endDifference hAc)
    (by simp [endDifference]) (M.endDifference_restrict_boundary _)
    (M.endDifference_restrict_boundary 0) hc hc₀ (fun γ => by
      rw [endDifference_apply_eq_zero hM d.succ_pos hd hA γ]
      simp [endDifference])] at hy
  have hm := ((hcap w hw).2 _).unique hy hy₀
  rw [Submodule.Quotient.mk_zero] at hm
  exact mem_singularCoboundaries_succ_iff.1 ((Submodule.Quotient.mk_eq_zero _ (x := β)).1 hm)

/-- A system on the surface is the pull-back of one on the closure, on loops, for `d ≤ k`
diagonals. -/
theorem exists_system_apply_loop_eq {α : Type}
    (e : FreeGroup α ≃* FundamentalGroup S.carrier S.basepoint)
    (hU : ∀ u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ,
      ∃ U : singularCohomologyB ℤ M.Closure ℤ 1,
        ∀ h, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 U (M.closurePlus h) = u h)
    (hcap : ∀ w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure), M.IsClosureClass w →
      (∀ m, ∃! y, IsCapProduct (p := 1) (q := 2) m w y) ∧
        ∀ y, ∃! m, IsCapProduct (p := 1) (q := 2) m w y)
    {k : ℕ} (hM : M.InJohnsonTerm (k + 1)) {B : ℕ → ℕ → singularCochain S.carrier ℤ 1}
    (hB : IsSystem (k + 1) k B) (d : ℕ) (hd : d ≤ k) :
    ∃ a : ℕ → ℕ → singularCochain M.Closure ℤ 1, IsSystem (k + 1) d a ∧
      ∀ (γ : Path S.basepoint S.basepoint) (i j : ℕ), i < j → j ≤ k + 1 → j ≤ i + d →
        singularCochainMap ℤ ℤ 1 (M.toClosure.comp M.plus) (a i j) (Hurewicz.pathSimplex γ) =
          B i j (Hurewicz.pathSimplex γ) := by
  induction d with
  | zero => exact ⟨fun _ _ => 0, fun i j _ _ _ => by omega, fun γ i j _ _ _ => by omega⟩
  | succ d ih =>
    obtain ⟨a, ha, hloop⟩ := ih (Nat.le_of_succ_le hd)
    obtain ⟨A, hA, hAa, hP⟩ := ha.exists_extend
      (P := fun i c => ∀ γ : Path S.basepoint S.basepoint,
        singularCochainMap ℤ ℤ 1 (M.toClosure.comp M.plus) c (Hurewicz.pathSimplex γ) =
          B i (i + (d + 1)) (Hurewicz.pathSimplex γ)) fun i hi => by
      have hb := ha.shift (m := d + 1) hi
      obtain ⟨ψ, hψ⟩ := exists_primitive_cupSum e hcap hM hd hb
      obtain ⟨B', hB', hB'c, hB'b⟩ := (hb.map (M.toClosure.comp M.plus)).exists_complete
        (c := singularCochainMap ℤ ℤ 1 (M.toClosure.comp M.plus) ψ) (by
          rw [← singularCochainMap_singularCoboundary, hψ, Massey.singularCochainMap_cupSum])
      obtain ⟨χ, hχ⟩ := Massey.exists_hom_sub_corner d.succ_pos
        ((hB.shift (m := d + 1) hi).mono le_rfl hd) hB' S.basepoint (fun γ p q hpq hq hne => by
          rw [hB'b p q hne]
          exact (hloop γ (i + p) (i + q) (by omega) (by omega) (by omega)).symm)
      obtain ⟨u, hu⟩ := exists_linearMap_apply_homologyClass χ
      obtain ⟨U, hUu⟩ := hU u
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ U
      refine ⟨ψ + φ, ?_, fun γ => ?_⟩
      · rw [map_add, mem_singularCocycles_iff.1 φ.2, add_zero, hψ, Massey.cupSum_shift, add_zero]
      · have h1 := hUu (S.homologyClass
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
        rw [kronecker_closurePlus, hu, hχ γ, hB'c] at h1
        rw [map_add, Pi.add_apply, h1, Nat.add_zero]
        ring
    refine ⟨A, hA, fun γ i j hij hj hji => ?_⟩
    rcases Nat.lt_or_ge (i + d) j with h | h
    · obtain rfl : j = i + (d + 1) := by omega
      exact hP i hj γ
    · rw [hAa i j h]
      exact hloop γ i j hij hj h

/-- The membership of a class given by a defining system of length `k + 1`. -/
theorem mem_masseySet {k : ℕ} (hk : 1 ≤ k)
    {u : Fin (k + 1) → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)}
    {a : ℕ → ℕ → singularCochain M.Closure ℤ 1} (ha : IsSystem (k + 1) k a)
    (hloop : ∀ (i : Fin (k + 1)) (γ : Path S.basepoint S.basepoint),
      singularCochainMap ℤ ℤ 1 (M.toClosure.comp M.plus) (a i (i + 1)) (Hurewicz.pathSimplex γ) =
        u i (S.homologyClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
    {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w)
    {x : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)}
    (hx : IsCapProduct (p := 1) (q := 2) (Submodule.Quotient.mk
      (⟨cupSum a 0 (k + 1), mem_singularCocycles_iff.2
        (Massey.singularCoboundary_cupSum_eq_zero ha)⟩ : singularCocyclesB ℤ M.Closure ℤ 2))
      w (M.closurePlus x)) :
    x ∈ M.masseySet u := by
  have hcoc : ∀ i : Fin (k + 1), a i (i + 1) ∈ singularCocyclesB ℤ M.Closure ℤ 1 := fun i => by
    rw [mem_singularCocycles_iff, ha i (i + 1) (Nat.lt_succ_self _) i.isLt (by omega),
      Massey.cupSum_self_succ]
  refine ⟨fun i => Submodule.Quotient.mk ⟨_, hcoc i⟩, _, w, fun i h => ?_,
    ⟨a, fun i => ⟨⟨_, hcoc i⟩, rfl, rfl⟩, fun i j hij hj hne => ha i j (by omega) hj (by omega),
      _, rfl, rfl⟩, hw, hx⟩
  obtain ⟨y, rfl⟩ := S.homologyClass_surjective h
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath y)
  obtain rfl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = y :=
    congrArg FundamentalGroup.fromPath hγ
  rw [kronecker_closurePlus]
  exact hloop i γ

/-- The Massey products of length `k + 1` of a cylinder in level `k` are defined. -/
theorem masseySet_nonempty {α : Type}
    (e : FreeGroup α ≃* FundamentalGroup S.carrier S.basepoint)
    (hU : ∀ u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ,
      ∃ U : singularCohomologyB ℤ M.Closure ℤ 1,
        ∀ h, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 U (M.closurePlus h) = u h)
    (hcap : ∀ w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure), M.IsClosureClass w →
      (∀ m, ∃! y, IsCapProduct (p := 1) (q := 2) m w y) ∧
        ∀ y, ∃! m, IsCapProduct (p := 1) (q := 2) m w y)
    {k : ℕ} (hk : 1 ≤ k) (hM : M.InJohnsonTerm (k + 1))
    (u : Fin (k + 1) → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)) :
    (M.masseySet u).Nonempty := by
  choose U hUu using fun i => hU (u i)
  choose φ hφ using fun i => Submodule.Quotient.mk_surjective _ (U i)
  let a₁ : ℕ → ℕ → singularCochain M.Closure ℤ 1 := fun i j =>
    if h : i < k + 1 ∧ j = i + 1 then (φ ⟨i, h.1⟩ : singularCochain M.Closure ℤ 1) else 0
  have ha₁ : ∀ d, 1 ≤ d → d ≤ k → ∃ a, IsSystem (k + 1) d a ∧
      ∀ i, a i (i + 1) = a₁ i (i + 1) := by
    intro d h1 hd
    induction d, h1 using Nat.le_induction with
    | base =>
      refine ⟨a₁, fun i j hij hj hji => ?_, fun _ => rfl⟩
      obtain rfl : j = i + 1 := by omega
      simp only [a₁, dif_pos (show i < k + 1 ∧ i + 1 = i + 1 from ⟨hj, rfl⟩)]
      rw [mem_singularCocycles_iff.1 (φ ⟨i, hj⟩).2, Massey.cupSum_self_succ]
    | succ d h1 ih =>
      obtain ⟨a, ha, hab⟩ := ih (Nat.le_of_succ_le hd)
      obtain ⟨A, hA, hAa, -⟩ := ha.exists_extend (P := fun _ _ => True) fun i hi => by
        obtain ⟨ψ, hψ⟩ := exists_primitive_cupSum e hcap hM hd (ha.shift (m := d + 1) hi)
        exact ⟨ψ, by rw [hψ, Massey.cupSum_shift, add_zero], trivial⟩
      exact ⟨A, hA, fun i => (hAa i (i + 1) (by omega)).trans (hab i)⟩
  obtain ⟨a, ha, hab⟩ := ha₁ k hk le_rfl
  obtain ⟨μ, hμ, hμc⟩ := exists_fundamentalChain S
  obtain ⟨w, hw, -⟩ := M.existsUnique_isClosureClass
  obtain ⟨A, -, hAc, -⟩ := exists_completion e ha
  obtain ⟨y, hy, -⟩ := (hcap w hw).1 (Submodule.Quotient.mk (⟨cupSum a 0 (k + 1),
    mem_singularCocycles_iff.2 (Massey.singularCoboundary_cupSum_eq_zero ha)⟩ :
      singularCocyclesB ℤ M.Closure ℤ 2))
  obtain ⟨-, rfl⟩ := M.eq_neg_closurePlus_of_isCapProduct hμ hμc _ hAc hw hy
  refine ⟨_, mem_masseySet hk ha (fun i γ => ?_) hw
    ((congrArg (IsCapProduct _ _) (map_neg M.closurePlus _)).mpr hy)⟩
  rw [hab, show a₁ i (i + 1) = φ i from dif_pos ⟨i.isLt, rfl⟩, ← kronecker_closurePlus, hφ i]
  exact hUu i _

/-- The Massey products of a cylinder are contained in those of another with the same Johnson
homomorphism. -/
theorem masseySet_subset_of_isJohnsonPair {α : Type}
    (e : FreeGroup α ≃* FundamentalGroup S.carrier S.basepoint)
    (hinj : Function.Injective M.closurePlus)
    (hU : ∀ u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ,
      ∃ U : singularCohomologyB ℤ N.Closure ℤ 1,
        ∀ h, singularCohomologyB.kronecker ℤ N.Closure ℤ 1 U (N.closurePlus h) = u h)
    (hcap : ∀ w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of N.Closure), N.IsClosureClass w →
      (∀ m, ∃! y, IsCapProduct (p := 1) (q := 2) m w y) ∧
        ∀ y, ∃! m, IsCapProduct (p := 1) (q := 2) m w y)
    {k : ℕ} (hk : 1 ≤ k) (hN : N.InJohnsonTerm (k + 1))
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (hτM : S.IsJohnsonPair M.piMinus M.piPlus k τ) (hτN : S.IsJohnsonPair N.piMinus N.piPlus k τ)
    (u : Fin (k + 1) → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)) :
    M.masseySet u ⊆ N.masseySet u := by
  rintro x ⟨U, m, w, hUu, ⟨a, hbase, heq, b, hb, rfl⟩, hw, hx⟩
  have ha : IsSystem (k + 1) k a := fun i j hij hj hji => by
    rcases Nat.lt_or_ge (i + 1) j with h | h
    · exact heq i j h hj (by omega)
    · obtain rfl : j = i + 1 := by omega
      obtain ⟨φ, hφ, -⟩ := hbase ⟨i, hj⟩
      rw [← show (φ : singularCochain M.Closure ℤ 1) = a i (i + 1) from hφ,
        mem_singularCocycles_iff.1 φ.2, Massey.cupSum_self_succ]
  obtain ⟨a', ha', hloop⟩ :=
    exists_system_apply_loop_eq e hU hcap hN (ha.map (M.toClosure.comp M.plus)) k le_rfl
  obtain ⟨μ, hμ, hμc⟩ := exists_fundamentalChain S
  obtain ⟨w', hw', -⟩ := N.existsUnique_isClosureClass
  obtain ⟨A, hA, hAc, hAa⟩ := exists_completion e ha
  obtain ⟨A', hA', hA'c, hA'a⟩ := exists_completion e ha'
  obtain ⟨y, hy, -⟩ := (hcap w' hw').1 (Submodule.Quotient.mk (⟨cupSum a' 0 (k + 1),
    mem_singularCocycles_iff.2 (Massey.singularCoboundary_cupSum_eq_zero ha')⟩ :
      singularCocyclesB ℤ N.Closure ℤ 2))
  obtain ⟨hc', rfl⟩ := N.eq_neg_closurePlus_of_isCapProduct hμ hμc _ hA'c hw' hy
  obtain ⟨hc, hcl⟩ := M.eq_neg_closurePlus_of_isCapProduct hμ hμc b
    (show _ = singularCochainMap ℤ ℤ 2 M.toClosure (b : singularCochain M.Closure ℤ 2) from
      hAc.trans (congrArg _ hb.symm)) hw hx
  replace hy := (congrArg (IsCapProduct _ _) (map_neg N.closurePlus _)).mpr hy
  replace hcl := hcl.trans (map_neg M.closurePlus _).symm
  rw [cycleClass_capChain_eq_of_apply_loop_eq hμ (M.singularCoboundary_endDifference hAc)
    (N.singularCoboundary_endDifference hA'c) (M.endDifference_restrict_boundary _)
    (N.endDifference_restrict_boundary _) hc hc' fun γ => ?_] at hcl
  · rw [← hinj hcl] at hy
    refine mem_masseySet hk ha' (fun i γ => ?_) hw' hy
    obtain ⟨φ, hφ, hφU⟩ := hbase i
    rw [hloop γ i (i + 1) (Nat.lt_succ_self _) i.isLt (by omega), ← hφ, ← kronecker_closurePlus,
      hφU]
    exact hUu i _
  · obtain ⟨v, hv, hvu⟩ :=
      (τ (S.homologyClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toMul.2
    obtain ⟨δ, hδ⟩ := Quotient.exists_rep (FundamentalGroup.toPath v)
    obtain rfl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = v :=
      congrArg FundamentalGroup.fromPath hδ
    have hM' := hτM (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    have hN' := hτN (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    rw [← hvu] at hM' hN'
    rw [endDifference_apply_eq hA γ δ hv hM', endDifference_apply_eq hA' γ δ hv hN']
    obtain ⟨χ, hχ⟩ := Massey.exists_hom_sub_corner k.succ_pos (hA.map M.minus) (hA'.map N.minus)
      S.basepoint (fun η i j hij hj hne => by
        rw [hAa i j hne, hA'a i j hne, singularCochainMap_minus_toClosure,
          singularCochainMap_minus_toClosure]
        exact (hloop η i j hij hj (by omega)).symm)
    exact sub_eq_zero.1 ((hχ δ).symm.trans (apply_eq_zero_of_mem_lowerCentralSeries χ hk hv))

/-- **The Johnson homomorphism determines the Massey products of the closure.** -/
theorem masseySet_eq_of_isJohnsonPair {α : Type}
    (e : FreeGroup α ≃* FundamentalGroup S.carrier S.basepoint)
    (hH : ∀ P : HomologyCylinder S, P.InJohnsonTerm 2 →
      Function.Bijective P.closurePlus ∧
      (∀ u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ,
        ∃! U : singularCohomologyB ℤ P.Closure ℤ 1,
        ∀ h, singularCohomologyB.kronecker ℤ P.Closure ℤ 1 U (P.closurePlus h) = u h) ∧
      ∀ w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of P.Closure), P.IsClosureClass w →
        (∀ m, ∃! y, IsCapProduct (p := 1) (q := 2) m w y) ∧
        ∀ y, ∃! m, IsCapProduct (p := 1) (q := 2) m w y)
    {k : ℕ} (hk : 1 ≤ k) (hM : M.InJohnsonTerm (k + 1)) (hN : N.InJohnsonTerm (k + 1))
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (hτM : S.IsJohnsonPair M.piMinus M.piPlus k τ) (hτN : S.IsJohnsonPair N.piMinus N.piPlus k τ)
    (u : Fin (k + 1) → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)) :
    M.masseySet u = N.masseySet u := by
  obtain ⟨bM, uM, cM⟩ := hH M (Group.map_lowerCentralQuotient_eq_of_le hk hM)
  obtain ⟨bN, uN, cN⟩ := hH N (Group.map_lowerCentralQuotient_eq_of_le hk hN)
  exact Subset.antisymm
    (masseySet_subset_of_isJohnsonPair e bM.1 (fun v => (uN v).exists) cN hk hN hτM hτN u)
    (masseySet_subset_of_isJohnsonPair e bN.1 (fun v => (uM v).exists) cM hk hM hτN hτM u)

end HomologyCylinder
