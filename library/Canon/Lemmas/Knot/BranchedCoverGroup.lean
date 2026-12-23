/-
The fundamental group and the first homology of the double branched covering of a knot.
-/
import Canon.Lemmas.BranchedCover.TubeLift
import Canon.Lemmas.FundamentalGroup.SolidTorusFilling
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Alexander.FiniteCyclicCover
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The group of the double branched covering of a knot

Let `p : M → S³` be a double covering branched along a knot `K`.  Over the complement of the
knot `p` is a connected covering with two sheets, so its group is the subgroup of index two of
the knot group, the kernel of the one non-trivial homomorphism to `ℤ/2`.  The preimage of a tube
around the knot is a tube around the preimage of the knot
(`BranchedCover.exists_tube_lift`), whose meridian covers the square of a meridian of the knot;
filling it (`FundamentalGroup.IsTubeMap.surjective_and_exists_monoidHom`) kills exactly the
normal closure of that meridian.

## Main results

* `Knot.Link.exists_ker_map_eq_normalClosure`: the fundamental group of `M` is the group of the
  unbranched covering modulo the normal closure of a class `m` which covers the square of the
  meridian of a given tube.
* `Knot.Link.exists_zpowers_eq_top_and_ker_map_eq_normalClosure`: the same without tubes, with
  the data that determine the unbranched covering.
* `Abelianization.exists_addEquiv_quotient_comap_zpowers_two`: the group theory that turns this
  into a computation of the abelianisation from any surjection of the knot group onto `ℤ`.
* `Knot.Link.exists_addEquiv_homology_isDoubleBranchedCover`: the first homology of `M` is the
  abelianisation of `φ⁻¹(2ℤ)` modulo the class of `t²`, for every surjection `φ` of the knot
  group onto `ℤ` and some class `t` with `φ t = 1`.
-/

open scoped Manifold
open Set unitInterval Metric

universe u

namespace FundamentalGroup

variable {M : Type*} [TopologicalSpace M]

/-- Filling a solid torus, for a closed set `C` that is the core of a tube map `ν` and has
path-connected complement: the inclusion of the complement of `C` induces a surjection of
fundamental groups, and a homomorphism from the fundamental group of the complement that is
trivial on a meridian extends to the fundamental group of the space. -/
theorem IsTubeMap.surjective_and_exists_monoidHom {ν : ℝ × ℂ → M} (h : IsTubeMap ν) {C : Set M}
    (hC : (Set.range fun s : ℝ => ν (s, 0)) = C) (hcl : IsClosed C)
    (hpc : IsPathConnected Cᶜ) :
    (∀ b : ↥Cᶜ, Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Cᶜ, M)) b)) ∧
    ∀ (b : ↥Cᶜ) (μ : Path b b),
      (∀ s : I, (μ s : M) = ν (0, Complex.exp (2 * Real.pi * s * Complex.I))) →
      ∀ {G : Type*} [Group G] (φ : FundamentalGroup ↥Cᶜ b →* G),
        φ (fromPath (Path.Homotopic.Quotient.mk μ)) = 1 →
        ∃ ψ : FundamentalGroup M (b : M) →* G,
          ψ.comp (FundamentalGroup.map
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Cᶜ, M)) b) = φ := by
  subst hC
  exact ⟨fun b => map_subtypeVal_surjective_of_tube h.continuous h.isOpenMap h.periodic
      h.injective hcl hpc b,
    fun b μ hμ G _ φ hφ => exists_monoidHom_comp_map_eq_of_tube h.continuous h.isOpenMap
      h.periodic h.injective hcl hpc μ hμ φ hφ⟩

end FundamentalGroup

namespace Abelianization

/-- **The abelianisation of a quotient by one relator.**  Let `j` be a homomorphism from a group
`Γ` onto a group `H` whose kernel is the normal closure of an element `m`.  Then the
abelianisation of `H` is the abelianisation of `Γ` modulo the class of `m`. -/
theorem nonempty_addEquiv_quotient_zmultiples_of_ker_eq_normalClosure {Γ H : Type*} [Group Γ]
    [Group H] (j : Γ →* H) (hj : Function.Surjective j) {m : Γ}
    (hker : j.ker = Subgroup.normalClosure {m}) :
    Nonempty (Additive (Abelianization H) ≃+
      Additive (Abelianization Γ) ⧸
        AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of m))) := by
  have hF : Function.Surjective (Abelianization.map j) := by
    intro y
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g, rfl⟩ := hj c
    exact ⟨Abelianization.of g, Abelianization.map_of j g⟩
  have hm : j m = 1 := by
    have h1 : m ∈ j.ker := by
      rw [hker]
      exact Subgroup.subset_normalClosure (Set.mem_singleton m)
    exact MonoidHom.mem_ker.1 h1
  have hkerF : (Abelianization.map j).ker = Subgroup.zpowers (Abelianization.of m) := by
    apply le_antisymm
    · intro y hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have h1 : j g ∈ commutator H := by
        rw [← Abelianization.ker_of H, MonoidHom.mem_ker]
        exact (Abelianization.map_of j g).symm.trans (MonoidHom.mem_ker.1 hy)
      have h2 : commutator H = (commutator Γ).map j := by
        rw [commutator_def, commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
          MonoidHom.range_eq_top.2 hj]
      rw [h2] at h1
      obtain ⟨c, hc, hcg⟩ := h1
      have h3 : g * c⁻¹ ∈ Subgroup.normalClosure {m} := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hcg, mul_inv_cancel]
      have h4 : Subgroup.normalClosure {m} ≤
          (Subgroup.zpowers (Abelianization.of m)).comap Abelianization.of :=
        Subgroup.normalClosure_le_normal
          (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers (Abelianization.of m)))
      have h5 : Abelianization.of (g * c⁻¹) ∈ Subgroup.zpowers (Abelianization.of m) := h4 h3
      have h6 : Abelianization.of c = 1 := by
        rw [← MonoidHom.mem_ker, Abelianization.ker_of]
        exact hc
      rwa [map_mul, map_inv, h6, inv_one, mul_one] at h5
    · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, Abelianization.map_of, hm, map_one]
  have hf : Function.Surjective (MonoidHom.toAdditive (Abelianization.map j)) := hF
  have hkerf : (MonoidHom.toAdditive (Abelianization.map j)).ker =
      AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of m)) := by
    ext y
    have h1 : y ∈ (MonoidHom.toAdditive (Abelianization.map j)).ker ↔
        Additive.toMul y ∈ (Abelianization.map j).ker := Iff.rfl
    rw [h1, hkerF, Subgroup.mem_zpowers_iff, AddSubgroup.mem_zmultiples_iff]
    exact Iff.rfl
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective _ hf).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hkerf)⟩

/-- **The abelianisation of a quotient of a subgroup of index two.**  Let `G` be a group whose
abelianisation is generated by the class of `g₀`, with only one non-trivial homomorphism `χ` to
the group with two elements, and let `ι` be an injective homomorphism from a group `Γ` onto the
kernel of `χ` that sends `m` to `g₀ ^ 2`.  If `j` is a homomorphism from `Γ` onto a group `H`
whose kernel is the normal closure of `m`, then for every homomorphism `φ` from `G` onto the
integers there is an element `t` with `φ t = 1` such that the abelianisation of `H` is the
abelianisation of `φ⁻¹(2 ℤ)` modulo the class of `t ^ 2`. -/
theorem exists_addEquiv_quotient_comap_zpowers_two {G Γ H A : Type*} [Group G] [Group Γ]
    [Group H] [AddCommGroup A] {g₀ : G} (hg₀ : Subgroup.zpowers (Abelianization.of g₀) = ⊤)
    {χ : G →* Multiplicative (ZMod 2)}
    (huniq : ∀ χ' : G →* Multiplicative (ZMod 2), χ' ≠ 1 → χ' = χ)
    (ι : Γ →* G) (hι : Function.Injective ι) (hrange : ι.range = χ.ker) {m : Γ}
    (hm : ι m = g₀ * g₀) (j : Γ →* H) (hj : Function.Surjective j)
    (hker : j.ker = Subgroup.normalClosure {m}) (e : Additive (Abelianization H) ≃+ A)
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    ∃ (t : G) (ht : φ t = Multiplicative.ofAdd 1),
      Nonempty (A ≃+
        Additive (Abelianization
            ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) ⧸
          AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
            (⟨t ^ 2, Alexander.pow_mem_comap_zpowers φ ht 2⟩ :
              ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ))))) := by
  -- `φ` sends the generator `g₀` of the abelianisation to `1` or `-1`
  obtain ⟨c, hc⟩ := hφ (Multiplicative.ofAdd 1)
  have hcmem : Abelianization.of c ∈ Subgroup.zpowers (Abelianization.of g₀) := by
    rw [hg₀]
    trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hcmem
  have h1 := congrArg (fun y => Multiplicative.toAdd (Abelianization.lift φ y)) hk
  simp only [map_zpow, Abelianization.lift_apply_of, toAdd_zpow, smul_eq_mul, hc,
    toAdd_ofAdd] at h1
  have hunit : Multiplicative.toAdd (φ g₀) = 1 ∨ Multiplicative.toAdd (φ g₀) = -1 :=
    Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h1))
  -- the kernel of `χ` is the preimage of the even integers
  set χ' : G →* Multiplicative (ZMod 2) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp φ with hχ'def
  have hχ'apply : ∀ g, χ' g = Multiplicative.ofAdd ((Multiplicative.toAdd (φ g) : ℤ) : ZMod 2) :=
    fun g => rfl
  have hχ' : χ' ≠ 1 := by
    intro h
    have h2 := congrArg (fun f => f c) h
    simp only [hχ'apply, hc, toAdd_ofAdd, MonoidHom.one_apply] at h2
    have h3 : ((1 : ℤ) : ZMod 2) = 0 := h2
    rw [Int.cast_one] at h3
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) h3
  have hN : χ.ker = (Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ := by
    rw [← huniq χ' hχ']
    ext g
    rw [MonoidHom.mem_ker, hχ'apply, Subgroup.mem_comap, Subgroup.mem_zpowers_iff]
    have h2 : Multiplicative.ofAdd ((Multiplicative.toAdd (φ g) : ℤ) : ZMod 2) = 1 ↔
        ((Multiplicative.toAdd (φ g) : ℤ) : ZMod 2) = 0 := Iff.rfl
    rw [h2, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← ofAdd_zsmul, smul_eq_mul, mul_comm]
      exact (congrArg Multiplicative.ofAdd hk.symm)
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← hk, ← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul, mul_comm]
  have hrN := hrange.trans hN
  let e₁ : Γ ≃* ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ) :=
    (MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr hrN)
  have he₁ : ∀ g, ((e₁ g : ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) :
      G) = ι g := fun g => rfl
  -- the abelianisation of the quotient
  obtain ⟨E⟩ := nonempty_addEquiv_quotient_zmultiples_of_ker_eq_normalClosure j hj hker
  let E₂ := QuotientAddGroup.congr
    (AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of m)))
    (AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of (e₁ m))))
    (MulEquiv.toAdditive e₁.abelianizationCongr)
    (by
      rw [AddMonoidHom.map_zmultiples]
      rfl)
  have hm2 : ((e₁ m : ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) :
      G) = g₀ ^ 2 := by
    rw [he₁, hm, sq]
  rcases hunit with h1 | h1
  · have ht : φ g₀ = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
    refine ⟨g₀, ht, ⟨e.symm.trans (E.trans (E₂.trans
      (QuotientAddGroup.quotientAddEquivOfEq ?_)))⟩⟩
    congr 3
    exact Subtype.ext hm2
  · have ht : φ g₀⁻¹ = Multiplicative.ofAdd 1 := by
      rw [map_inv]
      apply Multiplicative.toAdd.injective
      rw [toAdd_inv, h1]
      rfl
    refine ⟨g₀⁻¹, ht, ⟨e.symm.trans (E.trans (E₂.trans
      (QuotientAddGroup.quotientAddEquivOfEq ?_)))⟩⟩
    have h2 : (⟨g₀⁻¹ ^ 2, Alexander.pow_mem_comap_zpowers φ ht 2⟩ :
        ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) = (e₁ m)⁻¹ := by
      apply Subtype.ext
      exact (inv_pow g₀ 2).trans (by rw [Subgroup.coe_inv, hm2])
    rw [h2, map_inv, ofMul_inv, AddSubgroup.zmultiples_neg]


end Abelianization

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- The covering space of a double branched covering is path-connected, when the complement of
the branch set is path-connected and the branch set is not empty. -/
theorem pathConnectedSpace_of_isDoubleBranchedCover (h : Manifold3.IsDoubleBranchedCover p B)
    (hB : B.Nonempty) [PathConnectedSpace ↥Bᶜ] : PathConnectedSpace M := by
  have hM := pathConnectedSpace_preimage_compl h hB
  obtain ⟨a₀⟩ := hM.nonempty
  -- every point off the preimage of the branch set is joined to `a₀`
  have key1 : ∀ y : M, p y ∉ B → Joined (a₀ : M) y := fun y hy =>
    ⟨(PathConnectedSpace.somePath a₀ (⟨y, hy⟩ : ↥(p ⁻¹' Bᶜ))).map continuous_subtype_val⟩
  refine ⟨⟨(a₀ : M)⟩, ?_⟩
  have key : ∀ y : M, Joined (a₀ : M) y := by
    intro y
    by_cases hy : p y ∈ B
    · -- a point over the branch set is joined to a nearby point off it, inside a chart
      obtain ⟨e, e', hbs, hs, ht, hcomm, hBe⟩ := exists_charts_sq h hy
      have hys : y ∈ e.source := by
        rw [hs]
        exact hbs
      have h0 : (e y).1 = 0 := by
        have h1 := hcomm y hys
        have h2 : (e' (p y)).1 = 0 := (hBe (p y) hbs).1 hy
        rw [h1] at h2
        exact pow_eq_zero_iff two_ne_zero |>.1 h2
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hys))
      set x₁ : ℂ × ℝ := (((r / 2 : ℝ) : ℂ), (e y).2) with hx₁
      have hx₁b : x₁ ∈ Metric.ball (e y) r := by
        rw [Metric.mem_ball, Prod.dist_eq, hx₁, dist_self, h0, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), max_lt_iff]
        exact ⟨by linarith, hr⟩
      have hpc : IsPathConnected (e.symm '' Metric.ball (e y) r) :=
        (convex_ball (e y) r).isPathConnected ⟨e y, Metric.mem_ball_self hr⟩ |>.image'
          (e.continuousOn_symm.mono hball)
      have hj : Joined y (e.symm x₁) := by
        have h1 : y ∈ e.symm '' Metric.ball (e y) r :=
          ⟨e y, Metric.mem_ball_self hr, e.left_inv hys⟩
        exact (hpc.joinedIn y h1 (e.symm x₁) ⟨x₁, hx₁b, rfl⟩).joined
      have hx₁s : e.symm x₁ ∈ e.source := e.map_target (hball hx₁b)
      have hoff : p (e.symm x₁) ∉ B := by
        have hps : p (e.symm x₁) ∈ e'.source := by
          rw [hs] at hx₁s
          exact hx₁s
        rw [hBe _ hps, hcomm _ hx₁s, e.right_inv (hball hx₁b)]
        show ((r / 2 : ℝ) : ℂ) ^ 2 ≠ 0
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (by positivity))
      exact (key1 _ hoff).trans hj.symm
    · exact key1 y hy
  intro y y'
  exact (key y).symm.trans (key y')

end BranchedCover

namespace Knot.Link

/-- **The group of the double branched covering of a knot.**  Let `p : M → S³` be a double
covering branched along the knot `K`, and let `T` be a tube of `K`.  There are a point `a` of `M`
off the preimage of the knot, a loop `μ` of the complement of the knot at `p a` which runs once
around the meridian circle of radius one of the tube, and a loop class `m` of the preimage of
the complement at `a` which covers `μ` run twice, such that the inclusion of the preimage of the
complement into `M` is surjective on fundamental groups with kernel the normal closure
of `m`. -/
theorem exists_ker_map_eq_normalClosure
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    {M : Type*} [TopologicalSpace M] {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    ∃ (a : ↥(p ⁻¹' K.carrierᶜ))
      (μ : Path (K.carrierᶜ.restrictPreimage p a) (K.carrierᶜ.restrictPreimage p a))
      (m : FundamentalGroup ↥(p ⁻¹' K.carrierᶜ) a),
      (∀ s : I, ((μ s : ↥K.carrierᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))) ∧
      FundamentalGroup.map ⟨K.carrierᶜ.restrictPreimage p,
          (BranchedCover.isCoveringMap_restrictPreimage hp).continuous⟩ a m =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ) ∧
      Function.Surjective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' K.carrierᶜ), M)) a) ∧
      (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' K.carrierᶜ), M)) a).ker =
        Subgroup.normalClosure {m} := by
  have hcar : K.carrier = Set.range (K 0) := by
    have h := Knot.Tube.coe_complement_eq_compl_range K
    exact compl_injective h
  -- the tube of the knot is a tube map, and it meets the knot in its core
  have hB : ∀ s w, T 0 (s, w) ∈ K.carrier ↔ w = 0 := by
    intro s w
    constructor
    · intro hmem
      by_contra hw
      rw [hcar] at hmem
      exact T.apply_mem_compl_range 0 s hw hmem
    · rintro rfl
      rw [hcar, T.core]
      exact mem_range_self s
  obtain ⟨ν, ε, -, hνc, hνo, hνper, hνinj, hpν, hrange⟩ :=
    BranchedCover.exists_tube_lift hp (T.continuous 0) (T.isOpenMap 0) (T.periodic 0)
      (fun s s' w w' h => (T.injective h).2) hB
  have hν : FundamentalGroup.IsTubeMap ν := ⟨hνc, hνo, hνper, hνinj⟩
  have hpc0 : Continuous p := BranchedCover.continuous_of_isDoubleBranchedCover hp
  -- the core of the lifted tube is the preimage of the knot
  have hcore : (Set.range fun s : ℝ => ν (s, 0)) = p ⁻¹' K.carrier := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      rw [mem_preimage, hpν]
      exact (hB _ _).2 (by simp)
    · intro hy
      have hy' : p y ∈ Set.range (T 0) := by
        rw [mem_preimage, hcar] at hy
        obtain ⟨t, ht⟩ := hy
        exact ⟨(t, 0), (T.core 0 t).trans ht⟩
      have hy2 : y ∈ Set.range ν := by
        rw [hrange]
        exact hy'
      obtain ⟨⟨s, w⟩, rfl⟩ := hy2
      rw [mem_preimage, hpν] at hy
      have h0 := (hB _ _).1 hy
      have hw : w = 0 := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 (Complex.exp_ne_zero _)
        · exact pow_eq_zero_iff two_ne_zero |>.1 h1
      exact ⟨s, by rw [hw]⟩
  have hcl : IsClosed (p ⁻¹' K.carrier) := K.isClosed_carrier.preimage hpc0
  have hpcK : PathConnectedSpace ↥(K.carrierᶜ) := pathConnectedSpace_complement_knot K
  have hne : K.carrier.Nonempty := ⟨K 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  have hpcM : PathConnectedSpace ↥(p ⁻¹' K.carrierᶜ) :=
    BranchedCover.pathConnectedSpace_preimage_compl hp hne
  have hpc : IsPathConnected (p ⁻¹' K.carrier)ᶜ := isPathConnected_iff_pathConnectedSpace.2 hpcM
  obtain ⟨hsurj, hext⟩ := hν.surjective_and_exists_monoidHom hcore hcl hpc
  -- the base point and the two meridians
  have hp1 : ∀ w : ℂ, p (ν (0, w)) = T 0 (0, w ^ 2) := by
    intro w
    rw [hpν]
    simp
  have hmem : ∀ w : ℂ, w ≠ 0 → ν (0, w) ∈ p ⁻¹' K.carrierᶜ := by
    intro w hw
    rw [mem_preimage, hp1]
    exact fun h => pow_ne_zero 2 hw ((hB _ _).1 h)
  have hmemT : ∀ w : ℂ, w ≠ 0 → T 0 (0, w) ∈ K.carrierᶜ := fun w hw h => hw ((hB _ _).1 h)
  let a : ↥(p ⁻¹' K.carrierᶜ) := ⟨ν (0, 1), hmem 1 one_ne_zero⟩
  have ha : (K.carrierᶜ.restrictPreimage p a : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, 1) := by
    show p (ν (0, 1)) = _
    rw [hp1, one_pow]
  let μ : Path (K.carrierᶜ.restrictPreimage p a) (K.carrierᶜ.restrictPreimage p a) :=
    { toFun := fun s => ⟨T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        hmemT _ (Complex.exp_ne_zero _)⟩
      continuous_toFun := Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        rw [ha]
        simp
      target' := by
        apply Subtype.ext
        rw [ha]
        simp }
  let m' : Path a a :=
    { toFun := fun s => ⟨ν (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        hmem _ (Complex.exp_ne_zero _)⟩
      continuous_toFun := Continuous.subtype_mk (hνc.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [a]
      target' := by
        apply Subtype.ext
        simp [a] }
  refine ⟨a, μ, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m'), fun s => rfl, ?_,
    hsurj a, ?_⟩
  · -- the lifted meridian covers the meridian twice
    have hmap : m'.map (BranchedCover.isCoveringMap_restrictPreimage hp).continuous =
        μ.trans μ := by
      apply Path.ext
      funext s
      apply Subtype.ext
      rw [Path.trans_apply]
      show p (ν (0, Complex.exp (2 * Real.pi * s * Complex.I))) = _
      rw [hp1]
      split_ifs with hs
      · show _ = T 0 (0, Complex.exp (2 * Real.pi * ((2 * (s : ℝ) : ℝ) : ℂ) * Complex.I))
        congr 2
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      · show _ = T 0 (0, Complex.exp (2 * Real.pi * ((2 * (s : ℝ) - 1 : ℝ) : ℂ) * Complex.I))
        congr 2
        have h1 : 2 * (Real.pi : ℂ) * ((2 * (s : ℝ) - 1 : ℝ) : ℂ) * Complex.I =
            (2 : ℕ) * (2 * Real.pi * (s : ℂ) * Complex.I) - 2 * Real.pi * Complex.I := by
          push_cast
          ring
        rw [h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_nat_mul]
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (m'.map (BranchedCover.isCoveringMap_restrictPreimage hp).continuous)) = _
    rw [hmap]
    rfl
  · -- the kernel is the normal closure of the lifted meridian
    apply le_antisymm
    · intro g hg
      obtain ⟨ψ, hψ⟩ := hext a m' (fun s => rfl)
        (QuotientGroup.mk' (Subgroup.normalClosure
          {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m')}))
        ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (mem_singleton _)))
      have h1 : QuotientGroup.mk' (Subgroup.normalClosure
          {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m')}) g =
          ψ (FundamentalGroup.map
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' K.carrierᶜ), M)) a g) :=
        (congrArg (fun f => f g) hψ).symm
      rw [MonoidHom.mem_ker.1 hg, map_one] at h1
      exact (QuotientGroup.eq_one_iff g).1 h1
    · refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      -- the lifted meridian bounds a disc of the lifted tube
      let G : C(I × I, M) :=
        ⟨fun x => ν (0, (1 - ((x.2 : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * ((x.1 : ℝ) : ℂ) * Complex.I) + ((x.2 : ℝ) : ℂ)),
          hνc.comp (by fun_prop)⟩
      have hhom : (m'.map continuous_subtype_val).Homotopic (Path.refl (a : M)) := by
        refine Path.Homotopic.of_square_const G (fun t => ?_) (fun t => ?_) (fun r => ?_)
          (fun r => ?_)
        · show ν (0, (1 - (((0 : I) : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I) + (((0 : I) : ℝ) : ℂ)) = _
          rw [Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, add_zero]
          rfl
        · show ν (0, (1 - (((1 : I) : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I) + (((1 : I) : ℝ) : ℂ)) = _
          rw [Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, zero_add]
          rfl
        · show ν (0, (1 - ((r : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * (((0 : I) : ℝ) : ℂ) * Complex.I) + ((r : ℝ) : ℂ)) = _
          rw [Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
            sub_add_cancel]
        · show ν (0, (1 - ((r : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * (((1 : I) : ℝ) : ℂ) * Complex.I) + ((r : ℝ) : ℂ)) = _
          rw [Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, mul_one,
            sub_add_cancel]
      have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (m'.map continuous_subtype_val)) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (a : M))) :=
        congrArg FundamentalGroup.fromPath (Quotient.sound hhom)
      exact e

/-- The group of the double branched covering of a knot, without tubes: there are a point `a` of
the covering space off the preimage of the knot, a loop class `g₀` of the complement of the knot
at its image whose class generates the abelianised group, a loop class `m` of the covering of the
complement that covers `g₀ ^ 2`, and a non-trivial homomorphism `χ` to the group with two
elements whose kernel is the image of the group of the covering of the complement; the
fundamental group of the covering space is the group of the covering of the complement modulo
the normal closure of `m`. -/
theorem exists_zpowers_eq_top_and_ker_map_eq_normalClosure
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {M : Type*} [TopologicalSpace M] {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    ∃ (a : ↥(p ⁻¹' K.carrierᶜ))
      (g₀ : FundamentalGroup ↥K.carrierᶜ (K.carrierᶜ.restrictPreimage p a))
      (m : FundamentalGroup ↥(p ⁻¹' K.carrierᶜ) a)
      (χ : FundamentalGroup ↥K.carrierᶜ (K.carrierᶜ.restrictPreimage p a) →*
        Multiplicative (ZMod 2)),
      Subgroup.zpowers (Abelianization.of g₀) = ⊤ ∧ χ ≠ 1 ∧
      Function.Injective (FundamentalGroup.map ⟨K.carrierᶜ.restrictPreimage p,
        (BranchedCover.isCoveringMap_restrictPreimage hp).continuous⟩ a) ∧
      (FundamentalGroup.map ⟨K.carrierᶜ.restrictPreimage p,
        (BranchedCover.isCoveringMap_restrictPreimage hp).continuous⟩ a).range = χ.ker ∧
      FundamentalGroup.map ⟨K.carrierᶜ.restrictPreimage p,
          (BranchedCover.isCoveringMap_restrictPreimage hp).continuous⟩ a m = g₀ * g₀ ∧
      Function.Surjective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' K.carrierᶜ), M)) a) ∧
      (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' K.carrierᶜ), M)) a).ker =
        Subgroup.normalClosure {m} := by
  obtain ⟨T⟩ := Tube.nonempty_sphere K
  obtain ⟨a, μ, m, hμ, hm, hsurj, hker⟩ := exists_ker_map_eq_normalClosure K T hp
  have hq := BranchedCover.isCoveringMap_restrictPreimage hp
  have hpcK : PathConnectedSpace ↥(K.carrierᶜ) := pathConnectedSpace_complement_knot K
  have hne : K.carrier.Nonempty := ⟨K 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  have hpcM' : PathConnectedSpace ↥(p ⁻¹' K.carrierᶜ) :=
    BranchedCover.pathConnectedSpace_preimage_compl hp hne
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hgen := Knot.Tube.zpowers_abelianization_meridian_complement T
    (y := K.carrierᶜ.restrictPreimage p a) μ hμ
  obtain ⟨χ, hχ1, hχ⟩ := hq.exists_monoidHom_zmod_two
    (BranchedCover.natCard_fiber_restrictPreimage hp _) ⟨a, rfl⟩
  have hrange : (FundamentalGroup.map ⟨K.carrierᶜ.restrictPreimage p, hq.continuous⟩ a).range =
      χ.ker := by
    have h1 : FundamentalGroup.mapOfEq ⟨K.carrierᶜ.restrictPreimage p, hq.continuous⟩
        (rfl : K.carrierᶜ.restrictPreimage p a = K.carrierᶜ.restrictPreimage p a) =
        FundamentalGroup.map ⟨K.carrierᶜ.restrictPreimage p, hq.continuous⟩ a := by
      ext g
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    ext g
    rw [MonoidHom.mem_ker, ← hχ, ← hq.mem_range_mapOfEq_iff ⟨a, rfl⟩, ← h1]
  exact ⟨a, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ), m, χ, hgen, hχ1,
    hq.injective_path_homotopic_map a a, hrange, hm, hsurj, hker⟩

/-- **The first homology of the double branched covering of a knot.**  Let `p : M → S³` be a
double covering branched along the knot `K`.  For a suitable base point of the complement of the
knot and every surjection `φ` of the knot group onto `ℤ` there is a class `t` with `φ t = 1`
such that the first singular homology group of `M` with integer coefficients is the
abelianisation of the subgroup `φ⁻¹(2ℤ)` modulo the class of `t²`. -/
theorem exists_addEquiv_homology_isDoubleBranchedCover
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {M : Type u} [TopologicalSpace M] {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : Manifold3.IsDoubleBranchedCover p K.carrier) :
    ∃ x : ↥K.complement, ∀ (φ : FundamentalGroup ↥K.complement x →* Multiplicative ℤ)
      (_ : Function.Surjective φ),
      ∃ (t : FundamentalGroup ↥K.complement x) (ht : φ t = Multiplicative.ofAdd 1),
        Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ≃+
          Additive (Abelianization
              ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ)) ⧸
            AddSubgroup.zmultiples (Additive.ofMul (Abelianization.of
              (⟨t ^ 2, Alexander.pow_mem_comap_zpowers φ ht 2⟩ :
                ↥((Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℕ) : ℤ))).comap φ))))) := by
  have hpcK : PathConnectedSpace ↥(K.carrierᶜ) := pathConnectedSpace_complement_knot K
  have hne : K.carrier.Nonempty := ⟨K 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  have hpcM : PathConnectedSpace M :=
    BranchedCover.pathConnectedSpace_of_isDoubleBranchedCover hp hne
  exact (exists_zpowers_eq_top_and_ker_map_eq_normalClosure K hp).elim fun a h =>
    h.elim fun g₀ h => h.elim fun m h => h.elim fun χ h =>
      ⟨K.carrierᶜ.restrictPreimage p a, fun φ hφ =>
        Abelianization.exists_addEquiv_quotient_comap_zpowers_two h.1
          (fun χ' hχ' => monoidHom_zmod_two_eq_of_knot K _ hχ' h.2.1) _ h.2.2.1 h.2.2.2.1
          h.2.2.2.2.1 _ h.2.2.2.2.2.1 h.2.2.2.2.2.2
          (Hurewicz.hurewiczAddEquiv (X := M) ULift.moduleEquiv (a : M)) φ hφ⟩

end Knot.Link
