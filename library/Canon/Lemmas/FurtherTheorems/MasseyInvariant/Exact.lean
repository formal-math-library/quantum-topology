/-
The exact sequence of second homology and the pieces of the lower central series.
-/
import Canon.Lemmas.FundamentalGroup.StallingsTheorem
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.Lifting

/-!
# The exact sequence of an equivalence of nilpotent quotients

Let `p : F → π₁(M, x)` induce an isomorphism of the quotients by `Γ_{k+1}`.  The image of the
homomorphism `H₂(M; ℤ) → Γ_{k+1} F / Γ_{k+2} F` is the kernel of the map to the piece of `π₁(M, x)`,
when `k ≥ 1` and the first homology is projective.

## Main results

* `FurtherTheorems.EdgeLabel.IsLifting.map_apply_eq_one`: the composite is zero.
* `FurtherTheorems.EdgeLabel.IsLifting.exists_apply_eq`: every element of the kernel is in the image.
-/

open CategoryTheory Simplicial AlgebraicTopology Hurewicz
open scoped commutatorElement

namespace FurtherTheorems.EdgeLabel

variable {M : Type} [TopologicalSpace M] {x : M} {F : Type} [Group F]
  {p : F →* FundamentalGroup M x} {k : ℕ} {ℓ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → F}

/-- The fundamental group has labels without defects. -/
theorem exists_isLifting_id [PathConnectedSpace M] (x : M) (k : ℕ) :
    ∃ e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → FundamentalGroup M x,
      IsLifting (MonoidHom.id _) k e ∧ IsFlat e := by
  let u := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x))
  have hflat : IsFlat fun σ => u * conjLoopClass x (simplexPath σ) * u⁻¹ := fun τ => by
    beta_reduce
    rw [conjLoopClass_triangle]
    group
  refine ⟨fun σ => u * conjLoopClass x (simplexPath σ) * u⁻¹, ⟨fun γ => ?_, fun τ => ?_⟩, hflat⟩
  · rw [MonoidHom.id_apply]
    beta_reduce
    rw [conjLoopClass_congr x _ _ (simplexPath_pathSimplex_apply γ), conjLoopClass_loop]
    congr 1
    simp only [u]
    group
  · rw [← hflat τ, mul_inv_cancel]
    exact one_mem _

/-- **The composite is zero**: a homomorphism sends the defects on cycles to one. -/
theorem IsLifting.map_apply_eq_one [PathConnectedSpace M] (hℓ : IsLifting p k ℓ)
    {K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
          (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹))
    {c : singularChain M 2} (hc : singularChainBoundary M 2 c = 0) :
    QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p (k + 1)) (K c).toMul.1 = 1 := by
  obtain ⟨e, he, hflat⟩ := exists_isLifting_id x k
  let P : Group.lowerCentralPiece F k →* Group.lowerCentralPiece (FundamentalGroup M x) k :=
    ((QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p (k + 1))).comp
      (Subgroup.subtype _)).codRestrict _ fun y => by
        obtain ⟨_, f, hf, rfl⟩ := y
        exact ⟨p f, Group.lowerCentralSeries_le_comap p k hf, rfl⟩
  have hid : Function.Injective (QuotientGroup.map _ _ (MonoidHom.id (FundamentalGroup M x))
      (Group.lowerCentralSeries_le_comap (MonoidHom.id _) k)) := fun a b h => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact h
  have h := he.apply_eq hid (ℓ' := fun σ => p (ℓ σ)) ⟨hℓ.1, fun τ => by
      rw [← map_mul, ← map_inv, ← map_mul]
      exact Group.lowerCentralSeries_le_comap p k (hℓ.2 τ)⟩
    (K := 0) (K' := (MonoidHom.toAdditive P).comp K) (fun σ => by
      rw [← hflat σ, mul_inv_cancel]
      rfl) (fun σ => by
      change QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p (k + 1))
        (K (Finsupp.single σ 1)).toMul.1 = _
      rw [hK, QuotientGroup.map_mk]
      simp only [map_mul, map_inv]) hc
  exact congrArg (fun y => y.toMul.1) h

/-- Labels in a central extension whose defects are a coboundary give a homomorphism. -/
theorem exists_hom_of_defect {E : Type} [Group E] {A : Subgroup E} (hA : A ≤ Subgroup.center E)
    {e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → E}
    {b : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → A}
    (h : ∀ τ, e ((TopCat.toSSet.obj (TopCat.of M)).δ 0 τ) *
        e ((TopCat.toSSet.obj (TopCat.of M)).δ 2 τ) *
          (e ((TopCat.toSSet.obj (TopCat.of M)).δ 1 τ))⁻¹ =
      (b ((TopCat.toSSet.obj (TopCat.of M)).δ 0 τ) : E) *
        b ((TopCat.toSSet.obj (TopCat.of M)).δ 2 τ) *
          (b ((TopCat.toSSet.obj (TopCat.of M)).δ 1 τ) : E)⁻¹) (x : M) :
    ∃ θ : FundamentalGroup M x →* E, ∀ γ : Path x x,
      θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        (b (pathSimplex γ) : E)⁻¹ * e (pathSimplex γ) := by
  refine FundamentalGroup.exists_hom_of_triangle x (fun σ => (b σ : E)⁻¹ * e σ) fun τ => ?_
  have hz : ∀ (a : A) (g : E), g * (a : E) = a * g := fun a g =>
    Subgroup.mem_center_iff.1 (hA a.2) g
  have key : ∀ (b₀ b₁ b₂ : A) (e₀ e₁ e₂ : E), e₀ * e₂ * e₁⁻¹ = b₀ * b₂ * (b₁ : E)⁻¹ →
      (b₁ : E)⁻¹ * e₁ = (b₀ : E)⁻¹ * e₀ * ((b₂ : E)⁻¹ * e₂) := fun b₀ b₁ b₂ e₀ e₁ e₂ h => by
    have h2 := hz b₂⁻¹ e₀
    rw [InvMemClass.coe_inv] at h2
    rw [mul_assoc, ← mul_assoc e₀, h2, mul_assoc, mul_inv_eq_iff_eq_mul.1 h, hz b₂]
    group
  exact key _ _ _ _ _ _ (h τ)

/-- The boundaries of one-chains are a direct summand, for finitely supported chains. -/
theorem exists_filling [PathConnectedSpace M]
    [Module.Projective ℤ ((singularChainsOver ℤ M).homology 1)] :
    ∃ κ : singularChain M 1 →ₗ[ℤ] singularChain M 2, ∀ c : singularChain M 2,
      singularChainBoundary M 2 (κ (singularChainBoundary M 2 c)) =
        singularChainBoundary M 2 c := by
  obtain ⟨κ, hκ⟩ := exists_filling_of_projective_homology_one ℤ M
  have hd := LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp
    (X := M) 1)
  refine ⟨(singularChainLinearEquivFinsupp ℤ M 2).toLinearMap.comp
    (κ.comp (singularChainLinearEquivFinsupp ℤ M 1).symm.toLinearMap), fun c => ?_⟩
  obtain ⟨c, rfl⟩ := (singularChainLinearEquivFinsupp ℤ M 2).surjective c
  have h1 : singularChainBoundary M 2 (singularChainLinearEquivFinsupp ℤ M 2 c) =
    singularChainLinearEquivFinsupp ℤ M 1 (((singularChainsOver ℤ M).d 2 1).hom c) := hd c
  rw [h1, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact (hd _).trans (congrArg (singularChainLinearEquivFinsupp ℤ M 1) (hκ c))

/-- **Exactness**: an element of the kernel is the defect of a cycle. -/
theorem IsLifting.exists_apply_eq [PathConnectedSpace M]
    [Module.Projective ℤ ((singularChainsOver ℤ M).homology 1)] (hk : 1 ≤ k)
    (hp : Function.Injective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hℓ : IsLifting p k ℓ) {K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
          (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) {f : F}
    (hf : f ∈ (⊤ : Subgroup F).lowerCentralSeries k)
    (hpf : p f ∈ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries (k + 1)) :
    ∃ c, singularChainBoundary M 2 c = 0 ∧ (K c).toMul.1 = QuotientGroup.mk f := by
  let N : Subgroup (F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) :=
    { carrier := {y | ∃ c, singularChainBoundary M 2 c = 0 ∧ (K c).toMul.1 = y}
      one_mem' := ⟨0, map_zero _, by rw [map_zero]; rfl⟩
      mul_mem' := by
        rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
        exact ⟨c + d, by rw [map_add, hc, hd, add_zero], by rw [map_add]; rfl⟩
      inv_mem' := by
        rintro _ ⟨c, hc, rfl⟩
        exact ⟨-c, by rw [map_neg, hc, neg_zero], by rw [map_neg]; rfl⟩ }
  have hNA : N ≤ Group.lowerCentralPiece F k := by
    rintro _ ⟨c, -, rfl⟩
    exact (K c).toMul.2
  have hN : N.Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center k (hNA ha)) g,
      mul_inv_cancel_right]
    exact ha⟩
  let q : F →* (F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) ⧸ N :=
    (QuotientGroup.mk' N).comp (QuotientGroup.mk' _)
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective N).comp (QuotientGroup.mk'_surjective _)
  let A := (Group.lowerCentralPiece F k).map (QuotientGroup.mk' N)
  have hA : A ≤ Subgroup.center _ := by
    rintro _ ⟨a, ha, rfl⟩
    refine Subgroup.mem_center_iff.2 fun g => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact congrArg (QuotientGroup.mk' N)
      (Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center k ha) g)
  obtain ⟨κ, hκ⟩ := exists_filling (M := M)
  let b : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → A := fun σ =>
    ⟨QuotientGroup.mk' N (K (κ (Finsupp.single σ 1))).toMul.1, _, (K _).toMul.2, rfl⟩
  obtain ⟨θ, hθ⟩ := exists_hom_of_defect hA (e := fun σ => q (ℓ σ)) (b := b) (fun τ => by
    have h1 : QuotientGroup.mk' N (K (Finsupp.single τ 1)).toMul.1 =
        QuotientGroup.mk' N (K (κ (singularChainBoundary M 2 (Finsupp.single τ 1)))).toMul.1 :=
      QuotientGroup.eq.2 ⟨-Finsupp.single τ 1 + κ (singularChainBoundary M 2 (Finsupp.single τ 1)),
        by rw [map_add, map_neg, hκ, neg_add_cancel], by rw [map_add, map_neg]; rfl⟩
    rw [hK, boundary_single, Fin.sum_univ_three] at h1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul, neg_one_zsmul, map_add, map_neg] at h1
    rw [add_assoc, piece_add_comm k (-_), ← add_assoc] at h1
    exact h1) x
  have hmod : ∀ g : F, ∃ a ∈ A, θ (p g) = q g * a := fun g => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (p g))
    replace hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = p g := hγ
    have hg : g⁻¹ * ℓ (pathSimplex γ) ∈ (⊤ : Subgroup F).lowerCentralSeries k := by
      refine QuotientGroup.eq.1 (hp ?_)
      rw [QuotientGroup.map_mk, QuotientGroup.map_mk, hℓ.1, hγ]
    refine ⟨(b (pathSimplex γ)).1⁻¹ * q (g⁻¹ * ℓ (pathSimplex γ)),
      mul_mem (inv_mem (b _).2) ⟨_, ⟨_, hg, rfl⟩, rfl⟩, ?_⟩
    rw [← hγ, hθ, ← mul_assoc, Subgroup.mem_center_iff.1 (hA (inv_mem (b (pathSimplex γ)).2)),
      mul_assoc, ← map_mul, mul_inv_cancel_left]
  have hcomm : (⊤ : Subgroup F).lowerCentralSeries 1 ≤ (θ.comp p).eqLocus q :=
    Subgroup.commutator_le.2 fun a _ c _ => by
      obtain ⟨z, hz, hza⟩ := hmod a
      obtain ⟨w, hw, hwc⟩ := hmod c
      change θ (p ⁅a, c⁆) = q ⁅a, c⁆
      rw [map_commutatorElement, map_commutatorElement, map_commutatorElement, hza, hwc,
        commutatorElement_mul_left_of_mem_center (hA hz),
        commutatorElement_mul_right_of_mem_center (hA hw)]
  have hqf : q f = 1 := by
    have h1 : θ (p f) = q f := hcomm (Subgroup.lowerCentralSeries_antitone _ hk hf)
    have h2 := Group.lowerCentralSeries_le_comap θ (k + 1) hpf
    have h3 : (⊤ : Subgroup ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) ⧸
        N)).lowerCentralSeries (k + 1) = ⊥ := by
      rw [← Subgroup.map_top_of_surjective q hq, ← Subgroup.map_lowerCentralSeries, eq_bot_iff]
      rintro _ ⟨g, hg, rfl⟩
      exact (congrArg (QuotientGroup.mk' N) ((QuotientGroup.eq_one_iff g).2 hg)).trans (map_one _)
    rw [Subgroup.mem_comap, h3, Subgroup.mem_bot, h1] at h2
    exact h2
  exact (QuotientGroup.eq_one_iff _).1 hqf

/-- A homomorphism that is onto modulo a term of the lower central series after the first is onto
modulo every term. -/
theorem exists_inv_mul_mem (hk : 1 ≤ k)
    (hp : Function.Surjective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (m : ℕ) (g : FundamentalGroup M x) :
    ∃ f, (p f)⁻¹ * g ∈ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries m := by
  refine Subgroup.exists_inv_mul_mem_lowerCentralSeries p (eq_top_iff.2 fun g' _ => ?_) m g
  obtain ⟨c, hc⟩ := hp (QuotientGroup.mk g')
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
  have h : (p f)⁻¹ * g' ∈ _root_.commutator (FundamentalGroup M x) := by
    rw [← Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.lowerCentralSeries_antitone _ hk (QuotientGroup.eq.1 hc)
  rw [← mul_inv_cancel_left (p f) g']
  exact Subgroup.mul_mem_sup ⟨f, rfl⟩ h

/-- A homomorphism that induces an isomorphism modulo a term of the lower central series after the
first induces an isomorphism of the abelianisations. -/
theorem bijective_abelianization (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))) :
    Function.Bijective (Abelianization.map p) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
    let e := MulEquiv.ofBijective _ hp
    let q : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k →* Abelianization F :=
      QuotientGroup.lift _ Abelianization.of fun a ha => by
        rw [Abelianization.ker_of, ← Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.lowerCentralSeries_antitone _ hk ha
    let θ : FundamentalGroup M x →* Abelianization F :=
      (q.comp e.symm.toMonoidHom).comp (QuotientGroup.mk' _)
    have h : θ (p f) = Abelianization.of f := congrArg q (e.symm_apply_apply (QuotientGroup.mk f))
    exact h.symm.trans ((congrArg (Abelianization.lift θ) hy).trans (map_one _))
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨f, hf⟩ := exists_inv_mul_mem hk hp.2 1 g
    rw [Subgroup.top_lowerCentralSeries_one] at hf
    exact ⟨Abelianization.of f, QuotientGroup.eq.2 hf⟩

/-- **The criterion**: a homomorphism that induces an isomorphism modulo a term of the lower
central series induces one modulo the next term exactly when the defects of all cycles vanish. -/
theorem IsLifting.bijective_succ_iff [PathConnectedSpace M]
    [Module.Projective ℤ ((singularChainsOver ℤ M).homology 1)] (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hℓ : IsLifting p k ℓ) {K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
          (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) :
    Function.Bijective
        (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p (k + 1))) ↔
      ∀ c, singularChainBoundary M 2 c = 0 → K c = 0 := by
  refine ⟨fun h c hc => Subtype.ext (h.1 ((hℓ.map_apply_eq_one hK hc).trans (map_one _).symm)),
    fun h => ⟨?_, fun y => ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
    rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hy
    have hf : f ∈ (⊤ : Subgroup F).lowerCentralSeries k := by
      rw [← QuotientGroup.eq_one_iff]
      refine hp.1 ?_
      rw [map_one, QuotientGroup.map_mk, QuotientGroup.eq_one_iff]
      exact Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ k) hy
    obtain ⟨c, hc, hcf⟩ := hℓ.exists_apply_eq hk hp.1 hK hf hy
    rw [← hcf, h c hc]
    rfl
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨f, hf⟩ := exists_inv_mul_mem hk hp.2 (k + 1) g
    exact ⟨QuotientGroup.mk f, QuotientGroup.eq.2 hf⟩

end FurtherTheorems.EdgeLabel
