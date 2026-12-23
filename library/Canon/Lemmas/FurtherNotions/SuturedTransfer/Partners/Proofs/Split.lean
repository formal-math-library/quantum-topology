/-
Split stabilisations keep the groups of twisted systems.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Twist

/-!
# Twisted groups of a split stabilisation

On a split stabilisation there are two circles in each family, so every function with the corners
of a loop is the domain of a class there.  The ratio of a system to a twist is therefore a sign of
functions, and it restricts to the old diagram, where it twists the system that agrees along the
split.  As systems that agree along the split have the same groups at a regular path and its split
path, the twisted groups of the two diagrams are the same.

## Main results

* `FurtherNotions.SuturedTransfer.exists_isTwist_of_split`: twists of the stabilisation restrict.
* `FurtherNotions.SuturedTransfer.hasTwistedGroups_iff_of_split`: split stabilisations keep the twisted
  groups.
-/

open scoped Manifold ContDiff ENNReal
open Set SymmetricProductSpace HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Stab FarFloer.Based FarFloer.Sutured
open FarFloer.Signs (restrictPaths)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {Λ : Type*} {D B B' : BasedDiagram} {f : OpenPartialHomeomorph B.Surface B'.Surface}
  {W : Set B'.Surface} {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}

/-- With two circles in each family the ratio of two systems is a sign of functions. -/
theorem exists_domainSign_ratio (hd : 2 ≤ D.d) (o o' : TamedSystems D) :
    ∃ κ, IsDomainSign D κ ∧ ∀ (x y : D.Generator) (φ : DiskClass D x y) (F : D.Surface → ℤ),
      HasDomain D φ F → HasSignRatio (x := x) (y := y) o o' φ (κ x y F) := by
  obtain ⟨χ, hχ, hmul, hconst⟩ := exists_ratioCharacter o o'
  obtain ⟨κ, hκ, hκχ⟩ := exists_isDomainSign_of_two_le hd (χ := χ)
    ⟨hmul, fun x φ F k hF hk => by
      have h := hconst φ (juxtapose φ φ) F (F + F) k hF (isDomain_juxtapose x.2 x.2 x.2 hF hF)
        fun q hq => by rw [Pi.add_apply, hk q hq]
      rwa [hmul, mul_eq_left] at h⟩
  exact ⟨κ, hκ, fun x y φ F hF => hκχ φ F hF ▸ hχ x y φ⟩

/-- A sign of functions is the ratio of any system to some other. -/
theorem exists_tamedSystem_of_domainSign {κ : D.Generator → D.Generator → (D.Surface → ℤ) → ℤˣ}
    (hκ : IsDomainSign D κ) (o : TamedSystems D) : ∃ o' : TamedSystems D,
      ∀ (x y : D.Generator) (φ : DiskClass D x y) (F : D.Surface → ℤ), HasDomain D φ F →
        HasSignRatio (x := x) (y := y) o o' φ (κ x y F) := by
  have hex : ∀ (x y : D.Generator) (φ : DiskClass D x y), ∃ F, HasDomain D φ F :=
    fun _ _ φ => exists_isDomain φ
  choose Φ hΦ using hex
  obtain ⟨o', ho'⟩ := FarFloer.Signs.exists_orientation_of_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses o (κ := fun x y φ => κ x y (Φ x y φ))
    (fun x y z φ φ' => by
      rw [← hκ.mul (isDomainBetween_of_isDomain (hΦ x y φ))
        (isDomainBetween_of_isDomain (hΦ y z φ'))]
      exact hκ.add_const 0 (isDomainBetween_of_isDomain (isDomain_juxtapose x.2 y.2 z.2
        (hΦ x y φ) (hΦ y z φ'))) (isDomainBetween_of_isDomain (hΦ x z (juxtapose φ φ')))
        fun q hq => ((hΦ x z (juxtapose φ φ')).eqOn (isDomain_juxtapose x.2 y.2 z.2
          (hΦ x y φ) (hΦ y z φ')) hq).trans (add_zero _).symm)
    (fun x y φ φ' F F' k hF hF' hk =>
      hκ.add_const k (isDomainBetween_of_isDomain (hΦ x y φ))
        (isDomainBetween_of_isDomain (hΦ x y φ')) fun q hq => by
          rw [(hΦ x y φ').eqOn hF' hq, hk q hq, (hΦ x y φ).eqOn hF hq])
  refine ⟨o', fun x y φ F hF => ?_⟩
  rw [hκ.add_const 0 (isDomainBetween_of_isDomain (hΦ x y φ)) (isDomainBetween_of_isDomain hF)
    fun q hq => (hF.eqOn (hΦ x y φ) hq).trans (add_zero _).symm]
  exact ho' φ

/-- Systems for tamed paths keep their ratio when read on the paths of data. -/
theorem hasSignRatio_restrictPaths (A : AnalyticData D) {o o' : TamedSystems D} {x y : D.Generator}
    {φ : DiskClass D x y} {ε : ℤˣ} (h : HasSignRatio (x := x) (y := y) o o' φ ε) :
    HasSignRatio (x := x) (y := y) (restrictPaths o (paths_subset_tamed A))
      (restrictPaths o' (paths_subset_tamed A)) φ ε :=
  fun J r hJ => h J r (paths_subset_tamed A hJ)

/-- A function that vanishes at the basepoint, continued to a split stabilisation, vanishes at the
basepoint there. -/
theorem carryDomain_basepoint (h : IsSplitStabilisation B B' f W σ τ c K) {x y : B.Generator}
    {F : B.Surface → ℤ} (hF : IsDomainBetween B x y F) (m : Fin B.k) (h0 : F (B.w m) = 0)
    (i : Fin B'.k) : carryDomain f F (B.w m) (B'.w i) = 0 := by
  by_cases hw : B'.w i ∈ f.target
  · rw [carryDomain_of_mem hw, ← h0]
    refine B.eq_on_baseRegion h.k_eq hF.eq_on_regions ?_ m
    rw [← h.base_iff _ (f.map_target hw), f.right_inv hw]
    exact mem_iUnion.2 ⟨i, mem_connectedComponentIn (B'.w_notMem i)⟩
  · rw [carryDomain_of_notMem hw, h0]

/-- **Loops continue to the stabilisation**: the domain of a class from a generator to itself,
continued by its value at the basepoint, is the domain of such a class there. -/
theorem exists_carriedLoop (h : IsSplitStabilisation B B' f W σ τ c K) (m : Fin B.k)
    {x : B.Generator} {φ : DiskClass B x x} {F : B.Surface → ℤ} (hF : HasDomain B φ F) :
    ∃ ψ : DiskClass (B'.recount (IsSplitStabilisation.d_eq σ)) (h.generatorEquiv x)
      (h.generatorEquiv x), HasDomain (B'.recount (IsSplitStabilisation.d_eq σ)) ψ
        (carryDomain f F (B.w m)) := by
  have hG := h.isDomainBetween_carry (isDomainBetween_of_isDomain hF) m
  exact exists_isDomain_of_hasCorners
    (B'.recount (IsSplitStabilisation.d_eq σ)).isCurveFamily_lower
    (B'.recount (IsSplitStabilisation.d_eq σ)).isCurveFamily_upper
    (B'.recount (IsSplitStabilisation.d_eq σ)).crosses (Nat.succ_le_succ B.d_pos)
    hG.eq_on_regions hG.hasCorners (h.generatorEquiv x).2 (h.generatorEquiv x).2

section

variable (h : IsSplitStabilisation B B' f W σ τ c K) (m : Fin B.k) {S : Set B.Generator}
  {S' : Set (B'.recount (IsSplitStabilisation.d_eq σ)).Generator}

include h

/-- **Twists of the stabilisation restrict.**  When two systems agree along the split, a twist of
the second agrees along the split with a twist of the first by a rule that corresponds. -/
theorem exists_isTwist_of_split (he : ∀ x ∈ S, h.generatorEquiv x ∈ S') {R : SignRule B}
    {R' : SignRule (B'.recount (IsSplitStabilisation.d_eq σ))}
    (hR : ∀ (x : B.Generator) (φ : DiskClass B x x) F ε, HasDomain B φ F →
      (∀ i, F (B.w i) = 0) → R F ε → R' (carryDomain f F (B.w m)) ε)
    {A : AnalyticData B} {A' : AnalyticData (B'.recount (IsSplitStabilisation.d_eq σ))}
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin (B.d + 1) → ℂ) (SymmetricProductSpace B'.Surface (B.d + 1))}
    {p : TamedSystems B} {q q₁ : TamedSystems (B'.recount (IsSplitStabilisation.d_eq σ))}
    (hpq : h.AgreeAlongSplit J J' (restrictPaths p (paths_subset_tamed A))
      (restrictPaths q (paths_subset_tamed A'))) (hq : IsTwist R' S' q q₁) :
    ∃ p₁, IsTwist R S p p₁ ∧ h.AgreeAlongSplit J J' (restrictPaths p₁ (paths_subset_tamed A))
      (restrictPaths q₁ (paths_subset_tamed A')) := by
  obtain ⟨κ, hκ, hκr⟩ := exists_domainSign_ratio
    (D := B'.recount (IsSplitStabilisation.d_eq σ)) (Nat.succ_le_succ B.d_pos) q q₁
  obtain ⟨p₁, hp₁⟩ := exists_tamedSystem_of_domainSign (h.isDomainSign_carry hκ m) p
  refine ⟨p₁, fun x hx φ F ε hF h0 hε => ?_, fun x y φ φ' O hφ hO hs hO' => ?_⟩
  · obtain ⟨ψ, hψ⟩ := exists_carriedLoop h m hF
    rw [← hasSignRatio_unique (hκr _ _ ψ _ hψ) (hq _ (he x hx) ψ _ ε hψ
      (carryDomain_basepoint h (isDomainBetween_of_isDomain hF) m (h0 m)) (hR x φ F ε hF h0 hε))]
    exact hp₁ x x φ F hF
  · obtain ⟨u, hu, F, G, -, -, hF, hG, hFG⟩ := h.exists_domains hφ hO hs hO' m
    have hε : κ (h.generatorEquiv x) (h.generatorEquiv y) G =
        κ (h.generatorEquiv x) (h.generatorEquiv y) (carryDomain f F (B.w m)) :=
      hκ.add_const 0 (h.isDomainBetween_carry (isDomainBetween_of_isDomain hF) m)
        (isDomainBetween_of_isDomain hG) fun q hq => (hFG q hq).trans (add_zero _).symm
    exact ((FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio
      (hasSignRatio_restrictPaths A' (hκr _ _ φ' G hG)) J' _).trans
        (congrArg₂ (fun (ε : ℤˣ) (n : ℤ) => ε * n) hε (hpq x y φ φ' O hφ hO hs hO'))).trans
        (FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio
          (hasSignRatio_restrictPaths A (hp₁ x y φ F hF)) J O).symm

/-- Rules that are total on the stabilisation are total on the old diagram. -/
theorem isTotalOn_of_split (he : ∀ x ∈ S, h.generatorEquiv x ∈ S') {R : SignRule B}
    {R' : SignRule (B'.recount (IsSplitStabilisation.d_eq σ))}
    (hR : ∀ (x : B.Generator) (φ : DiskClass B x x) F ε, HasDomain B φ F →
      (∀ i, F (B.w i) = 0) → R' (carryDomain f F (B.w m)) ε → R F ε)
    (htot : IsTotalOn R' S') : IsTotalOn R S := fun x hx φ F hF h0 => by
  obtain ⟨ψ, hψ⟩ := exists_carriedLoop h m hF
  obtain ⟨ε, hε⟩ := htot _ (he x hx) ψ _ hψ
    (carryDomain_basepoint h (isDomainBetween_of_isDomain hF) m (h0 m))
  exact ⟨ε, hR x φ F ε hF h0 hε⟩

/-- **Split stabilisations keep the twisted groups**, for sets of generators that correspond by
adding the new crossing. -/
theorem hasTwistedGroups_iff_of_recount (hB : B.IsAdmissible) (hB' : B'.IsAdmissible)
    (hS : IsClassClosed S) (hS' : IsClassClosed S') (he : ∀ x, x ∈ S ↔ h.generatorEquiv x ∈ S')
    {R : Λ → SignRule B} {R' : Λ → SignRule (B'.recount (IsSplitStabilisation.d_eq σ))}
    (hR : ∀ l (x : B.Generator) (φ : DiskClass B x x) F ε, HasDomain B φ F →
      (∀ i, F (B.w i) = 0) → (R l F ε ↔ R' l (carryDomain f F (B.w m)) ε))
    (htot : ∀ l, IsTotalOn (R' l) S') (htw : ∀ l q, ∃ q₁, IsTwist (R' l) S' q q₁)
    {G : Λ → ModuleCat.{0} ℤ} : HasTwistedGroups R S G ↔ HasTwistedGroups R' S' G := by
  have hD' : (B'.recount (IsSplitStabilisation.d_eq σ)).IsAdmissible := by rwa [B'.recount_eq]
  have himg : h.generatorEquiv '' S = S' := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := h.generatorEquiv.surjective y
    rw [h.generatorEquiv.injective.mem_set_image, he]
  obtain ⟨A, A', χ, K₁, hVK, hK₁, hK₁W, hχ, hχI, hχ0, hχ1, hsplit⟩ := h.exists_splitData
  have hgen := NearlySymmetricData.HoldsForGenericPath.and_isPath
    (A.holdsForGenericPath_isHatRegular two_lt_four four_ne_top)
  obtain ⟨J, ⟨hr, hJ⟩, -⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hgen hgen
  have hr' := h.isHatRegular_splitPath hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ two_lt_four four_ne_top hr
  obtain ⟨o₀, o₀', h₀⟩ :=
    h.exists_agreeAlongSplit hχ1 hJ (hsplit J hJ) two_lt_four four_ne_top hr
  -- twists of systems that agree along the split have the same groups
  have key : ∀ (p : TamedSystems B) (q : TamedSystems (B'.recount (IsSplitStabilisation.d_eq σ))),
      h.AgreeAlongSplit J (splitPath f h.isOpen h.disjoint χ J)
        (restrictPaths p (paths_subset_tamed A)) (restrictPaths q (paths_subset_tamed A')) →
      ∀ l, ∃ p₁ q₁, IsTwist (R l) S p p₁ ∧ IsTwist (R' l) S' q q₁ ∧
        KeepsGroup p₁ S q₁ S' ∧ KeepsGroup q₁ S' p₁ S := fun p q hpq l => by
    obtain ⟨q₁, hq₁⟩ := htw l q
    obtain ⟨p₁, hp₁, hag⟩ := exists_isTwist_of_split h m (fun x => (he x).1)
      (fun x φ F ε hF h0 => (hR l x φ F ε hF h0).1) hpq hq₁
    obtain ⟨e⟩ := nonempty_signedHomology_split_addEquiv h hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ
      two_lt_four four_ne_top hB hr hag S
    rw [himg] at e
    exact ⟨p₁, q₁, hp₁, hq₁, keepsGroup_of_regular hD' hS' A A' hJ (hsplit J hJ) hr hr' ⟨e⟩,
      keepsGroup_of_regular hB hS A' A (hsplit J hJ) hJ hr' hr ⟨e.symm⟩⟩
  refine ⟨fun hG => hG.of_pairs htot fun p => ?_, fun hG => hG.of_pairs (fun l =>
    isTotalOn_of_split h m (fun x => (he x).1)
      (fun x φ F ε hF h0 => (hR l x φ F ε hF h0).2) (htot l)) fun q => ?_⟩
  · obtain ⟨o', ho'⟩ :=
      h.exists_system_right h₀ (hasDomainSigns B) hJ (restrictPaths p (paths_subset_tamed A))
    obtain ⟨q, hq⟩ := exists_tamed_extension o'
    refine ⟨q, fun l => ?_⟩
    obtain ⟨p₁, q₁, h₁, h₂, h₃, -⟩ := key p q (fun x y φ φ' O hφ hO hs hO' =>
      ((diskSign_restrictPaths A' (hsplit J hJ) _ _ φ' _).symm.trans
        (hq _ (hsplit J hJ) _ _ φ' _)).trans (ho' x y φ φ' O hφ hO hs hO')) l
    exact ⟨p₁, q₁, h₁, h₂, h₃⟩
  · obtain ⟨o, ho⟩ := h.exists_system_left h₀ (restrictPaths q (paths_subset_tamed A'))
    obtain ⟨p, hp⟩ := exists_tamed_extension o
    refine ⟨p, fun l => ?_⟩
    obtain ⟨p₁, q₁, h₁, h₂, -, h₃⟩ := key p q (fun x y φ φ' O hφ hO hs hO' =>
      (ho x y φ φ' O hφ hO hs hO').trans
        ((hp _ hJ _ _ φ _).symm.trans (diskSign_restrictPaths A hJ _ _ φ _))) l
    exact ⟨q₁, p₁, h₂, h₁, h₃⟩

end

/-- **The number of circles renamed.**  A set of generators read on a diagram with the number of
circles renamed has the same twists and twisted groups. -/
theorem exists_recount_twists (P : BasedDiagram) {n : ℕ} (h : P.d = n) (S : Set P.Generator) :
    ∃ S₁ : Set (P.recount h).Generator,
      (∀ (x : P.Generator) (y : (P.recount h).Generator),
        points x.1 = points y.1 → (x ∈ S ↔ y ∈ S₁)) ∧
      (IsClassClosed S → IsClassClosed S₁) ∧
      ∀ R : Λ → SignRule P,
        ((∀ l, IsTotalOn (R l) S) → ∀ l, IsTotalOn (D := P.recount h) (R l) S₁) ∧
        ((∀ l p, ∃ p₁, IsTwist (R l) S p p₁) →
          ∀ l p, ∃ p₁, IsTwist (D := P.recount h) (R l) S₁ p p₁) ∧
        ∀ G, HasTwistedGroups (D := P.recount h) R S₁ G ↔ HasTwistedGroups R S G := by
  subst h
  refine ⟨S, fun x y hxy => ?_, id, fun R => ⟨id, id, fun G => Iff.rfl⟩⟩
  obtain rfl : x = y := Subtype.ext (Sym.coe_injective hxy)
  exact Iff.rfl

/-- **Split stabilisations keep the twisted groups**, for closed sets of generators that correspond
under adding the new crossing to the image points, and rules that correspond under continuing
functions by their value at the basepoint. -/
theorem hasTwistedGroups_iff_of_split (h : IsSplitStabilisation B B' f W σ τ c K) (m : Fin B.k)
    (hB : B.IsAdmissible) (hB' : B'.IsAdmissible) {S : Set B.Generator} {S' : Set B'.Generator}
    (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (he : ∀ (x : B.Generator) (y : B'.Generator),
      points y.1 = points (Stab.gluePoint f (x.1, c)) → (x ∈ S ↔ y ∈ S'))
    {R : Λ → SignRule B} {R' : Λ → SignRule B'}
    (hR : ∀ l (x : B.Generator) (φ : DiskClass B x x) F ε, HasDomain B φ F →
      (∀ i, F (B.w i) = 0) → (R l F ε ↔ R' l (carryDomain f F (B.w m)) ε))
    (htot : ∀ l, IsTotalOn (R' l) S') (htw : ∀ l q, ∃ q₁, IsTwist (R' l) S' q q₁)
    {G : Λ → ModuleCat.{0} ℤ} : HasTwistedGroups R S G ↔ HasTwistedGroups R' S' G := by
  obtain ⟨S₁, hpts, hclosed, hsame⟩ :=
    exists_recount_twists (Λ := Λ) B' (IsSplitStabilisation.d_eq σ) S'
  obtain ⟨h₁, h₂, h₃⟩ := hsame R'
  rw [← h₃]
  refine hasTwistedGroups_iff_of_recount h m hB hB' hS (hclosed hS') (fun x => ?_) hR (h₁ htot)
    (h₂ htw)
  obtain ⟨y, hy⟩ : ∃ y : B'.Generator, points y.1 = points (Stab.gluePoint f (x.1, c)) := by
    suffices ∀ {n : ℕ} (hn : B'.d = n) (z : (B'.recount hn).Generator),
        ∃ y : B'.Generator, points y.1 = points z.1 from this _ (h.generatorEquiv x)
    intro n hn z
    subst hn
    exact ⟨z, rfl⟩
  exact (he x y hy).trans (hpts y (h.generatorEquiv x) hy)

end FurtherNotions.SuturedTransfer

end
