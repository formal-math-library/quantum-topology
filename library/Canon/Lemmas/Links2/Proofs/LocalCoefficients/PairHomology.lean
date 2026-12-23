/-
The twisted homology of pairs of the proofs and the official relative homology.
-/
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.EdgeTwist
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Homology
import Canon.Published2.LocalCoefficients.Relative

/-!
# Twisted homology of pairs is relative homology with local coefficients

For a system `θ` of units on the singular edges of a space `X` the proofs have the twisted homology
`θ.PairHomology A B k` of a subset `A` modulo a subset `B`: the chains of `A` with boundary in `B`,
modulo the boundaries of chains of `A` and the chains in `B`.  This is the official relative
homology of the space `A` and its subset `A ∩ B`, with coefficients in the system of rank one of `θ`
pulled back to `A`.

## Main definitions

* `Published2.Links.LocalCoefficients.pairHomologyEquiv θ A B k`: the isomorphism.
* `Published2.Links.LocalCoefficients.homologyEquiv θ A k`: the same for the homology of a subset.
* `Published2.Links.LocalCoefficients.relativeEquiv`: the same for the whole space in place of `A`.

## Main results

* `Published2.Links.LocalCoefficients.pairHomologyEquiv_relClass`: the class of a chain corresponds
  to its class.
* `Published2.Links.LocalCoefficients.relativeEquiv_relMap`: the maps that a continuous map induces
  correspond.
* `Published2.Links.LocalCoefficients.homologyEquiv_comapRangeMap`: the same for the map from the
  homology of a space to that of its image.
-/

noncomputable section

open CategoryTheory Canon AlgebraicTopology

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

/-! ### The homology of a quotient complex -/

section Quotient

variable {R : Type} [CommRing R] {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Module R (C k)]
  {d : ∀ k, C (k + 1) →ₗ[R] C k} {T S : ∀ k, Submodule R (C k)}
  {K : ChainComplex (ModuleCat.{0} R) ℕ} {q : ∀ k, C k →ₗ[R] K.X k}

/-- A chain is a cycle of the quotient exactly if its boundary lies in `S`. -/
theorem mem_relCycles_iff (hT : ∀ k c, c ∈ T k) (hS : ∀ k c, q k c = 0 ↔ c ∈ S k)
    (hd : ∀ k c, q k (d k c) = (K.d (k + 1) k).hom (q (k + 1) c)) :
    ∀ {k : ℕ} {c : C k}, c ∈ relCycles d T S k ↔ IsCycle R K k (q k c)
  | 0, c => iff_of_true (hT 0 c) (isCycle_zero R _)
  | k + 1, c => by
    rw [isCycle_succ_iff, ← hd, hS]
    exact and_iff_right (hT (k + 1) c)

/-- The class in the homology of the quotient complex of a chain with boundary in `S`. -/
def quotientClass (hT : ∀ k c, c ∈ T k) (hS : ∀ k c, q k c = 0 ↔ c ∈ S k)
    (hd : ∀ k c, q k (d k c) = (K.d (k + 1) k).hom (q (k + 1) c)) (k : ℕ) :
    relCycles d T S k →ₗ[R] K.homology k :=
  cycleClassHom R K k ∘ₗ (q k ∘ₗ (relCycles d T S k).subtype).codRestrict _
    fun z => (mem_relCycles_iff hT hS hd).1 z.2

/-- The class is that of the image in the quotient. -/
theorem quotientClass_apply (hT : ∀ k c, c ∈ T k) (hS : ∀ k c, q k c = 0 ↔ c ∈ S k)
    (hd : ∀ k c, q k (d k c) = (K.d (k + 1) k).hom (q (k + 1) c)) {k : ℕ} (z : relCycles d T S k) :
    quotientClass hT hS hd k z = cycleClass R K k (q k z) :=
  (cycleClass_eq_cycleClassHom R k _ ((mem_relCycles_iff hT hS hd).1 z.2)).symm

/-- The class vanishes exactly for the boundaries up to elements of `S`. -/
theorem quotientClass_eq_zero_iff (hq : ∀ k, Function.Surjective (q k)) (hT : ∀ k c, c ∈ T k)
    (hS : ∀ k c, q k c = 0 ↔ c ∈ S k)
    (hd : ∀ k c, q k (d k c) = (K.d (k + 1) k).hom (q (k + 1) c)) {k : ℕ} (z : relCycles d T S k) :
    quotientClass hT hS hd k z = 0 ↔ Canon.relClass d T S k z = 0 := by
  rw [relClass_eq_zero, quotientClass_apply]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero R k _
      ((mem_relCycles_iff hT hS hd).1 z.2) h
    obtain ⟨w, rfl⟩ := hq (k + 1) y
    exact ⟨w, hT _ w, by rw [← hS, map_sub, hd, hy, sub_self]⟩
  · rintro ⟨w, -, hw⟩
    rw [← hS, map_sub, hd, sub_eq_zero] at hw
    rw [hw]
    exact cycleClass_d R k _

/-- The homology of the quotient of a complex by a subcomplex `S` consists of the chains with
boundary in `S` modulo the boundaries and the elements of `S`. -/
def quotientHomologyEquiv (hq : ∀ k, Function.Surjective (q k)) (hT : ∀ k c, c ∈ T k)
    (hS : ∀ k c, q k c = 0 ↔ c ∈ S k)
    (hd : ∀ k c, q k (d k c) = (K.d (k + 1) k).hom (q (k + 1) c)) (k : ℕ) :
    RelHomology d T S k ≃ₗ[R] K.homology k :=
  LinearEquiv.ofBijective (Submodule.liftQ _ (quotientClass hT hS hd k) fun z hz =>
      (quotientClass_eq_zero_iff hq hT hS hd z).2 ((Submodule.Quotient.mk_eq_zero _).2 hz)) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := relClass_surjective a
      exact (quotientClass_eq_zero_iff hq hT hS hd z).1 ha
    · obtain ⟨x, hx, rfl⟩ := exists_cycleClass R k y
      obtain ⟨c, rfl⟩ := hq k x
      exact ⟨Canon.relClass d T S k ⟨c, (mem_relCycles_iff hT hS hd).2 hx⟩,
        quotientClass_apply hT hS hd _⟩

/-- The isomorphism on the class of a chain with boundary in `S`. -/
theorem quotientHomologyEquiv_relClass (hq : ∀ k, Function.Surjective (q k)) (hT : ∀ k c, c ∈ T k)
    (hS : ∀ k c, q k c = 0 ↔ c ∈ S k)
    (hd : ∀ k c, q k (d k c) = (K.d (k + 1) k).hom (q (k + 1) c)) {k : ℕ} (z : relCycles d T S k) :
    quotientHomologyEquiv hq hT hS hd k (Canon.relClass d T S k z) = cycleClass R K k (q k z) :=
  quotientClass_apply hT hS hd z

end Quotient

/-! ### Pairs of a space and a subset -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R]

/-- The class in the official relative chain complex of a chain of the proofs. -/
def toRelative (θ : EdgeTwist X R) (B : Set X) (k : ℕ) : TwistedChains X R k →ₗ[R]
    (relativeChainComplex (ofUnits (edgeTwistEquiv θ)) B).X k :=
  (chainsIn (ofUnits (edgeTwistEquiv θ)) B k).mkQ ∘ₗ (chainEquiv θ k).toLinearMap

/-- Every relative chain is the class of a chain. -/
theorem toRelative_surjective (θ : EdgeTwist X R) (B : Set X) (k : ℕ) :
    Function.Surjective (toRelative θ B k) :=
  (Submodule.mkQ_surjective _).comp (chainEquiv θ k).surjective

/-- The class vanishes exactly for the chains in the subset. -/
theorem toRelative_eq_zero_iff (θ : EdgeTwist X R) (B : Set X) (k : ℕ) (c : TwistedChains X R k) :
    toRelative θ B k c = 0 ↔ c ∈ twistedWithin R B k := by
  rw [← chainsIn_comap_chainEquiv θ]
  exact Submodule.Quotient.mk_eq_zero _

/-- The class of the boundary. -/
theorem toRelative_boundary (θ : EdgeTwist X R) (B : Set X) (k : ℕ)
    (c : TwistedChains X R (k + 1)) :
    toRelative θ B k (θ.boundary k c) =
      ((relativeChainComplex (ofUnits (edgeTwistEquiv θ)) B).d (k + 1) k).hom
        (toRelative θ B (k + 1) c) := by
  rw [relativeChainComplex_d]
  exact congrArg _ (chainEquiv_boundary θ k c)

/-- The **twisted homology of a space modulo a subset** `B` is the official relative homology with
coefficients in the system of rank one.  The chains in `B` may be given by any submodules `S` equal
to them. -/
def relativeEquiv (θ : EdgeTwist X R) {S : ∀ k, Submodule R (TwistedChains X R k)} {B : Set X}
    (hS : ∀ k, S k = twistedWithin R B k) (k : ℕ) :
    RelHomology θ.boundary (twistedWithin R Set.univ) S k ≃ₗ[R]
      relativeHomology (ofUnits (edgeTwistEquiv θ)) B k :=
  quotientHomologyEquiv (toRelative_surjective θ B) (fun _ _ => by rw [twistedWithin_univ]; trivial)
    (fun k c => hS k ▸ toRelative_eq_zero_iff θ B k c) (toRelative_boundary θ B) k

/-- The isomorphism on the class of a chain whose boundary lies in the subset. -/
theorem relativeEquiv_relClass (θ : EdgeTwist X R) {S : ∀ k, Submodule R (TwistedChains X R k)}
    {B : Set X} (hS : ∀ k, S k = twistedWithin R B k) {k : ℕ}
    (z : relCycles θ.boundary (twistedWithin R Set.univ) S k) :
    relativeEquiv θ hS k (Canon.relClass _ _ _ k z) =
      cycleClass R (relativeChainComplex (ofUnits (edgeTwistEquiv θ)) B) k (toRelative θ B k z) :=
  quotientHomologyEquiv_relClass _ _ _ _ z

/-- The map of chains that a continuous map induces is the official one. -/
theorem map_chainEquiv (θ : EdgeTwist Y R) (f : C(X, Y)) {k : ℕ} (c : TwistedChains X R k) :
    map f (eqToHom (ofUnits_comap θ f)) k (chainEquiv (θ.comap f) k c) =
      chainEquiv θ k (pushTwisted R f k c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [pushTwisted_single, chainEquiv_single, chainEquiv_single]
    refine (map_single f _ σ _).trans (congrArg (DFinsupp.single _) ?_)
    rw [eqToHom_app]
    rfl

/-- The official map of relative chains, on the class of a chain of the proofs. -/
theorem relativeChainMap_toRelative (θ : EdgeTwist Y R) (f : C(X, Y)) {A : Set X} {B : Set Y}
    (h : Set.MapsTo f A B) {k : ℕ} (c : TwistedChains X R k) :
    ((relativeChainMap f (eqToHom (ofUnits_comap θ f)) h).f k).hom (toRelative (θ.comap f) A k c) =
      toRelative θ B k (pushTwisted R f k c) :=
  congrArg (chainsIn (ofUnits (edgeTwistEquiv θ)) B k).mkQ (map_chainEquiv θ f c)

/-- The isomorphisms carry the map that a continuous map of pairs `f : (X, A) → (Y, B)` induces in
twisted homology to the official one, for the pulled back system. -/
theorem relativeEquiv_relMap (θ : EdgeTwist Y R) (f : C(X, Y))
    {S : ∀ k, Submodule R (TwistedChains X R k)} {S' : ∀ k, Submodule R (TwistedChains Y R k)}
    {A : Set X} {B : Set Y} (hS : ∀ k, S k = twistedWithin R A k)
    (hS' : ∀ k, S' k = twistedWithin R B k) (h : Set.MapsTo f A B)
    (h1 : ∀ k, ∀ z ∈ twistedWithin R Set.univ k, pushTwisted R f k z ∈ twistedWithin R Set.univ k)
    (h2 : ∀ k, ∀ z ∈ S k, pushTwisted R f k z ∈ S' k) (k : ℕ)
    (z : RelHomology (θ.comap f).boundary (twistedWithin R Set.univ) S k) :
    relativeEquiv θ hS' k (relMap (pushTwisted R f) h1 h2 (fun _ => θ.boundary_pushTwisted f) k z) =
      (relativeHomologyMap f (eqToHom (ofUnits_comap θ f)) h k).hom
        (relativeEquiv (θ.comap f) hS k z) := by
  obtain ⟨z, rfl⟩ := relClass_surjective z
  rw [relMap_relClass, relativeEquiv_relClass, relativeEquiv_relClass]
  refine Eq.trans ?_ (homologyMap_cycleClass R (relativeChainMap f _ h) k _ ?_).symm
  · rw [relativeChainMap_toRelative]
  · exact (mem_relCycles_iff (fun _ _ => by rw [twistedWithin_univ]; trivial)
      (fun k c => hS k ▸ toRelative_eq_zero_iff _ A k c) (toRelative_boundary _ A)).1 z.2

/-! ### Pairs of subsets -/

/-- A chain of a subspace lies in `B` exactly if it does so in the whole space. -/
theorem pushTwisted_mem_within_iff (A B : Set X) {k : ℕ} (c : TwistedChains A R k) :
    pushTwisted R (subtypeInclusion A) k c ∈ twistedWithin R B k ↔
      c ∈ twistedWithin R (Subtype.val ⁻¹' B) k := by
  classical
  have hinj : Function.Injective fun σ : SingularSimplex A k => (subtypeInclusion A).comp σ :=
    fun _ _ h => ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h t)
  refine ⟨fun h σ hσ => ?_, pushTwisted_mem_within (subtypeInclusion A) fun _ hx => hx⟩
  rintro _ ⟨t, rfl⟩
  refine h (?_ : (subtypeInclusion A).comp σ ∈ (Finsupp.mapDomain _ c).support) ⟨t, rfl⟩
  rw [Finsupp.mapDomain_support_of_injective hinj]
  exact Finset.mem_image_of_mem _ hσ

/-- The map from the homology of a subspace modulo the chains of `B` to that in the whole space. -/
def subspaceMap (θ : EdgeTwist X R) (A : Set X) {S : ∀ k, Submodule R (TwistedChains X R k)}
    {B : Set X} (hS : ∀ k, S k = twistedWithin R B k) (k : ℕ) :
    (θ.comap (subtypeInclusion A)).PairHomology Set.univ (Subtype.val ⁻¹' B) k →ₗ[R]
      RelHomology θ.boundary (twistedWithin R A) S k :=
  relMap (pushTwisted R (subtypeInclusion A))
    (fun _ _ hc => pushTwisted_mem_within _ (fun x _ => x.2) hc)
    (fun k c hc => hS k ▸ (pushTwisted_mem_within_iff A B c).2 hc)
    (fun _ => θ.boundary_pushTwisted _) k

/-- The homology of a subspace maps bijectively to that in the whole space. -/
theorem subspaceMap_bijective (θ : EdgeTwist X R) (A : Set X)
    {S : ∀ k, Submodule R (TwistedChains X R k)} {B : Set X} (hS : ∀ k, S k = twistedWithin R B k)
    (k : ℕ) : Function.Bijective (subspaceMap θ A hS k) := by
  obtain rfl : S = fun k => twistedWithin R B k := funext hS
  refine relMap_bijective (pushTwisted R (subtypeInclusion A)) _ _ _
    (fun _ _ hz => EdgeTwist.boundary_mem_within _ hz) (fun _ _ hz => θ.boundary_mem_within hz)
    (fun _ y hy => ?_) (fun _ x _ hx => (pushTwisted_mem_within_iff A B x).1 hx) k
  obtain ⟨x, rfl⟩ := exists_pushTwisted_eq hy
  exact ⟨x, by rw [twistedWithin_univ]; trivial, by rw [sub_self]; exact zero_mem _⟩

/-- The homology of the chains in a subset `A` modulo the chains in a subset `B`. -/
def subspaceEquiv (θ : EdgeTwist X R) (A : Set X) {S : ∀ k, Submodule R (TwistedChains X R k)}
    {B : Set X} (hS : ∀ k, S k = twistedWithin R B k) (k : ℕ) :
    RelHomology θ.boundary (twistedWithin R A) S k ≃ₗ[R]
      relativeHomology (ofUnits (edgeTwistEquiv (θ.comap (subtypeInclusion A))))
        (Subtype.val ⁻¹' B) k :=
  (LinearEquiv.ofBijective _ (subspaceMap_bijective θ A hS k)).symm.trans
    (relativeEquiv (θ.comap (subtypeInclusion A)) (fun _ => rfl) k)

/-- The **twisted homology of a subset `A` modulo a subset `B`** is the official relative homology
of the space `A` and its subset `A ∩ B`, with coefficients in the pulled back system, for all `A`
and `B`. -/
def pairHomologyEquiv (θ : EdgeTwist X R) (A B : Set X) (k : ℕ) :
    θ.PairHomology A B k ≃ₗ[R]
      relativeHomology (ofUnits (edgeTwistEquiv (θ.comap (subtypeInclusion A))))
        (Subtype.val ⁻¹' B) k :=
  subspaceEquiv θ A (fun _ => rfl) k

/-- The isomorphism carries the class of a chain `c` of `A` with boundary in `B` to its class. -/
theorem pairHomologyEquiv_relClass (θ : EdgeTwist X R) (A B : Set X) {k : ℕ}
    (c : relCycles (θ.comap (subtypeInclusion A)).boundary (twistedWithin R Set.univ)
      (twistedWithin R (Subtype.val ⁻¹' B)) k) :
    pairHomologyEquiv θ A B k (subspaceMap θ A (fun _ => rfl) k (Canon.relClass _ _ _ k c)) =
      cycleClass R (relativeChainComplex (ofUnits (edgeTwistEquiv (θ.comap (subtypeInclusion A))))
        (Subtype.val ⁻¹' B)) k (toRelative _ _ k c) :=
  ((relativeEquiv (θ.comap (subtypeInclusion A)) (fun _ => rfl) k).congr_arg
    (LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective _ (subspaceMap_bijective θ A
      (fun _ => rfl) k)) _)).trans (relativeEquiv_relClass _ _ c)

/-- No simplex lies in the empty set. -/
theorem bot_eq_twistedWithin_empty (k : ℕ) :
    (⊥ : Submodule R (TwistedChains X R k)) = twistedWithin R ∅ k := by
  refine (eq_bot_iff.2 fun c hc => Finsupp.support_eq_empty.1 ?_).symm
  exact Finset.eq_empty_of_forall_notMem fun σ hσ => hc hσ ⟨simplexVertex 0, rfl⟩

/-- The **twisted homology of a subset `A`** is the official homology of the space `A` with
coefficients in the pulled back system. -/
def homologyEquiv (θ : EdgeTwist X R) (A : Set X) (k : ℕ) :
    θ.Homology A k ≃ₗ[R]
      relativeHomology (ofUnits (edgeTwistEquiv (θ.comap (subtypeInclusion A)))) ∅ k :=
  subspaceEquiv θ A bot_eq_twistedWithin_empty k

/-- A continuous map, as a map to its range. -/
def toRange {Z : Type} [TopologicalSpace Z] (f : C(Z, X)) : C(Z, Set.range f) :=
  ⟨Set.rangeFactorization f, f.continuous.subtype_mk _⟩

/-- For a continuous map `f : Z → X` the **map from the twisted homology of `Z` to that of the
image** is the official map of `f : Z → f(Z)`, for the pulled back systems. -/
theorem homologyEquiv_comapRangeMap (θ : EdgeTwist X R) {Z : Type} [TopologicalSpace Z]
    (f : C(Z, X)) (k : ℕ) (z : (θ.comap f).Homology Set.univ k) :
    homologyEquiv θ (Set.range f) k (θ.comapRangeMap f k z) =
      (relativeHomologyMap (toRange f)
        (eqToHom (ofUnits_comap (θ.comap (subtypeInclusion (Set.range f))) (toRange f)))
          (Set.mapsTo_empty _ _) k).hom
        (relativeEquiv (θ.comap f) bot_eq_twistedWithin_empty k z) := by
  let i := subtypeInclusion (Set.range f)
  have h1 : ∀ m, ∀ c ∈ twistedWithin R (Set.univ : Set Z) m,
      pushTwisted R (toRange f) m c ∈ twistedWithin R Set.univ m := fun m c _ => by
    rw [twistedWithin_univ]
    trivial
  have h2 : ∀ m, ∀ c ∈ (⊥ : Submodule R (TwistedChains Z R m)),
      pushTwisted R (toRange f) m c ∈ twistedWithin R (Subtype.val ⁻¹' ∅ : Set (Set.range f)) m :=
    fun m c hc => by
      rw [(Submodule.mem_bot R).1 hc, map_zero]
      exact zero_mem _
  let w : (θ.comap i).PairHomology Set.univ (Subtype.val ⁻¹' ∅) k :=
    relMap (pushTwisted R (toRange f)) h1 h2 (fun _ => (θ.comap i).boundary_pushTwisted _) k z
  have hw : θ.comapRangeMap f k z = subspaceMap θ (Set.range f) bot_eq_twistedWithin_empty k w := by
    obtain ⟨c, rfl⟩ := relClass_surjective z
    have h : pushTwisted R f k c.1 = pushTwisted R i k (pushTwisted R (toRange f) k c.1) :=
      Finsupp.mapDomain_comp (f := fun σ => (toRange f).comp σ) (g := fun σ => i.comp σ)
    exact congrArg (Canon.relClass _ _ _ k) (Subtype.ext h)
  rw [hw]
  refine ((relativeEquiv (θ.comap i) (fun _ => rfl) k).congr_arg
    (LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective _ (subspaceMap_bijective θ (Set.range f)
      bot_eq_twistedWithin_empty k)) w)).trans ?_
  exact relativeEquiv_relMap (θ.comap i) (toRange f) _ _ _ h1 h2 k z

end Published2.Links.LocalCoefficients
