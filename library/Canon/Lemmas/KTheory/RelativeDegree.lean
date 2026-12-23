import Canon.Lemmas.KTheory.FHT.PointRestrict
import Canon.Lemmas.KTheory.Sections.Pieces
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pauli
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pullback
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Twisted groups as relative and as reduced groups

The twisted group in degree `-d` is defined by compact supports on the product with `ℝ^d`.  For
compact spaces it is the group given by spheres and suspensions, and for a closed subspace the group
of the complement is the relative group.

## Main results

* `Supplements.TwistedDegree.nonempty_equiv_ker_sphere`: the group of `X` in degree `-d` is the
  kernel of the restriction from `X × S^d` to `X`.
* `Supplements.TwistedDegree.nonempty_equiv_ker_suspension`: the group of `X - A` in degree `-d`
  is the reduced group of the suspension `S^d (X / A)`.
* `Supplements.TwistedDegree.exists_exact_pair`: the exact sequence of a pair.
-/

open Topology KTheory KTheory.CompactOperatorBundle
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap (mapValues continuous_mapValues)

noncomputable section

namespace Supplements.TwistedDegree

/-- Along the identity of the group the suspended map is the map of the suspended algebras. -/
theorem suspendedRestrict_eq {G A A' : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
    {α : AlgAction G A} {α' : AlgAction G A'} {ψ : G →* G} {hψ : Continuous ψ}
    (h : ∀ g, ψ g = g) {f f' : A →ₙₐ[ℂ] A'} (hf : (α.comap ψ hψ).IsEquivariant α' f)
    (hc : Continuous f) (hf' : α.IsEquivariant α' f') (hc' : Continuous f') (hff : ∀ a, f a = f' a)
    (Y : Type*) [TopologicalSpace Y] (x : (α.zeroAtInfty Y).k0) :
    AlgAction.suspendedRestrict hf hc Y x =
      AlgAction.k0Map (mapValues Y f' hc') (hf'.mapValues hc') x := by
  obtain rfl : ψ = MonoidHom.id G := MonoidHom.ext h
  obtain rfl : f = f' := NonUnitalAlgHom.ext hff
  exact AlgAction.k0Map_k0Restrict_id_eq _ _ _ x

attribute [local instance high] pullbackFramesAction

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {f : X' → X} {F : P' → P}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A map of twistings as one along the identity of the group. -/
theorem isBundleMap_along (hb : IsBundleMap τ' τ f F) :
    IsBundleMap τ' (τ.along (ContinuousMonoidHom.id G)) (fun x => Along.mk _ (f x))
      fun p => Along.mk _ (F p) :=
  ⟨hb.continuous_map, hb.proj_map, hb.map_act, hb.map_smul⟩

/-- Pull-back of twisted classes of one degree along a map of twistings for one group. -/
def pullClass (hb : IsBundleMap τ' τ f F) (hf : IsProperMap f) (d : ℕ) :
    τ.TwistedKDegree d →+ τ'.TwistedKDegree d :=
  (isBundleMap_along hb).classMap hf d

/-- The comparison with the suspended groups of sections commutes with pull-back. -/
theorem twistedKDegreeEquiv_pullClass [T2Space X] [T2Space X'] (hb : IsBundleMap τ' τ f F)
    (hf : IsProperMap f) (d : ℕ) (x : τ.TwistedKDegree d) :
    τ'.twistedKDegreeEquiv d (pullClass hb hf d x) =
      AlgAction.k0Map (mapValues (EuclideanSpace ℝ (Fin d)) (hb.pullback hf)
        (hb.continuous_pullback hf)) ((hb.isEquivariant_pullback hf).mapValues _)
        (τ.twistedKDegreeEquiv d x) := by
  have h := FurtherNotions.TwistedDegree.twistedKDegreeEquiv_classMap (isBundleMap_along hb) hf d x
  exact h.trans (suspendedRestrict_eq (fun _ => rfl) _ _ (hb.isEquivariant_pullback hf)
    (hb.continuous_pullback hf) (fun _ => rfl) _ _)

/-- Pull-backs compose. -/
theorem pullClass_pullClass {X'' P'' : Type*} [TopologicalSpace X''] [MulAction G X'']
    [ContinuousSMul G X''] [TopologicalSpace P''] [MulAction G P'']
    {τ'' : CompactOperatorBundle G X'' H P''} {f' : X'' → X'} {F' : P'' → P'}
    [T2Space X] [T2Space X'] [T2Space X'']
    (hb : IsBundleMap τ' τ f F) (hf : IsProperMap f) (hb' : IsBundleMap τ'' τ' f' F')
    (hf' : IsProperMap f') (d : ℕ) (x : τ.TwistedKDegree d) :
    pullClass hb' hf' d (pullClass hb hf d x) = pullClass (hb.comp hb') (hf.comp hf') d x := by
  refine (τ''.twistedKDegreeEquiv d).injective ?_
  rw [twistedKDegreeEquiv_pullClass, twistedKDegreeEquiv_pullClass, twistedKDegreeEquiv_pullClass]
  exact (AlgAction.k0Map_k0Map _ _ _).trans
    (AlgAction.k0Map_congr _ _ (fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl) _)

section Relative

variable {X₀ P₀ : Type*} [TopologicalSpace X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace P₀] [MulAction G P₀] {τ₀ : CompactOperatorBundle G X₀ H P₀} {i : X₀ → X}
  {I : P₀ → P} (hb : IsBundleMap τ' τ f F) (hj : IsBundleMap τ₀ τ i I) [T2Space X]
  [LocallyCompactSpace X] (hf : IsClosedEmbedding f) (hi : IsOpenEmbedding i)
  (hc : IsCompl (Set.range i) (Set.range f))

include hj hi hc

/-- **The exact sequence of a pair**: the twisted groups of the complement of a closed invariant
subspace are the relative groups. -/
theorem exists_exact (d : ℕ) :
    ∃ (j : τ₀.TwistedKDegree d →+ τ.TwistedKDegree d)
      (b : τ'.TwistedKDegree (d + 1) →+ τ₀.TwistedKDegree d),
      Function.Exact (pullClass hb hf.isProperMap (d + 1)) b ∧ Function.Exact b j ∧
        Function.Exact j (pullClass hb hf.isProperMap d) := by
  have := hf.toIsEmbedding.t2Space
  have := hi.toIsEmbedding.t2Space
  have h := hb.isExtension hj hf hi hc
  let j' := AlgAction.k0Map _ (h.left_equivariant.mapValues
    (X := EuclideanSpace ℝ (Fin d)) h.continuous_left)
  have hr : ∀ d, (AlgAction.k0Map _ (h.right_equivariant.mapValues
      (X := EuclideanSpace ℝ (Fin d)) h.continuous_right)).comp
        (τ.twistedKDegreeEquiv d).toAddMonoidHom = (τ'.twistedKDegreeEquiv d).toAddMonoidHom.comp
          (pullClass hb hf.isProperMap d) := fun d =>
    AddMonoidHom.ext fun x => (twistedKDegreeEquiv_pullClass hb hf.isProperMap d x).symm
  refine ⟨((τ.twistedKDegreeEquiv d).symm.toAddMonoidHom.comp j').comp
      (τ₀.twistedKDegreeEquiv d).toAddMonoidHom,
    ((τ₀.twistedKDegreeEquiv d).symm.toAddMonoidHom.comp (h.suspendedBoundary d)).comp
      (τ'.twistedKDegreeEquiv (d + 1)).toAddMonoidHom,
    (Function.Exact.iff_of_ladder_addEquiv (τ.twistedKDegreeEquiv (d + 1))
      (τ'.twistedKDegreeEquiv (d + 1)) (τ₀.twistedKDegreeEquiv d) (hr _)
      (AddMonoidHom.ext fun x => ?_)).1 (h.exact_suspendedBoundary d),
    (Function.Exact.iff_of_ladder_addEquiv (τ'.twistedKDegreeEquiv (d + 1))
      (τ₀.twistedKDegreeEquiv d) (τ.twistedKDegreeEquiv d) (AddMonoidHom.ext fun x => ?_)
      (AddMonoidHom.ext fun x => ?_)).1 (h.exact_suspendedBoundary_left d),
    (Function.Exact.iff_of_ladder_addEquiv (τ₀.twistedKDegreeEquiv d) (τ.twistedKDegreeEquiv d)
      (τ'.twistedKDegreeEquiv d) (AddMonoidHom.ext fun x => ?_) (hr _)).1 (h.exact_suspended d)⟩
  · exact ((τ₀.twistedKDegreeEquiv d).apply_symm_apply _).symm
  · exact ((τ₀.twistedKDegreeEquiv d).apply_symm_apply _).symm
  · exact ((τ.twistedKDegreeEquiv d).apply_symm_apply _).symm
  · exact ((τ.twistedKDegreeEquiv d).apply_symm_apply _).symm

/-- **The twisted groups of the complement of a retract** are the kernels of the restriction. -/
theorem exists_equiv_ker {r : X → X'} {R : P → P'} (hr : IsBundleMap τ τ' r R) (hp : IsProperMap r)
    (hF : ∀ p, R (F p) = p) (d : ℕ) :
    Nonempty (τ₀.TwistedKDegree d ≃+ (pullClass hb hf.isProperMap d).ker) := by
  have := hf.toIsEmbedding.t2Space
  obtain ⟨j, b, h₁, h₂, h₃⟩ := exists_exact hb hj hf hi hc d
  have hs : ∀ x, pullClass hb hf.isProperMap (d + 1) (pullClass hr hp (d + 1) x) = x := fun x => by
    refine (pullClass_pullClass hr hp hb hf.isProperMap _ x).trans
      ((τ'.twistedKDegreeEquiv (d + 1)).injective ?_)
    rw [twistedKDegreeEquiv_pullClass]
    exact AlgAction.k0Map_eq_id _ (fun φ => ZeroAtInftyContinuousMap.ext fun y =>
      Sections.ext fun p => congrArg (φ y) (hF p)) _
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun x hx => by
    obtain ⟨y, rfl⟩ := (h₂ x).1 hx
    rw [← hs y]
    exact h₁.apply_apply_eq_zero _
  exact ⟨(AddMonoidHom.ofInjective hj).trans
    (AddEquiv.addSubgroupCongr h₃.addMonoidHom_ker_eq.symm)⟩

end Relative

section Sphere

open Metric

/-- The complement of a point of a sphere is a Euclidean space. -/
theorem exists_isOpenEmbedding_sphere {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ e : EuclideanSpace ℝ (Fin d) → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      IsOpenEmbedding e ∧ Set.range e = {v}ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨(stereographic' d v).symm,
    (stereographic' d v).symm.isOpenEmbedding (stereographic'_target v), ?_⟩
  rw [← stereographic'_source (n := d) v, ← (stereographic' d v).symm_image_target_eq_source,
    stereographic'_target, Set.image_univ]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [CompactSpace X] [T2Space X]

instance : CompactSpace (WithTrivialAction G K) := ‹CompactSpace K›

variable (τ) in
/-- The group in degree `-d` for a compactification `K` of the Euclidean space by one point. -/
theorem nonempty_equiv_ker_product {d : ℕ} {e : EuclideanSpace ℝ (Fin d) → K}
    (he : IsOpenEmbedding e) {k : K} (hk : Set.range e = {k}ᶜ)
    {ι : EquivariantMap G X (Along (ContinuousMonoidHom.id G) (X × WithTrivialAction G K))}
    (hι : ∀ x, (ι.1 x).out = (x, WithTrivialAction.mk k)) :
    Nonempty (τ.TwistedKDegree d ≃+ ((τ.pullback (EquivariantMap.fst :
      EquivariantMap G (X × WithTrivialAction G K) X)).pullbackClass (ContinuousMonoidHom.id G)
        ι 0).ker) := by
  let K' := WithTrivialAction G K
  let σ := τ.pullback (EquivariantMap.fst : EquivariantMap G (X × K') X)
  let τ' := (σ.along (ContinuousMonoidHom.id G)).pullback ι
  let f : X → X × K' := fun x => (ι.1 x).out
  let i : Suspended G X d → X × K' := fun y => (y.1, WithTrivialAction.mk (e y.2.out))
  have hx : ∀ x, (f x).1 = x := fun x => congrArg Prod.fst (hι x)
  have hf : IsClosedEmbedding f := .of_continuous_injective_isClosedMap ι.1.continuous
    (Function.LeftInverse.injective hx) ι.1.continuous.isClosedMap
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap he
  have hc : IsCompl (Set.range i) (Set.range f) := by
    refine IsCompl.of_eq (Set.eq_empty_iff_forall_notMem.2 ?_)
      (Set.eq_univ_iff_forall.2 fun y => ?_)
    · rintro _ ⟨⟨y, rfl⟩, z, hz⟩
      have h : e y.2.out ∈ ({k}ᶜ : Set K) := hk ▸ ⟨_, rfl⟩
      exact h (congrArg Prod.snd ((hι z).symm.trans hz)).symm
    · by_cases h : y.2.out = k
      · exact .inr ⟨y.1, (hι y.1).trans (Prod.ext rfl h.symm)⟩
      · obtain ⟨v, hv⟩ : y.2.out ∈ Set.range e := hk ▸ h
        exact .inl ⟨(y.1, WithTrivialAction.mk v), Prod.ext rfl hv⟩
  have hb : IsBundleMap τ' σ f (fun q => q.1.2.out) :=
    ⟨continuous_snd.comp continuous_subtype_val, fun q => q.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩
  have hj : IsBundleMap (τ.suspension d) σ i (fun q => ⟨(i q.1.1, q.1.2), q.2⟩) :=
    ⟨((hi.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _, fun _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have hx₁ : Continuous fun q : τ.PullbackFrames
      (EquivariantMap.fst : EquivariantMap G (X × K') X) => q.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have hr : IsBundleMap σ τ' Prod.fst (fun q =>
      ⟨(q.1.1.1, Along.mk _ ⟨(f q.1.1.1, q.1.2), (hx _).trans q.2⟩), rfl⟩) :=
    ⟨(hx₁.prodMk (((hf.continuous.comp hx₁).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _, fun _ => rfl,
      fun _ _ => rfl, fun g q => Subtype.ext (Prod.ext rfl (Subtype.ext
        (Prod.ext (ι.2 g q.1.1.1) rfl)))⟩
  have hF : ∀ q : (σ.along (ContinuousMonoidHom.id G)).PullbackFrames ι,
      (⟨(q.1.2.out.1.1.1, Along.mk _ ⟨(f q.1.2.out.1.1.1, q.1.2.out.1.2),
        (hx _).trans q.1.2.out.2⟩), rfl⟩ :
          (σ.along (ContinuousMonoidHom.id G)).PullbackFrames ι) = q := by
    rintro ⟨⟨x, ⟨⟨y, p⟩, hp⟩⟩, h⟩
    obtain rfl : f x = y := h
    exact Subtype.ext (Prod.ext (hx x) (Subtype.ext (Prod.ext (congrArg f (hx x)) rfl)))
  obtain ⟨E⟩ := exists_equiv_ker hb hj hf hi hc hr continuous_fst.isProperMap hF 0
  exact ⟨(FurtherNotions.TwistedDegree.evenDegreeEquiv (τ.suspension d) 0).symm.trans E⟩

variable (τ) in
/-- **The definition of the source.** The group in degree `-d` of a compact space is the relative
group of the product with the sphere of dimension `d`: the kernel of the restriction to a slice. -/
theorem nonempty_equiv_ker_sphere {d : ℕ} {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {ι : EquivariantMap G X (Along (ContinuousMonoidHom.id G)
      (X × WithTrivialAction G (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))}
    (hι : ∀ x, (ι.1 x).out = (x, WithTrivialAction.mk v)) :
    Nonempty (τ.TwistedKDegree d ≃+ ((τ.pullback (EquivariantMap.fst : EquivariantMap G
      (X × WithTrivialAction G (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) X)).pullbackClass
        (ContinuousMonoidHom.id G) ι 0).ker) := by
  obtain ⟨e, he, hk⟩ := exists_isOpenEmbedding_sphere v
  exact nonempty_equiv_ker_product τ he hk hι

end Sphere

section Pair

variable [CompactSpace X] [T2Space X]

variable (τ) in
/-- **The exact sequence of a pair.** The groups of the complement `S` of a closed invariant
subspace `A` are the relative groups of `X` and `A`. -/
theorem exists_exact_pair {S A : SubMulAction G X} (hA : IsClosed (A : Set X)) [CompactSpace A]
    (hS : IsCompl (S : Set X) A) {κ : EquivariantMap G S X} (hκ : ∀ x, κ.1 x = x)
    {ι : EquivariantMap G A (Along (ContinuousMonoidHom.id G) X)} (hι : ∀ x, (ι.1 x).out = x)
    (d : ℕ) : ∃ (j : (τ.pullback κ).TwistedKDegree d →+ τ.TwistedKDegree d)
      (b : ((τ.along (ContinuousMonoidHom.id G)).pullback ι).TwistedKDegree (d + 1) →+
        (τ.pullback κ).TwistedKDegree d),
      Function.Exact (τ.pullbackClass (ContinuousMonoidHom.id G) ι (d + 1)) b ∧
        Function.Exact b j ∧ Function.Exact j (τ.pullbackClass (ContinuousMonoidHom.id G) ι d) := by
  let f : A → X := fun x => (ι.1 x).out
  have hf : f = Subtype.val := funext hι
  have hk : (κ.1 : S → X) = Subtype.val := funext hκ
  have hb : IsBundleMap ((τ.along (ContinuousMonoidHom.id G)).pullback ι) τ f
      (fun q => q.1.2.out) :=
    ⟨continuous_snd.comp continuous_subtype_val, fun q => q.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩
  exact exists_exact hb (isBundleMap_pullback τ κ) (hf ▸ hA.isClosedEmbedding_subtypeVal)
    (hk ▸ IsOpen.isOpenEmbedding_subtypeVal (hS.eq_compl ▸ hA.isOpen_compl)) (by
      rwa [hf, hk, Subtype.range_coe, Subtype.range_coe]) d

end Pair

section Quotient

open Metric

/-- An open part on which a closed surjection is injective with full fibres is open in the image. -/
theorem isOpenEmbedding_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : Y → Z} (hp : Continuous p) (hs : Function.Surjective p)
    (hcl : IsClosedMap p) {j : X → Y} (hj : IsOpenEmbedding j)
    (h : ∀ x y, p y = p (j x) → y = j x) : IsOpenEmbedding (p ∘ j) := by
  refine .of_continuous_injective_isOpenMap (hp.comp hj.continuous)
    (fun x y hxy => hj.injective (h y _ hxy)) fun V hV => ?_
  have he : (p ∘ j '' V)ᶜ = p '' (j '' V)ᶜ := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, rfl⟩ := hs z
      exact ⟨y, fun ⟨x, hx, hy⟩ => hz ⟨x, hx, congrArg p hy⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩ ⟨x, hx, hxy⟩
      exact hy ⟨x, hx, (h x y hxy.symm).symm⟩
  exact isClosed_compl_iff.1 (he ▸ hcl _ (hj.isOpenMap V hV).isClosed_compl)

variable {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Maps to the trivial twisting are equivariant maps with an invariant frame of the operators. -/
theorem isBundleMap_trivial {i : X → Z} (hi : Continuous i) (hg : ∀ (g : G) x, i (g • x) = g • i x)
    {c : P → Frame H} (hc : Continuous c) (ha : ∀ p u, c (τ.act p u) = (c p).act u)
    (hs : ∀ (g : G) p, c (g • p) = c p) :
    IsBundleMap τ (trivialTwisting G Z H) i fun p => (i (τ.proj p), c p) where
  continuous_map := (hi.comp τ.continuous_proj).prodMk hc
  proj_map _ := rfl
  map_act p u := Prod.ext (congrArg i (τ.proj_act p u)) (ha p u)
  map_smul g p := (Prod.ext ((congrArg i (τ.proj_smul g p)).trans (hg g _)) (hs g p)).trans
    (smul_trivialTwisting g
      (show (trivialProjectiveRep G H).Frames Z from (i (τ.proj p), c p))).symm

variable [CompactSpace X] [T2Space X] [CompactSpace Z] [T2Space Z]

variable (H) in
/-- **Reduced suspensions.** Let `Z` be the suspension `S^d (X / A)`: the quotient of `X × S^d` that
makes one point of `A × S^d` and the slice over a point `v` of the sphere.  The reduced group of
`Z`, the kernel of the restriction to this point, is the group of the complement `S` of `A` in
degree `-d`.  For a base point `A` this is the group of a based space by its suspensions, and in
general the relative group of `X` and `A`. -/
theorem nonempty_equiv_ker_suspension [Nonempty X] {d : ℕ} {S A : SubMulAction G X}
    (hA : IsClosed (A : Set X)) (hS : IsCompl (S : Set X) A)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    {π : EquivariantMap G
      (X × WithTrivialAction G (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) Z}
    (hs : Function.Surjective π.1) (hπ : ∀ a b, π.1 a = π.1 b ↔
      a = b ∨ (a.1 ∈ A ∨ a.2.out = v) ∧ (b.1 ∈ A ∨ b.2.out = v))
    {ι : EquivariantMap G (WithTrivialAction G PUnit) (Along (ContinuousMonoidHom.id G) Z)}
    (hι : ∀ x y, (ι.1 x).out = π.1 (y, WithTrivialAction.mk v)) :
    Nonempty ((trivialTwisting G S H).TwistedKDegree d ≃+
      ((trivialTwisting G Z H).pullbackClass (ContinuousMonoidHom.id G) ι 0).ker) := by
  let K := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  obtain ⟨e, he, hk⟩ := exists_isOpenEmbedding_sphere v
  let j : Suspended G S d → X × WithTrivialAction G K := fun y =>
    (y.1.1, WithTrivialAction.mk (e y.2.out))
  have hj : IsOpenEmbedding j :=
    (IsOpen.isOpenEmbedding_subtypeVal (hS.eq_compl ▸ hA.isOpen_compl)).prodMap he
  have hjW : ∀ y, ¬((j y).1 ∈ A ∨ (j y).2.out = v) := fun y h =>
    h.elim (Set.disjoint_left.1 hS.disjoint y.1.2)
      (show e y.2.out ∈ ({v}ᶜ : Set K) from hk ▸ ⟨_, rfl⟩)
  have hi : IsOpenEmbedding (π.1 ∘ j) := isOpenEmbedding_comp π.1.continuous hs
    π.1.continuous.isClosedMap hj fun x y h => ((hπ _ _).1 h).resolve_right fun h => hjW x h.2
  let σ := trivialTwisting G Z H
  let τ' := (σ.along (ContinuousMonoidHom.id G)).pullback ι
  let f : WithTrivialAction G PUnit → Z := fun x => (ι.1 x).out
  have hf : IsClosedEmbedding f := .of_continuous_injective_isClosedMap ι.1.continuous
    (fun _ _ _ => Subsingleton.elim _ _) ι.1.continuous.isClosedMap
  have hc : IsCompl (Set.range (π.1 ∘ j)) (Set.range f) := by
    refine IsCompl.of_eq (Set.eq_empty_iff_forall_notMem.2 ?_)
      (Set.eq_univ_iff_forall.2 fun z => ?_)
    · rintro _ ⟨⟨y, rfl⟩, x, hx⟩
      have h := ((hπ _ _).1 ((hι x y.1.1).symm.trans hx))
      exact h.elim (fun h => hjW y (.inr (congrArg (fun a => a.2.out) h.symm))) fun h => hjW y h.2
    · obtain ⟨y, rfl⟩ := hs z
      by_cases h : y.1 ∈ A ∨ y.2.out = v
      · exact .inr ⟨default, (hι default y.1).trans ((hπ _ _).2 (.inr ⟨.inr rfl, h⟩))⟩
      · rw [not_or] at h
        have h₁ : y.1 ∈ (S : Set X) := by
          rw [hS.eq_compl]
          exact h.1
        obtain ⟨u, hu⟩ : y.2.out ∈ Set.range e := hk ▸ h.2
        exact .inl ⟨(⟨y.1, h₁⟩, WithTrivialAction.mk u), congrArg π.1 (Prod.ext rfl hu)⟩
  have hb : IsBundleMap τ' σ f (fun q => q.1.2.out) :=
    ⟨continuous_snd.comp continuous_subtype_val, fun q => q.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩
  have hg : ∀ (g : G) (q : (trivialProjectiveRep G H).Frames S), (g • q).2 = q.2 := fun g q => by
    rw [smul_trivialTwisting]
  have hg' : ∀ (g : G) (q : (trivialProjectiveRep G H).Frames Z), (g • q).2 = q.2 := fun g q => by
    rw [smul_trivialTwisting]
  have hj : IsBundleMap ((trivialTwisting G S H).suspension d) σ (π.1 ∘ j)
      (fun q => (π.1 (j q.1.1), q.1.2.2)) :=
    isBundleMap_trivial hi.continuous (fun g y => π.2 g (j y))
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) (fun _ _ => rfl)
      fun g q => hg g q.1.2
  have hz : IsBundleMap σ σ (fun _ => f default) (fun q => (f default, q.2)) :=
    isBundleMap_trivial continuous_const (fun g _ => ι.2 g default) continuous_snd
      (fun _ _ => rfl) hg'
  have hr : IsBundleMap σ τ' (fun _ => default) (fun q =>
      ⟨(default, Along.mk _ (f default, q.2)), rfl⟩) :=
    ⟨(continuous_const.prodMk hz.continuous_map).subtype_mk _, fun _ => rfl, fun _ _ => rfl,
      fun g q => Subtype.ext (congrArg (Prod.mk default) (hz.map_smul g q))⟩
  have hF : ∀ q : (σ.along (ContinuousMonoidHom.id G)).PullbackFrames ι,
      (⟨(default, Along.mk _ (f default, q.1.2.out.2)), rfl⟩ :
        (σ.along (ContinuousMonoidHom.id G)).PullbackFrames ι) = q := by
    rintro ⟨⟨x, ⟨z, w⟩⟩, h⟩
    obtain rfl : f x = z := h
    rfl
  obtain ⟨E⟩ := exists_equiv_ker hb hj hf hi hc hr continuous_const.isProperMap hF 0
  let e₀ := FurtherNotions.TwistedDegree.evenDegreeEquiv ((trivialTwisting G S H).suspension d) 0
  exact ⟨e₀.symm.trans E⟩

end Quotient

end Supplements.TwistedDegree
