/-
Fundamental classes of closed manifolds: the proofs' version and the official one.
-/
import Canon.Lemmas.Export.LocalDegreeAbsolute
import Canon.Lemmas.Port.Manifold.FundamentalClass
import Canon.Lemmas.SingularHomology.PairAdditivity
import Canon.Lemmas.TopManifold.FundamentalClassClosed
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Fundamental classes of closed manifolds

`Port.IsFundamentalClass` asks that a class of `Hₙ(X; ℤ)` be, over each component of the closed
`n`-manifold `X`, a free generator of the top homology of the component plus a class of the
complement.  `Export.Manifold.IsFundamentalClass o` asks that a class induce at every point `x` the
generator `o x` of `Hₙ(X, X ∖ x; ℤ)` chosen by the orientation `o`.  So a class is a fundamental
class in the first sense exactly when it is one in the second sense for some orientation.

## Main results

* `isFundamentalClass_iff`: the two notions agree.
* `bijective_smul_atPoint_iff`: on a closed connected manifold, a class is a free generator of the
  top homology exactly when its image at a point is a free generator.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

noncomputable section

namespace Published3.Links.FundamentalClass

variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homomorphism of homology induced by a continuous map. -/
def push (n : ℕ) (f : C(X, Y)) :
    (singularChainComplexB ℤ X).homology n →ₗ[ℤ] (singularChainComplexB ℤ Y).homology n :=
  (HomologicalComplex.homologyMap (singularChainMap ℤ f) n).hom

/-- The induced homomorphisms compose. -/
theorem push_push {Z : Type} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y))
    (a : (singularChainComplexB ℤ X).homology n) :
    push n g (push n f a) = push n (g.comp f) a := by
  simp only [push, singularChainMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- The identity map induces the identity. -/
theorem push_id (a : (singularChainComplexB ℤ X).homology n) :
    push n (ContinuousMap.id X) a = a := by
  simp only [push, singularChainMap_id, HomologicalComplex.homologyMap_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- The image of a class of `Hₙ(X)` in the local homology `Hₙ(X, X ∖ x)`. -/
def atPoint (n : ℕ) (x : X) :
    (singularChainComplexB ℤ X).homology n →ₗ[ℤ] homologyAlong ℤ ({x} : Set X) n :=
  (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) n).hom ∘ₗ (Export.toAlong n X).hom

/-- An injective map carries the local classes to the local classes. -/
theorem atPoint_map (f : C(X, Y)) (hf : Function.Injective f) (x : X)
    (a : (singularChainComplexB ℤ X).homology n) :
    atPoint n (f x) (push n f a) =
      (homologyAlong.map ℤ f f.continuous hf x n).hom (atPoint n x a) := by
  have hm : MapsTo f (univ : Set X)ᶜ (univ : Set Y)ᶜ := fun y hy => absurd (mem_univ y) hy
  refine (congrArg (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ (f x))) n).hom
    (Export.toAlong_natural f hm a)).symm.trans ?_
  exact relativeHomology.map_map_eq_map_map ℤ f (ContinuousMap.id Y) (ContinuousMap.id X) f rfl
    _ _ _ _ _ _ _ _ _ _ _ _ n (Export.toAlong n X a)

/-- A class carried by a subspace vanishes at the points off the subspace. -/
theorem atPoint_map_of_notMem_range (f : C(X, Y)) {y : Y} (hy : y ∉ range f)
    (a : (singularChainComplexB ℤ X).homology n) :
    atPoint n y (push n f a) = 0 := by
  have hm : MapsTo f (univ : Set X)ᶜ (univ : Set Y)ᶜ := fun y hy => absurd (mem_univ y) hy
  refine (congrArg (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ y)) n).hom
    (Export.toAlong_natural f hm a)).symm.trans ?_
  have h := relativeHomology.map_map_eq_map_map ℤ f (ContinuousMap.id Y) (ContinuousMap.id X) f rfl
    (subset_univ (univ : Set X)ᶜ) (subset_univ (univ : Set Y)ᶜ) (subset_univ (univ : Set X))
    (subset_univ ({y}ᶜ : Set Y)) (mapsTo_univ _ _) hm (mapsTo_univ _ _)
    (fun _ hz => absurd (mem_univ _) hz) (mapsTo_univ _ _) (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun x _ hx => hy ⟨x, hx⟩) n (Export.toAlong n X a)
  refine h.trans ?_
  have := relativeHomology.subsingleton_of_subset ℤ (subset_univ (univ : Set X)) subset_rfl n
  exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

/-- The local class, computed through the subspace of all points. -/
theorem atPoint_eq (x : X) (a : (singularChainComplexB ℤ X).homology n) :
    atPoint n x a = (relativeHomology.fromAbsolute ℤ (univ : Set X) ({x}ᶜ : Set X)
      (subset_univ _) n).hom (push n (Export.intoUniv X) a) :=
  congrArg (fun φ => φ.hom (push n (Export.intoUniv X) a))
    (relativeHomology.fromAbsolute_comp_map_id ℤ (subset_univ (univ : Set X)ᶜ)
      (subset_univ ({x}ᶜ : Set X)) (mapsTo_univ _ _)
      (fun _ hy => compl_subset_compl.2 (singleton_subset_iff.2 (mem_univ x)) hy) n)

/-- The homology of a space is that of its subspace of all points. -/
theorem bijective_intoUniv (n : ℕ) (X : Type) [TopologicalSpace X] : 
    Function.Bijective (push n (Export.intoUniv X)) := by
  have e : IsIso (TopCat.ofHom (Export.intoUniv X)) :=
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of ↥(univ : Set X))
      (Homeomorph.Set.univ X).symm).isIso_hom
  have : IsIso (singularChainMap ℤ (Export.intoUniv X)) := Functor.map_isIso _ _
  exact ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (singularChainMap ℤ (Export.intoUniv X)) n)

/-- On a closed connected manifold of positive dimension a top class is determined by its image
at one point. -/
theorem injective_atPoint [CompactSpace X] [ConnectedSpace X] [NeZero n]
    (hX : IsTopologicalManifold n X) (x : X) : Function.Injective (atPoint n x) := by
  have := hX.2.1
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  refine (bijective_intoUniv n X).1 ((eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ
    (fun y => ?_) x _ ((atPoint_eq x a).symm.trans ha)).trans (map_zero _).symm)
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart y
  exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩

/-- In a group with a free generator, the free generators are the elements whose multiples are
all the elements. -/
theorem span_eq_top_iff {M : ModuleCat.{0} ℤ} {u : M} (hu : Function.Bijective fun r : ℤ => r • u)
    (a : M) : Submodule.span ℤ {a} = ⊤ ↔ Function.Bijective fun r : ℤ => r • a := by
  have h := fun b : M => congrArg Function.Bijective
    (funext fun r : ℤ => int_smul_eq_zsmul M.isModule r b)
  exact (span_singleton_eq_top_iff_bijective_smul ((h u).mpr hu) a).trans (iff_of_eq (h a))

/-- The local homology of a manifold without boundary has a free generator at every point. -/
theorem exists_bijective_smul [T2Space X] {x : X}
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) (hx : x ∈ e.source) :
    ∃ u : homologyAlong ℤ ({x} : Set X) n, Function.Bijective fun r : ℤ => r • u := by
  obtain ⟨u, hu⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e hx
    finrank_euclideanSpace_fin
  exact ⟨u, (congrArg Function.Bijective
    (funext fun r : ℤ => int_smul_eq_zsmul (ModuleCat.isModule _) r u)).mp hu⟩

/-- A bijective homomorphism carries free generators to free generators, and back. -/
theorem bijective_smul_iff {M N : ModuleCat.{0} ℤ} {f : M →ₗ[ℤ] N} (hf : Function.Bijective f)
    (a : M) : (Function.Bijective fun r : ℤ => r • f a) ↔ Function.Bijective fun r : ℤ => r • a :=
  Port.bijective_zsmul_map (f := f.toAddMonoidHom) hf

/-- Free generators with a common positive multiple are equal. -/
theorem eq_of_smul_eq_smul {M : Type} [AddCommGroup M] {u w : M}
    (hu : Function.Bijective fun r : ℤ => r • u) (hw : Function.Bijective fun r : ℤ => r • w)
    {k l : ℤ} (hk : 0 < k) (hl : 0 < l) (h : k • u = l • w) : u = w := by
  obtain ⟨r, rfl⟩ := hw.2 u
  obtain ⟨s, hs⟩ := hu.2 w
  have h1 : s * r = 1 := hw.1 (by simpa [mul_zsmul] using hs)
  have h2 : k * r = l := hw.1 (by simpa [mul_zsmul] using h)
  have h3 : 0 < r := (mul_pos_iff_of_pos_left hk).1 (h2 ▸ hl)
  simp [Int.eq_one_of_mul_eq_one_left h3.le h1]

/-- On a closed connected manifold of positive dimension a free generator of the top homology
induces a free generator at every point. -/
theorem bijective_smul_atPoint_succ [CompactSpace X] [ConnectedSpace X] {m : ℕ}
    (hX : IsTopologicalManifold (m + 1) X)
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1))),
      x ∈ e.source)
    {a : (singularChainComplexB ℤ X).homology (m + 1)}
    (ha : Function.Bijective fun r : ℤ => r • a) (x : X) :
    Function.Bijective fun r : ℤ => r • atPoint (m + 1) x a := by
  have := hX.2.1
  have hinj := injective_atPoint hX
  choose e he using hchart
  choose g hg using fun x => exists_bijective_smul (e x) (he x)
  -- the image at a point is a positive multiple of a generator
  have hk : ∀ x, ∃ (k : ℤ) (u : homologyAlong ℤ ({x} : Set X) (m + 1)), 0 < k ∧
      (Function.Bijective fun r : ℤ => r • u) ∧ atPoint (m + 1) x a = k • u := by
    intro x
    obtain ⟨k, hk⟩ := (hg x).2 (atPoint (m + 1) x a)
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h0 : a = 0 := hinj x (hk.symm.trans ((zero_zsmul _).trans (map_zero _).symm))
      exact one_ne_zero (ha.1 (show (1 : ℤ) • a = (0 : ℤ) • a by rw [h0, zsmul_zero, zsmul_zero]))
    rcases lt_or_gt_of_ne hk0 with h | h
    · refine ⟨-k, -g x, neg_pos.2 h, ?_, hk.symm.trans (by simp)⟩
      exact (Port.bijective_zsmul_map (f := -AddMonoidHom.id _) neg_involutive.bijective).2 (hg x)
    · exact ⟨k, g x, h, hg x, hk.symm⟩
  choose k u hk0 hu hku using hk
  -- these generators form an orientation
  have hloc : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ z : homologyAlong ℤ U (m + 1),
      ∀ y (hy : y ∈ U),
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) (m + 1)).hom z = u y := by
    intro x
    obtain ⟨A, hA, -, hiso⟩ := homologyAlong.exists_mem_nhds_subset_isIso_restrict ℤ (e x) (he x)
      (W := univ) Filter.univ_mem
    have hbij : ∀ {y : X} (hy : y ∈ A), Function.Bijective
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) (m + 1)).hom := fun hy =>
      have := hiso _ hy (m + 1)
      ConcreteCategory.bijective_of_isIso _
    have hxA := mem_of_mem_nhds hA
    obtain ⟨z, hz⟩ := (hbij hxA).2 (u x)
    have haz : (homologyAlong.restrict ℤ (subset_univ A) (m + 1)).hom
        ((Export.toAlong (m + 1) X).hom a) = k x • z := by
      apply (hbij hxA).1
      rw [homologyAlong.restrict_restrict, map_zsmul, hz]
      exact hku x
    have key : ∀ y (hy : y ∈ A),
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) (m + 1)).hom z = u y := by
      intro y hy
      have h1 : k y • u y =
          k x • (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) (m + 1)).hom z := by
        rw [← map_zsmul, ← haz, homologyAlong.restrict_restrict]
        exact (hku y).symm
      exact (eq_of_smul_eq_smul (hu y) ((bijective_smul_iff (hbij hy) z).2
        ((bijective_smul_iff (hbij hxA) z).1 (by rw [hz]; exact hu x))) (hk0 y) (hk0 x) h1).symm
    exact ⟨interior A, isOpen_interior, mem_interior_iff_mem_nhds.2 hA,
      (homologyAlong.restrict ℤ interior_subset (m + 1)).hom z, fun y hy =>
        (homologyAlong.restrict_restrict ℤ _ _ _ _).trans (key y (interior_subset hy))⟩
  let o : ROrientation ℤ (m + 1) X :=
    { toFun := fun x => ⟨u x, (span_eq_top_iff (hu x) _).2 (hu x)⟩
      locally_consistent := fun x => by
        obtain ⟨U, hU, hxU, z, hz⟩ := hloc x
        refine ⟨U, hU, hxU, z, fun y hy => ?_, hz⟩
        rw [hz y hy]
        exact (span_eq_top_iff (hu y) _).2 (hu y) }
  -- so they are the images of one class, of which `a` is a multiple
  obtain ⟨c, hc⟩ := exists_homologyAlong_univ_restrict_eq hX o
  obtain ⟨c, rfl⟩ := (Export.bijective_toAlong (m + 1) X).2 c
  have hac : a = k x • c := hinj x (by
    rw [map_zsmul, hku x]
    exact congrArg (k x • ·) (hc x).symm)
  obtain ⟨r, hr⟩ := ha.2 c
  have h1 : k x * r = 1 := ha.1 ((mul_zsmul a (k x) r).trans
    ((congrArg (k x • ·) hr).trans (hac.symm.trans (one_zsmul a).symm)))
  rw [hku x, Int.eq_one_of_mul_eq_one_right (hk0 x).le h1, one_zsmul]
  exact hu x

/-- On a closed connected manifold a class of the top homology is a free generator exactly when
its image at a point is one. -/
theorem bijective_smul_atPoint_iff [CompactSpace X] [ConnectedSpace X]
    (hX : IsTopologicalManifold n X)
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (a : (singularChainComplexB ℤ X).homology n) (x : X) :
    (Function.Bijective fun r : ℤ => r • atPoint n x a) ↔
      Function.Bijective fun r : ℤ => r • a := by
  cases n with
  | zero =>
    have := hX.discreteTopology
    have := PreconnectedSpace.trivial_of_discrete (X := X)
    have hr : ∀ (A : Set X) (h : A ⊆ univ), A = univ →
        Function.Bijective (homologyAlong.restrict ℤ h 0).hom := by
      rintro _ _ rfl
      rw [homologyAlong.restrict_self]
      exact Function.bijective_id
    exact bijective_smul_iff (f := atPoint 0 x) ((hr {x} (subset_univ _)
      (Subsingleton.eq_univ_of_nonempty (singleton_nonempty x))).comp
        (Export.bijective_toAlong 0 X)) a
  | succ m =>
    refine ⟨fun h => ⟨fun r s hrs => h.1 ?_, fun c => ?_⟩, fun h =>
      bijective_smul_atPoint_succ hX hchart h x⟩
    · exact (map_zsmul (atPoint (m + 1) x) r a).symm.trans
        ((congrArg (atPoint (m + 1) x) hrs).trans (map_zsmul (atPoint (m + 1) x) s a))
    · obtain ⟨r, hr⟩ := h.2 (atPoint (m + 1) x c)
      exact ⟨r, injective_atPoint hX x ((map_zsmul (atPoint (m + 1) x) r a).trans hr)⟩

/-- A homomorphism on a direct sum of two summands. -/
theorem toModule_bool {M : Bool → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] {N : Type}
    [AddCommGroup N] [Module ℤ N] (φ : ∀ i, M i →ₗ[ℤ] N) (c : DirectSum Bool M) :
    DirectSum.toModule ℤ Bool N φ c = φ true (c true) + φ false (c false) := by
  induction c using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    refine (DirectSum.toModule_lof ℤ i y).trans ?_
    cases i <;> simp [DirectSum.of_apply]
  | add c d hc hd =>
    simp only [map_add, hc, hd, DirectSum.add_apply]
    abel

/-- Every class of a space that is the union of two disjoint open pieces is a sum of classes of the
pieces. -/
theorem exists_push_add_push_eq (W : Bool → Set X) (hW : ∀ x, x ∈ ⋃ j, W j)
    (hdisj : Pairwise (Function.onFun Disjoint W)) (hopen : ∀ i, IsOpen (W i))
    (g : (singularChainComplexB ℤ X).homology n) :
    ∃ a b, push n (⟨Subtype.val, continuous_subtype_val⟩ : C(W true, X)) a +
      push n (⟨Subtype.val, continuous_subtype_val⟩ : C(W false, X)) b = g := by
  let f : C(X, ↥(⋃ j, W j)) := ⟨fun x => ⟨x, hW x⟩, continuous_id.subtype_mk _⟩
  let v : C(↥(⋃ j, W j), X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨c, hc⟩ := (bijective_toModule_homologyMap_iUnion ℤ W hdisj
    (fun i => ⟨W i, hopen i, inter_eq_left.2 (subset_iUnion W i)⟩) n).2 (push n f g)
  have h := congrArg (push n v) ((toModule_bool _ c).symm.trans hc)
  rw [map_add, push_push, show v.comp f = ContinuousMap.id X from rfl, push_id] at h
  refine ⟨c true, c false, Eq.trans (congrArg₂ (· + ·) ?_ ?_) h⟩
  · exact (push_push v (restrictPair (ContinuousMap.id X) _) (c true)).symm
  · exact (push_push v (restrictPair (ContinuousMap.id X) _) (c false)).symm

/-- Every class of a space is the sum of a class carried by an open and closed subset and a class
carried by its complement. -/
theorem exists_push_add_push_compl_eq {U : Set X} (hU : IsClopen U)
    (g : (singularChainComplexB ℤ X).homology n) :
    ∃ a b, push n (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a +
      push n (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Uᶜ, X)) b = g := by
  refine exists_push_add_push_eq (fun b => cond b U Uᶜ) (fun x => mem_iUnion.2 ?_) ?_ ?_ g
  · by_cases hx : x ∈ U
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  · rintro (_ | _) (_ | _) h
    exacts [absurd rfl h, disjoint_compl_left, disjoint_compl_right, absurd rfl h]
  · rintro (_ | _)
    exacts [hU.compl.isOpen, hU.isOpen]

/-- Homology with coefficients in `ℤ` is homology with coefficients in the lifted copy of `ℤ`. -/
def coefficientEquiv (n : ℕ) (X : Type) [TopologicalSpace X] : Port.singularHomology n X ≃ₗ[ℤ]
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) :=
  singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
    (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm n X

/-- The change of coefficients respects the induced homomorphisms. -/
theorem coefficientEquiv_map (f : C(X, Y)) (a : Port.singularHomology n X) :
    coefficientEquiv n Y (Port.singularHomologyMap n f a) = push n f (coefficientEquiv n X a) :=
  congrArg (fun φ => φ.hom a) (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
    (ULift.moduleEquiv.{0}.symm.toModuleIso (X₁ := ModuleCat.of ℤ ℤ)).hom).naturality
      (TopCat.ofHom f))

/-- On a closed manifold, a sum of a class of a component and a class of its complement induces a
free generator at a point of the component exactly when the first class is a free generator. -/
theorem bijective_smul_atPoint_add_iff [CompactSpace X] (hX : IsTopologicalManifold n X)
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {x : X} (hC : IsClopen (connectedComponent x)) (a b) :
    (Function.Bijective fun r : ℤ => r • atPoint n x
        (push n (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponent x, X)) a +
          push n (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent x)ᶜ, X)) b)) ↔
      Function.Bijective fun r : ℤ => r • a := by
  have := hX.t2Space
  have : CompactSpace (connectedComponent x) := isCompact_iff_compactSpace.1 hC.isClosed.isCompact
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hi := hC.isOpen.isOpenEmbedding_subtypeVal
  have hb : atPoint n x
      (push n (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent x)ᶜ, X)) b) = 0 :=
    atPoint_map_of_notMem_range _ (fun ⟨y, hy⟩ => y.2 (by
      rw [show (y : X) = x from hy]
      exact mem_connectedComponent)) b
  rw [map_add, hb, add_zero]
  have ha := atPoint_map (n := n)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponent x, X)) hi.injective
    ⟨x, mem_connectedComponent⟩ a
  refine (iff_of_eq (congrArg (fun c : homologyAlong ℤ ({x} : Set X) n =>
    Function.Bijective fun r : ℤ => r • c) ha)).trans ?_
  refine (bijective_smul_iff (homologyAlong.bijective_map ℤ Subtype.val hi
    ⟨x, mem_connectedComponent⟩ n) _).trans ?_
  refine bijective_smul_atPoint_iff (hX.of_isOpen hC.isOpen) (fun y => ?_) a _
  obtain ⟨e, he⟩ := hchart y
  refine ⟨e.subtypeRestr (s := ⟨connectedComponent x, hC.isOpen⟩) ⟨y⟩, ?_⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact he

/-- **Fundamental classes agree.**  A class of the top homology of a closed manifold is a
fundamental class in the sense of components exactly when it is the fundamental class of an
orientation. -/
theorem isFundamentalClass_iff (hX : Port.IsClosedTopologicalManifold n X)
    (g : Port.singularHomology n X) :
    Port.IsFundamentalClass n X g ↔
      ∃ o : ROrientation ℤ n X, Export.Manifold.IsFundamentalClass o (coefficientEquiv n X g) := by
  have := hX.compactSpace
  have := hX.t2Space
  have := hX.secondCountable
  have hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source :=
    fun x => hX.interior_eq_univ.ge (mem_univ x)
  have hM : IsTopologicalManifold n X := ⟨inferInstance, inferInstance, fun x => .inl (hchart x)⟩
  have hC : ∀ x : X, IsClopen (connectedComponent x) := fun x =>
    ⟨isClosed_connectedComponent, by
      cases n with
      | zero =>
        have := hM.discreteTopology
        exact isOpen_discrete _
      | succ m =>
        have := hM.locallyPathConnectedSpace
        exact isOpen_connectedComponent⟩
  constructor
  · rintro ⟨-, h⟩
    have hg : ∀ x, Function.Bijective fun r : ℤ => r • atPoint n x (coefficientEquiv n X g) := by
      intro x
      obtain ⟨a, b, rfl, ha⟩ := h x
      rw [map_add, coefficientEquiv_map, coefficientEquiv_map]
      exact (bijective_smul_atPoint_add_iff hM hchart (hC x) _ _).2
        ((bijective_smul_iff (coefficientEquiv n _).bijective a).2 ha)
    refine ⟨⟨fun x => ⟨_, (span_eq_top_iff (hg x) _).2 (hg x)⟩, fun x =>
      ⟨univ, isOpen_univ, mem_univ x, Export.toAlong n X (coefficientEquiv n X g),
        fun y _ => (span_eq_top_iff (hg y) _).2 (hg y), fun y _ => rfl⟩⟩,
      (Export.isFundamentalClass_iff_restrict _ _).2 fun x => rfl⟩
  · rintro ⟨o, ho⟩
    refine ⟨hX, fun x => ?_⟩
    obtain ⟨a, b, hab⟩ := exists_push_add_push_compl_eq (hC x) (coefficientEquiv n X g)
    obtain ⟨a, rfl⟩ := (coefficientEquiv n _).surjective a
    obtain ⟨b, rfl⟩ := (coefficientEquiv n _).surjective b
    refine ⟨a, b, (coefficientEquiv n X).injective ?_, ?_⟩
    · rw [map_add, coefficientEquiv_map, coefficientEquiv_map]
      exact hab
    · obtain ⟨e, he⟩ := hchart x
      obtain ⟨u, hu⟩ := exists_bijective_smul e he
      refine (bijective_smul_iff (coefficientEquiv n _).bijective a).1
        ((bijective_smul_atPoint_add_iff hM hchart (hC x) _ (coefficientEquiv n _ b)).1 ?_)
      have hx : atPoint n x (coefficientEquiv n X g) = (o.toFun x).val :=
        (Export.isFundamentalClass_iff_restrict o _).1 ho x
      refine (iff_of_eq (congrArg (fun c => Function.Bijective fun r : ℤ => r • c)
        ((congrArg (atPoint n x) hab).trans hx))).2 ?_
      exact (span_eq_top_iff hu _).1 (o.toFun x).span_eq_top

end Published3.Links.FundamentalClass

end
