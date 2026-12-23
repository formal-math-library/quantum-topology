/-
The spaces that are made of the pieces of a tree are unique up to homeomorphism.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Code
import Canon.Lemmas.Topology.GluedSpace

/-!
# Uniqueness and existence of the spaces of a tree of pieces

A space made of the pieces of a rooted tree is determined by the tree, together with the coordinates
of its boundary torus.  It is glued from two closed parts along a common closed subspace: the pair
of pants times the circle, and the disjoint union of the spaces of the two subtrees.  Such a space
is the quotient `GluedSpace` of the disjoint union, which depends on the pieces and the seam only.

## Main definitions

* `GraphManifold.Gluing.homeo`: the homeomorphism of the torus that a gluing gives.
* `GraphManifold.IsGluedAlong`: spaces glued from two closed subspaces along a seam.

## Main results

* `GraphManifold.Code.Realises.exists_homeomorph`,
  `GraphManifold.ClosedCode.Realises.nonempty_homeomorph`: uniqueness.
* `GraphManifold.Code.Realises.congr`, `GraphManifold.ClosedCode.Realises.congr`: invariance under
  homeomorphisms.
* `GraphManifold.ClosedCode.Realises.exists_embeddings`: a space of a closed tree is glued from any
  spaces of its halves.
* `GraphManifold.Code.exists_realises`, `GraphManifold.ClosedCode.exists_realises`: existence.
* `GraphManifold.Code.Realises.compact`,
  `GraphManifold.ClosedCode.Realises.t2Space_and_compactSpace`: the spaces are compact and
  Hausdorff.
-/

open Topology Manifold3 Set Metric

noncomputable section

universe u v

namespace FurtherProofs.GraphManifold

/-! ### The boundary tori of the pair of pants times the circle -/

/-- The pair of pants is compact. -/
instance compactSpace_pants : CompactSpace (holedAnnulus 1) :=
  isCompact_iff_compactSpace.1 (((isCompact_closedBall (0 : ℂ) _).diff isOpen_ball).diff
    (isOpen_iUnion fun _ => isOpen_ball))

/-- The boundary circles of the pair of pants are continuous. -/
theorem continuous_pantsCircle (i : Fin 3) : Continuous (boundaryCircle 1 i) := by
  have h : Continuous fun u : Circle => ((u⁻¹ : Circle) : ℂ) :=
    continuous_subtype_val.comp continuous_inv
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
  · exact (continuous_const.mul continuous_subtype_val).subtype_mk _
  · exact (continuous_const.mul h).subtype_mk _
  · exact (continuous_const.add (continuous_const.mul h)).subtype_mk _

/-- The boundary circles of the pair of pants are simple. -/
theorem injective_pantsCircle (i : Fin 3) : Function.Injective (boundaryCircle 1 i) := by
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
  · intro u v h
    exact Circle.ext (mul_left_cancel₀ (by norm_num) (congrArg Subtype.val h))
  · intro u v h
    exact inv_injective (Circle.ext (mul_left_cancel₀ (by norm_num) (congrArg Subtype.val h)))
  · intro u v h
    refine inv_injective (Circle.ext (mul_left_cancel₀ ?_
      (add_left_cancel (congrArg Subtype.val h))))
    simp

/-- The boundary circles of the pair of pants are disjoint. -/
theorem pantsCircle_ne {i j : Fin 3} (hij : i ≠ j) (u v : Circle) :
    boundaryCircle 1 i u ≠ boundaryCircle 1 j v := by
  have h0 (u : Circle) : ‖(boundaryCircle 1 0 u : ℂ)‖ = 2 := by
    change ‖((2 : ℝ) : ℂ) * (u : ℂ)‖ = 2
    rw [norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  have h1 (u : Circle) : ‖(boundaryCircle 1 1 u : ℂ)‖ = 1 / 4 := by
    change ‖((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ)‖ = 1 / 4
    rw [norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  have h2 (u : Circle) :
      1 / 2 ≤ ‖(boundaryCircle 1 2 u : ℂ)‖ ∧ ‖(boundaryCircle 1 2 u : ℂ)‖ ≤ 1 := by
    change 1 / 2 ≤ ‖holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ)‖ ∧
      ‖holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ)‖ ≤ 1
    have h3 : ‖((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ)‖ = 1 / 4 := by
      rw [norm_mul, Circle.norm_coe, Complex.norm_real]
      norm_num
    have h4 := norm_holeCentre_bounds 1 0
    have h5 := norm_add_le (holeCentre 1 0) (((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ))
    have h6 := norm_sub_le_norm_add (holeCentre 1 0)
      (((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ))
    rw [h3] at h5 h6
    norm_num at h4
    exact ⟨by linarith, by linarith⟩
  intro h
  have h' : ‖(boundaryCircle 1 i u : ℂ)‖ = ‖(boundaryCircle 1 j v : ℂ)‖ := by rw [h]
  have h2u := h2 u
  have h2v := h2 v
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h' hij
  · exact hij rfl
  · rw [h0, h1] at h'
    norm_num at h'
  · rw [h0] at h'
    linarith
  · rw [h0, h1] at h'
    norm_num at h'
  · exact hij rfl
  · rw [h1] at h'
    linarith
  · rw [h0] at h'
    linarith
  · rw [h1] at h'
    linarith
  · exact hij rfl

/-- The boundary tori of the pair of pants times the circle are closed subspaces. -/
theorem isClosedEmbedding_pantsTorus (i : Fin 3) : IsClosedEmbedding (pantsTorus i) := by
  refine Continuous.isClosedEmbedding ?_ ?_
  · exact ((continuous_pantsCircle i).comp continuous_fst).prodMk continuous_snd
  · intro x y h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (injective_pantsCircle i h1) h2

/-- The homeomorphism of the torus that a gluing gives. -/
def Gluing.homeo (A : Gluing) : Circle × Circle ≃ₜ Circle × Circle :=
  Torus.monomialHomeo (A.1.nonsingInvUnit (by rw [A.2]; exact isUnit_one.neg))

/-- The homeomorphism of a gluing is the monomial map of its matrix. -/
theorem Gluing.homeo_apply (A : Gluing) (x : Circle × Circle) :
    A.homeo x = Torus.monomialMap A.1 x := rfl

/-! ### Spaces glued from two pieces -/

section Gluing

variable {A B N Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]

/-- The space `Y` is the union of closed copies of `A` and `B`, embedded by `f` and `g`, which meet
exactly in the points `f (a y) = g (b y)`. -/
structure IsGluedAlong (f : A → Y) (g : B → Y) (a : N → A) (b : N → B) : Prop where
  /-- The first piece is a closed subspace. -/
  left : IsClosedEmbedding f
  /-- The second piece is a closed subspace. -/
  right : IsClosedEmbedding g
  /-- The pieces cover the space. -/
  cover : range f ∪ range g = univ
  /-- The pieces meet in the seam. -/
  eq_iff : ∀ x z, f x = g z ↔ ∃ y, x = a y ∧ z = b y

/-- A space glued from two pieces is the quotient of their disjoint union. -/
theorem IsGluedAlong.exists_homeomorph_gluedSpace {f : A → Y} {g : B → Y} {a : N → A} {b : N → B}
    (h : IsGluedAlong f g a b) : ∃ e : GluedSpace a b ≃ₜ Y,
      (∀ x, e (GluedSpace.inl a b x) = f x) ∧ ∀ z, e (GluedSpace.inr a b z) = g z := by
  have h1 (y : N) : f (a y) = g (b y) := (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  refine ⟨(Equiv.ofBijective (GluedSpace.desc f g h1) ⟨GluedSpace.desc_injective h1
    h.left.injective h.right.injective fun x z => (h.eq_iff x z).1,
    GluedSpace.desc_surjective h1 h.cover⟩).toHomeomorphOfContinuousClosed
    (GluedSpace.continuous_desc h1 h.left.continuous h.right.continuous) fun C hC => ?_,
    fun x => rfl, fun z => rfl⟩
  have h2 : GluedSpace.desc f g h1 '' C =
      f '' (GluedSpace.inl a b ⁻¹' C) ∪ g '' (GluedSpace.inr a b ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact .inl ⟨p, hx, rfl⟩
      · exact .inr ⟨q, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨_, hx, rfl⟩
      · exact ⟨_, hx, rfl⟩
  change IsClosed (GluedSpace.desc f g h1 '' C)
  rw [h2]
  exact (h.left.isClosedMap _ (hC.preimage GluedSpace.continuous_inl)).union
    (h.right.isClosedMap _ (hC.preimage GluedSpace.continuous_inr))

/-- Two spaces glued from homeomorphic pieces along corresponding seams are homeomorphic. -/
theorem IsGluedAlong.exists_homeomorph {A' B' Y' : Type*} [TopologicalSpace A']
    [TopologicalSpace B'] [TopologicalSpace Y'] {f : A → Y} {g : B → Y} {a : N → A} {b : N → B}
    (h : IsGluedAlong f g a b) {f' : A' → Y'} {g' : B' → Y'} {a' : N → A'} {b' : N → B'}
    (h' : IsGluedAlong f' g' a' b') (eA : A ≃ₜ A') (eB : B ≃ₜ B') (ha : ∀ y, eA (a y) = a' y)
    (hb : ∀ y, eB (b y) = b' y) :
    ∃ e : Y ≃ₜ Y', (∀ x, e (f x) = f' (eA x)) ∧ ∀ z, e (g z) = g' (eB z) := by
  obtain ⟨u, hu1, hu2⟩ := h.exists_homeomorph_gluedSpace
  obtain ⟨v, hv1, hv2⟩ := h'.exists_homeomorph_gluedSpace
  refine ⟨u.symm.trans ((GluedSpace.congr eA eB (fun y => ⟨y, ha y, hb y⟩) fun y => ⟨y, by
    rw [← ha, Homeomorph.symm_apply_apply], by rw [← hb, Homeomorph.symm_apply_apply]⟩).trans v),
    fun x => ?_, fun z => ?_⟩
  · rw [← hu1, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact hv1 _
  · rw [← hu2, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact hv2 _

/-- Two spaces glued along a common closed subspace are glued in the sense of `IsGluedAlong`. -/
theorem isGluedAlong_gluedSpace [TopologicalSpace N] {a : N → A} {b : N → B}
    (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b) :
    IsGluedAlong (GluedSpace.inl a b) (GluedSpace.inr a b) a b where
  left := GluedSpace.isClosedEmbedding_inl ha hb
  right := GluedSpace.isClosedEmbedding_inr ha hb
  cover := eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp
    (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩) fun ⟨p, hp⟩ => ⟨p, hp.symm⟩
  eq_iff _ _ := GluedSpace.inl_eq_inr_iff ha.injective hb.injective

end Gluing

/-! ### Transport along homeomorphisms -/

/-- The image of an attached part under a homeomorphism is attached. -/
theorem IsAttached.congr {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {j : holedAnnulus 1 × Circle → M} {i : Fin 3} {A : Gluing} {K : Set M} {f : Circle × Circle → K}
    (h : IsAttached j i A K f) (e : M ≃ₜ N) :
    IsAttached (e ∘ j) i A (e '' K) (e.image K ∘ f) where
  isClosed := e.isClosedMap _ h.isClosed
  range_inter_eq := by
    rw [range_comp, ← image_inter e.injective, h.range_inter_eq, ← range_comp]
    rfl
  apply_eq x := congrArg e (h.apply_eq x)

/-- A space homeomorphic to one that is made of the pieces of a tree is so, too. -/
theorem Code.Realises.congr {c : Code} {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] {φ : Circle × Circle → M} (hM : c.Realises M φ) (e : M ≃ₜ N) :
    c.Realises N (e ∘ φ) := by
  induction c generalizing M N φ with
  | solid =>
    obtain ⟨e₀, h⟩ := hM
    exact ⟨e₀.trans e, fun z w => congrArg e (h z w)⟩
  | node A s B t ihs iht =>
    obtain ⟨j, K, L, f, g, hj, hK, hs, hL, ht, hKL, hcov, rfl⟩ := hM
    refine ⟨e ∘ j, e '' K, e '' L, e.image K ∘ f, e.image L ∘ g, e.isClosedEmbedding.comp hj,
      hK.congr e, ihs hs (e.image K), hL.congr e, iht ht (e.image L),
      (disjoint_image_iff e.injective).2 hKL, ?_, rfl⟩
    rw [range_comp, ← image_union, ← image_union, hcov, image_univ, e.surjective.range_eq]

/-- A space homeomorphic to one that is made of the pieces of a closed tree is so, too. -/
theorem ClosedCode.Realises.congr {c : ClosedCode} {Y : Type u} {Z : Type v} [TopologicalSpace Y]
    [TopologicalSpace Z] (hY : c.Realises Y) (e : Y ≃ₜ Z) : c.Realises Z := by
  obtain ⟨K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ := hY
  refine ⟨e '' K, e '' L, e.image K ∘ f, e.image L ∘ g, e.isClosedMap _ hK, e.isClosedMap _ hL,
    hf.congr _, hg.congr _, ?_, ?_, fun x => congrArg e (hfg x)⟩
  · rw [← image_union, hcov, image_univ, e.surjective.range_eq]
  · rw [← image_inter e.injective, hKL, ← range_comp]
    rfl

/-! ### Uniqueness -/

/-- The seam of a node in the pair of pants times the circle: the two tori to which subtrees are
attached. -/
def nodeSeam (A B : Gluing) : (Circle × Circle) ⊕ (Circle × Circle) → holedAnnulus 1 × Circle :=
  Sum.elim (pantsTorus 1 ∘ A.homeo) (pantsTorus 2 ∘ B.homeo)

/-- A space made of the pieces of a node is glued from the pair of pants times the circle and the
disjoint union of the spaces of the subtrees. -/
theorem isGluedAlong_of_isAttached {M : Type u} [TopologicalSpace M] {A B : Gluing}
    {j : holedAnnulus 1 × Circle → M} {K L : Set M} {f : Circle × Circle → K}
    {g : Circle × Circle → L} (hj : IsClosedEmbedding j) (hK : IsAttached j 1 A K f)
    (hL : IsAttached j 2 B L g) (hKL : Disjoint K L) (hcov : range j ∪ K ∪ L = univ) :
    IsGluedAlong j (Sum.elim ((↑) : K → M) ((↑) : L → M)) (nodeSeam A B) (Sum.map f g) := by
  have key {i : Fin 3} {A : Gluing} {K : Set M} {f : Circle × Circle → K} (h : IsAttached j i A K f)
      (x : holedAnnulus 1 × Circle) (k : K) :
      j x = k ↔ ∃ y, x = pantsTorus i (A.homeo y) ∧ k = f y := by
    constructor
    · intro hx
      have h1 : j x ∈ range j ∩ K := ⟨⟨x, rfl⟩, hx ▸ k.2⟩
      rw [h.range_inter_eq] at h1
      obtain ⟨w, hw⟩ := h1
      obtain ⟨y, rfl⟩ := A.homeo.surjective w
      refine ⟨y, hj.injective hw.symm, Subtype.ext ?_⟩
      rw [h.apply_eq, ← hx]
      exact hw.symm
    · rintro ⟨y, rfl, rfl⟩
      exact (h.apply_eq y).symm
  refine ⟨hj, ?_, ?_, ?_⟩
  · refine hK.isClosed.isClosedEmbedding_subtypeVal.sumElim
      hL.isClosed.isClosedEmbedding_subtypeVal ?_
    exact Subtype.val_injective.sumElim Subtype.val_injective fun k l h =>
      Set.disjoint_left.1 hKL k.2 (h ▸ l.2)
  · rw [Sum.elim_range, Subtype.range_coe, Subtype.range_coe, ← union_assoc, hcov]
  · rintro x (k | l)
    · refine (key hK x k).trans ⟨?_, ?_⟩
      · rintro ⟨y, rfl, rfl⟩
        exact ⟨.inl y, rfl, rfl⟩
      · rintro ⟨y | y, rfl, h⟩
        · exact ⟨y, rfl, Sum.inl_injective h⟩
        · exact absurd h Sum.inl_ne_inr
    · refine (key hL x l).trans ⟨?_, ?_⟩
      · rintro ⟨y, rfl, rfl⟩
        exact ⟨.inr y, rfl, rfl⟩
      · rintro ⟨y | y, rfl, h⟩
        · exact absurd h Sum.inr_ne_inl
        · exact ⟨y, rfl, Sum.inr_injective h⟩

/-- Two spaces made of the pieces of one rooted tree are homeomorphic, with the coordinates of the
boundary torus. -/
theorem Code.Realises.exists_homeomorph {c : Code} {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] {φ : Circle × Circle → M} {ψ : Circle × Circle → N}
    (hM : c.Realises M φ) (hN : c.Realises N ψ) : ∃ e : M ≃ₜ N, ∀ x, e (φ x) = ψ x := by
  induction c generalizing M N φ ψ with
  | solid =>
    obtain ⟨e, h⟩ := hM
    obtain ⟨e', h'⟩ := hN
    exact ⟨e.symm.trans e', fun x => by
      rw [Homeomorph.trans_apply, ← Prod.mk.eta (p := x), h, h', Homeomorph.symm_apply_apply]⟩
  | node A s B t ihs iht =>
    obtain ⟨j, K, L, f, g, hj, hK, hs, hL, ht, hKL, hcov, rfl⟩ := hM
    obtain ⟨j', K', L', f', g', hj', hK', hs', hL', ht', hKL', hcov', rfl⟩ := hN
    obtain ⟨eK, heK⟩ := ihs hs hs'
    obtain ⟨eL, heL⟩ := iht ht ht'
    obtain ⟨e, he, -⟩ := (isGluedAlong_of_isAttached hj hK hL hKL hcov).exists_homeomorph
      (isGluedAlong_of_isAttached hj' hK' hL' hKL' hcov') (Homeomorph.refl _) (eK.sumCongr eL)
      (fun y => rfl) (by
        rintro (y | y)
        exacts [congrArg Sum.inl (heK y), congrArg Sum.inr (heL y)])
    exact ⟨e, fun x => he _⟩

/-- The two halves of a space made of the pieces of a closed tree are glued along their boundary
tori. -/
theorem isGluedAlong_of_closedCode {Y : Type u} [TopologicalSpace Y] {A : Gluing} {K L : Set Y}
    {f : Circle × Circle → K} {g : Circle × Circle → L} (hK : IsClosed K) (hL : IsClosed L)
    (hcov : K ∪ L = univ) (hKL : K ∩ L = range fun x => (f x : Y))
    (hfg : ∀ x, (g x : Y) = f (Torus.monomialMap A.1 x)) :
    IsGluedAlong ((↑) : K → Y) ((↑) : L → Y) (f ∘ A.homeo) g := by
  refine ⟨hK.isClosedEmbedding_subtypeVal, hL.isClosedEmbedding_subtypeVal, ?_, fun k l => ?_⟩
  · rw [Subtype.range_coe, Subtype.range_coe, hcov]
  · constructor
    · intro h
      have h1 : (k : Y) ∈ K ∩ L := ⟨k.2, h ▸ l.2⟩
      rw [hKL] at h1
      obtain ⟨w, hw⟩ := h1
      obtain ⟨y, rfl⟩ := A.homeo.surjective w
      refine ⟨y, Subtype.ext hw.symm, Subtype.ext ?_⟩
      rw [hfg, ← h]
      exact hw.symm
    · rintro ⟨y, rfl, rfl⟩
      exact (hfg y).symm

/-- Two spaces made of the pieces of one closed tree are homeomorphic. -/
theorem ClosedCode.Realises.nonempty_homeomorph {c : ClosedCode} {Y : Type u} {Z : Type v}
    [TopologicalSpace Y] [TopologicalSpace Z] (hY : c.Realises Y) (hZ : c.Realises Z) :
    Nonempty (Y ≃ₜ Z) := by
  obtain ⟨K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ := hY
  obtain ⟨K', L', f', g', hK', hL', hf', hg', hcov', hKL', hfg'⟩ := hZ
  obtain ⟨eK, heK⟩ := hf.exists_homeomorph hf'
  obtain ⟨eL, heL⟩ := hg.exists_homeomorph hg'
  obtain ⟨e, -⟩ := (isGluedAlong_of_closedCode hK hL hcov hKL hfg).exists_homeomorph
    (isGluedAlong_of_closedCode hK' hL' hcov' hKL' hfg') eK eL (fun y => heK _) heL
  exact ⟨e⟩

/-- A closed space made of the pieces of a closed tree is glued from any two spaces made of the
pieces of its halves, as the pairing theorem of the immersed curves asks for. -/
theorem ClosedCode.Realises.exists_embeddings {c : ClosedCode} {Y : Type u} [TopologicalSpace Y]
    (hY : c.Realises Y) {M₁ M₂ : Type v} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {φ₁ : Circle × Circle → M₁} {φ₂ : Circle × Circle → M₂} (h₁ : c.left.Realises M₁ φ₁)
    (h₂ : c.right.Realises M₂ φ₂) :
    ∃ (i₁ : M₁ → Y) (i₂ : M₂ → Y), IsClosedEmbedding i₁ ∧ IsClosedEmbedding i₂ ∧
      Set.range i₁ ∪ Set.range i₂ = Set.univ ∧
        ∀ x y, i₁ x = i₂ y ↔ ∃ w, x = φ₁ (Torus.monomialMap c.gluing.1 w) ∧ y = φ₂ w := by
  obtain ⟨K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ := hY
  have h := isGluedAlong_of_closedCode hK hL hcov hKL hfg
  obtain ⟨e₁, he₁⟩ := h₁.exists_homeomorph hf
  obtain ⟨e₂, he₂⟩ := h₂.exists_homeomorph hg
  refine ⟨(↑) ∘ e₁, (↑) ∘ e₂, h.left.comp e₁.isClosedEmbedding, h.right.comp e₂.isClosedEmbedding,
    ?_, fun x y => (h.eq_iff _ _).trans ⟨?_, ?_⟩⟩
  · rw [e₁.surjective.range_comp, e₂.surjective.range_comp, h.cover]
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, e₁.injective (h1.trans (he₁ _).symm), e₂.injective (h2.trans (he₂ _).symm)⟩
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨w, he₁ _, he₂ _⟩

/-! ### Existence -/

/-- The seam of a node is a closed subspace. -/
theorem isClosedEmbedding_nodeSeam (A B : Gluing) : IsClosedEmbedding (nodeSeam A B) := by
  refine ((isClosedEmbedding_pantsTorus 1).comp A.homeo.isClosedEmbedding).sumElim
    ((isClosedEmbedding_pantsTorus 2).comp B.homeo.isClosedEmbedding) ?_
  refine ((isClosedEmbedding_pantsTorus 1).comp A.homeo.isClosedEmbedding).injective.sumElim
    ((isClosedEmbedding_pantsTorus 2).comp B.homeo.isClosedEmbedding).injective fun x y h => ?_
  exact pantsCircle_ne (i := 1) (j := 2) (by decide) (A.homeo x).1 (B.homeo y).1
    (congrArg Prod.fst h)

/-- Closed subspaces of two spaces give a closed subspace of their disjoint union. -/
theorem isClosedEmbedding_sumMap {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B'] {f : A → A'} {g : B → B'}
    (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g) : IsClosedEmbedding (Sum.map f g) :=
  .of_continuous_injective_isClosedMap (hf.continuous.sumMap hg.continuous)
    (hf.injective.sumMap hg.injective) (hf.isClosedMap.sumMap hg.isClosedMap)

/-- A space made of the pieces of a rooted tree is compact and Hausdorff, and its boundary torus is
a closed subspace. -/
theorem Code.Realises.compact {c : Code} {M : Type u} [TopologicalSpace M] {φ : Circle × Circle → M}
    (hM : c.Realises M φ) : T2Space M ∧ CompactSpace M ∧ IsClosedEmbedding φ := by
  induction c generalizing M φ with
  | solid =>
    obtain ⟨e, h⟩ := hM
    have h1 : T2Space M := e.t2Space
    refine ⟨h1, e.compactSpace, Continuous.isClosedEmbedding ?_ ?_⟩
    · have h2 : φ = fun x : Circle × Circle => e (⟨x.1, by simp [x.1.norm_coe]⟩, x.2) :=
        funext fun x => h x.1 x.2
      rw [h2]
      exact e.continuous.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd)
    · intro x y hxy
      rw [← Prod.mk.eta (p := x), ← Prod.mk.eta (p := y), h, h] at hxy
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (e.injective hxy)
      have h5 := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h3
      exact Prod.ext (Circle.ext h5) h4
  | node A s B t ihs iht =>
    obtain ⟨j, K, L, f, g, hj, hK, hs, hL, ht, hKL, hcov, rfl⟩ := hM
    obtain ⟨hK1, hK2, hf⟩ := ihs hs
    obtain ⟨hL1, hL2, hg⟩ := iht ht
    obtain ⟨e, -⟩ :=
      (isGluedAlong_of_isAttached hj hK hL hKL hcov).exists_homeomorph_gluedSpace
    have h1 : T2Space (GluedSpace (nodeSeam A B) (Sum.map f g)) :=
      GluedSpace.t2Space (isClosedEmbedding_nodeSeam A B) (isClosedEmbedding_sumMap hf hg)
    exact ⟨e.t2Space, e.compactSpace, hj.comp (isClosedEmbedding_pantsTorus 0)⟩

/-- The pair of pants times the circle and the spaces of two subtrees, glued along the seam of a
node, make a space of the node. -/
theorem IsGluedAlong.realises_node {M : Type u} [TopologicalSpace M] {S T : Type v}
    [TopologicalSpace S] [TopologicalSpace T] {s t : Code} {A B : Gluing} {f : Circle × Circle → S}
    {g : Circle × Circle → T} (hs : s.Realises S f) (ht : t.Realises T g)
    {j : holedAnnulus 1 × Circle → M} {i : S ⊕ T → M}
    (h : IsGluedAlong j i (nodeSeam A B) (Sum.map f g)) :
    (Code.node A s B t).Realises M (j ∘ pantsTorus 0) := by
  have hS := h.right.comp IsClosedEmbedding.inl
  have hT := h.right.comp IsClosedEmbedding.inr
  refine ⟨j, range (i ∘ Sum.inl), range (i ∘ Sum.inr), hS.isEmbedding.toHomeomorph ∘ f,
    hT.isEmbedding.toHomeomorph ∘ g, h.left, ⟨hS.isClosed_range, ?_, fun x => ?_⟩, hs.congr _,
    ⟨hT.isClosed_range, ?_, fun x => ?_⟩, ht.congr _, ?_, ?_, rfl⟩
  · ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨z, hz⟩⟩
      obtain ⟨w | w, rfl, hw⟩ := (h.eq_iff x (.inl z)).1 hz.symm
      · exact ⟨_, rfl⟩
      · exact absurd hw Sum.inl_ne_inr
    · rintro ⟨w, rfl⟩
      obtain ⟨w, rfl⟩ := A.homeo.surjective w
      exact ⟨⟨_, rfl⟩, f w, ((h.eq_iff _ _).2 ⟨.inl w, rfl, rfl⟩).symm⟩
  · exact ((h.eq_iff _ _).2 ⟨.inl x, rfl, rfl⟩).symm
  · ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨z, hz⟩⟩
      obtain ⟨w | w, rfl, hw⟩ := (h.eq_iff x (.inr z)).1 hz.symm
      · exact absurd hw Sum.inr_ne_inl
      · exact ⟨_, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨w, rfl⟩ := B.homeo.surjective w
      exact ⟨⟨_, rfl⟩, g w, ((h.eq_iff _ _).2 ⟨.inr w, rfl, rfl⟩).symm⟩
  · exact ((h.eq_iff _ _).2 ⟨.inr x, rfl, rfl⟩).symm
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact absurd (h.right.injective hy) Sum.inr_ne_inl
  · rw [union_assoc, ← Sum.elim_range, Sum.elim_comp_inl_inr, h.cover]

/-- Every rooted tree is realised. -/
theorem Code.exists_realises (c : Code) :
    ∃ (M : Type) (_ : TopologicalSpace M) (φ : Circle × Circle → M), c.Realises M φ := by
  induction c with
  | solid => exact ⟨closedBall (0 : ℂ) 1 × Circle, inferInstance, fun x => (⟨x.1, by
      rw [mem_closedBall_zero_iff, x.1.norm_coe]⟩, x.2),
      Homeomorph.refl _, fun z w => rfl⟩
  | node A s B t ihs iht =>
    obtain ⟨S, _, f, hs⟩ := ihs
    obtain ⟨T, _, g, ht⟩ := iht
    obtain ⟨-, -, hf⟩ := hs.compact
    obtain ⟨-, -, hg⟩ := ht.compact
    exact ⟨_, inferInstance, _, (isGluedAlong_gluedSpace (isClosedEmbedding_nodeSeam A B)
      (isClosedEmbedding_sumMap hf hg)).realises_node hs ht⟩

/-- The spaces of two rooted trees, glued along their boundary tori, make a space of the closed
tree. -/
theorem IsGluedAlong.realises_closedCode {Y : Type u} [TopologicalSpace Y] {S T : Type v}
    [TopologicalSpace S] [TopologicalSpace T] {s t : Code} {A : Gluing} {f : Circle × Circle → S}
    {g : Circle × Circle → T} (hs : s.Realises S f) (ht : t.Realises T g) {i : S → Y} {j : T → Y}
    (h : IsGluedAlong i j (f ∘ A.homeo) g) : (⟨s, A, t⟩ : ClosedCode).Realises Y := by
  refine ⟨range i, range j, h.left.isEmbedding.toHomeomorph ∘ f,
    h.right.isEmbedding.toHomeomorph ∘ g, h.left.isClosed_range, h.right.isClosed_range,
    hs.congr _, ht.congr _, h.cover, ?_, fun x => ((h.eq_iff _ _).2 ⟨x, rfl, rfl⟩).symm⟩
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨z, hz⟩⟩
    obtain ⟨w, rfl, -⟩ := (h.eq_iff x z).1 hz.symm
    exact ⟨_, rfl⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨w, rfl⟩ := A.homeo.surjective w
    exact ⟨⟨_, rfl⟩, g w, ((h.eq_iff _ _).2 ⟨w, rfl, rfl⟩).symm⟩

/-- Every closed tree is realised, by a compact Hausdorff space. -/
theorem ClosedCode.exists_realises (c : ClosedCode) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), c.Realises Y := by
  obtain ⟨s, A, t⟩ := c
  obtain ⟨S, _, f, hs⟩ := s.exists_realises
  obtain ⟨T, _, g, ht⟩ := t.exists_realises
  exact ⟨_, _, (isGluedAlong_gluedSpace (hs.compact.2.2.comp A.homeo.isClosedEmbedding)
    ht.compact.2.2).realises_closedCode hs ht⟩

/-- A space made of the pieces of a closed tree is compact and Hausdorff. -/
theorem ClosedCode.Realises.t2Space_and_compactSpace {c : ClosedCode} {Y : Type u}
    [TopologicalSpace Y] (hY : c.Realises Y) : T2Space Y ∧ CompactSpace Y := by
  obtain ⟨K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ := hY
  obtain ⟨hK1, hK2, hf'⟩ := hf.compact
  obtain ⟨hL1, hL2, hg'⟩ := hg.compact
  obtain ⟨e, -⟩ := (isGluedAlong_of_closedCode hK hL hcov hKL hfg).exists_homeomorph_gluedSpace
  have h1 : T2Space (GluedSpace (f ∘ c.gluing.homeo) g) :=
    GluedSpace.t2Space (hf'.comp c.gluing.homeo.isClosedEmbedding) hg'
  exact ⟨e.t2Space, e.compactSpace⟩

end FurtherProofs.GraphManifold
