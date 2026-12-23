import Canon.Lemmas.GeometricCanonicalBasis.AffineBundle
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Linear forms on bundles of affine spaces

Let `Q` be a bundle of affine spaces over `H` and `f` a function on `Q` that is linear on the
fibres. Outside the closed subset of `H` where `f` vanishes on the whole fibre, `Q` is also a bundle
of affine spaces over the product of `H` with the affine line, by means of `f`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A linear equation with an invertible coefficient determines one coordinate by the others. -/
theorem existsUnique_of_isUnit {R P : Type*} [CommRing R] [Fintype P] {p : P} {c : P → R}
    (hc : IsUnit (c p)) (y : {q // q ≠ p} → R) (t : R) :
    ∃! v : P → R, (∀ q : {q // q ≠ p}, v q = y q) ∧ ∑ q, c q * v q = t := by
  classical
  have key (v : P → R) (hv : ∀ q : {q // q ≠ p}, v q = y q) :
      ∑ q, c q * v q = c p * v p + ∑ q : {q // q ≠ p}, c q * y q := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ p]
    simp only [← hv]
  obtain ⟨u, hu⟩ := hc
  refine ⟨fun q => if h : q = p then ↑u⁻¹ * (t - ∑ q : {q // q ≠ p}, c q * y q) else y ⟨q, h⟩,
    ⟨fun q => dif_neg q.2, ?_⟩, fun v ⟨hv, hv'⟩ => funext fun q => ?_⟩
  · rw [key _ fun q => dif_neg q.2, dif_pos rfl, ← hu, Units.mul_inv_cancel_left, sub_add_cancel]
  · split_ifs with h
    · rw [h, ← hv', key v hv, add_sub_cancel_right, ← hu, Units.inv_mul_cancel_left]
    · exact hv ⟨q, h⟩

variable {Q H Z : Scheme.{u}}

/-- The morphism `w : Q ⟶ H` is, locally on `H`, the projection of an affine space with `n`
coordinates, the function `f` is a linear form in these coordinates, and `γ : Z ⟶ H` is the locus
where all its coefficients vanish. -/
structure IsLinearForm (w : Q ⟶ H) (f : Γ(Q, ⊤)) (γ : Z ⟶ H) (n : ℕ) : Prop where
  mono : Mono γ
  exists_chart (h : H) : ∃ (U : H.Opens) (_ : h ∈ U) (P : Type u) (_ : Fintype P)
    (x : 𝔸(P; U) ⟶ Q) (φ : P → Γ(U, ⊤)), Fintype.card P = n ∧
      IsPullback x (𝔸(P; U) ↘ U) w U.ι ∧
      x.appTop f = ∑ p, (𝔸(P; U) ↘ U).appTop (φ p) * AffineSpace.coord _ p ∧
      ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ U), (∃ z : T ⟶ Z, z ≫ γ = t ≫ U.ι) ↔ ∀ p, t.appTop (φ p) = 0

namespace IsLinearForm

variable {w : Q ⟶ H} {f : Γ(Q, ⊤)} {γ : Z ⟶ H} {n : ℕ}

/-- The source of a linear form is a bundle of affine spaces. -/
theorem isAffineBundle (hf : IsLinearForm w f γ n) : IsAffineBundle w n := fun y => by
  obtain ⟨U, hU, P, _, x, -, rfl, hx, -⟩ := hf.exists_chart y
  exact ⟨U, hU, P, inferInstance, x, Nat.card_eq_fintype_card, hx⟩

/-- The linear form vanishes over its zero locus. -/
theorem appTop_eq_zero (hf : IsLinearForm w f γ n) {W : Scheme.{u}} {q : W ⟶ Q} {b : W ⟶ Z}
    (h : q ≫ w = b ≫ γ) : q.appTop f = 0 := by
  refine TopCat.Presheaf.section_ext W.sheaf ⊤ _ _ fun s _ => ?_
  obtain ⟨U, hU, P, _, x, φ, -, hx, hxf, hφ⟩ := hf.exists_chart ((q ≫ w) s)
  let V : W.Opens := (q ≫ w) ⁻¹ᵁ U
  let t : V.toScheme ⟶ U := (q ≫ w) ∣_ U
  have ht : t ≫ U.ι = V.ι ≫ q ≫ w := morphismRestrict_ι _ _
  obtain ⟨l, hl, hl'⟩ : ∃ l : V.toScheme ⟶ 𝔸(P; U), l ≫ x = V.ι ≫ q ∧ l ≫ (𝔸(P; U) ↘ U) = t :=
    ⟨hx.lift (V.ι ≫ q) t (by rw [ht, Category.assoc]), hx.lift_fst _ _ _, hx.lift_snd _ _ _⟩
  have h₀ : V.ι.appTop (q.appTop f) = 0 := by
    have h₁ := (hφ t).1 ⟨V.ι ≫ b, by rw [ht, h, Category.assoc]⟩
    have h₂ (p) : l.appTop ((𝔸(P; U) ↘ U).appTop (φ p)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hl', h₁]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← hl, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, hxf, map_sum]
    exact Finset.sum_eq_zero fun p _ => by rw [map_mul, h₂, zero_mul]
  let s' : V.toScheme := ⟨s, hU⟩
  refine (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap s')).1 ?_
  refine (Scheme.Hom.germ_stalkMap_apply V.ι ⊤ s' trivial _).trans ?_
  exact ((congrArg _ h₀).trans (map_zero (V.toScheme.presheaf.germ ⊤ s' trivial).hom)).trans
    (map_zero ((V.ι.stalkMap s').hom.comp (W.presheaf.germ ⊤ s trivial).hom)).symm

/-- Outside the zero locus one of the coefficients is invertible, so the bundle is also a bundle of
affine spaces over the product of its base with the line in which the linear form takes its
values. -/
theorem isAffineBundleAt (hf : IsLinearForm w f γ n) (y : 𝔸(PUnit.{u + 1}; H))
    (hy : (𝔸(PUnit.{u + 1}; H) ↘ H) y ∉ Set.range γ) :
    IsAffineBundleAt (AffineSpace.homOfVector w fun _ => f) (n - 1) y := by
  classical
  obtain ⟨U, hU, P, _, x, φ, rfl, hx, hxf, hφ⟩ := hf.exists_chart ((𝔸(PUnit.{u + 1}; H) ↘ H) y)
  let h : U.toScheme := ⟨_, hU⟩
  obtain ⟨p, hp⟩ : ∃ p, h ∈ U.toScheme.basicOpen (φ p) := by
    by_contra! h0
    have ht (s) : U.toScheme.fromSpecResidueField h s = h := Scheme.fromSpecResidueField_apply _ s
    obtain ⟨s⟩ : Nonempty (Spec (U.toScheme.residueField h)) := inferInstance
    obtain ⟨z, hz⟩ := (hφ (U.toScheme.fromSpecResidueField h)).2 fun p => by
      rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen_top, eq_bot_iff]
      intro s hs
      exact h0 p (ht s ▸ hs)
    exact hy ⟨z s, (congrArg (fun g : _ ⟶ H => g s) hz).trans (congrArg U.ι (ht s))⟩
  let D : H.Opens := U.ι ''ᵁ U.toScheme.basicOpen (φ p)
  let W : Scheme.Opens 𝔸(PUnit.{u + 1}; H) := (𝔸(PUnit.{u + 1}; H) ↘ H) ⁻¹ᵁ D
  have hD : Set.range (W.ι ≫ 𝔸(PUnit.{u + 1}; H) ↘ H) ⊆ Set.range U.ι := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨s, -, hs⟩ := v.2
    exact ⟨s, hs⟩
  let r : W.toScheme ⟶ U := IsOpenImmersion.lift U.ι (W.ι ≫ 𝔸(PUnit.{u + 1}; H) ↘ H) hD
  have hr : r ≫ U.ι = W.ι ≫ 𝔸(PUnit.{u + 1}; H) ↘ H := IsOpenImmersion.lift_fac _ _ _
  have hrD (v : W) : r v ∈ U.toScheme.basicOpen (φ p) := by
    obtain ⟨s, hs, hs'⟩ := v.2
    rwa [U.ι.isOpenEmbedding.injective
      ((congrArg (fun g : _ ⟶ H => g v) hr).trans hs'.symm : U.ι (r v) = U.ι s)]
  have hunit : IsUnit (r.appTop (φ p)) := by
    refine RingedSpace.isUnit_of_isUnit_germ _ _ _ fun v hv => ?_
    refine (RingedSpace.mem_basicOpen _ _ v hv).1 ?_
    exact (Scheme.preimage_basicOpen_top r (φ p)).le (hrD v)
  let π := 𝔸({q // q ≠ p}; W) ↘ W
  have hc {T : Scheme.{u}} (t : T ⟶ W) : IsUnit ((t ≫ r).appTop (φ p)) := by
    rw [Scheme.Hom.comp_appTop]
    exact hunit.map t.appTop.hom
  have hsum {T : Scheme.{u}} (t : T ⟶ 𝔸(P; U)) : (t ≫ x).appTop f =
      ∑ q, (t ≫ 𝔸(P; U) ↘ U).appTop (φ q) * t.appTop (AffineSpace.coord _ q) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hxf, map_sum, Scheme.Hom.comp_appTop]
    exact Finset.sum_congr rfl fun q _ => map_mul _ _ _
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := existsUnique_of_isUnit (c := fun q => (π ≫ r).appTop (φ q)) (hc π)
    (AffineSpace.coord W.toScheme) ((π ≫ W.ι).appTop (AffineSpace.coord _ PUnit.unit))
  have hg : (AffineSpace.homOfVector (π ≫ r) v ≫ x) ≫ AffineSpace.homOfVector w (fun _ => f) =
      π ≫ W.ι := by
    refine AffineSpace.hom_ext ?_ fun _ => ?_
    · simp only [Category.assoc, AffineSpace.homOfVector_over, hx.w]
      rw [← Category.assoc, AffineSpace.homOfVector_over, Category.assoc, hr]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        hsum]
      simp only [AffineSpace.homOfVector_over, AffineSpace.homOfVector_appTop_coord, hv']
  have key (s : PullbackCone (AffineSpace.homOfVector w fun _ => f) W.ι) :
      ∃ a : s.pt ⟶ 𝔸(P; U), a ≫ x = s.fst ∧ a ≫ (𝔸(P; U) ↘ U) = s.snd ≫ r := by
    have hs := s.condition =≫ (𝔸(PUnit.{u + 1}; H) ↘ H)
    rw [Category.assoc, AffineSpace.homOfVector_over, Category.assoc, ← hr, ← Category.assoc] at hs
    exact ⟨hx.lift _ _ hs, hx.lift_fst _ _ hs, hx.lift_snd _ _ hs⟩
  choose a ha ha' using key
  refine ⟨W, ⟨h, hp, rfl⟩, {q // q ≠ p}, inferInstance, AffineSpace.homOfVector (π ≫ r) v ≫ x,
    ?_, ⟨⟨hg⟩, ⟨PullbackCone.IsLimit.mk hg (fun s => AffineSpace.homOfVector s.snd fun q =>
      (a s).appTop (AffineSpace.coord _ q)) (fun s => ?_)
        (fun s => AffineSpace.homOfVector_over _ _) fun s t ht ht' => ?_⟩⟩⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  · generalize hLs : AffineSpace.homOfVector s.snd _ = L
    have hL : L ≫ π = s.snd := by rw [← hLs]; exact AffineSpace.homOfVector_over _ _
    have hL' (q) : L.appTop (AffineSpace.coord _ q) = (a s).appTop (AffineSpace.coord _ q.1) := by
      rw [← hLs]; exact AffineSpace.homOfVector_appTop_coord _ _ _
    have h1 := (existsUnique_of_isUnit (c := fun q => (s.snd ≫ r).appTop (φ q)) (hc s.snd)
      (fun q => (a s).appTop (AffineSpace.coord _ q.1)) (s.fst.appTop f)).unique
        (y₁ := fun q => L.appTop (v q))
        (y₂ := fun q => (a s).appTop (AffineSpace.coord _ q)) ⟨fun q => by rw [hv, hL'], ?_⟩
        ⟨fun q => rfl, by rw [← ha' s, ← hsum, ha]⟩
    · rw [← Category.assoc, ← ha s]
      congr 1
      refine AffineSpace.hom_ext ?_ fun q => ?_
      · rw [Category.assoc, AffineSpace.homOfVector_over, ← Category.assoc, hL, ha']
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
        exact congrFun h1 q
    · have h2 := congrArg L.appTop hv'
      simp only [map_sum, map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        ← Category.assoc, hL] at h2
      rw [h2, ← s.condition, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.homOfVector_appTop_coord]
  · have h1 : t ≫ AffineSpace.homOfVector (π ≫ r) v = a s := hx.hom_ext
      (by rw [Category.assoc, ht, ha]) (by
        rw [Category.assoc, AffineSpace.homOfVector_over, ← Category.assoc, ht', ha'])
    refine AffineSpace.hom_ext (ht'.trans (AffineSpace.homOfVector_over _ _).symm) fun q => ?_
    rw [AffineSpace.homOfVector_appTop_coord, ← h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.homOfVector_appTop_coord, hv]

end IsLinearForm

end ComparisonTheorems.GeometricCanonicalBasis
