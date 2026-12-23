import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLine

/-!
# The twists of an affine space

Let `X` be an affine space with a coordinate `x_j`, let `T` be the affine line over `X` with the
coordinate `t`, and let `s` be the coordinate of the affine line over `T`. The Fourier transform in
the variable `x_j` uses the automorphism of this line that exchanges `s` and `x_j` and adds a
multiple of `s x_j` to `t`. We prove the cartesian squares that are needed for its inversion.

## Main definitions

* `replaceCoord`: the point of an affine space with one coordinate replaced.
* `twist`: the automorphism.

## Main results

* `isPullback_twist`, `isPullback_doubleTwist`: the cartesian squares.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {B X Y Y' W W' : Scheme.{u}}

/-- The affine line over a scheme. -/
abbrev AffineLine (X : Scheme.{u}) : Scheme.{u} := 𝔸(PUnit.{u + 1}; X)

/-! ### Affine changes of the coordinate of a line -/

/-- The value of a function on the base at a point of the affine line. -/
theorem affinePoint_appTop_over (x : W ⟶ Y) (s : Γ(W, ⊤)) (b : Γ(Y, ⊤)) :
    (affinePoint x s).appTop ((AffineLine Y ↘ Y).appTop b) = x.appTop b := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]

/-- Morphisms from an affine plane are determined by their values at points. -/
theorem hom_ext_affinePoint {f g : AffineLine (AffineLine X) ⟶ Y}
    (h : ∀ {W : Scheme.{u}} (x : W ⟶ X) (t s : Γ(W, ⊤)),
      affinePoint (affinePoint x t) s ≫ f = affinePoint (affinePoint x t) s ≫ g) : f = g := by
  let q := AffineLine (AffineLine X) ↘ AffineLine X
  have := h (q ≫ AffineLine X ↘ X) (q.appTop (AffineSpace.coord X PUnit.unit))
    (AffineSpace.coord _ PUnit.unit)
  rwa [← comp_affinePoint, affinePoint_coord, Category.comp_id, affinePoint_coord, Category.id_comp,
    Category.id_comp] at this

/-- The functoriality of the affine line in terms of points. -/
@[reassoc]
theorem affinePoint_map (x : W ⟶ Y) (s : Γ(W, ⊤)) (m : Y ⟶ X) :
    affinePoint x s ≫ AffineSpace.map PUnit.{u + 1} m = affinePoint (x ≫ m) s := by
  rw [eq_affinePoint (_ ≫ _), Category.assoc, AffineSpace.map_over,
    AffineSpace.homOfVector_over_assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.map_appTop_coord, affinePoint_appTop]

/-! ### Sections of a line -/

/-- A section of the affine line is a closed immersion. -/
theorem isClosedImmersion_affinePoint (b : Γ(Y, ⊤)) : IsClosedImmersion (affinePoint (𝟙 Y) b) := by
  have : IsClosedImmersion (affinePoint (𝟙 Y) b ≫ AffineLine Y ↘ Y) := by
    rw [AffineSpace.homOfVector_over]
    infer_instance
  exact .of_comp _ (AffineLine Y ↘ Y)

/-- The complement of a section of the affine line. -/
theorem isCompl_range_affinePoint (b : Γ(Y, ⊤)) : IsCompl (Set.range (affinePoint (𝟙 Y) b))
    ((AffineLine Y).basicOpen (AffineSpace.coord Y PUnit.unit - (AffineLine Y ↘ Y).appTop b) :
      Set (AffineLine Y)) := by
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hx
    rw [SetLike.mem_coe, ← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, map_sub,
      affinePoint_appTop, affinePoint_appTop_over, Scheme.Hom.id_appTop, CommRingCat.id_apply,
      sub_self, Scheme.basicOpen_zero] at hx
    exact hx
  · rw [codisjoint_iff_le_sup]
    refine fun y _ ↦ or_iff_not_imp_right.2 fun hy ↦ ?_
    let g := Scheme.fromSpecResidueField _ y
    have hg : g.appTop (AffineSpace.coord Y PUnit.unit - (AffineLine Y ↘ Y).appTop b) = 0 := by
      by_contra h
      refine hy (range_subset_of_isUnit (g := g) ?_
        ⟨IsLocalRing.closedPoint _, Scheme.fromSpecResidueField_apply _ _⟩)
      exact (isUnit_map_iff (Scheme.ΓSpecIso (Scheme.residueField _ y)).hom.hom _).1
        (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1).2 h))
    have e : g = (g ≫ AffineLine Y ↘ Y) ≫ affinePoint (𝟙 Y) b := by
      rw [comp_affinePoint, Category.comp_id, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← sub_eq_zero.1 ((map_sub _ _ _).symm.trans hg)]
      exact eq_affinePoint g
    exact ⟨(g ≫ AffineLine Y ↘ Y) (IsLocalRing.closedPoint _),
      congr($(e.symm) (IsLocalRing.closedPoint _)).trans (Scheme.fromSpecResidueField_apply _ _)⟩

/-- The line over `Y`, with the coordinate `b + c s` instead of `s`. -/
theorem isIso_affinePoint (b : Γ(Y, ⊤)) {c : Γ(Y, ⊤)} (hc : IsUnit c) :
    IsIso (affinePoint (AffineLine Y ↘ Y) ((AffineLine Y ↘ Y).appTop b +
      (AffineLine Y ↘ Y).appTop c * AffineSpace.coord Y PUnit.unit)) := by
  obtain ⟨c, rfl⟩ := hc
  refine ⟨affinePoint (AffineLine Y ↘ Y) ((AffineLine Y ↘ Y).appTop ↑c⁻¹ *
    (AffineSpace.coord Y PUnit.unit - (AffineLine Y ↘ Y).appTop b)), ?_, ?_⟩
  · rw [comp_affinePoint, ← affinePoint_coord, map_mul, map_sub, affinePoint_appTop,
      affinePoint_appTop_over, affinePoint_appTop_over, add_sub_cancel_left, ← mul_assoc,
      ← map_mul, Units.inv_mul, map_one, one_mul, AffineSpace.homOfVector_over]
  · rw [comp_affinePoint, ← affinePoint_coord, map_add, map_mul, affinePoint_appTop,
      affinePoint_appTop_over, affinePoint_appTop_over, ← mul_assoc, ← map_mul, Units.mul_inv,
      map_one, one_mul, add_sub_cancel, AffineSpace.homOfVector_over]

/-- Base change of a line, with an affine change of its coordinate. -/
theorem isPullback_affinePoint {g' : Y' ⟶ AffineLine B} {f : Y' ⟶ Y} {g : Y ⟶ B}
    (sq : IsPullback g' f (AffineLine B ↘ B) g) (m : Y ⟶ X) (b : Γ(Y, ⊤)) {c : Γ(Y, ⊤)}
    (hc : IsUnit c) :
    IsPullback (affinePoint (f ≫ m)
      (f.appTop b + f.appTop c * g'.appTop (AffineSpace.coord B PUnit.unit))) f
        (AffineLine X ↘ X) m := by
  have := isIso_affinePoint b hc
  let e := sq.isoIsPullback _ _ (AffineSpace.isPullback_map (n := PUnit.{u + 1}) g)
  have he : e.hom = affinePoint f (g'.appTop (AffineSpace.coord B PUnit.unit)) := by
    rw [eq_affinePoint e.hom, IsPullback.isoIsPullback_hom_snd, ← AffineSpace.map_appTop_coord g,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, IsPullback.isoIsPullback_hom_fst]
  have h := (IsPullback.of_horiz_isIso (fst := e.hom ≫ affinePoint (AffineLine Y ↘ Y)
    ((AffineLine Y ↘ Y).appTop b + (AffineLine Y ↘ Y).appTop c *
      AffineSpace.coord Y PUnit.unit)) (snd := f) (f := AffineLine Y ↘ Y) (g := 𝟙 Y)
    ⟨by rw [Category.assoc, AffineSpace.homOfVector_over, IsPullback.isoIsPullback_hom_snd,
      Category.comp_id]⟩).paste_horiz (AffineSpace.isPullback_map m)
  rw [Category.id_comp] at h
  convert h using 1
  rw [he, comp_affinePoint, map_add, map_mul, affinePoint_appTop, affinePoint_appTop_over,
    affinePoint_appTop_over, AffineSpace.homOfVector_over, affinePoint_map]

/-! ### Replacing a coordinate -/

section Replace

variable {J : Type u} [DecidableEq J] {S : Scheme.{u}} (j : J)

/-- The point of an affine space with the coordinate `s` at the place `j` and the other coordinates
of `x`. -/
def replaceCoord (x : W ⟶ 𝔸(J; S)) (s : Γ(W, ⊤)) : W ⟶ 𝔸(J; S) :=
  AffineSpace.homOfVector (x ≫ 𝔸(J; S) ↘ S)
    (Function.update (fun i ↦ x.appTop (AffineSpace.coord S i)) j s)

/-- The new coordinate. -/
theorem replaceCoord_appTop_self (x : W ⟶ 𝔸(J; S)) (s : Γ(W, ⊤)) :
    (replaceCoord j x s).appTop (AffineSpace.coord S j) = s := by
  rw [replaceCoord, AffineSpace.homOfVector_appTop_coord, Function.update_self]

/-- Naturality of `replaceCoord`. -/
theorem comp_replaceCoord (f : W' ⟶ W) (x : W ⟶ 𝔸(J; S)) (s : Γ(W, ⊤)) :
    f ≫ replaceCoord j x s = replaceCoord j (f ≫ x) (f.appTop s) := by
  rw [replaceCoord, AffineSpace.comp_homOfVector, replaceCoord, Category.assoc,
    Function.comp_update]
  rfl

/-- If a coordinate is replaced twice, then the first value does not matter. -/
theorem replaceCoord_replaceCoord (x : W ⟶ 𝔸(J; S)) (s s' : Γ(W, ⊤)) :
    replaceCoord j (replaceCoord j x s) s' = replaceCoord j x s' := by
  ext i
  · simp only [replaceCoord, AffineSpace.homOfVector_over]
  · simp only [replaceCoord, AffineSpace.homOfVector_appTop_coord, Function.update_idem]

/-- A point does not change if a coordinate is replaced by itself. -/
theorem replaceCoord_eq_self (x : W ⟶ 𝔸(J; S)) :
    replaceCoord j x (x.appTop (AffineSpace.coord S j)) = x := by
  ext i
  · exact AffineSpace.homOfVector_over _ _
  · rw [replaceCoord, AffineSpace.homOfVector_appTop_coord,
      Function.update_eq_self j fun i ↦ x.appTop (AffineSpace.coord S i)]

instance (x : W ⟶ 𝔸(J; S)) [LocallyOfFiniteType x] [Finite J] (s : Γ(W, ⊤)) :
    LocallyOfFiniteType (replaceCoord j x s) := by
  have : LocallyOfFiniteType (replaceCoord j x s ≫ 𝔸(J; S) ↘ S) := by
    rw [replaceCoord, AffineSpace.homOfVector_over]
    infer_instance
  exact locallyOfFiniteType_of_comp _ (𝔸(J; S) ↘ S)

instance (x : W ⟶ 𝔸(J; S)) [QuasiCompact x] (s : Γ(W, ⊤)) : QuasiCompact (replaceCoord j x s) := by
  have : QuasiCompact (replaceCoord j x s ≫ 𝔸(J; S) ↘ S) := by
    rw [replaceCoord, AffineSpace.homOfVector_over]
    infer_instance
  exact .of_comp _ (𝔸(J; S) ↘ S)

/-! ### The twist -/

/-- The automorphism `(s; x, t) ↦ (x_j; y, t + c s x_j)`, where `y` has the coordinate `s` at the
place `j` and the other coordinates of `x`. -/
def twist (c : ℤ) :
    AffineLine (AffineLine 𝔸(J; S)) ⟶ AffineLine (AffineLine 𝔸(J; S)) :=
  let q := AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)
  let s := AffineSpace.coord (AffineLine 𝔸(J; S)) PUnit.unit
  let x := q ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S)
  affinePoint (affinePoint (replaceCoord j x s) (q.appTop (AffineSpace.coord 𝔸(J; S) PUnit.unit) +
    c * (s * x.appTop (AffineSpace.coord S j)))) (x.appTop (AffineSpace.coord S j))

/-- The twist in terms of points. -/
theorem comp_twist (x : W ⟶ 𝔸(J; S)) (t s : Γ(W, ⊤)) (c : ℤ) :
    affinePoint (affinePoint x t) s ≫ twist j c = affinePoint (affinePoint (replaceCoord j x s)
      (t + c * (s * x.appTop (AffineSpace.coord S j)))) (x.appTop (AffineSpace.coord S j)) := by
  rw [twist, comp_affinePoint, comp_affinePoint, comp_replaceCoord]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_add, map_mul, map_intCast,
    affinePoint_appTop, affinePoint_appTop_over, AffineSpace.homOfVector_over_assoc,
    AffineSpace.homOfVector_over]

/-- The twists for `c` and `-c` are inverse to each other. -/
theorem twist_comp_twist (c : ℤ) : twist (S := S) j c ≫ twist j (-c) = 𝟙 _ := by
  refine hom_ext_affinePoint fun x t s ↦ ?_
  rw [← Category.assoc, comp_twist, comp_twist, Category.comp_id, replaceCoord_appTop_self,
    replaceCoord_replaceCoord, replaceCoord_eq_self]
  congr 2
  push_cast
  ring

instance (c : ℤ) : IsIso (twist (S := S) j c) :=
  ⟨twist j (-c), twist_comp_twist j c, by simpa using twist_comp_twist (S := S) j (-c)⟩

/-- The base change of the line over `T` along a twist. -/
theorem isPullback_map_comp_twist (c : ℤ) (g : Y ⟶ AffineLine 𝔸(J; S)) :
    IsPullback (AffineLine Y ↘ Y) (AffineSpace.map _ g ≫ twist j (-c)) g
      (twist j c ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) := by
  have sq : IsPullback (twist j (-c)) (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
      (twist j c ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) (𝟙 _) :=
    .of_horiz_isIso ⟨by
      have := twist_comp_twist (S := S) j (-c)
      rw [neg_neg] at this
      rw [reassoc_of% this, Category.comp_id]⟩
  simpa using ((AffineSpace.isPullback_map g).paste_horiz sq).flip

/-- Up to a translation, the twist is a base change of the line over `X` along the map that replaces
the coordinate `x_j` by `s`. -/
theorem isPullback_twist (c : ℤ) :
    IsPullback (twist j c ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
      (AffineSpace.map _ (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))) (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))
      (replaceCoord j (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)) (AffineSpace.coord _ PUnit.unit)) := by
  convert isPullback_affinePoint (AffineSpace.isPullback_map (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))).flip
    (replaceCoord j (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)) (AffineSpace.coord _ PUnit.unit))
    ((c : Γ(AffineLine 𝔸(J; S), ⊤)) * (AffineSpace.coord _ PUnit.unit *
      (AffineLine 𝔸(J; S) ↘ 𝔸(J; S)).appTop (AffineSpace.coord S j))) isUnit_one using 1
  refine hom_ext_affinePoint fun x t s ↦ ?_
  rw [← Category.assoc, comp_twist, AffineSpace.homOfVector_over, comp_affinePoint,
    ← Category.assoc, affinePoint_map, comp_replaceCoord]
  simp only [map_add, map_mul, map_intCast, map_one, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop]
  simp only [affinePoint_map, affinePoint_map_assoc, AffineSpace.homOfVector_over,
    affinePoint_appTop, one_mul]
  rw [add_comm]

/-- The composition of two twists. It sends `(s'; s; x, t)` to `(s; y, t + c s (s' - x_j))`, where
`y` has the coordinate `s'` at the place `j` and the other coordinates of `x`. -/
def doubleTwist (c : ℤ) :
    AffineLine (AffineLine (AffineLine 𝔸(J; S))) ⟶ AffineLine (AffineLine 𝔸(J; S)) :=
  AffineSpace.map _ (twist j (-c) ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) ≫
    twist j c

/-- The composition of two twists in terms of points. -/
theorem comp_doubleTwist (x : W ⟶ 𝔸(J; S)) (t s s' : Γ(W, ⊤)) (c : ℤ) :
    affinePoint (affinePoint (affinePoint x t) s) s' ≫ doubleTwist j c =
      affinePoint (affinePoint (replaceCoord j x s')
        (t + c * (s' - x.appTop (AffineSpace.coord S j)) * s)) s := by
  rw [doubleTwist, affinePoint_map_assoc, ← Category.assoc (affinePoint _ s), comp_twist,
    AffineSpace.homOfVector_over, comp_twist, replaceCoord_replaceCoord, replaceCoord_appTop_self]
  congr 2
  push_cast
  ring

/-- Where `s'` is equal to `x_j` the composition of the two twists is the identity. -/
theorem affinePoint_comp_doubleTwist (c : ℤ) :
    affinePoint (𝟙 (AffineLine (AffineLine 𝔸(J; S))))
      ((AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S) ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S)).appTop
        (AffineSpace.coord S j)) ≫ doubleTwist j c = 𝟙 _ := by
  refine hom_ext_affinePoint fun x t s ↦ ?_
  rw [← Category.assoc, comp_affinePoint, Category.comp_id, comp_doubleTwist,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affinePoint_appTop_over,
    affinePoint_appTop_over, replaceCoord_eq_self, sub_self, mul_zero, zero_mul, add_zero]

/-- The difference of the coordinates `s` and `x_j`. -/
def coordDiff : Γ(AffineLine (AffineLine 𝔸(J; S)), ⊤) :=
  AffineSpace.coord _ PUnit.unit - (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S) ≫
    AffineLine 𝔸(J; S) ↘ 𝔸(J; S)).appTop (AffineSpace.coord S j)

omit [DecidableEq J] in
/-- The closed part where `s'` is equal to `x_j` and the open part where it is different. -/
theorem isCompl_range_coordDiff :
    IsCompl (Set.range (affinePoint (𝟙 (AffineLine (AffineLine 𝔸(J; S))))
      ((AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S) ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S)).appTop
        (AffineSpace.coord S j)))) (AffineSpace.map PUnit.{u + 1} (AffineLine (AffineLine 𝔸(J; S)) ↘
          AffineLine 𝔸(J; S)) ⁻¹ᵁ Scheme.basicOpen _ (coordDiff (S := S) j) : Set _) := by
  rw [Scheme.preimage_basicOpen_top, coordDiff, map_sub, AffineSpace.map_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.map_over_assoc,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact isCompl_range_affinePoint _

/-- Where `s'` is different from `x_j` the composition of the two twists is a base change of the
line over `X`. -/
theorem isPullback_doubleTwist {c : ℤ} (hc : IsUnit c) :
    let p := AffineSpace.map PUnit.{u + 1} (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
    let U := Scheme.basicOpen _ (coordDiff (S := S) j)
    IsPullback
      ((p ⁻¹ᵁ U).ι ≫ doubleTwist j c ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
      (p ∣_ U) (AffineLine 𝔸(J; S) ↘ 𝔸(J; S))
      (U.ι ≫ replaceCoord j (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S) ≫
        AffineLine 𝔸(J; S) ↘ 𝔸(J; S)) (AffineSpace.coord _ PUnit.unit)) := by
  intro p U
  have sq := (isPullback_morphismRestrict p U).flip.paste_horiz (AffineSpace.isPullback_map
    (AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))).flip
  convert isPullback_affinePoint sq _
    ((U.ι ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)).appTop
      (AffineSpace.coord _ PUnit.unit)) (c := c * U.ι.appTop (coordDiff j)) ?_ using 1
  · have hf : (p ∣_ U) ≫ U.ι = (p ⁻¹ᵁ U).ι ≫ p := morphismRestrict_ι p U
    generalize (p ⁻¹ᵁ U).ι = z at hf ⊢
    obtain ⟨x, t, s, s', rfl⟩ : ∃ x t s s', z = affinePoint (affinePoint (affinePoint x t) s) s' :=
      ⟨_, _, _, _, (eq_affinePoint z).trans (congrArg (affinePoint · _) ((eq_affinePoint _).trans
        (congrArg (affinePoint · _) (eq_affinePoint _))))⟩
    rw [affinePoint_map, AffineSpace.homOfVector_over] at hf
    have hv (v) : (p ∣_ U).appTop (U.ι.appTop v) = (affinePoint (affinePoint x t) s').appTop v := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hf]
    rw [← Category.assoc, comp_doubleTwist, AffineSpace.homOfVector_over, ← Category.assoc, hf,
      comp_replaceCoord, AffineSpace.homOfVector_over_assoc, AffineSpace.homOfVector_over,
      AffineSpace.homOfVector_over, affinePoint_appTop, map_mul,
      map_intCast, affinePoint_appTop, hv, coordDiff, map_sub, affinePoint_appTop,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hv, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, affinePoint_appTop_over, affinePoint_appTop_over,
      affinePoint_appTop_over, affinePoint_appTop]
  · exact (hc.map (Int.castRingHom Γ(U, ⊤))).mul (isUnit_appTop_ι (Scheme.Opens.range_ι U).subset)

end Replace

end ComparisonTheorems.GeometricCanonicalBasis
