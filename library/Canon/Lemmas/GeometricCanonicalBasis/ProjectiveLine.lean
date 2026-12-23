import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Projective lines over a scheme

A projective line over `S` is a scheme over `S` with two affine lines over `S` that cover it and
are glued along the inversion of the coordinate. The two lines are data: another choice of them is a
change of the coordinate.

## Main results

* `ProjectiveLine.baseChange`: base change.
* `ProjectiveLine.smoothOfRelativeDimension`, `ProjectiveLine.isProper`: projective lines are smooth
  of relative dimension one, and proper.
* `exists_projectiveLine`: there is a projective line over every scheme.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {S T U V W X Y P : Scheme.{u}}

/-! ### Two open subschemes -/

section Cover

variable {u : U ⟶ X} {v : V ⟶ X} [IsOpenImmersion u] [IsOpenImmersion v]

/-- Two open subschemes that cover, as a cover. -/
def twoCover (h : Set.range u ∪ Set.range v = Set.univ) : X.OpenCover :=
  .mkOfCovers Bool (fun b ↦ cond b U V)
    (fun b ↦ match b with
      | true => u
      | false => v)
    (fun x ↦ (h ▸ Set.mem_univ x : x ∈ Set.range u ∪ Set.range v).elim
      (fun ⟨y, hy⟩ ↦ ⟨true, y, hy⟩) fun ⟨y, hy⟩ ↦ ⟨false, y, hy⟩)
    (fun b ↦ match b with
      | true => ‹_›
      | false => ‹_›)

/-- Morphisms agree if they agree on two open subschemes that cover. -/
theorem hom_ext_of_range_union (h : Set.range u ∪ Set.range v = Set.univ) {f g : X ⟶ Y}
    (hu : u ≫ f = u ≫ g) (hv : v ≫ f = v ≫ g) : f = g :=
  (twoCover h).hom_ext _ _ fun b ↦ match b with
    | true => hu
    | false => hv

/-- Morphisms from two open subschemes that cover glue if they agree on the intersection. -/
theorem exists_glue (h : Set.range u ∪ Set.range v = Set.univ) (f : U ⟶ Y) (g : V ⟶ Y)
    (hfg : ∀ {W : Scheme.{u}} (a : W ⟶ U) (b : W ⟶ V), a ≫ u = b ≫ v → a ≫ f = b ≫ g) :
    ∃ m : X ⟶ Y, u ≫ m = f ∧ v ≫ m = g := by
  let F : ∀ b, (twoCover h).X b ⟶ Y := fun b ↦ match b with
    | true => f
    | false => g
  have hF : ∀ x y, pullback.fst ((twoCover h).f x) ((twoCover h).f y) ≫ F x =
      pullback.snd _ _ ≫ F y := by
    rintro (_ | _) (_ | _)
    · change pullback.fst v v ≫ g = pullback.snd v v ≫ g
      rw [(cancel_mono v).1 pullback.condition]
    · exact (hfg _ _ pullback.condition.symm).symm
    · exact hfg _ _ pullback.condition
    · change pullback.fst u u ≫ f = pullback.snd u u ≫ f
      rw [(cancel_mono u).1 pullback.condition]
  exact ⟨(twoCover h).glueMorphisms F hF, (twoCover h).ι_glueMorphisms F hF true,
    (twoCover h).ι_glueMorphisms F hF false⟩

end Cover

/-! ### Open subschemes where a function is invertible -/

/-- A function is invertible on a scheme that maps to the open set where it does not vanish. -/
theorem isUnit_appTop_ι {g : W ⟶ X} {a : Γ(X, ⊤)} (h : Set.range g ⊆ X.basicOpen a) :
    IsUnit (g.appTop a) := by
  refine W.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x _ ↦ (Scheme.mem_basicOpen_top ..).1 ?_
  rw [← Scheme.preimage_basicOpen_top]
  exact h ⟨x, rfl⟩

/-- A scheme on which a function is invertible maps to the open set where it does not vanish. -/
theorem range_subset_of_isUnit {g : W ⟶ X} {a : Γ(X, ⊤)} (h : IsUnit (g.appTop a)) :
    Set.range g ⊆ X.basicOpen a := by
  rintro _ ⟨x, rfl⟩
  have := Scheme.basicOpen_of_isUnit _ h
  rw [← Scheme.preimage_basicOpen_top] at this
  exact this.ge (Set.mem_univ x)

/-- Two coprime functions do not vanish at the same point. -/
theorem basicOpen_union_of_isCoprime {x y : Γ(X, ⊤)} (h : IsCoprime x y) :
    Set.range (X.basicOpen x).ι ∪ Set.range (X.basicOpen y).ι = Set.univ := by
  refine Set.eq_univ_of_forall fun t ↦ ?_
  obtain ⟨a, b, hab⟩ := h
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
  have := congrArg (X.presheaf.germ ⊤ t trivial).hom hab
  rw [map_add, map_mul, map_mul, map_one] at this
  obtain h | h := IsLocalRing.isUnit_or_isUnit_of_add_one this
  · exact .inl ((Scheme.mem_basicOpen_top ..).2 (isUnit_of_mul_isUnit_right h))
  · exact .inr ((Scheme.mem_basicOpen_top ..).2 (isUnit_of_mul_isUnit_right h))

/-! ### Points of the affine line -/

/-- The point of the affine line over `S` with coordinate `a`. -/
abbrev affinePoint (s : T ⟶ S) (a : Γ(T, ⊤)) : T ⟶ 𝔸(PUnit.{u + 1}; S) :=
  AffineSpace.homOfVector s fun _ ↦ a

/-- Base change of a point of the affine line. -/
theorem comp_affinePoint (h : W ⟶ T) (s : T ⟶ S) (a : Γ(T, ⊤)) :
    h ≫ affinePoint s a = affinePoint (h ≫ s) (h.appTop a) :=
  AffineSpace.comp_homOfVector _ _ _

/-- The coordinate of the point with coordinate `a` is `a`. -/
theorem affinePoint_appTop (s : T ⟶ S) (a : Γ(T, ⊤)) :
    (affinePoint s a).appTop (AffineSpace.coord S PUnit.unit) = a :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- A point of the affine line is the point with its coordinate. -/
theorem eq_affinePoint (p : T ⟶ 𝔸(PUnit.{u + 1}; S)) :
    p = affinePoint (p ≫ 𝔸(PUnit.{u + 1}; S) ↘ S)
      (p.appTop (AffineSpace.coord S PUnit.unit)) := by
  ext1
  · rw [AffineSpace.homOfVector_over]
  · exact (affinePoint_appTop _ _).symm

/-- The identity is the point whose coordinate is the coordinate of the affine line. -/
theorem affinePoint_coord :
    affinePoint (𝔸(PUnit.{u + 1}; S) ↘ S) (AffineSpace.coord S PUnit.unit) = 𝟙 _ := by
  simpa using (eq_affinePoint (𝟙 𝔸(PUnit.{u + 1}; S))).symm

/-- Points with different coordinates differ. -/
theorem affinePoint_injective {s : T ⟶ S} {a b : Γ(T, ⊤)}
    (h : affinePoint s a = affinePoint s b) : a = b := by
  rw [← affinePoint_appTop s a, h, affinePoint_appTop]

/-! ### Projective lines -/

/-- `f : P ⟶ S` as a projective line: two affine lines `z` and `w` over `S` that cover `P`, a point
of the first being a point of the second if and only if their coordinates are inverse to each
other. -/
structure ProjectiveLine (f : P ⟶ S) where
  /-- The first affine line, the complement of infinity. -/
  z : 𝔸(PUnit.{u + 1}; S) ⟶ P
  /-- The second affine line, the complement of zero. -/
  w : 𝔸(PUnit.{u + 1}; S) ⟶ P
  isOpenImmersion_z : IsOpenImmersion z
  isOpenImmersion_w : IsOpenImmersion w
  z_comp : z ≫ f = 𝔸(PUnit.{u + 1}; S) ↘ S
  w_comp : w ≫ f = 𝔸(PUnit.{u + 1}; S) ↘ S
  range_union : Set.range z ∪ Set.range w = Set.univ
  eq_iff {T : Scheme.{u}} (s : T ⟶ S) (a b : Γ(T, ⊤)) :
    affinePoint s a ≫ z = affinePoint s b ≫ w ↔ a * b = 1

namespace ProjectiveLine

variable {f : P ⟶ S} (L : ProjectiveLine f)

instance : IsOpenImmersion L.z := L.isOpenImmersion_z

instance : IsOpenImmersion L.w := L.isOpenImmersion_w

/-- Exchange of zero and infinity. -/
@[simps]
def symm : ProjectiveLine f where
  z := L.w
  w := L.z
  isOpenImmersion_z := L.isOpenImmersion_w
  isOpenImmersion_w := L.isOpenImmersion_z
  z_comp := L.w_comp
  w_comp := L.z_comp
  range_union := Set.union_comm _ _ ▸ L.range_union
  eq_iff s a b := by rw [eq_comm, L.eq_iff, mul_comm]

/-- A morphism to the first affine line. -/
theorem exists_eq_z (p : T ⟶ P) (h : Set.range p ⊆ Set.range L.z) :
    ∃ a, p = affinePoint (p ≫ f) a ≫ L.z := by
  refine ⟨(IsOpenImmersion.lift L.z p h).appTop (AffineSpace.coord S PUnit.unit), ?_⟩
  have := eq_affinePoint (IsOpenImmersion.lift L.z p h)
  rw [← L.z_comp, IsOpenImmersion.lift_fac_assoc] at this
  rw [← this, IsOpenImmersion.lift_fac]

/-- A point in the image of the second affine line has a coordinate there. -/
theorem exists_eq_w (p : T ⟶ P) (h : Set.range p ⊆ Set.range L.w) :
    ∃ a, p = affinePoint (p ≫ f) a ≫ L.w :=
  L.symm.exists_eq_z p h

/-- Morphisms to the projective line from a local scheme go to one of the affine lines. -/
theorem exists_eq_or {R : Type u} [CommRing R] [IsLocalRing R] (p : Spec (.of R) ⟶ P) :
    ∃ a, p = affinePoint (p ≫ f) a ≫ L.z ∨ p = affinePoint (p ≫ f) a ≫ L.w := by
  have h : p (IsLocalRing.closedPoint R) ∈ Set.range L.z ∪ Set.range L.w :=
    L.range_union ▸ Set.mem_univ _
  have key (j : 𝔸(PUnit.{u + 1}; S) ⟶ P) [IsOpenImmersion j]
      (hj : p (IsLocalRing.closedPoint R) ∈ Set.range j) : Set.range p ⊆ Set.range j := by
    have := Scheme.preimage_eq_top_of_closedPoint_mem (f := p) (U := j.opensRange) hj
    rintro _ ⟨x, rfl⟩
    exact (this ▸ trivial : x ∈ p ⁻¹ᵁ j.opensRange)
  obtain h | h := h
  · obtain ⟨a, ha⟩ := L.exists_eq_z p (key _ h)
    exact ⟨a, .inl ha⟩
  · obtain ⟨a, ha⟩ := L.exists_eq_w p (key _ h)
    exact ⟨a, .inr ha⟩

/-! #### The valuative criterion -/

section Valuative

variable {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- A point over the fraction field of a valuation ring that lies in the first affine line extends
to the valuation ring. -/
theorem exists_lift_of_eq_z {i₁ : Spec (.of K) ⟶ P} {i₂ : Spec (.of R) ⟶ S}
    (h : i₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ i₂) {a : Γ(Spec (.of K), ⊤)}
    (ha : i₁ = affinePoint (i₁ ≫ f) a ≫ L.z) :
    ∃ l : Spec (.of R) ⟶ P, Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l = i₁ ∧
      l ≫ f = i₂ := by
  have nat (r : R) : (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop
      ((Scheme.ΓSpecIso (.of R)).inv r) = (Scheme.ΓSpecIso (.of K)).inv (algebraMap R K r) :=
    congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R K))).hom r).symm
  obtain ⟨a, rfl⟩ : ∃ b, a = (Scheme.ΓSpecIso (.of K)).inv b :=
    ⟨(Scheme.ΓSpecIso (.of K)).hom a, by simp⟩
  have : (∃ r, algebraMap R K r = a) ∨ ∃ r, a * algebraMap R K r = 1 := by
    by_cases h0 : a = 0
    · exact .inl ⟨0, by rw [h0, map_zero]⟩
    · exact (ValuationRing.isInteger_or_isInteger R a).imp id fun ⟨r, hr⟩ ↦
        ⟨r, by rw [hr, mul_inv_cancel₀ h0]⟩
  obtain ⟨r, rfl⟩ | ⟨r, hr⟩ := this
  · refine ⟨affinePoint i₂ ((Scheme.ΓSpecIso (.of R)).inv r) ≫ L.z, ?_, ?_⟩
    · rw [← Category.assoc, comp_affinePoint, nat, ← h, ← ha]
    · rw [Category.assoc, L.z_comp, AffineSpace.homOfVector_over]
  · refine ⟨affinePoint i₂ ((Scheme.ΓSpecIso (.of R)).inv r) ≫ L.w, ?_, ?_⟩
    · rw [← Category.assoc, comp_affinePoint, nat, ← h, ha]
      simp only [Category.assoc, L.z_comp, AffineSpace.homOfVector_over]
      exact ((L.eq_iff _ _ _).2 (by rw [← map_mul, hr, map_one])).symm
    · rw [Category.assoc, L.w_comp, AffineSpace.homOfVector_over]

include L in
/-- A point over a valuation ring is determined by the point over the fraction field. -/
theorem eq_of_comp_eq {l l' : Spec (.of R) ⟶ P} (h : Spec.map (CommRingCat.ofHom
    (algebraMap R K)) ≫ l = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l')
    (hf : l ≫ f = l' ≫ f) : l = l' := by
  have inj : Function.Injective (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop := by
    intro a b hab
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1
    apply IsFractionRing.injective R K
    have nat (r : Γ(Spec (.of R), ⊤)) := congr($(Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap R K))).hom r)
    exact (nat a).symm.trans ((congrArg _ hab).trans (nat b))
  have key (L : ProjectiveLine f) {a b} (ha : l = affinePoint (l ≫ f) a ≫ L.z)
      (hb : l' = affinePoint (l' ≫ f) b ≫ L.z) : l = l' := by
    rw [ha, hb, ← Category.assoc, ← Category.assoc, cancel_mono, comp_affinePoint,
      comp_affinePoint, ← hf] at h
    rw [ha, hb, inj (affinePoint_injective h), hf]
  have key' (L : ProjectiveLine f) {a b} (ha : l = affinePoint (l ≫ f) a ≫ L.z)
      (hb : l' = affinePoint (l' ≫ f) b ≫ L.w) : l = l' := by
    rw [ha, hb, ← Category.assoc, ← Category.assoc, comp_affinePoint,
      comp_affinePoint, ← hf, L.eq_iff, ← map_mul,
      ← map_one (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop.hom] at h
    rw [ha, hb, ← hf, L.eq_iff]
    exact inj h
  obtain ⟨a, ha | ha⟩ := L.exists_eq_or l <;> obtain ⟨b, hb | hb⟩ := L.exists_eq_or l'
  · exact key L ha hb
  · exact key' L ha hb
  · exact key' L.symm ha hb
  · exact key L.symm ha hb

end Valuative

include L in
/-- A projective line satisfies the valuative criterion of properness. -/
theorem valuativeCriterion : ValuativeCriterion f := by
  refine ValuativeCriterion.iff.2 ⟨fun T ↦ ?_, fun T ↦ ⟨fun l l' ↦ ?_⟩⟩
  · obtain ⟨a, ha | ha⟩ := L.exists_eq_or T.i₁
    · obtain ⟨l, h₁, h₂⟩ := L.exists_lift_of_eq_z T.commSq.w ha
      exact ⟨⟨l, h₁, h₂⟩⟩
    · obtain ⟨l, h₁, h₂⟩ := L.symm.exists_lift_of_eq_z T.commSq.w ha
      exact ⟨⟨l, h₁, h₂⟩⟩
  · exact CommSq.LiftStruct.ext (L.eq_of_comp_eq (l.fac_left.trans l'.fac_left.symm)
      (l.fac_right.trans l'.fac_right.symm))

/-! #### Base change -/

variable {g : T ⟶ S} {g' : Y ⟶ P} {f' : Y ⟶ T} (sq : IsPullback g' f' f g)

/-- The affine line after a base change. -/
def liftLine (j : 𝔸(PUnit.{u + 1}; S) ⟶ P) (hj : j ≫ f = 𝔸(PUnit.{u + 1}; S) ↘ S) :
    𝔸(PUnit.{u + 1}; T) ⟶ Y :=
  sq.lift (AffineSpace.map _ g ≫ j) (𝔸(PUnit.{u + 1}; T) ↘ T)
    (by rw [Category.assoc, hj, AffineSpace.map_over])

variable {j : 𝔸(PUnit.{u + 1}; S) ⟶ P} (hj : j ≫ f = 𝔸(PUnit.{u + 1}; S) ↘ S)

/-- The base change of an affine line, followed by the projection to the projective line. -/
theorem liftLine_fst : liftLine sq j hj ≫ g' = AffineSpace.map _ g ≫ j :=
  sq.lift_fst _ _ _

/-- The base change of an affine line lies over the new base. -/
theorem liftLine_snd : liftLine sq j hj ≫ f' = 𝔸(PUnit.{u + 1}; T) ↘ T :=
  sq.lift_snd _ _ _

/-- The base change of an affine line is its inverse image. -/
theorem isPullback_liftLine : IsPullback (AffineSpace.map _ g) (liftLine sq j hj) j g' := by
  refine IsPullback.of_bot ?_ (liftLine_fst sq hj).symm sq
  rw [hj, liftLine_snd]
  exact AffineSpace.isPullback_map _

/-- A point of the base change of an affine line has the same coordinate in the affine line. -/
theorem affinePoint_liftLine (t : W ⟶ T) (a : Γ(W, ⊤)) :
    (affinePoint t a ≫ liftLine sq j hj) ≫ g' = affinePoint (t ≫ g) a ≫ j := by
  rw [Category.assoc, liftLine_fst, ← Category.assoc]
  congr 1
  ext1
  · simp
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      affinePoint_appTop, affinePoint_appTop]

/-- A point lies in the base change of an affine line if its image lies in the affine line. -/
theorem range_subset_liftLine {i : W ⟶ Y} (h : Set.range (i ≫ g') ⊆ Set.range j) :
    Set.range i ⊆ Set.range (liftLine sq j hj) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
  obtain ⟨p, -, hp⟩ := Scheme.exists_preimage_of_isPullback (isPullback_liftLine sq hj) y (i x) hy
  exact ⟨p, hp⟩

/-- Base change of a projective line. -/
@[simps]
def baseChange : ProjectiveLine f' where
  z := liftLine sq L.z L.z_comp
  w := liftLine sq L.w L.w_comp
  isOpenImmersion_z := MorphismProperty.of_isPullback (isPullback_liftLine sq _)
    L.isOpenImmersion_z
  isOpenImmersion_w := MorphismProperty.of_isPullback (isPullback_liftLine sq _)
    L.isOpenImmersion_w
  z_comp := liftLine_snd sq _
  w_comp := liftLine_snd sq _
  range_union := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    refine (L.range_union ▸ Set.mem_univ _ : g' y ∈ Set.range L.z ∪ Set.range L.w).imp ?_ ?_
    all_goals
      rintro ⟨x, hx⟩
      obtain ⟨p, -, hp⟩ := Scheme.exists_preimage_of_isPullback
        (isPullback_liftLine sq _) x y hx
      exact ⟨p, hp⟩
  eq_iff t a b := by
    rw [← L.eq_iff (t ≫ g), ← affinePoint_liftLine sq L.z_comp, ← affinePoint_liftLine sq L.w_comp]
    refine ⟨fun h ↦ by rw [h], fun h ↦ sq.hom_ext h ?_⟩
    simp only [Category.assoc, liftLine_snd]
    simp

/-! #### Smooth and proper -/

include L in
/-- A projective line is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension : SmoothOfRelativeDimension 1 f := by
  have h : SmoothOfRelativeDimension 1 (𝔸(PUnit.{u + 1}; S) ↘ S) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} S
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension.{u} 1)
    (twoCover L.range_union)).2 fun b ↦ ?_
  match b with
  | true => exact L.z_comp ▸ h
  | false => exact L.w_comp ▸ h

/-- The first affine line meets the second one where its coordinate is invertible. -/
theorem preimage_opensRange :
    L.z ⁻¹ᵁ L.w.opensRange = Scheme.basicOpen _ (AffineSpace.coord S PUnit.unit) := by
  apply le_antisymm
  · set U := L.z ⁻¹ᵁ L.w.opensRange
    obtain ⟨b, hb⟩ := L.exists_eq_w (U.ι ≫ L.z) (by
      rintro _ ⟨x, rfl⟩
      exact x.2)
    have ha := eq_affinePoint U.ι
    rw [ha, Category.assoc, L.z_comp, AffineSpace.homOfVector_over,
      L.eq_iff] at hb
    have := Scheme.basicOpen_of_isUnit _ (IsUnit.of_mul_eq_one _ hb)
    rw [← Scheme.preimage_basicOpen_top] at this
    intro x hx
    exact this.ge (Set.mem_univ (⟨x, hx⟩ : U))
  · set U := Scheme.basicOpen _ (AffineSpace.coord S PUnit.unit)
    have hu : IsUnit (U.ι.appTop (AffineSpace.coord S PUnit.unit)) := by
      refine U.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x _ ↦
        (Scheme.mem_basicOpen_top ..).1 ?_
      rw [← Scheme.preimage_basicOpen_top]
      exact x.2
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    intro x hx
    have := (L.eq_iff (U.ι ≫ 𝔸(PUnit.{u + 1}; S) ↘ S) _ _).2 hb
    rw [← eq_affinePoint] at this
    exact ⟨_, (congr($this (⟨x, hx⟩ : U))).symm⟩

include L in
/-- A projective line over an affine scheme is proper. -/
theorem isProper_of_isAffine [IsAffine S] : IsProper f := by
  have hz := isAffineOpen_opensRange L.z
  have hw := isAffineOpen_opensRange L.w
  have hzw : IsCompact ((L.z.opensRange ⊓ L.w.opensRange : P.Opens) : Set P) := by
    have h := (isAffineOpen_top 𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)
    have := (h.isCompact).image L.z.continuous
    rw [← L.preimage_opensRange] at this
    convert this
    ext x
    constructor
    · rintro ⟨⟨y, rfl⟩, hx⟩
      exact ⟨y, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, hy⟩
  have : CompactSpace P := by
    rw [← isCompact_univ_iff, ← L.range_union]
    exact hz.isCompact.union hw.isCompact
  have : QuasiSeparatedSpace P := by
    refine Scheme.quasiSeparatedSpace_of_isOpenCover
      (fun b : Bool ↦ cond b L.z.opensRange L.w.opensRange) ?_ ?_ ?_
    · refine top_le_iff.1 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ?_
      exact (L.range_union ▸ Set.mem_univ x : x ∈ Set.range L.z ∪ Set.range L.w).elim
        (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
    · rintro (_ | _)
      · exact hw
      · exact hz
    · rintro (_ | _) (_ | _)
      · exact (Set.inter_self _).symm ▸ hw.isCompact
      · exact (Set.inter_comm _ _).symm ▸ hzw
      · exact hzw
      · exact (Set.inter_self _).symm ▸ hz.isCompact
  have := L.smoothOfRelativeDimension.smooth
  exact .of_valuativeCriterion f L.valuativeCriterion

include L in
/-- A projective line is proper. -/
theorem isProper : IsProper f :=
  (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) S.affineCover).2 fun i ↦
    (L.baseChange (.of_hasPullback f (S.affineCover.f i))).isProper_of_isAffine

end ProjectiveLine

/-! ### Existence -/

section Exists

variable {i : U ⟶ X} {j : U ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion j]

instance isOpenImmersion_pushout_inl : IsOpenImmersion (pushout.inl i j) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span i j) WalkingSpan.left))

instance isOpenImmersion_pushout_inr : IsOpenImmersion (pushout.inr i j) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span i j) WalkingSpan.right))

/-- Two schemes that are glued along an open subscheme cover the result. -/
theorem range_pushout : Set.range (pushout.inl i j) ∪ Set.range (pushout.inr i j) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨k, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span i j) x
  obtain _ | _ | _ := k
  · exact .inl ⟨i y, congr($(colimit.w (span i j) WalkingSpan.Hom.fst) y)⟩
  · exact .inl ⟨y, rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- Points of the two schemes become equal only if they are glued. -/
theorem exists_of_inl_eq_inr {x : X} {y : Y} (h : pushout.inl i j x = pushout.inr i j y) :
    ∃ u, i u = x ∧ j u = y := by
  obtain ⟨k, fi, fj, u, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span i j)
    (i := WalkingSpan.left) (j := WalkingSpan.right)).1 h
  cases fi with
  | id => nomatch fj
  | init =>
    cases fj with
    | init => exact ⟨u, rfl, rfl⟩

variable (S) in
/-- The affine line without its zero. -/
def puncturedLine : 𝔸(PUnit.{u + 1}; S).Opens :=
  Scheme.basicOpen _ (AffineSpace.coord S PUnit.unit)

variable (S) in
/-- The coordinate is invertible on the punctured line. -/
theorem isUnit_coord : IsUnit ((puncturedLine S).ι.appTop (AffineSpace.coord S PUnit.unit)) :=
  isUnit_appTop_ι (Scheme.Opens.range_ι _).le

variable (S) in
/-- Inversion of the coordinate. -/
def inversion : (puncturedLine S).toScheme ⟶ 𝔸(PUnit.{u + 1}; S) :=
  affinePoint ((puncturedLine S).ι ≫ 𝔸(PUnit.{u + 1}; S) ↘ S) ↑(isUnit_coord S).unit⁻¹

/-- The coordinate of a point of the punctured line has an inverse, the coordinate of its inversion.
-/
theorem exists_comp_inversion {s : T ⟶ S} {a : Γ(T, ⊤)}
    (h : Set.range (affinePoint s a) ⊆ puncturedLine S) :
    ∃ (l : T ⟶ puncturedLine S) (b : Γ(T, ⊤)), l ≫ (puncturedLine S).ι = affinePoint s a ∧
      l ≫ inversion S = affinePoint s b ∧ a * b = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, l ≫ (puncturedLine S).ι = affinePoint s a :=
    ⟨_, IsOpenImmersion.lift_fac _ _ (by rwa [Scheme.Opens.range_ι])⟩
  refine ⟨l, l.appTop ↑(isUnit_coord S).unit⁻¹, hl, ?_, ?_⟩
  · rw [inversion, comp_affinePoint, reassoc_of% hl, AffineSpace.homOfVector_over]
  · rw [← affinePoint_appTop s a, ← hl, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← map_mul,
      IsUnit.mul_val_inv, map_one]

/-- A point with an invertible coordinate lies on the punctured line. -/
theorem exists_puncturedLine (s : T ⟶ S) {a b : Γ(T, ⊤)} (h : a * b = 1) :
    ∃ l, l ≫ (puncturedLine S).ι = affinePoint s a ∧ l ≫ inversion S = affinePoint s b := by
  obtain ⟨l, b', h₁, h₂, hb⟩ := exists_comp_inversion (s := s) (a := a)
    (range_subset_of_isUnit (by rw [affinePoint_appTop]; exact .of_mul_eq_one b h))
  rw [(IsUnit.of_mul_eq_one b h).mul_left_cancel (hb.trans h.symm)] at h₂
  exact ⟨l, h₁, h₂⟩

instance : IsOpenImmersion (inversion S) := by
  obtain ⟨l, h₁, h₂⟩ := exists_puncturedLine ((puncturedLine S).ι ≫ 𝔸(PUnit.{u + 1}; S) ↘ S)
    (isUnit_coord S).val_inv_mul
  have h : l ≫ l = 𝟙 _ := by
    rw [← cancel_mono (puncturedLine S).ι, Category.assoc, h₁, ← inversion, h₂, Category.id_comp]
    exact (eq_affinePoint _).symm
  have : IsIso l := ⟨l, h, h⟩
  rw [inversion, ← h₁]
  infer_instance

/-- Two affine lines, glued by inversion of the coordinate. -/
theorem exists_projectiveLine (S : Scheme.{u}) :
    ∃ (P : Scheme.{u}) (f : P ⟶ S), Nonempty (ProjectiveLine f) := by
  let s₀ := 𝔸(PUnit.{u + 1}; S) ↘ S
  have hs : (puncturedLine S).ι ≫ s₀ = inversion S ≫ s₀ :=
    (AffineSpace.homOfVector_over _ _).symm
  refine ⟨pushout (puncturedLine S).ι (inversion S), pushout.desc s₀ s₀ hs, ⟨{
    z := pushout.inl _ _
    w := pushout.inr _ _
    isOpenImmersion_z := inferInstance
    isOpenImmersion_w := inferInstance
    z_comp := pushout.inl_desc _ _ _
    w_comp := pushout.inr_desc _ _ _
    range_union := range_pushout
    eq_iff s a b := ⟨fun h ↦ ?_, fun h ↦ ?_⟩ }⟩⟩
  · have hr : Set.range (affinePoint s a) ⊆ puncturedLine S := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu, -⟩ := exists_of_inl_eq_inr congr($h t)
      exact hu ▸ u.2
    obtain ⟨l, b', h₁, h₂, hb⟩ := exists_comp_inversion hr
    rw [← h₁, Category.assoc, pushout.condition, ← Category.assoc, cancel_mono, h₂] at h
    rwa [← affinePoint_injective h]
  · obtain ⟨l, h₁, h₂⟩ := exists_puncturedLine s h
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, pushout.condition]

end Exists

end ComparisonTheorems.GeometricCanonicalBasis
