import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLine

/-!
# Points and sections of a projective line

Two functions without common zero are the homogeneous coordinates of a point of a projective line.
Linear fractions move every section that lies in one of the two affine lines to infinity, so its
complement is an affine line. In particular the complement of the diagonal is, over each of the two
affine lines, an affine line.

## Main results

* `ProjectiveLine.point`: the point with given homogeneous coordinates.
* `ProjectiveLine.linearIso`: linear fractions.
* `ProjectiveLine.isCompl_range`: the complement of infinity is the first affine line.
* `ProjectiveLine.exists_infty_eq`, `ProjectiveLine.exists_infty_eq_lift`: a section, or the graph
  of a morphism, is infinity for a suitable choice of the affine lines.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {S T V W X Y P : Scheme.{u}}

/-- Morphisms agree if they agree wherever one of two coprime functions divides the other. -/
theorem hom_ext_of_isCoprime {x y : Γ(T, ⊤)} (h : IsCoprime x y) {m m' : T ⟶ Y}
    (h₁ : ∀ {W : Scheme.{u}} (g : W ⟶ T) (a : Γ(W, ⊤)), g.appTop x = a * g.appTop y →
      g ≫ m = g ≫ m')
    (h₂ : ∀ {W : Scheme.{u}} (g : W ⟶ T) (a : Γ(W, ⊤)), g.appTop y = a * g.appTop x →
      g ≫ m = g ≫ m') : m = m' := by
  refine hom_ext_of_range_union (basicOpen_union_of_isCoprime h) ?_ ?_
  · obtain ⟨z, hz⟩ := (isUnit_appTop_ι (T.basicOpen x).range_ι.le).exists_right_inv
    exact h₂ _ ((T.basicOpen x).ι.appTop y * z) (by rw [mul_assoc, mul_comm z, hz, mul_one])
  · obtain ⟨z, hz⟩ := (isUnit_appTop_ι (T.basicOpen y).range_ι.le).exists_right_inv
    exact h₁ _ ((T.basicOpen y).ι.appTop x * z) (by rw [mul_assoc, mul_comm z, hz, mul_one])

/-- Proportional pairs have the same quotient. -/
theorem eq_mul_of_isCoprime {A : Type*} [CommRing A] {x y x' y' a : A} (h : IsCoprime x' y')
    (e : x * y' = x' * y) (ha : x' = a * y') : x = a * y := by
  obtain ⟨u, v, huv⟩ := h
  linear_combination -(x - a * y) * huv + (x - a * y) * u * ha + (u * a + v) * e +
    (u * a + v) * y * ha

namespace ProjectiveLine

variable {f : P ⟶ S} (L : ProjectiveLine f)

/-! #### Homogeneous coordinates -/

/-- A point that is the quotient `x / y` where `y` is invertible is so after every base change in
which `x` is a multiple of `y`. -/
theorem exists_point_aux (s : T ⟶ S) {x y : Γ(T, ⊤)} (h : IsCoprime x y) {V : T.Opens}
    (hV : V = T.basicOpen y) {y' : Γ(V, ⊤)} (hy : V.ι.appTop y * y' = 1) {p : T ⟶ P}
    (hp : V.ι ≫ p = affinePoint (V.ι ≫ s) (V.ι.appTop x * y') ≫ L.z) (g : W ⟶ T) (a : Γ(W, ⊤))
    (ha : g.appTop x = a * g.appTop y) : g ≫ p = affinePoint (g ≫ s) a ≫ L.z := by
  have hu : IsUnit (g.appTop y) := by
    obtain ⟨u, v, huv⟩ := h.map g.appTop.hom
    refine .of_mul_eq_one (u * a + v) ?_
    rw [← huv, ha]
    ring
  have hr : Set.range g ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι, hV]
    exact range_subset_of_isUnit hu
  obtain ⟨l, rfl⟩ : ∃ l, g = l ≫ V.ι := ⟨IsOpenImmersion.lift V.ι g hr, by simp⟩
  rw [Category.assoc, hp, ← Category.assoc, comp_affinePoint, Category.assoc]
  congr 3
  have e := congrArg l.appTop.hom hy
  rw [map_mul, map_one] at e
  rw [map_mul]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at ha
  rw [ha, mul_assoc, e, mul_one]

/-- There is a point with given homogeneous coordinates `x` and `y`. -/
theorem exists_point (s : T ⟶ S) {x y : Γ(T, ⊤)} (h : IsCoprime x y) :
    ∃ p : T ⟶ P, ∀ {W : Scheme.{u}} (g : W ⟶ T) (a : Γ(W, ⊤)),
      (g.appTop x = a * g.appTop y → g ≫ p = affinePoint (g ≫ s) a ≫ L.z) ∧
      (g.appTop y = a * g.appTop x → g ≫ p = affinePoint (g ≫ s) a ≫ L.w) := by
  obtain ⟨x', hx⟩ := (isUnit_appTop_ι (T.basicOpen x).range_ι.le).exists_right_inv
  obtain ⟨y', hy⟩ := (isUnit_appTop_ι (T.basicOpen y).range_ι.le).exists_right_inv
  obtain ⟨p, hpx, hpy⟩ := exists_glue (basicOpen_union_of_isCoprime h)
    (affinePoint ((T.basicOpen x).ι ≫ s) ((T.basicOpen x).ι.appTop y * x') ≫ L.w)
    (affinePoint ((T.basicOpen y).ι ≫ s) ((T.basicOpen y).ι.appTop x * y') ≫ L.z) (by
      intro W a b hab
      rw [← Category.assoc, ← Category.assoc, comp_affinePoint, comp_affinePoint,
        ← Category.assoc, hab, Category.assoc, eq_comm, L.eq_iff]
      have hx := congr(a.appTop $hx)
      have hy := congr(b.appTop $hy)
      have hab' (t : Γ(T, ⊤)) : a.appTop ((T.basicOpen x).ι.appTop t) =
          b.appTop ((T.basicOpen y).ι.appTop t) := by
        have := congr(($hab).appTop t)
        rwa [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
      rw [map_mul, map_one] at hx hy
      rw [map_mul, map_mul, hab' y]
      rw [hab'] at hx
      rw [← one_mul 1]
      nth_rw 1 [← hx]
      rw [← hy]
      ring)
  exact ⟨p, fun g a ↦ ⟨L.exists_point_aux s h rfl hy hpy g a,
    L.symm.exists_point_aux s h.symm rfl hx hpx g a⟩⟩

/-- The point with homogeneous coordinates `x` and `y`. -/
def point (s : T ⟶ S) {x y : Γ(T, ⊤)} (h : IsCoprime x y) : T ⟶ P :=
  (L.exists_point s h).choose

/-- The point lies in the first affine line wherever `x` is a multiple of `y`. -/
theorem comp_point_eq_z (s : T ⟶ S) {x y : Γ(T, ⊤)} (h : IsCoprime x y) (g : W ⟶ T)
    {a : Γ(W, ⊤)} (ha : g.appTop x = a * g.appTop y) :
    g ≫ L.point s h = affinePoint (g ≫ s) a ≫ L.z :=
  ((L.exists_point s h).choose_spec g a).1 ha

/-- The point lies in the second affine line wherever `y` is a multiple of `x`. -/
theorem comp_point_eq_w (s : T ⟶ S) {x y : Γ(T, ⊤)} (h : IsCoprime x y) (g : W ⟶ T)
    {a : Γ(W, ⊤)} (ha : g.appTop y = a * g.appTop x) :
    g ≫ L.point s h = affinePoint (g ≫ s) a ≫ L.w :=
  ((L.exists_point s h).choose_spec g a).2 ha

/-- The point lies in the first affine line if `x` is a multiple of `y`. -/
theorem point_eq_z (s : T ⟶ S) {x y a : Γ(T, ⊤)} (h : IsCoprime x y) (ha : x = a * y) :
    L.point s h = affinePoint s a ≫ L.z := by
  simpa using L.comp_point_eq_z s h (𝟙 T) (a := a) (by simpa using ha)

/-- The point lies in the second affine line if `y` is a multiple of `x`. -/
theorem point_eq_w (s : T ⟶ S) {x y a : Γ(T, ⊤)} (h : IsCoprime x y) (ha : y = a * x) :
    L.point s h = affinePoint s a ≫ L.w := by
  simpa using L.comp_point_eq_w s h (𝟙 T) (a := a) (by simpa using ha)

/-- The point with given homogeneous coordinates lies over the given point of the base. -/
theorem point_comp (s : T ⟶ S) {x y : Γ(T, ⊤)} (h : IsCoprime x y) : L.point s h ≫ f = s := by
  refine hom_ext_of_isCoprime h (fun g a ha ↦ ?_) fun g a ha ↦ ?_
  · rw [← Category.assoc, L.comp_point_eq_z s h g ha, Category.assoc, L.z_comp,
      AffineSpace.homOfVector_over]
  · rw [← Category.assoc, L.comp_point_eq_w s h g ha, Category.assoc, L.w_comp,
      AffineSpace.homOfVector_over]

/-- Homogeneous coordinates characterise a point. -/
theorem comp_eq_comp_point {s : T ⟶ S} {x y : Γ(T, ⊤)} (h : IsCoprime x y) (g : W ⟶ T) {t : W ⟶ S}
    {x' y' : Γ(W, ⊤)} (h' : IsCoprime x' y') (ht : g ≫ s = t)
    (hxy : g.appTop x * y' = x' * g.appTop y) : g ≫ L.point s h = L.point t h' := by
  subst ht
  refine hom_ext_of_isCoprime h' (fun j a ha ↦ ?_) fun j a ha ↦ ?_
  all_goals
    have e := congr(j.appTop $hxy)
    rw [map_mul, map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop] at e
  · rw [L.comp_point_eq_z (g ≫ s) h' j ha, ← Category.assoc, L.comp_point_eq_z s h (a := a),
      Category.assoc]
    exact eq_mul_of_isCoprime (h'.map j.appTop.hom) e ha
  · rw [L.comp_point_eq_w (g ≫ s) h' j ha, ← Category.assoc, L.comp_point_eq_w s h (a := a),
      Category.assoc]
    exact eq_mul_of_isCoprime (h'.map j.appTop.hom).symm (by rw [mul_comm, ← e, mul_comm]) ha

/-! #### Linear fractions -/

section Linear

variable (p q r t : Γ(S, ⊤))

/-- An invertible linear change of coordinates keeps coprime pairs. -/
theorem isCoprime_linear (h : p * t - q * r = 1) (s : T ⟶ S) {x y : Γ(T, ⊤)} (hxy : IsCoprime x y) :
    IsCoprime (s.appTop p * x + s.appTop q * y) (s.appTop r * x + s.appTop t * y) := by
  obtain ⟨u, v, huv⟩ := hxy
  have e := congr(s.appTop $h)
  rw [map_sub, map_mul, map_mul, map_one] at e
  refine ⟨u * s.appTop t - v * s.appTop r, v * s.appTop p - u * s.appTop q, ?_⟩
  linear_combination (u * x + v * y) * e + huv

/-- A linear change of the homogeneous coordinates comes from a morphism of the projective line. -/
theorem exists_linear (h : p * t - q * r = 1) :
    ∃ m : P ⟶ P, ∀ {T : Scheme.{u}} (s : T ⟶ S) {x y : Γ(T, ⊤)} (hxy : IsCoprime x y),
      L.point s hxy ≫ m = L.point s (isCoprime_linear p q r t h s hxy) := by
  let s₀ := 𝔸(PUnit.{u + 1}; S) ↘ S
  let c := AffineSpace.coord S PUnit.unit.{u + 1}
  obtain ⟨m, hz, hw⟩ := exists_glue L.range_union
    (L.point s₀ (isCoprime_linear p q r t h s₀ (x := c) (y := 1) isCoprime_one_right))
    (L.point s₀ (isCoprime_linear p q r t h s₀ (x := 1) (y := c) isCoprime_one_left)) (by
      intro W a b hab
      have hs : b ≫ s₀ = a ≫ s₀ := by
        rw [show s₀ = _ from L.w_comp.symm, ← Category.assoc, ← hab, Category.assoc, L.z_comp,
          L.w_comp]
      have hs' (d : Γ(S, ⊤)) : b.appTop (s₀.appTop d) = a.appTop (s₀.appTop d) := by
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          ← Scheme.Hom.comp_appTop, hs]
      rw [eq_affinePoint a, eq_affinePoint b, hs, L.eq_iff] at hab
      have hc := isCoprime_linear p q r t h s₀ (x := c) (y := 1) isCoprime_one_right
      refine (L.comp_eq_comp_point hc a (hc.map a.appTop.hom) rfl rfl).trans
        (L.comp_eq_comp_point _ b _ hs ?_).symm
      change b.appTop _ * a.appTop _ = a.appTop _ * b.appTop _
      simp only [map_add, map_mul, map_one, hs']
      linear_combination (a.appTop (s₀.appTop q) * a.appTop (s₀.appTop r) -
        a.appTop (s₀.appTop p) * a.appTop (s₀.appTop t)) * hab)
  refine ⟨m, fun {T} s x y hxy ↦ hom_ext_of_isCoprime hxy (fun {W} g a ha ↦ ?_) fun {W} g a ha ↦ ?_⟩
  all_goals
    have hc := isCoprime_linear p q r t h s hxy
    refine Eq.trans ?_ (L.comp_eq_comp_point hc g (hc.map g.appTop.hom) rfl rfl).symm
    have hs (d : Γ(S, ⊤)) : (affinePoint (g ≫ s) a).appTop (s₀.appTop d) =
        g.appTop (s.appTop d) := by
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]
    have hc' : (affinePoint (g ≫ s) a).appTop c = a := affinePoint_appTop _ _
  · rw [← Category.assoc, L.comp_point_eq_z s hxy g ha, Category.assoc, hz]
    refine L.comp_eq_comp_point _ _ _ (AffineSpace.homOfVector_over _ _) ?_
    change (affinePoint _ a).appTop _ * g.appTop _ = g.appTop _ * (affinePoint _ a).appTop _
    simp only [map_add, map_mul, map_one, hs, hc', ha]
    ring
  · rw [← Category.assoc, L.comp_point_eq_w s hxy g ha, Category.assoc, hw]
    refine L.comp_eq_comp_point _ _ _ (AffineSpace.homOfVector_over _ _) ?_
    change (affinePoint _ a).appTop _ * g.appTop _ = g.appTop _ * (affinePoint _ a).appTop _
    simp only [map_add, map_mul, map_one, hs, hc', ha]
    ring

end Linear

/-- Morphisms from a projective line agree if they agree on the points with homogeneous coordinates.
-/
theorem hom_ext {m m' : P ⟶ Y} (h : ∀ {T : Scheme.{u}} (s : T ⟶ S) {x y : Γ(T, ⊤)}
    (hxy : IsCoprime x y), L.point s hxy ≫ m = L.point s hxy ≫ m') : m = m' := by
  refine hom_ext_of_range_union L.range_union ?_ ?_
  · have := h (𝔸(PUnit.{u + 1}; S) ↘ S) (isCoprime_one_right
      (x := AffineSpace.coord S PUnit.unit))
    rwa [L.point_eq_z _ _ (mul_one _).symm, affinePoint_coord, Category.id_comp] at this
  · have := h (𝔸(PUnit.{u + 1}; S) ↘ S) (isCoprime_one_left
      (x := AffineSpace.coord S PUnit.unit))
    rwa [L.point_eq_w _ _ (mul_one _).symm, affinePoint_coord, Category.id_comp] at this

section Linear

variable {p q r t : Γ(S, ⊤)}

/-- A linear fraction. -/
def linear (h : p * t - q * r = 1) : P ⟶ P :=
  (L.exists_linear p q r t h).choose

/-- The effect of a linear fraction on homogeneous coordinates. -/
theorem point_linear (h : p * t - q * r = 1) (s : T ⟶ S) {x y : Γ(T, ⊤)} (hxy : IsCoprime x y) :
    L.point s hxy ≫ L.linear h = L.point s (isCoprime_linear p q r t h s hxy) :=
  (L.exists_linear p q r t h).choose_spec s hxy

/-- Linear fractions are morphisms over the base. -/
theorem linear_comp (h : p * t - q * r = 1) : L.linear h ≫ f = f :=
  L.hom_ext fun s _ _ hxy ↦ by
    rw [← Category.assoc, L.point_linear, L.point_comp, L.point_comp]

/-- The linear fractions of inverse matrices are inverse to each other. -/
theorem linear_linear (h : p * t - q * r = 1) {q' r' : Γ(S, ⊤)} (hq : q + q' = 0)
    (hr : r + r' = 0) (h' : t * p - q' * r' = 1) : L.linear h ≫ L.linear h' = 𝟙 P := by
  obtain rfl := eq_neg_of_add_eq_zero_right hq
  obtain rfl := eq_neg_of_add_eq_zero_right hr
  refine L.hom_ext fun s x y hxy ↦ ?_
  rw [← Category.assoc, L.point_linear, L.point_linear, Category.comp_id]
  refine (Category.id_comp _).symm.trans (L.comp_eq_comp_point _ (𝟙 _) _ (Category.id_comp _) ?_)
  simp only [Scheme.Hom.id_appTop, CommRingCat.id_apply, map_neg]
  ring

/-- A linear fraction as an isomorphism. -/
@[simps]
def linearIso (h : p * t - q * r = 1) : P ≅ P where
  hom := L.linear h
  inv := L.linear (p := t) (q := -q) (r := -r) (t := p) (by linear_combination h)
  hom_inv_id := L.linear_linear _ (add_neg_cancel _) (add_neg_cancel _) _
  inv_hom_id := L.linear_linear _ (neg_add_cancel _) (neg_add_cancel _) _

/-- The isomorphism of a linear fraction lies over the base. -/
theorem linearIso_comp (h : p * t - q * r = 1) : (L.linearIso h).hom ≫ f = f :=
  L.linear_comp h

end Linear

/-- Transport of the affine lines along an isomorphism. -/
@[simps]
def ofIso (e : P ≅ X) {f' : X ⟶ S} (h : e.hom ≫ f' = f) : ProjectiveLine f' where
  z := L.z ≫ e.hom
  w := L.w ≫ e.hom
  isOpenImmersion_z := inferInstance
  isOpenImmersion_w := inferInstance
  z_comp := by rw [Category.assoc, h, L.z_comp]
  w_comp := by rw [Category.assoc, h, L.w_comp]
  range_union := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    refine (L.range_union ▸ Set.mem_univ _ : e.inv x ∈ Set.range L.z ∪ Set.range L.w).imp ?_ ?_
    all_goals
      rintro ⟨y, hy⟩
      exact ⟨y, by rw [Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩
  eq_iff s a b := by
    rw [← L.eq_iff s, ← Category.assoc, ← Category.assoc, cancel_mono]

/-! #### Zero and infinity -/

/-- The section at infinity. -/
def infty : S ⟶ P := affinePoint (𝟙 S) 0 ≫ L.w

/-- The point at infinity is a section. -/
theorem infty_comp : L.infty ≫ f = 𝟙 S := by
  rw [infty, Category.assoc, L.w_comp, AffineSpace.homOfVector_over]

/-- The complement of infinity is the first affine line. -/
theorem isCompl_range : IsCompl (Set.range L.infty) (Set.range L.z) := by
  have key (y : 𝔸(PUnit.{u + 1}; S)) : L.w y ∈ Set.range L.z ↔
      y ∈ Scheme.basicOpen _ (AffineSpace.coord S PUnit.unit) := by
    rw [← L.symm.preimage_opensRange]
    rfl
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hx
    rw [infty, Scheme.Hom.comp_apply, key, ← Scheme.Hom.mem_preimage,
      Scheme.preimage_basicOpen_top, affinePoint_appTop, Scheme.basicOpen_zero] at hx
    exact hx
  · rw [codisjoint_iff_le_sup]
    intro x _
    obtain h | ⟨y, rfl⟩ := (L.range_union ▸ Set.mem_univ x : x ∈ Set.range L.z ∪ Set.range L.w)
    · exact .inr h
    by_cases hy : y ∈ Scheme.basicOpen _ (AffineSpace.coord S PUnit.unit)
    · exact .inr ((key y).2 hy)
    · refine .inl ?_
      let g := Scheme.fromSpecResidueField _ y
      have hg : g.appTop (AffineSpace.coord S PUnit.unit) = 0 := by
        by_contra h
        refine hy (range_subset_of_isUnit (g := g) ?_
          ⟨IsLocalRing.closedPoint _, Scheme.fromSpecResidueField_apply _ _⟩)
        refine (isUnit_map_iff (Scheme.ΓSpecIso (Scheme.residueField _ y)).hom.hom _).1
          (isUnit_iff_ne_zero.2 ?_)
        exact (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1).2 h
      have e : g = (g ≫ 𝔸(PUnit.{u + 1}; S) ↘ S) ≫ affinePoint (𝟙 S) 0 := by
        rw [comp_affinePoint, map_zero, Category.comp_id, ← hg]
        exact eq_affinePoint g
      exact ⟨(g ≫ 𝔸(PUnit.{u + 1}; S) ↘ S) (IsLocalRing.closedPoint _), congrArg L.w
        (congr($(e.symm) (IsLocalRing.closedPoint _)).trans
          (Scheme.fromSpecResidueField_apply _ _))⟩

/-- The section at infinity is a closed immersion. -/
theorem isClosedImmersion_infty : IsClosedImmersion L.infty := by
  have := L.isProper
  have : IsClosedImmersion (L.infty ≫ f) := by
    rw [L.infty_comp]
    infer_instance
  exact .of_comp _ f

/-- Every section that lies in one of the affine lines is infinity for a suitable choice of the
affine lines. -/
theorem exists_infty_eq {i : S ⟶ P} (hi : i ≫ f = 𝟙 S)
    (h : Set.range i ⊆ Set.range L.z ∨ Set.range i ⊆ Set.range L.w) :
    ∃ L' : ProjectiveLine f, L'.infty = i := by
  wlog h : Set.range i ⊆ Set.range L.z
  · exact this L.symm hi (Or.symm ‹_›) (Or.resolve_left ‹_› h)
  obtain ⟨a, ha⟩ := L.exists_eq_z i h
  have hl : a * 0 - -1 * 1 = 1 := by ring
  refine ⟨L.ofIso (L.linearIso hl) (L.linearIso_comp hl), ?_⟩
  have h₁ := L.point_linear hl (𝟙 S) isCoprime_one_left (y := 0)
  rw [L.point_eq_w _ _ (zero_mul _).symm] at h₁
  rw [ha, hi, infty, ofIso_w, ← Category.assoc, linearIso_hom, h₁]
  exact L.point_eq_z _ _ (by simp)

/-- The graph of a morphism to one of the affine lines is infinity for a suitable choice of the
affine lines in the base change of the projective line. -/
theorem exists_infty_eq_lift {v : V ⟶ P} (h : Set.range v ⊆ Set.range L.z ∨
    Set.range v ⊆ Set.range L.w) {g : Y ⟶ P} {f' : Y ⟶ V} (sq : IsPullback g f' f (v ≫ f)) :
    ∃ L' : ProjectiveLine f', L'.infty = sq.lift v (𝟙 V) (Category.id_comp _).symm :=
  (L.baseChange sq).exists_infty_eq (sq.lift_snd _ _ _)
    (h.imp (fun h ↦ range_subset_liftLine sq L.z_comp (by rwa [sq.lift_fst]))
      fun h ↦ range_subset_liftLine sq L.w_comp (by rwa [sq.lift_fst]))

end ProjectiveLine

end ComparisonTheorems.GeometricCanonicalBasis
