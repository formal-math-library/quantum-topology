/-
Hyperbolic space with the parabolic fixed points of a group, with the horoball topology.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.ExtendedBloch.CuspVectors
import Canon.Lemmas.Hyperbolic.ClosedHoroballs

/-!
# The enlarged half-space

Hyperbolic space is open in the space with the parabolic fixed points of a group of isometries,
this space is Hausdorff as two different points at infinity have disjoint horoballs, and the group
translates it, commuting with the projection onto the cusp compactification; a Möbius
transformation maps it to that of the conjugate group.

## Main definitions and results

* `Hyperbolic.exists_moebiusAtInfinity_eq`: `SL(2, ℂ)` is doubly transitive at infinity.
* `Hyperbolic.CuspidalHalfSpace.t2Space`.
* `Hyperbolic.CuspidalHalfSpace.map`: the map by a Möbius transformation conjugating two groups.
* `Hyperbolic.CuspidalHalfSpace.translate`: the translation by an element of the group.
-/

noncomputable section

open Hyperbolic Matrix Set Topology DecoratedSimplex
open scoped MatrixGroups OnePoint

namespace Hyperbolic

/-- Möbius transformations at infinity compose. -/
theorem moebiusAtInfinity_mul (g h : SL(2, ℂ)) (p : OnePoint ℂ) :
    moebiusAtInfinity (g * h) p = moebiusAtInfinity g (moebiusAtInfinity h p) := by
  simp [moebiusAtInfinity, mul_smul]

/-- The identity fixes every point at infinity. -/
theorem moebiusAtInfinity_one (p : OnePoint ℂ) : moebiusAtInfinity 1 p = p := by
  simp [moebiusAtInfinity]

/-- The inverse undoes a Möbius transformation at infinity. -/
theorem moebiusAtInfinity_inv_apply (g : SL(2, ℂ)) (p : OnePoint ℂ) :
    moebiusAtInfinity g⁻¹ (moebiusAtInfinity g p) = p := by
  rw [← moebiusAtInfinity_mul, inv_mul_cancel, moebiusAtInfinity_one]

/-- The image of the point of a vector is the point of the image. -/
theorem moebiusAtInfinity_point (g : SL(2, ℂ)) (u : SignedVec) :
    moebiusAtInfinity g u.point = (g • u).point :=
  (SignedVec.point_smul g u).symm

/-- Two different points at infinity are the images of `∞` and `0`. -/
theorem exists_moebiusAtInfinity_eq {p q : OnePoint ℂ} (h : p ≠ q) :
    ∃ g : SL(2, ℂ), moebiusAtInfinity g ∞ = p ∧
      moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = q := by
  set d := PreBloch.det p q
  have hd : d ≠ 0 := mt (PreBloch.det_eq_zero_iff p q).1 h
  let g : SL(2, ℂ) := ⟨!![(PreBloch.coord p).1 / d, (PreBloch.coord q).1;
    (PreBloch.coord p).2 / d, (PreBloch.coord q).2], by
      rw [det_fin_two_of]
      rw [div_mul_eq_mul_div, mul_div_assoc', ← sub_div, div_eq_one_iff_eq hd]
      show _ = PreBloch.det p q
      unfold PreBloch.det
      ring⟩
  have h₁ : act g (1, 0) = d⁻¹ • PreBloch.coord p := by
    ext <;> simp [act, g, div_eq_inv_mul]
  have h₀ : act g (0, 1) = PreBloch.coord q := by
    ext <;> simp [act, g]
  refine ⟨g, ?_, ?_⟩
  · rw [show (∞ : OnePoint ℂ) = SignedVec.point (.mk (1, 0) (by simp)) by
      rw [SignedVec.point_mk]; simp [pointOf]]
    rw [moebiusAtInfinity_point, smul_mk, SignedVec.point_mk, h₁,
      pointOf_smul (inv_ne_zero hd), pointOf_coord]
  · rw [show ((0 : ℂ) : OnePoint ℂ) = SignedVec.point (.mk (0, 1) (by simp)) by
      rw [SignedVec.point_mk]; simp [pointOf]]
    rw [moebiusAtInfinity_point, smul_mk, SignedVec.point_mk, h₀, pointOf_coord]

/-- Every point at infinity is the image of `∞`. -/
theorem exists_moebiusAtInfinity_infty_eq (p : OnePoint ℂ) :
    ∃ g : SL(2, ℂ), moebiusAtInfinity g ∞ = p := by
  obtain ⟨q, hq⟩ := exists_ne p
  exact (exists_moebiusAtInfinity_eq hq.symm).imp fun g h => h.1

/-- The translate of a horoball. -/
theorem moebius_image_horoball (g h : SL(2, ℂ)) :
    moebius g '' horoball h = horoball (g * h) := by
  simp only [horoball, image_image]
  exact image_congr fun p _ => (mul_smul g h p).symm

/-- The coordinate change exchanging the points `0` and `∞`. -/
def invertCoordinate : SL(2, ℂ) :=
  ⟨!![0, -1; 1, 0], by simp⟩

/-- It carries `∞` to `0`. -/
theorem moebiusAtInfinity_invertCoordinate_infty :
    moebiusAtInfinity invertCoordinate ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  simp [moebiusAtInfinity, invertCoordinate, OnePoint.smul_infty_eq_ite,
    Matrix.SpecialLinearGroup.toGL]

/-- The cross-ratio is unchanged by a Möbius transformation. -/
theorem crossRatio_moebiusAtInfinity (g : SL(2, ℂ)) (a b c d : OnePoint ℂ) :
    PreBloch.crossRatio (moebiusAtInfinity g a) (moebiusAtInfinity g b) (moebiusAtInfinity g c)
      (moebiusAtInfinity g d) = PreBloch.crossRatio a b c d := by
  have key : ∀ p : OnePoint ℂ, ∃ r : ℂ, r ≠ 0 ∧
      act g (PreBloch.coord p) = r • PreBloch.coord (moebiusAtInfinity g p) := fun p => by
    obtain ⟨r, hr, h⟩ := exists_smul_coord (act_ne_zero g (coord_ne_zero p))
    refine ⟨r, hr, ?_⟩
    have e : moebiusAtInfinity g p = pointOf (act g (PreBloch.coord p)) := by
      conv_lhs => rw [← pointOf_coord p, ← SignedVec.point_mk _ (coord_ne_zero p)]
      rw [moebiusAtInfinity_point, smul_mk, SignedVec.point_mk]
    rw [e]
    exact h
  obtain ⟨r, hr, ha⟩ := key a
  obtain ⟨s, hs, hb⟩ := key b
  obtain ⟨t, ht, hc⟩ := key c
  obtain ⟨u, hu, hd⟩ := key d
  rw [crossRatio_eq_ratio, crossRatio_eq_ratio,
    ← CrossRatioCocycle.ratio_smul _ _ _ _ hr hs ht hu, ← ha, ← hb, ← hc, ← hd]
  simp only [CrossRatioCocycle.ratio, area_act]

/-- A horoball is disjoint from the horoball with the inverted coordinate. -/
theorem disjoint_horoball_inversion (g : SL(2, ℂ)) :
    Disjoint (horoball g)
      (horoball (g * invertCoordinate)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have e' : (invertCoordinate • q).t = p.t :=
    congrArg UpperHalfSpace.t (smul_left_cancel g ((mul_smul g _ q).symm.trans e))
  simp only [mem_ofPred_eq] at hp hq
  rw [UpperHalfSpace.smul_t, UpperHalfSpace.denom, div_eq_iff (ne_of_gt (by
    simpa [UpperHalfSpace.denom] using UpperHalfSpace.denom_pos
      invertCoordinate q))] at e'
  simp [invertCoordinate] at e'
  nlinarith [Complex.normSq_nonneg q.z, mul_pos (sub_pos.2 hp) (mul_pos q.t_pos q.t_pos)]

namespace CuspidalHalfSpace

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Hyperbolic space is an open subspace. -/
theorem isOpenEmbedding_ofPoint : IsOpenEmbedding (ofPoint (Γ := Γ)) := by
  refine .of_continuous_injective_isOpenMap (continuous_generateFrom_iff.2 ?_) Sum.inl_injective
    fun V hV => TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨V, hV, rfl⟩)
  rintro U (⟨V, hV, rfl⟩ | ⟨g, p, -, rfl⟩)
  · show IsOpen (ofPoint (Γ := Γ) ⁻¹' (ofPoint '' V))
    rwa [preimage_image_eq V
      (show Function.Injective (ofPoint (Γ := Γ)) from Sum.inl_injective)]
  · show IsOpen (ofPoint (Γ := Γ) ⁻¹' insert (ofCusp p) (ofPoint '' horoball g))
    have e : ofPoint (Γ := Γ) ⁻¹' insert (ofCusp p) (ofPoint '' horoball g) = horoball g := by
      ext x
      refine ⟨?_, fun hx => Or.inr ⟨x, hx, rfl⟩⟩
      rintro (hx | ⟨y, hy, hyx⟩)
      · exact (Sum.inl_ne_inr hx).elim
      · rwa [← Sum.inl_injective hyx]
    rw [e]
    exact (IsometryEquiv.constSMul g).toHomeomorph.isOpenMap _
      (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))

/-- A parabolic fixed point with an open horoball at it is open. -/
theorem isOpen_insert_horoball (g : SL(2, ℂ)) (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p})
    (hg : moebiusAtInfinity g ∞ = p.1) : IsOpen (insert (ofCusp p) (ofPoint '' horoball g)) :=
  TopologicalSpace.GenerateOpen.basic _ (Or.inr ⟨g, p, hg, rfl⟩)

/-- The enlarged space is Hausdorff. -/
instance t2Space : T2Space (CuspidalHalfSpace Γ) := by
  have key : ∀ (x : UpperHalfSpace) (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}),
      ∃ U V : Set (CuspidalHalfSpace Γ), IsOpen U ∧ IsOpen V ∧ ofPoint x ∈ U ∧ ofCusp p ∈ V ∧
        Disjoint U V := fun x p => by
    obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq p.1
    set T : ℝ := (g⁻¹ • x).t + 1
    have hT : 0 < T := by positivity [(g⁻¹ • x).t_pos]
    refine ⟨ofPoint '' ((fun q => g • q) '' {q | q.t < T}),
      insert (ofCusp p) (ofPoint '' horoball (g * dilationMatrix T hT)),
      isOpenEmbedding_ofPoint.isOpenMap _ ((IsometryEquiv.constSMul g).toHomeomorph.isOpenMap _
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)),
      isOpen_insert_horoball _ p ?_, ⟨x, ⟨g⁻¹ • x, show (g⁻¹ • x).t < T from lt_add_one _, smul_inv_smul g x⟩, rfl⟩,
      mem_insert _ _, Set.disjoint_left.2 ?_⟩
    · rw [moebiusAtInfinity_mul]
      have : moebiusAtInfinity (dilationMatrix T hT) ∞ = ∞ :=
        OnePoint.smul_infty_eq_self_iff.2 (dilationMatrix_lower_left T hT)
      rw [this, hg]
    · rintro _ ⟨y, ⟨q, hq, rfl⟩, rfl⟩ (h | ⟨y, hy, e⟩)
      · exact Sum.inl_ne_inr h
      · rw [horoball_mul_dilationMatrix] at hy
        obtain ⟨q', hq', rfl⟩ := hy
        obtain rfl := smul_left_cancel g (Sum.inl_injective e)
        exact lt_asymm (show q'.t < T from hq) hq'
  refine ⟨?_⟩
  rintro (x | p) (y | q) hne
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation fun h => hne (congrArg Sum.inl h)
    exact ⟨ofPoint '' U, ofPoint '' V, isOpenEmbedding_ofPoint.isOpenMap U hU,
      isOpenEmbedding_ofPoint.isOpenMap V hV, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩,
      (Set.disjoint_image_iff isOpenEmbedding_ofPoint.injective).2 hUV⟩
  · exact key x q
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := key y p
    exact ⟨V, U, hV, hU, hy, hx, hUV.symm⟩
  · obtain ⟨g, hgp, hgq⟩ := exists_moebiusAtInfinity_eq fun h => hne (congrArg Sum.inr (Subtype.ext h))
    set J : SL(2, ℂ) := invertCoordinate
    have hJ : moebiusAtInfinity (g * J) ∞ = q.1 := by
      rw [moebiusAtInfinity_mul, ← hgq]
      exact congrArg _ moebiusAtInfinity_invertCoordinate_infty
    refine ⟨_, _, isOpen_insert_horoball g p hgp, isOpen_insert_horoball _ q hJ, mem_insert _ _,
      mem_insert _ _, Set.disjoint_left.2 ?_⟩
    rintro _ (rfl | ⟨a, ha, rfl⟩) (h | ⟨b, hb, h⟩)
    · exact hne h
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h
    · exact Set.disjoint_left.1 (disjoint_horoball_inversion g) ha (Sum.inl_injective h ▸ hb)

variable {Γ' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- A Möbius transformation conjugating the parabolic elements of one group into another group
carries parabolic fixed points to parabolic fixed points. -/
theorem isParabolicFixedPoint_conj {g : SL(2, ℂ)}
    (hg : ∀ h, moebius h ∈ Γ → moebius (g * h * g⁻¹) ∈ Γ') {p : OnePoint ℂ}
    (hp : IsParabolicFixedPoint Γ p) : IsParabolicFixedPoint Γ' (moebiusAtInfinity g p) := by
  obtain ⟨h, hh, hpar, hfix⟩ := hp
  refine ⟨g * h * g⁻¹, hg h hh, ?_, ?_⟩
  · have := (Matrix.isParabolic_conj_iff (g := SpecialLinearGroup.toGL g)
      (m := (h : Matrix (Fin 2) (Fin 2) ℂ))).2 hpar
    simpa [Matrix.inv_def] using this
  · rw [moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, moebiusAtInfinity_mul, hfix]

/-- An element of the group conjugates the group to itself. -/
theorem moebius_conj_mem_iff {g : SL(2, ℂ)} (hg : moebius g ∈ Γ) (h : SL(2, ℂ)) :
    moebius h ∈ Γ ↔ moebius (g * h * g⁻¹) ∈ Γ := by
  rw [map_mul, map_mul, map_inv, Γ.mul_mem_cancel_right (Γ.inv_mem hg),
    Γ.mul_mem_cancel_left hg]

/-- An element of the group carries parabolic fixed points to parabolic fixed points. -/
theorem isParabolicFixedPoint_moebiusAtInfinity {g : SL(2, ℂ)} (hg : moebius g ∈ Γ)
    {p : OnePoint ℂ} (hp : IsParabolicFixedPoint Γ p) :
    IsParabolicFixedPoint Γ (moebiusAtInfinity g p) :=
  isParabolicFixedPoint_conj (fun h => (moebius_conj_mem_iff hg h).1) hp

/-- The map given by a Möbius transformation to the enlarged space of the conjugate group, as a
map. -/
def mapFun (g : SL(2, ℂ)) (hg : ∀ h, moebius h ∈ Γ ↔ moebius (g * h * g⁻¹) ∈ Γ') :
    CuspidalHalfSpace Γ → CuspidalHalfSpace Γ' :=
  Sum.map (moebius g)
    fun p => ⟨moebiusAtInfinity g p.1, isParabolicFixedPoint_conj (fun h => (hg h).1) p.2⟩

/-- The map given by a Möbius transformation to the enlarged space of the conjugate group. -/
def map (g : SL(2, ℂ)) (hg : ∀ h, moebius h ∈ Γ ↔ moebius (g * h * g⁻¹) ∈ Γ') :
    C(CuspidalHalfSpace Γ, CuspidalHalfSpace Γ') where
  toFun := mapFun g hg
  continuous_toFun := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ (⟨V, hV, rfl⟩ | ⟨h, p, hp, rfl⟩)
    · have e : mapFun g hg ⁻¹' (ofPoint '' V) = ofPoint (Γ := Γ) '' (moebius g ⁻¹' V) := by
        ext (x | q)
        · constructor
          · rintro ⟨y, hy, e⟩
            obtain rfl : y = moebius g x := Sum.inl_injective e
            exact ⟨x, hy, rfl⟩
          · rintro ⟨y, hy, e⟩
            obtain rfl : y = x := Sum.inl_injective e
            exact ⟨moebius g y, hy, rfl⟩
        · exact ⟨fun ⟨y, _, e⟩ => (Sum.inl_ne_inr e).elim,
            fun ⟨y, _, e⟩ => (Sum.inl_ne_inr e).elim⟩
      show IsOpen (mapFun g hg ⁻¹' (ofPoint '' V))
      rw [e]
      exact isOpenEmbedding_ofPoint.isOpenMap _ (hV.preimage (moebius g).continuous)
    · have hp' : IsParabolicFixedPoint Γ (moebiusAtInfinity g⁻¹ p.1) :=
        isParabolicFixedPoint_conj (fun k hk => (hg _).2 (by simpa [mul_assoc] using hk)) p.2
      have e : mapFun g hg ⁻¹' insert (ofCusp p) (ofPoint '' horoball h) =
          insert (ofCusp ⟨_, hp'⟩) (ofPoint (Γ := Γ) '' horoball (g⁻¹ * h)) := by
        rw [← moebius_image_horoball, map_inv]
        ext (x | q)
        · constructor
          · rintro (e | ⟨y, hy, e⟩)
            · exact (Sum.inl_ne_inr e).elim
            · obtain rfl : y = moebius g x := Sum.inl_injective e
              exact Or.inr ⟨x, ⟨_, hy, (moebius g).symm_apply_apply x⟩, rfl⟩
          · rintro (e | ⟨y, ⟨z, hz, rfl⟩, e⟩)
            · exact (Sum.inl_ne_inr e).elim
            · obtain rfl : (moebius g)⁻¹ z = x := Sum.inl_injective e
              exact Or.inr ⟨z, hz, congrArg Sum.inl ((moebius g).apply_symm_apply z).symm⟩
        · constructor
          · rintro (e | ⟨y, -, e⟩)
            · refine Or.inl (congrArg Sum.inr (Subtype.ext ?_))
              have e' : moebiusAtInfinity g q.1 = p.1 :=
                congrArg Subtype.val (Sum.inr_injective e)
              show q.1 = moebiusAtInfinity g⁻¹ p.1
              rw [← e', moebiusAtInfinity_inv_apply]
            · exact (Sum.inl_ne_inr e).elim
          · rintro (e | ⟨y, -, e⟩)
            · refine Or.inl (congrArg Sum.inr (Subtype.ext ?_))
              have e' : q.1 = moebiusAtInfinity g⁻¹ p.1 :=
                congrArg Subtype.val (Sum.inr_injective e)
              show moebiusAtInfinity g q.1 = p.1
              have := moebiusAtInfinity_inv_apply g⁻¹ p.1
              rwa [inv_inv, ← e'] at this
            · exact (Sum.inl_ne_inr e).elim
      show IsOpen (mapFun g hg ⁻¹' insert (ofCusp p) (ofPoint '' horoball h))
      rw [e]
      exact isOpen_insert_horoball _ _ (by rw [moebiusAtInfinity_mul, hp])

/-- The translation by an element of the group. -/
def translate (g : SL(2, ℂ)) (hg : moebius g ∈ Γ) :
    C(CuspidalHalfSpace Γ, CuspidalHalfSpace Γ) :=
  map g (moebius_conj_mem_iff hg)

/-- A translation does not change the image in the cusp compactification. -/
theorem mk_translate (g : SL(2, ℂ)) (hg : moebius g ∈ Γ) (x : CuspidalHalfSpace Γ) :
    CuspCompactification.mk (translate g hg x) = CuspCompactification.mk x := by
  rcases x with x | p
  · exact (Quot.sound ⟨moebius g, hg, rfl⟩).symm
  · exact (Quot.sound ⟨g, hg, rfl⟩).symm

/-- The translation of a point of hyperbolic space. -/
theorem translate_ofPoint (g : SL(2, ℂ)) (hg : moebius g ∈ Γ) (x : UpperHalfSpace) :
    translate g hg (ofPoint x) = ofPoint (moebius g x) :=
  rfl

end CuspidalHalfSpace

namespace CuspCompactification

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The orbit relation is an equivalence. -/
theorem equivalence_orbitRel : Equivalence (CuspidalHalfSpace.OrbitRel (Γ := Γ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | p)
    · exact ⟨1, Γ.one_mem, rfl⟩
    · exact ⟨1, by simp, moebiusAtInfinity_one p.1⟩
  · rintro (x | p) (y | q) h
    · obtain ⟨γ, hγ, rfl⟩ := h
      exact ⟨γ⁻¹, Γ.inv_mem hγ, γ.symm_apply_apply x⟩
    · exact h.elim
    · exact h.elim
    · obtain ⟨g, hg, hgp⟩ := h
      exact ⟨g⁻¹, by rw [map_inv]; exact Γ.inv_mem hg, by
        rw [← hgp, moebiusAtInfinity_inv_apply]⟩
  · rintro (x | p) (y | q) (z | r) h h'
    all_goals first
      | exact h.elim
      | exact h'.elim
      | skip
    · obtain ⟨γ, hγ, rfl⟩ := h
      obtain ⟨δ, hδ, rfl⟩ := h'
      exact ⟨δ * γ, Γ.mul_mem hδ hγ, rfl⟩
    · obtain ⟨g, hg, hgp⟩ := h
      obtain ⟨k, hk, hkq⟩ := h'
      exact ⟨k * g, by rw [map_mul]; exact Γ.mul_mem hk hg,
        by rw [moebiusAtInfinity_mul, hgp, hkq]⟩

/-- Two points of hyperbolic space are identified exactly when one is moved to the other. -/
theorem mk_ofPoint_eq_mk_ofPoint_iff (x y : UpperHalfSpace) :
    mk (CuspidalHalfSpace.ofPoint (Γ := Γ) x) = mk (CuspidalHalfSpace.ofPoint y) ↔
      ∃ γ ∈ Γ, γ x = y :=
  (equivalence_orbitRel (Γ := Γ)).quot_mk_eq_iff _ _

/-- An added point is not identified with a point of hyperbolic space. -/
theorem mk_ofCusp_ne_mk_ofPoint (x : UpperHalfSpace)
    (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) :
    mk (CuspidalHalfSpace.ofCusp p) ≠ mk (CuspidalHalfSpace.ofPoint x) :=
  fun h => ((equivalence_orbitRel (Γ := Γ)).quot_mk_eq_iff _ _).1 h

/-- The projection is onto. -/
theorem surjective_mk : Function.Surjective (mk (Γ := Γ)) :=
  Quot.mk_surjective

end CuspCompactification

end Hyperbolic

end
