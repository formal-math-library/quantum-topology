import Canon.Lemmas.LanglandsTheory.Tori.Position

/-!
# A point of the Grassmannian of a torus has at most one position

Two sections of the second bundle differ by a point of the group on the disc, so their moves do.
For a torus over a non-zero algebra a power of a coordinate is a unit on the disc only for the
exponent zero, so two positions of one point are equal.

## Main results

* `LanglandsTheory.exists_eq_mul_of_isMove`: the moves of two sections.
* `LanglandsTheory.positionShape_unique`, `LanglandsTheory.position_unique`: at most one position.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands InfinityCat LanglandsStatement LanglandsSpectral
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- Homomorphisms with the factorisations `w · v ^ l` and `w' · v' ^ l'`, where `v'` is `v` times a
unit on the disc, have one exponent. -/
theorem eq_of_factorisations {R S K M : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    [CommRing K] [Algebra R S] [Algebra S K] [AddCommGroup M] (π : S →ₐ[R] R) {ϖ ϖ' : S}
    (hπ : π ϖ = 0) (hreg : IsRightRegular ϖ) (hinj : Function.Injective (algebraMap S K))
    (hspan : Ideal.span {ϖ} = Ideal.span {ϖ'}) {v v' : Kˣ} (hv : v.val = algebraMap S K ϖ)
    (hv' : v'.val = algebraMap S K ϖ') {l l' : M →+ ℤ} (W W' C : Multiplicative M →* Sˣ)
    (h : ∀ m, Units.map (algebraMap S K : S →* K) (W' (.ofAdd m)) * v' ^ l' m =
      Units.map (algebraMap S K : S →* K) (W (.ofAdd m)) * v ^ l m *
        Units.map (algebraMap S K : S →* K) (C (.ofAdd m))) : l = l' := by
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.1 (hspan ▸ Ideal.mem_span_singleton_self ϖ' :
    ϖ' ∈ Ideal.span {ϖ})
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (hspan ▸ Ideal.mem_span_singleton_self ϖ :
    ϖ ∈ Ideal.span {ϖ'})
  have hxy : x * y = 1 := hreg (by
    change x * y * ϖ = 1 * ϖ
    calc x * y * ϖ = ϖ * x * y := by ring
      _ = 1 * ϖ := by rw [← hx, ← hy, one_mul])
  let f := Units.map (algebraMap S K : S →* K)
  let u : Sˣ := Units.mkOfMulEqOne x y hxy
  have hvv : v' = v * f u := Units.ext (by
    rw [Units.val_mul, hv', hv, hx, map_mul]
    rfl)
  refine AddMonoidHom.ext fun m => ?_
  have hm := h m
  rw [hvv, mul_zpow, ← map_zpow] at hm
  have key : v ^ (l' m - l m) =
      f (W (.ofAdd m) * C (.ofAdd m) / (W' (.ofAdd m) * u ^ l' m)) := by
    rw [zpow_sub, ← div_eq_mul_inv, map_div, map_mul, map_mul, div_eq_div_iff_mul_eq_mul,
      mul_right_comm, ← hm]
    simp only [mul_comm, mul_left_comm, f]
  refine (sub_eq_zero.1 (eq_zero_of_mul_zpow_eq π hπ hinj hv (e := (1 : R)) one_ne_zero
    (W (.ofAdd m) * C (.ofAdd m) / (W' (.ofAdd m) * u ^ l' m)) ?_)).symm
  exact congrArg (_ * ·) (congrArg Units.val key)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}

/-- The moves of two sections differ by a point of the group on the disc. -/
theorem exists_eq_mul_of_isMove [IsProper X.hom] {n : ℕ} {A : RootedGrassmannianPoint k H X n}
    {s s' : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot}
    {hs : s ≫ (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).proj = 𝟙 _}
    {hs' : s' ≫ (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).proj = 𝟙 _}
    {b b' : testScheme (PuncturedDiscData.functionsFunctor.obj A.offDisc) ⟶ hopfGroup k H}
    (hb : ChainMoves.IsMove A.startNode_le_offNode
      ((ChainPoint.endNode A.isHecke).around_le_offPoints _) A.frame_proj hs b)
    (hb' : ChainMoves.IsMove A.startNode_le_offNode
      ((ChainPoint.endNode A.isHecke).around_le_offPoints _) A.frame_proj hs' b') :
    ∃ c : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      hopfGroup k H, b' = b * (functionsTestHom X A.offHom ≫ c) := by
  let T₁ := A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)
  let m := T₁.isPullback.lift s' s (hs'.trans hs.symm)
  have hm : lift s (m ≫ snd _ _) ≫ T₁.act = s' := by
    rw [show CartesianMonoidalCategory.lift s (m ≫ snd _ _) = m from
      CartesianMonoidalCategory.hom_ext _ _
        ((lift_fst _ _).trans (T₁.isPullback.lift_snd _ _ _).symm) (lift_snd _ _)]
    exact T₁.isPullback.lift_fst _ _ _
  generalize m ≫ snd _ _ = c at hm
  subst hm
  exact ⟨c, hb'.unique (hb.act_right c)⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {A : RootedGrassmannianPoint k H X 0} {l l' : Λ →+ ℤ}

omit [IsAlgClosed k] in
/-- A generator of the ideal of the point, read in the functions on the disc. -/
theorem graphsFunctionsIdeal_eq_span {ω : discRing A.offDisc.tuple}
    (hω : ∀ q, pointDiscIdeal A.offDisc.tuple q = Ideal.span {ω}) :
    graphsFunctionsIdeal (A.point.chain.discOn Set.univ) =
      Ideal.span {(toPuncturedAt (A.point.chain.discOn Set.univ).tuple
        (A.point.chain.discOn Set.univ).puncturedLabels).hom ω} := by
  have hone := card_points_eq_one A
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos :
    0 < (A.point.chain.discOn Set.univ).points.card)
  have := (pointDiscIdeal_eq_discKer_of_card (D := A.offDisc) hone ⟨q, hq⟩).symm.trans (hω ⟨q, hq⟩)
  refine (congrArg (Ideal.map (toPuncturedAt (A.point.chain.discOn Set.univ).tuple
    (A.point.chain.discOn Set.univ).puncturedLabels).hom) this).trans ?_
  rw [Ideal.map_span, Set.image_singleton]

/-- Two positions of a point of the Grassmannian of a torus, as factorisations of one unit. -/
theorem exists_factorisations_of_positions (hT : Function.Injective P.torus)
    (h : HasPositionShape A P l) (h' : HasPositionShape A P l') :
    ∃ (ϖ ϖ' : (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ) : Type u))
      (v v' : (PuncturedDiscData.functionsFunctor.obj A.offDisc : Type u)ˣ)
      (W W' C : Multiplicative Λ →*
        (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ) : Type u)ˣ),
      graphsFunctionsIdeal (A.point.chain.discOn Set.univ) = Ideal.span {ϖ} ∧
      graphsFunctionsIdeal (A.point.chain.discOn Set.univ) = Ideal.span {ϖ'} ∧
      v.val = (PuncturedDiscData.functionsFunctor.map A.offHom).hom ϖ ∧
      v'.val = (PuncturedDiscData.functionsFunctor.map A.offHom).hom ϖ' ∧
      ∀ m, unitsMap A.offHom (W' (.ofAdd m)) * v' ^ l' m =
        unitsMap A.offHom (W (.ofAdd m)) * v ^ l m * unitsMap A.offHom (C (.ofAdd m)) := by
  obtain ⟨s, hs, a, ϖ, v, hϖ, hv, hb⟩ := h
  obtain ⟨s', hs', a', ϖ', v', hϖ', hv', hb'⟩ := h'
  obtain ⟨c, hc⟩ := exists_eq_mul_of_isMove hb hb'
  obtain ⟨W, rfl⟩ := (torusValue_bijective P hT).2 a
  obtain ⟨W', rfl⟩ := (torusValue_bijective P hT).2 a'
  obtain ⟨C, rfl⟩ := (torusValue_bijective P hT).2 c
  simp only [functionsTestHom, testHom_torusValue, cocharacterPoint_eq_torusValue,
    ← map_mul] at hc
  have hc := (torusValue_bijective P hT).1 hc
  refine ⟨_, _, v, v', W, W', C, graphsFunctionsIdeal_eq_span hϖ,
    graphsFunctionsIdeal_eq_span hϖ', hv.trans (toPuncturedAt_offHom ϖ).symm,
    hv'.trans (toPuncturedAt_offHom ϖ').symm, fun m => ?_⟩
  have hm := DFunLike.congr_fun hc (Multiplicative.ofAdd m)
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, zpowersHom_apply] at hm
  exact hm

/-- **Over a non-zero algebra a point of the Grassmannian of a torus has the shape of at
most one position.** -/
theorem positionShape_unique (hT : Function.Injective P.torus) [Nontrivial A.point.chain.algebra]
    (h : HasPositionShape A P l) (h' : HasPositionShape A P l') : l = l' := by
  obtain ⟨ϖ, ϖ', v, v', W, W', C, hI, hI', hv, hv', hm⟩ :=
    exists_factorisations_of_positions hT h h'
  obtain ⟨π, hπ, -⟩ :=
    exists_retraction_disc (D := A.point.chain.discOn Set.univ) (punctured_discOn A)
      (card_points_eq_one A)
  obtain ⟨hreg, hinj, -, -⟩ :=
    coordinate_properties (f := A.offHom) (punctured_discOn A) rfl hI
  let := (PuncturedDiscData.functionsFunctor.map A.offHom).hom.toRingHom.toAlgebra
  exact eq_of_factorisations (R := A.point.chain.algebra) (ϖ := ϖ) (ϖ' := ϖ') π
    ((hπ _).2 (hI ▸ Ideal.mem_span_singleton_self _)) hreg hinj (hI.symm.trans hI') hv hv'
    W W' C hm

/-- **A point of the Grassmannian of a torus has at most one position.** -/
theorem position_unique (hT : Function.Injective P.torus) (h : A.HasPosition P l)
    (h' : A.HasPosition P l') : l = l' := by
  obtain ⟨⟨e⟩, hs⟩ := hasPosition_iff_shape.1 h
  have : Nontrivial A.point.chain.algebra :=
    (CommAlgCat.algEquivOfIso e).symm.injective.nontrivial
  exact positionShape_unique hT hs (hasPosition_iff_shape.1 h').2

end LanglandsTheory

end
