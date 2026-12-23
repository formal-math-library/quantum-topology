import Canon.Lemmas.GeometricCanonicalBasis.SequenceSmooth

/-!
# Exact sequences of representations with a given middle term

Let `E'` be the scheme of the exact sequences `0 → W → V → T → 0` of representations of a quiver and
`E''` the scheme of the representations `V` with a stable subrepresentation of the dimension of `W`.
The morphism `imageMap` from `E'` to `E''` is smooth and surjective: near every point of `E''` it
has a section, and two exact sequences with the same image differ by bases of `W` and `T`.

## Main results

* `IsChartPoint.exists_repSequence`: the section over a chart of `E''`. It sends the coordinates of
  the chart to representations `T` and `W` whose matrices are some of these coordinates.
* `smoothOfRelativeDimension_imageMap`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

section Compare

variable {S : Scheme.{u}} {t w n : Type*} [Fintype t] [Fintype w] [Fintype n] [DecidableEq t]
  [DecidableEq w] [DecidableEq n] {A A' : Matrix n w Γ(S, ⊤)} {B B' : Matrix t n Γ(S, ⊤)}

omit [Fintype t] [DecidableEq t] [DecidableEq n] in
/-- A product of matrices of functions vanishes if it does so in every stalk. -/
theorem mul_eq_zero_of_range_le
    (h : ∀ s, LinearMap.range (germMap A s) ≤ LinearMap.ker (germMap B s)) : B * A = 0 := by
  ext i j
  refine section_ext fun s => ?_
  have := congrFun (h s ⟨Pi.single j 1, rfl⟩) i
  refine (congrFun (congrFun (Matrix.map_mul (f := (S.presheaf.germ ⊤ s trivial).hom))
    i) j).trans ?_
  refine Eq.trans ?_ (this.trans (map_zero _).symm)
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

omit [DecidableEq t] [Fintype t] [DecidableEq n] [Fintype n] in
/-- A square matrix of functions is invertible if its germs are. -/
theorem isUnit_of_germ {g : Matrix w w Γ(S, ⊤)}
    (h : ∀ s, IsUnit (g.map (S.presheaf.germ ⊤ s trivial))) : IsUnit g := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine S.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun s _ => ?_
  have := (Matrix.isUnit_iff_isUnit_det _).1 (h s)
  exact (RingHom.map_det (S.presheaf.germ ⊤ s trivial).hom g).symm ▸ this

omit [DecidableEq n] [Fintype n] [Fintype t] [DecidableEq t] in
/-- An invertible matrix on the right does not change the image in a stalk. -/
theorem range_germMap_mul (A : Matrix n w Γ(S, ⊤)) {g g' : Matrix w w Γ(S, ⊤)} (h : g * g' = 1)
    (s : S) :
    LinearMap.range (germMap (A * g) s) = LinearMap.range (germMap A s) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨germMap g s v, (germMap_mul A g s v).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨germMap g' s v, ?_⟩
    rw [← germMap_mul, Matrix.mul_assoc, h, Matrix.mul_one]

variable {L' : Matrix w n Γ(S, ⊤)} {C' : Matrix n t Γ(S, ⊤)}

/-- Exact sequences of trivial vector bundles with the same subbundle differ by invertible matrices.
-/
theorem IsSplitting.exists_mul_eq (h' : IsSplitting A' B' L' C') (h : IsExactPair A B)
    (hn : Fintype.card n = Fintype.card t + Fintype.card w)
    (hr : ∀ s, LinearMap.range (germMap A s) = LinearMap.range (germMap A' s)) :
    A = A' * (L' * A) ∧ B = B * C' * B' ∧ IsUnit (L' * A) ∧ IsUnit (B * C') := by
  have hs (s) := h'.map (S.presheaf.germ ⊤ s trivial).hom
  have h₁ : B' * A = 0 := mul_eq_zero_of_range_le fun s => (hr s).le.trans (hs s).ker_eq_range.ge
  have h₂ : B * A' = 0 := mul_eq_zero_of_range_le fun s => by
    obtain ⟨L, C, hL⟩ := h.exists_isSplitting hn s
    exact (hr s).ge.trans hL.ker_eq_range.ge
  have hA : A = A' * (L' * A) := by
    conv_lhs => rw [← Matrix.one_mul A, ← h'.add, Matrix.add_mul, Matrix.mul_assoc C', h₁,
      Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  have hB : B = B * C' * B' := by
    conv_lhs => rw [← Matrix.mul_one B, ← h'.add, Matrix.mul_add, ← Matrix.mul_assoc, h₂,
      Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]
  refine ⟨hA, hB, isUnit_of_germ fun s => ?_, isUnit_of_germ fun s => ?_⟩
  · obtain ⟨L, C, hL⟩ := h.exists_isSplitting hn s
    have := hL.retraction_mul
    rw [hA, Matrix.map_mul, ← Matrix.mul_assoc] at this
    exact IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 this)
  · obtain ⟨L, C, hL⟩ := h.exists_isSplitting hn s
    have := hL.mul_section
    rw [hB, Matrix.map_mul, Matrix.mul_assoc] at this
    exact IsUnit.of_mul_eq_one _ this

end Compare

section Chart

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ} {T : Scheme.{u}}

/-- The numbering of a basis in two blocks. -/
def sumFinSigma (l : Fin 2 → ℕ) : Fin (l 0) ⊕ Fin (l 1) ≃ Σ r : Fin 2, Fin (l r) where
  toFun := Sum.elim (fun a => ⟨0, a⟩) fun a => ⟨1, a⟩
  invFun := fun | ⟨0, a⟩ => .inl a | ⟨1, a⟩ => .inr a
  left_inv := by rintro (a | a) <;> rfl
  right_inv := by rintro ⟨r, a⟩; fin_cases r <;> rfl

/-- The matrices of a chart point have no entry that raises the level. -/
theorem arrowMatrix_of_lt {R : Type*} [CommRing R] {m : ℕ} {ν : Fin m → I → ℕ}
    (c : ChartIndex out inn ν → R) {a : Ω} {p q} (h : level p < level q) :
    arrowMatrix c a p q = 0 :=
  dif_neg h.not_ge

/-- The other entries of the matrices of a chart point are coordinates of the chart. -/
theorem arrowMatrix_of_le {R : Type*} [CommRing R] {m : ℕ} {ν : Fin m → I → ℕ}
    (c : ChartIndex out inn ν → R) {a : Ω} {p q} (h : level q ≤ level p) :
    arrowMatrix c a p q = c (.inr ⟨a, (p, q), h⟩) :=
  dif_pos h

/-- A point of a chart is the middle of a split sequence of representations whose ends are given by
the coordinates within the two levels. -/
theorem IsChartPoint.exists_repSequence [Finite I]
    {σ : ∀ i, (Σ r, Fin (![t, w] r i)) ≃ Fin ((t + w) i)}
    {c : ChartIndex out inn ![t, w] → Γ(T, ⊤)} {x : T ⟶ repSpace out inn k (t + w)}
    {V : ∀ i, BundleFlag ((t + w) i) (fun r => ![t, w] r i) T} (h : IsChartPoint σ c x V) :
    ∃ q : RepSequence out inn k t w T, q.mid = x ∧ q.stableFlag.part = V ∧
      (∀ a p r, pointMatrix q.quot a p r = c (.inr ⟨a, (⟨0, p⟩, ⟨0, r⟩), le_rfl⟩)) ∧
      (∀ a p r, pointMatrix q.sub a p r = c (.inr ⟨a, (⟨1, p⟩, ⟨1, r⟩), le_rfl⟩)) ∧
      ∃ (L : ∀ i, Matrix (Fin (w i)) (Fin ((t + w) i)) Γ(T, ⊤))
        (C : ∀ i, Matrix (Fin ((t + w) i)) (Fin (t i)) Γ(T, ⊤)),
        ∀ i, IsSplitting (q.inc i) (q.proj i) (L i) (C i) := by
  let M (i : I) := chartMatrix (σ i) (flagMatrix c i)
  let M' (i : I) := chartMatrixInv (σ i) (flagMatrix c i)
  have hM (i : I) : M i * M' i = 1 := chartMatrix_mul_inv _ (isBlockUnipotent_flagMatrix c i)
  have hM' (i : I) : M' i * M i = 1 := inv_mul_chartMatrix _ (isBlockUnipotent_flagMatrix c i)
  let e (i : I) : Fin (t i) ⊕ Fin (w i) ≃ Σ r, Fin (![t, w] r i) := sumFinSigma fun r => ![t, w] r i
  have hs (i : I) := isSplitting_submatrix (e i) (hM i) (hM' i)
  let Z (a : Ω) := arrowMatrix c a
  have hZ (a : Ω) : (Z a).submatrix (e (inn a) ∘ .inl) (e (out a) ∘ .inr) = 0 := by
    ext p r
    exact arrowMatrix_of_lt (ν := ![t, w]) c (p := ⟨0, p⟩) (q := ⟨1, r⟩) Nat.zero_lt_one
  let s := x ≫ repSpace out inn k (t + w) ↘ Spec (.of k)
  let z (a : Ω) : Matrix (Fin (w (inn a))) (Fin (w (out a))) Γ(T, ⊤) :=
    (Z a).submatrix (e (inn a) ∘ .inr) (e (out a) ∘ .inr)
  let y (a : Ω) : Matrix (Fin (t (inn a))) (Fin (t (out a))) Γ(T, ⊤) :=
    (Z a).submatrix (e (inn a) ∘ .inl) (e (out a) ∘ .inl)
  refine ⟨⟨AffineSpace.homOfVector s fun b : Σ h : Ω, _ => z b.1 b.2.1 b.2.2, x,
    AffineSpace.homOfVector s fun b : Σ h : Ω, _ => y b.1 b.2.1 b.2.2,
    fun i => (M i).submatrix id (e i ∘ .inr), fun i => (M' i).submatrix (e i ∘ .inl) id,
    AffineSpace.homOfVector_over _ _, AffineSpace.homOfVector_over _ _,
    fun a => ?_, fun a => ?_, fun i => (hs i).mul_eq_zero,
    fun i p => ((hs i).map (T.evaluation ⊤ p trivial).hom).injective,
    fun i p => ((hs i).map (T.evaluation ⊤ p trivial).hom).surjective⟩, rfl, funext fun i => ?_,
    fun a p r => ?_, fun a p r => ?_, _, _, hs⟩
  · rw [RepSequence.pointMatrix_homOfVector]
    have := congrArg (fun N : Matrix _ _ _ => N.submatrix id (e (out a) ∘ .inr)) (h.mul a)
    refine this.trans ((mul_eq_add_of_equiv (e (inn a)) _ ((Z a).submatrix id _)).trans ?_)
    rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
    exact (congrArg₂ (· + ·) ((congrArg _ (hZ a)).trans (Matrix.mul_zero _)) rfl).trans
      (zero_add _)
  · rw [RepSequence.pointMatrix_homOfVector]
    have : M' (inn a) * pointMatrix x a = Z a * M' (out a) := by
      have hmul : pointMatrix x a * M (out a) = M (inn a) * Z a := h.mul a
      rw [← Matrix.mul_one (M' (inn a) * _), ← hM, ← Matrix.mul_assoc, Matrix.mul_assoc (M' _),
        hmul, ← Matrix.mul_assoc, hM', Matrix.one_mul]
    have := congrArg (fun N : Matrix _ _ _ => N.submatrix (e (inn a) ∘ .inl) id) this
    refine this.trans ((mul_eq_add_of_equiv (e (out a)) ((Z a).submatrix _ id) _).trans ?_)
    rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
    exact (congrArg₂ (· + ·) rfl ((congrArg (· * _) (hZ a)).trans (Matrix.zero_mul _))).trans
      (add_zero _)
  · refine BundleFlag.ext_two_step fun p => Eq.trans ?_ (h.sub i p 1).symm
    refine (Matrix.range_mulVecLin _).trans (congrArg _ (Set.ext fun v => ⟨?_, ?_⟩))
    · rintro ⟨a, rfl⟩
      exact ⟨⟨1, a⟩, le_refl 1, rfl⟩
    · rintro ⟨⟨r, a⟩, hr, rfl⟩
      fin_cases r
      · exact absurd hr (Nat.not_succ_le_zero 0)
      · exact ⟨a, rfl⟩
  · rw [RepSequence.pointMatrix_homOfVector]
    exact arrowMatrix_of_le (ν := ![t, w]) c (p := ⟨0, p⟩) (q := ⟨0, r⟩) le_rfl
  · rw [RepSequence.pointMatrix_homOfVector]
    exact arrowMatrix_of_le (ν := ![t, w]) c (p := ⟨1, p⟩) (q := ⟨1, r⟩) le_rfl

end Chart

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ} {T : Scheme.{u}}

/-- An exact sequence of representations is determined by its middle term and its maps. -/
theorem RepSequence.ext_of_mid {q q' : RepSequence out inn k t w T} (hmid : q.mid = q'.mid)
    (hinc : q.inc = q'.inc) (hproj : q.proj = q'.proj) : q = q' := by
  refine (RepSequence.existsUnique q.mid q.inc q.proj q.proj_mul_inc q.injective q.surjective
    fun a => ?_).unique ⟨rfl, rfl, rfl⟩ ⟨hmid.symm, hinc.symm, hproj.symm⟩
  rw [q.proj_mul_mid, Matrix.mul_assoc, q.proj_mul_inc, Matrix.mul_zero]

/-- Invertible matrices act on split exact sequences of representations. -/
theorem RepSequence.exists_mul (q : RepSequence out inn k t w T)
    {L : ∀ i, Matrix (Fin (w i)) (Fin ((t + w) i)) Γ(T, ⊤)}
    {C : ∀ i, Matrix (Fin ((t + w) i)) (Fin (t i)) Γ(T, ⊤)}
    (h : ∀ i, IsSplitting (q.inc i) (q.proj i) (L i) (C i))
    {g g' : ∀ i, Matrix (Fin (w i)) (Fin (w i)) Γ(T, ⊤)}
    {p p' : ∀ i, Matrix (Fin (t i)) (Fin (t i)) Γ(T, ⊤)} (hg : ∀ i, g i * g' i = 1)
    (hp : ∀ i, p' i * p i = 1) : ∃ q' : RepSequence out inn k t w T, q'.mid = q.mid ∧
      q'.inc = (fun i => q.inc i * g i) ∧ q'.proj = fun i => p i * q.proj i := by
  have hs (i) := (h i).mul (hg i) (hp i)
  refine (RepSequence.existsUnique q.mid _ _ (fun i => (hs i).mul_eq_zero)
    (fun i s => ((hs i).map (T.evaluation ⊤ s trivial).hom).injective)
    (fun i s => ((hs i).map (T.evaluation ⊤ s trivial).hom).surjective) fun a => ?_).exists
  rw [Matrix.mul_assoc (p _), q.proj_mul_mid, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (q.proj _), q.proj_mul_inc, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.mul_zero]

variable [Finite I]

/-- Two exact sequences give the same representation with a stable subrepresentation if their middle
terms and the images of their first maps agree. -/
theorem comp_imageMap_eq_iff {f g : T ⟶ sequenceScheme out inn k t w} :
    f ≫ imageMap out inn k t w = g ≫ imageMap out inn k t w ↔
      ((universalSequence out inn k t w).pullback f).mid =
        ((universalSequence out inn k t w).pullback g).mid ∧
      ∀ i s, LinearMap.range (germMap (((universalSequence out inn k t w).pullback f).inc i) s) =
        LinearMap.range (germMap (((universalSequence out inn k t w).pullback g).inc i) s) := by
  have hm (f : T ⟶ sequenceScheme out inn k t w) : (f ≫ imageMap out inn k t w) ≫
      flagMap out inn k (t + w) ![t, w] = ((universalSequence out inn k t w).pullback f).mid := by
    rw [Category.assoc, imageMap_comp_flagMap]
    rfl
  refine ⟨fun h => ⟨by rw [← hm, h, hm], fun i s => ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · have := congrArg (fun V => BundleFlag.sub V s 1) ((flagPoint_comp_imageMap f i).symm.trans
      ((congrArg (flagPoint · i) h).trans (flagPoint_comp_imageMap g i)))
    exact this
  · refine hom_flagScheme_ext (by rw [hm, hm, h]) fun i => BundleFlag.ext_two_step fun s => ?_
    rw [flagPoint_comp_imageMap, flagPoint_comp_imageMap]
    exact h' i s

/-- Over the source of a section `imageMap` is an open part of an affine space: its fibres are pairs
of invertible matrices. -/
theorem exists_isOpenImmersion_of_isPullback_imageMap {X S : Scheme.{u}}
    {s : S ⟶ sequenceScheme out inn k t w} {f : X ⟶ sequenceScheme out inn k t w} {g : X ⟶ S}
    (hX : IsPullback f g (imageMap out inn k t w) (s ≫ imageMap out inn k t w))
    {L : ∀ i, Matrix (Fin (w i)) (Fin ((t + w) i)) Γ(S, ⊤)}
    {C : ∀ i, Matrix (Fin ((t + w) i)) (Fin (t i)) Γ(S, ⊤)}
    (h : ∀ i, IsSplitting (((universalSequence out inn k t w).pullback s).inc i)
      (((universalSequence out inn k t w).pullback s).proj i) (L i) (C i)) :
    ∃ (J : Type u) (_ : Finite J) (c : J → Γ(X, ⊤)),
      Nat.card J = ∑ᶠ i, (t i * t i + w i * w i) ∧
        IsOpenImmersion (AffineSpace.homOfVector g c) := by
  have := Fintype.ofFinite I
  let u := universalSequence out inn k t w
  let J : Type u := (Σ i, Fin (w i) × Fin (w i)) ⊕ (Σ i, Fin (t i) × Fin (t i))
  let c : J → Γ(X, ⊤) := Sum.elim
    (fun r => ((L r.1).map g.appTop * (u.pullback f).inc r.1) r.2.1 r.2.2)
    fun r => ((u.pullback f).proj r.1 * (C r.1).map g.appTop) r.2.1 r.2.2
  let G (i : I) : Matrix (Fin (w i)) (Fin (w i)) Γ(𝔸(J; S), ⊤) :=
    .of fun a b => AffineSpace.coord S (.inl ⟨i, a, b⟩)
  let H (i : I) : Matrix (Fin (t i)) (Fin (t i)) Γ(𝔸(J; S), ⊤) :=
    .of fun a b => AffineSpace.coord S (.inr ⟨i, a, b⟩)
  let D : Γ(𝔸(J; S), ⊤) := ∏ i, (G i).det * (H i).det
  have hD {R : Type u} [CommRing R] (φ : Γ(𝔸(J; S), ⊤) →+* R) : IsUnit (φ D) ↔
      ∀ i, IsUnit ((G i).map φ) ∧ IsUnit ((H i).map φ) := by
    simp only [D, map_prod, IsUnit.prod_iff, Finset.mem_univ, true_implies, map_mul, IsUnit.mul_iff,
      Matrix.isUnit_iff_isUnit_det]
    refine forall_congr' fun i => and_congr ?_ ?_
    · rw [RingHom.map_det]; rfl
    · rw [RingHom.map_det]; rfl
  have hs {T : Scheme.{u}} (v : T ⟶ S) (i : I) := (h i).map v.appTop.hom
  have hf {T : Scheme.{u}} (l : T ⟶ X) : (l ≫ f) ≫ imageMap out inn k t w =
      ((l ≫ g) ≫ s) ≫ imageMap out inn k t w := by
    simp only [Category.assoc, hX.w]
  have hl {T : Scheme.{u}} (l : T ⟶ X) (i : I) := (hs (l ≫ g) i).exists_mul_eq
    ((u.pullback (l ≫ f)).isExactPair i) (by simp) ((comp_imageMap_eq_iff.1 (hf l)).2 i)
  have hc {T : Scheme.{u}} (l : T ⟶ X) (j : J) :
      (l ≫ AffineSpace.homOfVector g c).appTop (AffineSpace.coord S j) = l.appTop (c j) := by
    rw [Scheme.Hom.comp_appTop]
    exact congrArg l.appTop (AffineSpace.homOfVector_appTop_coord g c j)
  have hG {T : Scheme.{u}} (l : T ⟶ X) (i : I) :
      (G i).map (l ≫ AffineSpace.homOfVector g c).appTop.hom =
        (L i).map (l ≫ g).appTop.hom * (u.pullback (l ≫ f)).inc i := by
    ext a b
    exact (hc l (.inl ⟨i, a, b⟩)).trans
      (congrFun (congrFun (Matrix.map_mul (f := l.appTop.hom)) a) b)
  have hH {T : Scheme.{u}} (l : T ⟶ X) (i : I) :
      (H i).map (l ≫ AffineSpace.homOfVector g c).appTop.hom =
        (u.pullback (l ≫ f)).proj i * (C i).map (l ≫ g).appTop.hom := by
    ext a b
    exact (hc l (.inr ⟨i, a, b⟩)).trans
      (congrFun (congrFun (Matrix.map_mul (f := l.appTop.hom)) a) b)
  refine ⟨J, inferInstance, c, ?_,
    isOpenImmersion_of_existsUnique _ (𝔸(J; S).basicOpen D) (fun x₀ => ?_) fun T x hx => ?_⟩
  · simp only [J, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
      Fintype.card_fin, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
    exact add_comm _ _
  · have := (hD (𝟙 X ≫ AffineSpace.homOfVector g c).appTop.hom).2 fun i =>
      ⟨hG (𝟙 X) i ▸ (hl (𝟙 X) i).2.2.1, hH (𝟙 X) i ▸ (hl (𝟙 X) i).2.2.2⟩
    rw [Category.id_comp] at this
    rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top]
    exact (Scheme.basicOpen_of_isUnit _ this).ge trivial
  · have hx' := (hD x.appTop.hom).1 (isUnit_appTop_of_forall_mem_basicOpen x hx)
    let v := x ≫ 𝔸(J; S) ↘ S
    choose G' hG' using fun i => (hx' i).1.exists_right_inv
    choose H' hH' using fun i => (hx' i).2.exists_left_inv
    obtain ⟨q, hq, hq', hq''⟩ := (u.pullback (v ≫ s)).exists_mul (hs v) hG' hH'
    obtain ⟨l, rfl⟩ := (pullback_universalSequence_bijective T).2 q
    change (u.pullback l).mid = _ at hq
    change (u.pullback l).inc = _ at hq'
    change (u.pullback l).proj = _ at hq''
    have hlv : l ≫ imageMap out inn k t w = v ≫ s ≫ imageMap out inn k t w := by
      rw [← Category.assoc]
      refine comp_imageMap_eq_iff.2 ⟨hq, fun i y => ?_⟩
      rw [show (u.pullback l).inc i = _ from congrFun hq' i]
      exact range_germMap_mul _ (hG' i) y
    have hv : hX.lift l v hlv ≫ g = v := hX.lift_snd _ _ _
    have hj {l' : T ⟶ X} (h' : l' ≫ AffineSpace.homOfVector g c = x) : l' ≫ g = v := by
      rw [← AffineSpace.homOfVector_over g c, ← Category.assoc, h']
    refine ⟨hX.lift l v hlv, AffineSpace.hom_ext ?_ ?_,
      fun l' (hl' : l' ≫ AffineSpace.homOfVector g c = x) => hX.hom_ext ?_ ?_⟩
    · rw [Category.assoc, AffineSpace.homOfVector_over, hv]
    · rintro (⟨i, a, b⟩ | ⟨i, a, b⟩)
      · have := hG (hX.lift l v hlv) i
        rw [hv, hX.lift_fst, hq', ← Matrix.mul_assoc,
          show (L i).map v.appTop.hom * (u.pullback (v ≫ s)).inc i = 1 from (hs v i).retraction_mul,
          Matrix.one_mul] at this
        exact congrFun (congrFun this a) b
      · have := hH (hX.lift l v hlv) i
        rw [hv, hX.lift_fst, hq'', Matrix.mul_assoc,
          show (u.pullback (v ≫ s)).proj i * (C i).map v.appTop.hom = 1 from (hs v i).mul_section,
          Matrix.mul_one] at this
        exact congrFun (congrFun this a) b
    · rw [hX.lift_fst]
      refine (pullback_universalSequence_bijective T).1 (Eq.symm ?_)
      refine RepSequence.ext_of_mid ?_ ?_ ?_
      · have := (comp_imageMap_eq_iff.1 (hf l')).1
        rw [hj hl'] at this
        exact hq.trans this.symm
      · refine hq'.trans (funext fun i => ?_)
        have h₁ := hG l' i
        have h₂ := (hl l' i).1
        rw [hj hl'] at h₁ h₂
        rw [hl'] at h₁
        exact (congrArg _ h₁).trans h₂.symm
      · refine hq''.trans (funext fun i => ?_)
        have h₁ := hH l' i
        have h₂ := (hl l' i).2.1
        rw [hj hl'] at h₁ h₂
        rw [hl'] at h₁
        exact (congrArg (· * _) h₁).trans h₂.symm
    · rw [hv]
      exact hj hl'

/-- The matrix entries of the quotient among the coordinates of a chart. -/
def quotIndex (a : Σ h : Ω, Fin (t (inn h)) × Fin (t (out h))) : ChartIndex out inn ![t, w] :=
  .inr ⟨a.1, (⟨0, a.2.1⟩, ⟨0, a.2.2⟩), le_rfl⟩

/-- The matrix entries of the subrepresentation among the coordinates of a chart. -/
def subIndex (a : Σ h : Ω, Fin (w (inn h)) × Fin (w (out h))) : ChartIndex out inn ![t, w] :=
  .inr ⟨a.1, (⟨1, a.2.1⟩, ⟨1, a.2.2⟩), le_rfl⟩

variable (out inn k t w) in
/-- The scheme of the representations with a stable subrepresentation is covered by open charts,
which are affine spaces, with sections of `imageMap` over them. For these sections the two ends of
the exact sequence are given by some of the coordinates of the chart. -/
theorem exists_section_imageMap :
    ∃ s : (∀ i, (Σ r, Fin (![t, w] r i)) ≃ Fin ((t + w) i)) →
        (𝔸(ChartIndex out inn ![t, w]; Spec (.of k)) ⟶ sequenceScheme out inn k t w),
      (∀ σ, IsOpenImmersion (s σ ≫ imageMap out inn k t w) ∧
        IsChartPoint σ (AffineSpace.coord _)
          ((s σ ≫ imageMap out inn k t w) ≫ flagMap out inn k (t + w) ![t, w])
          (flagPoint (s σ ≫ imageMap out inn k t w)) ∧
        s σ ≫ quotMap out inn k t w = AffineSpace.reindex quotIndex _ ∧
        s σ ≫ subMap out inn k t w = AffineSpace.reindex subIndex _ ∧
        ∃ (L : ∀ i, Matrix (Fin (w i)) (Fin ((t + w) i)) _)
          (C : ∀ i, Matrix (Fin ((t + w) i)) (Fin (t i)) _),
          ∀ i, IsSplitting (((universalSequence out inn k t w).pullback (s σ)).inc i)
            (((universalSequence out inn k t w).pullback (s σ)).proj i) (L i) (C i)) ∧
      ∀ x, ∃ σ, x ∈ Set.range (s σ ≫ imageMap out inn k t w) := by
  obtain ⟨ξ, hξ, cover⟩ := exists_isOpenChart (out := out) (inn := inn) (k := k) (d := t + w)
    (ν := ![t, w])
  let E := flagFamilyRepresentableBy out inn k (t + w) ![t, w]
  choose q hq hq' hquot hsub L C hLC using fun σ => (hξ σ).2.1.exists_repSequence
  choose s hs using fun σ => (pullback_universalSequence_bijective _).2 (q σ)
  have hφ (σ) : s σ ≫ imageMap out inn k t w = E.homEquiv.symm (ξ σ) := by
    refine hom_flagScheme_ext ?_ fun i => ?_
    · rw [comp_flagMap (E.homEquiv.symm _), Equiv.apply_symm_apply, Category.assoc,
        imageMap_comp_flagMap, ← hq]
      exact congrArg RepSequence.mid (hs σ)
    · rw [flagPoint_comp_imageMap, flagPoint, Equiv.apply_symm_apply, ← hq']
      exact congrArg (fun q => q.stableFlag.part i) (hs σ)
  refine ⟨s, fun σ => ⟨?_, ?_, ?_, ?_, L σ, C σ, ?_⟩, fun x => ?_⟩
  · rw [hφ]
    exact (hξ σ).1.isOpenImmersion E
  · have h₁ := comp_flagMap (E.homEquiv.symm (ξ σ))
    have h₂ : flagPoint (E.homEquiv.symm (ξ σ)) = (ξ σ).1.2 := funext fun i => by
      rw [flagPoint, Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply] at h₁
    rw [hφ, h₁, h₂]
    exact (hξ σ).2.1
  · have h : s σ ≫ quotMap out inn k t w = (q σ).quot := congrArg RepSequence.quot (hs σ)
    rw [h]
    refine hom_repSpace_ext ?_ fun a => Matrix.ext fun p r => (hquot σ a p r).trans ?_
    · rw [(q σ).quot_over, hq, (hξ σ).2.2, AffineSpace.reindex_over]
    · exact (AffineSpace.reindex_appTop_coord quotIndex _ ⟨a, p, r⟩).symm
  · have h : s σ ≫ subMap out inn k t w = (q σ).sub := congrArg RepSequence.sub (hs σ)
    rw [h]
    refine hom_repSpace_ext ?_ fun a => Matrix.ext fun p r => (hsub σ a p r).trans ?_
    · rw [(q σ).sub_over, hq, (hξ σ).2.2, AffineSpace.reindex_over]
    · exact (AffineSpace.reindex_appTop_coord subIndex _ ⟨a, p, r⟩).symm
  · intro i
    have := hLC σ i
    rwa [← hs] at this
  · obtain ⟨σ, U, hx, b, hb⟩ := cover _ (E.homEquiv (𝟙 _)) x
    refine ⟨σ, b ⟨x, hx⟩, ?_⟩
    have : b ≫ E.homEquiv.symm (ξ σ) = U.ι := E.homEquiv.injective (by
      rw [E.homEquiv_comp, Equiv.apply_symm_apply, hb, ← E.homEquiv_comp, Category.comp_id])
    rw [hφ]
    exact congrArg (fun f : U.toScheme ⟶ _ => f ⟨x, hx⟩) this

variable (out inn k t w) in
/-- The morphism from the exact sequences `0 → W → V → T → 0` to the representations `V` with a
stable subrepresentation is smooth; its fibres are the pairs of bases of `W` and `T`. -/
theorem smoothOfRelativeDimension_imageMap : SmoothOfRelativeDimension
    (∑ᶠ i, (t i * t i + w i * w i)) (imageMap out inn k t w) := by
  obtain ⟨s, hs, cover⟩ := exists_section_imageMap out inn k t w
  have := fun σ => (hs σ).1
  let 𝒰 : (flagScheme out inn k (t + w) ![t, w]).OpenCover :=
    .mkOfCovers _ _ (fun σ => s σ ≫ imageMap out inn k t w) cover
  have : IsZariskiLocalAtTarget
      (@SmoothOfRelativeDimension.{u} (∑ᶠ i, (t i * t i + w i * w i))) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  refine IsZariskiLocalAtTarget.of_openCover 𝒰 fun σ => ?_
  obtain ⟨-, -, -, -, L, C, h⟩ := hs σ
  obtain ⟨J, _, c, hJ, hc⟩ := exists_isOpenImmersion_of_isPullback_imageMap (.of_hasPullback _ _) h
  exact smoothOfRelativeDimension_of_isOpenImmersion _ _ fun x => ⟨J, ‹_›, c, ⊤, hJ, trivial,
    MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance hc⟩

instance smooth_imageMap : Smooth (imageMap out inn k t w) :=
  (smoothOfRelativeDimension_imageMap out inn k t w).smooth

instance surjective_imageMap : Surjective (imageMap out inn k t w) where
  surj x := by
    obtain ⟨s, hs, cover⟩ := exists_section_imageMap out inn k t w
    obtain ⟨σ, y, hy⟩ := cover x
    exact ⟨s σ y, hy⟩

/-- Affine spaces over noetherian schemes are noetherian. -/
theorem isNoetherian_affineSpace (S : Scheme.{u}) [IsNoetherian S] (J : Type u) [Finite J] :
    IsNoetherian 𝔸(J; S) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (𝔸(J; S) ↘ S)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (𝔸(J; S) ↘ S)

instance isNoetherian_sequenceScheme [Finite Ω] :
    IsNoetherian (sequenceScheme out inn k t w) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian
    (quotMap out inn k t w ≫ repSpace out inn k t ↘ Spec (.of k))
  isCompact_univ := by
    obtain ⟨s, hs, cover⟩ := exists_section_imageMap out inn k t w
    have (σ : ∀ i, (Σ r, Fin (![t, w] r i)) ≃ Fin ((t + w) i)) : CompactSpace
        ↥(Limits.pullback (imageMap out inn k t w) (s σ ≫ imageMap out inn k t w)) := by
      obtain ⟨-, -, -, -, L, C, h⟩ := hs σ
      obtain ⟨J, _, c, -, hc⟩ :=
        exists_isOpenImmersion_of_isPullback_imageMap (.of_hasPullback _ _) h
      have := isNoetherian_affineSpace (Spec (.of k)) (ChartIndex out inn ![t, w])
      have := isNoetherian_affineSpace 𝔸(ChartIndex out inn ![t, w]; Spec (.of k)) J
      have := hc.base_open.isInducing.noetherianSpace
      infer_instance
    convert isCompact_iUnion fun σ => isCompact_range (Limits.pullback.fst (imageMap out inn k t w)
      (s σ ≫ imageMap out inn k t w)).continuous
    refine (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_).symm
    obtain ⟨σ, hσ⟩ := cover (imageMap out inn k t w x)
    exact ⟨σ, (Scheme.Pullback.range_fst _ _).ge hσ⟩

end ComparisonTheorems.GeometricCanonicalBasis
