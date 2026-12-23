/-
A character of the once-punctured torus that realizes no pleated surface along the triangulation
by the meridian, the longitude and a diagonal.
-/
import Canon.Lemmas.Hyperbolic.LiftedFaceVertices
import Canon.Lemmas.Hyperbolic.PleatedExamples
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.FlatTorusSpin
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.CharacterVariety.Character

/-!
# A character of the once-punctured torus that realizes no triangulation

The once-punctured torus is taken inside the flat torus `ℝ²/ℤ²`, with its spin structure of the
coordinate frame and its triangulation by the meridian, the longitude and the diagonal.  Let the
character be the trace of `diag(2, 1/2) ^ n`, where `n` is the winding number along the first
coordinate.  A pleated surface would give two matrices `A`, `B` for the two coordinate directions
and an ideal vertex `w` with `w`, `A w`, `B w` and `A B w = B A w` the vertices of a developed
square, so that `A w ≠ w`, `B w ≠ w` and `A B w ≠ w`.  The traces `5/2`, `2`, `5/2` of `A`, `B`,
`A B` give `A` and `B` a common fixed point, and this is impossible.

## Main definitions

* `Hyperbolic.Pleated.puncturedFlatTorus`, `torusTriangulation`, `torusBaseVector`, `torusSpin`.
* `Hyperbolic.Pleated.windingRep`: the homomorphism `γ ↦ diag(2, 1/2) ^ n(γ)`.

## Main statement

* `Hyperbolic.Pleated.not_realizes_torusTriangulation`: the character of `windingRep` realizes
  `torusTriangulation` in no way.
-/

open Topology Set Matrix Surface Teichmuller Manifold Manifold.PuncturedTangentBundle

open scoped Manifold OnePoint MatrixGroups

noncomputable section

attribute [local instance] Manifold.FlatTorus.finrank_euclideanSpace_two_fact

namespace Hyperbolic

namespace Pleated

/-- The once-punctured torus in the flat torus: the points other than `0`. -/
def puncturedFlatTorus : TopologicalSpace.Opens (FlatTorus 2) :=
  ⟨FlatTorus.coordinates ⁻¹' {p | p ≠ 1}, isOpen_ne.preimage FlatTorus.coordinates.continuous⟩

/-- The coordinates identify the punctured flat torus with the punctured product of circles. -/
def puncturedTorusHomeo : Surface.puncturedTorus ≃ₜ puncturedFlatTorus where
  toFun q := ⟨FlatTorus.ofCoordinates q.1, fun h => q.2
    ((FlatTorus.coordinates_ofCoordinates q.1).symm.trans h)⟩
  invFun q := ⟨FlatTorus.coordinates q.1, q.2⟩
  left_inv q := Subtype.ext (FlatTorus.coordinates_ofCoordinates q.1)
  right_inv q := Subtype.ext
    (DFunLike.congr_fun FlatTorus.ofCoordinates_comp_coordinates q.1)
  continuous_toFun :=
    (FlatTorus.ofCoordinates.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (FlatTorus.coordinates.continuous.comp continuous_subtype_val).subtype_mk _

/-- The triangulation of the punctured flat torus by the meridian, the longitude and the
diagonal. -/
def torusTriangulation : IdealTriangulation puncturedFlatTorus (Fin 2) (Fin 3) :=
  IdealTriangulation.puncturedTorus.congr puncturedTorusHomeo

/-- The first coordinate of a point of the punctured torus. -/
def torusAngle : C(puncturedFlatTorus, Circle) :=
  FlatTorus.coordFst.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The first coordinate on the two faces, in the coordinates of the square: `x 1 + x 2` below
the diagonal and `x 1` above it. -/
def squareAbscissa (φ : Fin 2) (x : idealTriangle) : ℝ :=
  if φ = 0 then (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 else (x : Fin 3 → ℝ) 1

/-- The first coordinate of a point of a face. -/
theorem torusAngle_faceMap (φ : Fin 2) (x : idealTriangle) :
    torusAngle (torusTriangulation.faceMap φ x) =
      Circle.exp (2 * Real.pi * squareAbscissa φ x) := by
  have h : torusAngle (torusTriangulation.faceMap φ x) =
      (IdealTriangulation.torusMap φ (toSimplex x)).1 :=
    congrArg Prod.fst (FlatTorus.coordinates_ofCoordinates _)
  rw [h]
  fin_cases φ
  · exact congrArg Prod.fst (IdealTriangulation.torusMap_zero _)
  · exact congrArg Prod.fst (IdealTriangulation.torusMap_one _)

/-- The base point: the middle of the diagonal. -/
def torusBasePoint : puncturedFlatTorus :=
  torusTriangulation.faceMap 0 ⟨sideAt 2 (1 / 2), sideAt_mem 2 (by norm_num) (by norm_num)⟩

/-- A nonzero tangent vector at the base point. -/
def torusBaseVector : PuncturedTangentBundle (𝓡 2) puncturedFlatTorus :=
  ⟨⟨torusBasePoint, (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟩,
    fun h => one_ne_zero (α := ℝ) ((PiLp.single_eq_zero_iff 2 (0 : Fin 2) (β := fun _ => ℝ)).mp h)⟩

/-- A nonzero tangent vector of the punctured torus, as one of the flat torus. -/
def toTorusTangent : C(PuncturedTangentBundle (𝓡 2) puncturedFlatTorus,
    PuncturedTangentBundle (𝓡 2) (FlatTorus 2)) where
  toFun v := ⟨⟨v.1.1.1, v.1.2⟩, v.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous (tangentMap (𝓡 2) (𝓡 2)
        (Subtype.val : puncturedFlatTorus → FlatTorus 2)) :=
      (contMDiff_subtype_val (n := 1)).continuous_tangentMap le_rfl
    refine (h.comp continuous_subtype_val).congr fun v => ?_
    show (⟨v.1.1.1, mfderiv (𝓡 2) (𝓡 2) (Subtype.val : puncturedFlatTorus → FlatTorus 2)
      v.1.1 v.1.2⟩ : TangentBundle (𝓡 2) (FlatTorus 2)) = ⟨v.1.1.1, v.1.2⟩
    rw [mfderiv_opens_subtype_val]
    rfl

/-- The once-punctured torus is connected: its two faces meet. -/
instance connectedSpace_puncturedFlatTorus : ConnectedSpace puncturedFlatTorus := by
  have hpre : PreconnectedSpace idealTriangle :=
    Subtype.preconnectedSpace Surface.convex_idealTriangle.isPreconnected
  have hc : ∀ φ, IsPreconnected (torusTriangulation.faceSet φ) := fun φ =>
    isPreconnected_range (torusTriangulation.continuous_faceMap φ)
  have hmeet : (torusTriangulation.faceSet 0 ∩ torusTriangulation.faceSet 1).Nonempty := by
    obtain ⟨y, y', -, -, h⟩ := Teichmuller.exists_glued_points torusTriangulation
      (f := 0) (f' := 1) (k := 2) (k' := 0) (by decide) (by rfl)
    exact ⟨_, ⟨y, rfl⟩, ⟨y', h.symm⟩⟩
  have huniv : (Set.univ : Set puncturedFlatTorus) =
      torusTriangulation.faceSet 0 ∪ torusTriangulation.faceSet 1 := by
    rw [← torusTriangulation.iUnion_faceSet]
    ext s
    simp [Fin.exists_fin_two]
  refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := ⟨torusBasePoint⟩ }
  rw [huniv]
  exact IsPreconnected.union' hmeet (hc 0) (hc 1)

/-- The spin structure of the coordinate frame. -/
def torusSpin : SpinStructureB (𝓡 2) puncturedFlatTorus torusBaseVector where
  toMonoidHom := FundamentalGroup.windingSign (FlatTorus.direction.comp toTorusTangent)
    torusBaseVector
  map_fibreCircle v e h _ hg :=
    FundamentalGroup.windingSign_eq_neg_one_of_antipodal _ hg fun z =>
      FlatTorus.direction_fibreCircle_neg (toTorusTangent v) e h z
  isOrientable := ⟨(FlatTorus.orientation 2).restrictOpens puncturedFlatTorus⟩

/-- The diagonal matrix with entries `2` and `1/2`. -/
def doubling : SL(2, ℂ) :=
  ⟨!![2, 0; 0, 2⁻¹], by simp [Matrix.det_fin_two]⟩

/-- The homomorphism `γ ↦ diag(2, 1/2) ^ n`, where `n` is the winding number of `γ` along the
first coordinate. -/
def windingRep : FundamentalGroup puncturedFlatTorus (proj torusBaseVector) →* SL(2, ℂ) :=
  (zpowersHom SL(2, ℂ) doubling).comp
    (FundamentalGroup.windingHom torusAngle (proj torusBaseVector))

/-- The trace of a matrix of `SL(2, ℂ)`. -/
def matrixTrace (M : SL(2, ℂ)) : ℂ :=
  Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℂ)

/-- The trace of a product does not depend on the order of the factors. -/
theorem matrixTrace_mul_comm (M N : SL(2, ℂ)) : matrixTrace (M * N) = matrixTrace (N * M) :=
  Matrix.trace_mul_comm M.1 N.1

/-- The value of `windingRep` is the power of the matrix by the winding number. -/
theorem trace_windingRep {γ : FundamentalGroup puncturedFlatTorus (proj torusBaseVector)} {n : ℤ}
    (h : FundamentalGroup.windingHom torusAngle (proj torusBaseVector) γ =
      Multiplicative.ofAdd n) :
    CharacterVariety.character windingRep γ = matrixTrace (doubling ^ n) := by
  show matrixTrace (windingRep γ) = _
  rw [windingRep, MonoidHom.comp_apply]
  rw [h]
  rfl

/-! ### Two matrices -/

/-- `A` and `B` make the ideal triangles `w`, `A w`, `A B w` and `w`, `B w`, `B A w` the halves of a
square: the last vertices `A B w` and `B A w` agree, and `A`, `B` and `A B` all move `w`, so that
neither triangle is degenerate. -/
def IsSquarePair (A B : SL(2, ℂ)) (w : OnePoint ℂ) : Prop :=
  SpecialLinearGroup.toGL A • w ≠ w ∧ SpecialLinearGroup.toGL B • w ≠ w ∧
    SpecialLinearGroup.toGL (A * B) • w ≠ w ∧
      SpecialLinearGroup.toGL (A * B) • w = SpecialLinearGroup.toGL (B * A) • w

/-- The translation by `c` of the ideal points of hyperbolic three-space. -/
def translation (c : ℂ) : SL(2, ℂ) :=
  ⟨!![1, c; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The translation by `c` takes `0` to `c`. -/
theorem translation_smul_zero (c : ℂ) :
    SpecialLinearGroup.toGL (translation c) • ((0 : ℂ) : OnePoint ℂ) = (c : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  refine (if_neg ?_).trans (congrArg _ ?_)
  · show ¬((0 : ℂ) * 0 + 1 = 0)
    simp
  · show ((1 : ℂ) * 0 + c) / (0 * 0 + 1) = c
    simp

/-- The translations by `1` and by `i` make a square from the vertex `0`. -/
theorem isSquarePair_translation :
    IsSquarePair (translation 1) (translation Complex.I) ((0 : ℂ) : OnePoint ℂ) := by
  have hmul : ∀ c d, translation c * translation d = translation (d + c) := fun c d =>
    Subtype.ext (show (translation c).1 * (translation d).1 = _ by simp [translation])
  unfold IsSquarePair
  simp only [hmul, translation_smul_zero, ne_eq, OnePoint.coe_eq_coe]
  refine ⟨one_ne_zero, Complex.I_ne_zero, fun h => ?_, add_comm _ _⟩
  simpa using congrArg Complex.im h

/-- The trace is invariant under conjugation. -/
theorem matrixTrace_conj (P M : SL(2, ℂ)) : matrixTrace (P * M * P⁻¹) = matrixTrace M := by
  rw [matrixTrace_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The condition is invariant under conjugation. -/
theorem IsSquarePair.conj {A B : SL(2, ℂ)} {w : OnePoint ℂ} (h : IsSquarePair A B w)
    (P : SL(2, ℂ)) :
    IsSquarePair (P * A * P⁻¹) (P * B * P⁻¹) (SpecialLinearGroup.toGL P • w) := by
  have hsmul : ∀ M : SL(2, ℂ),
      SpecialLinearGroup.toGL (P * M * P⁻¹) • SpecialLinearGroup.toGL P • w =
        SpecialLinearGroup.toGL P • SpecialLinearGroup.toGL M • w := by
    intro M
    rw [smul_smul, smul_smul, ← map_mul, ← map_mul, inv_mul_cancel_right]
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold IsSquarePair
  rw [conj_mul, conj_mul, hsmul, hsmul, hsmul, hsmul]
  exact ⟨fun e => h1 (MulAction.injective _ e), fun e => h2 (MulAction.injective _ e),
    fun e => h3 (MulAction.injective _ e), congrArg _ h4⟩

/-- Matrices `A` and `B` with the traces `5/2`, `2` and `5/2` of `A`, `B` and `A B` make no square
from the vertex `∞`, if the first entry of `B` is `1`. -/
theorem not_isSquarePair_infty_of_entry_eq_one {A B : SL(2, ℂ)} (hA : matrixTrace A = 5 / 2)
    (hB : matrixTrace B = 2) (hAB : matrixTrace (A * B) = 5 / 2) (hp : B 0 0 = 1) :
    ¬ IsSquarePair A B ∞ := by
  rintro ⟨-, hBinf, hABinf, hcomm⟩
  have dA := Geodesic.det_eq A
  have dB := Geodesic.det_eq B
  obtain ⟨e00, e01, e10, e11⟩ := Geodesic.mul_entries A B
  obtain ⟨f00, -, f10, -⟩ := Geodesic.mul_entries B A
  have hc : ∀ M : SL(2, ℂ), SpecialLinearGroup.toGL M • (∞ : OnePoint ℂ) ≠ ∞ → M 1 0 ≠ 0 := by
    intro M hM h0
    exact hM (by rw [OnePoint.smul_infty_eq_ite]; exact if_pos h0)
  have hinf : ∀ M : SL(2, ℂ), M 1 0 ≠ 0 →
      SpecialLinearGroup.toGL M • (∞ : OnePoint ℂ) = ((M 0 0 / M 1 0 : ℂ) : OnePoint ℂ) := by
    intro M hM
    rw [OnePoint.smul_infty_eq_ite]
    exact if_neg hM
  have hr := hc B hBinf
  have hne := hc (A * B) hABinf
  have hne' : (B * A) 1 0 ≠ 0 := hc (B * A) (hcomm ▸ hABinf)
  rw [hinf _ hne, hinf _ hne', OnePoint.coe_eq_coe, div_eq_div_iff hne hne'] at hcomm
  rw [matrixTrace, Matrix.trace_fin_two] at hA hB hAB
  have hs : B 1 1 = 1 := by linear_combination hB - hp
  have hq : B 0 1 = 0 := by
    have h : B 0 1 * B 1 0 = 0 := by rw [hp, hs] at dB; linear_combination -dB
    exact (mul_eq_zero.mp h).resolve_right hr
  rw [e00, e11, hp, hs, hq] at hAB
  have hb : A 0 1 = 0 := by
    have h : A 0 1 * B 1 0 = 0 := by linear_combination hAB - hA
    exact (mul_eq_zero.mp h).resolve_right hr
  rw [e00, e10, f00, f10, hp, hs, hq, hb] at hcomm
  rw [hb] at dA
  have hne0 : A 0 0 * B 1 0 ≠ 0 :=
    mul_ne_zero (fun h => by rw [h] at dA; simp at dA) hr
  have heq : (A 0 0 - A 1 1) * (A 0 0 * B 1 0) = 0 := by linear_combination hcomm
  have hd : A 0 0 = A 1 1 := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hne0)
  rw [← hd] at hA dA
  have h54 : A 0 0 = 5 / 4 := by linear_combination hA / 2
  rw [h54] at dA
  norm_num at dA

/-- Matrices `A` and `B` with the traces `5/2`, `2` and `5/2` of `A`, `B` and `A B` make no square:
move `w` to `∞` and translate. -/
theorem not_isSquarePair {A B : SL(2, ℂ)} (hA : matrixTrace A = 5 / 2) (hB : matrixTrace B = 2)
    (hAB : matrixTrace (A * B) = 5 / 2) (w : OnePoint ℂ) : ¬ IsSquarePair A B w := by
  have hconj : ∀ {A B : SL(2, ℂ)} (P : SL(2, ℂ)), matrixTrace (A * B) = 5 / 2 →
      matrixTrace (P * A * P⁻¹ * (P * B * P⁻¹)) = 5 / 2 := fun P h => by
    rwa [conj_mul, matrixTrace_conj]
  have key : ∀ {A B : SL(2, ℂ)}, matrixTrace A = 5 / 2 → matrixTrace B = 2 →
      matrixTrace (A * B) = 5 / 2 → ¬ IsSquarePair A B ∞ := by
    intro A B hA hB hAB h
    have hr : B 1 0 ≠ 0 := fun h0 =>
      h.2.1 (by rw [OnePoint.smul_infty_eq_ite]; exact if_pos h0)
    let t : ℂ := (1 - B 0 0) / B 1 0
    let P : SL(2, ℂ) := translation t
    have hfix : SpecialLinearGroup.toGL P • (∞ : OnePoint ℂ) = ∞ := by
      rw [OnePoint.smul_infty_eq_ite]
      exact if_pos rfl
    have hP := h.conj P
    rw [hfix] at hP
    refine not_isSquarePair_infty_of_entry_eq_one ((matrixTrace_conj P A).trans hA)
      ((matrixTrace_conj P B).trans hB) (hconj P hAB) ?_ hP
    obtain ⟨e00, -, -, -⟩ := Geodesic.mul_entries (P * B) P⁻¹
    obtain ⟨f00, f01, -, -⟩ := Geodesic.mul_entries P B
    have i00 : P⁻¹ 0 0 = 1 := by
      show Matrix.adjugate !![(1 : ℂ), t; 0, 1] 0 0 = 1
      simp [Matrix.adjugate_fin_two]
    have i10 : P⁻¹ 1 0 = 0 := by
      show Matrix.adjugate !![(1 : ℂ), t; 0, 1] 1 0 = 0
      simp [Matrix.adjugate_fin_two]
    rw [e00, f00, f01, i00, i10]
    show (1 * B 0 0 + t * B 1 0) * 1 + _ * 0 = 1
    simp only [t]
    field_simp
    ring
  intro h
  induction w using OnePoint.rec with
  | infty => exact key hA hB hAB h
  | coe z =>
    let P : SL(2, ℂ) := ⟨!![0, -1; 1, -z], by simp [Matrix.det_fin_two]⟩
    have hfix : SpecialLinearGroup.toGL P • (z : OnePoint ℂ) = ∞ := by
      rw [OnePoint.smul_some_eq_ite]
      refine if_pos ?_
      show (1 : ℂ) * z + -z = 0
      ring
    have hP := h.conj P
    rw [hfix] at hP
    exact key ((matrixTrace_conj P A).trans hA) ((matrixTrace_conj P B).trans hB) (hconj P hAB) hP

/-! ### The pleated surface -/

/-- The winding number of the class of a covering transformation, from an angle on the cover. -/
theorem windingHom_deckClass {X : Type*} [TopologicalSpace X] {S : Type*} [TopologicalSpace S]
    {p : C(X, S)} {x₀' x y : X} {x₀ : S} (h₀ : p x₀' = x₀) (a : Path x₀' x) (b : Path x₀' y)
    (h : p x = p y) (d : C(S, Circle)) (θ : C(X, ℝ)) (hθ : ∀ z, Circle.exp (θ z) = d (p z))
    (k : ℤ) (hk : θ x = θ y + k * (2 * Real.pi)) :
    FundamentalGroup.windingHom d x₀ (deckClass p h₀ a b h) = Multiplicative.ofAdd k := by
  let shift : C(X, ℝ) := ⟨fun z => θ z + k * (2 * Real.pi), θ.continuous.add continuous_const⟩
  let Γ : Path (θ x₀') (shift x₀') :=
    (a.map θ.continuous).trans ((b.symm.map shift.continuous).cast hk rfl)
  refine FundamentalGroup.windingHom_mk_eq d _ Γ.toContinuousMap (fun t => ?_) k ?_
  · show Circle.exp (Γ t) = _
    simp only [Γ, Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply,
      Function.comp_apply]
    split_ifs
    · exact hθ _
    · show Circle.exp (θ _ + k * (2 * Real.pi)) = _
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      exact hθ _
  · show Γ 1 = Γ 0 + _
    rw [Γ.source, Γ.target]
    rfl

/-- **No pleated surface has the character of `windingRep`.** -/
theorem not_realizes_torusTriangulation :
    ¬ RealizesIdealTriangulation torusTriangulation
      (CharacterVariety.character windingRep) := by
  rintro ⟨ρ, hρ, X, _, p, x₀', f, hf⟩
  obtain ⟨hcov, hsurj, hsc, -, -, h₀, -⟩ := id hf
  have := locallyPathConnectedSpace_of_idealTriangulation torusTriangulation
  have := hcov.locallyPathConnectedSpace
  have hexp : IsCoveringMap Circle.exp := Circle.isAddQuotientCoveringMap_exp.isCoveringMap
  obtain ⟨s₀, hs₀⟩ := Circle.exp_surjective (torusAngle (p x₀'))
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    hexp.existsUnique_continuousMap_lifts (torusAngle.comp p) x₀' s₀ hs₀
  have hθ' : ∀ z, Circle.exp (θ z) = torusAngle (p z) := fun z => congrFun hθ z
  -- on a lifted face the angle is the abscissa up to a constant
  have hface : ∀ {φ : Fin 2} {J : idealTriangle → X}, IsFaceLift torusTriangulation p φ J →
      ∀ y y', θ (J y) - θ (J y') = 2 * Real.pi * (squareAbscissa φ y - squareAbscissa φ y') := by
    intro φ J hJ y y'
    have : PreconnectedSpace idealTriangle :=
      Subtype.preconnectedSpace Surface.convex_idealTriangle.isPreconnected
    have hc : Continuous (squareAbscissa φ) := by
      unfold squareAbscissa
      have hi : ∀ i, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
        (continuous_apply i).comp continuous_subtype_val
      split_ifs
      · exact (hi 1).add (hi 2)
      · exact hi 1
    let c := θ (J y') - 2 * Real.pi * squareAbscissa φ y'
    have hcexp : Circle.exp c = 1 := by
      rw [Circle.exp_sub, hθ', hJ.2, torusAngle_faceMap, div_self']
    have hG : Continuous fun z => 2 * Real.pi * squareAbscissa φ z + c :=
      (continuous_const.mul hc).add continuous_const
    have heq := hexp.eq_of_comp_eq (g₁ := fun z => θ (J z))
      (g₂ := fun z => 2 * Real.pi * squareAbscissa φ z + c) (θ.continuous.comp hJ.1) hG
      (funext fun z => by
        simp only [Function.comp_apply]
        rw [Circle.exp_add, hcexp, mul_one, hθ', hJ.2, torusAngle_faceMap])
      y' (by simp [c])
    have h1 : θ (J y) = 2 * Real.pi * squareAbscissa φ y + c := congrFun heq y
    rw [h1]
    ring
  let m : ∀ k : Fin 3, idealTriangle := fun k => sidePoint k ⟨1 / 2, by norm_num, by norm_num⟩
  have hglue : ∀ {φ φ' : Fin 2} {k k' : Fin 3}, (φ, k) ≠ (φ', k') →
      torusTriangulation.side φ k = torusTriangulation.side φ' k' →
      torusTriangulation.faceMap φ (m k) = torusTriangulation.faceMap φ' (m k') := by
    intro φ φ' k k' hne hs
    have h := faceMap_sidePoint_eq torusTriangulation hne hs ⟨1 / 2, by norm_num, by norm_num⟩
    refine h.trans (congrArg _ (congrArg (Teichmuller.sidePoint k') (Subtype.ext ?_)))
    show (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  have hm : ∀ k, (m k : Fin 3 → ℝ) (k + 2) = 0 := fun k => sidePoint_add_two k _
  -- the four faces
  obtain ⟨x₁, hx₁⟩ := hsurj (torusTriangulation.faceMap 0 (m 0))
  obtain ⟨J, hJ, -⟩ := exists_isFaceLift torusTriangulation hcov 0 (m 0) hx₁
  have hne₁ : ((0 : Fin 2), (2 : Fin 3)) ≠ (1, 0) := by decide
  have hne₂ : ((0 : Fin 2), (0 : Fin 3)) ≠ (1, 1) := by decide
  have hne₃ : ((0 : Fin 2), (1 : Fin 3)) ≠ (1, 2) := by decide
  obtain ⟨J', hJ', hd⟩ := exists_adjacent_lift torusTriangulation hcov hne₁ rfl hJ
  obtain ⟨K, hK, hb⟩ := exists_adjacent_lift torusTriangulation hcov hne₂ rfl hJ
  obtain ⟨L, hL, hr⟩ := exists_adjacent_lift torusTriangulation hcov hne₃ rfl hJ
  have hinj : ∀ φ, Function.Injective (torusTriangulation.side φ) := by
    intro φ a b
    show IdealTriangulation.torusSide φ a = IdealTriangulation.torusSide φ b → a = b
    revert φ a b
    decide
  obtain ⟨w, hwinj, hw⟩ := exists_injective_hasIdealVertex hf (hinj 0) hJ
  obtain ⟨u, huinj, hu⟩ := exists_injective_hasIdealVertex hf (hinj 1) hJ'
  -- the two covering transformations
  let P : ∀ z, Path x₀' z := fun z => PathConnectedSpace.somePath x₀' z
  have hyA : p (J' (m 0)) = p (L (m 0)) := (hJ'.2 _).trans (hL.2 _).symm
  have hyG : p (J' (m 0)) = p (K (m 0)) := (hJ'.2 _).trans (hK.2 _).symm
  let a := deckClass p h₀ (P (J' (m 0))) (P (L (m 0))) hyA
  let g := deckClass p h₀ (P (J' (m 0))) (P (K (m 0))) hyG
  have hLw : ∀ i, HasIdealVertex (fun y => f (L y)) i (SpecialLinearGroup.toGL (ρ a) • u i) :=
    fun i => ((hu i).smul (ρ a)).congr' (Filter.Eventually.of_forall fun y =>
      (exists_smul_eq_lift hf h₀ hJ' hL (m 0) _ _ hyA y).symm)
  have hKw : ∀ i, HasIdealVertex (fun y => f (K y)) i (SpecialLinearGroup.toGL (ρ g) • u i) :=
    fun i => ((hu i).smul (ρ g)).congr' (Filter.Eventually.of_forall fun y =>
      (exists_smul_eq_lift hf h₀ hJ' hK (m 0) _ _ hyG y).symm)
  -- common ends
  have r₁ : w 0 = u 0 := HasIdealVertex.eq_of_adjacent hne₁ rfl hd (hw 0) (hu 0)
  have r₂ : u 1 = w 2 := HasIdealVertex.eq_of_adjacent hne₁.symm rfl
    (fun y y' h h' e => (hd y' y h' h e.symm).symm) (hu 1) (hw 2)
  have r₃ : w 1 = SpecialLinearGroup.toGL (ρ g) • u 1 :=
    HasIdealVertex.eq_of_adjacent hne₂ rfl hb (hw 1) (hKw 1)
  have r₄ : SpecialLinearGroup.toGL (ρ g) • u 2 = w 0 := HasIdealVertex.eq_of_adjacent hne₂.symm rfl
    (fun y y' h h' e => (hb y' y h' h e.symm).symm) (hKw 2) (hw 0)
  have r₅ : w 2 = SpecialLinearGroup.toGL (ρ a) • u 2 :=
    HasIdealVertex.eq_of_adjacent hne₃ rfl hr (hw 2) (hLw 2)
  have r₆ : SpecialLinearGroup.toGL (ρ a) • u 0 = w 1 := HasIdealVertex.eq_of_adjacent hne₃.symm rfl
    (fun y y' h h' e => (hr y' y h' h e.symm).symm) (hLw 0) (hw 1)
  -- winding numbers
  have e₁ := congrArg θ (hd (m 2) (m 0) (hm 2) (hm 0) (hglue hne₁ rfl))
  have e₂ := congrArg θ (hb (m 0) (m 1) (hm 0) (hm 1) (hglue hne₂ rfl))
  have e₃ := congrArg θ (hr (m 1) (m 2) (hm 1) (hm 2) (hglue hne₃ rfl))
  have v : ∀ φ : Fin 2, ∀ k : Fin 3, squareAbscissa φ (m k) =
      (![![1 / 2, 1, 1 / 2], ![1 / 2, 1 / 2, 0]] : Fin 2 → Fin 3 → ℝ) φ k := by
    intro φ k
    fin_cases φ <;> fin_cases k <;>
      simp [squareAbscissa, m, Teichmuller.sidePoint, sideAt] <;> norm_num
  have d₁ := hface hJ (m 2) (m 0)
  have d₃ := hface hJ (m 1) (m 0)
  have d₄ := hface hK (m 0) (m 1)
  have d₅ := hface hL (m 0) (m 2)
  simp only [v, Fin.isValue, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    at d₁ d₃ d₄ d₅
  have wA : FundamentalGroup.windingHom torusAngle (proj torusBaseVector) a =
      Multiplicative.ofAdd (-1) :=
    windingHom_deckClass h₀ _ _ hyA torusAngle θ hθ' (-1) (by push_cast; linarith)
  have wG : FundamentalGroup.windingHom torusAngle (proj torusBaseVector) g =
      Multiplicative.ofAdd 0 :=
    windingHom_deckClass h₀ _ _ hyG torusAngle θ hθ' 0 (by push_cast; linarith)
  -- the contradiction
  have t₁ : matrixTrace (doubling ^ (-1 : ℤ)) = (5 / 2 : ℂ) := by
    rw [_root_.zpow_neg_one]
    show Matrix.trace (Matrix.adjugate !![(2 : ℂ), 0; 0, 2⁻¹]) = _
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    norm_num
  have t₀ : matrixTrace (doubling ^ (0 : ℤ)) = (2 : ℂ) := by
    rw [_root_.zpow_zero]
    show Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2
    rw [Matrix.trace_one]
    simp
  have tr : ∀ γ n, FundamentalGroup.windingHom torusAngle (proj torusBaseVector) γ =
      Multiplicative.ofAdd n → matrixTrace (ρ γ) = matrixTrace (doubling ^ n) := by
    intro γ n hn
    rw [← trace_windingRep hn, ← hρ]
    rfl
  refine not_isSquarePair (A := ρ a) (B := ρ g⁻¹) ?_ ?_ ?_ (w 0) ⟨?_, ?_, ?_, ?_⟩
  · rw [tr a _ wA, t₁]
  · rw [tr g⁻¹ 0 (by rw [map_inv, wG]; rfl), t₀]
  · rw [← map_mul, tr (a * g⁻¹) (-1) (by rw [map_mul, map_inv, wA, wG]; rfl), t₁]
  all_goals
    have rG : SpecialLinearGroup.toGL (ρ g⁻¹) • w 0 = u 2 := by
      rw [← r₄, smul_smul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_smul]
    have rA : SpecialLinearGroup.toGL (ρ a) • w 0 = w 1 := by rw [r₁, r₆]
  · rw [rA]
    exact fun e => absurd (hwinj e) (by decide)
  · rw [rG, r₁]
    exact fun e => absurd (huinj e) (by decide)
  · rw [map_mul, mul_smul, rG, ← r₅]
    exact fun e => absurd (hwinj e) (by decide)
  · rw [map_mul, mul_smul, rG, ← r₅, map_mul, mul_smul, rA, r₃, smul_smul, ← map_mul, ← map_mul,
      inv_mul_cancel, map_one, map_one, one_smul, r₂]

end Pleated

end Hyperbolic

end
