/-
The orientation of a manifold glued along collars.
-/
import Canon.Lemmas.Links2.CollarGluing.Inclusion
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# Orientations of manifolds glued along collars

Let `c : Published2.CollarGluing I J X X' Y` be gluing data for oriented manifolds `X`, `X'` and `Y`
such that the collar of `X` reverses the product orientation of `[0, ∞) × Y` and the collar of `X'`
preserves it.  Then the glued manifold has exactly one orientation that both inclusions preserve.

## Main results

* `Published2.CollarGluing.existsUnique_orientation`: the orientation of the glued manifold.
-/

open Set Function Topology Filter Module Manifold
open scoped ContDiff

noncomputable section

namespace Published2.CollarGluing

section Pushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

/-- If the differential of a `C¹` map at `x₀` carries an orientation `w` of the model vector space
to `w'`, then so does, for every `x` near `x₀`, the differential at `x` read in the charts at `x₀`
and `f x₀`.  The model spaces may lie in any universes. -/
theorem eventually_carriesOrientation_inTangentCoordinates [FiniteDimensional ℝ E] {f : M → M'}
    {x₀ : M} (hf : ContMDiffAt I I' 1 f x₀) {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))}
    (h : CarriesOrientation w w' (mfderiv I I' f x₀)) :
    ∀ᶠ x in 𝓝 x₀, CarriesOrientation w w'
      (inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x) := by
  refine (hf.mfderiv_const (m := 0) le_rfl).continuousAt.eventually ?_
  have h0 : inTangentCoordinates I I' id f (mfderiv I I' f) x₀ x₀ = mfderiv I I' f x₀ := by
    ext v
    rw [inTangentCoordinates_eq (I := I) (I' := I') id f (mfderiv I I' f) (mem_chart_source H x₀)
      (mem_chart_source H' (f x₀))]
    change tangentCoordChange I' (f x₀) (f x₀) (f x₀)
      (mfderiv I I' f x₀ (tangentCoordChange I x₀ x₀ x₀ v)) = _
    rw [tangentCoordChange_self (mem_extChartAt_source (I := I) x₀)]
    exact tangentCoordChange_self (mem_extChartAt_source (I := I') (f x₀))
  rw [h0]
  exact CarriesOrientation.eventually h

/-- Let `τ` assign an orientation to every tangent space of `M'`, and let `f` be a local
diffeomorphism at `x₀` whose differential carries the orientation `o` of `M` to `τ` at the points
near `x₀`.  Then `τ` is constant near `f x₀`, read in charts. -/
theorem eventually_map_tangentCoordChange [FiniteDimensional ℝ E] (o : Orientation I M) {f : M → M'}
    {x₀ : M} (hf : IsLocalDiffeomorphAt I I' ∞ f x₀)
    (τ : ∀ y : M', _root_.Orientation ℝ (TangentSpace I' y) (Fin (finrank ℝ E')))
    (hτ : ∀ᶠ x in 𝓝 x₀, CarriesOrientation (E := E) (E' := E') (o.toFun x) (τ (f x))
      (mfderiv I I' f x)) :
    ∀ᶠ y in 𝓝 (f x₀), ∃ B : TangentSpace I' y ≃ₗ[ℝ] TangentSpace I' (f x₀),
      (∀ v, B v = tangentCoordChange I' y (f x₀) y v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E')) B (τ y) = τ (f x₀) := by
  have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  have h2 : ∀ᶠ x in 𝓝 x₀, f x ∈ (chartAt H' (f x₀)).source :=
    hf.contMDiffAt.continuousAt.eventually
      ((chartAt H' (f x₀)).open_source.mem_nhds (mem_chart_source H' (f x₀)))
  have h3 := eventually_carriesOrientation_inTangentCoordinates
    (hf.contMDiffAt.of_le (by simp)) hτ.self_of_nhds
  filter_upwards [image_mem_nhds_of_isLocalDiffeomorphAt hf
    (h3.and ((o.locally_const x₀).and (hτ.and (h1.and h2))))] with y hy
  obtain ⟨x, ⟨⟨C, hC, hCw⟩, ⟨G, hG, hGo⟩, ⟨A, hA, hAτ⟩, hx, hx'⟩, rfl⟩ := hy
  have hB : ∀ v : E', A.symm.trans (G.trans C) v = tangentCoordChange I' (f x) (f x₀) (f x) v := by
    intro v
    refine (hC _).trans ?_
    rw [inTangentCoordinates_eq (I := I) (I' := I') id f (mfderiv I I' f) hx hx']
    refine congrArg (tangentCoordChange I' (f x) (f x₀) (f x)) ?_
    refine Eq.trans (congrArg (mfderiv I I' f x) ?_) ((hA _).symm.trans (A.apply_symm_apply v))
    exact (congrArg (tangentCoordChange I x₀ x x) (hG _)).trans
      ((tangentCoordChangeEquiv (I := I) hx).symm_apply_apply _)
  refine ⟨A.symm.trans (G.trans C), hB, ?_⟩
  refine Eq.trans (congrArg (_root_.Orientation.map (Fin (finrank ℝ E')) _) hAτ.symm) ?_
  refine Eq.trans ?_ hCw
  refine Eq.trans ?_ (congrArg (_root_.Orientation.congr C) hGo)
  exact (Orientation.reindex_map_map_eq C.finrank_eq A G C (A.symm.trans (G.trans C))
    (fun v => congrArg (fun t => C (G t)) (A.symm_apply_apply v).symm) (o.toFun x)).symm

end Pushforward

section Tube

/-- The inclusion of the half line into the line preserves orientation, also at the end point. -/
theorem preservesAt_halfLineCoord (t : EuclideanHalfSpace 1) :
    BordismB.halfLine.PreservesAt lineOrientation halfLineCoord t := by
  have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
    simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  refine Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin (finrank_self ℝ)
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ) rfl rfl ?_
  rw [(hasMFDerivAt_halfLineCoord t).mfderiv]
  exact hdet.symm ▸ one_pos

/-- The reflected inclusion of the half line into the line reverses orientation. -/
theorem preservesAt_neg_halfLineCoord (t : EuclideanHalfSpace 1) :
    BordismB.halfLine.PreservesAt (-lineOrientation) (fun t => -halfLineCoord t) t := by
  have h : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => -s) (halfLineCoord t)
      (-ContinuousLinearMap.id ℝ ℝ) :=
    (hasFDerivAt_id (𝕜 := ℝ) (halfLineCoord t)).neg.hasMFDerivAt
  exact Orientation.PreservesAt.comp (g := fun s : ℝ => -s)
    (Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl h.mfderiv (by simp))
    (preservesAt_halfLineCoord t) h.mdifferentiableAt
    (hasMFDerivAt_halfLineCoord t).mdifferentiableAt

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- The inclusion of the half cylinder `[0, ∞) × N` into the cylinder `ℝ × N` preserves
orientation. -/
theorem preservesAt_halfCylinder (oN : Orientation J N) (p : EuclideanHalfSpace 1 × N) :
    (BordismB.halfLine.prod oN).PreservesAt (lineOrientation.prod oN)
      (Prod.map halfLineCoord id) p :=
  Orientation.PreservesAt.prodMap (preservesAt_halfLineCoord p.1)
    (Orientation.preservesAt_id oN p.2) (hasMFDerivAt_halfLineCoord p.1).mdifferentiableAt
    mdifferentiableAt_id

/-- The reflected inclusion of the half cylinder `[0, ∞) × N` into the cylinder `ℝ × N` reverses
orientation. -/
theorem preservesAt_neg_halfCylinder (oN : Orientation J N) (p : EuclideanHalfSpace 1 × N) :
    (BordismB.halfLine.prod oN).PreservesAt (-(lineOrientation.prod oN))
      (Prod.map (fun t => -halfLineCoord t) id) p := by
  rw [← Orientation.neg_prod]
  exact Orientation.PreservesAt.prodMap (preservesAt_neg_halfLineCoord p.1)
    (Orientation.preservesAt_id oN p.2) (hasMFDerivAt_halfLineCoord p.1).neg.mdifferentiableAt
    mdifferentiableAt_id

end Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] (c : CollarGluing I J X X' Y)

variable [FiniteDimensional ℝ E'] {o : Orientation I X} {o' : Orientation I X'}
  {oY : Orientation J Y}

omit [FiniteDimensional ℝ E'] in
/-- The collar of `X`, run backwards, is differentiable on `(-∞, 0) × Y`. -/
theorem mdifferentiableAt_left_neg {s : ℝ} (hs : s < 0) (y : Y) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I (fun q : ℝ × Y => c.left (halfLineMk (-q.1), q.2))
      (s, y) :=
  (c.isLocalDiffeomorph_left.mdifferentiable (by simp) _).comp (s, y)
    (mdifferentiableAt_halfLineMk_neg_prod hs)

omit [FiniteDimensional ℝ E'] in
/-- The collar of `X'` is differentiable on `(0, ∞) × Y`. -/
theorem mdifferentiableAt_right_pos {s : ℝ} (hs : 0 < s) (y : Y) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I (fun q : ℝ × Y => c.right (halfLineMk q.1, q.2))
      (s, y) :=
  (c.isLocalDiffeomorph_right.mdifferentiable (by simp) _).comp (s, y)
    (mdifferentiableAt_halfLineMk_prod hs)

/-- If the collar of `X` reverses orientation, then the collar of `X` run backwards preserves it:
the map `(s, y) ↦ left (-s, y)` from `(-∞, 0) × Y` to `X`. -/
theorem preservesAt_left_neg (hl : (BordismB.halfLine.prod oY).Reverses o c.left) {s : ℝ}
    (hs : s < 0) (y : Y) : (lineOrientation.prod oY).PreservesAt o
      (fun q : ℝ × Y => c.left (halfLineMk (-q.1), q.2)) (s, y) := by
  have hj : (Prod.map (fun t => -halfLineCoord t) id (halfLineMk (-s), y) : ℝ × Y) = (s, y) := by
    simp [hs.le]
  have h := Orientation.PreservesAt.of_comp_right (o' := -(lineOrientation.prod oY)) (o'' := -o)
    (ψ := fun q : ℝ × Y => c.left (halfLineMk (-q.1), q.2))
    (preservesAt_neg_halfCylinder oY (halfLineMk (-s), y))
    ((hl (halfLineMk (-s), y)).congr_of_eventuallyEq (.of_forall fun q => by simp))
    (by rw [hj]; exact c.mdifferentiableAt_left_neg hs y)
    (((contMDiff_halfLineCoord (n := 1)).neg.prodMap contMDiff_id).mdifferentiableAt
      one_ne_zero)
  rw [hj] at h
  exact Orientation.preservesAt_neg_neg_iff.1 h

/-- The collar of `X'` preserves orientation as a map from `(0, ∞) × Y`. -/
theorem preservesAt_right_pos (hr : (BordismB.halfLine.prod oY).Preserves o' c.right) {s : ℝ}
    (hs : 0 < s) (y : Y) : (lineOrientation.prod oY).PreservesAt o'
      (fun q : ℝ × Y => c.right (halfLineMk q.1, q.2)) (s, y) := by
  have hj : (Prod.map halfLineCoord id (halfLineMk s, y) : ℝ × Y) = (s, y) := by simp [hs.le]
  have h := Orientation.PreservesAt.of_comp_right (o' := lineOrientation.prod oY) (o'' := o')
    (ψ := fun q : ℝ × Y => c.right (halfLineMk q.1, q.2))
    (preservesAt_halfCylinder oY (halfLineMk s, y))
    ((hr (halfLineMk s, y)).congr_of_eventuallyEq (.of_forall fun q => by simp))
    (by rw [hj]; exact c.mdifferentiableAt_right_pos hs y)
    (((contMDiff_halfLineCoord (n := 1)).prodMap contMDiff_id).mdifferentiableAt
      one_ne_zero)
  rwa [hj] at h

/-- If the collar of `X` reverses the product orientation of `[0, ∞) × Y` and the collar of `X'`
preserves it, then the glued manifold has an orientation that both inclusions preserve. -/
theorem exists_orientation [FiniteDimensional ℝ E]
    (hl : (BordismB.halfLine.prod oY).Reverses o c.left)
    (hr : (BordismB.halfLine.prod oY).Preserves o' c.right) :
    ∃ oS : Orientation I c.Space, o.Preserves oS c.inl ∧ o'.Preserves oS c.inr := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the orientation of each tangent space
  have hex : ∀ p : c.Space, ∃ w : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      (∀ x, (x ∉ range fun y => c.left (0, y)) → c.inl x = p →
        CarriesOrientation (E := E) (E' := E) (o.toFun x) w (mfderiv I I c.inl x)) ∧
      (∀ x, (x ∉ range fun y => c.right (0, y)) → c.inr x = p →
        CarriesOrientation (E := E) (E' := E) (o'.toFun x) w (mfderiv I I c.inr x)) ∧
      ∀ y, c.bicollar (0, y) = p → CarriesOrientation (E := ℝ × E') (E' := E)
        ((lineOrientation.prod oY).toFun (0, y)) w
          (mfderiv (𝓘(ℝ, ℝ).prod J) I c.bicollar (0, y)) := by
    intro p
    rcases c.exists_inl_or_inr_or_seam p with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨w, hw⟩ := exists_carriesOrientation (E := E) (E' := E) (o.toFun x)
        (L := mfderiv I I c.inl x)
        ((c.isLocalDiffeomorphAt_inl hx).mfderivToContinuousLinearEquiv hn).bijective
      refine ⟨w, fun x₁ _ h => ?_, fun x₁ _ h => ?_, fun y h => ?_⟩
      · obtain rfl := c.injective_inl h
        exact hw
      · obtain ⟨y, h, -⟩ := c.inl_eq_inr_iff.1 h.symm
        exact absurd ⟨y, h.symm⟩ hx
      · rw [c.bicollar_zero] at h
        exact absurd ⟨y, c.injective_inl h⟩ hx
    · obtain ⟨w, hw⟩ := exists_carriesOrientation (E := E) (E' := E) (o'.toFun x)
        (L := mfderiv I I c.inr x)
        ((c.isLocalDiffeomorphAt_inr hx).mfderivToContinuousLinearEquiv hn).bijective
      refine ⟨w, fun x₁ _ h => ?_, fun x₁ _ h => ?_, fun y h => ?_⟩
      · obtain ⟨y, -, h⟩ := c.inl_eq_inr_iff.1 h
        exact absurd ⟨y, h.symm⟩ hx
      · obtain rfl := c.injective_inr h
        exact hw
      · rw [c.bicollar_zero, c.inl_left_zero] at h
        exact absurd ⟨y, c.injective_inr h⟩ hx
    · obtain ⟨w, hw⟩ := exists_carriesOrientation (E := ℝ × E') (E' := E)
        ((lineOrientation.prod oY).toFun (0, y))
        (L := mfderiv (𝓘(ℝ, ℝ).prod J) I c.bicollar (0, y))
        ((c.isLocalDiffeomorph_bicollar (0, y)).mfderivToContinuousLinearEquiv hn).bijective
      refine ⟨w, fun x hx h => ?_, fun x hx h => ?_, fun y₁ h => ?_⟩
      · rw [c.bicollar_zero] at h
        exact absurd ⟨y, (c.injective_inl h).symm⟩ hx
      · rw [c.bicollar_zero, c.inl_left_zero] at h
        exact absurd ⟨y, (c.injective_inr h).symm⟩ hx
      · obtain rfl := (Prod.mk.inj (c.isOpenEmbedding_bicollar.injective h)).2
        exact hw
  choose τ hτ₁ hτ₂ hτ₃ using hex
  -- the two-sided collar carries the orientation of the cylinder to `τ`
  have hτβ : ∀ p : ℝ × Y, CarriesOrientation (E := ℝ × E') (E' := E)
      ((lineOrientation.prod oY).toFun p) (τ (c.bicollar p))
        (mfderiv (𝓘(ℝ, ℝ).prod J) I c.bicollar p) := by
    rintro ⟨s, y⟩
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hoff : c.left (halfLineMk (-s), y) ∉ range fun y => c.left (0, y) := by
        rintro ⟨y', h⟩
        have h0 := congrArg halfLineCoord (Prod.mk.inj (c.injective_left h)).1
        rw [← CollarPieces.halfLineMk_zero, halfLineCoord_mk, halfLineCoord_mk, max_self,
          max_eq_left (neg_pos.2 hs).le] at h0
        linarith
      have hev : c.bicollar =ᶠ[𝓝 (s, y)]
          c.inl ∘ fun q : ℝ × Y => c.left (halfLineMk (-q.1), q.2) := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hs] with q hq
        exact c.bicollar_of_nonpos (le_of_lt hq) q.2
      rw [hev.mfderiv_eq, hev.self_of_nhds, mfderiv_comp (s, y)
        ((c.contMDiff_inl _).mdifferentiableAt hn) (c.mdifferentiableAt_left_neg hs y)]
      exact CarriesOrientation.comp (E := ℝ × E') (E' := E) (E'' := E) (hτ₁ _ _ hoff rfl)
        (c.preservesAt_left_neg hl hs y)
    · exact hτ₃ _ y rfl
    · have hoff : c.right (halfLineMk s, y) ∉ range fun y => c.right (0, y) := by
        rintro ⟨y', h⟩
        have h0 := congrArg halfLineCoord (Prod.mk.inj (c.injective_right h)).1
        rw [← CollarPieces.halfLineMk_zero, halfLineCoord_mk, halfLineCoord_mk, max_self,
          max_eq_left hs.le] at h0
        linarith
      have hev : c.bicollar =ᶠ[𝓝 (s, y)]
          c.inr ∘ fun q : ℝ × Y => c.right (halfLineMk q.1, q.2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs] with q hq
        exact c.bicollar_of_nonneg (le_of_lt hq) q.2
      rw [hev.mfderiv_eq, hev.self_of_nhds, mfderiv_comp (s, y)
        ((c.contMDiff_inr _).mdifferentiableAt hn) (c.mdifferentiableAt_right_pos hs y)]
      exact CarriesOrientation.comp (E := ℝ × E') (E' := E) (E'' := E) (hτ₂ _ _ hoff rfl)
        (c.preservesAt_right_pos hr hs y)
  -- `τ` is locally constant
  have hlc : ∀ p₀ : c.Space, ∀ᶠ p in 𝓝 p₀, ∃ B : TangentSpace I p ≃ₗ[ℝ] TangentSpace I p₀,
      (∀ v, B v = tangentCoordChange I p p₀ p v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) B (τ p) = τ p₀ := by
    intro p₀
    rcases c.exists_inl_or_inr_or_seam p₀ with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, rfl⟩
    · refine eventually_map_tangentCoordChange o (c.isLocalDiffeomorphAt_inl hx) τ ?_
      filter_upwards [c.isClosed_left.isOpen_compl.mem_nhds hx] with x' hx'
      exact hτ₁ _ x' hx' rfl
    · refine eventually_map_tangentCoordChange o' (c.isLocalDiffeomorphAt_inr hx) τ ?_
      filter_upwards [c.isClosed_right.isOpen_compl.mem_nhds hx] with x' hx'
      exact hτ₂ _ x' hx' rfl
    · exact eventually_map_tangentCoordChange (lineOrientation.prod oY)
        (c.isLocalDiffeomorph_bicollar (0, y)) τ (.of_forall hτβ)
  have hβ : (lineOrientation.prod oY).Preserves (⟨τ, hlc⟩ : Orientation I c.Space) c.bicollar :=
    hτβ
  refine ⟨⟨τ, hlc⟩, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ range fun y => c.left (0, y)
    · obtain ⟨y, rfl⟩ := hx
      have h := Orientation.PreservesAt.comp (g := c.bicollar) (hβ _).neg_neg
        (preservesAt_neg_halfCylinder oY (0, y))
        ((c.isLocalDiffeomorph_bicollar.contMDiff _).mdifferentiableAt hn)
        (((contMDiff_halfLineCoord (n := 1)).neg.prodMap contMDiff_id).mdifferentiableAt
          one_ne_zero)
      exact Orientation.preservesAt_neg_neg_iff.1 (Orientation.PreservesAt.of_comp_right (hl (0, y))
        (h.congr_of_eventuallyEq (.of_forall fun q => (c.inl_left q).symm))
        ((c.contMDiff_inl _).mdifferentiableAt hn)
        (c.isLocalDiffeomorph_left.mdifferentiable hn _))
    · exact hτ₁ _ x hx rfl
  · by_cases hx : x ∈ range fun y => c.right (0, y)
    · obtain ⟨y, rfl⟩ := hx
      have h := Orientation.PreservesAt.comp (g := c.bicollar) (hβ _)
        (preservesAt_halfCylinder oY (0, y))
        ((c.isLocalDiffeomorph_bicollar.contMDiff _).mdifferentiableAt hn)
        (((contMDiff_halfLineCoord (n := 1)).prodMap contMDiff_id).mdifferentiableAt one_ne_zero)
      exact Orientation.PreservesAt.of_comp_right (hr (0, y))
        (h.congr_of_eventuallyEq (.of_forall fun q => (c.inr_right q).symm))
        ((c.contMDiff_inr _).mdifferentiableAt hn)
        (c.isLocalDiffeomorph_right.mdifferentiable hn _)
    · exact hτ₂ _ x hx rfl

/-- **The orientation of a manifold glued along collars.**  If the collar of `X` reverses the
product orientation of `[0, ∞) × Y` and the collar of `X'` preserves it, then the glued manifold has
exactly one orientation that both inclusions preserve. -/
theorem existsUnique_orientation [FiniteDimensional ℝ E]
    (hl : (BordismB.halfLine.prod oY).Reverses o c.left)
    (hr : (BordismB.halfLine.prod oY).Preserves o' c.right) :
    ∃! oS : Orientation I c.Space, o.Preserves oS c.inl ∧ o'.Preserves oS c.inr := by
  obtain ⟨oS, h, h'⟩ := c.exists_orientation hl hr
  refine ⟨oS, ⟨h, h'⟩, fun o₁ ⟨h₁, h₁'⟩ => Orientation.ext fun p => ?_⟩
  rcases c.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact CarriesOrientation.right_unique (E := E) (E' := E) (h₁ x) (h x)
  · exact CarriesOrientation.right_unique (E := E) (E' := E) (h₁' x) (h' x)

end Published2.CollarGluing
