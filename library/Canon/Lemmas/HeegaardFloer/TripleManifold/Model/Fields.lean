/-
Independent fields on the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.PlaneNormal
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.SideVectors
import Canon.Lemmas.Manifold.Orientation.IntervalBasis
import Canon.Lemmas.Manifold3.OpenHandlebodyEnd

/-!
# Fields on the four-manifold of a triple

Vector fields of the handlebodies of a Heegaard triple without zeros, depending on the time for the
first one, that agree on the surface make a field of the four-manifold.  It is independent of a
fixed field, which is transverse to the handlebodies.  Where the given field is the time direction,
it is a positive normal of the complex tangencies for the almost complex structures that take the
fixed field to the field of the four-manifold.

## Main definition and results

* `FloerAnalysis.TripleManifold.IsFieldOf k j f α β w`: the field `w` is given by vectors over the
  triangle and in the handlebodies.
* `FloerAnalysis.TripleManifold.IsGluing.exists_fields`: the two fields.
-/

open Set Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- The direction of the interval is not zero. -/
private theorem one_tangentSpace_ne_zero (r : unitInterval) : (1 : TangentSpace (𝓡∂ 1) r) ≠ 0 := by
  intro h
  have h1 := mfderiv_subtypeVal_Icc_one r
  rw [h, map_zero] at h1
  exact zero_ne_one (α := ℝ) h1

/-- A basis of the plane stays independent if the second vector gets a further component. -/
private theorem eq_zero_of_im_pos {u u' Z : ℂ} (h : 0 < ((starRingEnd ℂ) u * u').im) {A c c' : ℝ}
    (hA : (Z, A) ≠ 0) (hc : c • (u, (0 : ℂ)) + c' • (A • u', Z) = 0) : c = 0 ∧ c' = 0 := by
  have h1 : c • u + (c' * A) • u' = 0 := by
    rw [mul_smul]
    exact congrArg Prod.fst hc
  have h2 : c' • Z = 0 := by simpa using congrArg Prod.snd hc
  have h3 : c' * A = 0 := by
    have h4 := congrArg (fun x => ((starRingEnd ℂ) u * x).im) h1
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.add_re,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im,
      Complex.zero_re] at h h4
    refine (mul_eq_zero.1 (?_ : c' * A * (u.re * u'.im + -u.im * u'.re) = 0)).resolve_right h.ne'
    linarith
  rw [h3, zero_smul, add_zero] at h1
  have hu : u ≠ 0 := by
    rintro rfl
    simp at h
  refine ⟨(smul_eq_zero.1 h1).resolve_right hu, ?_⟩
  by_contra h5
  exact hA (Prod.ext ((smul_eq_zero.1 h2).resolve_left h5) ((mul_eq_zero.1 h3).resolve_left h5))

/-- Two vectors are independent if they are the images of independent ones. -/
private theorem linearIndependent_pair_of_injective {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {L : E →ₗ[ℝ] F} (hL : Injective L) {a b : E} {v w : F}
    (hv : v = L a) (hw : w = L b) (h : ∀ c c' : ℝ, c • a + c' • b = 0 → c = 0 ∧ c' = 0) :
    LinearIndependent ℝ ![v, w] := by
  subst hv hw
  refine LinearIndependent.pair_iff.2 fun c c' hc => h c c' (hL ?_)
  rw [map_add, map_smul, map_smul, hc, map_zero]

/-- Two positive bases of the plane differ by a matrix of positive determinant. -/
private theorem exists_coefficients {u u' a b : ℂ} (h : 0 < ((starRingEnd ℂ) u * u').im)
    (h' : 0 < ((starRingEnd ℂ) a * b).im) : ∃ α β γ δ : ℝ,
      a = α • u + β • u' ∧ b = γ • u + δ • u' ∧ 0 < α * δ - β * γ := by
  set D := ((starRingEnd ℂ) u * u').im with hD
  have hD0 : D ≠ 0 := h.ne'
  have key (z : ℂ) : z = (((starRingEnd ℂ) z * u').im / D) • u +
      (((starRingEnd ℂ) u * z).im / D) • u' := by
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.add_re,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hD ⊢ <;>
      field_simp <;> rw [hD] <;> ring
  refine ⟨_, _, _, _, key a, key b, ?_⟩
  have h1 : ((starRingEnd ℂ) a * u').im / D * (((starRingEnd ℂ) u * b).im / D) -
      ((starRingEnd ℂ) u * a).im / D * (((starRingEnd ℂ) b * u').im / D) =
      ((starRingEnd ℂ) a * b).im / D := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hD ⊢
    field_simp
    rw [hD]
    ring
  rw [h1]
  exact div_pos h' h

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {V : Fin 3 → Type}
  [∀ i, TopologicalSpace (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  {k : ∀ i, S × ℝ → V i} [∀ i, IsManifold (𝓡 3) ∞ (V i)] {φ : unitInterval → SideFields V}
  {T η : ℂ → ℂ} {ρ : ℂ → unitInterval} {τ : ℂ → ℝ}
  {X : Type} [TopologicalSpace X] {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}
  [ChartedSpace (EuclideanHalfSpace 4) X]

omit [∀ i, IsManifold (𝓡 3) ∞ (V i)] in
/-- The differential of the map of the product of the plane and the surface, in the directions of
the polar coordinates. -/
theorem IsGluing.mfderivWithin_polar (h : IsGluing k j f)
    (hj : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (i : Fin 3)
    (r : unitInterval) (p : S) (t x a : ℝ) (Z : TangentSpace 𝓘(ℝ, ℂ) p) :
    mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) (toPlane i (r, p, t))
        (x • deriv (fun r => polar i r (Real.tanh t)) r +
          a • deriv (fun s => polar i r (Real.tanh s)) t, Z) =
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) (r, k i (p, t))
        (x • (1 : TangentSpace (𝓡∂ 1) r),
          mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) (p, t) (Z, a)) := by
  have h1 := mfderiv_toPlane i (r, p, t) x a Z
  have h2 := h.mfderivWithin_toPlane hj hk i (r, p, t) (x • (1 : TangentSpace (𝓡∂ 1) r), Z, a)
  exact (congrArg _ h1.symm).trans h2

/-- The part of an open handlebody at the times less than that of the distance `1 / 4` of the
corners. -/
def deepPart {V : Type} (k : S × ℝ → V) : Set V := (k '' (univ ×ˢ Ici (Real.artanh (-3 / 4))))ᶜ

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The points of an end in the deep part. -/
theorem tanh_le_of_mem_deepPart {V : Type} {k : S × ℝ → V} {p : S} {t : ℝ}
    (h : k (p, t) ∈ deepPart k) : Real.tanh t ≤ -3 / 4 := by
  by_contra ht
  refine h ⟨(p, t), ⟨trivial, ?_⟩, rfl⟩
  rw [← Real.artanh_tanh t]
  exact Real.artanh_le_artanh (by norm_num) (Real.tanh_lt_one t) (not_le.1 ht).le

variable (k j f) in
/-- The field `w` of the four-manifold is given by the vectors `α` of the product of the large
triangle and the surface and by the vectors `β i` of the deep parts of the handlebodies. -/
structure IsFieldOf (α : ∀ q : ℂ × S, TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) q)
    (β : ∀ i, ∀ y : unitInterval × V i, TangentSpace ((𝓡∂ 1).prod (𝓡 3)) y)
    (w : ∀ x : X, TangentSpace (𝓡∂ 4) x) : Prop where
  /-- The vectors over the large triangle. -/
  apply_planar : ∀ q : ℂ × S, q.1 ∈ offCorners → w (f q) =
    mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) q (α q)
  /-- The vectors of the handlebodies. -/
  apply_deep : ∀ i, ∀ y : unitInterval × V i, y.2 ∈ deepPart (k i) →
    w (j i y) = mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) y (β i y)

omit [∀ i, IsManifold (𝓡 3) ∞ (V i)] in
/-- Vectors that agree on the ends give a field. -/
theorem IsGluing.exists_isFieldOf (h : IsGluing k j f) (hki : ∀ i, Injective (k i))
    {α : ∀ q : ℂ × S, TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) q}
    {β : ∀ i, ∀ y : unitInterval × V i, TangentSpace ((𝓡∂ 1).prod (𝓡 3)) y}
    (H : ∀ i (r : unitInterval) p t, Real.tanh t ≤ -3 / 4 →
      mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) (toPlane i (r, p, t))
        (α (toPlane i (r, p, t))) =
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) (r, k i (p, t)) (β i (r, k i (p, t)))) :
    ∃ w : ∀ x : X, TangentSpace (𝓡∂ 4) x, IsFieldOf k j f α β w := by
  obtain ⟨w, hw, hw'⟩ := h.exists_apply_eq hki (E := EuclideanSpace ℝ (Fin 4))
    (fun q => mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) q (α q))
    fun i y => mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) y (β i y)
  refine ⟨w, hw, fun i ⟨r, y⟩ hy => ?_⟩
  by_cases hyk : y ∈ range (k i)
  · obtain ⟨⟨p, t⟩, rfl⟩ := hyk
    have h1 : j i (r, k i (p, t)) = f (toPlane i (r, p, t)) := h.apply_end i (r, p, t)
    refine Eq.trans ?_ (H i r p t (tanh_le_of_mem_deepPart hy))
    exact (congrArg w h1).trans (hw _ (toPlane_mem_offCorners i _))
  · exact hw' i (r, y) hyk

omit [∀ i, IsManifold (𝓡 3) ∞ (V i)] in
/-- The field of the four-manifold that is transverse to the handlebodies. -/
theorem IsGluing.exists_isFieldOf_transverse (h : IsGluing k j f) (hki : ∀ i, Injective (k i))
    (hj : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (hP : IsPlanarFrame T η ρ τ) :
    ∃ w : ∀ x : X, TangentSpace (𝓡∂ 4) x, IsFieldOf k j f (fun q => (T q.1, 0))
      (fun i y => (cornerSign i • (1 : TangentSpace (𝓡∂ 1) y.1), 0)) w := by
  refine h.exists_isFieldOf hki fun i r p t ht => ?_
  have h1 := h.mfderivWithin_polar hj hk i r p t (cornerSign i) 0 0
  have h2 : (T (toPlane i (r, p, t)).1, (0 : TangentSpace 𝓘(ℝ, ℂ) p)) =
      (cornerSign i • deriv (fun r => polar i r (Real.tanh t)) r +
          (0 : ℝ) • deriv (fun s => polar i r (Real.tanh s)) t, 0) := by
    rw [zero_smul, add_zero]
    exact Prod.ext (hP.eq_deriv i r t ht).1 rfl
  refine ((congrArg _ h2).trans h1).trans (congrArg _ (Prod.ext rfl ?_))
  exact map_zero (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) (p, t))

/-- The field of the four-manifold of a family of fields of the handlebodies. -/
theorem IsGluing.exists_isFieldOf_side (h : IsGluing k j f) (hki : ∀ i, Injective (k i))
    (hj : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (hP : IsPlanarFrame T η ρ τ) (hφ : IsSideFamily k φ) (s : unitInterval) :
    ∃ w : ∀ x : X, TangentSpace (𝓡∂ 4) x, IsFieldOf k j f ((φ s).planar k η ρ τ)
      (fun i y => (0, (φ s).side i y.1 y.2)) w := by
  refine h.exists_isFieldOf hki fun i r p t ht => ?_
  obtain ⟨Z, A, h1, h2⟩ := hφ.mfderiv_side hk hP s p (i := i) (r := r) (.inl ht)
  have h3 := h.mfderivWithin_polar hj (fun i => (hk i).contMDiff) i r p t 0 (cornerSign i * A) Z
  have h4 : (φ s).planar k η ρ τ (toPlane i (r, p, t)) =
      ((0 : ℝ) • deriv (fun r => polar i r (Real.tanh t)) r +
          (cornerSign i * A) • deriv (fun s => polar i r (Real.tanh s)) t, Z) := by
    rw [h1, zero_smul, zero_add, mul_comm, mul_smul]
    exact Prod.ext (congrArg (A • ·) (hP.eq_deriv i r t ht).2) rfl
  refine ((congrArg _ h4).trans h3).trans (congrArg _ (Prod.ext ?_ h2))
  exact zero_smul ℝ (1 : TangentSpace (𝓡∂ 1) r)

variable [IsManifold (𝓡∂ 4) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The multiples of the vector one of the interval depend continuously on the point. -/
theorem continuous_smul_one (x : ℝ) : Continuous fun r : unitInterval =>
    (⟨r, x • (1 : TangentSpace (𝓡∂ 1) r)⟩ : TangentBundle (𝓡∂ 1) unitInterval) := by
  have h1 := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)).continuousOn_tangentMapWithin
    le_rfl (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have h2 := h1.comp_continuous ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
    ((continuous_subtype_val (p := (· ∈ Icc (0 : ℝ) 1))).prodMk (continuous_const (y := x))))
    fun r => r.2
  refine h2.congr fun r => ?_
  have h3 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) r x =
      x • (1 : TangentSpace (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one r)) := by
    have h4 := (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) r).map_smul
      x (1 : TangentSpace 𝓘(ℝ, ℝ) (r : ℝ))
    rw [mfderivWithin_projIcc_one r.2] at h4
    exact (congrArg _ (mul_one x).symm).trans h4
  refine (congrArg (Bundle.TotalSpace.mk _) h3).trans ?_
  rw [projIcc_val]

/-- The transverse field is continuous. -/
theorem IsFieldOf.continuous_transverse {w : ∀ x : X, TangentSpace (𝓡∂ 4) x}
    (h : IsGluing k j f)
    (hj : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (hko : ∀ i, IsOpenEmbedding (k i))
    (hkc : ∀ i, IsOpen (deepPart (k i))) (hP : IsPlanarFrame T η ρ τ)
    (hw : IsFieldOf k j f (fun q => (T q.1, 0))
      (fun i y => (cornerSign i • (1 : TangentSpace (𝓡∂ 1) y.1), 0)) w) :
    Continuous fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ 4) X) := by
  have h1 : ContinuousOn (fun q : unitInterval × ℂ × S =>
      (⟨q.2, (T q.2.1, 0)⟩ : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × S)))
      {q | q.2.1 ∈ offCorners} := by
    have h2 : ContinuousOn (fun q : unitInterval × ℂ × S => q.2.1) {q | q.2.1 ∈ offCorners} := by
      fun_prop
    have h3 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp_continuousOn
      (h2.prodMk (hP.continuousOn_fst.comp h2 fun q hq => hq))
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℂ)) (M := ℂ) (I' := 𝓘(ℝ, ℂ)) (M' := S)
      (n := 0)).continuous.comp_continuousOn (h3.prodMk
        ((Bundle.Trivialization.continuous_zeroSection ℝ).comp_continuousOn (by fun_prop)))
  have h2 (i) : ContinuousOn (fun q : unitInterval × unitInterval × V i =>
      (⟨q.2, (cornerSign i • (1 : TangentSpace (𝓡∂ 1) q.2.1), 0)⟩ :
        TangentBundle ((𝓡∂ 1).prod (𝓡 3)) (unitInterval × V i))) {q | q.2.2 ∈ deepPart (k i)} :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 1) (M := unitInterval) (I' := 𝓡 3)
      (M' := V i) (n := 0)).continuous.comp_continuousOn
        (((continuous_smul_one _).comp_continuousOn (by fun_prop)).prodMk
          ((Bundle.Trivialization.continuous_zeroSection ℝ).comp_continuousOn (by fun_prop)))
  exact (h.continuous_field (P := unitInterval) (w := fun _ => w) hj hk hko h1
    (fun _ => hw.apply_planar) hkc (fun i y hy hy' => hy (image_subset_range _ _ hy')) h2
    (fun i _ => hw.apply_deep i)).comp (f := fun x => ((0 : unitInterval), x)) (by fun_prop)

/-- The field of a continuous family of fields of the handlebodies is continuous. -/
theorem IsFieldOf.continuous_side {w : unitInterval → ∀ x : X, TangentSpace (𝓡∂ 4) x}
    (h : IsGluing k j f) (hki : ∀ i, Injective (k i))
    (hj : ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (hkc : ∀ i, IsOpen (deepPart (k i))) (hP : IsPlanarFrame T η ρ τ) (hφ : IsSideFamily k φ)
    (hw : ∀ s, IsFieldOf k j f ((φ s).planar k η ρ τ)
      (fun i y => (0, (φ s).side i y.1 y.2)) (w s)) :
    Continuous fun q : unitInterval × X => (⟨q.2, w q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X) := by
  refine h.continuous_field hj (fun i => (hk i).contMDiff)
    (fun i => (hk i).isLocalHomeomorph.isOpenEmbedding_of_injective (hki i))
    (hφ.continuousOn_planar hki hk hP) (fun s => (hw s).apply_planar) hkc
    (fun i y hy hy' => hy (image_subset_range _ _ hy'))
    (fun i => (hφ.continuousOn_side i).mono fun q hq => ?_) fun i s => (hw s).apply_deep i
  exact compl_subset_compl.2 (image_mono (prod_mono_right (Ioi_subset_Ici_self.trans
    (Ici_subset_Ici.2 (Real.artanh_nonpos (by norm_num)))))) hq

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The two fields are independent. -/
theorem IsFieldOf.linearIndependent {v w : ∀ x : X, TangentSpace (𝓡∂ 4) x} {s : unitInterval}
    (h : IsGluing k j f) (hki : ∀ i, Injective (k i))
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (hP : IsPlanarFrame T η ρ τ) (hφ : IsSideFamily k φ)
    (hv : IsFieldOf k j f (fun q => (T q.1, 0))
      (fun i y => (cornerSign i • (1 : TangentSpace (𝓡∂ 1) y.1), 0)) v)
    (hw : IsFieldOf k j f ((φ s).planar k η ρ τ) (fun i y => (0, (φ s).side i y.1 y.2)) w) (x : X) :
    LinearIndependent ℝ ![v x, w x] := by
  obtain ⟨i, ⟨r, y⟩, rfl⟩ := h.exists_eq x
  by_cases hy : y ∈ range (k i)
  · obtain ⟨⟨p, t⟩, rfl⟩ := hy
    have h1 : j i (r, k i (p, t)) = f (toPlane i (r, p, t)) := h.apply_end i (r, p, t)
    have h2 := toPlane_mem_offCorners i (r, p, t)
    rw [h1]
    refine linearIndependent_pair_of_injective (h.injective_mfderivWithin hj hk h2)
      (hv.apply_planar _ h2) (hw.apply_planar _ h2) fun c c' hc => ?_
    exact eq_zero_of_im_pos (hP.pos _ h2) (hφ.read_ne_zero hki hk s _ _) hc
  · have hy' : y ∈ deepPart (k i) := fun h => hy (image_subset_range _ _ h)
    refine linearIndependent_pair_of_injective
      ((hj i (r, y)).mfderivToContinuousLinearEquiv (by simp)).injective
      (hv.apply_deep i (r, y) hy') (hw.apply_deep i (r, y) hy') fun c c' hc => ?_
    have h1 : c • cornerSign i • (1 : TangentSpace (𝓡∂ 1) r) + c' • (0 : TangentSpace (𝓡∂ 1) r) =
      0 := congrArg Prod.fst hc
    have h2 : c • (0 : TangentSpace (𝓡 3) y) + c' • (φ s).side i r y = 0 := congrArg Prod.snd hc
    rw [smul_zero, add_zero, smul_smul] at h1
    rw [smul_zero, zero_add] at h2
    exact ⟨(mul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right
      (one_tangentSpace_ne_zero r))).resolve_right (cornerSign_ne_zero i),
      (smul_eq_zero.1 h2).resolve_right
        (hφ.side_ne_zero s r fun h => hy (image_subset_range _ _ h))⟩

variable {oX : Manifold.Orientation (𝓡∂ 4) X}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Where the field of a handlebody is the direction of the time, it is a positive normal of the
complex tangencies. -/
theorem IsFieldOf.isPositiveNormalAt {v v' : ∀ x : X, TangentSpace (𝓡∂ 4) x} {s : unitInterval}
    (h : IsGluing k j f) (hki : ∀ i, Injective (k i))
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (hP : IsPlanarFrame T η ρ τ) (hφ : IsSideFamily k φ)
    (hv : IsFieldOf k j f (fun q => (T q.1, 0))
      (fun i y => (cornerSign i • (1 : TangentSpace (𝓡∂ 1) y.1), 0)) v)
    (hv' : IsFieldOf k j f ((φ s).planar k η ρ τ) (fun i y => (0, (φ s).side i y.1 y.2)) v')
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : ∀ x, (∀ y, J x (J x y) = -y) ∧ InducesOrientationAt oX x (J x))
    (hJv : ∀ x, J x (v x) = v' x) {i : Fin 3} {r : unitInterval}
    (hr : i = 0 ∨ i = 1 ∧ r = 1 ∨ i = 2 ∧ r = 0) {o : Manifold.Orientation (𝓡 3) (V i)} {y : V i}
    (hn : ∀ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y →
        ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (j i (r, y))),
          B 0 = cornerSign i • mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) (r, y)
            ((1 : TangentSpace (𝓡∂ 1) r), (0 : TangentSpace (𝓡 3) y)) ∧
          (∀ i' : Fin 3, B i'.succ = mfderiv (𝓡 3) (𝓡∂ 4) (fun y => j i (r, y)) y (b i')) ∧
          (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
            oX.toFun (j i (r, y)))
    (hy : y ∈ (k i '' (univ ×ˢ Ioi 0))ᶜ) {w : ∀ y : V i, TangentSpace (𝓡 3) y}
    (hw : ∀ q, w (k i q) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) q ((0 : ℂ), (1 : ℝ)))
    (hs : (φ s).side i r y = cornerSign i • w y) :
    IsPositiveNormalAt o (fun y => j i (r, y)) J y ((φ s).side i r y) := by
  have hd (u : TangentSpace (𝓡 3) y) : mfderiv (𝓡 3) (𝓡∂ 4) (fun y => j i (r, y)) y u =
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) (r, y) ((0 : TangentSpace (𝓡∂ 1) r), u) :=
    (mfderiv_comp_apply (I' := (𝓡∂ 1).prod (𝓡 3)) y
      ((hj i).contMDiff.mdifferentiable (by simp) (r, y))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) u).trans
        (congrArg (fun L => mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j i) (r, y) (L u))
          mfderiv_prod_right)
  by_cases hyk : y ∈ range (k i)
  · obtain ⟨⟨p, t⟩, rfl⟩ := hyk
    have ht : t ≤ 0 := (Manifold3.mem_compl_image_Ioi_iff (hki i) _ _).1 hy
    obtain ⟨Z, A, h1, h2⟩ := hφ.mfderiv_side hk hP s p (i := i) (r := r) (.inr ⟨ht, hr⟩)
    have h3 : j i (r, k i (p, t)) = f (toPlane i (r, p, t)) := h.apply_end i (r, p, t)
    have h4 := toPlane_mem_offCorners i (r, p, t)
    have hin := (isInvertible_mfderiv_end (hk i) (p, t)).injective
    have h5 : (Z, cornerSign i * A) = cornerSign i • ((0 : ℂ), (1 : ℝ)) :=
      hin (h2.trans ((hs.trans (congrArg _ (hw _))).trans (map_smul _ _ _).symm))
    have hZ : Z = 0 := (congrArg Prod.fst h5).trans (smul_zero (cornerSign i) : _ • (0 : ℂ) = 0)
    have hA : A = 1 := mul_left_cancel₀ (cornerSign_ne_zero i) (congrArg Prod.snd h5)
    obtain ⟨α, β, γ, δ, ha, hb, hpos⟩ := exists_coefficients (hP.pos _ h4)
      (im_conj_deriv_polar_pos i r t)
    have hv1 : v (j i (r, k i (p, t))) =
        mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) (toPlane i (r, p, t))
          (T (toPlane i (r, p, t)).1, 0) := (congrArg v h3).trans (hv.apply_planar _ h4)
    have hv2 : v' (j i (r, k i (p, t))) =
        mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) (toPlane i (r, p, t))
          (η (toPlane i (r, p, t)).1, 0) := by
      refine ((congrArg v' h3).trans (hv'.apply_planar _ h4)).trans (congrArg _ (h1.trans ?_))
      rw [hZ, hA, one_smul]
      rfl
    have hF (c c' : ℝ) : c • v (j i (r, k i (p, t))) + c' • v' (j i (r, k i (p, t))) =
        mfderivWithin (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 4) f (offCorners ×ˢ univ) (toPlane i (r, p, t))
          (c • T (toPlane i (r, p, t)).1 + c' • η (toPlane i (r, p, t)).1, 0) := by
      rw [hv1, hv2]
      refine (congrArg₂ (· + ·) (map_smul _ _ _).symm (map_smul _ _ _).symm).trans
        ((map_add _ _ _).symm.trans (congrArg _ (Prod.ext rfl ?_)))
      exact (congrArg₂ (· + ·) (smul_zero c) (smul_zero c')).trans (add_zero (0 : ℂ))
    refine isPositiveNormalAt_of_plane (α := α) (β := β) (γ := γ) (δ := δ) (hJ _).1 (hJ _).2 hn
      (hJv _) ?_ ?_ hpos
    · rw [hF, ← ha]
      have h6 := h.mfderivWithin_polar (fun i => (hj i).contMDiff) (fun i => (hk i).contMDiff) i r
        p t (cornerSign i) 0 0
      rw [zero_smul, add_zero] at h6
      refine Eq.trans ?_ h6.symm
      refine (map_smul _ _ _).symm.trans (congrArg _ (Prod.ext rfl ?_))
      exact (smul_zero (cornerSign i) : _ • (0 : TangentSpace (𝓡 3) (k i (p, t))) = 0).trans
        (map_zero (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) (p, t))).symm
    · rw [hF, ← hb, hd]
      have h7 := h.mfderivWithin_polar (fun i => (hj i).contMDiff) (fun i => (hk i).contMDiff) i r
        p t 0 (cornerSign i) 0
      rw [zero_smul, zero_add, zero_smul] at h7
      refine Eq.trans ?_ h7.symm
      refine congrArg _ (Prod.ext rfl ?_)
      rw [← h2, hZ, hA, mul_one]
  · have hy' : y ∈ deepPart (k i) := fun h => hyk (image_subset_range _ _ h)
    refine isPositiveNormalAt_of_plane (α := 1) (β := 0) (γ := 0) (δ := 1) (hJ _).1 (hJ _).2 hn
      (hJv _) ?_ ?_ (by norm_num)
    · rw [one_smul, zero_smul, add_zero, hv.apply_deep i (r, y) hy']
      exact (map_smul _ _ _).symm.trans
        (congrArg _ (Prod.ext rfl (smul_zero (cornerSign i) : _ • (0 : TangentSpace (𝓡 3) y) = 0)))
    · rw [zero_smul, one_smul, zero_add, hd]
      exact (hv'.apply_deep i (r, y) hy').symm

variable [CompactSpace S] [∀ i, T2Space (V i)] {d : ℕ} {g : Fin 3 → Fin d → Circle → S}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)}
  {w : ∀ i, ∀ y : V i, TangentSpace (𝓡 3) y}

open Manifold3 in
/-- **Fields from the handlebodies.**  There are a field `T` of the four-manifold and a field
`v (φ s)` for the fields `φ s` of the handlebodies, continuous in all variables and independent of
`T`.  Let an almost complex structure take `T` to `v (φ s)`.  Where the field of a handlebody is the
direction `w i` of the time or its opposite, it is a positive normal of the complex tangencies. -/
theorem IsGluing.exists_fields (h : IsGluing k j f)
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hjo : ∀ i, ((Manifold.Orientation.icc 0 1).prod (oV i)).Preserves oX (j i))
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i))
    (hw : ∀ i q, w i (k i q) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) q ((0 : ℂ), (1 : ℝ))) :
    ∃ (T : ∀ x : X, TangentSpace (𝓡∂ 4) x) (v : SideFields V → ∀ x : X, TangentSpace (𝓡∂ 4) x),
      Continuous (fun x => (⟨x, T x⟩ : TangentBundle (𝓡∂ 4) X)) ∧
      ∀ φ : unitInterval → SideFields V, IsSideFamily k φ →
        Continuous (fun q : unitInterval × X =>
          (⟨q.2, v (φ q.1) q.2⟩ : TangentBundle (𝓡∂ 4) X)) ∧
        (∀ s x, LinearIndependent ℝ ![T x, v (φ s) x]) ∧
        ∀ (s : unitInterval) (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x),
          (∀ x, (∀ y, J x (J x y) = -y) ∧ InducesOrientationAt oX x (J x)) →
          (∀ x, J x (T x) = v (φ s) x) →
          (∀ r, ∀ y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ, (φ s).fst r y = w 0 y →
            IsPositiveNormalAt (oV 0) (fun y => j 0 (r, y)) J y (w 0 y)) ∧
          (∀ y ∈ (k 1 '' (univ ×ˢ Ioi 0))ᶜ, (φ s).snd y = -w 1 y →
            IsPositiveNormalAt (-oV 1) (fun y => j 1 (1, y)) J y (-w 1 y)) ∧
          ∀ y ∈ (k 2 '' (univ ×ˢ Ioi 0))ᶜ, (φ s).trd y = -w 2 y →
            IsPositiveNormalAt (-oV 2) (fun y => j 2 (0, y)) J y (-w 2 y) := by
  classical
  obtain ⟨T, η, ρ, τ, hP⟩ := exists_isPlanarFrame
  have hki (i) := (hV i).injective
  have hk (i) := (hV i).isLocalDiffeomorph
  have hkc (i) : IsOpen (deepPart (k i)) := ((hV i).isClosed_image_Ici _).isOpen_compl
  obtain ⟨v, hv⟩ := h.exists_isFieldOf_transverse hki (fun i => (hj i).contMDiff)
    (fun i => (hk i).contMDiff) hP
  let v' (φ : SideFields V) : ∀ x : X, TangentSpace (𝓡∂ 4) x :=
    if hφ : ∃ w, IsFieldOf k j f (φ.planar k η ρ τ) (fun i y => (0, φ.side i y.1 y.2)) w then
      hφ.choose else 0
  refine ⟨v, v', IsFieldOf.continuous_transverse h (fun i => (hj i).contMDiff)
    (fun i => (hk i).contMDiff) (fun i => (hV i).isOpenEmbedding) hkc hP hv, fun φ hφ => ?_⟩
  have hv' (s) : IsFieldOf k j f ((φ s).planar k η ρ τ) (fun i y => (0, (φ s).side i y.1 y.2))
      (v' (φ s)) := by
    have h1 := h.exists_isFieldOf_side hki (fun i => (hj i).contMDiff) hk hP hφ s
    simp only [v', dif_pos h1]
    exact h1.choose_spec
  refine ⟨IsFieldOf.continuous_side h hki (fun i => (hj i).contMDiff) hk hkc hP hφ hv', fun s x =>
    IsFieldOf.linearIndependent h hki hj hk hP hφ hv (hv' s) x, fun s J hJ hJv =>
      ⟨fun r y hy hs => ?_, fun y hy hs => ?_, fun y hy hs => ?_⟩⟩
  · have h1 := IsFieldOf.isPositiveNormalAt h hki hj hk hP hφ hv (hv' s) hJ hJv (i := 0) (r := r)
      (.inl rfl) (o := oV 0) (fun b hb => ?_) hy (hw 0) (hs.trans (one_smul ℝ (w 0 y)).symm)
    · exact (congrArg (IsPositiveNormalAt (oV 0) (fun y => j 0 (r, y)) J y) hs).mp h1
    · obtain ⟨B, hB, hB'⟩ := Manifold.Orientation.exists_basis_icc (hjo 0 (r, y))
        ((hj 0).contMDiff.mdifferentiable (by simp) (r, y)) hb
      exact ⟨B, hB.trans (one_smul ℝ _).symm, hB'⟩
  · have h1 := IsFieldOf.isPositiveNormalAt h hki hj hk hP hφ hv (hv' s) hJ hJv (i := 1) (r := 1)
      (.inr (.inl ⟨rfl, rfl⟩)) (o := -oV 1) (fun b hb => ?_) hy (hw 1)
      (hs.trans (neg_one_smul ℝ (w 1 y)).symm)
    · exact (congrArg (IsPositiveNormalAt (-oV 1) (fun y => j 1 (1, y)) J y) hs).mp h1
    · obtain ⟨B, hB, hB'⟩ := Manifold.Orientation.exists_basis_icc_neg (hjo 1 (1, y))
        ((hj 1).contMDiff.mdifferentiable (by simp) (1, y)) hb
      exact ⟨B, hB.trans (neg_one_smul ℝ _).symm, hB'⟩
  · have h1 := IsFieldOf.isPositiveNormalAt h hki hj hk hP hφ hv (hv' s) hJ hJv (i := 2) (r := 0)
      (.inr (.inr ⟨rfl, rfl⟩)) (o := -oV 2) (fun b hb => ?_) hy (hw 2)
      (hs.trans (neg_one_smul ℝ (w 2 y)).symm)
    · exact (congrArg (IsPositiveNormalAt (-oV 2) (fun y => j 2 (0, y)) J y) hs).mp h1
    · obtain ⟨B, hB, hB'⟩ := Manifold.Orientation.exists_basis_icc_neg (hjo 2 (0, y))
        ((hj 2).contMDiff.mdifferentiable (by simp) (0, y)) hb
      exact ⟨B, hB.trans (neg_one_smul ℝ _).symm, hB'⟩

end FloerAnalysis.TripleManifold
