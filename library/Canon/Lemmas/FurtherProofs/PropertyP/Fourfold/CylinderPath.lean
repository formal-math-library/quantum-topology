/-
Complex structures on the slices of a cylinder at different times.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.FieldPath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameSign
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Complex structures on the slices of a cylinder

A framed four-manifold contains the cylinder over a framed three-manifold.  A complex structure on
the slices, which is given in the frame of the four-manifold, can be read in the frame of the slices
at any time, and the results for different times are homotopic.  The same holds for two frames which
have the same spin structure.

## Main results

* `FurtherProofs.PropertyP.IsConjField.of_cylinderMap`
* `FurtherProofs.PropertyP.IsConjField.of_carriesField`
* `FurtherProofs.PropertyP.IsConjField.of_isProductPart`
-/

open scoped Quaternion Matrix Manifold ContDiff
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {G : Type*} [Group G] [MulAction G N] {q q' : G → ℍ[ℝ]}

section Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {Φ : ℝ × N → M}

/-- The matrix of the coordinates of a cylinder in the frames. -/
theorem IsCylinderMap.exists_matrix (hΦ : IsCylinderMap I (𝓡 3) G univ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (ht' : IsTwist f q') :
    ∃ A : ℝ × N → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => A p i j) ∧ (∀ p, (A p).det ≠ 0) ∧
      (∀ t (g : G) y, A (t, g • y) = A (t, y)) ∧
      ∀ p i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I Φ p (cylinderFrame f i p) =
        ∑ j, A p i j • e j (Φ p) := by
  obtain ⟨A, hA, hA0, hA'⟩ := exists_frameMatrix
    (fun p => hΦ.isLocalDiffeomorphAt isOpen_univ p (mem_univ _)) (isLocalFrameOn_cylinderFrame hf)
      he
  refine ⟨A, hA, hA0, fun t g y => ?_, hA'⟩
  refine matrix_eq_of_sum_smul_eq he (w := Φ (t, g • y)) fun i => (hA' (t, g • y) i).symm.trans
    ((hΦ.mfderiv_smul_mfderiv isOpen_univ ht ht' g (p := (t, y)) (mem_univ _) i).symm.trans ?_)
  rw [hA', map_sum]
  refine (Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
    (congrArg (A (t, y) i j • ·) (ht.mfderiv_smul g j (Φ (t, y))))).trans ?_
  exact congrArg (fun x => (∑ j, A (t, y) i j • e j x : E)) (hΦ.smul g t y (mem_univ t)).symm

end Matrix

section Degree

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {u : N → ℍ[ℝ]} {d : ℍ[ℝ]}
  {A B : N → Matrix (Fin 4) (Fin 4) ℝ}

/-- **Complex structures on the slices at different times.** -/
theorem IsConjField.of_cylinderMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MulAction G M]
    {e : Fin 4 → (x : M) → TangentSpace I x} {Φ : ℝ × N → M} {s : N → ℍ[ℝ]} {a b : ℝ}
    (h : IsConjField f G d u fun y => unitTurn (A y) (s y)) (hΦ : IsCylinderMap I (𝓡 3) G univ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f.toFun q')
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs1 : ∀ y, s y * s y = -1)
    (hsG : ∀ (g : G) y, s (g • y) = s y)
    (hA : ∀ y i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I Φ (a, y) (cylinderFrame f.toFun i (a, y)) =
      ∑ j, A y i j • e j (Φ (a, y)))
    (hB : ∀ y i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I Φ (b, y) (cylinderFrame f.toFun i (b, y)) =
      ∑ j, B y i j • e j (Φ (b, y))) :
    IsConjField f G d u fun y => unitTurn (B y) (s y) := by
  obtain ⟨C, hC, hC0, hCG, hC'⟩ := hΦ.exists_matrix he ht f.isFrame ht'
  have h1 : ∀ y, A y = C (a, y) := fun y =>
    matrix_eq_of_sum_smul_eq he fun i => (hA y i).symm.trans (hC' (a, y) i)
  have h2 : ∀ y, B y = C (b, y) := fun y =>
    matrix_eq_of_sum_smul_eq he fun i => (hB y i).symm.trans (hC' (b, y) i)
  have h3 := IsConjField.of_matrixPath (M := fun p => C (a + p.1 * (b - a), p.2)) (s := s)
    (f := f) (G := G) (d := d) (u := u) (by simpa only [zero_mul, add_zero, ← h1] using h)
    (fun i j => (hC i j).comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).comp_contMDiff
      contMDiff_fst).prodMk contMDiff_snd)) (fun p => hC0 _) (fun t g y => hCG _ g y) hs hs1 hsG
  simpa only [one_mul, add_sub_cancel, ← h2] using h3

end Degree

section Spin

variable {G : Type} [Group G] [MulAction G N] {q q' : G → ℍ[ℝ]} [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {u : N → ℍ[ℝ]} {d : ℍ[ℝ]} {A B : N → Matrix (Fin 4) (Fin 4) ℝ} {P X : Piece G q} {k : P → X}
  {s : P → ℍ[ℝ]} {s' : X → ℍ[ℝ]} {Φ : ℝ × N → P} {t : ℝ}

/-- **Complex structures in frames with the same spin structure.** -/
theorem IsConjField.of_carriesField (h : IsConjField f G d u fun y => unitTurn (A y) (s (Φ (t, y))))
    (hk : Piece.CarriesField k s s') (hk' : Piece.IsPart k)
    (hΦ : IsCylinderMap (𝓡 4) (𝓡 3) G univ Φ) (ht' : IsTwist f.toFun q')
    (hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs1 : ∀ x, s x * s x = -1)
    (hsG : ∀ (g : G) x, s (g • x) = s x)
    (hA : ∀ y i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ (t, y) (cylinderFrame f.toFun i (t, y)) =
      ∑ j, A y i j • P.frame j (Φ (t, y)))
    (hB : ∀ y i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (fun p => k (Φ p)) (t, y)
      (cylinderFrame f.toFun i (t, y)) = ∑ j, B y i j • X.frame j (k (Φ (t, y)))) :
    IsConjField f G d u fun y => unitTurn (B y) (s' (k (Φ (t, y)))) := by
  obtain ⟨T, hT, hs'⟩ := hk
  obtain ⟨C, hC, hC0, hCG, hC'⟩ := hΦ.exists_matrix P.isLocalFrameOn P.isTwist f.isFrame ht'
  have h1 : ∀ y, A y = C (t, y) := fun y =>
    matrix_eq_of_sum_smul_eq P.isLocalFrameOn fun i => (hA y i).symm.trans (hC' (t, y) i)
  have hΦt : ContMDiff (𝓡 3) (𝓡 4) ∞ fun y => Φ (t, y) := fun y =>
    (hΦ.contMDiffAt isOpen_univ (p := (t, y)) (mem_univ _)).comp y
      (contMDiff_const.prodMk contMDiff_id y)
  have h2 : ∀ y, B y = A y * T.matrix (Φ (t, y)) := fun y =>
    matrix_eq_of_sum_smul_eq X.isLocalFrameOn fun i => (hB y i).symm.trans (by
      refine (mfderiv_comp_apply (t, y) ((hk'.contMDiff _).mdifferentiableAt (by simp))
        ((hΦ.contMDiffAt isOpen_univ (p := (t, y)) (mem_univ _)).mdifferentiableAt (by simp))
          _).trans ?_
      rw [hA, map_sum]
      simp only [map_smul, hT _ (Φ (t, y))]
      exact sum_smul_sum_smul _ _ _ _)
  have h3 := IsConjField.of_matrixPath (M := fun p => C (t, p.2) * T.path (p.1, Φ (t, p.2)))
    (s := fun y => s (Φ (t, y))) (f := f) (G := G) (d := d) (u := u)
    (by simpa only [T.path_zero, mul_one, ← h1] using h)
    (fun i j p => contMDiffAt_mul_apply (fun i j => ((hC i j).comp
      (contMDiff_const.prodMk contMDiff_snd)) p) (fun i j => ((T.contMDiff_path i j).comp
        (contMDiff_fst.prodMk (hΦt.comp contMDiff_snd))) p) i j)
    (fun p => by
      rw [Matrix.det_mul]
      exact mul_ne_zero (hC0 _) (T.det_ne_zero _))
    (fun r g y => by simp only [hCG, hΦ.smul g t y (mem_univ t), T.path_smul]) (hs.comp hΦt)
    (fun y => hs1 _) fun g y => by simp only [hΦ.smul g t y (mem_univ t), hsG]
  have h4 : (fun y => unitTurn (B y) (s' (k (Φ (t, y))))) =
      fun y => unitTurn (C (t, y) * T.path (1, Φ (t, y))) (s (Φ (t, y))) := funext fun y => by
    have hl := T.norm_left (Φ (t, y))
    have hr := T.norm_right (Φ (t, y))
    rw [h2, hs', SpinTurn.matrix, ← mul_assoc, unitTurn_mul_left _ (pairTurn_mem hl hr)
      (conj_mul_self hl (hs1 _)), quaternionTurn_pairTurn hl hr, h1]
    congr 1
    simp only [← mul_assoc, self_mul_star_of_norm_eq_one hl, one_mul]
    rw [mul_assoc, self_mul_star_of_norm_eq_one hl, mul_one]
  rw [h4]
  exact h3

/-- **Complex structures on the slices of a product part**, which arises from a cylinder in another
frame when that frame is changed off the slice at the time `b`. -/
theorem IsConjField.of_isProductPart {X Y : Piece G q} {k : P → X} {i : X → Y} {s' : X → ℍ[ℝ]}
    {b : ℝ} {S : Set ℝ} {τ : Y → ℝ} {j : OpenPartialHomeomorph (ℝ × N) Y}
    (h : IsConjField f G d u fun y => unitTurn (A y) d) (hd : d * d = -1)
    (hk : Piece.CarriesField k (fun _ => d) s') (hk' : Piece.IsPart k) (hi : Piece.IsPart i)
    (hΦ : IsCylinderMap (𝓡 4) (𝓡 3) G univ Φ) (ht' : IsTwist f.toFun q')
    (hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ s') (hs1 : ∀ x, s' x * s' x = -1)
    (hsG : ∀ (g : G) x, s' (g • x) = s' x)
    (hA : ∀ y i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ (0, y) (cylinderFrame f.toFun i (0, y)) =
      ∑ j, A y i j • P.frame j (Φ (0, y)))
    (hib : ∀ y m, mfderiv (𝓡 4) (𝓡 4) i (k (Φ (b, y))) (X.frame m (k (Φ (b, y)))) =
      Y.frame m (i (k (Φ (b, y)))))
    (hj : IsProductPart G f.toFun Y.frame S τ B j) (h0 : 0 ∈ S) (hji : ∀ p, j p = i (k (Φ p))) :
    IsConjField f G d u fun y => quaternionTurn (B y) (s' (k (Φ (0, y)))) := by
  have hΨ := hk'.isCylinderMap_comp hΦ isOpen_univ
  have hΩ := hi.isCylinderMap_comp hΨ isOpen_univ
  obtain ⟨C, -, -, -, hC⟩ := hΨ.exists_matrix X.isLocalFrameOn X.isTwist f.isFrame ht'
  have hs2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => s' (k (Φ (0, y))) :=
    hs.comp (hk'.contMDiff.comp fun y => (hΦ.contMDiffAt isOpen_univ (p := (0, y))
      (mem_univ _)).comp y (contMDiff_const.prodMk contMDiff_id y))
  have hsG' : ∀ (g : G) y, s' (k (Φ (0, g • y))) = s' (k (Φ (0, y))) := fun g y => by
    rw [hΦ.smul g 0 y (mem_univ _), hk'.map_smul, hsG]
  have h2 := h.of_carriesField hk hk' hΦ ht' contMDiff_const (fun _ => hd) (fun _ _ => rfl) hA
    fun y => hC (0, y)
  have h3 := h2.of_cylinderMap hΨ X.isLocalFrameOn X.isTwist ht' hs2 (fun y => hs1 _) hsG'
    (fun y => hC (0, y)) fun y => hC (b, y)
  have h4 := h3.of_cylinderMap (b := 0) hΩ Y.isLocalFrameOn Y.isTwist ht' hs2 (fun y => hs1 _) hsG'
    (fun y m => (mfderiv_comp_apply (b, y) ((hi.contMDiff _).mdifferentiableAt (by simp))
      ((hΨ.contMDiffAt isOpen_univ (p := (b, y)) (mem_univ _)).mdifferentiableAt (by simp))
        _).trans ((congrArg _ (hC (b, y) m)).trans ((map_sum _ _ _).trans
          (Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans (congrArg _ (hib y l))))))
    (fun y m => by
      have h5 := hj.mfderiv_eq (0, y) m h0
      rw [show ⇑j = i ∘ k ∘ Φ from funext hji] at h5
      exact h5)
  have h5 : (fun y => quaternionTurn (B y) (s' (k (Φ (0, y))))) =
      fun y => unitTurn (B y) (s' (k (Φ (0, y)))) :=
    funext fun y => (unitTurn_eq (hj.turn_mem y) (hs1 _)).symm
  rw [h5]
  exact h4

end Spin

end FurtherProofs.PropertyP
