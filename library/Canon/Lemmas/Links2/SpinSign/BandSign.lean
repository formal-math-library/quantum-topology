/-
The sign of a framed link in a parallelized 3-manifold.
-/
import Canon.Lemmas.Links2.SpinSign.GramSchmidt
import Canon.Lemmas.Links2.SpinSign.ParallelSpin
import Canon.Lemmas.Skein.FrameSign.Presentation
import Canon.Published2.SpinSign

/-!
# The sign of a framed link in a parallelized 3-manifold

In the proofs a framed link in a parallelized 3-manifold has a sign, the product of the signs of its
bands (`Skein.FrameSign.linkSignOf`, `Skein.FrameSign.bandSign`). It is the official sign of the
framed link (`Published2.IsSpinSign`) for the spin structure of the parallelization.

## Main statements

* `Published2.Links.FrameSign.isSpinSign_iff`: for framed links.
* `Published2.Links.FrameSign.isSpinSign_bandSign_iff`: for framed knots.
* `Published2.Links.FrameSign.isSpinSign_frameSign_iff`: for framed links given as sets.
-/

noncomputable section

open Bundle Module Set Manifold FundamentalGroup
open scoped Manifold ContDiff Topology Matrix

namespace Published2.Links.FrameSign

open Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [ConnectedSpace M] {τ : TangentBundle I M → Fin 3 → ℝ}
  {o : Manifold.Orientation I M} {p₀ : OrientedFrameBundle o}

/-- Changing the signs of both vectors of a closed curve of independent pairs does not change the
sign of the curve of their frames. -/
theorem seg_flagFrame_neg_neg {u v : ℝ → Fin 3 → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t, u t ⨯₃ v t ≠ 0) (hu1 : u 0 = u 1) (hv1 : v 0 = v 1) :
    seg (fun t => flagFrame (-u t) (-v t)) 0 1 = seg (fun t => flagFrame (u t) (v t)) 0 1 := by
  simp only [flagFrame_neg_neg (h _)]
  exact seg_mul_right_of_eq (continuousOn_flagFrame_comp hu.continuousOn hv.continuousOn
    fun t _ => h t) (by rw [hu1, hv1]) _

/-- The value of the spin structure of a parallelization on a closed curve of frames is the sign of
the curve of the orthonormal frames of the coordinates of their first two vectors. -/
theorem parallelSpin_apply (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} {φ : C(Circle, OrientedFrameBundle o)}
    (hg : RepresentsLoop g φ) : (parallelSpin hτ h p₀).1 g =
      seg (fun t : ℝ => flagFrame (τ ((φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0)))
        (τ ((φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1)))) 0 1 := by
  have h01 : Circle.exp (2 * Real.pi * 0) = Circle.exp (2 * Real.pi * 1) := by simp
  refine (spinPullback_eq_seg _ hg).trans ((seg_eq_seg_flagFrame (by fun_prop) (by rw [h01])).trans
    ?_)
  have hcol : ∀ p : OrientedFrameBundle o, ∀ k, (frameMap hτ h p₀ p).1.col k =
      side τ h p₀ • τ (p.1.2 (Fin.cast h k)) := fun p k => rfl
  simp only [hcol]
  have hc : ∀ k, Continuous fun t : ℝ =>
      τ ((φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h k)) := fun k =>
    hτ.continuous.comp ((continuous_apply _).comp (continuous_snd.comp
      (continuous_subtype_val.comp (by fun_prop))))
  unfold side
  split_ifs
  · simp only [one_smul]
  · simp only [neg_one_smul]
    refine seg_flagFrame_neg_neg (hc 0) (hc 1) (fun t => ?_) (by rw [h01]) (by rw [h01])
    have h1 := cross_col_ne_zero (frameMap hτ h p₀ (φ (Circle.exp (2 * Real.pi * t))))
    rw [hcol, hcol, LinearMap.map_smul₂, map_smul, smul_smul, side_mul_side, one_smul] at h1
    exact h1

/-- Three tangent vectors whose coordinates are on the side of the frames of the manifold form a
positively oriented frame. -/
theorem isOrientedFrame_of_pos (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p₀ : OrientedFrameBundle o) {x : M} {w : Fin 3 → TangentSpace I x}
    (hw : 0 < side τ h p₀ * (Matrix.of fun l k => τ ⟨x, w k⟩ l).det) :
    IsOrientedFrame o (x, fun i => ⟨x, w (Fin.cast h.symm i)⟩) := by
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    FiniteDimensional.of_finrank_pos (V := E) (h ▸ three_pos)
  have : Nonempty (Fin (finrank ℝ E)) := ⟨Fin.cast h 0⟩
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    Basis.adjustToOrientation (finBasis ℝ (TangentSpace I x)) (o.toFun x)
  have hb : b.orientation = o.toFun x := Basis.orientation_adjustToOrientation _ _
  let c : Basis (Fin 3) ℝ (TangentSpace I x) := b.reindex (finCongr h.symm)
  have hc := side_mul_det_pos hτ h p₀ ⟨(x, fun i => ⟨x, b i⟩), b, hb, fun _ => rfl⟩
  rw [coordMatrix_eq_toMatrix hτ h (b := b) fun _ => rfl, ← Basis.det_apply] at hc
  have hD := congr($(AlternatingMap.eq_smul_basis_det c
    ((Pi.basisFun ℝ (Fin 3)).det.compLinearMap (equivAt hτ h x))) w)
  have hpos : 0 < c.det w := by
    have h1 : (Matrix.of fun l k => τ ⟨x, w k⟩ l).det =
        (Pi.basisFun ℝ (Fin 3)).det (c.map (equivAt hτ h x)) * c.det w := hD
    rw [h1, ← mul_assoc] at hw
    exact (mul_pos_iff_of_pos_left hc).1 hw
  obtain ⟨h1, h2⟩ := (Module.Basis.is_basis_iff_det c).2 hpos.ne'.isUnit
  refine ⟨(Basis.mk h1 h2.ge).reindex (finCongr h), ?_, fun i => ?_⟩
  · have h3 : (Basis.mk h1 h2.ge).orientation = c.orientation := by
      rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
      exact hpos
    rw [Basis.orientation_reindex, h3, ← Basis.orientation_reindex, ← hb]
    congr 1
    ext i
    simp [c]
  · simp

/-- **Frames along a band.**  The velocity of the core of a band and the derivative across the band
are the first two vectors of a closed curve of positively oriented frames. -/
theorem exists_frameLoop (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p₀ : OrientedFrameBundle o) {β : ℝ × ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β)
    (hper : ∀ s t, β (s + 1, t) = β (s, t))
    (hinj : ∀ t : ℝ, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (t, 0))) :
    ∃ φ : C(Circle, OrientedFrameBundle o), ∀ t : ℝ,
      (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) =
          ⟨β (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I β (t, 0) (1, 0)⟩ ∧
        (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) =
          ⟨β (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I β (t, 0) (0, 1)⟩ := by
  let V (a : ℝ × ℝ) (t : ℝ) : TangentBundle I M := ⟨β (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I β (t, 0) a⟩
  have hV : ∀ a, Continuous (V a) := fun a =>
    (continuous_mfderiv_apply hβ a).comp (by fun_prop : Continuous fun t : ℝ => ((t, 0) : ℝ × ℝ))
  have hVp : ∀ a t, V a (t + 1) = V a t := fun a t => mfderiv_apply_add_one hβ hper t 0 a
  -- the third vector, from its coordinates
  let c (t : ℝ) : Fin 3 → ℝ := side τ h p₀ • τ (V (1, 0) t) ⨯₃ τ (V (0, 1) t)
  let N (x : M) (c : Fin 3 → ℝ) : TangentBundle I M := ⟨x, (equivAt hτ h x).symm c⟩
  have hc : Continuous c := (continuous_const_smul _).comp (continuous_cross.comp
    ((hτ.continuous.comp (hV (1, 0))).prodMk (hτ.continuous.comp (hV (0, 1)))))
  let w (t : ℝ) : Fin 3 → TangentSpace I (β (t, 0)) :=
    ![(V (1, 0) t).2, (V (0, 1) t).2, (N (β (t, 0)) (c t)).2]
  have hw : ∀ t, IsOrientedFrame o (β (t, 0), fun i => ⟨β (t, 0), w t (Fin.cast h.symm i)⟩) :=
    fun t => isOrientedFrame_of_pos hτ h p₀ (by
      have h1 : (Matrix.of fun l k => τ ⟨β (t, 0), w t k⟩ l) =
          columns (τ (V (1, 0) t)) (τ (V (0, 1) t)) (c t) := by
        ext l k
        fin_cases k
        · rfl
        · rfl
        · exact congrFun ((equivAt hτ h (β (t, 0))).apply_symm_apply (c t)) l
      rw [h1, det_columns, triple_product_permutation, triple_product_permutation, smul_dotProduct,
        smul_eq_mul, ← mul_assoc, side_mul_side, one_mul]
      exact dotProduct_self_pos (hτ.cross_mfderiv_ne_zero (hinj t)))
  let F (t : ℝ) : OrientedFrameBundle o := ⟨_, hw t⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ((hβ.continuous.comp (by fun_prop)).prodMk
      (continuous_pi fun i => ?_)) _
    generalize Fin.cast h.symm i = k
    fin_cases k
    · exact hV _
    · exact hV _
    · exact continuous_mk hτ h (hβ.continuous.comp (by fun_prop)) hc
  have hFp : Function.Periodic F 1 := fun t => by
    refine Subtype.ext (Prod.ext (hper t 0) (funext fun i => ?_))
    have key : ∀ k, (⟨β (t + 1, 0), w (t + 1) k⟩ : TangentBundle I M) = ⟨β (t, 0), w t k⟩ := by
      intro k
      fin_cases k
      · exact hVp _ t
      · exact hVp _ t
      · exact congrArg₂ N (hper t 0) (by simp only [c, hVp])
    exact key _
  have hl : Continuous hFp.lift := continuous_quot_lift _ hF
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have he : ∀ t : ℝ, e t = Circle.exp (2 * Real.pi * t) := fun t => by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  refine ⟨⟨hFp.lift ∘ e.symm, hl.comp e.symm.continuous⟩, fun t => ?_⟩
  have h1 : hFp.lift (e.symm (Circle.exp (2 * Real.pi * t))) = F t := by
    rw [← he]
    exact congrArg hFp.lift (e.symm_apply_apply t)
  simp only [ContinuousMap.coe_mk, Function.comp_apply, h1]
  exact ⟨rfl, rfl⟩

/-- **The sign of a framed link** in an oriented 3-manifold with a parallelization, in the sense of
the proofs, is its official sign for the spin structure of the parallelization. -/
theorem isSpinSign_iff (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p₀ : OrientedFrameBundle o) {n : ℕ} (b : Fin n → ℝ × ℝ → M) (ε : ℤˣ) :
    IsSpinSign (parallelSpin hτ h p₀) b ε ↔ Skein.IsBandFamily I b ∧ ε = linkSignOf I τ b := by
  refine and_congr_right fun hb => ?_
  have key : ∀ (φ : Fin n → C(Circle, OrientedFrameBundle o))
      (g : Fin n → FundamentalGroup (OrientedFrameBundle o) p₀), (∀ i (t : ℝ),
        (φ i (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) =
            ⟨b i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) (1, 0)⟩ ∧
          (φ i (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) =
            ⟨b i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) (0, 1)⟩) →
      (∀ i, RepresentsLoop (g i) (φ i)) →
        ∏ i, -(parallelSpin hτ h p₀).1 (g i) = linkSignOf I τ b := fun φ g h1 h2 =>
    Finset.prod_congr rfl fun i _ => congrArg Neg.neg ((parallelSpin_apply hτ h (h2 i)).trans (by
      simp only [h1]
      rfl))
  constructor
  · rintro ⟨_, φ, g, h1, h2, rfl⟩
    exact key φ g h1 h2
  · rintro rfl
    have := Skein.pathConnectedSpace_orientedFrameBundle p₀
    choose φ hφ using fun i => exists_frameLoop hτ h p₀ (hb.1 i) (hb.2.1 i) fun t =>
      hb.2.2.1 i t 0 (by simp)
    choose g hg using fun i => exists_representsLoop p₀ (φ i)
    exact ⟨h, φ, g, hφ, hg, (key φ g hφ hg).symm⟩

/-- **The sign of a framed knot** in an oriented 3-manifold with a parallelization, in the sense of
the proofs, is its official sign for the spin structure of the parallelization. -/
theorem isSpinSign_bandSign_iff (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p₀ : OrientedFrameBundle o) (β : ℝ × ℝ → M) (ε : ℤˣ) :
    IsSpinSign (parallelSpin hτ h p₀) (fun _ : Fin 1 => β) ε ↔
      Skein.IsBandFamily I (fun _ : Fin 1 => β) ∧ ε = bandSign I τ β := by
  rw [isSpinSign_iff, linkSignOf, Fin.prod_univ_one]

/-- **The frame sign of a framed link** (`Skein.FramedLink.frameSign`), a set swept out by bands, in
an oriented 3-manifold with a parallelization: it is the official sign for the spin structure of the
parallelization, whatever bands sweep out the link. -/
theorem isSpinSign_frameSign_iff [T2Space M] (hτ : IsParallelization I τ) (h : 3 = finrank ℝ E)
    (p₀ : OrientedFrameBundle o) {L : Skein.FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : Skein.IsBandFamily I b) (hL : (L : Set M) = Skein.bandSet b) (ε : ℤˣ) :
    IsSpinSign (parallelSpin hτ h p₀) b ε ↔ ε = L.frameSign I τ := by
  rw [isSpinSign_iff, L.frameSign_eq hτ hb hL, and_iff_right hb]

end Published2.Links.FrameSign
