/-
The rest of a twisted space without a separating neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Fourfold
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.Proofs.EvenSides
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SeparatedTube
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SheetsSystem

/-!
# Spaces without a separating neck of genus two

Let a neck of genus two separate a twisted space, and let the complex structure be constant on the
neck.  If the neck is taken out, then the rest is the disjoint union of two halves, and the degree
of the first one is even.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_isRest_even`
-/

open scoped Quaternion Matrix Manifold ContDiff Topology
open Set Function Manifold Filter
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

theorem strictMono_neckRadius : StrictMono neckRadius := fun s t h =>
  Real.exp_lt_exp.2 (by linarith [Real.sigmoid_strictMono h])

section Side

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {K : SurfaceNeck}
  {Φ : ℝ × N → K.piece} {X : TwistedSpace} {k : K.piece → X.toPiece}

/-- **The side of the negative times** of a separating neck. -/
theorem SurfaceNeck.IsCylinder.exists_side (h : K.IsCylinder Φ f) (hk : Piece.IsPart k)
    (hs : K.IsSeparating k) :
    ∃ U : Set X.toPiece, IsOpen U ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) ∧
      IsClosed (U ∪ range fun y => k (Φ (0, y))) ∧ (∀ y, k (Φ (-1, y)) ∈ U) ∧
        ∀ y, k (Φ (1, y)) ∉ U := by
  obtain ⟨c, θ, hc, hθ, hΦθ⟩ := h.exists_plane_eq
  have h1 (p) : ‖K.plane (Φ p)‖ = neckRadius (c * p.1) := by
    rw [hΦθ, norm_mul, hθ, mul_one, Complex.norm_real, Real.norm_of_nonneg (neckRadius_pos _).le]
  have h2 (t) : neckRadius t < 1 ↔ t < 0 := by
    rw [← neckRadius_zero, strictMono_neckRadius.lt_iff_lt]
  have h3 (t) : 1 < neckRadius t ↔ 0 < t := by
    rw [← neckRadius_zero, strictMono_neckRadius.lt_iff_lt]
  obtain ⟨U, hU, hUG, hUc, hU1, hU2⟩ := hs
  have hZ : k '' {x | ‖K.plane x‖ = 1} = range fun y => k (Φ (0, y)) := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨⟨t, y⟩, rfl⟩ := h.surjective x
      have h4 : c * t = 0 :=
        injective_neckRadius ((h1 _).symm.trans (hx.trans neckRadius_zero.symm))
      obtain rfl := (mul_eq_zero.1 h4).resolve_left hc
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (h1 _).trans (by rw [mul_zero, neckRadius_zero]), rfl⟩
  rw [hZ] at hUc
  have hΦc : Continuous Φ :=
    (contMDiffOn_univ.1 (h.isCylinderMap.contMDiffOn.mono fun _ _ => trivial)).continuous
  have h4 (t y) (ht : 0 < c * t) : k (Φ (t, y)) ∉ U := fun h5 =>
    disjoint_left.1 hU2 h5 ⟨_, ((h3 _).2 ht).trans_eq (h1 (t, y)).symm, rfl⟩
  have h5 (t y) (ht : c * t < 0) : k (Φ (t, y)) ∈ U :=
    hU1 ⟨_, (h1 (t, y)).trans_lt ((h2 _).2 ht), rfl⟩
  rcases hc.lt_or_gt with hc | hc
  · have h6 (y) : k (Φ (0, y)) ∉ U := fun h6 => by
      have h7 : ∀ᶠ t in 𝓝 (0 : ℝ), k (Φ (t, y)) ∈ U :=
        (hk.contMDiff.continuous.comp (hΦc.comp (Continuous.prodMk_left y))).continuousAt
          (hU.mem_nhds h6)
      obtain ⟨t, ht, ht'⟩ := ((h7.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
      exact h4 t y (mul_pos_of_neg_of_neg hc ht') ht
    refine ⟨(U ∪ range fun y => k (Φ (0, y)))ᶜ, hUc.isOpen_compl, fun g x hx hgx => hx ?_, ?_,
      fun y hy => ?_, fun y hy => hy (.inl (h5 1 y (by linarith)))⟩
    · refine hgx.imp (fun h7 => inv_smul_smul g x ▸ hUG g⁻¹ _ h7) ?_
      rintro ⟨y, hy : k (Φ (0, y)) = g • x⟩
      refine ⟨g⁻¹ • y, ?_⟩
      show k (Φ (0, g⁻¹ • y)) = x
      rw [h.isCylinderMap.smul g⁻¹ 0 y trivial, hk.map_smul, hy, inv_smul_smul]
    · have h7 : (U ∪ range fun y => k (Φ (0, y)))ᶜ ∪ range (fun y => k (Φ (0, y))) = Uᶜ := by
        ext x
        simp only [mem_union, mem_compl_iff, not_or]
        constructor
        · rintro (h7 | ⟨y, rfl⟩)
          · exact h7.1
          · exact h6 y
        · exact fun h7 => (em _).symm.imp_left fun h8 => ⟨h7, h8⟩
      rw [h7]
      exact hU.isClosed_compl
    · rcases hy with hy | ⟨z, hz⟩
      · exact h4 (-1) y (by linarith) hy
      · have h7 : ((0 : ℝ), z) = (-1, y) := h.isCylinderMap.injOn (mem_univ (0 : ℝ))
          (mem_univ (-1 : ℝ)) (hk.injective hz)
        norm_num at h7
  · exact ⟨U, hU, hUG, hUc, fun y => h5 _ y (by linarith), fun y => h4 _ y (by linarith)⟩

end Side

open FarTopology.InstantonClosed SpectralFlow

variable {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R] [ChartedSpace ℂ R]
  [IsManifold 𝓘(ℝ, ℂ) ∞ R] {up low : ℂ → R} {α : Fin 2 → C(R, Circle)} {n n' : Fin 3 → R → ℝ}
  {u u' : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x}
  [MeasurableSpace (circleProductRoots α 0).Cover] [BorelSpace (circleProductRoots α 0).Cover]
  {o : Manifold.Orientation (𝓡 3) (circleProductRoots α 0).Cover} {f₀ f : OrientedFrame o}

/-- **A separating neck of genus two is taken out** of a twisted space whose complex structure is
constant on the neck.  The rest is the disjoint union of two halves, and the degree of the first one
is even. -/
theorem SurfaceNeck.exists_isRest_even (oR : Manifold.Orientation 𝓘(ℝ, ℂ) R)
    (hR : Surface.IsOfType R 2 0 0) (h : IsFramedDoubleTorus up low α n u)
    (hf₀ : f₀.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n u))
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n' u')
    (hf : f.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n' u')) (K : SurfaceNeck)
    (hK : K.complexity = 2) :
    ∃ Φ : ℝ × (circleProductRoots α 0).Cover → K.piece, K.IsCylinder Φ f.toFun ∧ K.IsStandard Φ ∧
      ∀ ⦃X : TwistedSpace⦄ ⦃k : K.piece → X.toPiece⦄, Piece.IsPart k →
        Piece.CarriesField k (fun _ => unitI) X.complexField → K.IsSeparating k → X.IsConnected →
        ∃ (A : (circleProductRoots α 0).Cover → Matrix (Fin 4) (Fin 4) ℝ)
          (c : (circleProductRoots α 0).Cover → ℍ[ℝ])
          (O : TwistedHalf (sheetsFrame id f.toFun) (lineEndTurn A) fun y => c (Sheets.proj y))
          (g : O.toPiece → X.toPiece) (ε : ℤˣ)
          (M : ∀ s : ℤˣ, TwistedHalf (fun i y => ((s : ℤ) : ℝ) • f.toFun i y)
            (fun y => ((s : ℤ) : ℝ) • A y) c) (j : ∀ s, (M s).toPiece → O.toPiece),
          ((∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k) ∧
            (∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
            ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) ∧
          (ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c ∧ (∀ y, c y * c y = -1) ∧
            ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y) ∧
          O.IsRest f.toFun A c Sheets.mk X (k ∘ Φ) g ε ∧ O.IsSum M Sheets.mk j ∧
          ∀ [MeasurableSpace (M 1).toPiece] [BorelSpace (M 1).toPiece]
            (ht : IsTwist f.toFun pairTwist) ⦃δ : ℝ⦄,
            Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
              (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)) →
                Even ((M 1).degree δ) := by
  obtain ⟨Φ, hΦ, hΦK, heven⟩ := K.exists_isCylinder_even_degree oR hR h hf₀ hn hf hK
  refine ⟨Φ, hΦ, hΦK, fun X k hk hkJ hs hX => ?_⟩
  obtain ⟨y₀, -⟩ := RootData.surjective_proj (b := circleProductRoots α 0) (1, up 0)
  have : Nonempty (circleProductRoots α 0).Cover := ⟨y₀⟩
  have hft : IsTwist f.toFun pairTwist := hf ▸ RootData.isTwist _ _
  have hΨ := hk.isCylinderMap_comp hΦ.isCylinderMap isOpen_univ
  obtain ⟨Y, i₁, -, hi, his, hiK, τ₁, A, j₁, hj₁, hjΨ, hc⟩ :=
    X.exists_isProductPart_frame hΨ f.isFrame hft (fun p => by
      obtain ⟨B, hB, hB'⟩ := hΦ.exists_matrix p
      exact hk.det_coeff_pos ((hΦ.isCylinderMap.contMDiffAt isOpen_univ trivial).mdifferentiableAt
        (by simp)) hB hB') 12
  have h0 : (0 : ℝ) ∈ Ioo (-12 : ℝ) 12 := by norm_num
  obtain ⟨O, g, ε, hO⟩ := hj₁.exists_isRest finrank_euclideanSpace_fin f.isFrame hft hX hi his
    (hΨ.isCompact_image _ _) hiK hjΨ fun t ht y => hc t (Ioo_subset_Icc_self ht) y
  obtain ⟨U, hU, hUG, hUc, hU1, hU2⟩ := hΦ.exists_side hk hs
  obtain ⟨M, j, hM⟩ := hO.exists_isSum_sides (χ := Sheets.mk)
    (fun s => isFrameEmbedding_sheetsFrame (f := f.toFun) (ε := id) s) (fun s => rfl)
    (D := fun s y => ((s : ℤ) : ℝ) • A y) (fun s y => rfl) (d := fun _ => _) (fun s y => rfl) hU hUG
    hUc hU1 hU2
  have h1 : ContMDiff (𝓡 3) (𝓡 4) ∞ fun y => k (Φ (0, y)) :=
    (contMDiffOn_univ.1 (hΨ.contMDiffOn.mono fun _ _ => trivial)).comp
      (contMDiff_const.prodMk contMDiff_id)
  refine ⟨A, fun y => X.complexField (k (Φ (0, y))), O, g, ε, M, j, ⟨hj₁.contMDiff_turn,
    hj₁.turn_mem, fun g y => hj₁.turn_smul Y.isLocalFrameOn Y.isTwist hft g h0 y⟩,
    ⟨X.isComplexField.contMDiff.comp h1, fun y => X.isComplexField.mul_self _, fun g y =>
      (congrArg X.complexField (hΨ.smul g 0 y trivial)).trans (X.isComplexField.smul g _)⟩, hO, hM,
    fun ht δ hδ => ?_⟩
  have h2 : ∀ (e : Fin 3 → (y : (circleProductRoots α 0).Cover) → TangentSpace (𝓡 3) y)
      (D : (circleProductRoots α 0).Cover → Matrix (Fin 4) (Fin 4) ℝ), f.toFun = e → A = D →
      ∀ (L : TwistedHalf e D fun y => X.complexField (k (Φ (0, y)))) [MeasurableSpace L.toPiece]
        [BorelSpace L.toPiece], Even (L.degree δ) := by
    rintro _ _ rfl rfl L _ _
    refine heven hk hkJ hi (b := 14) (fun y m => hiK _ ?_ m) hj₁ h0 hjΨ (fun _ => rfl) L ht hδ
    rintro ⟨p, hp, hpy⟩
    obtain rfl := hΨ.injOn (mem_univ p.1) (mem_univ (14 : ℝ)) hpy
    norm_num at hp
  exact h2 _ _ (by simp) (by simp) (M 1)

end FurtherProofs.PropertyP
