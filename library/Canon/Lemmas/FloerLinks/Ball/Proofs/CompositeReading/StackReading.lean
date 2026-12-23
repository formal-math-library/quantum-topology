/-
The stack of two readings reads a composite of morphisms of linked balls.
-/
import Canon.Lemmas.FloerLinks.Ball.Proofs.CompositeReading.Glue
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Coordinates
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Knot.CobordismStack

/-!
# The stack as a reading

In glued coordinates the surface of a composite is the stack of the surfaces of the two morphisms.
Away from the middle height its positive bases are those of the halves.  At the middle height they
are given by the collar of the outer morphism at the inner sphere.

## Main results

* `FloerLinks.Ball.isPositiveChart_of_isPieceOn`: charts of a piece are charts of the whole.
* `FloerLinks.Ball.mem_frames_of_piece`: bases in the halves.
* `FloerLinks.Ball.mem_frames_of_middle`: bases at the middle height.
* `FloerLinks.Ball.isCobordismInCoordinates_stack`: the stack reads the composite.
-/

open FoamCat Knot Set Filter Metric Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

open LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Piece

variable {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) E3 n₀} {L₁ : Link (𝓡 3) E3 n₁} {C : Set (E3 × ℝ)}
  {c : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)} {I : Set ℝ} {S : LinkCobordism L₀ L₁}
  {m k : ℝ}

/-- A chart of a piece of a cobordism, with the height changed, is a chart of the cobordism. -/
theorem isPositiveChart_of_isPieceOn (h : IsPieceOn C c I S m k) (hI : IsOpen I) (hm : 0 < m)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E3 × ℝ} (hφ : IsPositiveChart C c V φ)
    (hVI : ∀ q ∈ V, (φ q).2 ∈ I) :
    IsPositiveChart S.carrier S.coframe V (timeAffine m k hm.ne' ∘ φ) := by
  set Ψ := timeAffine (F := E3) m k hm.ne'
  refine (hφ.comp_homeomorph Ψ (contDiff_timeAffine m k hm.ne') (c' := S.coframe)
    fun q hq => ?_).of_inter_eq (U₀ := Ψ '' {p | p.2 ∈ I})
      (Ψ.isOpenMap _ (hI.preimage continuous_snd)) ?_
      (fun q hq => mem_image_of_mem Ψ (hVI q hq)) fun _ _ => rfl
  · have hw := hφ.wedge_pos hq
    rw [show φ q = ((φ q).1, (φ q).2) from rfl, (h _ (hVI q hq) _).2 (hφ.mapsTo hq),
      wedge_rescaleCoframe] at hw
    rw [fderiv_timeAffine]
    exact (pos_iff_pos_of_mul_pos hw).1 (inv_pos.2 hm)
  · ext p
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, ⟨q', hq', he⟩⟩
      obtain rfl := Ψ.injective he
      exact ⟨((h _ hq' _).1).1 hq, mem_image_of_mem _ hq'⟩
    · rintro ⟨hp, ⟨q, hq, rfl⟩⟩
      exact ⟨mem_image_of_mem _ (((h _ hq _).1).2 hp), mem_image_of_mem _ hq⟩

variable {X Y W : BallLink} {f : BallCobordism X Y}
  {Θ : sphere (0 : E4) 1 × ℝ → Y.space} {τ : E3 → sphere (0 : E4) 1}
  {K : Link (𝓡 3) E3 X.numComponents} {K' : Link (𝓡 3) E3 Y.numComponents}

/-- **Bases in a half.**  A chart of a piece has, in the coordinates, the positive bases of the
morphism, carried by the map that carries the coordinates. -/
theorem mem_frames_of_piece {S : LinkCobordism K K'} (hS : f.IsCobordismInCoordinates Θ τ S)
    (h : IsPieceOn C c I S m k) (hI : IsOpen I) (hm : 0 < m)
    (hI01 : ∀ t ∈ I, m * t + k ∈ Ioo (0 : ℝ) 1) {j : Y.space → W.space}
    (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j) {G : sphere (0 : E4) 1 × ℝ → W.space}
    (hG : ∀ p, ∀ t ∈ I, G (p, t) = j (Θ (p, m * t + k)))
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E3 × ℝ} (hφ : IsPositiveChart C c V φ) {v : ℝ × ℝ} (hv : v ∈ V)
    (hvI : (φ v).2 ∈ I) :
    let F : ℝ × ℝ → W.space := fun w => G (τ (φ w).1, (φ w).2)
    ((⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((0, 1) : ℝ × ℝ)⟩,
      ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((1, 0) : ℝ × ℝ)⟩) :
        TangentBundle (𝓡∂ 4) W.space × TangentBundle (𝓡∂ 4) W.space) ∈
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) j) (tangentMap (𝓡∂ 4) (𝓡∂ 4) j) '' f.surface.frames := by
  intro F
  have hVo : IsOpen (V ∩ (fun q => (φ q).2) ⁻¹' I) :=
    (continuous_snd.comp_continuousOn hφ.contDiffOn.continuousOn).isOpen_inter_preimage hφ.isOpen hI
  have hχ := isPositiveChart_of_isPieceOn h hI hm (hφ.mono inter_subset_left hVo) fun q hq => hq.2
  set χ := timeAffine (F := E3) m k hm.ne' ∘ φ
  set F₀ : ℝ × ℝ → Y.space := fun w => Θ (τ (χ w).1, (χ w).2)
  have hfr := hS.2.2.2.2.2 _ χ hχ v ⟨hv, hvI⟩ (hI01 _ hvI)
  have heq : F =ᶠ[𝓝 v] j ∘ F₀ := by
    filter_upwards [hVo.mem_nhds ⟨hv, hvI⟩] with w hw using hG _ _ hw.2
  have hF₀ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F₀ v :=
    (mdifferentiableAt_coordinates hS (hI01 _ hvI)).comp v
      (hχ.differentiableAt ⟨hv, hvI⟩).mdifferentiableAt
  have hd : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v u =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j (F₀ v) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F₀ v u) := fun u =>
    DFunLike.congr_fun ((((hj _).mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      hF₀.hasMFDerivAt).congr_of_eventuallyEq heq).mfderiv u
  exact ⟨_, hfr, Prod.ext
    (Bundle.TotalSpace.ext heq.eq_of_nhds.symm (heq_of_eq (hd _).symm))
    (Bundle.TotalSpace.ext heq.eq_of_nhds.symm (heq_of_eq (hd _).symm))⟩

end Piece

variable {X Y Z : BallLink} {f : BallCobordism X Y} {g : BallCobordism Y Z}
  {h : BallCobordism X Z} {Θ : sphere (0 : E4) 1 × ℝ → Y.space}
  {Θ' G : sphere (0 : E4) 1 × ℝ → Z.space} {τ : E3 → sphere (0 : E4) 1}
  {K : Link (𝓡 3) E3 X.numComponents} {L : Link (𝓡 3) E3 Y.numComponents}
  {M : Link (𝓡 3) E3 Z.numComponents} {S : LinkCobordism K L} {T : LinkCobordism L M}

/-- **Bases at the middle height.**  There the collar of the outer morphism at the inner sphere
gives a positive basis, and all positive charts of the stack induce its orientation. -/
theorem mem_frames_of_middle (hT : g.IsCobordismInCoordinates Θ' τ T)
    (hsub : g.surface.frames ⊆ h.surface.frames)
    (hGs : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ G (univ ×ˢ Icc 0 1))
    (hGup : ∀ p, ∀ t ∈ Icc (1 / 2 : ℝ) 1, G (p, t) = Θ' (p, 2 * t + -1))
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E3 × ℝ}
    (hφ : IsPositiveChart (S.stack T).carrier (S.stack T).coframe V φ) {v : ℝ × ℝ} (hv : v ∈ V)
    (hvt : (φ v).2 = 1 / 2) :
    let F : ℝ × ℝ → Z.space := fun w => G (τ (φ w).1, (φ w).2)
    ((⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((0, 1) : ℝ × ℝ)⟩,
      ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((1, 0) : ℝ × ℝ)⟩) :
        TangentBundle (𝓡∂ 4) Z.space × TangentBundle (𝓡∂ 4) Z.space) ∈ h.surface.frames := by
  intro F
  obtain ⟨hΘ', ⟨q, hτ, -⟩, hbot, -, -, -⟩ := hT
  obtain ⟨η, hη, hcol⟩ := exists_isCollarOn_stack_middle S T
  have hmem : (φ v).2 ∈ Ioo (1 / 2 - η) (1 / 2 + η) := by rw [hvt]; constructor <;> linarith
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (((hcol _ hmem).1 (φ v).1).1 (hφ.mapsTo hv))
  -- the cylinder chart of the stack at the point
  set V₀ : Set (ℝ × ℝ) := Ioo (s - Real.pi) (s + Real.pi) ×ˢ Ioo (1 / 2 - η) (1 / 2 + η)
  set ξ : ℝ × ℝ → E3 × ℝ := fun q => (L i q.1, q.2)
  have hξ : IsPositiveChart (S.stack T).carrier (S.stack T).coframe V₀ ξ := by
    refine (isPositiveChart_cylinderMap L (S.stack T).coframe i isOpen_Ioo s le_rfl fun t ht u => ?_
      ).of_inter_eq (U₀ := {p | p.2 ∈ Ioo (1 / 2 - η) (1 / 2 + η)})
      (isOpen_Ioo.preimage continuous_snd) ?_ (fun q hq => hq.2) fun _ _ => rfl
    · rw [show (S.stack T).coframe (L i u, t) = _ from (hcol t ht).2 i u]
      exact wedge_collarCoframe_pos (L.deriv_ne_zero i u)
    · ext p
      exact and_congr_left fun hp => ((hcol p.2 hp).1 p.1).symm
  have hr : ((s, 1 / 2) : ℝ × ℝ) ∈ V₀ :=
    ⟨by constructor <;> linarith [Real.pi_pos], by constructor <;> linarith⟩
  have hp : φ v = ξ (s, 1 / 2) := Prod.ext hs.symm hvt
  -- the two charts differ positively
  have hev : ∀ᶠ w in 𝓝 v, φ w ∈ (S.stack T).carrier :=
    Filter.mem_of_superset (hφ.isOpen.mem_nhds hv) hφ.mapsTo
  have hdiff := hφ.differentiableAt hv
  obtain ⟨⟨a, c⟩, h1⟩ := hξ.fderiv_mem_range_of_eventually_mem hdiff hev hr hp (1, 0)
  obtain ⟨⟨b, d⟩, h2⟩ := hξ.fderiv_mem_range_of_eventually_mem hdiff hev hr hp (0, 1)
  replace h1 : fderiv ℝ φ v (1, 0) = a • (deriv (L i) s, (0 : ℝ)) + c • ((0 : E3), (1 : ℝ)) := by
    rw [← h1, ← L.fderiv_cylinderMap_fst i (s, 1 / 2), ← L.fderiv_cylinderMap_snd i (s, 1 / 2)]
    exact continuousLinearMap_apply_prodMk _ _ _
  replace h2 : fderiv ℝ φ v (0, 1) = b • (deriv (L i) s, (0 : ℝ)) + d • ((0 : E3), (1 : ℝ)) := by
    rw [← h2, ← L.fderiv_cylinderMap_fst i (s, 1 / 2), ← L.fderiv_cylinderMap_snd i (s, 1 / 2)]
    exact continuousLinearMap_apply_prodMk _ _ _
  have hdet : 0 < a * d - b * c := by
    have hw := hφ.wedge_pos hv
    have hw₀ := hξ.wedge_pos hr
    rw [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd, ← hp] at hw₀
    rw [h1, h2] at hw
    simp only [wedge, map_add, map_smul, smul_eq_mul] at hw hw₀
    nlinarith
  -- the differential of the coordinates at the middle
  set p₀ := τ (L i s)
  have hnhds : (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1 ∈ 𝓝 (p₀, (1 / 2 : ℝ)) :=
    prod_mem_nhds univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
  have hGd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) G (p₀, 1 / 2) :=
    (hGs.contMDiffAt hnhds).mdifferentiableAt (by simp)
  set P : E3 × ℝ → Z.space := fun w => G (τ w.1, w.2)
  set L₁ : E3 × ℝ →L[ℝ] E4 := mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡∂ 4) P (L i s, 1 / 2)
  have hτd := ((hτ.1 (L i s)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hPd : HasMFDerivAt 𝓘(ℝ, E3 × ℝ) (𝓡∂ 4) P (L i s, 1 / 2) L₁ :=
    (hGd.comp (L i s, (1 / 2 : ℝ)) (((hτ.1.comp contDiff_fst.contMDiff).prodMk
      contDiff_snd.contMDiff _).mdifferentiableAt (by simp))).hasMFDerivAt
  have hdF : ∀ u, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v u : E4) = L₁ (fderiv ℝ φ v u) := fun u => by
    have hP' : HasMFDerivAt 𝓘(ℝ, E3 × ℝ) (𝓡∂ 4) P (φ v) L₁ := hp ▸ hPd
    exact DFunLike.congr_fun (hP'.comp v hdiff.hasFDerivAt.hasMFDerivAt).mfderiv u
  obtain ⟨εb, hεb, hεb1, -, -, -, -, -, -, hg8⟩ := exists_bottom_collar hΘ'
  obtain ⟨hs', -⟩ := hΘ'
  set n : E4 := mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ' (univ ×ˢ Ico 0 εb) (p₀, 0)
    (0, (1 : ℝ)) with hn
  set w₁ : E4 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun u => g.embedding (Y.link i u)) s (1 : ℝ) with hw₁
  have hbase : ((⟨g.embedding (Y.link i s), n⟩, ⟨g.embedding (Y.link i s), w₁⟩) :
      TangentBundle (𝓡∂ 4) Z.space × TangentBundle (𝓡∂ 4) Z.space) ∈ h.surface.frames := by
    have := hg8 p₀ i s (hbot i s)
    rw [one_smul] at this
    exact hsub this
  have hcur : ∀ u, P (L i u, 1 / 2) = g.embedding (Y.link i u) := fun u => by
    rw [← hbot i u]
    exact (hGup _ _ ⟨le_rfl, by norm_num⟩).trans (by norm_num)
  have hvel : L₁ (deriv (L i) s, 0) = w₁ := by
    have hγ : HasFDerivAt (fun u : ℝ => (L i u, (1 / 2 : ℝ))) _ s :=
      (((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt.prodMk
        (hasDerivAt_const s (1 / 2 : ℝ))).hasFDerivAt
    have h := DFunLike.congr_fun (hPd.comp s hγ.hasMFDerivAt).mfderiv (1 : ℝ)
    rw [show P ∘ (fun u : ℝ => (L i u, (1 / 2 : ℝ))) = fun u => g.embedding (Y.link i u) from
      funext hcur] at h
    refine Eq.trans ?_ h.symm
    exact congrArg L₁ (one_smul ℝ _).symm
  have hup : L₁ (0, 1) = (2 : ℝ) • n := by
    have e1 : L₁ (0, 1) =
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) G (p₀, 1 / 2) (0, (1 : ℝ)) : E4) := by
      have h := DFunLike.congr_fun (hGd.hasMFDerivAt.comp (L i s, (1 / 2 : ℝ))
        ((hτd.comp (L i s, (1 / 2 : ℝ))
          (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := ℝ)).hasMFDerivAt).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (E := E3) (F := ℝ)).hasMFDerivAt)).mfderiv ((0 : E3), (1 : ℝ))
      exact h.trans (congrArg (fun z => mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) G (p₀, 1 / 2)
        (z, (1 : ℝ))) (show mfderiv 𝓘(ℝ, E3) (𝓡 3) τ (L i s) (0 : E3) = 0 from map_zero _))
    have hm : MapsTo (fun t => 2 * t + -1) (Icc (1 / 2 : ℝ) 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
        ((univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (1 / 2 : ℝ) 1) (p₀, 1 / 2) :=
      (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Icc (by norm_num) _ ⟨le_rfl, by norm_num⟩))
    have e2 := mfderivWithin_rescale hs' hm (uniqueDiffOn_Icc (by norm_num))
      (q := (p₀, (1 / 2 : ℝ))) ⟨le_rfl, by norm_num⟩ 0 1
    rw [← mfderivWithin_congr (fun r hr' => hGup r.1 r.2 hr'.2)
        (hGup _ _ ⟨le_rfl, by norm_num⟩),
      mfderivWithin_subset (t := univ ×ˢ Icc 0 1)
        (prod_mono subset_rfl (Icc_subset_Icc (by norm_num) le_rfl)) hu
        hGd.mdifferentiableWithinAt,
      mfderivWithin_of_mem_nhds hnhds,
      show (2 : ℝ) * (1 / 2) + -1 = 0 by norm_num, mul_one] at e2
    have hsub' : (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 εb ⊆ univ ×ˢ Icc 0 1 :=
      prod_mono subset_rfl fun t ht => ⟨ht.1, ht.2.le.trans hεb1⟩
    refine e1.trans (e2.trans ?_)
    rw [hn, mfderivWithin_subset hsub' ((uniqueMDiffWithinAt_univ _).prod
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Ico 0 εb _ ⟨le_rfl, hεb⟩)))
      ((hs' _ (hsub' ⟨mem_univ _, le_rfl, hεb⟩)).mdifferentiableWithinAt (by simp))]
    refine (congrArg _ ?_).trans (map_smul _ (2 : ℝ) _)
    exact Prod.ext (smul_zero (2 : ℝ)).symm (mul_one (2 : ℝ)).symm
  have hdF1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((1, 0) : ℝ × ℝ) : E4) =
      (2 * c) • n + a • w₁ := by
    refine (hdF _).trans ?_
    rw [h1, map_add, map_smul, map_smul, hvel, hup, smul_smul, mul_comm c, add_comm]
  have hdF0 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((0, 1) : ℝ × ℝ) : E4) =
      (2 * d) • n + b • w₁ := by
    refine (hdF _).trans ?_
    rw [h2, map_add, map_smul, map_smul, hvel, hup, smul_smul, mul_comm d, add_comm]
  have hy : F v = g.embedding (Y.link i s) := by
    show P (φ v) = _
    rw [hp]
    exact hcur s
  refine mem_of_eq_of_mem ?_
    (mem_frames_of_det_pos h.surface hbase (a := 2 * d) (b := 2 * c) (c := b) (d := a)
      (by nlinarith))
  exact Prod.ext (Bundle.TotalSpace.ext hy (heq_of_eq hdF0))
    (Bundle.TotalSpace.ext hy (heq_of_eq hdF1))

/-- **The stack reads the composite** in glued coordinates. -/
theorem isCobordismInCoordinates_stack {φ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (hS : f.IsCobordismInCoordinates Θ τ S) (hT : g.IsCobordismInCoordinates Θ' τ T)
    (hmatch : ∀ p, g.embedding (Θ (p, 1)) = Θ' (p, 0))
    (hemb : ∀ x, h.embedding x = g.embedding (f.embedding x))
    (hcar : h.surface.carrier =
      g.surface.carrier ∪ (fun y => g.embedding (φ y)) '' f.surface.carrier)
    (hfr : h.surface.frames = g.surface.frames ∪
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y)) '' f.surface.frames)
    (hbd : ∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y)
    (hfix : ∀ x, φ (f.embedding x) = f.embedding x)
    (hG : h.IsAnnulusChart (gluedCoordinates (fun q => g.embedding (φ (Θ q))) Θ'))
    {q : sphere (0 : E4) 1} (hq : IsSphereChart q τ)
    (hqf : ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier)
    (hqg : ∀ t ∈ Icc (0 : ℝ) 1, Θ' (q, t) ∉ g.surface.carrier) :
    h.IsCobordismInCoordinates (gluedCoordinates (fun q => g.embedding (φ (Θ q))) Θ') τ
      (S.stack T) := by
  set Φ := gluedCoordinates (fun q => g.embedding (φ (Θ q))) Θ' with hΦ
  have hagree : ∀ p, g.embedding (φ (Θ (p, 1))) = Θ' (p, 0) := fun p => by
    rw [hbd _ (hS.1.2.2.2.2.1.2.2.1 ▸ mem_range_self p), hmatch]
  have hlo : ∀ {p : sphere (0 : E4) 1} {t : ℝ}, t ≤ 1 / 2 →
      Φ (p, t) = g.embedding (φ (Θ (p, 2 * t + 0))) := fun ht => by
    rw [add_zero]; exact gluedCoordinates_lower _ _ ht
  have hup : ∀ {p : sphere (0 : E4) 1} {t : ℝ}, 1 / 2 ≤ t →
      Φ (p, t) = Θ' (p, 2 * t + -1) := fun ht => by
    rw [← sub_eq_add_neg]; exact gluedCoordinates_upper hagree ht
  have hout : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      Θ' (p, t) ∈ (g.embedding '' (𝓡∂ 4).interior Y.space)ᶜ := fun p t ht =>
    hT.1.2.2.2.1.le (mem_image_of_mem Θ' ⟨mem_univ _, ht⟩)
  have hlow : ∀ {p : sphere (0 : E4) 1} {t : ℝ}, t ≤ 1 / 2 →
      (Φ (p, t) ∈ h.surface.carrier ↔ Θ (p, 2 * t + 0) ∈ f.surface.carrier) := fun ht => by
    rw [hlo ht, mem_composite_lower hbd hcar]
  have hhigh : ∀ {p : sphere (0 : E4) 1} {t : ℝ}, 1 / 2 ≤ t → t ≤ 1 →
      (Φ (p, t) ∈ h.surface.carrier ↔ Θ' (p, 2 * t + -1) ∈ g.surface.carrier) := fun ht ht' => by
    rw [hup ht, mem_composite_upper hbd hcar (hout _ _ ⟨by linarith, by linarith⟩)]
  refine ⟨hG, ⟨q, hq, fun t ht => ?_⟩, fun i s => ?_, fun i s => ?_, fun x t ht => ?_,
    fun V χ hχ v hv hvt => ?_⟩
  · rcases le_total t (1 / 2) with h1 | h1
    · rw [hlow h1]; exact hqf _ ⟨by linarith [ht.1], by linarith⟩
    · rw [hhigh h1 ht.2]; exact hqg _ ⟨by linarith, by linarith [ht.2]⟩
  · rw [hlo (by norm_num), show (2 : ℝ) * 0 + 0 = 0 by norm_num, hS.2.2.1 i s, hfix, hemb]
  · rw [hup (by norm_num), show (2 : ℝ) * 1 + -1 = 1 by norm_num, hT.2.2.2.1 i s]
  · rcases le_total t (1 / 2) with h1 | h1
    · rw [hlow h1, (LinkCobordism.stack_isPieceOn_left S T t h1 x).1]
      exact hS.2.2.2.2.1 x _ ⟨by linarith [ht.1], by linarith⟩
    · rw [hhigh h1 ht.2, (LinkCobordism.stack_isPieceOn_right S T t h1 x).1]
      exact hT.2.2.2.2.1 x _ ⟨by linarith, by linarith [ht.2]⟩
  · rcases lt_trichotomy (χ v).2 (1 / 2) with h1 | h1 | h1
    · rw [hfr]
      exact Or.inr (mem_frames_of_piece hS
        ((LinkCobordism.stack_isPieceOn_left S T).mono
          fun t (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) => ht.2.le)
        isOpen_Ioo two_pos (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (g.contMDiff_embedding'.comp φ.contMDiff) (fun p t ht => hlo ht.2.le) hχ hv
        ⟨hvt.1, h1⟩)
    · exact mem_frames_of_middle hT (by rw [hfr]; exact subset_union_left) hG.1
        (fun p t ht => hup ht.1) hχ hv h1
    · have := mem_frames_of_piece hT
        ((LinkCobordism.stack_isPieceOn_right S T).mono
          fun t (ht : t ∈ Ioo (1 / 2 : ℝ) 1) => ht.1.le)
        isOpen_Ioo two_pos (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (j := id) contMDiff_id (G := Φ) (fun p t ht => hup ht.1.le) hχ hv ⟨h1, hvt.2⟩
      rw [hfr]
      refine Or.inl ?_
      simpa [tangentMap_id] using this

end FloerLinks.Ball

end
