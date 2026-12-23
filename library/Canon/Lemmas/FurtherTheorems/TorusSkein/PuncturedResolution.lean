/-
The resolution of the crossing of two circles on the once-punctured torus.
-/
import Canon.Lemmas.FurtherTheorems.TorusSkein.Lines
import Canon.Lemmas.FurtherTheorems.TorusSkein.Puncture
import Canon.Lemmas.FurtherTheorems.TorusSkein.SlopeLink
import Canon.Lemmas.Skein.CoreComplement.TripleOpens
import Canon.Lemmas.Skein.LinkingSign
import Canon.Lemmas.Skein.PunctureIsotopy

/-!
# The crossing of two circles on the once-punctured torus

On the torus without the neutral element, the horizontal and the vertical circle through another
point cross once.  The first of them above the second is, up to isotopy, the first link of a skein
triple whose smoothings are the two diagonal circles through this point.  The links and isotopies
are those of the torus, placed so that they avoid the line over the neutral element.

## Main result

* `FurtherTheorems.TorusSkein.exists_isSkeinTriple_crossPoint`: the skein triple.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.TorusSkein

section Grid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The skein triple of the square grid, with its ball: the image of the cube of the points whose
coordinates are at most `3 l`. -/
theorem isSkeinTripleAt_crossBands {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 6) {Lp L0 Li : FramedLink I M}
    (hLp : (Lp : Set M) =
      π '' bandSet ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1])
    (hL0 : (L0 : Set M) = π '' bandSet ![stairBand 1 l 1 (l / 2) 0 0])
    (hLi : (Li : Set M) = π '' bandSet ![stairBand (-1) l 1 (l / 2) 0 0]) :
    KCF.IsSkeinTripleAt o (fun p => π (!₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • p))
      (fun i p => π (![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1] i p)) 0 1
      0 l 1 0 l 1 Lp L0 Li := by
  have hΓ : ∀ γ ∈ gridLattice, ∃ m n : ℤ, γ = !₂[(m : ℝ), (n : ℝ), 0] :=
    fun γ hγ => exists_eq_vec_of_mem_gridLattice hγ
  have hΓ' : ∀ γ ∈ gridLattice, γ ≠ 0 → ∃ k, 6 * l < |γ k| := by
    intro γ hγ hne
    obtain ⟨m, n, rfl⟩ := hΓ γ hγ
    by_cases hm : m = 0
    · have hn : n ≠ 0 := by
        rintro rfl
        apply hne
        rw [hm]
        ext k
        fin_cases k <;> simp
      refine ⟨1, ?_⟩
      have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h' : (!₂[(m : ℝ), (n : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) 1 = n := by simp
      rw [h']
      linarith
    · refine ⟨0, ?_⟩
      have h : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have h' : (!₂[(m : ℝ), (n : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) 0 = m := by simp
      rw [h']
      linarith
  have hl4 : (0 : ℝ) < l / 4 := by linarith
  have hw : |l / 4| < 1 / 2 := by
    rw [abs_of_pos hl4]
    linarith
  have hbp : IsBandFamilyMod gridLattice
      ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1] := by
    refine isBandFamilyMod_crossBands hl (by linarith) hw hw (Or.inl hl4.ne') (Or.inl hl4.ne')
      zero_le_one zero_le_one (by simp) (Or.inr (Or.inl ⟨one_pos, ?_⟩))
    rw [abs_of_pos hl4]
    linarith
  have hsatp : saturation gridLattice
      (bandSet ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1]) =
        gridSet l (fun _ => Tile.cross) := by
    rw [saturation_crossBands hl (by linarith)]
    ext p
    exact (mem_gridSet_iff_of_cross hl rfl).symm
  have hsat0 : saturation gridLattice (bandSet ![stairBand 1 l 1 (l / 2) 0 0]) =
      gridSet l (fun _ => Tile.zero) := by
    rw [saturation_stairBand (Or.inl rfl) hl hl'.le]
    ext p
    rw [mem_gridSet_iff_of_zero hl rfl, mem_ofPred_eq, one_mul, add_comm (p 1 - round (p 1))]
  have hsati : saturation gridLattice (bandSet ![stairBand (-1) l 1 (l / 2) 0 0]) =
      gridSet l (fun _ => Tile.infty) := by
    rw [saturation_stairBand (Or.inr rfl) hl hl'.le]
    ext p
    have h3 : p 1 - round (p 1) - -1 * (p 0 - round (p 0)) =
        p 0 - round (p 0) + (p 1 - round (p 1)) := by ring
    have h4 : p 1 - round (p 1) + -1 * (p 0 - round (p 0)) =
        p 1 - round (p 1) - (p 0 - round (p 0)) := by ring
    rw [mem_gridSet_iff_of_infty hl rfl, mem_ofPred_eq, h3, h4]
  set c : EuclideanSpace ℝ (Fin 3) := !₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] with hc
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => π (c + l • p)) '' S = π '' ((fun p => c + l • p) '' S) :=
    fun S => (image_image π (fun p => c + l • p) S).symm
  refine ⟨hπ.isOrientedBall ho c hl hΓ', hπ.isBandFamily hbp, hLp.trans (bandSet_comp π _).symm,
    hl.ne', by simp, fun t ht s hs => ?_, hl.ne', by simp, fun t ht s hs => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine congrArg π ?_
    show overBand l (l / 4) 0 0 1 (0 + l * t, 1 * s) = c + l • overStrip (t, s)
    rw [overBand_eq_overStrip hl hl' ht s]
  · refine congrArg π ?_
    show underBand l (l / 4) 0 0 1 (0 + l * t, 1 * s) = c + l • underStrip (t, s)
    rw [underBand_eq_underStrip hl hl' ht s]
  · rw [himg, himg, hLp, hπ.image_inter_image, hsatp, hc, gridSet_inter_image_standardBall hl hl']
    rfl
  · rw [himg, himg, hL0, hπ.image_inter_image, hsat0, hc, gridSet_inter_image_standardBall hl hl']
    rfl
  · rw [himg, himg, hLi, hπ.image_inter_image, hsati, hc, gridSet_inter_image_standardBall hl hl']
    rfl
  · rw [himg, hLp, hL0]
    refine hπ.image_diff_image_eq ?_
    rw [hsatp, hsat0]
    exact gridSet_diff_saturation_eq hl 0 0 fun a b h => absurd (vec_mem_gridLattice _ _) h
  · rw [himg, hLp, hLi]
    refine hπ.image_diff_image_eq ?_
    rw [hsatp, hsati]
    exact gridSet_diff_saturation_eq hl 0 0 fun a b h => absurd (vec_mem_gridLattice _ _) h

omit [IsManifold I ∞ M] in
/-- A smooth family of bands of `ℝ³` whose images lie in an open subset gives an isotopy in this
subset. -/
theorem bandIsotopic_opens_of_latticeCover {π : EuclideanSpace ℝ (Fin 3) → M}
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} (hπ : IsLatticeCover I π Γ) {n : ℕ}
    {F : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamilyMod Γ (F u)) {U : TopologicalSpace.Opens M}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → π (F u i (s, t)) ∈ U) {K K' : FramedLink I U}
    (hK : Subtype.val '' (K : Set U) = π '' bandSet (F 0))
    (hK' : Subtype.val '' (K' : Set U) = π '' bandSet (F 1)) : K.BandIsotopic K' :=
  FramedLink.bandIsotopic_opens_of_forall_mem (F := fun u i p => π (F u i p))
    (fun i => hπ.1.comp (hF i).contMDiff) (fun u hu => hπ.isBandFamily (hband u hu)) h
    (hK.trans (bandSet_comp _ _).symm) (hK'.trans (bandSet_comp _ _).symm)

end Grid

/-! ### The covering of the thickened torus with the crossing off the puncture -/

/-- The covering of the thickened torus by `ℝ³` which sends the integer points of the horizontal
plane to the point `(-1, -i)` of the torus at the height `0`. -/
def offCover (q : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  frameCover (1, 0) (0, 1) (q - !₂[1 / 2, 1 / 4, 0])

/-- The map is a covering with the deck group `ℤ² × 0`. -/
theorem isLatticeCover_offCover :
    IsLatticeCover (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) offCover gridLattice := by
  have hπ : IsLatticeCover (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (frameCover (1, 0) (0, 1))
      gridLattice := by
    simpa using isLatticeCover_frameCover_int (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num)
  have hc : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q - !₂[1 / 2, 1 / 4, 0] :=
    contDiff_id.sub contDiff_const
  refine ⟨hπ.1.comp hc.contMDiff, fun x => ?_, fun x => hπ.2.2.1 _, fun x y => ?_⟩
  · have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) offCover x =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          (frameCover (1, 0) (0, 1)) (x - !₂[1 / 2, 1 / 4, 0])).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun q => q - !₂[1 / 2, 1 / 4, 0]) x) :=
      mfderiv_comp x (hπ.1.mdifferentiableAt (by simp)) (hc.contMDiff.mdifferentiableAt (by simp))
    rw [h1, mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id]
    exact (hπ.2.1 _).comp fun _ _ h => h
  · rw [offCover, offCover, hπ.2.2.2, sub_sub_sub_cancel_right]

/-- The covering preserves the orientations. -/
theorem preserves_offCover : (Manifold.Orientation.euclidean 3).Preserves
    (thickenedOrientation Surface.torusOrientation) offCover := by
  have hπ : IsLatticeCover (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (frameCover (1, 0) (0, 1))
      gridLattice := by
    simpa using isLatticeCover_frameCover_int (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num)
  have hp : (Manifold.Orientation.euclidean 3).Preserves
      (thickenedOrientation Surface.torusOrientation) (frameCover (1, 0) (0, 1)) :=
    preserves_frameCover (by norm_num)
  have hc : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q - !₂[1 / 2, 1 / 4, 0] :=
    contDiff_id.sub contDiff_const
  intro x
  have hdet :
      0 < (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => q - !₂[1 / 2, 1 / 4, 0]) x).det := by
    rw [fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.det]
    simp
  exact Manifold.Orientation.PreservesAt.comp
    (f := fun q : EuclideanSpace ℝ (Fin 3) => q - !₂[1 / 2, 1 / 4, 0])
    (g := frameCover (1, 0) (0, 1)) (x := x) (hp _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet)
    (hπ.1.mdifferentiableAt (by simp)) (hc.contMDiff.mdifferentiableAt (by simp))

/-- The covering sends the translates of the point `(1/2, 1/4)` over the neutral element of the
torus. -/
theorem exists_int_of_offCover_fst_eq_one {q : EuclideanSpace ℝ (Fin 3)}
    (h : (offCover q).1 = 1) : ∃ m n : ℤ, q 0 = 1 / 2 + m ∧ q 1 = 1 / 4 + n := by
  rw [offCover, frameCover_apply] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst h)
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (congrArg Prod.snd h)
  have hπ := Real.two_pi_pos.ne'
  refine ⟨m, n, ?_, ?_⟩
  · have h1 := mul_left_cancel₀ hπ (hm.trans (mul_comm _ _))
    simp at h1
    linarith
  · have h1 := mul_left_cancel₀ hπ (hn.trans (mul_comm _ _))
    simp at h1
    linarith

/-- Narrow bands along the first axis avoid the line over the neutral element. -/
theorem offCover_overBand_ne {l w r m z s t : ℝ} (hw : |t * w| < 1 / 4) :
    (offCover (overBand l w r m z (s, t))).1 ≠ 1 := by
  intro h
  obtain ⟨-, n, -, h1⟩ := exists_int_of_offCover_fst_eq_one h
  have h2 : t * w = 1 / 4 + n := by simpa [overBand] using h1
  rw [abs_lt] at hw
  have h3 : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
  have h4 : n < 0 := by exact_mod_cast (by linarith : (n : ℝ) < 0)
  omega

/-- Narrow bands along the second axis avoid the line over the neutral element. -/
theorem offCover_underBand_ne {l w r m z s t : ℝ} (hw : |t * w| < 1 / 4) :
    (offCover (underBand l w r m z (s, t))).1 ≠ 1 := by
  intro h
  obtain ⟨n, -, h1, -⟩ := exists_int_of_offCover_fst_eq_one h
  have h2 : t * w = 1 / 2 + n := by simpa [underBand] using h1
  rw [abs_lt] at hw
  have h3 : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
  have h4 : n < 0 := by exact_mod_cast (by linarith : (n : ℝ) < 0)
  omega

/-- Narrow staircase bands avoid the line over the neutral element. -/
theorem offCover_stairBand_ne {ε κ w r m s t : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hκ : κ ∈ Icc (0 : ℝ) 1) (hw : |t * w| ≤ 1 / 16) :
    (offCover (stairBand ε (1 / 8) κ w r m (s, t))).1 ≠ 1 := by
  intro h
  obtain ⟨a, b, h0, h1⟩ := exists_int_of_offCover_fst_eq_one h
  have h0' : ε * ((2 * s - (κ * triWave (1 / 8) (2 * s) + t * w)) / 2) = 1 / 2 + a := by
    simpa [stairBand] using h0
  have h1' : (2 * s + (κ * triWave (1 / 8) (2 * s) + t * w)) / 2 = 1 / 4 + b := by
    simpa [stairBand] using h1
  rw [abs_le] at hw
  -- the values of the staircase at the two places where it could meet the line
  have hT {x : ℝ} (hx : 3 / 16 ≤ |x|) (hx' : |x| ≤ 13 / 16) (k : ℤ) (h : 2 * s = x + 2 * k) :
      triWave (1 / 8) (2 * s) = |x| := by
    rw [h, triWave_near_even (by norm_num) (by norm_num) k
      (by rw [add_sub_cancel_right]; linarith), add_sub_cancel_right,
      corner_eq_abs (by norm_num) (by linarith)]
  have hT1 (k : ℤ) (h : 2 * s = 3 / 4 + 2 * k) : triWave (1 / 8) (2 * s) = 3 / 4 := by
    have h1 : |(3 / 4 : ℝ)| = 3 / 4 := abs_of_pos (by norm_num)
    rw [hT (by rw [h1]; norm_num) (by rw [h1]; norm_num) k h, h1]
  have hT2 (k : ℤ) (h : 2 * s = -(1 / 4) + 2 * k) : triWave (1 / 8) (2 * s) = 1 / 4 := by
    have h1 : |-(1 / 4 : ℝ)| = 1 / 4 := by rw [abs_neg, abs_of_pos (by norm_num)]
    rw [hT (by rw [h1]; norm_num) (by rw [h1]; norm_num) k h, h1]
  obtain ⟨hκ0, hκ1⟩ := hκ
  rcases hε with rfl | rfl
  · have e1 : 2 * s = 3 / 4 + ((a + b : ℤ) : ℝ) := by push_cast; linarith
    have e2 : κ * triWave (1 / 8) (2 * s) + t * w = -1 / 4 + ((b - a : ℤ) : ℝ) := by
      push_cast; linarith
    rcases Int.even_or_odd' (a + b) with ⟨k, hk | hk⟩
    · rw [hT1 k (by rw [e1, hk]; push_cast; ring)] at e2
      have h3 : 0 < b - a := by exact_mod_cast (by linarith : (0 : ℝ) < ((b - a : ℤ) : ℝ))
      have h4 : b - a < 2 := by exact_mod_cast (by linarith : ((b - a : ℤ) : ℝ) < 2)
      omega
    · rw [hT2 (k + 1) (by rw [e1, hk]; push_cast; ring)] at e2
      have h3 : 0 < b - a := by exact_mod_cast (by linarith : (0 : ℝ) < ((b - a : ℤ) : ℝ))
      have h4 : b - a < 1 := by exact_mod_cast (by linarith : ((b - a : ℤ) : ℝ) < 1)
      omega
  · have e1 : 2 * s = -(1 / 4) + ((b - a : ℤ) : ℝ) := by push_cast; linarith
    have e2 : κ * triWave (1 / 8) (2 * s) + t * w = 3 / 4 + ((a + b : ℤ) : ℝ) := by
      push_cast; linarith
    rcases Int.even_or_odd' (b - a) with ⟨k, hk | hk⟩
    · rw [hT2 k (by rw [e1, hk]; push_cast; ring)] at e2
      have h3 : -1 < a + b := by exact_mod_cast (by linarith : (-1 : ℝ) < ((a + b : ℤ) : ℝ))
      have h4 : a + b < 0 := by exact_mod_cast (by linarith : ((a + b : ℤ) : ℝ) < 0)
      omega
    · rw [hT1 k (by rw [e1, hk]; push_cast; ring)] at e2
      have h3 : -1 < a + b := by exact_mod_cast (by linarith : (-1 : ℝ) < ((a + b : ℤ) : ℝ))
      have h4 : a + b < 1 := by exact_mod_cast (by linarith : ((a + b : ℤ) : ℝ) < 1)
      omega

/-! ### The thickened torus without a line -/

/-- The thickened torus without the line over the neutral element of the torus. -/
def offLine : TopologicalSpace.Opens ((Circle × Circle) × ℝ) :=
  ⟨{x | x.1 ≠ 1}, isOpen_ne.preimage continuous_fst⟩

/-- The thickened torus without a line is the thickened once-punctured torus. -/
def offLineMap (x : offLine) : Surface.puncturedTorus × ℝ :=
  (⟨x.1.1, x.2⟩, x.1.2)

/-- The map to the thickened once-punctured torus is smooth. -/
theorem contMDiff_offLineMap : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ offLineMap := by
  refine ContMDiff.prodMk ?_ (contMDiff_snd.comp contMDiff_subtype_val)
  exact (ContMDiff.subtypeVal_comp_iff Surface.puncturedTorus _).1
    (contMDiff_fst.comp contMDiff_subtype_val)

/-- The map to the thickened once-punctured torus is injective. -/
theorem injective_offLineMap : Function.Injective offLineMap := by
  intro x y h
  have h1 : x.1.1 = y.1.1 := congrArg (fun z => (z.1 : Circle × Circle)) h
  have h2 : x.1.2 = y.1.2 := congrArg (fun z : Surface.puncturedTorus × ℝ => z.2) h
  exact Subtype.ext (Prod.ext h1 h2)

/-- The map to the thickened once-punctured torus preserves the orientations. -/
theorem preserves_offLineMap :
    ((thickenedOrientation Surface.torusOrientation).restrictOpens offLine).Preserves
      (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus))
      offLineMap := by
  intro x
  have hv : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (Subtype.val : Surface.puncturedTorus → Circle × Circle) := contMDiff_subtype_val
  exact Manifold.Orientation.PreservesAt.of_comp_left (preserves_prodMap_val (offLineMap x))
    ((thickenedOrientation Surface.torusOrientation).restrictOpens_preserves offLine x)
    ((hv.prodMap contMDiff_id).mdifferentiable (by simp) _)
    (contMDiff_offLineMap.mdifferentiable (by simp) _)

/-- Framed links of the thickened punctured torus are framed links of the thickened torus off a
line. -/
theorem exists_map_offLineMap_eq
    (S : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)) :
    ∃ K : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) offLine,
      Subtype.val '' (K : Set offLine) =
        Prod.map Subtype.val id '' (S : Set (Surface.puncturedTorus × ℝ)) ∧
      K.map offLineMap = S := by
  have hv : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      (Subtype.val : Surface.puncturedTorus → Circle × Circle) := contMDiff_subtype_val
  have h1 := FramedLink.coe_map (hv.prodMap contMDiff_id)
    (Subtype.val_injective.prodMap Function.injective_id) preserves_prodMap_val S
  obtain ⟨K, hK⟩ := FramedLink.exists_opens (U := offLine) (S.map (Prod.map Subtype.val id)) (by
    rw [h1]
    rintro _ ⟨x, -, rfl⟩
    exact x.1.2)
  refine ⟨K, hK.trans h1, SetLike.coe_injective ?_⟩
  rw [FramedLink.coe_map contMDiff_offLineMap injective_offLineMap preserves_offLineMap]
  refine Set.image_injective.2
    (Subtype.val_injective.prodMap (Function.injective_id (α := ℝ))) ?_
  rw [← hK.trans h1, image_image]
  rfl

/-- The crossing of the images of the two axes on the once-punctured torus: up to isotopy, the
vertical bands over them are the first link of a skein triple whose smoothings are the vertical
bands over the images of the two diagonals. -/
theorem exists_isSkeinTriple_puncturedTorus
    {S S₀ Si : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hda : d < a)
    (hS : Prod.map Subtype.val id '' (S : Set (Surface.puncturedTorus × ℝ)) =
      offCover '' ({q | q 1 = 0 ∧ q 2 ∈ Icc a b} ∪ {q | q 0 = 0 ∧ q 2 ∈ Icc c d}))
    (hS₀ : Prod.map Subtype.val id '' (S₀ : Set (Surface.puncturedTorus × ℝ)) =
      offCover '' {q | q 0 = 1 * q 1 ∧ q 2 ∈ Icc (-1) 1})
    (hSi : Prod.map Subtype.val id '' (Si : Set (Surface.puncturedTorus × ℝ)) =
      offCover '' {q | q 0 = -1 * q 1 ∧ q 2 ∈ Icc (-1) 1}) :
    ∃ L L₀ Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ),
      IsSkeinTriple (thickenedOrientation
        (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)) L L₀ Li ∧
      L.IsotopicB S ∧ L₀.IsotopicB S₀ ∧ Li.IsotopicB Si := by
  have hπ := isLatticeCover_offCover
  have hl4 : (0 : ℝ) < 1 / 8 / 4 := by norm_num
  have hw : |(1 / 8 : ℝ) / 4| < 1 / 2 := by
    rw [abs_of_pos hl4]
    norm_num
  have hbp : IsBandFamilyMod gridLattice
      ![overBand (1 / 8) (1 / 8 / 4) 0 0 1, underBand (1 / 8) (1 / 8 / 4) 0 0 1] := by
    refine isBandFamilyMod_crossBands (by norm_num) (by norm_num) hw hw (Or.inl hl4.ne')
      (Or.inl hl4.ne') zero_le_one zero_le_one (by simp) (Or.inr (Or.inl ⟨one_pos, ?_⟩))
    rw [abs_of_pos hl4]
    norm_num
  have hb0 : IsBandFamilyMod gridLattice ![stairBand 1 (1 / 8) 1 (1 / 8 / 2) 0 0] :=
    isBandFamilyMod_stairBand (Or.inl rfl) (by norm_num) (by norm_num) (by simp)
      (by rw [abs_of_pos (by norm_num)]) (Or.inl (by norm_num))
  have hbi : IsBandFamilyMod gridLattice ![stairBand (-1) (1 / 8) 1 (1 / 8 / 2) 0 0] :=
    isBandFamilyMod_stairBand (Or.inr rfl) (by norm_num) (by norm_num) (by simp)
      (by rw [abs_of_pos (by norm_num)]) (Or.inl (by norm_num))
  have hsmall {u t x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1) (hx : 0 ≤ x) :
      |t * (u * x)| ≤ x := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hu.1 hx)]
    calc |t| * (u * x) ≤ 1 * (1 * x) := by
          gcongr
          · exact mul_nonneg hu.1 hx
          · exact hu.2
      _ = x := by ring
  have hT := isSkeinTripleAt_crossBands hπ preserves_offCover (l := 1 / 8) (by norm_num)
    (by norm_num) (Lp := hπ.link hbp) (L0 := hπ.link hb0) (Li := hπ.link hbi) rfl rfl rfl
  have hball : (fun p => offCover (!₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + (1 / 8 : ℝ) • p)) ''
      standardBall ⊆ offLine := by
    rintro _ ⟨p, hp, rfl⟩ h
    obtain ⟨m, -, h0, -⟩ := exists_int_of_offCover_fst_eq_one h
    have h1 := abs_le.1 (hp 0)
    have h2 : p 0 / 8 = 1 / 2 + m := by
      simpa [div_eq_inv_mul] using h0
    have h3 : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h4 : m < 0 := by exact_mod_cast (by linarith : (m : ℝ) < 0)
    omega
  have hp : ((hπ.link hbp : FramedLink _ _) : Set ((Circle × Circle) × ℝ)) ⊆ offLine := by
    rintro _ ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    have h := (hsmall (u := 1) ⟨zero_le_one, le_rfl⟩ ht hl4.le).trans_lt
      (by norm_num : (1 / 8 / 4 : ℝ) < 1 / 4)
    rw [one_mul] at h
    fin_cases i
    · exact offCover_overBand_ne h
    · exact offCover_underBand_ne h
  have hstair {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s t : ℝ} (ht : |t| ≤ 1) :
      offCover (stairBand ε (1 / 8) 1 (1 / 8 / 2) 0 0 (s, t)) ∈ offLine := by
    refine offCover_stairBand_ne hε ⟨zero_le_one, le_rfl⟩ ?_
    have h := hsmall (u := 1) (x := 1 / 8 / 2) ⟨zero_le_one, le_rfl⟩ ht (by norm_num)
    rw [one_mul] at h
    exact h.trans (by norm_num)
  have h0 : ((hπ.link hb0 : FramedLink _ _) : Set ((Circle × Circle) × ℝ)) ⊆ offLine := by
    rintro _ ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    rw [Subsingleton.elim i 0]
    exact hstair (Or.inl rfl) ht
  have hi : ((hπ.link hbi : FramedLink _ _) : Set ((Circle × Circle) × ℝ)) ⊆ offLine := by
    rintro _ ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    rw [Subsingleton.elim i 0]
    exact hstair (Or.inr rfl) ht
  obtain ⟨Kp, K0, Ki, hK, hKp, hK0, hKi⟩ :=
    CoreComplement.exists_isSkeinTriple_opens hT hball hp h0 hi
  obtain ⟨T, hT1, hT2⟩ := exists_map_offLineMap_eq S
  obtain ⟨T₀, hT₀1, hT₀2⟩ := exists_map_offLineMap_eq S₀
  obtain ⟨Ti, hTi1, hTi2⟩ := exists_map_offLineMap_eq Si
  have hmap {K T : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) offLine}
      {S : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
      (hT : T.map offLineMap = S) (h : K.BandIsotopic T) : (K.map offLineMap).IsotopicB S := by
    rw [← hT]
    exact h.isotopic.map contMDiff_offLineMap injective_offLineMap preserves_offLineMap
  have hstairs {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
      {K K' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) offLine}
      (hK : Subtype.val '' (K : Set offLine) =
        offCover '' bandSet ![stairBand ε (1 / 8) 1 (1 / 8 / 2) 0 0])
      (hK' : Subtype.val '' (K' : Set offLine) =
        offCover '' {q | q 0 = ε * q 1 ∧ q 2 ∈ Icc (-1) 1}) : K.BandIsotopic K' := by
    refine bandIsotopic_opens_of_latticeCover hπ (F := fun u => ![stairBand ε (1 / 8) (1 - u)
      ((1 - u) * (1 / 8 / 2)) (u * ((1 - -1) / 2)) (u * ((-1 + 1) / 2))]) ?_ ?_ ?_ ?_ ?_
    · intro i
      rw [Subsingleton.elim i 0]
      exact contDiff_stairBand_family (by norm_num) (by norm_num) ε
        (contDiff_const.sub contDiff_fst) ((contDiff_const.sub contDiff_fst).mul contDiff_const)
        (contDiff_fst.mul contDiff_const) (contDiff_fst.mul contDiff_const) contDiff_snd
    · rintro u ⟨hu0, hu1⟩
      refine isBandFamilyMod_stairBand hε (by norm_num) (by norm_num) ?_ ?_ ?_
      · rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonneg (mul_nonneg (by linarith) (by norm_num))]
        linarith
      · rcases hu0.eq_or_lt with rfl | h0
        · exact Or.inl (by norm_num)
        · exact Or.inr (by positivity)
    · intro u hu i s t ht
      rw [Subsingleton.elim i 0]
      exact offCover_stairBand_ne hε ⟨by linarith [hu.2], by linarith [hu.1]⟩
        ((hsmall (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ ht (by norm_num)).trans
          (by norm_num))
    · rw [hK]
      simp
    · rw [hK', ← bandSet_stairBand_vertical ε (1 / 8) (by norm_num : (-1 : ℝ) < 1)]
      simp
  refine ⟨Kp.map offLineMap, K0.map offLineMap, Ki.map offLineMap,
    IsSkeinTriple.map hK contMDiff_offLineMap injective_offLineMap preserves_offLineMap,
    (hmap (K := T) rfl ?_).symm.trans _ _ _ (hT2 ▸ Relation.EqvGen.refl _), hmap hT₀2 ?_,
    hmap hTi2 ?_⟩
  · refine bandIsotopic_opens_of_latticeCover hπ
      (F := fun u => ![overBand (1 / 8) (u * (1 / 8 / 4)) ((1 - u) * ((b - a) / 2))
        ((1 - u) * ((a + b) / 2)) u, underBand (1 / 8) (u * (1 / 8 / 4)) ((1 - u) * ((d - c) / 2))
        ((1 - u) * ((c + d) / 2)) u]) ?_ ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact contDiff_overBand_family (by norm_num) (by norm_num) (contDiff_fst.mul contDiff_const)
          ((contDiff_const.sub contDiff_fst).mul contDiff_const)
          ((contDiff_const.sub contDiff_fst).mul contDiff_const) contDiff_fst contDiff_snd
      · exact contDiff_underBand_family (by norm_num) (by norm_num)
          (contDiff_fst.mul contDiff_const) ((contDiff_const.sub contDiff_fst).mul contDiff_const)
          ((contDiff_const.sub contDiff_fst).mul contDiff_const) contDiff_fst contDiff_snd
    · rintro u ⟨hu0, hu1⟩
      have hne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : u * x ≠ 0 ∨ (1 - u) * y ≠ 0 := by
        rcases hu0.eq_or_lt with rfl | h0
        · exact Or.inr (by simpa using hy.ne')
        · exact Or.inl (mul_pos h0 hx).ne'
      have hw : |u * (1 / 8 / 4)| < 1 / 8 := by
        rw [abs_of_nonneg (by positivity)]
        linarith
      have hr {x : ℝ} (hx : 0 < x) : |(1 - u) * x| = (1 - u) * x :=
        abs_of_nonneg (mul_nonneg (by linarith) hx.le)
      refine isBandFamilyMod_crossBands (by norm_num) (by norm_num) (hw.trans (by norm_num))
        (hw.trans (by norm_num)) (hne hl4 (by linarith)) (hne hl4 (by linarith)) hu0 hu0 ?_ ?_ <;>
        rw [hr (by linarith), hr (by linarith)]
      · nlinarith
      · rcases hu1.eq_or_lt with rfl | h1
        · exact Or.inr (Or.inl ⟨one_pos, hw⟩)
        · exact Or.inl (by nlinarith)
    · intro u hu i s t ht
      have h := (hsmall hu ht hl4.le).trans_lt (by norm_num : (1 / 8 / 4 : ℝ) < 1 / 4)
      fin_cases i
      · exact offCover_overBand_ne h
      · exact offCover_underBand_ne h
    · rw [hT1, hS, ← bandSet_crossBands_zero (1 / 8) hab hcd]
      simp
    · rw [hKp]
      simp
      rfl
  · exact hstairs (Or.inl rfl) (hK0.trans rfl) (hT₀1.trans hS₀)
  · exact hstairs (Or.inr rfl) (hKi.trans rfl) (hTi1.trans hSi)

/-- The point `(-1, -i)` of the torus, at which the two circles cross. -/
def crossPoint : Circle × Circle := (Circle.exp (-Real.pi), Circle.exp (-(Real.pi / 2)))

/-- The covering is a translate of the standard one. -/
theorem offCover_eq (q : EuclideanSpace ℝ (Fin 3)) :
    offCover q = Prod.map (crossPoint * ·) id
      (frameCover (((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) q) := by
  rw [offCover, frameCover_apply, frameCover_apply]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show Circle.exp _ = Circle.exp _ * Circle.exp _
    rw [← Circle.exp_add]
    congr 1
    simp
    ring
  · show Circle.exp _ = Circle.exp _ * Circle.exp _
    rw [← Circle.exp_add]
    congr 1
    simp
    ring
  · simp

/-- Images under the covering are translates of those under the standard one. -/
theorem offCover_image (A : Set (EuclideanSpace ℝ (Fin 3))) :
    offCover '' A = Prod.map (crossPoint * ·) id ''
      (frameCover (((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) '' A) := by
  rw [image_image]
  exact image_congr fun q _ => offCover_eq q

/-- The circle of slope `(m, n)` through the crossing avoids the neutral element. -/
theorem crossPoint_mul_ne {m n : ℤ} (hmn : ¬ (4 : ℤ) ∣ m - 2 * n) (z : Circle) :
    crossPoint * (z ^ m, z ^ n) ≠ 1 := by
  intro h
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.1 (show Circle.exp (-Real.pi + m * θ) = 1 by
    rw [Circle.exp_add, Circle.exp_intCast_mul]
    exact congrArg Prod.fst h)
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (show Circle.exp (-(Real.pi / 2) + n * θ) = 1 by
    rw [Circle.exp_add, Circle.exp_intCast_mul]
    exact congrArg Prod.snd h)
  refine hmn ⟨n * j - m * k, ?_⟩
  have h1 : Real.pi * (m - 2 * n) = Real.pi * (4 * (n * j - m * k)) := by
    linear_combination 2 * n * hj - 2 * m * hk
  exact_mod_cast mul_left_cancel₀ Real.pi_pos.ne' h1

/-- The circle of slope `(m, n)` through the crossing is a link of the once-punctured torus. -/
theorem exists_link_crossPoint {m n : ℤ} (h : IsCoprime m n) (hmn : ¬ (4 : ℤ) ∣ m - 2 * n) :
    ∃ K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
      Subtype.val '' K.carrier = range fun z : Circle => crossPoint * (z ^ m, z ^ n) := by
  obtain ⟨K, hK⟩ := exists_link_slope h
  obtain ⟨K', hK'⟩ := exists_link_puncturedTorus K (p := crossPoint⁻¹) (by
    rw [hK]
    rintro ⟨z, hz⟩
    exact crossPoint_mul_ne hmn z (by rw [← mul_inv_cancel crossPoint, ← hz]))
  refine ⟨K', ?_⟩
  rw [hK', hK, torusCurve, ← range_comp, inv_inv]
  rfl

/-- **The crossing of two circles on the once-punctured torus.**  The horizontal circle `K₁` and the
vertical circle `K₂` through a point of the once-punctured torus cross once, and `K₁` above `K₂` is
up to isotopy the first link of a skein triple whose smoothings are the circles `K₃` and `K₄` of
slopes `(1, 1)` and `(1, -1)` through this point. -/
theorem exists_isSkeinTriple_crossPoint
    {K₁ K₂ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1}
    (h₁ : Subtype.val '' K₁.carrier =
      range fun z : Circle => crossPoint * (z ^ (1 : ℤ), z ^ (0 : ℤ)))
    (h₂ : Subtype.val '' K₂.carrier =
      range fun z : Circle => crossPoint * (z ^ (0 : ℤ), z ^ (1 : ℤ)))
    (h₃ : Subtype.val '' K₃.carrier =
      range fun z : Circle => crossPoint * (z ^ (1 : ℤ), z ^ (1 : ℤ)))
    (h₄ : Subtype.val '' K₄.carrier =
      range fun z : Circle => crossPoint * (z ^ (1 : ℤ), z ^ (-1 : ℤ))) :
    Surface.CrossOnce K₁.carrier K₂.carrier ∧
    ∃ L L₀ Li : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ),
      IsSkeinTriple (thickenedOrientation
        (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)) L L₀ Li ∧
      L.IsotopicB ((standing ((𝓡 1).prod (𝓡 1)) K₁.carrier).stack
        (standing ((𝓡 1).prod (𝓡 1)) K₂.carrier)) ∧
      L₀.IsotopicB (standing ((𝓡 1).prod (𝓡 1)) K₃.carrier) ∧
      Li.IsotopicB (standing ((𝓡 1).prod (𝓡 1)) K₄.carrier) := by
  have hI : (-1 : ℝ) < 1 := by norm_num
  have hr (m n : ℤ) : (range fun z : Circle => crossPoint * (z ^ m, z ^ n)) =
      (crossPoint * ·) '' torusCurve m n := range_comp (crossPoint * ·) _
  rw [hr] at h₁ h₂ h₃ h₄
  refine ⟨?_, exists_isSkeinTriple_puncturedTorus (a := Real.exp (-1)) (b := Real.exp 1)
    (c := -Real.exp (- -1)) (d := -Real.exp (-1)) (Real.exp_lt_exp.2 hI)
      (neg_lt_neg (Real.exp_lt_exp.2 (by norm_num))) ?_ ?_ ?_ ?_⟩
  · have h5 := (Canon.CutGraphExamples.crossOnce_slope (p := 1) (q := 0) (r := 0) (s := 1)
      rfl).image (Homeomorph.mulLeft crossPoint).isOpenEmbedding
    have h6 : Surface.CrossOnce (Subtype.val '' K₁.carrier) (Subtype.val '' K₂.carrier) := by
      rw [h₁, h₂]
      exact h5
    exact h6.of_image Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal
  · linarith [Real.exp_pos (-1 : ℝ)]
  · rw [offCover_image, image_union, frameCover_image_fst_axis, frameCover_image_snd_axis,
      FramedLink.coe_stack, coe_standing, coe_standing, prodMap_image_prod, prodMap_image_prod,
      image_id, image_id, Height.image_up_Icc, Height.image_down_Icc, image_union, image_union,
      prodMap_image_prod, prodMap_image_prod, prodMap_image_prod, prodMap_image_prod, h₁, h₂]
  · rw [coe_standing, prodMap_image_prod, h₃, image_id, offCover_image]
    simp only [one_mul]
    rw [frameCover_image_diagonal, prodMap_image_prod, image_id]
    rfl
  · rw [coe_standing, prodMap_image_prod, h₄, image_id, offCover_image]
    simp only [neg_one_mul]
    rw [frameCover_image_antidiagonal, prodMap_image_prod, image_id]
    rfl

end FurtherTheorems.TorusSkein
