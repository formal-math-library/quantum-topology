/-
Framed four-manifolds with any model, and coverings by square roots, as pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.EuclideanCharts
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Coverings as pieces

A framed four-manifold with a twisted symmetry is a piece, whatever its charts are.  So the covering
of a framed four-manifold on which two functions have square roots is a piece, and maps of the bases
which preserve the orientation or the spin structure give such maps of the coverings.

## Main definitions

* `FurtherProofs.PropertyP.RootData.piece`: the covering as a piece, with the map
  `FurtherProofs.PropertyP.RootData.toPiece`.
* `FurtherProofs.PropertyP.RootData.pieceMap`: the lift of a map of the bases.

## Main results

* `FurtherProofs.PropertyP.exists_piece`
* `FurtherProofs.PropertyP.RootData.isPart_pieceMap`,
  `FurtherProofs.PropertyP.RootData.carriesField_pieceMap`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- **A framed four-manifold with a twisted symmetry is a piece**, up to a diffeomorphism. -/
theorem exists_piece (hE : finrank ℝ E = 4) {M : Type} [TopologicalSpace M] [T2Space M]
    [SigmaCompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {G : Type} [Group G] [MulAction G M]
    {q : G → ℍ[ℝ]} {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) : ∃ (X : Piece G q) (d : M ≃ₘ^∞⟮I, 𝓡 4⟯ X),
      (∀ (g : G) x, d (g • x) = g • d x) ∧
        ∀ i x, mfderiv I (𝓡 4) d x (e i x) = X.frame i (d x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨M', _, _, _, ⟨d⟩⟩ := exists_diffeomorph_euclidean I M hE
  have : T2Space M' := d.toHomeomorph.symm.isEmbedding.t2Space
  have : SigmaCompactSpace M' := d.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  let _ : MulAction G M' := d.symm.toEquiv.mulAction G
  have hs : ∀ (g : G) (y : M'), d.symm (g • y) = g • d.symm y := fun g y =>
    d.symm_apply_apply (g • d.symm y)
  have hd : ∀ y, (mfderiv (𝓡 4) I d.symm y).IsInvertible := fun y =>
    ⟨d.symm.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩
  have hd' : ∀ y, MDifferentiableAt (𝓡 4) I d.symm y := fun y =>
    (d.symm.contMDiff y).mdifferentiableAt (by simp)
  let f : Fin 4 → (y : M') → TangentSpace (𝓡 4) y := fun i => VectorField.mpullback (𝓡 4) I d.symm
    (e i)
  have hf : ∀ i y, mfderiv (𝓡 4) I d.symm y (f i y) = e i (d.symm y) := fun i y => by
    simp only [f, VectorField.mpullback_apply]
    exact (hd y).self_apply_inverse _
  have hsmul : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ fun y : M' => g • y := fun g =>
    d.contMDiff.comp ((ht.contMDiff_smul g).comp d.symm.contMDiff)
  refine ⟨{ carrier := M', frame := f, isLocalFrameOn := ⟨fun {y} _ => ?_, fun {y} _ => ?_,
    fun i => ?_⟩, isTwist := ⟨hsmul, fun g y h => ?_, fun g i y => ?_, ht.norm_eq_one, ht.mul⟩ }, d,
    fun g x => ?_, fun i x => ?_⟩
  · refine LinearIndependent.of_comp (mfderiv (𝓡 4) I d.symm y).toLinearMap ?_
    convert he.linearIndependent (mem_univ (d.symm y)) using 1
    exact funext fun i => hf i y
  · rintro v -
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 (he.generating
      (mem_univ (d.symm y)) (Submodule.mem_top (x := mfderiv (𝓡 4) I d.symm y v)))
    refine Submodule.mem_span_range_iff_exists_fun ℝ |>.2 ⟨c, (hd y).injective ?_⟩
    rw [map_sum, ← hc]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hf]
  · exact contMDiffOn_univ.2 (ContMDiff.mpullback_vectorField
      (contMDiffOn_univ.1 (he.contMDiffOn i)) d.symm.contMDiff hd le_rfl)
  · exact ht.eq_one_of_smul_eq g (d.symm y) ((hs g y).symm.trans (congrArg d.symm h))
  · refine (hd (g • y)).injective ?_
    have h1 := mfderiv_comp_apply y (hd' (g • y)) ((hsmul g y).mdifferentiableAt (by simp)) (f i y)
    have h2 := mfderiv_comp_apply y ((ht.contMDiff_smul g (d.symm y)).mdifferentiableAt (by simp))
      (hd' y) (f i y)
    rw [hf, ht.mfderiv_smul] at h2
    have h3 : ∀ F F' : M' → M, F = F' → ∀ v,
        (mfderiv (𝓡 4) I F y v : E) = mfderiv (𝓡 4) I F' y v := by
      rintro F _ rfl v
      rfl
    exact h1.symm.trans ((h3 _ _ (funext (hs g)) _).trans (h2.trans
      ((congrArg (fun x => (e i x : E)) (hs g y).symm).trans (hf i (g • y)).symm)))
  · exact congrArg (fun x => d (g • x)) (d.symm_apply_apply x).symm
  · refine (hd (d x)).injective ?_
    have h1 := mfderiv_comp_apply x (hd' (d x)) ((d.contMDiff x).mdifferentiableAt (by simp))
      (e i x)
    have h2 : (d.symm : M' → M) ∘ d = id := funext d.symm_apply_apply
    have h3 : ∀ F F' : M → M, F = F' → ∀ v, (mfderiv I I F x v : E) = mfderiv I I F' x v := by
      rintro F _ rfl v
      rfl
    exact h1.symm.trans ((h3 _ _ h2 _).trans ((DFunLike.congr_fun mfderiv_id (e i x)).trans
      ((congrArg (fun x => (e i x : E)) (d.symm_apply_apply x).symm).trans (hf i (d x)).symm)))

namespace RootData

variable {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  (a : RootData (Fin 2) W) (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)

include hE he in
theorem exists_coverPiece : ∃ (X : Piece (Fin 2 → ℤˣ) pairTwist) (d : a.Cover ≃ₘ^∞⟮I, 𝓡 4⟯ X),
    (∀ (g : Fin 2 → ℤˣ) x, d (g • x) = g • d x) ∧
      ∀ i x, mfderiv I (𝓡 4) d x (a.liftFrame e i x) = X.frame i (d x) :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exists_piece hE (isLocalFrameOn_liftFrame he) (a.isTwist e)

/-- The covering of a framed four-manifold on which two functions have square roots, as a piece. -/
def piece : Piece (Fin 2 → ℤˣ) pairTwist := (a.exists_coverPiece hE he).choose

/-- The covering is the piece. -/
def toPiece : a.Cover ≃ₘ^∞⟮I, 𝓡 4⟯ a.piece hE he := (a.exists_coverPiece hE he).choose_spec.choose

theorem toPiece_smul (g : Fin 2 → ℤˣ) (p : a.Cover) :
    a.toPiece hE he (g • p) = g • a.toPiece hE he p :=
  (a.exists_coverPiece hE he).choose_spec.choose_spec.1 g p

theorem mfderiv_toPiece (i : Fin 4) (p : a.Cover) :
    mfderiv I (𝓡 4) (a.toPiece hE he) p (a.liftFrame e i p) =
      (a.piece hE he).frame i (a.toPiece hE he p) :=
  (a.exists_coverPiece hE he).choose_spec.choose_spec.2 i p

/-- The projection of the piece to the framed four-manifold. -/
def base (x : a.piece hE he) : W := a.proj ((a.toPiece hE he).symm x)

variable {a hE he}

@[simp] theorem base_toPiece (p : a.Cover) : a.base hE he (a.toPiece hE he p) = a.proj p :=
  congrArg a.proj ((a.toPiece hE he).symm_apply_apply p)

theorem toPiece_symm_smul (g : Fin 2 → ℤˣ) (x : a.piece hE he) :
    (a.toPiece hE he).symm (g • x) = g • (a.toPiece hE he).symm x := by
  have h := a.toPiece_smul hE he g ((a.toPiece hE he).symm x)
  rw [Diffeomorph.apply_symm_apply] at h
  rw [← h, Diffeomorph.symm_apply_apply]

@[simp] theorem base_smul (g : Fin 2 → ℤˣ) (x : a.piece hE he) :
    a.base hE he (g • x) = a.base hE he x := by
  rw [base, toPiece_symm_smul, proj_smul, base]

theorem contMDiff_base : ContMDiff (𝓡 4) I ∞ (a.base hE he) :=
  contMDiff_proj.comp (a.toPiece hE he).symm.contMDiff

theorem isLocalDiffeomorph_base : IsLocalDiffeomorph (𝓡 4) I ∞ (a.base hE he) := fun x =>
  ((a.toPiece hE he).symm.isLocalDiffeomorph x).comp I W (isLocalDiffeomorph_proj I ∞ _)

theorem mfderiv_base_frame (i : Fin 4) (x : a.piece hE he) :
    mfderiv (𝓡 4) I (a.base hE he) x ((a.piece hE he).frame i x) = e i (a.base hE he x) := by
  obtain ⟨p, rfl⟩ : ∃ p, a.toPiece hE he p = x := ⟨_, (a.toPiece hE he).apply_symm_apply x⟩
  have h1 := mfderiv_comp_apply p ((contMDiff_base (a := a) (he := he) (hE := hE)
    (a.toPiece hE he p)).mdifferentiableAt (by simp)) (((a.toPiece hE he).contMDiff
      p).mdifferentiableAt (by simp)) (a.liftFrame e i p)
  rw [mfderiv_toPiece] at h1
  have h2 : a.base hE he ∘ a.toPiece hE he = a.proj := funext base_toPiece
  have h3 : ∀ F F' : a.Cover → W, F = F' → ∀ v, (mfderiv I I F p v : E) = mfderiv I I F' p v := by
    rintro F _ rfl v
    rfl
  exact h1.symm.trans ((h3 _ _ h2 _).trans ((mfderiv_proj_liftFrame i p).trans
    (congrArg (fun w => (e i w : E)) (base_toPiece p).symm)))

/-- The points of the piece over one point are an orbit. -/
theorem base_eq_iff {x y : a.piece hE he} :
    a.base hE he x = a.base hE he y ↔ ∃ g : Fin 2 → ℤˣ, g • x = y := by
  rw [base, base, proj_eq_iff]
  refine exists_congr fun g => ?_
  rw [← toPiece_symm_smul]
  exact (a.toPiece hE he).symm.injective.eq_iff

theorem surjective_base : Function.Surjective (a.base hE he) := fun w =>
  ⟨a.toPiece hE he ⟨(w, fun i => a.toFun i w ^ (2⁻¹ : ℂ)), fun _ =>
    Complex.cpow_ofNat_inv_pow _ 2⟩, base_toPiece _⟩

/-- The part of the piece over a compact set is compact. -/
theorem isCompact_preimage_base {K : Set W} (hK : IsCompact K) :
    IsCompact (a.base hE he ⁻¹' K) := by
  have h := (isCompact_preimage_proj (a := a) hK).image (a.toPiece hE he).contMDiff.continuous
  convert h using 1
  exact ((a.toPiece hE he).toEquiv.image_eq_preimage_symm (a.proj ⁻¹' K)).symm

/-! ### Lifted maps -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {W' : Type} [TopologicalSpace W'] [T2Space W'] [SigmaCompactSpace W'] [ChartedSpace H' W']
  [IsManifold I' ∞ W'] {e' : Fin 4 → (w : W') → TangentSpace I' w}
  {b : RootData (Fin 2) W'} {hE' : finrank ℝ E' = 4} {he' : IsLocalFrameOn I' E' ∞ e' univ}
  {f : W → W'} {r : Fin 2 → W → ℂ} (h : ∀ i w, b.toFun i (f w) = r i w ^ 2 * a.toFun i w)

variable (hE he hE' he') in
/-- The lift of the map `f` to the coverings, given square roots `r` of the ratios. -/
def pieceMap (x : a.piece hE he) : b.piece hE' he' :=
  b.toPiece hE' he' (coverMap h ((a.toPiece hE he).symm x))

@[simp] theorem base_pieceMap (x : a.piece hE he) :
    b.base hE' he' (pieceMap hE he hE' he' h x) = f (a.base hE he x) :=
  base_toPiece _

theorem pieceMap_smul (g : Fin 2 → ℤˣ) (x : a.piece hE he) :
    pieceMap hE he hE' he' h (g • x) = g • pieceMap hE he hE' he' h x := by
  rw [pieceMap, toPiece_symm_smul, coverMap_smul, toPiece_smul, pieceMap]

theorem injective_pieceMap (hf : Function.Injective f) :
    Function.Injective (pieceMap hE he hE' he' h) :=
  (b.toPiece hE' he').injective.comp
    ((injective_coverMap h hf).comp (a.toPiece hE he).symm.injective)

/-- The lift is onto the part over the image of the map. -/
theorem range_pieceMap : range (pieceMap hE he hE' he' h) = b.base hE' he' ⁻¹' range f := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (base_pieceMap h x).symm⟩
  · obtain ⟨p, hp⟩ : (b.toPiece hE' he').symm y ∈ range (coverMap h) := by rwa [range_coverMap]
    refine ⟨a.toPiece hE he p, ?_⟩
    rw [pieceMap, Diffeomorph.symm_apply_apply, hp, Diffeomorph.apply_symm_apply]

variable (hf : ContMDiff I I' ∞ f) (hr : ∀ i, Continuous (r i))
include hf hr

theorem contMDiff_pieceMap : ContMDiff (𝓡 4) (𝓡 4) ∞ (pieceMap hE he hE' he' h) :=
  (b.toPiece hE' he').contMDiff.comp ((contMDiff_coverMap h hf hr).comp
    (a.toPiece hE he).symm.contMDiff)

/-- **The lift in the frames**: its coefficients are those of the map of the bases. -/
theorem mfderiv_pieceMap_frame {c : Fin 4 → Fin 4 → W → ℝ}
    (hc : ∀ i w, mfderiv I I' f w (e i w) = ∑ j, c i j w • e' j (f w)) (i : Fin 4)
    (x : a.piece hE he) : mfderiv (𝓡 4) (𝓡 4) (pieceMap hE he hE' he' h) x
      ((a.piece hE he).frame i x) = ∑ j, c i j (a.base hE he x) •
        (b.piece hE' he').frame j (pieceMap hE he hE' he' h x) := by
  obtain ⟨p, rfl⟩ : ∃ p, a.toPiece hE he p = x := ⟨_, (a.toPiece hE he).apply_symm_apply x⟩
  have h1 := mfderiv_comp_apply p ((contMDiff_pieceMap (hE := hE) (he := he) (hE' := hE')
    (he' := he') h hf hr (a.toPiece hE he p)).mdifferentiableAt (by simp))
    (((a.toPiece hE he).contMDiff p).mdifferentiableAt (by simp)) (a.liftFrame e i p)
  have h2 := mfderiv_comp_apply p (((b.toPiece hE' he').contMDiff
    (coverMap h p)).mdifferentiableAt (by simp))
    ((contMDiff_coverMap h hf hr p).mdifferentiableAt (by simp)) (a.liftFrame e i p)
  rw [mfderiv_toPiece] at h1
  rw [mfderiv_coverMap_liftFrame h hf hr hc, map_sum] at h2
  have h3 : pieceMap hE he hE' he' h ∘ a.toPiece hE he = b.toPiece hE' he' ∘ coverMap h :=
    funext fun p => by
      rw [Function.comp_apply, pieceMap, Diffeomorph.symm_apply_apply, Function.comp_apply]
  have h4 : ∀ F F' : a.Cover → b.piece hE' he', F = F' → ∀ v,
      (mfderiv I (𝓡 4) F p v : EuclideanSpace ℝ (Fin 4)) = mfderiv I (𝓡 4) F' p v := by
    rintro F _ rfl v
    rfl
  refine h1.symm.trans ((h4 _ _ h3 _).trans (h2.trans ?_))
  simp only [_root_.map_smul, mfderiv_toPiece, base_toPiece]
  rw [pieceMap, Diffeomorph.symm_apply_apply]

/-- **Maps of the bases which preserve the orientation** give parts. -/
theorem isPart_pieceMap (hfi : Function.Injective f) (hA : ∀ w, ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
    0 < A.det ∧ ∀ i, mfderiv I I' f w (e i w) = ∑ j, A i j • e' j (f w)) :
    Piece.IsPart (pieceMap hE he hE' he' h) := by
  choose A hA hA' using hA
  exact ⟨injective_pieceMap h hfi, contMDiff_pieceMap h hf hr, pieceMap_smul h, fun x =>
    ⟨A (a.base hE he x), hA _, fun i => mfderiv_pieceMap_frame h hf hr
      (c := fun i j w => A w i j) (fun i w => hA' w i) i x⟩⟩

/-- **Maps of the bases which respect the spin structures** of the frames and complex structures
lift to such maps. -/
theorem carriesField_pieceMap {u v : W → ℍ[ℝ]} {P : ℝ × W → Matrix (Fin 4) (Fin 4) ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (hP : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p => P p i j) (hu1 : ∀ w, ‖u w‖ = 1)
    (hv1 : ∀ w, ‖v w‖ = 1) (hP0 : ∀ p, (P p).det ≠ 0) (hP1 : ∀ w, P (0, w) = 1)
    (hfe : ∀ i w, mfderiv I I' f w (e i w) =
      ∑ j, (P (1, w) * pairTurn (u w) (v w)) i j • e' j (f w)) {s : W → ℍ[ℝ]} {s' : W' → ℍ[ℝ]}
    (hs : ∀ w, s' (f w) = star (u w) * s w * u w) :
    Piece.CarriesField (pieceMap hE he hE' he' h) (fun x => s (a.base hE he x))
      fun x => s' (b.base hE' he' x) :=
  ⟨{ left := fun x => u (a.base hE he x)
     right := fun x => v (a.base hE he x)
     path := fun p => P (p.1, a.base hE he p.2)
     contMDiff_left := hu.comp contMDiff_base
     contMDiff_right := hv.comp contMDiff_base
     contMDiff_path := fun i j => (hP i j).comp (contMDiff_fst.prodMk
       (contMDiff_base.comp contMDiff_snd))
     norm_left := fun x => hu1 _
     norm_right := fun x => hv1 _
     det_ne_zero := fun p => hP0 _
     left_smul := fun g x => by rw [base_smul]
     right_smul := fun g x => by rw [base_smul]
     path_smul := fun g t x => by rw [base_smul]
     path_zero := fun x => hP1 _ }, fun i x => mfderiv_pieceMap_frame h hf hr
       (c := fun i j w => (P (1, w) * pairTurn (u w) (v w)) i j) hfe i x,
    fun x => (congrArg s' (base_pieceMap h x)).trans (hs _)⟩

end RootData

end FurtherProofs.PropertyP
