/-
Any two frames of a word from resolutions are connected.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSubwordMatch
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.GaugeMatrix
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdividedFits
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorResolutions

/-!
# Connected frames

A resolution with thick edges at the letters of a subword and the resolution of the subword with
all edges thick become renamed webs after cuts, with one colouring, one gauge and one choice.  So
the matrix of the quotients of the gauges realises the identity, and through the subword any two
resolutions with one word of thick edges are connected.

* `GlFoam.Vinyl.WordFrame.isRealised_id_of_gaugeMatrix`: the criterion for the identity.
* `GlFoam.BraidDrawing.IsSubword.isRealised`: a resolution and its subword.
* `GlFoam.BraidDrawing.resolutionFrames_connected`: the frames of one word.
-/

namespace GlFoam

open Vinyl

set_option maxSynthPendingDepth 3

-- the rational structure of the rational functions with which rows are defined
attribute [local instance 2000] OreLocalization.instAlgebra

variable {N : ℕ}

/-- Data moved and moved back. -/
theorem LevelData.moved_symm_moved (π : ℝ × ℝ ≃ ℝ × ℝ) (L : LevelData N) :
    (L.moved π).moved π.symm = L := by
  obtain ⟨refs, mono, bi⟩ := L
  simp only [moved, Finset.map_map]
  congr 1
  funext i j
  rw [show (π.prodCongr π).toEmbedding.trans (π.symm.prodCongr π.symm).toEmbedding =
    Function.Embedding.refl _ by ext x <;> simp, Finset.map_refl]

namespace PlaneWeb.IsRenaming

variable {Γ Γ' : PlaneWeb} {π : ℝ × ℝ ≃ ℝ × ℝ}

open Classical in
/-- Renamings carry gauges of data given on the colourings. -/
theorem isMatrixOfDegree_gaugeMatrix_of_data (hπ : IsRenaming π Γ Γ') (hΓ : IsDualWeb N Γ)
    (hΓ' : IsDualWeb N Γ') (σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges)
    (ht : ∀ a, Γ'.tail (σ a) = π (Γ.tail a)) (hh : ∀ a, Γ'.head (σ a) = π (Γ.head a))
    (e : {γ // γ ∈ Γ.colourings N} ≃ {γ // γ ∈ Γ'.colourings N})
    (he : ∀ γ, (e γ).1 ∘ σ = γ.1) (L : {γ // γ ∈ Γ.colourings N} → LevelData N)
    (L' : {γ // γ ∈ Γ'.colourings N} → LevelData N) (hL : ∀ γ, (L γ).Fits γ.1)
    (hL' : ∀ γ, (L' γ).Fits γ.1) (hmoved : ∀ γ, L' (e γ) = (L γ).moved π) :
    IsMatrixOfDegree 0 (gaugeMatrix e
      (fun γ => ratFunMap N ℚ (SlabFoam.levelGauge (L γ) γ.1))
      fun γ' => ratFunMap N ℚ (SlabFoam.levelGauge (L' γ') γ'.1)) := by
  let Lx : (Fin Γ.numEdges → Finset (Fin N)) → LevelData N := fun f =>
    if h : f ∈ Γ.colourings N then L ⟨f, h⟩ else LevelData.empty N
  have hx : ∀ γ : {γ // γ ∈ Γ.colourings N}, Lx γ.1 = L γ := fun γ => dif_pos γ.2
  have key := hπ.isMatrixOfDegree_gaugeMatrix hΓ hΓ' σ ht hh Lx (fun f hf => by
    let γ : {γ // γ ∈ Γ.colourings N} := ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩
    rw [show Lx f = L γ from hx γ, ← hmoved,
      show f ∘ σ.symm = (e γ).1 by
        rw [show f = (e γ).1 ∘ σ from (he γ).symm, Function.comp_assoc, σ.self_comp_symm,
          Function.comp_id]]
    exact ⟨hL γ, hL' _⟩) e he
  convert key using 2
  · funext γ
    rw [hx]
  · funext γ'
    obtain ⟨γ, rfl⟩ := e.surjective γ'
    rw [he, hx, hmoved]

end PlaneWeb.IsRenaming

namespace Vinyl.WordFrame

variable {k : ℕ} {v : List ℕ}

/-- **The identity.**  Frames with corresponding choices are connected by the quotients of their
gauges, both ways, should these make matrices of degree zero. -/
theorem isRealised_id_of_gaugeMatrix {Φ Φ' : WordFrame N k v}
    (e : {γ // γ ∈ Φ.web.colourings N} ≃ {γ // γ ∈ Φ'.web.colourings N})
    {g : ColouringFunction N Φ.web} {g' : ColouringFunction N Φ'.web}
    {c : {γ // γ ∈ Φ.web.colourings N} → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hM : IsMatrixOfDegree 0 (gaugeMatrix e g g'))
    (hM' : IsMatrixOfDegree 0 (gaugeMatrix e.symm g' g)) (hg : ∀ γ, g γ ≠ 0) (hg' : ∀ γ, g' γ ≠ 0)
    (hgauge : ∀ γ, Φ.gauge γ = g γ * c γ) (hgauge' : ∀ γ, Φ'.gauge (e γ) = g' (e γ) * c γ)
    (hchoice : ∀ γ, (Φ'.choice (e γ)).1 = (Φ.choice γ).1) :
    Φ.rows.IsRealised Φ'.rows LinearMap.id 0 ∧ Φ'.rows.IsRealised Φ.rows LinearMap.id 0 := by
  classical
  have one : ∀ {Φ Φ' : WordFrame N k v}
      (e : {γ // γ ∈ Φ.web.colourings N} ≃ {γ // γ ∈ Φ'.web.colourings N})
      {g : ColouringFunction N Φ.web} {g' : ColouringFunction N Φ'.web}
      {c : {γ // γ ∈ Φ.web.colourings N} → FractionRing (MvPolynomial (Fin N) ℚ)},
      IsMatrixOfDegree 0 (gaugeMatrix e g g') → (∀ γ, g γ ≠ 0) →
      (∀ γ, Φ.gauge γ = g γ * c γ) → (∀ γ, Φ'.gauge (e γ) = g' (e γ) * c γ) →
      (∀ γ, (Φ'.choice (e γ)).1 = (Φ.choice γ).1) →
      Φ.rows.IsRealised Φ'.rows LinearMap.id 0 := by
    intro Φ Φ' e g g' c hM hg hgauge hgauge' hchoice
    refine isRealised_of_localMatrix (L := fun _ bs' bs => if bs = bs' then 1 else 0) ?_
      (fun D x hx => by rw [add_zero]; exact hx) hM fun γ γ' => ?_
    · intro y bs' hlen _ x
      simp [Finset.sum_ite_eq', hlen]
    · rw [hgauge, ← mul_assoc, gaugeMatrix_mul_gauge hg]
      have hiff : e γ = γ' ↔
          (Φ.choice γ).1.1 = (Φ'.choice γ').1.1 ∧ (Φ.choice γ).1.2 = (Φ'.choice γ').1.2 := by
        rw [← Prod.ext_iff, ← hchoice]
        exact ⟨fun h => h ▸ rfl, fun h => Φ'.choice.injective (Subtype.ext h)⟩
      by_cases he : e γ = γ'
      · rw [if_pos he, if_pos (hiff.1 he).1, if_pos (hiff.1 he).2, mul_one, ← he, hgauge']
      · rw [if_neg he, zero_mul]
        split_ifs with h₁ h₂ <;> first | exact absurd (hiff.2 ⟨h₁, h₂⟩) he | simp
  exact ⟨one e hM hg hgauge hgauge' hchoice, one e.symm (c := fun γ => c (e.symm γ)) hM' hg'
    (fun γ => by simpa using hgauge' (e.symm γ)) (fun γ => hgauge (e.symm γ))
    fun γ => by simpa using (hchoice (e.symm γ)).symm⟩

end Vinyl.WordFrame

namespace BraidDrawing

open DrawnDiagram

variable {m : ℕ} {v w : List (Fin (m - 1) × Bool)} {r : (diagram w).State}

/-- The gauge of the data of the colours at the levels. -/
noncomputable def dataGauge (w : List (Fin (m - 1) × Bool)) (N : ℕ) (r : (diagram w).State) :
    ColouringFunction N ((diagram w).resolution r) := fun γ =>
  ratFunMap N ℚ
    (SlabFoam.levelGauge (levelData ((levelColouringEquiv w N r).symm γ)) γ.1)

/-- Resolutions of drawn braid closures have dual families. -/
theorem hasDualFamilies_resolution (r : (diagram w).State) :
    HasDualFamilies N ((diagram w).resolution r) :=
  (diagram w).hasDualFamilies_resolution_of_moves N (isTraceInvariant_hasDualFamilies N)
    (Brick.brickMoves_hasDualFamilies N) r

/-- The colouring of a colouring of a cut resolution is read on the pieces of the bits. -/
theorem toColouring_splitParent (cuts : Fin (diagram w).numEdges → ℕ) (a : LevelColouring w N r)
    {j : Fin ((diagram w).cutResolution cuts r).numEdges} {b : (diagram w).Bit cuts}
    (ht : ((diagram w).cutResolution cuts r).tail j = (diagram w).bitTail cuts b)
    (hh : ((diagram w).cutResolution cuts r).head j = (diagram w).bitHead cuts b) :
    (levelColouringEquiv w N r a).1
        (((diagram w).resolution r).splitParent ((diagram w).endCuts cuts) j) =
      pieceColour w N r a.1 ((diagram w).bitPiece cuts b) := by
  refine congrArg (pieceColour w N r a.1)
    ((diagram w).eq_of_mem_openSegment ((diagram w).isPossible_bitPiece cuts b)
      (fun e he => (diagram w).isPlain_of_present r (he ▸ (diagram w).pieceThickness_pieceAt r _))
      ((diagram w).bitMiddle_mem cuts b) ?_).symm
  have hs := PlaneWeb.isSubdivision_split (Γ := (diagram w).resolution r)
    (κ := (diagram w).endCuts cuts)
  have hconv := convex_segment (𝕜 := ℝ) ((diagram w).pieceTail ((diagram w).pieceAt r
    (((diagram w).resolution r).splitParent ((diagram w).endCuts cuts) j)))
    ((diagram w).pieceHead ((diagram w).pieceAt r
    (((diagram w).resolution r).splitParent ((diagram w).endCuts cuts) j)))
  rw [DrawnDiagram.bitMiddle, smul_add]
  exact hconv (ht ▸ hs.tail_mem j) (hh ▸ hs.head_mem j) (by norm_num) (by norm_num) (by norm_num)

namespace IsSubword

variable {ι : Fin v.length → Fin w.length} (h : IsSubword v w ι)
  (hr : ∀ c, wide w r c = true ↔ c ∈ Set.range ι)

include h hr

/-- The data of a colouring are those of the restricted colouring, moved along a match. -/
theorem levelData_eq_moved (M : CutMatch (diagram v) (diagram w) (Set.range ι)ᶜ)
    (hM : ∀ k, (M.crossing k).1 = ι k) {π : ℝ × ℝ ≃ ℝ × ℝ} (hπ : M.Carries π)
    (a : LevelColouring w N r) : levelData a = (levelData (h.restrict hr a)).moved π := by
  classical
  have hev : ∀ x : Fin v.length × Bool,
      eventPoint w (ι x.1, x.2) = π (eventPoint v x) := fun ⟨k, b⟩ => by
    have := (hπ.node k (if b then 3 else 0)).trans
      (congrArg (fun c : Fin (diagram w).numCrossings =>
        (diagram w).node c (Fin.natAdd 4 (if b then (3 : Fin 4) else 0))) (hM k))
    refine Eq.trans ?_ (this.symm.trans ?_) <;> cases b <;> rfl
  have hrefs : ∀ i j, levelRefs w N r a i j =
      (levelRefs v N (fullState v) (h.restrict hr a) i j).map (π.prodCongr π).toEmbedding := by
    intro i j
    have hl : ∀ up, (eventPoints up (colouringEvents w N r a i j)).map (eventPoint w) =
        ((eventPoints up (colouringEvents v N (fullState v) (h.restrict hr a) i j)).map
          (eventPoint v)).map π := fun up => by
      rw [h.colouringEvents_eq hr a i j, Vinyl.mapEvents,
        eventPoints_map (fun x : Fin v.length × Bool => (ι x.1, x.2)) up, List.map_map,
        List.map_map]
      exact List.map_congr_left fun x _ => hev x
    rw [levelRefs, levelRefs, hl, hl, List.zip_map]
    ext x
    simp only [List.mem_toFinset, Finset.mem_map, List.mem_map]
    constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, rfl⟩
  simp only [levelData, LevelData.moved, LevelData.mk.injEq, h.wideWord_eq hr,
    h.choicesOf_restrict hr a]
  exact ⟨funext fun i => funext fun j => hrefs i j, rfl, rfl⟩

/-- **Gauges along a subword.**  The colourings of the resolution and of that of the subword with
all edges thick correspond, and the quotients of the gauges of their data are matrices of degree
zero, both ways. -/
theorem exists_gaugeMatrix :
    ∃ E : {γ // γ ∈ ((diagram w).resolution r).colourings N} ≃
        {γ // γ ∈ ((diagram v).resolution (fullState v)).colourings N},
      (∀ a, E (levelColouringEquiv w N r a) =
          levelColouringEquiv v N (fullState v) (h.restrict hr a)) ∧
        IsMatrixOfDegree 0 (gaugeMatrix E (dataGauge w N r) (dataGauge v N (fullState v))) ∧
        IsMatrixOfDegree 0
          (gaugeMatrix E.symm (dataGauge v N (fullState v)) (dataGauge w N r)) := by
  classical
  obtain ⟨M, hcross, hcol⟩ := h.exists_cutMatch
  obtain ⟨π, hπ⟩ := M.exists_carries
  have hag : M.Agrees (fullState v) r := by
    refine ⟨fun k => ?_, fun c hc => ?_⟩
    · rw [hcross]
      have h₁ := (hr (ι k)).2 ⟨k, rfl⟩
      have h₂ := congrFun (wide_fullState v) k
      simp only [wide, decide_eq_true_eq] at h₁ h₂
      exact h₁.trans h₂.symm
    · have h₁ := fun e : wide w r c = true => hc ((hr c).1 e)
      have h₂ : (r c : ℕ) < min 1 1 + 1 := (r c).isLt
      simp only [wide, decide_eq_true_eq] at h₁
      exact Nat.lt_one_iff.1 (lt_of_le_of_ne (Nat.lt_succ_iff.1 h₂) h₁)
  have hren := M.isRenaming (colour_diagram v) (colour_diagram w) hπ hag
  set Sw := (diagram w).cutResolution M.cuts' r
  set Sv := (diagram v).cutResolution M.cuts (fullState v)
  have hsw : IsSubdivision ((diagram w).resolution r) Sw _ := PlaneWeb.isSubdivision_split _ _
  have hsv : IsSubdivision ((diagram v).resolution (fullState v)) Sv _ :=
    PlaneWeb.isSubdivision_split _ _
  -- the correspondence of the segments
  choose s hst hsh _ using hren.exists_image
  let σ : Fin Sv.numEdges ≃ Fin Sw.numEdges := Equiv.ofBijective s
    ⟨fun x y hxy => Sv.eq_of_ends (by
        rw [π.injective ((hst x).symm.trans (hxy ▸ hst y)),
          π.injective ((hsh x).symm.trans (hxy ▸ hsh y))]),
      fun y => by
        obtain ⟨x, ht, hh, -⟩ := hren.exists_preimage y
        exact ⟨x, Sw.eq_of_ends (by rw [hst, hsh, ht, hh])⟩⟩
  -- the correspondence of the colourings
  set R := Equiv.ofBijective _ (h.restrict_bijective (N := N) hr)
  set E := (levelColouringEquiv w N r).symm.trans
    (R.trans (levelColouringEquiv v N (fullState v)))
  have hE : ∀ a, E (levelColouringEquiv w N r a) =
      levelColouringEquiv v N (fullState v) (h.restrict hr a) := fun a => by
    simp [E, R]
  refine ⟨E, hE, ?_⟩
  set cw := hsw.colouringsEquiv N
  set cv := hsv.colouringsEquiv N
  set e := cw.symm.trans (E.trans cv) with he'
  have he : ∀ γ, (e.symm γ).1 ∘ σ = γ.1 := by
    intro γ
    obtain ⟨γ', rfl⟩ := e.surjective γ
    obtain ⟨γw, rfl⟩ := cw.surjective γ'
    obtain ⟨a, rfl⟩ := (levelColouringEquiv w N r).surjective γw
    funext x
    rw [Equiv.symm_apply_apply]
    simp only [he', Equiv.trans_apply, Equiv.symm_apply_apply, hE, Function.comp_apply, cw, cv,
      IsSubdivision.colouringsEquiv_apply]
    obtain ⟨b, hb, ht, hh, -⟩ := (diagram v).exists_bit_of_segment M.cuts (fullState v) x
    rw [toColouring_splitParent M.cuts _ ht hh, ← hcol hr a b]
    refine toColouring_splitParent M.cuts' a ?_ ?_
    · rw [← (hπ.ends b).1, ← ht]
      exact hst x
    · rw [← (hπ.ends b).2, ← hh]
      exact hsh x
  let dw : {γ // γ ∈ ((diagram w).resolution r).colourings N} → LevelData N :=
    fun γ => levelData ((levelColouringEquiv w N r).symm γ)
  let dv : {γ // γ ∈ ((diagram v).resolution (fullState v)).colourings N} → LevelData N :=
    fun γ => levelData ((levelColouringEquiv v N (fullState v)).symm γ)
  have hmoved : ∀ γ, dw γ = (dv (E γ)).moved π := fun γ => by
    obtain ⟨a, rfl⟩ := (levelColouringEquiv w N r).surjective γ
    simp only [dw, dv, hE, Equiv.symm_apply_apply]
    exact h.levelData_eq_moved hr M hcross hπ a
  have hdw := hasDualFamilies_resolution (N := N) r
  have hdv := hasDualFamilies_resolution (N := N) (fullState v)
  have hdw' : HasDualFamilies N Sw := (hsw.hasDualFamilies_iff N).1 hdw
  have hdv' : HasDualFamilies N Sv := (hsv.hasDualFamilies_iff N).1 hdv
  have mem : ∀ {Δ : PlaneWeb} (γ : {γ // γ ∈ Δ.colourings N}), Δ.IsColouring γ.1 := fun γ =>
    (Finset.mem_filter.1 γ.2).2
  have fitw : ∀ γ, (dw γ).Fits γ.1 ∧ (dw γ).Fits (cw γ).1 := fun γ => by
    have hf : (dw γ).Fits γ.1 := by
      simpa only [dw, Equiv.apply_symm_apply] using
        fits_levelData ((levelColouringEquiv w N r).symm γ)
    exact ⟨hf, hf.subdivision hsw (hdw.isFillable (mem γ)) (hdw'.isFillable (mem (cw γ)))⟩
  have fitv : ∀ γ, (dv γ).Fits γ.1 ∧ (dv γ).Fits (cv γ).1 := fun γ => by
    have hf : (dv γ).Fits γ.1 := by
      simpa only [dv, Equiv.apply_symm_apply] using
        fits_levelData ((levelColouringEquiv v N (fullState v)).symm γ)
    exact ⟨hf, hf.subdivision hsv (hdv.isFillable (mem γ)) (hdv'.isFillable (mem (cv γ)))⟩
  let gw' : ColouringFunction N Sw := fun γ' =>
    ratFunMap N ℚ (SlabFoam.levelGauge (dw (cw.symm γ')) γ'.1)
  let gv' : ColouringFunction N Sv := fun γ' =>
    ratFunMap N ℚ (SlabFoam.levelGauge (dv (cv.symm γ')) γ'.1)
  obtain ⟨hw₁, hw₂⟩ := hsw.isMatrixOfDegree_gaugeMatrix hdw hdw' dw fitw
  obtain ⟨hv₁, hv₂⟩ := hsv.isMatrixOfDegree_gaugeMatrix hdv hdv' dv fitv
  have hdual_w : IsDualWeb N Sw := (diagram w).isDualWeb_cutResolution M.cuts' N r
  have hdual_v : IsDualWeb N Sv := (diagram v).isDualWeb_cutResolution M.cuts N (fullState v)
  have hL' : ∀ γ', (dw (cw.symm γ')).Fits γ'.1 := fun γ' => by
    simpa using (fitw (cw.symm γ')).2
  have hL : ∀ γ', (dv (cv.symm γ')).Fits γ'.1 := fun γ' => by
    simpa using (fitv (cv.symm γ')).2
  have hmoved' : ∀ γ', dw (cw.symm (e.symm γ')) = (dv (cv.symm γ')).moved π := fun γ' => by
    rw [hmoved, show E (cw.symm (e.symm γ')) = cv.symm γ' by simp [e]]
  have hvw : IsMatrixOfDegree 0 (gaugeMatrix e.symm gv' gw') :=
    hren.isMatrixOfDegree_gaugeMatrix_of_data hdual_v hdual_w σ hst hsh e.symm he _ _ hL hL'
      hmoved'
  have hwv : IsMatrixOfDegree 0 (gaugeMatrix e gw' gv') := by
    refine hren.symm.isMatrixOfDegree_gaugeMatrix_of_data hdual_w hdual_v σ.symm
      (fun y => ?_) (fun y => ?_) e (fun γ' => ?_) _ _ hL' hL fun γ' => ?_
    · rw [Equiv.eq_symm_apply, ← hst, show s (σ.symm y) = y from σ.apply_symm_apply y]
    · rw [Equiv.eq_symm_apply, ← hsh, show s (σ.symm y) = y from σ.apply_symm_apply y]
    · conv_rhs => rw [← e.symm_apply_apply γ']
      rw [← he (e γ'), Function.comp_assoc, σ.self_comp_symm, Function.comp_id]
    · have := hmoved' (e γ')
      rw [e.symm_apply_apply] at this
      rw [this, LevelData.moved_symm_moved]
  have hgw : ∀ γ', gw' γ' ≠ 0 := fun γ' => (map_ne_zero_iff _ (ratFunMap N ℚ).injective).2
    (SlabFoam.levelGauge_ne_zero (hdw'.isFillable (mem γ')))
  have hgv : ∀ γ', gv' γ' ≠ 0 := fun γ' => (map_ne_zero_iff _ (ratFunMap N ℚ).injective).2
    (SlabFoam.levelGauge_ne_zero (hdv'.isFillable (mem γ')))
  constructor
  · have := (hw₁.mul hwv hdw').mul hv₂ hdv'
    rw [gaugeMatrix_mul hgw, gaugeMatrix_mul hgv] at this
    rwa [show (cw.trans e).trans cv.symm = E from Equiv.ext fun γ => by simp [e]] at this
  · have := (hv₁.mul hvw hdv').mul hw₂ hdw'
    rw [gaugeMatrix_mul hgv, gaugeMatrix_mul hgw] at this
    rwa [show (cv.trans e.symm).trans cw.symm = E.symm from Equiv.ext fun γ => by simp [e]]
      at this

/-- **A resolution and its subword** are connected, both ways. -/
theorem isRealised {u : List ℕ} (hw : wideWord w r = u) (hv : wideWord v (fullState v) = u) :
    (resolutionFrame w N r hw).rows.IsRealised
        (resolutionFrame v N (fullState v) hv).rows LinearMap.id 0 ∧
      (resolutionFrame v N (fullState v) hv).rows.IsRealised
        (resolutionFrame w N r hw).rows LinearMap.id 0 := by
  obtain ⟨E, hE, hM, hM'⟩ := h.exists_gaugeMatrix hr (N := N)
  let c : LevelColouring w N r → FractionRing (MvPolynomial (Fin N) ℚ) := fun a =>
    ratFunMap N ℚ (gaugeSign fun i j =>
        choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1)) *
      levelFactor N (a.1 0)
  have hne : ∀ {u : List (Fin (m - 1) × Bool)} {s : (diagram u).State} γ,
      dataGauge u N s γ ≠ 0 := fun γ => (map_ne_zero_iff _ (ratFunMap N ℚ).injective).2
    (SlabFoam.levelGauge_ne_zero
      ((hasDualFamilies_resolution _).isFillable (by classical exact (Finset.mem_filter.1 γ.2).2)))
  have h₁ : ∀ a, (resolutionFrame w N r hw).gauge (levelColouringEquiv w N r a) =
      dataGauge w N r (levelColouringEquiv w N r a) * c a := fun a => by
    rw [gauge_levelColouringEquiv, colouringGauge, map_mul]
    simp [dataGauge, c, mul_assoc]
  have h₂ : ∀ a, (resolutionFrame v N (fullState v) hv).gauge (E (levelColouringEquiv w N r a)) =
      dataGauge v N (fullState v) (E (levelColouringEquiv w N r a)) * c a := fun a => by
    rw [hE, gauge_levelColouringEquiv, colouringGauge, map_mul]
    simp only [dataGauge, c, mul_assoc, h.choiceGauge_eq hr a, Equiv.symm_apply_apply]
    rfl
  have h₃ : ∀ a, ((resolutionFrame v N (fullState v) hv).choice
      (E (levelColouringEquiv w N r a))).1 =
        ((resolutionFrame w N r hw).choice (levelColouringEquiv w N r a)).1 := fun a => by
    rw [hE, choice_levelColouringEquiv, choice_levelColouringEquiv, h.choicesOf_restrict hr a]
    rfl
  refine Vinyl.WordFrame.isRealised_id_of_gaugeMatrix
    (Φ := resolutionFrame w N r hw) (Φ' := resolutionFrame v N (fullState v) hv) E
    (c := fun γ => c ((levelColouringEquiv w N r).symm γ)) hM hM' hne hne (fun γ => ?_)
    (fun γ => ?_) fun γ => ?_ <;> obtain ⟨a, rfl⟩ := (levelColouringEquiv w N r).surjective γ
  · exact (h₁ a).trans
      (congrArg (fun b => _ * c b) ((levelColouringEquiv w N r).symm_apply_apply a).symm)
  · exact (h₂ a).trans
      (congrArg (fun b => _ * c b) ((levelColouringEquiv w N r).symm_apply_apply a).symm)
  · exact h₃ a

end IsSubword

/-- **Any two frames of a word are connected.** -/
theorem resolutionFrames_connected (N m : ℕ) (v : List ℕ) :
    ∀ Φ ∈ resolutionFrames N m v, ∀ Φ' ∈ resolutionFrames N m v,
      Φ.rows.IsRealised Φ'.rows LinearMap.id 0 := by
  rintro _ ⟨w, r, hw, rfl⟩ _ ⟨w', r', hw', rfl⟩
  obtain ⟨ι, hι, hr⟩ := exists_wideIndex w r
  obtain ⟨ι', hι', hr'⟩ : ∃ ι', IsSubword (wideSubword w r) w' ι' ∧
      ∀ c, wide w' r' c = true ↔ c ∈ Set.range ι' := by
    rw [wideSubword_congr (hw.trans hw'.symm)]
    exact exists_wideIndex w' r'
  have hv : wideWord (wideSubword w r) (fullState _) = v := (hι.wideWord_eq hr).trans hw
  have h := (hι.isRealised (N := N) hr hw hv).1.comp (hι'.isRealised (N := N) hr' hw' hv).2
  rwa [LinearMap.comp_id, add_zero] at h

end BraidDrawing

end GlFoam
