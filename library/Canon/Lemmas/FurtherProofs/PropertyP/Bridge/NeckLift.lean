/-
Maps of the neck around a surface to coverings.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Maps of necks to coverings

Maps to a covering are determined by their projections up to an element of the group on each
connected part of their source.

## Main results

* `FurtherProofs.PropertyP.Piece.isEmbedding_smul`: the elements of the group are embeddings.
* `FurtherProofs.PropertyP.IsLabelling.exists_inclusion`: the covering over a smaller open set.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_smul_eq`: maps of necks with one projection.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The elements of a commutative group are embeddings. -/
theorem Piece.isEmbedding_smul {G : Type} [CommGroup G] {q : G → ℍ[ℝ]} (X : Piece G q) (g : G) :
    Piece.IsEmbedding fun x : X => g • x where
  injective := MulAction.injective g
  contMDiff := X.isTwist.contMDiff_smul g
  map_smul h x := smul_comm g h x
  mfderiv_frame i x := X.isTwist.mfderiv_smul g i x

section Inclusion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U V : Opens W}

/-- The covering over a smaller open set. -/
theorem IsLabelling.exists_inclusion (hA : IsLabelling I A U) (hA' : IsLabelling I A V)
    (hVU : V ≤ U) (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ) (s : W → ℍ[ℝ]) :
    ∃ m : hA'.piece hE he → hA.piece hE he, (∀ x, hA.base hE he (m x) = hA'.base hE he x) ∧
      Piece.IsPart m ∧ Piece.CarriesField m (fun x => s (hA'.base hE he x))
        fun x => s (hA.base hE he x) := by
  have hg : MapsTo id (V : Set W) U := fun _ h => hVU h
  have hr : ∀ i, ∀ w ∈ V, A i (id w) = (1 : ℂ) ^ 2 * A i w := fun i w _ => by simp
  have h1 : ∀ (i : Fin 4) (w : W), mfderiv I I id w (e i w) =
      ∑ j, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j • e j (id w) := fun i w => by
    rw [mfderiv_id]
    simp [Matrix.one_apply]
  refine ⟨map hA' hE he hA hE he hg hr, base_map hg hr, isPart_map hg hr contMDiffOn_id
    (fun _ => continuousOn_const) (injOn_id _) fun w _ => ⟨1, by simp, fun i => h1 i w⟩,
    carriesField_map hg hr contMDiffOn_id (fun _ => continuousOn_const) (u := fun _ => 1)
      (v := fun _ => 1) (P := fun _ => 1) contMDiffOn_const contMDiffOn_const
      (fun i j => contMDiffOn_const) (by simp) (by simp) (by simp) (by simp) (fun i w _ => ?_)
      (by simp)⟩
  rw [h1]
  simp [pairTurn_one]

end Inclusion

/-- An annulus in the product with a connected space. -/
theorem isPreconnected_annulus {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (α β : ℝ) :
    IsPreconnected {p : ℂ × X | Real.exp α < ‖p.1‖ ∧ ‖p.1‖ < Real.exp β} := by
  have h1 : {p : ℂ × X | Real.exp α < ‖p.1‖ ∧ ‖p.1‖ < Real.exp β} =
      (Complex.exp '' (Complex.re ⁻¹' Ioo α β)) ×ˢ univ := by
    ext ⟨z, x⟩
    simp only [mem_ofPred, mem_prod, mem_univ, and_true, mem_image, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : 0 < ‖z‖ := (Real.exp_pos α).trans h1
      refine ⟨Complex.log z, ?_, Complex.exp_log (norm_pos_iff.1 h3)⟩
      rw [Complex.log_re]
      exact ⟨(Real.lt_log_iff_exp_lt h3).2 h1, (Real.log_lt_iff_lt_exp h3).2 h2⟩
    · rintro ⟨w, hw, rfl⟩
      rw [Complex.norm_exp]
      exact ⟨Real.exp_lt_exp.2 hw.1, Real.exp_lt_exp.2 hw.2⟩
  rw [h1]
  exact ((((convex_Ioo α β).linear_preimage Complex.reLm).isPreconnected).image _
    Complex.continuous_exp.continuousOn).prod isPreconnected_univ

/-- The radius in a neck. -/
theorem SurfaceNeck.norm_plane_mem {K : SurfaceNeck} (x : K.piece) :
    ‖K.plane x‖ ∈ Ioo (1 / 3) 3 := by
  have h1 := base_mem x
  have h2 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h4 : 1 / 3 < Real.exp (-1) := by nlinarith [Real.exp_pos (-1)]
  exact ⟨h4.trans h1.1, h1.2.trans h2⟩

/-- The logarithm of the radius in a neck. -/
theorem SurfaceNeck.log_norm_plane_mem {K : SurfaceNeck} (x : K.piece) :
    Real.log ‖K.plane x‖ ∈ Ioo (-1) 1 := by
  have h1 := base_mem x
  have h2 := norm_pos_iff.2 (plane_ne_zero x)
  exact ⟨(Real.lt_log_iff_exp_lt h2).2 h1.1, (Real.log_lt_iff_lt_exp h2).2 h1.2⟩

/-- Two maps of a part of a neck with one projection differ by an element of the group. -/
theorem SurfaceNeck.exists_smul_eq {K : SurfaceNeck} {W : Piece (Fin 2 → ℤˣ) pairTwist}
    {c : K.piece → W} (hc : Piece.IsPart c) {w : K.piece → ℍ[ℝ]} {w' : W → ℍ[ℝ]}
    (hcw : Piece.CarriesField c w w') {C : HoledCylinder} {m : K.cut hc → C.piece}
    (hm : Piece.IsPart m) {k : K.piece → C.piece} (hk : Piece.IsPart k) {α β : ℝ} (hα : -1 ≤ α)
    (hβ : β ≤ 1) (hout : ∀ x, Real.exp α < ‖K.plane x‖ ∧ ‖K.plane x‖ < Real.exp β →
      c x ∈ K.outside hc)
    (h : ∀ x (hx : Real.exp α < ‖K.plane x‖ ∧ ‖K.plane x‖ < Real.exp β),
      C.base (m ⟨c x, hout x hx⟩) = C.base (k x)) :
    ∃ g : Fin 2 → ℤˣ, ∀ x (hx : Real.exp α < ‖K.plane x‖ ∧ ‖K.plane x‖ < Real.exp β),
      m ⟨c x, hout x hx⟩ = g • k x := by
  let U : Opens K.piece := ⟨{x | Real.exp α < ‖K.plane x‖ ∧ ‖K.plane x‖ < Real.exp β},
    (isOpen_lt continuous_const contMDiff_plane.continuous.norm).inter
      (isOpen_lt contMDiff_plane.continuous.norm continuous_const)⟩
  have hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U := fun g x hx => by
    show Real.exp α < ‖K.plane (g • x)‖ ∧ ‖K.plane (g • x)‖ < Real.exp β
    rwa [plane, base_smul]
  have h1 : (K.piece.restrict U hU).IsConnected :=
    IsLabelling.isConnected_restrict (isPreconnected_annulus (X := K) α β) U hU (fun p hp =>
      ⟨(Real.exp_le_exp.2 hα).trans_lt hp.1, hp.2.trans_le (Real.exp_le_exp.2 hβ)⟩) fun x => Iff.rfl
  have h2 := Piece.isEmbedding_val U hU
  have h3 := (hc.comp h2.isPart).codRestrict (hcw.comp (h2.carriesField (s := fun x : U => w x)
    fun _ => rfl) hc h2.isPart) (K.outside hc) (K.smul_mem_outside hc) fun x : U => hout x x.2
  obtain ⟨g, hg⟩ := IsLabelling.exists_smul_eq h1 (hm.comp h3.1) (hk.comp h2.isPart)
    fun x : U => h x x.2
  exact ⟨g, fun x hx => hg (⟨x, hx⟩ : U)⟩

end FurtherProofs.PropertyP
