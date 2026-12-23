import Canon.Lemmas.HigherFusion.Ribbon.Framings.FaceDiagrams
import Canon.Lemmas.HigherFusion.Ribbon.Framings.MatrixExtension
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Parts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Rank
import Canon.Lemmas.HigherFusion.Ribbon.Framings.TransitionMatrices

/-!
# Extension of straightened frames

Straightened frames of a constructible bundle with a solid framing over a closed set of parameters
extend to the whole family.  In terms of injections of the tangent spaces to `ℝ³` they are framings
of the diagram of the unzips with their faces, and these extend.

## Main definitions

* `HigherFusion.WalledBundle.IsFaceDiagram G ψ Δ`: the diagram `Δ` describes the bundle.

## Main results

* `HigherFusion.WalledBundle.IsFaceDiagram.exists_isStraight`
-/

open Set TopologicalSpace unitInterval
open scoped Matrix

noncomputable section

namespace HigherFusion

/-- A continuous family of matrices gives a continuous map of the tangent vectors. -/
theorem WalledFamily.isTangentMap_indicator {Q : ParameterSpace} (W : WalledFamily Q)
    {M : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ} (hM : ContinuousOn M W.space) :
    W.IsTangentMap (W.tangents.indicator fun x => M x.1 *ᵥ x.2) where
  eq_zero _ hx := indicator_of_notMem hx _
  continuousOn := ((continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
    ((hM.comp continuousOn_fst fun _ hx => hx.1).prodMk continuousOn_snd)).congr fun _ hx =>
      indicator_of_mem hx _
  exists_matrix w := ⟨M w, fun _ hv => indicator_of_mem hv _⟩

namespace WalledBundle

open ParameterSpace (cube)
open Region (face lower lower_mem_face)

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n}

/-- The spaces with faces `Δ` describe the bundle `B` with the solid framing `G`, in terms of the
injections `ψ` of the tangent spaces to `ℝ³`: the matrices of `Δ` are those of the images, of the
solid framing and of the derivatives of the link maps. -/
structure IsFaceDiagram (G : B.SolidFraming)
    (ψ : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim →
      Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ)
    (Δ : FaceDiagram fun j : Fin (n + 1) => (P.prod (cube j)).Points (B.unzip j).dim) : Prop where
  isFraming : ∀ j, (B.unzip j).IsFraming (ψ j)
  space : ∀ j, Δ.space j = (B.unzip j).space
  mem_face : ∀ i j, i < j → ∀ w ∈ (B.unzip j).space, w ∈ Δ.face i j ↔ w.2.2 ∈ face i j
  link : ∀ i j (h : i < j), ∀ w ∈ (B.unzip j).space, w.2.2 ∈ face i j →
    Δ.link i j w = (B.link i j h.le w, w.2.1, lower h.le w.2.2)
  exists_proj : ∀ j, ∀ w ∈ (B.unzip j).space, ∀ u, ∃ v, (w, v) ∈ (B.unzip j).tangents ∧
    Δ.proj j w *ᵥ u = ψ j w *ᵥ v
  proj : ∀ j, ∀ x ∈ (B.unzip j).tangents, Δ.proj j x.1 *ᵥ (ψ j x.1 *ᵥ x.2) = ψ j x.1 *ᵥ x.2
  map : ∀ j, ∀ x ∈ (B.unzip j).tangents, Δ.map j x.1 *ᵥ (ψ j x.1 *ᵥ x.2) = G.map j x
  deriv : ∀ i j (h : i < j), ∀ x ∈ (B.unzip j).tangents, x.1.2.2 ∈ face i j →
    ∀ L : (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip i).dim → ℝ),
      HasFDerivWithinAt (fun y => B.link i j h.le (y, x.1.2)) L
        {y | (y, x.1.2) ∈ (B.unzip j).space} x.1.1 →
          Δ.deriv i j x.1 *ᵥ (ψ j x.1 *ᵥ x.2) = ψ i (Δ.link i j x.1) *ᵥ L x.2

variable {G : B.SolidFraming} {ψ : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim →
  Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ}
  {Δ : FaceDiagram fun j : Fin (n + 1) => (P.prod (cube j)).Points (B.unzip j).dim}

/-- The link map of an unzip to itself. -/
theorem link_self (j : Fin (n + 1)) {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : w ∈ (B.unzip j).space) : (B.link j j le_rfl w, w.2.1, lower le_rfl w.2.2) = w :=
  Prod.ext (B.refl j w hw) rfl

/-- The link maps take tangent vectors to tangent vectors. -/
theorem link_mem_tangents {i j : Fin (n + 1)} (h : i ≤ j)
    {x : (P.prod (cube j)).Points (B.unzip j).dim × (Fin (B.unzip j).dim → ℝ)}
    (hx : x ∈ (B.unzip j).tangents) (hi : x.1.2.2 ∈ face i j)
    {L : (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip i).dim → ℝ)}
    (hL : HasFDerivWithinAt (fun y => B.link i j h (y, x.1.2)) L
      {y | (y, x.1.2) ∈ (B.unzip j).space} x.1.1) :
    ((B.link i j h x.1, x.1.2.1, lower h x.1.2.2), L x.2) ∈ (B.unzip i).tangents := by
  have hm : MapsTo (fun y => B.link i j h (y, x.1.2)) {y | (y, x.1.2) ∈ (B.unzip j).space}
      {y | (y, x.1.2.1, lower h x.1.2.2) ∈ (B.unzip i).space} := fun y hy =>
    (B.isLinkMap i j h).mapsTo (y, x.1.2) hy hi
  exact ⟨(B.isLinkMap i j h).mapsTo x.1 hx.1 hi,
    tangentConeAt_mono hm.image_subset (hL.mapsTo_tangent_cone hx.2)⟩

/-- A framing of the diagram gives straightened frames of the bundle. -/
theorem IsFaceDiagram.isStraight (hΔ : IsFaceDiagram G ψ Δ)
    {e : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ}
    {K : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → I → Matrix (Fin 3) (Fin 3) ℝ}
    {F : ∀ _ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → I →
      Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ j, Δ.IsFraming j (B.unzip j).space e K F) {D : B.FrameData}
    (hc : ∀ j, ContinuousOn (D.frame j) (B.unzip j).space)
    (hD : ∀ j, ∀ x ∈ (B.unzip j).tangents, D.frame j x.1 *ᵥ x.2 = e j x.1 *ᵥ (ψ j x.1 *ᵥ x.2))
    (hF : ∀ i j (h : i < j), ∀ w ∈ (B.unzip j).space, w.2.2 ∈ face i j →
      D.homotopy i j h.le w = F i j w)
    (h1 : ∀ j, ∀ w ∈ (B.unzip j).space, D.homotopy j j le_rfl w = 1)
    (hK : ∀ j, ∀ w ∈ (B.unzip j).space, D.straight j w = K j w) : D.IsStraight G univ where
  continuousOn_frame j := (hc j).mono fun w hw => hw.1
  injOn_frame j w hw _ v hv v' hv' hvv := by
    have h' := (hD j (w, v) ⟨hw, hv⟩).symm.trans (hvv.trans (hD j (w, v') ⟨hw, hv'⟩))
    exact (hΔ.isFraming j).injOn w hw hv hv' (Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 ((h j).det_pos w hw).ne'.isUnit) h')
  continuousOn_homotopy i j hij := by
    rcases hij.lt_or_eq with h' | rfl
    · refine (((h j).continuousOn_deriv i h').mono ?_).congr fun z hz =>
        congrFun (hF i j h' z.1 hz.1.1 hz.1.2.2) z.2
      exact prod_mono_left fun w hw => ⟨hw.1, (hΔ.mem_face i j h' w hw.1).2 hw.2.2⟩
    · exact (continuousOn_const (c := 1)).congr fun z hz => congrFun (h1 i z.1 hz.1.1) z.2
  homotopy_zero i j hij x hx _ hi L hL := by
    rcases hij.lt_or_eq with h' | rfl
    · have hx' := B.link_mem_tangents hij hx hi hL
      have e₁ := hΔ.link i j h' x.1 hx.1 hi
      have e₂ := (h j).deriv_zero i h' x.1 hx.1 ((hΔ.mem_face i j h' x.1 hx.1).2 hi)
      rw [← e₁] at hx' ⊢
      rw [hF i j h' x.1 hx.1 hi, hD j x hx, hD i _ hx', ← hΔ.deriv i j h' x hx hi L hL,
        Matrix.mulVec_mulVec, ← e₂, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hΔ.proj j x hx]
    · rw [link_self i hx.1, h1 i x.1 hx.1]
      refine (congrArg _ ?_).trans (Matrix.one_mulVec _).symm
      exact hL.unique_on ((hasFDerivWithinAt_id _ _).congr (fun y hy => B.refl i (y, x.1.2) hy)
        (B.refl i x.1 hx.1)) hx.2
  homotopy_one i j hij w hw _ hi := by
    rcases hij.lt_or_eq with h' | rfl
    · rw [hF i j h' w hw hi]
      exact (h j).deriv_one i h' w hw ((hΔ.mem_face i j h' w hw).2 hi)
    · exact congrFun (h1 i w hw) 1
  det_homotopy_pos i j hij w hw _ hi t ht := by
    rcases hij.lt_or_eq with h' | rfl
    · rw [hF i j h' w hw hi]
      exact (h j).det_deriv_pos i h' w hw ((hΔ.mem_face i j h' w hw).2 hi) t ht
    · rw [h1 i w hw]
      exact zero_lt_one.trans_eq Matrix.det_one.symm
  homotopy_refl j w hw _ t := congrFun (h1 j w hw) t
  homotopy_trans i j k hij hjk w hw _ hi hj t := by
    have hm : (B.link j k hjk w, w.2.1, lower hjk w.2.2) ∈ (B.unzip j).space :=
      (B.isLinkMap j k hjk).mapsTo w hw hj
    rcases hij.lt_or_eq with h' | rfl
    · rcases hjk.lt_or_eq with h'' | rfl
      · rw [hF j k h'' w hw hj, hF i k (h'.trans h'') w hw hi,
          hF i j h' _ hm (lower_mem_face hjk hi), ← hΔ.link j k h'' w hw hj]
        exact (h k).deriv_deriv i j h' h'' w hw ((hΔ.mem_face i k (h'.trans h'') w hw).2 hi)
          ((hΔ.mem_face j k h'' w hw).2 hj) t
      · rw [link_self j hw, h1 j w hw]
        exact mul_one _
    · rw [h1 i _ hm]
      exact one_mul _
  continuousOn_straight j := ((h j).continuousOn_map.mono (prod_mono_left fun w hw => hw.1)).congr
    fun z hz => congrFun (hK j z.1 hz.1.1) z.2
  straight_zero j x hx _ := by
    rw [hK j x.1 hx.1, hD j x hx, ← hΔ.proj j x hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      (h j).map_zero x.1 hx.1]
    exact hΔ.map j x hx
  straight_one j w hw _ := by
    rw [hK j w hw]
    exact (h j).map_one w hw
  det_straight_pos j w hw _ t ht := by
    rw [hK j w hw]
    exact (h j).det_map_pos w hw t ht
  straight_link i j hij w hw _ hi t := by
    have hm : (B.link i j hij w, w.2.1, lower hij w.2.2) ∈ (B.unzip i).space :=
      (B.isLinkMap i j hij).mapsTo w hw hi
    rcases hij.lt_or_eq with h' | rfl
    · rw [hF i j h' w hw hi, hK i _ hm, hK j w hw, ← hΔ.link i j h' w hw hi]
      exact (h j).map_deriv i h' w hw ((hΔ.mem_face i j h' w hw).2 hi) t
    · rw [link_self i hw, h1 i w hw]
      exact mul_one _

/-- Straightened frames over a set of parameters are a framing of the diagram there. -/
theorem IsFaceDiagram.exists_isFraming (hΔ : IsFaceDiagram G ψ Δ) {A : Set P.Point}
    {D : B.FrameData} (h : D.IsStraight G A) :
    ∃ e : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ j, Δ.IsFraming j (Δ.space j ∩ {w | w.2.1 ∈ A}) e D.straight
          fun i j w => if h : i < j then D.homotopy i j h.le w else 0) ∧
        ∀ j, ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A →
          D.frame j x.1 *ᵥ x.2 = e j x.1 *ᵥ (ψ j x.1 *ᵥ x.2) := by
  have hex (j : Fin (n + 1)) : ∃ e : (P.prod (cube j)).Points (B.unzip j).dim →
      Matrix (Fin 3) (Fin 3) ℝ, ContinuousOn e {w ∈ (B.unzip j).space | w.2.1 ∈ A} ∧
        (∀ w ∈ (B.unzip j).space, w.2.1 ∈ A → 0 < (e w).det) ∧
          ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A →
            D.frame j x.1 *ᵥ x.2 = e x.1 *ᵥ (ψ j x.1 *ᵥ x.2) := by
    obtain ⟨M, hM, hM'⟩ := (B.isManifold j).exists_transitionMatrix
      (C := {b : (P.prod (cube j)).Point | b.1 ∈ A})
      ((hΔ.isFraming j).continuousOn.mono fun w hw => hw.1) (h.continuousOn_frame j)
      (fun w hw _ => (hΔ.isFraming j).injOn w hw) (h.injOn_frame j)
    refine ⟨M, hM, fun w hw hwA => ?_, fun x hx hxA => ((hM' x.1 hx.1 hxA).2.1 x.2 hx.2).symm⟩
    -- the determinant is positive at the interior points of the strata, which are dense
    refine lt_of_le_of_ne ?_ (hM' w hw hwA).1.symm
    have hc : ContinuousWithinAt (fun z => (M z).det) {z ∈ (B.unzip j).space | z.2.1 = w.2.1 ∧
        z.2 ∈ overStratum P j ∧ (B.unzip j).tangent z =
          tangentConeAt ℝ {y | (y, z.2) ∈ (B.unzip j).space} z.1} w :=
      ((continuous_id.matrix_det.comp_continuousOn hM) w ⟨hw, hwA⟩).mono fun z hz =>
        ⟨hz.1, (congrArg (· ∈ A) hz.2.1).mpr hwA⟩
    refine closure_minimal ?_ isClosed_Ici
      (hc.mem_closure_image ((B.isManifold j).mem_closure hw))
    rintro _ ⟨z, ⟨hz, hzw, hzP, hzT⟩, rfl⟩
    have hzA : z.2.1 ∈ A := hzw ▸ hwA
    by_cases hu : (ψ j z *ᵥ ·) '' tangentConeAt ℝ {y | (y, z.2) ∈ (B.unzip j).space} z.1 = univ
    · have hm : D.straight j z 0 * M z = Δ.map j z := Matrix.ext_of_mulVec_single fun k => by
        obtain ⟨v, hv, hvk⟩ := hu.ge (mem_univ (Pi.single k 1))
        change ψ j z *ᵥ v = _ at hvk
        rw [← hvk, ← Matrix.mulVec_mulVec, (hM' z hz hzA).2.1 v hv, hΔ.map j (z, v) ⟨hz, hv⟩]
        exact h.straight_zero j (z, v) ⟨hz, hv⟩ hzA
      have hi : (Δ.map j z).det ≠ 0 := fun h0 => by
        obtain ⟨u, hu0, hu1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
        obtain ⟨v, hv, rfl⟩ := hu.ge (mem_univ u)
        obtain ⟨v', hv', h0'⟩ := hu.ge (mem_univ 0)
        have h1 := hΔ.map j (z, v) ⟨hz, hv⟩
        have h2 := hΔ.map j (z, v') ⟨hz, hv'⟩
        change ψ j z *ᵥ v' = 0 at h0'
        rw [h0', Matrix.mulVec_zero] at h2
        exact hu0 ((congrArg (ψ j z *ᵥ ·) (G.injOn j z hz hzP (hzT.ge hv) (hzT.ge hv')
          (h1.symm.trans (hu1.trans h2)))).trans h0')
      have hK : 0 ≤ (D.straight j z 0).det := by
        have hc : Continuous fun t : I => (D.straight j z t).det :=
          ((h.continuousOn_straight j).comp_continuous (.prodMk_right z) fun t =>
            ⟨⟨hz, hzA⟩, mem_univ t⟩).matrix_det
        have h0 : (0 : I) ∈ closure (Ioi 0) := by
          rw [closure_Ioi' ⟨1, zero_lt_one⟩]
          exact mem_Ici.2 le_rfl
        exact (isClosed_Ici.preimage hc).closure_subset_iff.2 (fun t ht =>
          (h.det_straight_pos j z hz hzA t ht).le) h0
      have hd := congrArg Matrix.det hm
      rw [Matrix.det_mul] at hd
      have := (Δ.det_map j z (hΔ.space j ▸ hz)).lt_of_ne' hi
      exact (pos_of_mul_pos_right (hd ▸ this) hK).le
    · exact ((hM' z hz hzA).2.2 hu).le
  choose e hec hed he using hex
  have hH {i j : Fin (n + 1)} (h : i < j) (w) :
      (if h : i < j then D.homotopy i j h.le w else 0) = D.homotopy i j h.le w := dif_pos h
  refine ⟨e, fun j => ?_, he⟩
  rw [hΔ.space]
  have hf : ∀ i < j, ∀ w ∈ (B.unzip j).space ∩ {w | w.2.1 ∈ A}, w ∈ Δ.face i j →
      w.2.2 ∈ face i j := fun i hi w hw hwi => (hΔ.mem_face i j hi w hw.1).1 hwi
  constructor
  · exact hec j
  · exact fun w hw => hed j w hw.1 hw.2
  · exact h.continuousOn_straight j
  · intro w hw
    refine Matrix.ext_of_mulVec_single fun k => ?_
    obtain ⟨v, hv, hvk⟩ := hΔ.exists_proj j w hw.1 (Pi.single k 1)
    have h₁ := Δ.map_mul j w (hΔ.space j ▸ hw.1)
    rw [← h₁, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvk,
      ← he j (w, v) hv hw.2, hΔ.map j (w, v) hv]
    exact h.straight_zero j (w, v) hv hw.2
  · exact fun w hw => h.straight_one j w hw.1 hw.2
  · exact fun w hw => h.det_straight_pos j w hw.1 hw.2
  · intro i hi
    refine ((h.continuousOn_homotopy i j hi.le).mono ?_).congr fun z hz => congrFun (hH hi z.1) z.2
    exact prod_mono_left fun w hw => ⟨hw.1.1, hw.1.2, hf i hi w hw.1 hw.2⟩
  · intro i hi w hw hwi
    have hwi' := hf i hi w hw hwi
    obtain ⟨L, hL, -⟩ := (B.isLinkMap i j hi.le).submersion w hw.1 hwi'
    refine Matrix.ext_of_mulVec_single fun k => ?_
    obtain ⟨v, hv, hvk⟩ := hΔ.exists_proj j w hw.1 (Pi.single k 1)
    have h₁ := Δ.deriv_mul i j hi w (hΔ.space j ▸ hw.1) hwi
    have h₂ := B.link_mem_tangents hi.le hv hwi' hL
    have h₃ := h.homotopy_zero i j hi.le (w, v) hv hw.2 hwi' L hL
    rw [hH hi, ← h₁, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hvk, ← he j (w, v) hv hw.2, hΔ.deriv i j hi (w, v) hv hwi' L hL,
      hΔ.link i j hi w hw.1 hwi', ← h₃]
    exact he i _ h₂ hw.2
  · intro i hi w hw hwi
    rw [hH hi]
    exact h.homotopy_one i j hi.le w hw.1 hw.2 (hf i hi w hw hwi)
  · intro i hi w hw hwi t ht
    rw [hH hi]
    exact h.det_homotopy_pos i j hi.le w hw.1 hw.2 (hf i hi w hw hwi) t ht
  · intro i hi w hw hwi t
    rw [hH hi, hΔ.link i j hi w hw.1 (hf i hi w hw hwi)]
    exact h.straight_link i j hi.le w hw.1 hw.2 (hf i hi w hw hwi) t
  · intro i k hik hk w hw hwi hwk t
    rw [hH hik, hH hk, hH (hik.trans hk), hΔ.link k j hk w hw.1 (hf k hk w hw hwk)]
    exact h.homotopy_trans i k j hik.le hk.le w hw.1 hw.2 (hf i (hik.trans hk) w hw hwi)
      (hf k hk w hw hwk) t

/-- **Straightened frames extend** from a closed set of parameters. -/
theorem IsFaceDiagram.exists_isStraight (hΔ : IsFaceDiagram G ψ Δ) {A : Set P.Point}
    (hA : IsClosed A) {D : B.FrameData} (hD : D.IsStraight G A) :
    ∃ D' : B.FrameData, D'.IsStraight G univ ∧
      ∀ j, ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A → D'.frame j w = D.frame j w ∧
        D'.straight j w = D.straight j w ∧ ∀ (i : Fin (n + 1)) (h : i ≤ j), w.2.2 ∈ face i j →
          D'.homotopy i j h w = D.homotopy i j h w := by
  classical
  have (j : Fin (n + 1)) : MetrizableSpace (P.prod (cube j)).Point :=
    (Function.LeftInverse.isEmbedding (P.prod (cube j)).retract_vec
      (P.prod (cube j)).continuous_retract (P.prod (cube j)).continuous_vec).metrizableSpace
  obtain ⟨e, he, heD⟩ := hΔ.exists_isFraming hD
  obtain ⟨e', K, F, h, hag⟩ := Δ.exists_isFraming (A := fun j => {w | w.2.1 ∈ A})
    (fun j => hA.preimage (by fun_prop)) (fun i j hij w hw hwA hwi => by
      rw [hΔ.space] at hw
      rw [mem_ofPred, hΔ.link i j hij w hw ((hΔ.mem_face i j hij w hw).1 hwi)]
      exact hwA) he
  simp only [hΔ.space] at h hag
  have hT (j : Fin (n + 1)) := (B.unzip j).isTangentMap_indicator (M := fun w => e' j w * ψ j w)
    ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      ((h j).continuousOn.prodMk (hΔ.isFraming j).continuousOn))
  have hfr (j : Fin (n + 1)) := (B.isManifold j).exists_matrix_extension (hT j)
    (S := {w | w.2.1 ∈ A}) (hA.preimage (by fun_prop)) (hD.continuousOn_frame j)
      fun x hx hxA => by
        rw [heD j x hx hxA, indicator_of_mem hx, (hag j x.1 ⟨hx.1, hxA⟩).1, Matrix.mulVec_mulVec]
  choose R hR hRA hRe using hfr
  let D' : B.FrameData :=
    { frame := R
      homotopy := fun i j _ w => if i = j then 1 else F i j w
      straight := K }
  refine ⟨D', hΔ.isStraight h (D := D') hR (fun j x hx => ?_) (fun i j hij w _ _ => if_neg hij.ne)
    (fun j w _ => if_pos rfl) fun _ _ _ => rfl, fun j w hw hwA => ⟨hRA j w hw hwA,
      (hag j w ⟨hw, hwA⟩).2.1, fun i hij hi => ?_⟩⟩
  · exact (hRe j x hx).trans ((indicator_of_mem hx _).trans (Matrix.mulVec_mulVec ..).symm)
  · rcases hij.lt_or_eq with h' | rfl
    · exact (if_neg h'.ne).trans (((hag j w ⟨hw, hwA⟩).2.2 i h'
        ((hΔ.mem_face i j h' w hw).2 hi)).trans (dif_pos h'))
    · exact (if_pos rfl).trans (funext fun t => (hD.homotopy_refl i w hw hwA t).symm)

end WalledBundle

end HigherFusion

end
