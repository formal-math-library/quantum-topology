/-
The sign of the border at the spliced sections of the last end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.LastPieces
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.LastValue
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.Proofs.FirstSign

/-!
# The law at the last end

A rigid rectangle and a regular disc of index one at its last end are spliced to rectangles whose
border by the height column and the form at the point of the disc has minus the sign `κ` of gluing
the potentials times the signs of the rectangle and of the orbit of the disc.  The gauge of the
disc starts where that of the rectangle stops, so no piece is turned (Ozsváth and Szabó, proof of
Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_last_cut_value`: the sign at the glued cuts.
* `FloerTheory.RectangleSigns.hasVertexSign_last`: **the law at the last end**.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.Punctured
open FloerAnalysis.Continuation (evalBorder)
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {W' : Type*} [MetricSpace W'] {f₀ : SymmetricProductSpace D.Surface D.d → W'}
  (hemb : Topology.IsEmbedding f₀)
  {v₀ w₀ : D.Generator i o} {x y z : SymmetricProductSpace D.Surface D.d}
  (hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))
  (hy : y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))
  (hz : z ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o))
  {M M₀ : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z w₀.1 M)
  (hS₀ : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v₀.1 M₀)
  (hM₀ : ∀ q ∈ M₀, 1 / 5 ≤ q.1)
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ M₀)
  (hq₅ : 1 / 5 < q.1)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {s : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
  (hsys : IsSignSystem s) (hins : IsNormalised s)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
  {κ : ℤ}
  (hκ : ∀ (k m : ℤ) (H : ℝ) (hH : 1 / 5 ≤ H), IsVertexSign 1 hH
    (F.angles x y z v₀.1 k) (F.angles x y z w₀.1 m)
    (shiftEnd k (F.acd.ac.angle v₀.1)) (shiftEnd m (F.acd.ac.angle w₀.1))
    (s (shiftEnd k (F.acd.ac.angle v₀.1)) (shiftEnd m (F.acd.ac.angle w₀.1)))
    (sgn (F.angles x y z v₀.1 k) H hH) (sgn (F.angles x y z w₀.1 m) H hH) κ)
  {φu : D.DiscClass v₀ w₀}
  (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φu 1)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve o)) v₀.1 w₀.1 φu)
  (hreg : TR.IsRegularDisc 4 (P 3) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o)) v₀.1
    w₀.1 u)
  {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve o)) v₀.1 w₀.1 φu) (huO : u ∈ O)
  {ε₁ ε₂ : ℤ}
  (hε₁ : rigidRectangleSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J
    (rectangleOrientation J F sgn x y z v₀.1) q = ε₁)
  (hε₂ : (orientationOfSigns hsys hins hF.2.1.2.2
      fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData i o hio) hJ :
      CoherentOrientation {Q : D.PathOn | (Δ.pairData i o hio).IsPath Q}
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o))).diskSign
      (x := v₀) (y := w₀) (P 3) φu O = ε₂)

include Δ hij hjl hlo hio hP hJ hemb hx hy hz hS hS₀ hM₀ hq hF hsys hins hsgn hκ hμ hu hreg hO
  huO hε₁ hε₂ in
/-- **The sign at the glued cuts.** -/
theorem exists_last_cut_value :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
    ∀ {h c₀ ρ R : ℝ} (hh : 1 / 5 ≤ h)
      {Φ : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
      {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
      {V : Bool → Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
      {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
      {C : Bool → Finset ℝ} {hC : ∀ b, IsSpaced (C b)} {m : Bool → ℕ}
      {P' : ∀ b, PuncturedPiece (CR.realSubspace D.d) (hC b) 4 (Fin (m b) → ℝ)} {p₀ : ℝ × ℝ}
      {ℓ : (Fin D.d → ℂ) →L[ℝ] ℝ},
      IsVertexData false (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v₀.1 w₀.1 q u J (P 3)
        h c₀ ρ R Φ Ψ V W P' p₀ ℓ →
      ∃ ξ₀ : RectangleW D.d hh, rep ξ₀ = rep (P' false).sol ∧ IsDecayingSection hh ρ ξ₀ ∧
      ∃ η > 0, ∃ N₀ : ℝ, ∀ n ≥ N₀, ∀ η₁ : RectangleW D.d hh, IsDecayingSection hh ρ η₁ →
        rep η₁ = cutField n (rep (P' false).sol) → ‖η₁ - ξ₀‖ ≤ η →
        Continuation.IsDecayingSection ρ (cutField n (rep (P' true).sol)) →
        ∀ (colb : RectangleE D.d h) (w₁ : ℝ),
          ‖colb - heightLinearization J hh (Φ false) c₀ ξ₀ (1, 0)‖ ≤ η →
          (∀ᵐ e ∂puncturedMeasure ({0, h} : Finset ℝ), w₁ < |e.2| → colb e = 0) →
          (∀ᶠ T in atTop, ∃ ξT : RectangleW D.d hh, IsDecayingSection hh ρ ξT ∧
            rep ξT = glueEnd T (cutField n (rep (P' false).sol))
              (cutField n (rep (P' true).sol))) →
          ∀ᶠ T in atTop, ∀ ξT : RectangleW D.d hh, IsDecayingSection hh ρ ξT →
            rep ξT = glueEnd T (cutField n (rep (P' false).sol))
              (cutField n (rep (P' true).sol)) →
            IsRectangleFraming ⟨1, 1, fun _ => colb,
                fun e _ => (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T false)))) e,
                fun _ _ => 0⟩ (sliceLinearization J hh (glueVertex false T Φ) c₀ ξT) →
            rectangleOrientation J F sgn x y z w₀.1 h hh (glueVertex false T Φ) c₀ ξT
              ⟨1, 1, fun _ => colb,
                fun e _ => (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T false)))) e,
                fun _ _ => 0⟩ = -(κ * (ε₁ * ε₂)) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
  intro h c₀ ρ R hh Φ Ψ V W C hC m P' p₀ ℓ H
  have hv := v₀.2
  have hw := w₀.2
  have hc₁ : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v₀.1 (Φ false) (Ψ false)
      (V false) (W false) ρ R := H.joined.rectangle
  have hc₂ : TR.IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o)) v₀.1 w₀.1
      (Φ true) (Ψ true) (V true) (W true) ρ R := H.joined.disc
  have hc₀ := H.abs_lt
  have hH : 1 / 5 ≤ h + c₀ := H.height_eq ▸ hM₀ q hq
  obtain ⟨-, hsec, hzero, hbij⟩ := H.bijective_sol (by norm_num) (by norm_num)
  obtain ⟨ξ₀, hξ₀, hξd, η, hη, hV4⟩ := exists_rigid_column Δ hij hjl hlo hio hP hJ
    (x₀ := ⟨x, hx⟩) hy hz hv hS₀ hM₀ hq hF hsgn hε₁ hh hc₁ H.height_eq hc₀ H.punctures hsec hzero
    hbij
  refine ⟨ξ₀, hξ₀, hξd, ?_⟩
  have hK : (Δ.pairData i o hio).IsPath (P 3) := hP 3
  have hSJ := isStraightJoining_const (Δ.pairData i o hio).toNearlySymmetricData hK 0
  obtain ⟨Na, hNa⟩ := exists_cut_disc_sign_of_isRegularDisc Δ hio two_lt_four four_ne_top
    (𝒥 := {Q : D.PathOn | (Δ.pairData i o hio).IsPath Q}) (fun _ h => h) hF.2.1.2.2
    (orientationOfSigns hsys hins hF.2.1.2.2
      fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData i o hio) hJ)
    hK hμ hu hreg hO huO hemb H hc₂ 1 one_pos
  obtain ⟨Nb, hNb⟩ := exists_discPieceData Δ hio two_lt_four four_ne_top hsys hins hF.2.1.2.2 hK hμ
    hu hreg hO huO hemb H hc₂
  refine ⟨η, hη, max Na Nb, fun n hn η₁ hη₁ hrep₁ hnear hf₂ colb w₁ hcol hcolz hex => ?_⟩
  obtain ⟨hf₁, hG₁⟩ := hV4 colb hcol η₁ hη₁ hnear
  obtain ⟨-, -, -, -, -, -, hover, -⟩ :=
    hNa n ((le_max_left _ _).trans hn) (cutField n (rep (P' true).sol)) fun _ _ => rfl
  have h₁z : ∀ p : ℝ × ℝ, n + 1 ≤ |p.2| → rep η₁ p = 0 := fun p hp => by
    rw [hrep₁, cutField_eq_zero _ hp]
  have h₂z : ∀ p : ℝ × ℝ, n + 1 ≤ |p.2| →
      cutField n (rep (P' true).sol) p = 0 := fun p hp => cutField_eq_zero _ hp
  have hnR : n + 1 < max (n + 2) (max R (3 * h) + 1) :=
    (by linarith : n + 1 < n + 2).trans_le (le_max_left _ _)
  have hRR : R + 1 ≤ max (n + 2) (max R (3 * h) + 1) :=
    le_trans (by linarith [le_max_left R (3 * h)]) (le_max_right _ _)
  obtain ⟨k, k₂, G, G₂, MM, hG, hG₂, hst, hMM, hov, hread, hglue⟩ :=
    exists_last_pieces Δ hP hJ hio hF hc₀ hH H.joined hSJ hη₁ hf₂ h₁z h₂z hover hnR
      (le_max_right _ _)
  obtain ⟨L₂, o₂, hK₂, hL₂, hR₂, hc₂', hL₀, hpot, ho₂, hs₂, hf₂', he₂⟩ :=
    hNb n ((le_max_right _ _).trans hn) (cutField n (rep (P' true).sol)) (fun _ _ => rfl) _ hnR
      hRR k k₂ G₂ MM hG₂ hst
  simp only [shiftEnd_shiftEnd, add_comm k₂ k] at hpot hs₂
  simp only [cond_false, one_mul] at he₂
  obtain ⟨hfr, -⟩ := hG.column_framed Δ hP hJ hS₀ hc₁ (sgn := sgn) hη₁ hF hf₁
  have heq := hG₁ k G hG
  rw [← moveFields_bandBack_eq_symm (hh := hh) hG.abs_lt hG.le_height] at hfr heq
  have hK₁ := (hG.framed Δ hP hJ hS₀ hc₁ hη₁ hF).1
  have hφ₁ := FramedQuadruple.isGenericEnds_angles F hx hy hz hv k
  have hφ := FramedQuadruple.isGenericEnds_angles F hx hy hz hw (k + k₂)
  have : Nonempty (RectangleW D.d hh) := ⟨0⟩
  obtain ⟨ξc, hξc⟩ : ∃ ξc : ℝ → RectangleW D.d hh, ∀ T, (∃ ξ : RectangleW D.d hh,
      IsDecayingSection hh ρ ξ ∧ rep ξ = glueEnd T (cutField n (rep (P' false).sol))
        (cutField n (rep (P' true).sol))) →
      IsDecayingSection hh ρ (ξc T) ∧ rep (ξc T) = glueEnd T (cutField n (rep (P' false).sol))
        (cutField n (rep (P' true).sol)) := by
    exact ⟨fun T => Classical.epsilon _, fun T hT => Classical.epsilon_spec hT⟩
  have key := exists_value_glueEnd Δ hP hJ hS hF (k := k + k₂) hφ (hsgn _ hφ) hc₀ hH
    (φm := shiftEnd k (F.acd.ac.angle v₀.1)) (φp := shiftEnd (k + k₂) (F.acd.ac.angle w₀.1))
    (G₁ := G) (G₂ := G₂) (colb := colb) (w₁ := w₁)
    (L₂ := L₂) (o₂ := o₂) (p₀ := p₀) (ℓ := ℓ) (ε₁ := ε₁) (ε₂ := ε₂) (κ := κ) (M := MM) (ρ := ρ)
    (ΦT := fun T => glueVertex false T Φ) (ξT := ξc)
    (K₂ := fun a => lead (gaugedRep (stillRep (Continuation.memberRep (Φ true) (fun _ => P 3)
      (cutField n (rep (P' true).sol))) (max (n + 2) (max R (3 * h) + 1))) (P 3) G₂)
      (Scaling.scaledPath (fun _ _ => a.1) (P 3)) a.2)
    (B₂ := (gaugedRep (stillRep (Continuation.memberRep (Φ true) (fun _ => P 3)
      (cutField n (rep (P' true).sol))) (max (n + 2) (max R (3 * h) + 1))) (P 3) G₂).potential)
    (D₂ := scalingOperator (gaugedRep (stillRep (Continuation.memberRep (Φ true) (fun _ => P 3)
      (cutField n (rep (P' true).sol))) (max (n + 2) (max R (3 * h) + 1))) (P 3) G₂) (P 3))
    hφ₁ ((hsgn _ hφ₁).model _ hH) (hκ k (k + k₂) (h + c₀) hH) hK₁ hG.invertible hMM hov hcolz hfr
    heq hK₂ hL₂ hR₂ hc₂' ho₂ hpot hL₀ hs₂ H.point hf₂' (he₂.trans hε₂) ?_ ?_
  · filter_upwards [key, hex, hread, eventually_ge_atTop (|h| + R + 1)]
      with T hT hexT hrd hTR ξT hξT hrepT hfrT
    obtain ⟨hdT, hrT⟩ := hξc T hexT
    obtain rfl : ξT = ξc T :=
      punctured_eq_of_rep_eq (by norm_num) (by norm_num) (hrepT.trans hrT.symm)
    have hgr := hrd _ hdT (by rw [hrT, hrep₁])
    rw [hgr.rectangleOrientation_eq Δ hP hJ hS hF (H.joined.isRectangleChart_glue hTR) hdT
      (fun k => hsgn _ (FramedQuadruple.isGenericEnds_angles F hx hy hz hw k))
      (fun k => FramedQuadruple.isGenericEnds_angles F hx hy hz hw k) hfrT]
    exact hT hgr
  · filter_upwards [hex, hread, eventually_ge_atTop (|h| + R + 1)] with T hexT hrd hTR
    obtain ⟨hdT, hrT⟩ := hξc T hexT
    exact ⟨_, _, _, _, H.joined.isRectangleChart_glue hTR, hdT,
      hrd _ hdT (by rw [hrT, hrep₁])⟩
  · intro e he
    filter_upwards [hglue e he, hex] with T hgl hexT
    exact hgl _ (by rw [(hξc T hexT).2, hrep₁])

include Δ hij hjl hlo hio hP hJ hemb hx hy hz hS hS₀ hM₀ hq hq₅ hF hsys hins hsgn hκ hμ hu hreg
  hO huO hε₁ hε₂ in
/-- **The law at the last end**: the sign of the border at the spliced sections is minus `κ`
times the signs of the rectangle and of the orbit of the disc. -/
theorem hasVertexSign_last :
    HasVertexSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) false x y z v₀.1 w₀.1 q u J (P 3)
      hemb M (rectangleOrientation J F sgn x y z w₀.1) (κ * (ε₁ * ε₂)) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
  intro h c₀ ρ R hh Φ Ψ V W C hC hC₀ m P' p₀ ℓ H
  have hpos : 1 / 5 < h + c₀ := H.height_eq ▸ hq₅
  have hρ := H.joined.rectangle.radius_pos
  have hw := w₀.2
  have hφ := fun k => FramedQuadruple.isGenericEnds_angles F hx hy hz hw k
  have hK : (Δ.pairData i o hio).IsPath (P 3) := hP 3
  have hdisc := exists_bijective_eval_of_isRegularDisc Δ hio two_lt_four four_ne_top hK hμ hu hreg
    hemb H H.joined.disc
  have hdec₂ : Continuation.IsDecayingSection ρ (rep (P' true).sol) := by
    obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs (Δ.pairData i o hio) v₀ w₀ ⟨P 3, hK⟩ u
      (TR.mem_moduliSpace_iff_isDisc.1 hu).1
    exact H.isDecayingSection_disc (a := v₀) (b := w₀) H.joined.disc hsm hends
  obtain ⟨ξ₀, hξ₀, hdec₁, η, hη, N₀, hval⟩ := exists_last_cut_value Δ hij hjl hlo hio hP hJ hemb
    hx hy hz hS hS₀ hM₀ hq hF hsys hins hsgn hκ hμ hu hreg hO huO hε₁ hε₂ hh H
  obtain ⟨colb, w₁, δ₁, hδ₁, hnear, hzero, hspl⟩ := exists_spliced_framing Δ hP hJ hemb
    (k := false) hS hF (fun k => hsgn _ (hφ k)) hφ hio hh hpos hC₀ H hdisc ξ₀ hξ₀ η hη
  obtain ⟨Nc, hNc⟩ := exists_cut_vertex P' hh H.punctures hC₀ hξ₀ hdec₁ hdec₂ hρ
    (lt_min hη hδ₁)
  obtain ⟨hn, hcuts, ⟨η₁, hrep₁, hd₁⟩, hd₂, hT⟩ := hNc (max N₀ Nc) (le_max_right _ _)
  have hdist : ‖η₁ - ξ₀‖ ≤ η := by
    obtain ⟨η', hrep', hle'⟩ := hcuts false
    rw [norm_sub_eq_of_rep_eq two_lt_four four_ne_top H.punctures
      (hrep₁.trans hrep'.symm) hξ₀]
    exact hle'.trans (min_le_left _ _)
  obtain ⟨Kf, hKf, hfrn⟩ := exists_norm_frameSections_le (d := D.d) (p := 4) (hC := hC) hC₀
  have hex : ∀ᶠ T in atTop, ∃ ξT : RectangleW D.d hh, IsDecayingSection hh ρ ξT ∧
      rep ξT = glueEnd T (cutField (max N₀ Nc) (rep (P' false).sol))
        (cutField (max N₀ Nc) (rep (P' true).sol)) := by
    filter_upwards [hT, eventually_isLongNeck C] with T hT hL
    obtain ⟨ξ, ξ', he, hrep, -, hd⟩ := hT hL
    exact ⟨ξ', hd, he.trans hrep⟩
  have hv' := hval (max N₀ Nc) (le_max_left _ _) η₁ hd₁ hrep₁ hdist hd₂ colb w₁ hnear hzero hex
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hspl.and (hT.and (hv'.and (eventually_ge_atTop (|h| + R + 1)))))
  refine ⟨min (min (δ₁ / (Kf + 1)) δ₁) (h + c₀ - 1 / 5),
    lt_min (lt_min (by positivity) hδ₁) (sub_pos.2 hpos), T₀,
    fun T hT' hL mb ζ ξ hm hζ hξ hr => ?_⟩
  obtain ⟨hsp, hcut, hvT, hTR⟩ := hT₀ T (le_of_lt hT')
  obtain ⟨ξc, ξc', hec, hrepc, hdistc, hdc⟩ := hcut hL
  have hH : 1 / 5 ≤ h + (mb.1.1 - h) := by
    have := (_root_.abs_le.1 (hm.trans (min_le_right _ _))).1
    linarith
  obtain ⟨V', W'', ρ', R', -, -, hξd⟩ :=
    hS.isDecayingSection Δ hij hjl hlo hio hP hJ mb.2 hr hH
  have hδ : |mb.1.1 - h - c₀| ≤ δ₁ := by
    rw [sub_sub]
    exact hm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hζ' : ‖frameSections hC hC₀ hL (gluedSection P' hL + ζ) -
      frameSections hC hC₀ hL (gluedSection P' hL)‖ ≤ δ₁ := by
    rw [← map_sub, add_sub_cancel_left]
    refine (hfrn T hL ζ).1.trans ((mul_le_mul_of_nonneg_left
      (hζ.trans ((min_le_left _ _).trans (min_le_left _ _))) hKf).trans ?_)
    rw [mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨hfr, hfr', heq⟩ := hsp hL (mb.1.1 - h) c₀ _ ξc ξ ξc' hδ (by simpa using hδ₁.le) hζ'
    (hdistc.trans (min_le_right _ _)) hξ hec hξd hdc
  exact ⟨hfr, heq.trans (hvT ξc' hdc (hec.trans hrepc) hfr')⟩

end FloerTheory.RectangleSigns

end
