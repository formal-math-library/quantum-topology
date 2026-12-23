import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.FrameAttains
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.LongitudeSystem
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralBounds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralMember
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.TurnStructures
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Twisted.Proofs.TraceFillings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Twisted.Proofs.TwistOrders
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Twisted.Proofs.TwistedFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Definite
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Rise
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.ModTwoTerm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.SurfaceSign
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.Proofs.MemberValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameTurn
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.MemberNumber
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.FramingCard

/-!
# The traces of very negative twists

For a knot in a rational homology sphere with a tube, every very negative framing gives a trace to
a rational homology sphere that is negative definite and on which both correction terms are
attained: one turn of a twisted frame of the knot, the structures of the trace that its members
carry and the spiral triangles of every structure of the incoming end (after Ozsváth and Szabó,
2003, Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_attainingTraces`: the traces.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Manifold3 Manifold3.TunnelFilling HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding
  FloerAnalysis.Diag AlgebraicTopology SingularSimplex

open FloerTheory.NegativeDefinite.TraceSquare
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare FloerTheory.NegativeDefinite.SpinC
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC FloerTheory.CorrectionTerm
  HeegaardFloer.CurveFamily

open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

/-- **Very negative traces attain the correction terms.** -/
theorem exists_attainingTraces
    (hint : ∀ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → HasIntegralTowers M)
    {δ : CorrectionTermFamily}
    (hδ : δ ∈ ({integralCorrectionTerms, modTwoCorrectionTerms} : Set CorrectionTermFamily))
    (N : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) N.carrier 1) (T : Knot.Tube K)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier) (hT : T.PreservesOrientation N.orientation) :
    ∃ B : ℤ, ∀ n < B,
      ∃ (N' : BordismB.ClosedOrientedManifold 3) (ψ : N.carrier → N'.carrier)
        (V : BordismB N N') (F : BordismB.AdaptedMorseFunction V) (d : ℝ)
        (Z : V.carrier → EuclideanSpace ℝ (Fin 4)) (L : ℝ × N.carrier → V.carrier)
        (e : ℂ × ℂ → V.carrier) (r : ℝ),
        Trace.IsTraceFlow ((Trace.twist T n).circleTube 0) ψ V F d Z L e r ∧
        IsRationalHomologySphere (𝓡 3) N'.carrier ∧
          IsNegativeDefinite V.orientation ∧ Attains δ V := by
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  obtain ⟨aT, haT⟩ := Trace.exists_twistFraming hN hT
  obtain ⟨B₁, hB₁⟩ := Trace.exists_definite_trace hN T hT
  obtain ⟨B₂, hB₂⟩ := Trace.exists_order_lt hN T hT
  obtain ⟨t, φT, X, _, _, _, _, _, oX, htw⟩ := exists_twistedFrames (oY := N.orientation) hT
  obtain ⟨CT, S₀, _, _, _, _, _, _, oS₀, Φ₀, a₀, θ₀, R, F, htw⟩ := htw
  obtain ⟨W₀, c, L₀, k, circ, gam, htw⟩ := htw
  obtain ⟨ht, hφT, hHT, hCT, hoS₀, hΦ₀, hS₀, hcoordT, htw⟩ := htw
  obtain ⟨hFR, hαT, hauxT, hW₀, hW₀r, hcr, hL₀, hsquare, hstrands⟩ := htw
  -- the thresholds of the frame
  obtain ⟨f, μ, W₁, W₂, W, w₀', b₀', Cb, hbd⟩ := exists_spiralBounds F
    (isTransversePair_coreLongitude F)
    (det_coreLongitude_ne_zero hcoordT hCT hT hφT hHT hoS₀ hΦ₀ hαT hN) hW₀ hcr hsquare
    fun W' hW' hWW' => (hstrands W' hW' hWW').1
  obtain ⟨Us, Vs, La, Bl, Wit, hμ, hw₀, hwb₀, hbW, hWW₂, hWW₁, hWW, hW₂r, hW₂0, hbd⟩ := hbd
  obtain ⟨hWit, hsep, hW₁, hW₁r, hUc, hUe, hUp, hUb, hVc, hVe, hVb, hbd⟩ := hbd
  obtain ⟨hUV, hLa, hBl, hCb, hgam, hgam0, hbounds⟩ := hbd
  have hW : 0 < W := hw₀.trans (hwb₀.trans hbW)
  obtain ⟨hstrand, huniq, N₀, hN₀⟩ := hstrands W hW hWW
  obtain ⟨N₁, hN₁⟩ := hbounds 2
  refine ⟨min (min B₁ B₂) (min ⌊aT⌋ (-(max N₀ N₁ : ℕ) - 1)), fun n hn => ?_⟩
  simp only [lt_min_iff] at hn
  obtain ⟨⟨hn₁, hn₂⟩, hn₃, hn₄⟩ := hn
  have hturns := hN₁ (n + 1) (by omega)
  obtain ⟨N', ψ, V, FV, d, Z, L, e, r, hsur, hflow, hN', hneg, -⟩ := hB₁ n hn₁
  refine ⟨N', ψ, V, FV, d, Z, L, e, r, hflow, hN', hneg, ?_⟩
  obtain ⟨-, hlt⟩ := hB₂ n hn₂ N' hsur
  have hpos : 0 < aT - n :=
    sub_pos.2 (lt_of_lt_of_le (Int.cast_lt.2 hn₃) (Int.floor_le aT))
  have : ConnectedSpace N'.carrier := hN'.2.2.2.2.1
  have : Nonempty N'.carrier := ConnectedSpace.toNonempty
  -- the third manifold with the twisted frame
  obtain ⟨Y, hYT⟩ := exists_closed_isOrientedDehnSurgery N T hT
    (p := fun _ => n + 1) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨hY, hcard⟩ := natCard_vectorFieldClass_add_of_twist hN hN' hT hpos.le
    (fun φ hφ y l m hl hm => haT n 1 one_pos φ hφ y l m
      (fun s => by rw [hl s, Complex.ofReal_one])
      fun s => by rw [hm s, Complex.ofReal_one, one_mul]) hsur hYT hlt
  have : ConnectedSpace Y.carrier := hY.2.2.2.2.1
  obtain ⟨K', T', φ, C, a₁, θ₁, R₁, G, hT', ⟨E, γT, hE, hγT, hγTp, hEh⟩, -, hφ, hH, hC, hcoord,
    hGR, hα, haux, hlow, hband, hGW, htor, hbase, hann⟩ :=
    hN₀ (n + 1) (by omega) Y.carrier Y.orientation hYT
  -- the trace over it
  obtain ⟨U, _, _, _, _, _, ι, φU, XU, b, p, κ, htf⟩ :=
    exists_traceFillings hflow hT E hE hγT hγTp hEh
  obtain ⟨κ', oU, Cc, Cc', hsad, Fs, T₁, F₀, F₁, htf⟩ := htf
  obtain ⟨hlow₁, hT₁, hTS, hW', h₁, hframe, hcore₀, hcore₁, he₁, himg, hmer⟩ := htf
  have haF := hframe _ (haT n)
  have hframing := fun g hg => apply_longitude_eq_of_tube hTS haF (g := g) hg
  have hcount := framing_mul_natCard hN hN' h₁ hT₁ hpos haF
  obtain ⟨γ, hγ⟩ := exists_outLoop hW'
  obtain ⟨A, hA, hAb⟩ := exists_cylinderChain hW' γ fun u _ => hγ u
  have hb₂ := finrank_secondCohomology_eq_one hW' hN
  -- one turn
  obtain ⟨S, _, _, _, _, _, _, oS, Φ, e₁, hpos₁, w, h, hturn⟩ :=
    exists_turnAtFrame (a := 2) (m := 1) hT' hφ hH hC hoS₀ hΦ₀ hcoord hGR hα haux F₀ F₁
      (Filling.meridian (oY := Y.orientation) hT') hN (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨hΦe, hoS, hΦ, hcoord', hαD, haux'⟩, hS, Q, Kc, circ', lo, up, ch, q, z, hall⟩ := hturn
  have hma : 1 < 2 := by norm_num
  have ha : 0 < 2 := by norm_num
  obtain ⟨ε, hε, hε', ⟨hεW, hwidth⟩, hε20, hεw, hflat, hs, hc, Δ, O, g, H, HT, hadm, hmarked, hsp,
    hd⟩ := hall (eventually_spiralWidth (F := h.frame ha hma.le) (Q := Q) (K := Kc) (circ := circ')
      (lo := lo) (hi := up) (ch := ch) (q := q) (hW.trans hWW₂))
  suffices hboth : Attains integralCorrectionTerms V ∧ Attains modTwoCorrectionTerms V by
    rcases hδ with rfl | rfl
    exacts [hboth.1, hboth.2]
  obtain ⟨FM⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace N.orientation
  obtain ⟨FN⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace N'.orientation
  obtain ⟨τ₀, hτ₀, hsign⟩ := SpinC.exists_sign_fillingSurface F₀ FM.isFrame hφ hC Φ
  obtain ⟨τ, rfl⟩ : IsUnit τ₀ := Int.isUnit_iff.2 hτ₀
  obtain ⟨g₄⟩ : Nonempty (SpinC.Metric4 V.carrier) :=
    FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
  let ιM : C(S, N.carrier) :=
    ⟨F₀.extend ∘ level C ∘ Φ, (hd 1 hma.le).2.1.complexStructure.isEmbedding.continuous⟩
  have hoff : ∀ x, ιM x ∉ (traceModelOfFlow hsad FM FN).core := fun x =>
    (surface_traceModelOfFlow hsad FM FN F₀ F₁ hcore₀ he₁ (hC.mem_complement (Φ x, 0))).1
  let H₁ := h.frame ha hma.le
  obtain ⟨hT₃, -, -, -⟩ := frame_triples (F := H₁) (G := H₁) rfl rfl rfl rfl (hs 1 hma.le)
    (by linarith) (show ε ≤ w / 2 by linarith) hS hc
  -- what a member carries
  let Good : ∀ x v : SymmetricProductSpace S (t + 1),
      TriangleClass (torus (range ∘ H₁.lower)) (torus (range ∘ H₁.meridianSystem))
        (torus (range ∘ H₁.middleSystem hε hε')) x (H₁.topFirst ε) v → Prop := fun x v ψ =>
    ∃ (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S (t + 1)))
      (hu : IsWhitneyTriangle (HeegaardFloer.torus (range ∘ H₁.lower))
        (HeegaardFloer.torus (range ∘ H₁.meridianSystem))
        (HeegaardFloer.torus (range ∘ H₁.middleSystem hε hε')) x (H₁.topFirst ε) v u)
      (vb vc : Fin (t + 1) → ℝ → ℝ) (i : Equiv.Perm (Fin (t + 1)))
      (α β φ₁ φ₁' u₀ u₁ w₀ w₁ wc : Fin (t + 1) → ℝ),
      ψ = Quot.mk _ ⟨u, hu⟩ ∧
      IsBoundaryLift (H₁.middleSystem hε hε') u (π / 2) π vc ∧
      IsBoundaryLift H₁.meridianSystem u π (3 * π / 2) vb ∧
      (∀ k, |β k - α k| < 2 * π) ∧
      (∀ (l : Fin t), ∀ r ∈ uIcc (α l.castSucc) (β l.castSucc),
        H₁.lower (i l.castSucc) (Circle.exp r) ∈
          (G.transport e₁ hpos₁).band l '' {q | |q.2| < 1}) ∧
      (∀ l, ∀ r ∈ uIcc (α (Fin.last t)) (β (Fin.last t)),
        H₁.lower (i (Fin.last t)) (Circle.exp r) ∉
          (G.transport e₁ hpos₁).band l '' {q | |q.2| < 1}) ∧
      (∀ k, ∀ r ∈ uIcc (α k) (β k), r ≠ α k → H₁.lower (i k) (Circle.exp r) ∉
        circleSet H₁.meridianSystem) ∧
      (∀ k, vb k π = φ₁' k ∧ vb k (3 * π / 2) = φ₁ k) ∧
      ∀ k,
        (∀ r ∈ uIcc (vc k (π / 2)) (wc k), H₁.middleSystem hε hε' k (Circle.exp r)
          ∉ circleSet H₁.meridianSystem) ∧
        (∀ r ∈ uIcc (wc k) (vc k π), H₁.middleSystem hε hε' k (Circle.exp r)
          ∉ circleSet H₁.lower) ∧
        (∀ r ∈ uIcc (wc k) (vc k π), r ≠ vc k π →
          H₁.middleSystem hε hε' k (Circle.exp r) ∉ circleSet H₁.meridianSystem) ∧
        H₁.lower (i k) (Circle.exp (α k)) = H₁.meridianSystem k (Circle.exp (φ₁ k)) ∧
        H₁.lower (i k) (Circle.exp (β k)) =
          H₁.middleSystem hε hε' k (Circle.exp (vc k (π / 2))) ∧
        H₁.middleSystem hε hε' k (Circle.exp (vc k π)) =
          H₁.meridianSystem k (Circle.exp (φ₁' k)) ∧
        (u₀ k - α k) * (u₁ k - α k) < 0 ∧ (w₀ k - β k) * (w₁ k - β k) < 0 ∧
        (∀ r ∈ uIcc (u₀ k) (u₁ k), r ≠ α k → H₁.lower (i k) (Circle.exp r) ∉
          circleSet H₁.meridianSystem ∪ circleSet (H₁.middleSystem hε hε')) ∧
        (∀ r ∈ uIcc (w₀ k) (w₁ k), r ≠ β k → H₁.lower (i k) (Circle.exp r) ∉
          circleSet H₁.meridianSystem ∪ circleSet (H₁.middleSystem hε hε')) ∧
        (0 < (wc k - vc k π) *
            (conj (velocity (H₁.middleSystem hε hε' k) (Circle.exp (vc k π))) *
              velocity (H₁.meridianSystem k) (Circle.exp (φ₁' k))).im ↔
          0 < (u₁ k - α k) *
            (conj (velocity (H₁.lower (i k)) (Circle.exp (α k))) *
              velocity (H₁.meridianSystem k) (Circle.exp (φ₁ k))).im) ∧
        0 < (u₁ k - α k) * (β k - α k) ∧ 0 < (w₁ k - β k) * (β k - α k)
  refine attains_of_frame (o₃ := Y.orientation) (W := V) hb₂ h ha one_pos hma ht hε20 hεw hflat
    hs HT hadm hmarked hN hN' hY hcard (fun i hi => (hd i hi).2.1) (hsp 1 (by decide))
    (fun i hi => (hd i hi).2.2.1) (hsp 2 (by decide)) (hd 1 hma.le).2.2.2
    (hint N hN) (hint N' hN') (Good := Good) ?_ ?_
  · -- a member carries a structure of that square
    intro P qP hqP hneg s x y ψ l hx hmem hl
    obtain ⟨u, hu, vb, vc, i, α, β, φ₁, hmem⟩ := hmem
    obtain ⟨φ₁', u₀, u₁, w₀, w₁, wc, rfl, hvc, hvb, hlen, htun, hlast, harc, hφb, hk⟩ := hmem
    obtain ⟨pa, pb, pc, _, _, _, hP, -, -⟩ := id hqP
    obtain ⟨hpc, hsq⟩ := jump_ne_zero_and_isChernSquare hW' hframing hcount (fun r _ => hγ r) hA hAb
      h ha hma.le hma.le hεw (hs 1 hma.le) (hs := hs 1 hma.le) (hS := hS) (hc := hc)
      (hd 1 hma.le).2.1 (hd 1 hma.le).2.2.1 hN hN' hP hqP hneg
    obtain ⟨t', ht', -⟩ := SpinClass.existsUnique_mem_spinGenerators
      (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm (hmarked 1 hma.le) (hd 1 hma.le).2.2.1
        (hsp 2 (by decide))) y
    obtain ⟨S₁, hS₁, hS₁', hv⟩ := exists_structure_of_member hsad hlow₁ hW' F₀ F₁ hcore₀ he₁ hcore₁
      hmer (fun r _ => hγ r) hA hAb hN hN' FM FN hφ hC Φ hcoord' hGR (ιM := ιM) (fun _ => rfl) hoff
      h ha hma.le (fun i => hT₃.2.2.2.1.isCurveFamily.continuous i) hpc x rfl hu hvb hvc
      (fun k => (hφb k).2) (fun k => (hk k).2.2.2.1) (fun k => (hk k).2.2.2.2.1)
      (L := -(((τ : ℤ) : ℚ)) * l)
      (fun sx sy hsx hsy => exists_member_value hsad F₀ F₁ hcore₀ he₁ FM FN g₄ hφ hC Φ hcoord'
        hαD hτ₀ hsign h ha hma.le hε hε' hεw hma.le hT₃ hu hvc i hlen htun hlast harc hk hsx hsy
        hP hl (fun _ => rfl) hoff _) s t' y hx rfl ht'
    exact ⟨S₁, t', ht', hS₁, hS₁', hsq (-τ) l S₁ (by push_cast; exact hv)⟩
  · -- the frame of the twist and its strands on the surface of the turn
    have hlow' : (G.transport e₁ hpos₁).lower = (F.transport e₁ hpos₁).lower :=
      show (fun j => e₁ ∘ G.lower j) = fun j => e₁ ∘ F.lower j by rw [hlow]
    have htor' : (G.transport e₁ hpos₁).torus =
        fun x => (F.transport e₁ hpos₁).torus
          (x.2 + c + (↑(n + 1) : ℝ) * Real.periodicStep 0 (2 * W) id x.1, -x.1) :=
      funext fun x => congrArg e₁ (congrFun htor x)
    have hann' : ∀ x : ℝ × ℝ, |x.1| < W →
        (∀ i (p : ℝ × ℝ), |p.2| < 1 →
          (G.transport e₁ hpos₁).band i p ≠ (G.transport e₁ hpos₁).torus x) ∧
        ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross (G.transport e₁ hpos₁).radius →
          (G.transport e₁ hpos₁).torus x = (G.transport e₁ hpos₁).torus y →
            (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j := fun x hx =>
      ⟨fun i p hp h => (hann x hx).2.2.1 i p hp (e₁.injective h),
        fun y hy h => (hann x hx).2.2.2 y hy (e₁.injective h)⟩
    have hstrand' : ∀ p, ∃ η, IsStrand (F.transport e₁ hpos₁).torus
        (F.transport e₁ hpos₁).lower (circ p) (gam p 0) η W L₀ (gam p) := fun p =>
      (hstrand p).imp fun η hp => isStrand_transport e₁ F hpos₁ hp
    have hlines' : ∀ x : ℝ × ℝ, |x.2| < W →
        (F.transport e₁ hpos₁).torus x ∈ circleSet (F.transport e₁ hpos₁).lower →
        ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j := fun x hx h => by
      rw [TriangleFrame.circleSet_lower_transport] at h
      exact huniq x hx (e₁.injective.mem_set_image.1 h)
    intro s
    have hKMu := hwidth hε hε' (hs 1 hma.le)
    obtain ⟨hKd, Mu, hMu⟩ := hKMu
    have hfall := hturns.2.2.1
    have hlev := hturns.2.2.2 ε hε hε'
    have hback : ∀ x, e₁.symm (e₁ x) = x := e₁.symm_apply_apply
    refine exists_spiralData (f := f.comp ⟨e₁.symm, e₁.symm.continuous⟩) (Mu := Mu)
      (F := F.transport e₁ hpos₁) (W₁ := W₁) (W₂ := W₂) (Wit := Wit) (U := Us) (V := Vs)
      (La := La) (Bl := Bl) (N := n + 1) (μ := μ) (c := c) (C := Cb) (Good := Good)
      h ha hma.le (hs 1 hma.le) hε20 hεw hεW hKd hMu (hadm 1 one_pos hma)
      hlow' (show (fun i => e₁ ∘ G.band i) = fun i => e₁ ∘ F.band i by rw [hband]) htor' hGW hann'
      hstrand' hlines'
      (fun x hx hx' hm => by
        rw [TriangleFrame.circleSet_lower_transport] at hm
        refine hsquare 0 (Or.inl rfl) x (hx.trans hW₂0) (hx'.trans hW₂0) ?_
        rw [add_zero]
        exact e₁.injective.mem_set_image.1 hm)
      (fun k r hr => ⟨fun i u y hy e => (hWit k r hr).1 i u y hy (e₁.injective e),
        fun x hx e => (hWit k r hr).2.1 x hx (e₁.injective e),
        fun x hx e => (hWit k r hr).2.2 x hx (e₁.injective e)⟩)
      (fun k u u' hu hu' => hsep k u u' (((transport_map_spec e₁ F hpos₁ f).2.2.2.2.2 k _).1 hu)
        (((transport_map_spec e₁ F hpos₁ f).2.2.2.2.2 k _).1 hu'))
      hμ hw₀ hwb₀ hbW hWW₂ hW₂r hWW₁ hW₁r hUc
      (fun x hx => (hUe x hx).trans (congrArg f (hback _).symm)) hUp hUb hVc
      (fun x hx hx' => (hVe x hx hx').trans (congrArg f (hback _).symm)) hVb hUV
      (fun k u => ⟨(hLa k u).1.trans (congrArg f (hback _).symm), (hLa k u).2⟩)
      (fun i q hq => ⟨(hBl i q hq).1.trans (congrArg f (hback _).symm), (hBl i q hq).2⟩)
      hgam hfall rfl hturns.2.1 hlev ?_
      Δ (hmarked 1 hma.le) (hd 1 hma.le).2.1 (hsp 1 (by decide)) (hd 1 hma.le).2.2.1
      (hsp 2 (by decide)) hN s
    -- a spiral is a member
    intro x v ψ τ P V p B T θ j u Ψ Φ' _ _ _ _ _ _ _ hθ hB hBeq hTeq _ _ hu huΨ hΨlast _ hΦc hΦb
      hsides hfac
    exact exists_memberData_of_pushSpiral h ha hma.le (by linarith) (hs 1 hma.le).le_radius hT₃
      htor' hann' hw₀ (hwb₀.trans hbW) (by linarith [F.radius_lt]) hθ p hB hBeq hTeq hu.1
      hu.2.1.symm huΨ hΨlast hΦc hΦb hsides hfac

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
