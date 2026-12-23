import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.RootedFillings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.ModTwoTerm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.SurfaceSign
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.Proofs.MemberValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameMembers
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.KnotNumbering
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.MemberNumber
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.TurnDictionary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.TurnFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.Turns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.FramingCard
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.Manifold

/-!
# Windows of turns of a knot that enlarges the order

A two-handle that enlarges the order of the first homology is the trace of a knot with a negative
framing, whose ends and third manifold are fillings of one knot exterior.  At a frame of turns
of sufficiently high level the glued fields of a member have Chern value a fixed sign times its
triangle pairing, so the structures of the trace are numbered along the turns and give the
windows of the correction terms.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_windowAtFrame`: structures over a
  class and, from a numbering, signed turn windows of every width, for the trace of given fillings.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_knotWindows`: the numbering and the
  windows of a two-handle. -/

open scoped Manifold ContDiff Real

open Set Function Manifold3 Manifold3.TunnelFilling HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding
  FloerAnalysis.Diag AlgebraicTopology SingularSimplex

open FloerTheory.NegativeDefinite.TraceSquare
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare FloerTheory.NegativeDefinite.SpinC
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open Canon (coreCircle)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- For every number `b` some number lies below all differences of the correction terms less
twice `b`. -/
theorem exists_le_correctionTerm_sub (hdef : ∃ deg, IsAbsoluteGrading deg)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (b : ℕ) :
    ∃ C : ℚ, ∀ s' e e', IsCorrectionTermModTwo M.orientation t e →
      IsCorrectionTermModTwo N.orientation s' e' → C + e + 2 * b ≤ e' := by
  have := (finite_and_natCard_vectorFieldClass N.orientation hN).1
  obtain ⟨d, -, hd⟩ := existsUnique_modTwoCorrectionTerms hdef M t hM
  choose d' _ hd' using fun s => existsUnique_modTwoCorrectionTerms hdef N s hN
  obtain ⟨l, hl⟩ := (Set.finite_range d').bddBelow
  refine ⟨l - d - 2 * b, fun s' e e' he he' => ?_⟩
  rw [hd e he, hd' s' e' he']
  linarith [hl ⟨s', rfl⟩]

/-- For the trace of two fillings of a knot exterior, some structure lies over the class `s`, and
every numbering of the structures over `s` along the turns gives a signed turn window of width
`K`, whenever `C` plus twice a plus bound stays below the differences of correction terms. -/
theorem exists_windowAtFrame [Nonempty M.carrier] [Nonempty N.carrier]
    (hinf : MirrorDegree.HaveInfinityTowers) {W : BordismB M N}
    {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
    [IsManifold (𝓡 4) ∞ U] {ι : U → W.carrier} {φ : ℝ → U → U}
    {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p₀ : U} {κ : M.carrier → U}
    {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
    {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
    {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
    (hflow : IsSaddleFlow W ι φ X b p₀ κ κ' oU C C')
    {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2} (hlow : IsLowSphere φ κ b Fs)
    (hW : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd)
      (cylinderMap W φ κ κ' b C) (handleMap ι φ κ' b C' ∘ handlePlanes)) {aF : ℚ}
    (hframing : ∀ g : singularCochain ↥(sphereExterior Fs) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior Fs) ℚ 1 g = 0 →
        g (seg (longitudeLoop Fs) 0 1) = aF * g (seg (meridianLoop Fs) 0 1))
    (hcount : aF * (Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) : ℚ) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ r ∈ Icc (0 : ℝ) 1,
      W.outEnd (γ r) = cylinderMap W φ κ κ' b C ((longitudeLoop Fs r : M.carrier), 1))
    {A : singularChain W.carrier 2}
    (hA : A ∈ singularChainsIn W.carrier (range (cylinderMap W φ κ κ' b C)) 2)
    (hAb : singularChainBoundary W.carrier 2 A =
      Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
        Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    {Y : BordismB.ClosedOrientedManifold 3} [ConnectedSpace Y.carrier]
    {K' : Knot.Link (𝓡 3) Y.carrier 1} {T' : Knot.Tube K'}
    (hT : T'.PreservesOrientation Y.orientation)
    (F₀ : Filling Y.orientation T' 0 1 (-1) 0 M.carrier M.orientation)
    (F₁ : Filling Y.orientation T' 1 1 0 1 N.carrier N.orientation)
    (hcore : F₀.coreCircle = coreCircle (lowFoot φ κ b))
    (hcross : ∀ y, F₁.e y = crossMap φ κ κ' (F₀.e y))
    (hB : F₁.coreCircle = coreCircle (highFoot φ κ' b))
    (hmer : ∀ (c : ℝ) (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (c * Complex.I) →
      F₁.h (c, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
        crossMap φ κ κ' (Fs.toFun (u, ⟨v, Metric.sphere_subset_closedBall v.2⟩)))
    (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M.carrier) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) Y.carrier))
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (s : Manifold.VectorFieldClass (𝓡 3) M.carrier) (K : ℕ) :
    (∃ (S₁ : SpinCStructure W.orientation) (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier),
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) S₁ s ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) S₁ t') ∧
    ∀ (T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier) (R : ℤ → ℚ),
      (∀ (I : Set ℤ) (l₀ : ℚ) (e : ℤˣ) (σs : ℤ → SpinCStructure W.orientation)
        (t' : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier), (0 : ℤ) ∈ I →
        (∀ i ∈ I, RestrictsTo M.orientation (fun x => W.inCollar (0, x)) (σs i) s ∧
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) (σs i) (t' i) ∧
          SpinC.HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A (σs i)
            (l₀ + 2 * ((e : ℤ) * i : ℤ))) →
        ∃ k₀ : ℤ, ∀ i ∈ I, t' i = T (k₀ + e * i) ∧
          SpinC.turnDegree aF (l₀ + 2 * ((e : ℤ) * i : ℤ)) = R (k₀ + e * i) ∧
          ∀ q, IsChernSquare W.orientation (σs i) q → (q + 1) / 4 = R (k₀ + e * i)) →
      ∀ (b : ℕ) (C : ℚ), (∀ D : AnalyticDiagram Y.orientation, 0 < D.genus →
        D.HoldsForGenericPath fun J => HasPlusBound D J b) →
        (∀ s' e e', IsCorrectionTermModTwo M.orientation s e →
          IsCorrectionTermModTwo N.orientation s' e' → C + e + 2 * b ≤ e') →
        HasSignedTurnWindow deg s T R C K := by
  set k := K + Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) + 1 with hk
  have ha : 0 < 2 * k := by omega
  have hm₀ : 0 < k := by omega
  have hma : k < 2 * k := by omega
  obtain ⟨n, χ, X₀, _, _, _, _, _, oX, Cc, S, _, _, _, _, _, _, oS, Φ, a₀, θ₀, R₀, F, w, h,
    ⟨hn, hχ, hH, hCc, hoS, hΦ, hcoord, hFR, hαD, haux⟩, hS, Q, Kc, circ, lo, up, ch', q, z, hall⟩ :=
    exists_turnFrame hT F₀ F₁ (Filling.meridian (oY := Y.orientation) hT) hM ha hm₀ hma
  obtain ⟨ε, hε, hε', hE, hε20, hεw, hflat, hs, hc, Δ, O, g, H, HT, hadm, hmarked, hsp, hd⟩ :=
    hall (Filter.eventually_all.2 fun τ : ℤˣ => eventually_shift_and_members
      (o₃ := Y.orientation) hflow hlow hW hB hmer hcount hγ hA hAb τ hM hN hY hcard h ha hma.le hn
      (show Nat.card (Manifold.VectorFieldClass (𝓡 3) N.carrier) < 2 * k by omega))
  obtain ⟨FM⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace M.orientation
  obtain ⟨FN⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace N.orientation
  obtain ⟨τ₀, hτ₀, hsign⟩ := exists_sign_fillingSurface F₀ FM.isFrame hχ hCc Φ
  obtain ⟨g₄⟩ : Nonempty (Metric4 W.carrier) :=
    FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, (τ : ℤ) = -τ₀ := by
    rcases hτ₀ with rfl | rfl
    exacts [⟨-1, rfl⟩, ⟨1, rfl⟩]
  let ιM : C(S, M.carrier) :=
    ⟨F₀.extend ∘ level Cc ∘ Φ, (hd k hma.le).2.1.complexStructure.isEmbedding.continuous⟩
  have hoff : ∀ x, ιM x ∉ (traceModelOfFlow hflow FM FN).core := fun x =>
    (surface_traceModelOfFlow hflow FM FN F₀ F₁ hcore hcross (hCc.mem_complement (Φ x, 0))).1
  obtain ⟨hshift, hmem⟩ := hE τ hε hε' hεw hflat hs (hS := hS) (hc := hc) (Δ := Δ) hmarked
    (fun i hi => (hd i hi).2.1) (hsp 1 (by decide)) (fun i hi => (hd i hi).2.2.1)
    (hsp 2 (by decide)) (hd k hma.le).2.2.2
    fun j hj₀ hj P pa pb pc hP hleast x p hxp r hr₀ hr₁ v u vb vc i α β φb φ₀' φ' u₀ u₁ w₀ w₁ wc
      hu hmem s s' y l hx hy₁ hy hl => by
      obtain ⟨hvc, hvb, hlen, htun, hann, hclean, hturns, hk⟩ := id hmem
      have hlast : ∀ l : Fin n, ∀ r ∈ uIcc (α (Fin.last n)) (β (Fin.last n)),
          (h.frame ha hma.le).lower (i (Fin.last n)) (Circle.exp r) ∉
            F.band l '' {q | |q.2| < 1} := fun l r hr hb => by
        obtain ⟨x, hx, e⟩ := hann r hr
        obtain ⟨q, hq, e'⟩ := hb
        exact F.band_ne_torus l q hq x (mem_cross.2 (Or.inl ⟨0, by
          rw [Int.cast_zero, sub_zero, abs_of_nonneg hx.1]
          linarith [hx.2, h.le_radius, h.pos]⟩)) (e'.trans e.symm)
      obtain ⟨hT, -, -, -⟩ := frame_triples (F := h.frame ha hma.le) (G := h.frame ha hj.le)
        rfl rfl rfl rfl (hs j hj.le) (by linarith [h.pos, h.le_radius, F.radius_lt])
        (show ε ≤ w / 2 by linarith [h.pos]) hS hc
      have hab := det_ne_zero_of_isRationalHomologySphere hT.2.1 hT.2.2.1 hT.2.2.2.2.1
        (hd j hj.le).2.1 hM
      have hpc : pc (Fin.last n) ≠ 0 := by
        obtain ⟨R', ra, rb, rc, hR', hrc⟩ := exists_periodic_det hT (Nat.succ_pos n)
          (Quot.mk _ ⟨u, hu⟩) hab (Fin.last n)
        exact fun h0 => hab (by simpa [h0, hrc] using hleast R' ra rb rc hR')
      obtain ⟨S₁, h₁, h₂, h₃⟩ := exists_structure_of_member hflow hlow hW F₀ F₁ hcore hcross hB
        hmer hγ hA hAb hM hN FM FN hχ hCc Φ hcoord hFR (ιM := ιM) (fun _ => rfl) hoff h ha hma.le
        (fun i => hT.2.2.2.1.isCurveFamily.continuous i) hpc x hxp hu hvb hvc
        (fun k => (hturns k).2.1) (fun k => (hk k).2.2.2.1) (fun k => (hk k).2.2.2.2.1)
        (L := ((τ : ℤ) : ℚ) * l) (fun sx sy hsx hsy => by
          have := exists_member_value hflow F₀ F₁ hcore hcross FM FN g₄ hχ hCc Φ hcoord hαD hτ₀
            (fun A B v hv => hsign A B v hv) h ha hma.le hε hε' hεw hj.le hT hu hvc i hlen htun
            hlast hclean hk hsx hsy hP hl (ιM := ιM) (fun _ => rfl) hoff
            (fun i => hT.2.2.2.1.isCurveFamily.continuous i)
          simpa [hτ] using this) s s' y hx hy₁ hy
      exact ⟨S₁, h₁, h₂, h₃⟩
  obtain ⟨hsome, hdict⟩ := exists_dictionary_at_frame hW hframing hcount hγ hA hAb τ h ha
    hma.le hm₀ hma hn hεw hflat hs (hS := hS) (hc := hc) (Δ := Δ) hmarked
    (fun i hi => (hd i hi).2.1) (hsp 1 (by decide)) (fun i hi => (hd i hi).2.2.1)
    (hsp 2 (by decide)) (hd k hma.le).2.2.2 hM hN hY hcard hdeg hshift hmem s
  refine ⟨?_, fun T R hnum b C hb hC => ?_⟩
  · obtain ⟨x, hx⟩ := SpinClass.spinGenerators_nonempty
      (pairDiagramAt Δ 1 zero_ne_one (hmarked k hma.le) (hd k hma.le).2.1
        (hsp 1 (by decide))) hM (Nat.succ_pos n) s
    obtain ⟨y, ⟨ψ⟩⟩ := exists_class_at_top h ha hma.le hε20 hεw hs H HT (hadm _ hm₀ hma) hmarked
      hM hN (hd k hma.le).2.1 (hsp 1 (by decide)) (hd k hma.le).2.2.1
      (hsp 2 (by decide)) x
    exact hsome x y ψ hx
  exact hasSignedTurnWindow_of_frame (o₃ := Y.orientation) h ha hma.le (by omega)
    (by omega) hn hε20 hεw hflat hs H HT hadm hmarked hM hN hY hcard
    (fun i hi => (hd i hi).2.1) (hsp 1 (by decide)) (fun i hi => (hd i hi).2.2.1)
    (hsp 2 (by decide)) (hd k hma.le).2.2.2 (hsp 3 (by decide)) hdeg hinf
    (fun s => existsUnique_modTwoCorrectionTerms ⟨deg, hdeg⟩ M s hM)
    (fun s => existsUnique_modTwoCorrectionTerms ⟨deg, hdeg⟩ N s hN)
    (hb _ (Nat.succ_pos n)) s hC (hdict T R hnum)

/-- **The windows of a two-handle that enlarges the order.**  The classes at the far end over a
class `t` are numbered with degrees tending to minus infinity, every structure over `t` is
numbered, and for every absolute grading the turns give windows of every width. -/
theorem exists_knotWindows (hdef : ∃ deg, IsAbsoluteGrading deg)
    (hinf : MirrorDegree.HaveInfinityTowers) (W : BordismB M N)
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier)
    (hneg : IsNegativeDefinite W.orientation) (h : HasTwoHandles W 1)
    (hlt : firstHomologyOrder M.carrier < firstHomologyOrder N.carrier)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    ∃ (T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier) (R : ℤ → ℚ),
      (∀ C : ℚ, {k | C ≤ R k}.Finite) ∧
      (∀ (s : SpinCStructure W.orientation) t' q,
        RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
        IsChernSquare W.orientation s q → ∃ k, t' = T k ∧ (q + 1) / 4 = R k) ∧
      ∀ deg, IsAbsoluteGrading deg → ∃ C, ∀ K, HasSignedTurnWindow deg t T R C K := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  obtain ⟨U, _, _, _, _, ι, φ, Z, b, p, κ, κ', oU, C, C', hF⟩ :=
    exists_isSaddleFlow_of_hasTwoHandles W h
  obtain ⟨b₀, K, Tu, S₀, hT, h₀, Sp, hlow, hTS, hS⟩ := hF.exists_trace
  obtain ⟨-, Y, _, -, -, h₁, -, -, -, hY, hcard⟩ :=
    exists_thirdManifold hM hN hT h₀ hS hneg hlt hTS
  obtain ⟨K', T', hT', F₀, F₁, -, hcore, hB, he, hrange, hmer⟩ :=
    S₀.exists_rootedFillings hlow hTS h₁
  obtain ⟨aF, haF, -⟩ := exists_rationalFraming hM hT
  obtain ⟨γ, hγ⟩ := exists_outLoop hS
  obtain ⟨A, hA, hAb⟩ := exists_cylinderChain hS γ fun u _ => hγ u
  obtain ⟨hapos, hnum⟩ := S₀.exists_numbering hlow hTS hS h₀ hM hN hneg haF hB hmer
    (fun u _ => hγ u) hA hAb
  have hcount := framing_mul_natCard hM hN h₀ hT hapos haF
  have hwindow := fun {deg} (hdeg : IsAbsoluteGrading deg) => exists_windowAtFrame hinf S₀ hlow hS
    (fun g hg => apply_longitude_eq_of_tube hTS haF hg) hcount (fun u _ => hγ u) hA hAb hT' F₀ F₁
    hcore he hB hmer
    hY hM hN hcard hdeg t
  obtain ⟨deg₀, hdeg₀⟩ := hdef
  obtain ⟨T, R, hfin, hcov, hfam⟩ := hnum t (hwindow hdeg₀ 0).1
  refine ⟨T, R, hfin, hcov, fun deg hdeg => ?_⟩
  obtain ⟨b, hb⟩ := exists_plusBound (o := Y.orientation) hY hdeg hinf
  obtain ⟨C, hC⟩ := exists_le_correctionTerm_sub ⟨deg, hdeg⟩ hM hN t b
  exact ⟨C, fun K => (hwindow hdeg K).2 T R hfam b C hb hC⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
