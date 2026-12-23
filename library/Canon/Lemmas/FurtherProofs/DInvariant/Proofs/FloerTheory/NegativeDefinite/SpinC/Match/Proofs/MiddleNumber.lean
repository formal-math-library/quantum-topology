import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Difference
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Fields.Proofs.FillingTunnels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.CommonDisc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.BandLineValue

/-!
# The numbers of the middle circles

On the surface of a frame in the fillings of one knot joined by a trace model, a middle circle of
a tunnel bounds a disc in the exterior of the core, so its number on the band is zero.  The middle
curve of the torus is carried by the filling of slope one to a graph over the meridian circle, so
its number is that of the meridian circle carried back, on which the number of a structure is read.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.bandNumber_eq_zero_of_disc`:
  loops with discs.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.extend_middleSystem_last`: the middle
  curve in the filling.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.bandNumber_middleSystem`:
  the numbers. -/

open Set Function Metric AlgebraicTopology SingularSimplex PoleDegree Manifold FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery
  FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Isotopy Manifold3 Manifold3.TunnelFilling
  FloerAnalysis.Diag FloerAnalysis.Winding

open scoped Manifold ContDiff Topology Real unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N}

omit [T2Space N] in
/-- **The middle curve in the filling of slope one** is a graph over the meridian circle. -/
theorem extend_middleSystem_last (F₁ : Filling oY T 1 1 0 1 N oN) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] {t : ℕ} {φ : Fin t → EuclideanSpace ℝ (Fin 3) → Y} {ι₀ : S → Y}
    {a₀ θ₀ R : ℝ} {F : TriangleFrame S t}
    (H : IsTriangleCoordinates T φ ι₀ a₀ θ₀ R F.band F.torus) (hFR : F.radius ≤ R) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Periodic g (2 * π) ∧ ∀ u : ℝ,
      F₁.extend (ι₀ (F.middleSystem hε hε' (Fin.last t) (Circle.exp u))) =
        F₁.h (g u, (Circle.exp (θ₀ + u) : ℂ)) := by
  set d : ℝ → ℝ := diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10)
  have hd : ∀ v : ℝ, d (v + 1) = d v - 1 := fun v => by
    have h := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10)
      v 1
    push_cast at h
    exact h
  refine ⟨fun u => a₀ - θ₀ - u - 2 * π * d (u / (2 * π)), ?_, fun u => ?_, fun u => ?_⟩
  · exact ((continuous_const.sub continuous_id).sub (continuous_const.mul
      ((contDiff_diagonalHeight _ _ hε hε' _).continuous.comp (by fun_prop))))
  · show a₀ - θ₀ - (u + 2 * π) - 2 * π * d ((u + 2 * π) / (2 * π)) =
      a₀ - θ₀ - u - 2 * π * d (u / (2 * π))
    rw [add_div, div_self Real.two_pi_pos.ne', hd]
    ring
  have hx : ((u / (2 * π), d (u / (2 * π))) : ℝ × ℝ) ∈ cross R :=
    mem_cross.2 ((mem_cross.1 (diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) hr
      (u / (2 * π)))).imp (fun ⟨m, hm⟩ => ⟨m, hm.trans_le hFR⟩)
        fun ⟨m, hm⟩ => ⟨m, hm.trans_le hFR⟩)
  rw [middleSystem_last_exp, H.level_torus _ hx]
  show F₁.extend (T 0 (a₀ - 2 * π * d (u / (2 * π)),
    (Circle.exp (θ₀ + 2 * π * (u / (2 * π))) : ℂ))) = _
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hy : T 0 (a₀ - 2 * π * d (u / (2 * π)), (Circle.exp (θ₀ + u) : ℂ)) ∈ K.complement :=
    apply_mem_complement T (Circle.coe_ne_zero _)
  rw [F₁.extend_apply ⟨_, hy⟩,
    F₁.glue ⟨_, hy⟩ (a₀ - θ₀ - u - 2 * π * d (u / (2 * π))) 0 (θ₀ + u) ?_]
  · rw [Circle.coe_exp]
    simp
  · refine congrArg (T 0) (Prod.ext ?_ ?_)
    · show _ = ((1 : ℤ) : ℝ) * _ + ((1 : ℤ) : ℝ) * _
      push_cast
      ring
    · show (Circle.exp (θ₀ + u) : ℂ) = _
      rw [Circle.coe_exp]
      push_cast
      ring_nf

namespace TraceModel

open _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {M : Type} [TopologicalSpace M] {D : TraceModel X M N}
  {ψ : singularCochain X ℚ 2} {jM : C(M, X)} {jN : C(N, X)}
  {ζM : singularCochain M ℚ 1} {ξ : singularCochain N ℚ 1}
  (hfM : ∀ y, jM y ∈ D.lower.domain ∧ D.lower.base (jM y) = y ∧ D.lower.time (jM y) = 0)
  (hfN : ∀ y, jN y ∈ D.upper.domain ∧ D.upper.base (jN y) = y ∧ D.upper.time (jN y) = 0)
  (hψ : singularCoboundary ℚ X ℚ 2 ψ = 0)
  (hζM : singularCoboundary ℚ M ℚ 1 ζM = singularCochainMap ℚ ℚ 2 jM ψ)
  (hξ : singularCoboundary ℚ N ℚ 1 ξ = singularCochainMap ℚ ℚ 2 jN ψ)
  {C : singularChain (unitInterval × Circle) 2}
  (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
    Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)

include hfM hfN hψ hζM hξ hC

omit [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- **A loop that bounds a disc of the exterior has number zero.** -/
theorem bandNumber_eq_zero_of_disc (d : C(closedBall (0 : ℂ) 1, M)) (hd : ∀ a, d a ∉ D.core) :
    D.bandNumber ψ ζM ξ C (d.comp discRim) (fun _ => hd _) = 0 := by
  have hc : Continuous fun x : unitInterval × closedBall (0 : ℂ) 1 =>
      D.lower.point ((x.1 : ℝ) * D.length (d x.2)) (d x.2) := by
    refine D.lower.continuousOn_point.comp_continuous
      (f := fun x : unitInterval × closedBall (0 : ℂ) 1 => ((x.1 : ℝ) * D.length (d x.2), d x.2))
      (((continuous_subtype_val.comp continuous_fst).mul
        (D.continuousOn_length.comp_continuous (d.continuous.comp continuous_snd)
          fun x => hd x.2)).prodMk (d.continuous.comp continuous_snd)) fun x => ?_
    have hL := D.length_pos _ (hd x.2)
    obtain ⟨h1, h2, h3⟩ := D.point_length _ (hd x.2) (D.length (d x.2)) ⟨hL.le, le_rfl⟩
    exact ⟨_, h1, h2, by rw [h3]; exact ⟨mul_nonneg x.1.2.1 hL.le,
      mul_le_of_le_one_left hL.le x.1.2.2⟩⟩
  exact value_eq_zero_of_commonDisc hψ hζM hξ ⟨_, hc⟩
    (dM := d)
    (dN := ⟨fun a => D.across (d a), D.continuousOn_across.comp_continuous d.continuous hd⟩)
    (fun a => by
      show D.lower.point (((0 : unitInterval) : ℝ) * _) _ = _
      rw [Icc.coe_zero, zero_mul]
      exact (point_ends hfM hfN (hd a)).1)
    (fun a => by
      show D.lower.point (((1 : unitInterval) : ℝ) * _) _ = _
      rw [Icc.coe_one, one_mul]
      exact (point_ends hfM hfN (hd a)).2)
    hC

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {p q r s : ℤ} {F₀ : Filling oY T p q r s M oM}
  {F₁ : Filling oY T 1 1 0 1 N oN}

/-- **The numbers of the middle circles.** -/
theorem bandNumber_middleSystem [T2Space M] (hcore : D.core = F₀.coreCircle)
    (hcross : ∀ y, D.across (F₀.e y) = F₁.e y)
    (hrange : D.across '' D.coreᶜ = F₁.coreCircleᶜ) {t : ℕ}
    {φ : Fin t → EuclideanSpace ℝ (Fin 3) → Y} (hφ : IsTunnelCharts T.closedTube φ) {X₀ : Type}
    [TopologicalSpace X₀] [T2Space X₀] [CompactSpace X₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X₀] [IsManifold (𝓡 2) ∞ X₀]
    {oX : Manifold.Orientation (𝓡 2) X₀} {Col : X₀ × ℝ → Y}
    (hCol : SurfaceCollar oY T φ oX Col) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [Nonempty S] (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X₀)
    {a₀ θ₀ R : ℝ} {F : TriangleFrame S t}
    (H : IsTriangleCoordinates T φ (level Col ∘ Φ) a₀ θ₀ R F.band F.torus) (hFR : F.radius ≤ R)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius) {ιM : C(S, M)}
    (hι : ∀ x, ιM x = (F₀.extend ∘ level Col ∘ Φ) x) (hoff : ∀ x, ιM x ∉ D.core)
    (hc : ∀ i, Continuous (F.middleSystem hε hε' i)) (i : Fin (t + 1)) :
    D.bandNumber ψ ζM ξ C (ιM.comp ⟨F.middleSystem hε hε' i, hc i⟩) (fun _ => hoff _) =
      if i = Fin.last t then
        D.bandNumber ψ ζM ξ C (meridianBack hrange 0 one_pos)
          (meridianBack_notMem hrange 0 one_pos)
      else 0 := by
  induction i using Fin.lastCases with
  | cast i =>
    rw [if_neg (Fin.castSucc_lt_last i).ne]
    obtain ⟨γ, -, -, hγ, -, -⟩ := exists_line_homotopy (F.isBand i) 0 0
    obtain ⟨Dd, hDc, hDr, -, hDrim⟩ :=
      exists_disc_line F₀ hφ hCol Φ H F₁ i (u := 0) (by norm_num)
    have hoffD : ∀ a : closedBall (0 : ℂ) 1, Dd a ∉ D.core := fun a => by
      obtain ⟨y, hy⟩ := image_extend_chart_subset F₀ hφ i (hDr a.2)
      rw [hcore, ← hy]
      rintro ⟨v, hv⟩
      exact SurgeryData.core_notMem_range F₀.isOpenEmbedding.isInducing
        (fun _ : Fin 1 => F₀.contMDiff_h.continuous) F₀.glue' 0 v ⟨y, hv.symm⟩
    set d : C(closedBall (0 : ℂ) 1, M) := ⟨fun a => Dd a, hDc.domRestrict⟩
    have hrim : d.comp discRim = ιM.comp γ := ContinuousMap.ext fun z => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      show Dd (Circle.exp θ : ℂ) = ιM (γ (Circle.exp θ))
      rw [hι, hγ, ← hDrim θ, rim, Circle.coe_exp]
    have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) Circle.exp) :=
      IsOpenQuotientMap.id.prodMap
        ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    have he : ∀ (θ y : ℝ), F.band i (Complex.arg (Circle.exp θ : ℂ), y) = F.band i (θ, y) :=
      fun θ y => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
        rw [hm, (F.isBand i).periodic_int]
    let Hh : C(unitInterval × Circle, S) :=
      ⟨fun x => F.band i (Complex.arg (x.2 : ℂ), (1 - (x.1 : ℝ)) * (ε * (x.2 : ℂ).im)),
        hq.isQuotientMap.continuous_iff.2 (((F.isBand i).contMDiff.continuous.comp
          (f := fun x : unitInterval × ℝ => (x.2, (1 - (x.1 : ℝ)) * (ε * Real.sin x.2)))
          (by fun_prop)).congr fun x => by
            show _ = F.band i (Complex.arg (Circle.exp x.2 : ℂ),
              (1 - (x.1 : ℝ)) * (ε * (Circle.exp x.2 : ℂ).im))
            rw [he, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
            rfl)⟩
    have hom : ContinuousMap.Homotopic ⟨F.middleSystem hε hε' i.castSucc, hc _⟩ γ := ⟨{
      toContinuousMap := Hh
      map_zero_left := fun z => by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        show F.band i (Complex.arg (Circle.exp θ : ℂ), (1 - ((0 : unitInterval) : ℝ)) *
          (ε * (Circle.exp θ : ℂ).im)) = F.middleSystem hε hε' i.castSucc (Circle.exp θ)
        rw [he, middleSystem_castSucc_exp, Icc.coe_zero, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_im, sub_zero, one_mul]
      map_one_left := fun z => by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        show F.band i (Complex.arg (Circle.exp θ : ℂ), (1 - ((1 : unitInterval) : ℝ)) *
          (ε * (Circle.exp θ : ℂ).im)) = γ (Circle.exp θ)
        rw [he, hγ, Icc.coe_one, sub_self, zero_mul] }⟩
    rw [bandNumber_eq_of_homotopic hfM hfN hζM hξ hC hψ hoff hom]
    simp only [← hrim]
    exact bandNumber_eq_zero_of_disc hfM hfN hψ hζM hξ hC d hoffD
  | last =>
    rw [if_pos rfl]
    obtain ⟨g, hg, hgp, hgm⟩ := extend_middleSystem_last F₁ H hFR hε hε' hr
    have hgc : ∀ θ, g (Complex.arg (Circle.exp θ : ℂ)) = g θ := fun θ => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
      rw [hm]
      simpa using hgp.int_mul m θ
    have hgz : Continuous fun z : Circle => g (Complex.arg (z : ℂ)) :=
      (IsOpenQuotientMap.mk Circle.exp_surjective Circle.exp.continuous
        isLocalHomeomorph_circleExp.isOpenMap).isQuotientMap.continuous_iff.2
          (hg.congr fun θ => (hgc θ).symm)
    -- the path in the outgoing end
    let HN : unitInterval × Circle → N := fun x =>
      F₁.h ((1 - (x.1 : ℝ)) * g (Complex.arg (x.2 : ℂ)),
        (Circle.exp ((1 - (x.1 : ℝ)) * θ₀) * x.2 : Circle))
    have hHN : Continuous HN := F₁.contMDiff_h.continuous.comp
      (f := fun x : unitInterval × Circle => ((1 - (x.1 : ℝ)) * g (Complex.arg (x.2 : ℂ)),
        ((Circle.exp ((1 - (x.1 : ℝ)) * θ₀) * x.2 : Circle) : ℂ)))
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hgz.comp continuous_snd)).prodMk (by fun_prop))
    have hoffN : ∀ x, HN x ∈ F₁.coreCircleᶜ := fun x => fun ⟨v, hv⟩ =>
      Circle.coe_ne_zero _ (F₁.h_injective hv).1.symm
    let HM : C(unitInterval × Circle, ↥(D.coreᶜ)) :=
      ⟨fun x => ⟨D.backPoint (HN x), (backPoint_spec hrange (hoffN x)).1⟩,
        ((continuousOn_backPoint hrange).comp_continuous hHN hoffN).subtype_mk _⟩
    let l₀ : C(Circle, ↥(D.coreᶜ)) :=
      ⟨fun z => ⟨ιM (F.middleSystem hε hε' (Fin.last t) z), hoff _⟩,
        (ιM.continuous.comp (hc _)).subtype_mk _⟩
    let l₁ : C(Circle, ↥(D.coreᶜ)) :=
      ⟨fun z => ⟨meridianBack hrange 0 one_pos z, meridianBack_notMem hrange 0 one_pos z⟩,
        (meridianBack hrange 0 one_pos).continuous.subtype_mk _⟩
    have hacross : ∀ x, D.across (ιM x) = F₁.extend ((level Col ∘ Φ) x) := fun x => by
      have hx : (level Col ∘ Φ) x ∈ K.complement := hCol.mem_complement _
      rw [hι]
      show D.across (F₀.extend _) = _
      rw [F₀.extend_apply ⟨_, hx⟩, F₁.extend_apply ⟨_, hx⟩, hcross]
    have hom : l₀.Homotopic l₁ := ⟨{
      toContinuousMap := HM
      map_zero_left := fun z => Subtype.ext (by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
        show D.backPoint (HN (0, Circle.exp θ)) = ιM (F.middleSystem hε hε' (Fin.last t) _)
        have e : HN (0, Circle.exp θ) = D.across
            (ιM (F.middleSystem hε hε' (Fin.last t) (Circle.exp θ))) := by
          refine Eq.trans ?_ ((hacross _).trans (hgm θ)).symm
          show F₁.h ((1 - ((0 : unitInterval) : ℝ)) * g (Complex.arg (Circle.exp θ : ℂ)),
            ((Circle.exp ((1 - ((0 : unitInterval) : ℝ)) * θ₀) * Circle.exp θ : Circle) : ℂ)) = _
          rw [Icc.coe_zero, sub_zero, one_mul, one_mul, hgc, Circle.exp_add]
        rw [e]
        exact base_point_across (hoff _))
      map_one_left := fun z => Subtype.ext (by
        show D.backPoint (HN (1, z)) = D.backPoint (meridianCircle F₁ 0 1 z)
        refine congrArg D.backPoint (congrArg F₁.h ?_)
        rw [Icc.coe_one, sub_self, zero_mul, zero_mul, Circle.exp_zero, one_mul,
          Complex.ofReal_one, one_mul]) }⟩
    let inc : C(↥(D.coreᶜ), M) := ⟨Subtype.val, continuous_subtype_val⟩
    have h := bandNumber_eq_of_homotopic hfM hfN hζM hξ hC hψ (ι := inc)
      (fun x : ↥(D.coreᶜ) => x.2) hom
    have e₀ : inc.comp l₀ = ιM.comp ⟨F.middleSystem hε hε' (Fin.last t), hc _⟩ :=
      ContinuousMap.ext fun z => rfl
    have e₁ : inc.comp l₁ = meridianBack hrange 0 one_pos := ContinuousMap.ext fun z => rfl
    simp only [e₀, e₁] at h
    exact h

end TraceModel

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
