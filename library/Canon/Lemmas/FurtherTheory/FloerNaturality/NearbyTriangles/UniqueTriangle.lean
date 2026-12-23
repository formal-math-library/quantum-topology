/-
A triangle without kernel has exactly one continuation in arbitrary nearby families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePersistence

/-!
# Continuation of a triangle in nearby families

Let a triangle be a section of a chart family at which the linearised equation is an isomorphism,
and let families of almost complex structures over the triangle have coefficients in the chart
that converge uniformly.  Nothing is asked of the families with respect to analytic data: it is
enough that their triangles near the given one are smooth off the vertices and decay there.  Then
eventually each family has exactly one triangle of the class in one neighbourhood; these triangles
are regular and converge to the given one.

## Main results

* `FurtherTheory.FloerNaturality.exists_section_of_near`: nearby triangles are sections that are
  zeros.
* `FurtherTheory.FloerNaturality.exists_tendsto_unique_triangle`: the continuation.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ T₀ T₁ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R₀ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : X → E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : C(closedBall (0 : ℂ) 1, X)}

/-- **Nearby triangles are zeros near the section.**  In one neighbourhood of a triangle with a
section every triangle of every family that is smooth off the vertices and decays there has a
section that is a zero of the equation of its family. -/
theorem exists_section_of_near (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hp' : p ≠ ⊤) {ξ₀ : ℝ × ℝ → Fin d → ℂ}
    (hξ₀ : IsTriangleSection Φ ρ ξ₀ u₀) :
    ∃ U ∈ 𝓝 u₀, ∀ F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X,
      (∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (t : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
        F z q (F z q t) = -t) →
      ∀ w ∈ U, IsSmoothTriangle Tα Tβ Tγ F x y v w → (∃ K > 0, IsPieceTriangle e x y v K w) →
        ∃ ζ : Punctured.PuncturedSections d isSpaced_zero p,
          IsTriangleSection Φ ρ (Punctured.rep ζ) w ∧
            Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F)
              (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F) (0, ζ) = 0 := by
  obtain ⟨r₀, hr₀, hle⟩ := hξ₀.1
  obtain ⟨r, hr, hrρ⟩ := exists_between (max_lt hr₀ h.radius_pos)
  obtain ⟨ε, hε, hinv⟩ := h.exists_dist_inverse_le hr₀ (sub_pos.2 hr)
  refine ⟨ball u₀ ε, ball_mem_nhds _ hε, fun F hsq w hwu ⟨hwW, hwsm, hweq⟩ ⟨K, hK, hpiece⟩ => ?_⟩
  have hrd : ∀ q ∈ triangleStrip,
      (q, stripForm w q) ∈ W ∧ ‖Ψ (q, stripForm w q)‖ ≤ r := fun q hq => by
    have hd : dist (stripForm w q) (Φ (q, ξ₀ q)) ≤ ε := by
      have hmem : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
        (trianglePoint_mem hq).1
      rw [← hξ₀.2 q hq]
      simp only [stripForm, StripDisc.diskExtension_apply hmem]
      exact (ContinuousMap.dist_apply_le_dist _).trans (le_of_lt hwu)
    obtain ⟨hm, hdd⟩ := hinv q hq _ (mem_closedBall_zero_iff.2 (hle q hq)) _ hd
    refine ⟨hm, ?_⟩
    rw [dist_eq_norm] at hdd
    linarith [norm_le_norm_add_norm_sub' (Ψ (q, stripForm w q)) (ξ₀ q), hle q hq,
      le_max_left r₀ 0]
  obtain ⟨ζ, hζ, hzero⟩ := h.exists_section_of_pieceTriangle (p := p) he hp' hrρ hK hsq hwW hwsm
    hweq hpiece hrd
  exact ⟨ζ, ⟨⟨r, hrρ, fun q hq => (hζ hq).symm ▸ (hrd q hq).2⟩, fun q hq => by
    rw [hζ hq]; exact (h.right_inv _ (hrd q hq).1).2.symm⟩, hzero⟩

/-- **The continuation of a triangle without kernel.**  Let the coefficients of families in a
chart along a triangle converge uniformly to those of its own family, at which the linearised
equation is bijective.  Then there are triangles of its class in the families that tend to it;
eventually they are regular, and the only ones in one neighbourhood. -/
theorem exists_tendsto_unique_triangle (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hp : 2 < p) (hp' : p ≠ ⊤) {ι : Type*}
    {f : Filter ι} {F : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {F₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hsq : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (t : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      F n z q (F n z q t) = -t)
    (hco₀ : Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀))
    (hco : ∀ n, Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n))
    (hclose : ∀ r < ρ, ∀ ε > 0, ∀ᶠ n in f, ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        ‖triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, w) -
          triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q (0, w)‖ ≤ ε ∧
        ‖fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, w)) w -
          fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q (0, w))
            w‖ ≤ ε ∧
        ‖Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n) q
            (0, w) -
          Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q
            (0, w)‖ ≤ ε ∧
        ‖Punctured.scale {0} q • fderiv ℝ
            (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, w)) w -
          Punctured.scale {0} q • fderiv ℝ
            (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q (0, w)) w‖ ≤ ε)
    (hu₀ : IsWhitneyTriangle Tα Tβ Tγ x y v u₀)
    (hclass : ∀ᶠ u in 𝓝 u₀, ∀ hu : IsWhitneyTriangle Tα Tβ Tγ x y v u,
      (Quot.mk _ ⟨u₀, hu₀⟩ : TriangleClass Tα Tβ Tγ x y v) = Quot.mk _ ⟨u, hu⟩)
    (hreg : ∀ᶠ n in f, ∀ w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (F n)
        (Quot.mk _ ⟨u₀, hu₀⟩ : TriangleClass Tα Tβ Tγ x y v),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension w) puncturedTriangle ∧
        ∃ K > 0, IsPieceTriangle e x y v K w)
    {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u₀)
    (h0 : Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) (0, ξ₀) = 0)
    (hbij : Function.Bijective (fderiv ℝ (fun η =>
      Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) (0, η)) ξ₀)) :
    ∃ U ∈ 𝓝 u₀, ∃ u : ι → C(closedBall (0 : ℂ) 1, X), Tendsto u f (𝓝 u₀) ∧
      ∀ᶠ n in f, u n ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (F n)
          (Quot.mk _ ⟨u₀, hu₀⟩ : TriangleClass Tα Tβ Tγ x y v) ∧
        IsRegularTriangle p (F n) Tα Tβ Tγ x y v (u n) ∧
        ∀ w ∈ U, w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (F n)
          (Quot.mk _ ⟨u₀, hu₀⟩ : TriangleClass Tα Tβ Tγ x y v) → w = u n := by
  classical
  set c : TriangleClass Tα Tβ Tγ x y v := Quot.mk _ ⟨u₀, hu₀⟩ with hc
  -- the radii
  obtain ⟨r₀, hr₀, hle⟩ := hξ₀.1
  set r₁ := max r₀ 0
  have hr₁ : r₁ < ρ := max_lt hr₀ h.radius_pos
  obtain ⟨r, hr, hrρ⟩ := exists_between hr₁
  have hr₁' : ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r₁ := fun q => by
    by_cases hq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ)
    · exact (hle q (puncturedStrip_zero ▸ hq)).trans (le_max_left _ _)
    · rw [Punctured.rep_of_notMem ξ₀ hq, norm_zero]; exact le_max_right _ _
  have hbound : ∀ q, ‖Punctured.rep ξ₀ q‖ + (r - r₁) ≤ r := fun q => by linarith [hr₁' q]
  -- the zeros near the section
  obtain ⟨δ, hδ, η, hη, hev⟩ := Punctured.exists_persistent_zero hp hp' hco₀ hco (mem_univ _) hrρ
    (sub_pos.2 hr) hbound h0 (hclose r hrρ) hbij
  obtain ⟨Kp, hKp, hsup⟩ := Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_zero) hp hp'
  have hsmall : ∀ m > 0, ∀ᶠ n in f, ∀ q,
      ‖Punctured.rep (η n) q - Punctured.rep ξ₀ q‖ ≤ m := fun m hm => by
    have hlim : Tendsto (fun n => Kp * ‖η n - ξ₀‖) f (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hη).const_mul Kp
    filter_upwards [hlim.eventually_le_const hm] with n hn q
    refine le_trans ?_ ((hsup (η n - ξ₀) q).trans hn)
    rw [map_sub, Pi.sub_apply]
  -- their triangles
  obtain ⟨hxT, hyT, hvT⟩ := hu₀.vertices_mem
  have hexists : ∀ᶠ n in f, ∃ u : C(closedBall (0 : ℂ) 1, X),
      IsWhitneyTriangle Tα Tβ Tγ x y v u ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
          F n z (diskExtension u z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ))) ∧
      IsTriangleSection Φ ρ (Punctured.rep (η n)) u := by
    filter_upwards [hev, hsmall _ (sub_pos.2 hr)] with n hn hs
    refine exists_triangle_of_zero hp hp' h (hco n) (hsq n) hxT hyT hvT ⟨r, hrρ, fun q => ?_⟩ hn.1
    linarith [hbound q, hs q, norm_le_norm_add_norm_sub' (Punctured.rep (η n) q)
      (Punctured.rep ξ₀ q)]
  have : Nonempty C(closedBall (0 : ℂ) 1, X) := ⟨u₀⟩
  choose! u hu using fun n (hn : ∃ u : C(closedBall (0 : ℂ) 1, X),
      IsWhitneyTriangle Tα Tβ Tγ x y v u ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
          F n z (diskExtension u z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ))) ∧
      IsTriangleSection Φ ρ (Punctured.rep (η n)) u) => hn
  have hlim : Tendsto u f (𝓝 u₀) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δc, hδc, hdist⟩ := h.exists_dist_chart_le hrρ (half_pos hε)
    filter_upwards [hexists, hsmall _ (lt_min (sub_pos.2 hr) (half_pos hδc))] with n hn hs
    refine ((hu n hn).2.2.2.dist_le (hu n hn).1 hu₀ hξ₀ (half_pos hε).le fun q hq => hdist q hq _
      (mem_closedBall_zero_iff.2 ?_) _
      (mem_closedBall_zero_iff.2 ((hr₁' q).trans hr.le)) ?_).trans_lt (half_lt_self hε)
    · linarith [hbound q, (hs q).trans (min_le_left _ _),
        norm_le_norm_add_norm_sub' (Punctured.rep (η n) q) (Punctured.rep ξ₀ q)]
    · rw [dist_eq_norm]
      exact ((hs q).trans (min_le_right _ _)).trans_lt (half_lt_self hδc)
  have hmem : ∀ᶠ n in f, u n ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (F n) c := by
    filter_upwards [hexists, hlim.eventually hclass] with n hn hcl
    exact ⟨(hu n hn).1, (hcl (hu n hn).1).symm, (hu n hn).2.1, (hu n hn).2.2.1⟩
  -- they are regular
  let P := EuclideanSpace ℝ (Fin 0)
  let L := fderiv ℝ (fun η : Punctured.PuncturedSections d isSpaced_zero p =>
    Punctured.puncturedMap (triangleLead Φ fun _ : P => F₀)
      (triangleZero Φ fun _ : P => F₀) (0, η)) ξ₀
  have hfd : FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := by
    rw [LinearMap.ker_eq_bot.2 hbij.1]; infer_instance
  have hslice := fderiv_comp_inr_eq_slice
    (((Punctured.contDiffOn_puncturedMap hp hp' hco₀).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (mem_puncturedDomain_of_isTriangleSection h.radius_pos (mem_univ (0 : P)) hξ₀))
      ).differentiableAt (by simp))
  have hregular : ∀ᶠ n in f, IsRegularTriangle p (F n) Tα Tβ Tγ x y v (u n) :=
    eventually_isRegularTriangle hp hp' h hco₀ hco (fun r hr ε hε => (hclose r hr ε hε).mono
      fun n hn q hq w hw => ⟨(hn q hq w hw).1, (hn q hq w hw).2.2.1, (hn q hq w hw).2.1,
        (hn q hq w hw).2.2.2⟩) hξ₀ ⟨h0, by rw [hslice]; exact hbij.2⟩ (by rw [hslice]; exact hfd)
      hlim ((hev.and hexists).mono fun n hn => ⟨η n, (hu n hn.2).2.2.2, hn.1.1⟩)
  -- nearby triangles are among them
  set G : Filter (ι × C(closedBall (0 : ℂ) 1, X)) :=
    (f ×ˢ 𝓝 u₀) ⊓ 𝓟 {q | q.2 ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (F q.1) c}
  have hfst : Tendsto Prod.fst G f := tendsto_fst.mono_left inf_le_left
  have hsnd : Tendsto Prod.snd G (𝓝 u₀) := tendsto_snd.mono_left inf_le_left
  have hG : ∀ᶠ q in G, q.2 ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (F q.1) c :=
    mem_inf_of_right (mem_principal_self _)
  obtain ⟨Ur, hUr, hUread⟩ := exists_section_of_near (p := p) h he hp' hξ₀
  have hread : ∀ᶠ q in G, ∃ ζ : Punctured.PuncturedSections d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ζ) q.2 ∧
        trianglePuncturedMap Φ (F q.1) (0, ζ) = 0 := by
    filter_upwards [hG, hsnd.eventually_mem hUr, hfst.eventually hreg] with q hq hqU hqr
    obtain ⟨hsm, hK⟩ := hqr q.2 hq
    exact hUread (F q.1) (hsq q.1) q.2 hqU ⟨hq.1, hsm, hq.2.2.2⟩ hK
  choose! ζ hζ using fun (q : ι × C(closedBall (0 : ℂ) 1, X))
    (hq : ∃ ζ : Punctured.PuncturedSections d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ζ) q.2 ∧
        trianglePuncturedMap Φ (F q.1) (0, ζ) = 0) => hq
  have hζ' := hread.mono hζ
  have hclosed : IsClosed (range L) := by rw [hbij.2.range_eq]; exact isClosed_univ
  have hζt : Tendsto ζ G (𝓝 ξ₀) := by
    refine Punctured.tendsto_section_of_puncturedMap_eq_zero (η := ζ)
      (an := fun q => triangleLead Φ fun _ : P => F q.1)
      (bn := fun q => triangleZero Φ fun _ : P => F q.1) hp hp' hco₀ (fun q => hco q.1)
      (mem_univ _) hrρ (sub_pos.2 hr) hbound h0 hclosed ?_ ?_ ?_
    · exact fun ε hε => (hfst.eventually (hclose r hrρ ε hε)).mono fun q hq z hz w hw =>
        ⟨(hq z hz w hw).1, (hq z hz w hw).2.2.1, (hq z hz w hw).2.2.2⟩
    · exact fun m hm => ((eventually_norm_rep_sub_le h hξ₀ hsnd hm).and hζ').mono
        fun q hq => hq.1 _ hq.2.1
    · exact hζ'.mono fun q hq => hq.2
  have hball := closedBall_mem_nhds ξ₀ hδ
  have hsame : ∀ᶠ q in G, q.2 = u q.1 := by
    filter_upwards [hG, hζ', hζt.eventually_mem hball,
      hfst.eventually ((hev.and hexists).and (hη.eventually_mem hball))]
      with q hq hqζ hqb ⟨⟨hn, hne⟩, hnb⟩
    have heq : ζ q = η q.1 := hn.2 hqb hnb (hqζ.2.trans hn.1.symm)
    exact IsTriangleSection.unique hq.1 (hu q.1 hne).1 hqζ.1 (heq ▸ (hu q.1 hne).2.2.2)
  obtain ⟨A, hA, U, hU, hAU⟩ := mem_prod_iff.1 (eventually_inf_principal.1 hsame)
  exact ⟨U, hU, u, hlim, ((hmem.and hregular).and hA).mono fun n hn =>
    ⟨hn.1.1, hn.1.2, fun w hwU hw => hAU (mk_mem_prod hn.2 hwU) hw⟩⟩

end FurtherTheory.FloerNaturality
