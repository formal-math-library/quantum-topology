import Canon.Bridge.Proofs.Skein.LinkImage
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.BandFamilies

/-!
# Moving one framed closed curve inside a set

The proofs describe a link of annuli and Möbius bands by closed curves with a line field nowhere
tangent to them (`Canon.IsBandFamily`). Here one such curve moves inside a given set; curves that
move inside pairwise disjoint sets give an isotopy of links of bands.

## Main definitions and results

* `Published2.Links.BandLink.IsBandPath`: two framed closed curves are joined inside a set.
* `Published2.Links.BandLink.isBandPath_comp`: the image of a family of curves of a normed space.
* `Published2.Links.BandLink.isotopyStep_of_isBandPath`: from paths to an isotopy of links.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Published2.Links.BandLink

open Canon (IsBandFamily negVector curveVelocity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The framed closed curves `β` and `β'` are joined by a smooth family of framed closed curves
inside `V`. -/
def IsBandPath (V : Set M) (β β' : ℝ → TangentBundle I M) : Prop :=
  ∃ Φ : ℝ × ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ ∧
    (∀ u, IsBandFamily fun (_ : Fin 1) t => Φ (u, t)) ∧ (∀ u t, (Φ (u, t)).proj ∈ V) ∧
    (∀ t, Φ (0, t) = β t) ∧ ∀ t, Φ (1, t) = β' t

variable {V W : Set M} {β β' β'' : ℝ → TangentBundle I M}

/-- A path inside a set is one inside every larger set. -/
theorem IsBandPath.mono (h : IsBandPath V β β') (hVW : V ⊆ W) : IsBandPath W β β' := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  exact ⟨Φ, h1, h2, fun u t => hVW (h3 u t), h4⟩

/-- Two paths may be concatenated. -/
theorem IsBandPath.trans (h : IsBandPath V β β') (h' : IsBandPath V β' β'') :
    IsBandPath V β β'' := by
  obtain ⟨Φ, hs, hb, hV, h0, h1⟩ := h
  obtain ⟨Ψ, hs', hb', hV', h0', h1'⟩ := h'
  let a : ℝ → ℝ := fun u => Real.smoothTransition (3 * u)
  let b : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hbb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ => Φ (a p.1, p.2) :=
    hs.comp (contMDiff_iff_contDiff.2 ((ha.comp contDiff_fst).prodMk contDiff_snd))
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ => Ψ (b p.1, p.2) :=
    hs'.comp (contMDiff_iff_contDiff.2 ((hbb.comp contDiff_fst).prodMk contDiff_snd))
  have hmid : ∀ p : ℝ × ℝ, 1 / 3 < p.1 → p.1 < 2 / 3 → Φ (a p.1, p.2) = Ψ (b p.1, p.2) :=
    fun p l u => by
      simp only [a, b, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 3 * p.1),
        Real.smoothTransition.zero_of_nonpos (by linarith : 3 * p.1 - 2 ≤ 0), h1, h0']
  refine ⟨fun p => if p.1 ≤ 1 / 2 then Φ (a p.1, p.2) else Ψ (b p.1, p.2), fun p => ?_,
    fun u => ?_, fun u t => ?_, fun t => ?_, fun t => ?_⟩
  · rcases lt_or_ge p.1 (2 / 3) with hp | hp
    · refine (hF p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
      split_ifs with hq'
      · rfl
      · exact (hmid q (by linarith) hq).symm
    · refine (hG p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (1 / 3 : ℝ) < p.1 by linarith)] with q hq
      split_ifs with hq'
      · exact hmid q hq (by linarith)
      · rfl
  · by_cases h2 : u ≤ 1 / 2
    · simpa only [h2, if_true] using hb (a u)
    · simpa only [h2, if_false] using hb' (b u)
  · by_cases h2 : u ≤ 1 / 2
    · simpa only [h2, if_true] using hV (a u) t
    · simpa only [h2, if_false] using hV' (b u) t
  · simp only [a, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero, Real.smoothTransition.zero]
    exact h0 t
  · simp only [b, if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), h1']

/-- Two paths may be concatenated when the first ends where the second begins. -/
theorem IsBandPath.trans_of_eq {α α' : ℝ → TangentBundle I M} (h : IsBandPath V β α)
    (h' : IsBandPath V α' β') (e : ∀ t, α t = α' t) : IsBandPath V β β' :=
  h.trans (funext e ▸ h')

/-- The ends of a path may be rewritten. -/
theorem IsBandPath.congr {α α' : ℝ → TangentBundle I M} (h : IsBandPath V β β')
    (h0 : ∀ t, β t = α t) (h1 : ∀ t, β' t = α' t) : IsBandPath V α α' :=
  funext h0 ▸ funext h1 ▸ h

/-- The image of a tangent vector of a normed space. -/
def pushVector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (I : ModelWithCorners ℝ E H)
    (f : F → M) (p v : F) : TangentBundle I M :=
  ⟨f p, mfderiv 𝓘(ℝ, F) I f p v⟩

/-- The image of a smooth field of vectors is smooth. -/
theorem contMDiff_pushVector {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : F → M} (hf : ContMDiff 𝓘(ℝ, F) I ∞ f)
    {γ ν : F' → F} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContMDiff 𝓘(ℝ, F') I.tangent ∞ fun p => pushVector I f (γ p) (ν p) :=
  (hf.contMDiff_tangentMap (by simp)).comp (Skein.OtherBridge.contMDiff_tangentBundle_mk hγ hν)

omit [IsManifold I ∞ M] in
/-- Where the differential is injective, the image of a vector field independent of the velocity of
a curve is independent of the velocity of the image. -/
theorem linearIndependent_pushVector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → M} (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) {γ ν : ℝ → F} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (himm : Injective (mfderiv 𝓘(ℝ, F) I f (γ t)))
    (hind : LinearIndependent ℝ ![deriv γ t, ν t]) :
    LinearIndependent ℝ ![curveVelocity I (fun t => f (γ t)) t,
      mfderiv 𝓘(ℝ, F) I f (γ t) (ν t)] := by
  have hv : curveVelocity I (fun t => f (γ t)) t = mfderiv 𝓘(ℝ, F) I f (γ t) (deriv γ t) := by
    have h := mfderiv_comp t (hf.mdifferentiableAt (x := γ t) (by simp)) hγ.mdifferentiableAt
    refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
    rw [mfderiv_eq_fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, F) I f (γ t)) (fderiv_apply_one_eq_deriv (f := γ) (x := t))
  have h := hind.map' (mfderiv 𝓘(ℝ, F) I f (γ t)).toLinearMap (LinearMap.ker_eq_bot.2 himm)
  have e : ![curveVelocity I (fun t => f (γ t)) t, mfderiv 𝓘(ℝ, F) I f (γ t) (ν t)] =
      mfderiv 𝓘(ℝ, F) I f (γ t) ∘ ![deriv γ t, ν t] := by
    funext i
    fin_cases i
    · exact hv
    · rfl
  rw [e]
  exact h

/-- **The image of a moving curve.** A smooth map into the manifold carries a smooth family of
curves with vector fields of a normed space to a path of framed closed curves, if its differential
is injective along the curves and the images close up. -/
theorem isBandPath_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M}
    (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) {Γ ν : ℝ → ℝ → F}
    (hΓ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 q.2) (hν : ContDiff ℝ ∞ fun q : ℝ × ℝ => ν q.1 q.2)
    (himm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, Injective (mfderiv 𝓘(ℝ, F) I f (Γ r t)) ∧ f (Γ r t) ∈ V)
    (hper : ∀ r ∈ Icc (0 : ℝ) 1,
      (∀ t, pushVector I f (Γ r (t + 1)) (ν r (t + 1)) = pushVector I f (Γ r t) (ν r t)) ∨
        ∀ t, pushVector I f (Γ r (t + 1)) (ν r (t + 1)) =
          negVector I (pushVector I f (Γ r t) (ν r t)))
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t t', f (Γ r t) = f (Γ r t') → ∃ k : ℤ, t' = t + k)
    (hind : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, LinearIndependent ℝ ![deriv (Γ r) t, ν r t]) :
    IsBandPath V (fun t => pushVector I f (Γ 0 t) (ν 0 t))
      fun t => pushVector I f (Γ 1 t) (ν 1 t) := by
  have hT : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ =>
      pushVector I f (Γ (Real.smoothTransition p.1) p.2) (ν (Real.smoothTransition p.1) p.2) :=
    contMDiff_pushVector hf (hΓ.comp h1) (hν.comp h1)
  refine ⟨_, hsm, fun u => ⟨fun _ => ?_, fun _ => hper _ (hT u), fun i j s t h =>
    ⟨Subsingleton.elim i j, hinj _ (hT u) s t h⟩, fun _ t => ?_⟩, fun u t => (himm _ (hT u) t).2,
    fun t => by simp only [Real.smoothTransition.zero],
    fun t => by simp only [Real.smoothTransition.one]⟩
  · exact hsm.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))
  · have hΓr : ContDiff ℝ ∞ (Γ (Real.smoothTransition u)) :=
      hΓ.comp (contDiff_const.prodMk contDiff_id)
    exact linearIndependent_pushVector hf (hΓr.differentiable (by simp) t) (himm _ (hT u) t).1
      (hind _ (hT u) t)

/-- **Curves moving inside pairwise disjoint sets give an isotopy of links of bands**, up to
numbering, directions and signs. -/
theorem isotopyStep_of_isBandPath {n n' : ℕ} {band : Fin n → ℝ → TangentBundle I M}
    {band' : Fin n' → ℝ → TangentBundle I M} (hb : IsBandFamily band) (hb' : IsBandFamily band')
    {V : Fin n → Set M} (hV : Pairwise fun i j => Disjoint (V i) (V j)) (e : Fin n ≃ Fin n')
    (r s : Fin n → Bool)
    (h : ∀ i, IsBandPath (V i) (band i) fun t =>
      if s i then negVector I (band' (e i) (if r i then -t else t))
      else band' (e i) (if r i then -t else t)) :
    (⟨n, band, hb⟩ : Canon.BandLink I M).IsotopyStep ⟨n', band', hb'⟩ := by
  choose Φ hs hΦ hΦV h0 h1 using h
  refine ⟨e, r, s, Φ, hs, fun u => ⟨fun i => (hΦ i u).smooth 0, fun i => (hΦ i u).periodic 0,
    fun i j a b hab => ?_, fun i => (hΦ i u).independent 0⟩, h0, h1⟩
  have hij : i = j := by
    by_contra hij
    refine Set.disjoint_left.1 (hV hij) (hΦV i u a) ?_
    change (Φ i (u, a)).proj = (Φ j (u, b)).proj at hab
    rw [hab]
    exact hΦV j u b
  subst hij
  exact ⟨rfl, ((hΦ i u).injective 0 0 a b hab).2⟩

end Published2.Links.BandLink
