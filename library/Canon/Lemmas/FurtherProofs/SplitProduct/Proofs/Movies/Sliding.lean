/-
A still link slid away along the plane.
-/
import Canon.Lemmas.FloerLinks.EventValues.Proofs.MovedLevels
import Canon.Lemmas.Lasagna.GlTwo.Natural.Square
import Canon.Lemmas.Lasagna.GlTwo.Split.Union
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.Commutes

/-!
# Sliding still links away

A motion of the plane that moves a half plane away and rests on another one draws a moved link by
the moved placement, so its track is an event with the identity as its map.  As tracks on one side
of a plane pass cobordisms on the other, a cobordism that acts on the right factor beside far
still links does so beside every still link left of a plane.

## Main definitions

* `FurtherProofs.SplitProduct.movedLink`: a drawn link with its link and placement moved.

## Main results

* `FurtherProofs.SplitProduct.exists_slide`: the motion.
* `FurtherProofs.SplitProduct.isMovieMap_moved`: moving with the plane has the identity as map.
* `FurtherProofs.SplitProduct.movieMap_splitMul_still`: **beside every still link left of a
  plane.**
-/

open Set GlFoam FoamCat Knot FloerLinks Lasagna.GlTwo
open FoamCat.PlaneBends (transIsotopy)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A translation of a half line that is undone right of a point, by diffeomorphisms of the
line that run with the time. -/
theorem exists_lineSlide {a c : ℝ} (hac : a < c) {M : ℝ} (hM : 0 ≤ M) :
    ∃ θ : ℝ → ℝ ≃ₜ ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => θ p.1 p.2) ∧
      (∀ t, ContDiff ℝ ∞ (θ t).symm) ∧ (∀ t x, t ≤ 1 / 3 → θ t x = x) ∧
      (∀ t, 2 / 3 ≤ t → θ t = θ 1) ∧ (∀ t x, θ t x ≤ x) ∧ (∀ t x, c ≤ x → θ t x = x) ∧
      ∀ x ≤ a, θ 1 x = x - M := by
  set s : ℝ → ℝ := fun x => Real.smoothTransition ((x - a) / (c - a))
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hmono : Monotone s := fun x y h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  set f : ℝ → ℝ → ℝ := fun t x => x - ramp t * M * (1 - s x)
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2 :=
    contDiff_snd.sub (((contDiff_ramp.comp contDiff_fst).mul contDiff_const).mul
      (contDiff_const.sub (hs.comp contDiff_snd)))
  have hd : ∀ t x, HasDerivAt (f t) (1 + ramp t * M * deriv s x) x := fun t x => by
    have h := (hasDerivAt_id' x).sub
      (((hs.differentiable (by simp) x).hasDerivAt.const_sub 1).const_mul (ramp t * M))
    exact h.congr_deriv (by ring)
  have hnn : ∀ t, 0 ≤ ramp t * M := fun t => mul_nonneg (ramp_mem t).1 hM
  have hpos : ∀ t x, 0 < 1 + ramp t * M * deriv s x := fun t x => by
    have := mul_nonneg (hnn t) (hmono.deriv_nonneg (x := x))
    linarith
  have hc : ∀ t, Continuous (f t) := fun t => (hf.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hle : ∀ t x, f t x ≤ x ∧ x - ramp t * M ≤ f t x := fun t x => by
    have h0 := Real.smoothTransition.nonneg ((x - a) / (c - a))
    have h1 := Real.smoothTransition.le_one ((x - a) / (c - a))
    constructor <;> simp only [f, s] <;>
      nlinarith [mul_nonneg (hnn t) (sub_nonneg.2 h1), mul_nonneg (hnn t) h0]
  have hsur : ∀ t, Function.Surjective (f t) := fun t =>
    (hc t).surjective
      (Filter.tendsto_atTop_mono (fun x => (hle t x).2)
        (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id))
      (Filter.tendsto_atBot_mono (fun x => (hle t x).1) Filter.tendsto_id)
  have hinc : ∀ t, StrictMono (f t) := fun t =>
    strictMono_of_hasDerivAt_pos (hd t) (hpos t)
  refine ⟨fun t => ((hinc t).orderIsoOfSurjective _ (hsur t)).toHomeomorph, hf, fun t => ?_,
    fun t x ht => ?_, fun t ht => ?_, fun t x => (hle t x).1, fun t x hx => ?_, fun x hx => ?_⟩
  · exact Homeomorph.contDiff_symm_deriv _ (fun x => (hpos t x).ne') (hd t)
      (hf.comp (contDiff_const.prodMk contDiff_id))
  · show f t x = x
    simp [f, ramp_of_le ht]
  · ext x
    show f t x = f 1 x
    simp [f, ramp_of_ge ht]
  · show f t x = x
    have h1 : s x = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hac)).2 (by linarith))
    simp [f, h1]
  · show f 1 x = x - M
    have h0 : s x = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 hac.le))
    simp [f, h0]

/-- **The motion of space that slides a half space away and rests on another one.** -/
theorem exists_slide {a c : ℝ} (hac : a < c) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (G : ℝ → R3 ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3) (g : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      ContDiff ℝ ∞ (fun p : ℝ × R3 => G p.1 p.2) ∧
      Continuous (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) ∧
      (∀ t, ContDiff ℝ ∞ (g t) ∧ ContDiff ℝ ∞ (g t).symm) ∧
      (∀ t x, planeProj (G t x) = g t (planeProj x)) ∧ (∀ t x, G t x 2 = x 2) ∧
      (∀ t x, t ≤ 1 / 3 → G t x = x) ∧ (∀ p, g 0 p = p) ∧ (∀ t x, 2 / 3 ≤ t → G t x = G 1 x) ∧
      (∀ t x, G t x 0 ≤ x 0) ∧ (∀ t x, c ≤ x 0 → G t x = x) ∧
      (∀ t p, c ≤ p.1 → g t p = p) ∧ ∀ x, x 0 ≤ a → G 1 x 0 = x 0 - M := by
  obtain ⟨θ, hθ, hθ', hθ0, hθ1, hθle, hθc, hθa⟩ := exists_lineSlide hac hM
  have hθt : ∀ t, ContDiff ℝ ∞ (θ t) := fun t => hθ.comp (contDiff_const.prodMk contDiff_id)
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : R3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
  let lift : (ℝ → ℝ) → R3 → R3 := fun f x => !₂[f (x 0), x 1, x 2]
  have hlift : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (lift f) := fun {f} hf =>
    contDiff_euclidean.2 fun k => by
      fin_cases k
      · simpa [lift, Function.comp_def] using hf.comp (hk 0)
      · simpa [lift] using hk 1
      · simpa [lift] using hk 2
  have hli : ∀ {f f' : ℝ → ℝ}, (∀ x, f (f' x) = x) → ∀ x, lift f (lift f' x) = x :=
    fun {f f'} h x => by
      ext k
      fin_cases k <;> simp [lift, h]
  refine ⟨fun t => ⟨⟨lift (θ t), lift (θ t).symm, hli (θ t).symm_apply_apply,
      hli (θ t).apply_symm_apply⟩, contMDiff_iff_contDiff.2 (hlift (hθt t)),
      contMDiff_iff_contDiff.2 (hlift (hθ' t))⟩,
    fun t => (θ t).prodCongr (Homeomorph.refl ℝ), ?_, ?_,
    fun t => ⟨((hθt t).comp contDiff_fst).prodMk contDiff_snd,
      ((hθ' t).comp contDiff_fst).prodMk contDiff_snd⟩,
    fun t x => ?_, fun t x => ?_, fun t x ht => ?_, fun p => ?_, fun t x ht => ?_, fun t x => ?_,
    fun t x hx => ?_, fun t p hp => ?_, fun x hx => ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × R3 => lift (θ p.1) p.2
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · simpa [lift, Function.comp_def] using hθ.comp (contDiff_fst.prodMk ((hk 0).comp contDiff_snd))
    · simpa [lift, Function.comp_def] using (hk 1).comp contDiff_snd
    · simpa [lift, Function.comp_def] using (hk 2).comp contDiff_snd
  · show Continuous fun p : ℝ × (ℝ × ℝ) => (θ p.1 p.2.1, p.2.2)
    exact (hθ.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd
  · show planeProj (lift (θ t) x) = _
    simp [lift, planeProj]
  · show lift (θ t) x 2 = x 2
    simp [lift]
  · show lift (θ t) x = x
    ext k
    fin_cases k <;> simp [lift, hθ0 t _ ht]
  · show (θ 0 p.1, p.2) = p
    rw [hθ0 0 _ (by norm_num)]
  · show lift (θ t) x = lift (θ 1) x
    rw [hθ1 t ht]
  · show lift (θ t) x 0 ≤ x 0
    simpa [lift] using hθle t (x 0)
  · show lift (θ t) x = x
    ext k
    fin_cases k <;> simp [lift, hθc t _ hx]
  · show (θ t p.1, p.2) = p
    rw [hθc t _ hp]
  · show lift (θ 1) x 0 = x 0 - M
    simpa [lift] using hθa _ hx

/-- A drawing followed by a diffeomorphism of the plane draws the moved link. -/
theorem draws_mapDiffeo {D : DrawnDiagram} {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) (G : R3 ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3)
    {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hi : ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = g p)
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g.symm)
    (hproj : ∀ x, planeProj (G x) = g (planeProj x)) (hz : ∀ x, G x 2 = x 2) :
    Draws D (L.mapDiffeo G) (h.trans g) := by
  obtain ⟨⟨ψ, hψ⟩, hP, comp, u, hu, hjoin, hall, hover⟩ := hD
  obtain ⟨φ, hφ⟩ := hi
  refine ⟨⟨transIsotopy ψ φ, fun x => ?_⟩,
    EventValues.exists_projection_moved hP G hg hg' hproj hz, comp, u,
    fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩, fun e e' he => ?_, fun i θ => ?_,
    fun c s hs s' hs' he => ?_⟩
  · show φ.toFun 1 (ψ.toFun 1 x) = g (h x)
    rw [hφ, hψ]
  · rw [Link.mapDiffeo_apply, hproj, (hu e).2.2 s hs]
    rfl
  · simp only [Link.mapDiffeo_apply, hjoin e e' he]
  · obtain ⟨e, s, hs, he⟩ := hall i θ
    exact ⟨e, s, hs, by simp only [Link.mapDiffeo_apply, he]⟩
  · simp only [Link.mapDiffeo_apply, hz]
    exact hover c s hs s' hs' he

/-- A drawn link with its link and its placement moved. -/
abbrev movedLink (X : DrawnLink)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws X.diagram L h) : DrawnLink :=
  ⟨X.diagram, X.uncoloured, X.apart, X.numComponents, L, h, hd⟩

variable {N : ℕ} {k : Type} [CommRing k]

/-- **Moving with the plane has the identity as its map.** -/
theorem isMovieMap_moved (X : DrawnLink)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hd : Draws X.diagram L h} {E : LinkCobordism X.link L}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hE : IsTracedBy X (movedLink X L h hd) E Φ)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (H t))
    (h0 : ∀ p, H 0 p = X.chart p) (h1 : ∀ p, H 1 p = h p) :
    IsMovieMap N k X (movedLink X L h hd) E LinearMap.id := by
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) X.uncoloured
  exact .event (E := E) (.inl ⟨PlaneIsotopy.refl, Equiv.refl _, F, Φ, H, hF.isIsotopyMap,
    (homologyMap_eq_id k F hid).symm, hE, hH, hdraw, fun p _ => h0 p, fun p _ => h1 p⟩)
    (LinkCobordism.SameFrames.refl E).isotopicB

/-- The placed points of a diagram are on the projection of its link. -/
theorem exists_chart_eq_planeProj (X : DrawnLink) {p : ℝ × ℝ}
    (hp : p ∈ diagramSupport X.diagram) :
    ∃ x ∈ X.link.carrier, X.chart p = planeProj x := by
  obtain ⟨-, -, comp, u, hu, -⟩ := X.draws
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  rw [segment_eq_image_lineMap] at he
  obtain ⟨s, hs, rfl⟩ := he
  exact ⟨_, mem_iUnion.2 ⟨_, _, rfl⟩, ((hu e).2.2 s hs).symm⟩

variable {X A A' : DrawnLink}

set_option maxHeartbeats 800000 in
/-- The union with a still link right of a plane, slid along. -/
theorem exists_slid_union {c : ℝ} {hd : ∀ i j s t, X.link i s ≠ A.link j t}
    {a : SameLink.Drawing (X.link.append A.link hd)} (ha : IsBeside X A a.toDrawnLink)
    (hA : ∀ x ∈ A.link.carrier, c < x 0) (hX : ∀ x ∈ X.link.carrier, x 0 < c)
    {G : ℝ → R3 ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ R3} {g : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hG : ContDiff ℝ ∞ fun p : ℝ × R3 => G p.1 p.2)
    (hg : Continuous fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (hg0 : ∀ p, g 0 p = p)
    (hsm : ∀ t, ContDiff ℝ ∞ (g t) ∧ ContDiff ℝ ∞ (g t).symm)
    (hproj : ∀ t x, planeProj (G t x) = g t (planeProj x)) (hz : ∀ t x, G t x 2 = x 2)
    (hle : ∀ t x, G t x 0 ≤ x 0) (hfix : ∀ t x, c ≤ x 0 → G t x = x)
    (hfix' : ∀ t p, c ≤ p.1 → g t p = p)
    {hXd : Draws X.diagram (X.link.mapDiffeo (G 1)) (X.chart.trans (g 1))}
    (S : LinkCobordism X.link (X.link.mapDiffeo (G 1)))
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ (X.link.mapDiffeo (G t)).carrier)
    (hs' : IsSeparated (linkOf (movedLink X _ _ hXd)) (linkOf A)) :
    ∃ (hd' : Draws a.diagram ((X.link.mapDiffeo (G 1)).append A.link hs'.disjoint)
        (a.chart.trans (g 1)))
      (C : LinkCobordism a.toDrawnLink.link ((X.link.mapDiffeo (G 1)).append A.link hs'.disjoint)),
      IsBeside (movedLink X _ _ hXd) A (movedLink a.toDrawnLink _ _ hd') ∧
      IsUnionOf (L := linkOf X) (L' := linkOf (movedLink X _ _ hXd)) (K := linkOf A)
        (K' := linkOf A) (U := linkOf a.toDrawnLink)
        (U' := linkOf (movedLink a.toDrawnLink _ _ hd')) C S (LinkCobordism.cylinder A.link) ∧
      IsMovieMap N k a.toDrawnLink (movedLink a.toDrawnLink _ _ hd') C LinearMap.id := by
  have hi : ∀ t, ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = g t p := fun t =>
    ⟨⟨fun s => g (s * t), hg.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd),
      fun p => by show g (0 * t) p = p; rw [zero_mul, hg0]⟩,
      fun p => by show g (1 * t) p = g t p; rw [one_mul]⟩
  have hdraw : ∀ t, Draws a.diagram ((X.link.append A.link hd).mapDiffeo (G t))
      (a.chart.trans (g t)) := fun t =>
    draws_mapDiffeo a.draws (G t) (hi t) (hsm t).1 (hsm t).2 (hproj t) (hz t)
  have hAfix : ∀ t j s, G t (A.link j s) = A.link j s := fun t j s =>
    hfix t _ (hA _ (mem_iUnion.2 ⟨j, s, rfl⟩)).le
  have hlink : (X.link.append A.link hd).mapDiffeo (G 1) =
      (X.link.mapDiffeo (G 1)).append A.link hs'.disjoint := by
    ext i s
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Link.mapDiffeo_apply, Link.append_castAdd, Link.append_castAdd, Link.mapDiffeo_apply]
    · rw [Link.mapDiffeo_apply, Link.append_natAdd, Link.append_natAdd, hAfix]
  have hd' := hlink ▸ hdraw 1
  have hSlt : ∀ p ∈ S.carrier, p.1 0 < c := fun p hp => by
    obtain ⟨i, s, e⟩ := mem_iUnion.1 ((hS p.1 p.2).1 hp)
    rw [← e, Link.mapDiffeo_apply]
    exact (hle _ _).trans_lt (hX _ (mem_iUnion.2 ⟨i, s, rfl⟩))
  obtain ⟨C, hC⟩ := exists_isUnionOf (L := linkOf X) (L' := linkOf (movedLink X _ _ hXd))
    (K := linkOf A) (K' := linkOf A) S (LinkCobordism.cylinder A.link) hSlt
    (fun p hp => hA _ hp) ⟨c, hX, hA⟩ hs'
  refine ⟨hd', C, ⟨?_, ha.sideBySide, fun p hp => ?_, fun p hp => ?_⟩, hC,
    isMovieMap_moved _ (Φ := fun t => (X.link.append A.link hd).mapDiffeo (G t))
      (H := fun t => a.chart.trans (g t)) ⟨fun i => ?_, fun t _ x => ?_⟩ ?_
      (fun t _ => hdraw t) (fun p => hg0 _) fun p => rfl⟩
  · exact Link.carrier_append _ _ hs'.disjoint
  · exact congrArg (g 1) (ha.chart_left hp)
  · show g 1 (a.chart p) = A.chart p
    obtain ⟨x, hx, e⟩ := exists_chart_eq_planeProj A hp
    rw [ha.chart_right hp, e]
    exact hfix' _ _ (hA x hx).le
  · exact hG.comp (f := fun p : ℝ × ℝ => (p.1, (X.link.append A.link hd) i p.2))
      (contDiff_fst.prodMk
        (((contMDiff_iff_contDiff.1 ((X.link.append A.link hd).contMDiff i))).comp contDiff_snd))
  · rw [hC.1, mem_union, hS, Link.carrier_mapDiffeo, Link.carrier_mapDiffeo, Link.carrier_append,
      image_union, mem_union]
    refine or_congr Iff.rfl ⟨fun hx => ⟨x, hx, hfix _ _ (hA x hx).le⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rwa [hfix _ _ (hA y hy).le]
  · exact hg.comp (continuous_fst.prodMk (a.chart.continuous.comp continuous_snd))

variable (hone : Ball.HasOneMovieMap N k)
include hone

set_option maxHeartbeats 800000 in
/-- **Beside every still link left of a plane** a cobordism acts on the right factor, if it does
beside far ones. -/
theorem movieMap_splitMul_still {c : ℝ} (hX : ∀ x ∈ X.link.carrier, x 0 < c)
    {R : LinkCobordism A.link A'.link} (hR : ∀ p ∈ R.carrier, c < p.1 0)
    (hcomm : Commutes N k A A' R) {hd : ∀ i j s t, X.link i s ≠ A.link j t}
    {hd' : ∀ i j s t, X.link i s ≠ A'.link j t} {a : SameLink.Drawing (X.link.append A.link hd)}
    {a' : SameLink.Drawing (X.link.append A'.link hd')} (ha : IsBeside X A a.toDrawnLink)
    (ha' : IsBeside X A' a'.toDrawnLink) {T : LinkCobordism a.toDrawnLink.link a'.toDrawnLink.link}
    (hT : IsStillUnion X T R) {f : KhR N k A.diagram →ₗ[k] KhR N k A'.diagram}
    {g : KhR N k a.diagram →ₗ[k] KhR N k a'.diagram} (hf : IsMovieMap N k A A' R f)
    (hg : IsMovieMap N k a.toDrawnLink a'.toDrawnLink T g) (x : KhR N k X.diagram)
    (y : KhR N k A.diagram) :
    g (splitMul N k ha.sideBySide x y) = splitMul N k ha'.sideBySide x (f y) := by
  obtain ⟨b, -, h⟩ := hcomm
  obtain ⟨a₀, ha₀c, ha₀⟩ : ∃ a₀ < c, ∀ x ∈ X.link.carrier, x 0 ≤ a₀ := by
    rcases X.link.carrier.eq_empty_or_nonempty with he | hne
    · exact ⟨c - 1, by linarith, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
    · obtain ⟨x, hx, hmax⟩ := X.link.isCompact_carrier.exists_isMaxOn hne
        (f := fun x : R3 => x 0) (by fun_prop)
      exact ⟨_, hX x hx, fun y hy => hmax hy⟩
  obtain ⟨hA, hA'⟩ := ends_subset (L := linkOf A) (L' := linkOf A') (P := fun x => c < x 0) hR
  obtain ⟨G, γ, hG, hγ, hsm, hproj, hz, hrest, hγ0, hlate, hle, hfix, hfix', hM⟩ :=
    exists_slide ha₀c (le_max_left 0 (a₀ - b + 1))
  have hXd : Draws X.diagram (X.link.mapDiffeo (G 1)) (X.chart.trans (γ 1)) :=
    draws_mapDiffeo X.draws (G 1) ⟨⟨γ, hγ, hγ0⟩, fun p => rfl⟩ (hsm 1).1 (hsm 1).2 (hproj 1)
      (hz 1)
  set Xm := movedLink X _ _ hXd
  have hXm : ∀ x ∈ Xm.link.carrier, x 0 < b ∧ x 0 < c := fun x hx => by
    rw [Link.carrier_mapDiffeo] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨?_, (hle 1 y).trans_lt (hX y hy)⟩
    rw [hM y (ha₀ y hy)]
    linarith [ha₀ y hy, le_max_right 0 (a₀ - b + 1)]
  have hs : IsSeparated (linkOf Xm) (linkOf A) := ⟨c, fun x hx => (hXm x hx).2, hA⟩
  have hs' : IsSeparated (linkOf Xm) (linkOf A') := ⟨c, fun x hx => (hXm x hx).2, hA'⟩
  set S := LinkCobordism.track (L₀ := X.link) (L₁ := Xm.link) (fun t => X.link.mapDiffeo (G t))
    ⟨fun i => hG.comp (f := fun p : ℝ × ℝ => (p.1, X.link i p.2)) (contDiff_fst.prodMk
      ((contMDiff_iff_contDiff.1 (X.link.contMDiff i)).comp contDiff_snd)),
      1 / 3, by norm_num, fun t ht => Link.ext fun i s => hrest t _ ht.le,
      fun t ht => Link.ext fun i s => hlate t _ (by linarith)⟩
  obtain ⟨hdm, C, hbm, hC, hCmap⟩ := exists_slid_union (N := N) (k := k) ha hA hX hG hγ hγ0 hsm
    hproj hz hle hfix hfix' (hXd := hXd) S (fun _ _ => Iff.rfl) hs
  obtain ⟨hdm', C', hbm', hC', hCmap'⟩ := exists_slid_union (N := N) (k := k) ha' hA' hX hG hγ
    hγ0 hsm hproj hz hle hfix hfix' (hXd := hXd) S (fun _ _ => Iff.rfl) hs'
  have hSlt : ∀ p ∈ S.carrier, p.1 0 < c := fun p hp => by
    obtain ⟨i, s, e⟩ := mem_iUnion.1 (hp : p.1 ∈ (X.link.mapDiffeo (G p.2)).carrier)
    rw [← e, Link.mapDiffeo_apply]
    exact (hle _ _).trans_lt (hX _ (mem_iUnion.2 ⟨i, s, rfl⟩))
  obtain ⟨Tm, hTm⟩ := exists_isUnionOf (L := linkOf Xm) (L' := linkOf Xm) (K := linkOf A)
    (K' := linkOf A') (LinkCobordism.cylinder Xm.link) R
    (fun p hp => (hXm _ hp).2) hR hs hs'
  obtain ⟨T₀, hT₀⟩ := exists_isUnionOf (L := linkOf X) (L' := linkOf Xm) (K := linkOf A)
    (K' := linkOf A') S R hSlt hR ⟨c, hX, hA⟩ hs'
  have h₁ := (isotopicB_union_interchange hSlt hR hT₀).1 (T₁ := C) (T₂ := Tm) hC hTm
  have h₂ := (isotopicB_union_interchange hSlt hR hT₀).2 (h := ⟨c, hX, hA'⟩) (T₁ := T)
    (T₂ := C') hT hC'
  obtain ⟨gm, hgm⟩ :=
    (hone (movedLink a.toDrawnLink _ _ hdm) (movedLink a'.toDrawnLink _ _ hdm') Tm).exists
  have hgg : g = gm := by
    have := (hone a.toDrawnLink (movedLink a'.toDrawnLink _ _ hdm') T₀).unique
      (.comp hg hCmap' h₂) (.comp hCmap hgm h₁)
    simpa using this
  rw [hgg]
  exact h Xm (movedLink a.toDrawnLink _ _ hdm) (movedLink a'.toDrawnLink _ _ hdm')
    (fun x hx => (hXm x hx).1) hbm hbm' Tm hTm f gm hf hgm x y

end FurtherProofs.SplitProduct

end
