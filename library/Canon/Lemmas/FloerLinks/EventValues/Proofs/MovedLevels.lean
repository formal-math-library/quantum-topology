/-
Drawn links and their cobordisms moved by a motion of the plane.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.Knot.Cobordism.SpaceMap
import Canon.Lemmas.Knot.Cobordism.SweptIsotopy
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Drawn links moved by motions of the plane

A supported motion of the plane moves space over it, keeping the heights.  What draws a link,
followed by a stage of the motion, draws the moved link.  A cobordism swept out by links goes, by
an isotopy relative to the boundary, to its image under stages of the motion that return to the
first one at both ends.

## Main results

* `FloerLinks.EventValues.exists_spaceMotion`, `FloerLinks.EventValues.draws_moved`.
* `FloerLinks.EventValues.exists_levels`: a traced cobordism, with resting ends, as swept out.
* `FloerLinks.EventValues.isotopicB_of_moved_levels`.
-/

noncomputable section

open Set Function FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.EventValues

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- A point of space is its projection and its height. -/
theorem eq_of_planeProj_eq {x y : E3} (h : planeProj x = planeProj y) (h₂ : x 2 = y 2) :
    x = y := by
  simp only [planeProj, Prod.mk.injEq] at h
  ext k
  fin_cases k
  · exact h.1
  · exact h.2
  · exact h₂

/-- **The motion of space over a motion of the plane.** -/
theorem exists_spaceMotion {O : Set (ℝ × ℝ)} {Θ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ (G : ℝ → E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (g : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      ContDiff ℝ ∞ (fun p : ℝ × E3 => G p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E3 => (G p.1).symm p.2) ∧
      Continuous (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) ∧ (∀ t x, g t x = Θ t x) ∧
      (∀ x, G 0 x = x) ∧ (∀ t x, planeProj (G t x) = g t (planeProj x)) ∧
      ∀ t x, G t x 2 = x 2 := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let lift : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → E3 → E3 := fun T t x =>
    !₂[(T t (x 0, x 1)).1, (T t (x 0, x 1)).2, x 2]
  have hsm : ∀ {T : ℝ → ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ (uncurry T) →
      ContDiff ℝ ∞ fun p : ℝ × E3 => lift T p.1 p.2 := fun {T} hT => by
    have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 k := fun k =>
      (contDiff_piLp_apply (𝕜 := ℝ) (p := 2)).comp contDiff_snd
    have h1 : ContDiff ℝ ∞ fun p : ℝ × E3 => T p.1 (p.2 0, p.2 1) :=
      hT.comp (contDiff_fst.prodMk ((hk 0).prodMk (hk 1)))
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · simpa [lift] using h1.fst
    · simpa [lift] using h1.snd
    · simpa [lift] using hk 2
  have hli : ∀ {S T : ℝ → ℝ × ℝ → ℝ × ℝ}, (∀ t x, S t (T t x) = x) →
      ∀ t x, lift S t (lift T t x) = x := fun {S T} h t x => by
    ext k
    fin_cases k <;> simp [lift, h]
  have hone : ∀ {T : ℝ → ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ (uncurry T) → ∀ t,
      ContDiff ℝ ∞ (lift T t) := fun hT t => (hsm hT).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun t => ⟨⟨lift Θ t, lift Θ' t, hli (fun t x => (hinv t x).1) t,
      hli (fun t x => (hinv t x).2) t⟩, contMDiff_iff_contDiff.2 (hone hΘ.1 t),
      contMDiff_iff_contDiff.2 (hone hΘ'.1 t)⟩,
    fun t => ⟨⟨Θ t, Θ' t, fun x => (hinv t x).1, fun x => (hinv t x).2⟩,
      (hΘ.contDiff t).continuous, (hΘ'.contDiff t).continuous⟩,
    hsm hΘ.1, hsm hΘ'.1, hΘ.1.continuous, fun t x => rfl, fun x => ?_, fun t x => ?_,
    fun t x => ?_⟩
  · show lift Θ 0 x = x
    refine eq_of_planeProj_eq ?_ (by simp [lift])
    simp [lift, planeProj, hΘ.2.1]
  · show planeProj (lift Θ t x) = Θ t (planeProj x)
    simp [lift, planeProj]
  · show lift Θ t x 2 = x 2
    simp [lift]

/-- A regular projection stays regular over a diffeomorphism of the plane. -/
theorem exists_projection_moved
    {L : Knot.Link 𝓘(ℝ, E3) E3 n} (hL : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L)
    (G : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g.symm)
    (hproj : ∀ x, planeProj (G x) = g (planeProj x)) (hz : ∀ x, G x 2 = x 2) :
    ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (L.mapDiffeo G) := by
  obtain ⟨P, hP, hover⟩ := hL
  let f : ((ℝ × ℝ) → ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun T x =>
    !₂[(T (x 0, x 1)).1, (T (x 0, x 1)).2]
  have hfs : ∀ {T : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ T → ContDiff ℝ ∞ (f T) := fun {T} hT => by
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => T (x 0, x 1) :=
      hT.comp ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2)).prodMk
        (contDiff_piLp_apply (𝕜 := ℝ) (p := 2)))
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · simpa [f] using h1.fst
    · simpa [f] using h1.snd
  have hfi : ∀ {S T : ℝ × ℝ → ℝ × ℝ}, (∀ x, S (T x) = x) → ∀ x, f S (f T x) = x :=
    fun {S T} h x => by
      ext k
      fin_cases k <;> simp [f, h]
  let e : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) :=
    ⟨⟨f g, f g.symm, hfi g.symm_apply_apply, hfi g.apply_symm_apply⟩,
      contMDiff_iff_contDiff.2 (hfs hg), contMDiff_iff_contDiff.2 (hfs hg')⟩
  have he : ∀ x, e (Diagram.vertProj x) = Diagram.vertProj (G x) := fun x => by
    have h := hproj x
    simp only [planeProj] at h
    show f g (Diagram.vertProj x) = _
    ext k
    fin_cases k <;> simp [f, Diagram.vertProj, ← h]
  refine ⟨P.mapDiffeo e, fun i t => ?_, fun i j s t hst hne => ?_⟩
  · show e (P i t) = Diagram.vertProj (L.mapDiffeo G i t)
    rw [hP i t, he, Knot.Link.mapDiffeo_apply]
  · rw [Knot.Link.mapDiffeo_apply, Knot.Link.mapDiffeo_apply, hz, hz]
    exact hover i j s t (e.injective hst) hne

/-- **What draws a link, followed by a stage of a motion of the plane, draws the moved link.** -/
theorem draws_moved {D : GlFoam.DrawnDiagram} {L : Knot.Link 𝓘(ℝ, E3) E3 n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) {O : Set (ℝ × ℝ)} {Θ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hΘ : Manifold.IsSupportedFamily O Θ) {G : ℝ → E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3}
    {g : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hg : Continuous fun p : ℝ × (ℝ × ℝ) => g p.1 p.2)
    (hgΘ : ∀ t x, g t x = Θ t x) (hproj : ∀ t x, planeProj (G t x) = g t (planeProj x))
    (hz : ∀ t x, G t x 2 = x 2) (t : ℝ) :
    Draws D (L.mapDiffeo (G t)) (h.trans (g t)) := by
  obtain ⟨⟨ψ, hψ⟩, hP, comp, u, hu, hjoin, hall, hover⟩ := hD
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hgs : ContDiff ℝ ∞ (g t) := (funext (hgΘ t) : ⇑(g t) = Θ t) ▸ hΘ.contDiff t
  have hgs' : ContDiff ℝ ∞ (g t).symm := by
    have e : ⇑(g t).symm = Θ' t := funext fun x => (g t).injective (by
      rw [Homeomorph.apply_symm_apply, hgΘ, (hinv t x).2])
    rw [e]
    exact hΘ'.contDiff t
  refine ⟨⟨⟨fun s => (ψ.toFun s).trans (g (s * t)), ?_, fun x => ?_⟩, fun x => ?_⟩,
    exists_projection_moved hP (G t) hgs hgs' (hproj t) (hz t), comp, u, fun e => ?_,
    fun e e' he => ?_, fun i θ => ?_, fun c s hs s' hs' he => ?_⟩
  · show Continuous fun p : ℝ × (ℝ × ℝ) => g (p.1 * t) (ψ.1 p.1 p.2)
    exact hg.comp ((continuous_fst.mul continuous_const).prodMk ψ.2.1)
  · show g (0 * t) (ψ.toFun 0 x) = x
    rw [zero_mul, show ψ.toFun 0 x = x from ψ.2.2 x, hgΘ, hΘ.2.1]
  · show g (1 * t) (ψ.toFun 1 x) = g t (h x)
    rw [one_mul, hψ]
  · obtain ⟨h1, h2, h3⟩ := hu e
    exact ⟨h1, h2, fun s hs => by rw [Knot.Link.mapDiffeo_apply, hproj, h3 s hs]; rfl⟩
  · simp only [Knot.Link.mapDiffeo_apply, hjoin e e' he]
  · obtain ⟨e, s, hs, he⟩ := hall i θ
    exact ⟨e, s, hs, by simp only [Knot.Link.mapDiffeo_apply, he]⟩
  · simp only [Knot.Link.mapDiffeo_apply, hz]
    exact hover c s hs s' hs' he

section Levels

variable {n₀ n₁ : ℕ} {K : Knot.Link 𝓘(ℝ, E3) E3 n₀} {K' : Knot.Link 𝓘(ℝ, E3) E3 n₁}

/-- Up to the time `0` a cobordism has the points of its first link. -/
theorem mem_iff_of_nonpos (S : Knot.LinkCobordism K K') {t : ℝ} (ht : t ≤ 0) (x : E3) :
    (x, t) ∈ S.carrier ↔ x ∈ K.carrier :=
  let ⟨_, hε, hb⟩ := S.bottom'
  (hb t (lt_of_le_of_lt ht hε)).1 x

/-- From the time `1` on a cobordism has the points of its last link. -/
theorem mem_iff_of_one_le (S : Knot.LinkCobordism K K') {t : ℝ} (ht : 1 ≤ t) (x : E3) :
    (x, t) ∈ S.carrier ↔ x ∈ K'.carrier :=
  let ⟨ε, hε, htop⟩ := S.top'
  (htop t (by linarith)).1 x

/-- A cobordism whose levels at the times of the unit interval are a smooth family of links has
a smooth family of links as its levels at all times. -/
theorem exists_levels (S : Knot.LinkCobordism K K') {Φ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 n}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier) :
    ∃ Ψ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 n, (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Ψ p.1 i p.2) ∧
      ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Ψ t).carrier := by
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := S.top'
  set ε := min (min ε₀ ε₁) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have h₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hh : ε ≤ 1 / 2 := min_le_right _ _
  set θ : ℝ → ℝ := fun t =>
    Knot.smoothStep (ε / 3) ε t * t * (1 - Knot.smoothStep (1 - ε) (1 - ε / 3) t) +
    Knot.smoothStep (1 - ε) (1 - ε / 3) t with hθdef
  have hθs : ContDiff ℝ ∞ θ :=
    (((Knot.contDiff_smoothStep _ _).mul contDiff_id).mul
      (contDiff_const.sub (Knot.contDiff_smoothStep _ _))).add (Knot.contDiff_smoothStep _ _)
  refine ⟨fun t => Φ (θ t), fun i => (hΦ i).comp ((hθs.comp contDiff_fst).prodMk contDiff_snd),
    fun t x => ?_⟩
  have a0 := Knot.smoothStep_nonneg (ε / 3) ε t
  have a1 := Knot.smoothStep_le_one (ε / 3) ε t
  have b0 := Knot.smoothStep_nonneg (1 - ε) (1 - ε / 3) t
  have b1 := Knot.smoothStep_le_one (1 - ε) (1 - ε / 3) t
  show _ ↔ x ∈ (Φ (θ t)).carrier
  rcases lt_or_ge t ε with h | h
  · have eθ : θ t = Knot.smoothStep (ε / 3) ε t * t := by
      simp [θ, Knot.smoothStep_of_le (show 1 - ε < 1 - ε / 3 by linarith)
        (show t ≤ 1 - ε by linarith)]
    have hmem : 0 ≤ θ t ∧ θ t < ε := by
      rcases le_or_gt t (ε / 3) with h' | h'
      · rw [eθ, Knot.smoothStep_of_le (by linarith) h', zero_mul]
        exact ⟨le_rfl, hε⟩
      · rw [eθ]
        constructor <;> nlinarith
    rw [← hS (θ t) ⟨hmem.1, by linarith [hmem.2]⟩, (hb t (by linarith)).1 x,
      (hb (θ t) (by linarith [hmem.2])).1 x]
  · have eA : Knot.smoothStep (ε / 3) ε t = 1 := Knot.smoothStep_of_ge (by linarith) h
    rcases le_or_gt t (1 - ε) with h' | h'
    · have eθ : θ t = t := by
        simp [θ, eA, Knot.smoothStep_of_le (show 1 - ε < 1 - ε / 3 by linarith) h']
      rw [eθ]
      exact hS t ⟨by linarith, by linarith⟩ x
    · have eθ : θ t = t * (1 - Knot.smoothStep (1 - ε) (1 - ε / 3) t) +
          Knot.smoothStep (1 - ε) (1 - ε / 3) t := by simp [θ, eA]
      have hmem : 1 - ε < θ t ∧ θ t ≤ 1 := by
        rcases le_or_gt (1 - ε / 3) t with h'' | h''
        · rw [eθ, Knot.smoothStep_of_ge (by linarith) h'']
          constructor <;> linarith
        · rw [eθ]
          constructor <;> nlinarith
      rw [← hS (θ t) ⟨by linarith [hmem.1], hmem.2⟩, (htop t (by linarith)).1 x,
        (htop (θ t) (by linarith [hmem.1])).1 x]

/-- **Moved levels give an isotopic cobordism.**  The stages by which the levels are moved
return to the first one before `0` and after `1`. -/
theorem isotopicB_of_moved_levels (S S' : Knot.LinkCobordism K K')
    {Ψ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 n} (hΨ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Ψ p.1 i p.2)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Ψ t).carrier)
    {G : ℝ → E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3} (hG : ContDiff ℝ ∞ fun p : ℝ × E3 => G p.1 p.2)
    (hG' : ContDiff ℝ ∞ fun p : ℝ × E3 => (G p.1).symm p.2) (hG0 : ∀ x, G 0 x = x)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : ∀ t, t ≤ 0 ∨ 1 ≤ t → a t = 0)
    (hS' : ∀ t x, (x, t) ∈ S'.carrier ↔ ((G (a t)).symm x, t) ∈ S.carrier) : S.IsotopicB S' := by
  have harg : ContDiff ℝ ∞ fun p : ℝ × (E3 × ℝ) => (p.1 * a p.2.2, p.2.1) :=
    (contDiff_fst.mul (ha.comp contDiff_snd.snd)).prodMk contDiff_snd.fst
  have hs1 : ContDiff ℝ ∞ fun p : ℝ × (E3 × ℝ) => (G (p.1 * a p.2.2) p.2.1, p.2.2) :=
    (hG.comp harg).prodMk contDiff_snd.snd
  have hs2 : ContDiff ℝ ∞ fun p : ℝ × (E3 × ℝ) => ((G (p.1 * a p.2.2)).symm p.2.1, p.2.2) :=
    (hG'.comp harg).prodMk contDiff_snd.snd
  let ψ : ℝ → (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ) := fun u =>
    ⟨⟨fun p => (G (u * a p.2) p.1, p.2), fun p => ((G (u * a p.2)).symm p.1, p.2),
        fun p => by simp, fun p => by simp⟩,
      contMDiff_iff_contDiff.2 (hs1.comp (contDiff_const.prodMk contDiff_id)),
      contMDiff_iff_contDiff.2 (hs2.comp (contDiff_const.prodMk contDiff_id))⟩
  refine Knot.LinkCobordism.isotopicB_of_image_eq S S' ψ hs1 (fun p => ?_) (fun u p hp => ?_) ?_
    fun p hp => ?_
  · show (G (0 * a p.2) p.1, p.2) = p
    rw [zero_mul, hG0]
  · show (G (u * a p.2) p.1, p.2) = p
    rw [ha0 _ hp, mul_zero, hG0]
  · ext ⟨x, t⟩
    rw [hS']
    constructor
    · rintro ⟨⟨y, s⟩, hy, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (G (1 * a s) y, s) = (x, t) from e)
      rwa [one_mul, Diffeomorph.symm_apply_apply]
    · intro hy
      refine ⟨_, hy, ?_⟩
      show (G (1 * a t) ((G (a t)).symm x), t) = (x, t)
      rw [one_mul, Diffeomorph.apply_symm_apply]
  · obtain ⟨x, t⟩ := p
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hS t x).1 hp)
    refine ⟨fun q => (Ψ q.2 i q.1, q.2),
      ((hΨ i).comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd,
      fun q => (hS _ _).2 (mem_iUnion.2 ⟨i, q.1, rfl⟩), fun q => ?_,
      ⟨(s, t), Prod.ext hs rfl⟩, (0, -1), Or.inl (by norm_num)⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨b, c⟩ := v
    rw [Knot.continuousLinearMap_apply_prodMk, Knot.Link.fderiv_traceMap_fst Ψ (hΨ i),
      Knot.Link.fderiv_traceMap_snd Ψ (hΨ i)] at hv
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    obtain rfl : c = 0 := by simpa using h2
    obtain rfl : b = 0 := by simpa [(Ψ q.2).deriv_ne_zero i q.1] using h1
    rfl

end Levels

end FloerLinks.EventValues

end
