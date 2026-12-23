/-
The pieces of the double of a cut surface, from the pieces of the surface.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Surface
import Canon.Lemmas.FurtherTheory.FRSGluing.CutPieces
import Canon.Lemmas.FurtherTheory.FRSGluing.Doubling

/-!
# Doubles of cut surfaces

Let a surface with boundary be cut along the middle of a band, with caps glued to the sides.  The
band and the caps are parts of a model surface.  If round spheres double the model, they give
annuli about circles in the double of the surface, and the double of the cut surface is the double
of the surface cut along these circles.

## Main results

* `FurtherTheory.FRSGluing.exists_cutPieces`: the pieces of the double of the cut surface.
-/

open BordismB Set
open DefectTQFT.FRS (CutSurface side)
open DefectTQFT.RoundSphere (S2)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FRSGluing

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {oX : Manifold.Orientation (𝓡∂ 2) X}

/-- A double has a point if the surface has one. -/
theorem IsDoubling.nonempty {h : X → ℝ} {S : ClosedOrientedManifold 2} {i : C(S.carrier, X × ℝ)}
    (hd : IsDoubling oX h S i) [Nonempty X] : Nonempty S.carrier := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨s, -⟩ : (x, √(h x)) ∈ range i := by
    rw [hd.range_incl]
    exact Real.sq_sqrt (hd.isBoundaryDefining.nonneg x)
  exact ⟨s⟩

variable [T2Space X] {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
  {oP : Manifold.Orientation (𝓡∂ 2) P} {f : P → X} {z : P → ℝ} {ε : ℝ}
  (Y : CutSurface oX oP f z ε) {S S' S₀ : ClosedOrientedManifold 2} {h : X → ℝ}
  {i : C(S.carrier, X × ℝ)} {h' : Y.carrier → ℝ} {i' : C(S'.carrier, Y.carrier × ℝ)} {h₀ : P → ℝ}
  {i₀ : C(S₀.carrier, P × ℝ)}

/-- **The pieces of the double of a cut surface.**  The spheres `e j` make up the double of the
model `P` of the band and of the caps. -/
theorem exists_cutPieces (hd : IsDoubling oX h S i) (hd' : IsDoubling Y.orientation h' S' i')
    (hd₀ : IsDoubling oP h₀ S₀ i₀) [Nonempty P] (hε : 0 < ε ∧ ε < 1) (hz : Continuous z)
    (hf : ∀ p, |z p| < ε → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f p ∧ oP.PreservesAt oX f p)
    (hfi : InjOn f {p | |z p| < ε}) {ι : Type} [Finite ι] {e : ι → S2 → S₀.carrier}
    (he : ∀ j u, IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := S₀) (e j) u)
    (hei : ∀ j l u v, e j u = e l v → j = l ∧ u = v) (hes : ∀ s, ∃ j u, e j u = s)
    (hez : ∀ j u, z (i₀ (e j u)).1 = height u) :
    ∃ (F : ι → S2 → S.carrier) (K : CutPieces (M := S) F ε S'),
      (∀ j u, |height u| < ε → (i (F j u)).1 = f (i₀ (e j u)).1 ∧
        SignType.sign (i (F j u)).2 = SignType.sign (i₀ (e j u)).2) ∧
      (∀ j b, ∀ u ∈ polarCap ε b, (i' (K.cap j b u)).1 = Y.cap b (i₀ (e j u)).1 ∧
        SignType.sign (i' (K.cap j b u)).2 = SignType.sign (i₀ (e j u)).2) ∧
      ∀ s ∉ equators F, (i' (K.rest s)).1 = Y.rest (i s).1 ∧
        SignType.sign (i' (K.rest s)).2 = SignType.sign (i s).2 := by
  have : Nonempty X := ‹Nonempty P›.map f
  have : Nonempty Y.carrier := ‹Nonempty P›.map (Y.cap true)
  have := hd.nonempty
  have := hd'.nonempty
  obtain ⟨a, ha⟩ := hd₀.exists_lift hd (isOpen_lt hz.abs continuous_const) hf
  choose c hc using fun b => hd₀.exists_lift hd' (U := {p | -ε < side b * z p})
    (isOpen_lt continuous_const (continuous_const.mul hz)) (Y.cap_spec b)
  obtain ⟨g, hg⟩ := hd.exists_lift hd' Y.isClosed_cut.isOpen_compl Y.rest_spec
  have hF : ∀ j u, |height u| < ε → (i (a (e j u))).1 = f (i₀ (e j u)).1 ∧
      SignType.sign (i (a (e j u))).2 = SignType.sign (i₀ (e j u)).2 ∧
      IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := S) (fun u => a (e j u)) u :=
    fun j u hu => by
      obtain ⟨h1, h2, h3, h4⟩ := ha (e j u) (by rwa [mem_ofPred_eq, hez])
      exact ⟨h1, h2, h3.comp u (he j u).1, h4.comp (he j u).2 (h3.mdifferentiableAt (by simp))
        ((he j u).1.mdifferentiableAt (by simp))⟩
  have hC : ∀ j b, ∀ u ∈ polarCap ε b, (i' (c b (e j u))).1 = Y.cap b (i₀ (e j u)).1 ∧
      SignType.sign (i' (c b (e j u))).2 = SignType.sign (i₀ (e j u)).2 ∧
      IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := S') (fun u => c b (e j u)) u :=
    fun j b u hu => by
      obtain ⟨h1, h2, h3, h4⟩ := hc b (e j u) (by rw [mem_ofPred_eq, hez]; exact hu)
      exact ⟨h1, h2, h3.comp u (he j u).1, h4.comp (he j u).2 (h3.mdifferentiableAt (by simp))
        ((he j u).1.mdifferentiableAt (by simp))⟩
  have hz0 : ∀ {p}, z p = 0 → |z p| < ε := fun hp => by rw [hp, abs_zero]; exact hε.1
  -- a point of the model with a sign that fits is below a point of a sphere
  have hover : ∀ {p σ}, (σ = 0 ↔ p ∈ (𝓡∂ 2).boundary P) → ∃ j u, height u = z p ∧
      (i₀ (e j u)).1 = p ∧ SignType.sign (i₀ (e j u)).2 = σ := fun hσ => by
    obtain ⟨s₀, rfl, h2⟩ := hd₀.exists_over hσ
    obtain ⟨j, u, rfl⟩ := hes s₀
    exact ⟨j, u, (hez j u).symm, rfl, h2⟩
  have hmem : ∀ s, s ∈ equators (fun j u => a (e j u)) ↔ (i s).1 ∈ f '' {p | z p = 0} :=
    fun s => by
      rw [mem_equators_iff]
      constructor
      · rintro ⟨j, u, hu, rfl⟩
        exact ⟨_, (hez j u).trans hu, (hF j u (by rw [hu, abs_zero]; exact hε.1)).1.symm⟩
      · rintro ⟨p, hp, hps⟩
        obtain ⟨j, u, hu, h1, h2⟩ := hover (p := p) (σ := SignType.sign (i s).2) (by
          rw [sign_eq_zero_iff, hd.snd_eq_zero_iff, ← hps]
          exact ((hf p (hz0 hp)).1.isBoundaryPoint_iff (by simp)).symm)
        have hu0 : height u = 0 := hu.trans hp
        have hs := hF j u (by rw [hu0, abs_zero]; exact hε.1)
        exact ⟨j, u, hu0, hd.eq_of (hs.1.trans ((congrArg f h1).trans hps)) (hs.2.1.trans h2)⟩
  have hnot : ∀ {s}, s ∉ equators (fun j u => a (e j u)) → (i s).1 ∈ (f '' {p | z p = 0})ᶜ :=
    fun hs h => hs ((hmem _).2 h)
  refine ⟨fun j u => a (e j u), {
    finite_index := inferInstance
    width := hε
    collar_oriented := fun j u hu => (hF j u hu).2.2
    collar_injective := fun j l u v hu hv huv => ?_
    rest := g
    cap := fun j b u => c b (e j u)
    rest_oriented := fun s hs => (hg s (hnot hs)).2.2
    rest_injOn := fun s hs t ht hst => ?_
    cap_oriented := fun j b u hu => (hC j b u hu).2.2
    cap_injective := fun j l b b' u hu v hv huv => ?_
    overlap := fun s hs j b u hu => ?_
    cover := fun s => ?_ }, fun j u hu => ⟨(hF j u hu).1, (hF j u hu).2.1⟩,
      fun j b u hu => ⟨(hC j b u hu).1, (hC j b u hu).2.1⟩,
      fun s hs => ⟨(hg s (hnot hs)).1, (hg s (hnot hs)).2.1⟩⟩
  · refine hei j l u v (hd₀.eq_of (hfi ?_ ?_ ?_) ?_)
    · rwa [mem_ofPred_eq, hez]
    · rwa [mem_ofPred_eq, hez]
    · rw [← (hF j u hu).1, huv, (hF l v hv).1]
    · rw [← (hF j u hu).2.1, huv, (hF l v hv).2.1]
  · obtain ⟨h1, h2, -⟩ := hg s (hnot hs)
    obtain ⟨h1', h2', -⟩ := hg t (hnot ht)
    exact hd.eq_of (Y.rest_injOn (hnot hs) (hnot ht) (by rw [← h1, hst, h1']))
      (by rw [← h2, hst, h2'])
  · obtain ⟨hb, hp⟩ := Y.cap_injective b b' (i₀ (e j u)).1 (i₀ (e l v)).1 (by rw [hez]; exact hu)
      (by rw [hez]; exact hv) (by rw [← (hC j b u hu).1, huv, (hC l b' v hv).1])
    obtain ⟨hjl, huv'⟩ := hei j l u v (hd₀.eq_of hp (by
      rw [← (hC j b u hu).2.1, huv, (hC l b' v hv).2.1]))
    exact ⟨hjl, hb, huv'⟩
  · obtain ⟨h1, h2, -⟩ := hg s (hnot hs)
    obtain ⟨h1', h2', -⟩ := hC j b u hu
    have key := Y.overlap _ (hnot hs) b (i₀ (e j u)).1 (by rw [hez]; exact hu)
    rw [hez] at key
    constructor
    · intro hsu
      obtain ⟨hlt, hx⟩ := key.1 (by rw [← h1, hsu, h1'])
      have hu' := hF j u (abs_height_lt hε.1 hu hlt.le)
      exact ⟨hlt, hd.eq_of (hx.trans hu'.1.symm) (by rw [← h2, hsu, h2', hu'.2.1])⟩
    · rintro ⟨hlt, rfl⟩
      have hu' := hF j u (abs_height_lt hε.1 hu hlt.le)
      exact hd'.eq_of (h1.trans ((key.2 ⟨hlt, hu'.1⟩).trans h1'.symm))
        (h2.trans (hu'.2.1.trans h2'.symm))
  · rcases Y.cover (i' s).1 with ⟨x, hx, hxs⟩ | ⟨b, p, hp, hps⟩
    · obtain ⟨t, rfl, ht⟩ := hd.exists_over (y := x) (σ := SignType.sign (i' s).2) (by
        rw [sign_eq_zero_iff, hd'.snd_eq_zero_iff, ← hxs]
        exact ((Y.rest_spec x hx).1.isBoundaryPoint_iff (by simp)).symm)
      exact Or.inl ⟨t, fun h => hx ((hmem t).1 h),
        hd'.eq_of ((hg t hx).1.trans hxs) ((hg t hx).2.1.trans ht)⟩
    · obtain ⟨j, u, hu, h1, h2⟩ := hover (p := p) (σ := SignType.sign (i' s).2) (by
        rw [sign_eq_zero_iff, hd'.snd_eq_zero_iff, ← hps]
        exact ((Y.cap_spec b p hp).1.isBoundaryPoint_iff (by simp)).symm)
      have hu' : u ∈ polarCap ε b := by
        show -ε < side b * height u
        rwa [hu]
      exact Or.inr ⟨j, b, u, hu', hd'.eq_of ((hC j b u hu').1.trans ((congrArg _ h1).trans hps))
        ((hC j b u hu').2.1.trans h2)⟩

end FurtherTheory.FRSGluing

end
