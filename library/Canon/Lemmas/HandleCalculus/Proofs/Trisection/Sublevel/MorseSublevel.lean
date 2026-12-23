/-
Sublevels of Morse functions with only handles of index at most one below.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.OneMinimum
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.LowSystem
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseExistence

/-!
# Sublevels with handles of index at most one

On a connected closed four-manifold let zero separate the critical values of a Morse function of
index at most one from the others.  The minima are cancelled against saddles of index one without
changing the sublevel of zero until one is left; the sublevel is then a domain around one source
and saddles fed by it, hence a model.

## Main results

* `HandleCalculus.Trisect.exists_model_image_of_one_minimum`: a sublevel with one minimum inside.
* `HandleCalculus.Trisect.exists_model_image_of_morse`: the sublevel is a model.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {f : M → ℝ}

omit [ConnectedSpace M] in
/-- A sublevel with regular level, one minimum inside and otherwise only saddles of index one is
the image of a model, whatever the critical points outside. -/
theorem exists_model_image_of_one_minimum (o : ManifoldOrientation (𝓡 4) M)
    (hg : IsMorseFunction (𝓡 4) f)
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ i, HasMorseIndex 4 f p i)
    (hne : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ 0)
    (hlow : ∀ p i, IsCriticalPoint (𝓡 4) f p → HasMorseIndex 4 f p i → f p < 0 → i ≤ 1)
    (hone : {p | IsCriticalPoint (𝓡 4) f p ∧ f p < 0 ∧ HasMorseIndex 4 f p 0}.Subsingleton)
    (hnonempty : ∃ x, f x < 0) :
    ∃ (k : ℕ) (g : E4 → M), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k) ∧
      InjOn g (Trisection.model k) ∧ g '' Trisection.model k = {x | f x ≤ 0} := by
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hg fun p hp =>
    let ⟨i, hi⟩ := hidx p hp; ⟨i, hi.2⟩
  obtain ⟨X, φ, hX, hφ, -, -, hbr, -⟩ :=
    hX₀.exists_branches_to_ends (n := 3) hg (by norm_num) isClosed_empty fun _ hx => hx.elim
  have hzero : ∀ {p i}, IsLinearZero X p i → IsCriticalPoint (𝓡 4) f p ∧ HasMorseIndex 4 f p i :=
    fun {p i} h => have hp := hX.isCriticalPoint_of_field_eq_zero h.field_eq_zero
      ⟨hp, (hX.hasMorseIndex_iff hp).2 h⟩
  have hmono : ∀ {q x}, Tendsto (fun t => φ t x) atBot (𝓝 q) → f q ≤ f x := fun {q x} hlim => by
    have := (hX.monotone_height hφ hg.1 x).le_of_tendsto
      ((hg.1.continuous.tendsto q).comp hlim) 0
    rwa [hφ.map_zero] at this
  obtain ⟨x, hx⟩ := hnonempty
  obtain ⟨y, hy, p, hp, hyp⟩ := (hX.dense_setOf_tendsto_atBot_zero hg hφ).inter_open_nonempty _
    (isOpen_lt hg.1.continuous continuous_const) ⟨x, hx⟩
  have hp0 : f p < 0 := (hmono hyp).trans_lt hy
  have huniq : ∀ {q}, IsLinearZero X q 0 → f q < 0 → q = p := fun hq hq0 =>
    hone ⟨(hzero hq).1, hq0, (hzero hq).2⟩ ⟨(hzero hp).1, hp0, (hzero hp).2⟩
  have hfin : {q | IsLinearZero X q 1 ∧ f q < 0}.Finite :=
    hg.finite_setOf_isCriticalPoint.subset fun q hq => (hzero hq.1).1
  have : Finite {q // IsLinearZero X q 1 ∧ f q < 0} := hfin.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin {q // IsLinearZero X q 1 ∧ f q < 0}
  set v : Fin k → M := fun u => e.symm u
  have hmem : ∀ {q}, IsCriticalPoint (𝓡 4) f q → f q ≤ 0 → q ∈ insert p (range v) :=
    fun {q} hq hle0 => by
      have hlt := hle0.lt_of_ne (hne q hq)
      obtain ⟨i, hi⟩ := hX.exists_isLinearZero hq
      have h1 := hlow q i hq (hzero hi).2 hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with rfl | rfl
      · exact Or.inl (huniq hi hlt)
      · exact Or.inr ⟨e ⟨q, hi, hlt⟩, by simp [v]⟩
  have hsys : IsLowSystem X φ p v :=
    { isFlow := hφ
      contMDiff_field := hX.1
      source := hp
      saddle := fun u => (e.symm u).2.1
      injective := Subtype.val_injective.comp e.symm.injective
      branch := fun u z hzv hlim => by
        obtain ⟨p', hp', hlim'⟩ := hbr z (v u) (e.symm u).2.1 hzv hlim
        have h2 : f z ≤ f (v u) := by
          have := (hX.monotone_height hφ hg.1 z).ge_of_tendsto
            ((hg.1.continuous.tendsto (v u)).comp hlim) 0
          rwa [hφ.map_zero] at this
        rwa [← huniq hp' (((hmono hlim').trans h2).trans_lt (e.symm u).2.2)] }
  have hcut : IsFlowCut X f := ⟨hg.1, fun x hx => hX.2.1 x fun hc => hne x hc hx⟩
  have hback : ∀ x, f x ≤ 0 → x ∈ lowBasin φ p v := fun x hx => by
    obtain ⟨q, hq, hlim⟩ := hX.exists_tendsto_atBot hφ hg x
    rcases hmem hq ((hmono hlim).trans hx) with rfl | ⟨u, rfl⟩
    exacts [Or.inl hlim, Or.inr ⟨u, hlim⟩]
  have hfwd : ∀ x, (∀ t, f (φ t x) ≤ 0) →
      ∃ q ∈ insert p (range v), Tendsto (fun t => φ t x) atTop (𝓝 q) := fun x hx => by
    obtain ⟨q, hq, hlim⟩ := hX.exists_tendsto_atTop hφ hg x
    exact ⟨q, hmem hq (le_of_tendsto ((hg.1.continuous.tendsto q).comp hlim)
      (Eventually.of_forall hx)), hlim⟩
  obtain ⟨G, hG, hGi, hGe⟩ := exists_model_image_of_isLowSystem o hsys hcut hp0
    (fun u => (e.symm u).2.2) hback hfwd
  exact ⟨k, G, hG, hGi, hGe⟩

/-- A sublevel with exactly the critical points of index at most one inside is the image of a
model. -/
theorem exists_model_image_of_morse (o : ManifoldOrientation (𝓡 4) M)
    (hf : IsMorseFunction (𝓡 4) f) (hinj : InjOn f {p | IsCriticalPoint (𝓡 4) f p})
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ i, HasMorseIndex 4 f p i)
    (hsep : ∀ p i, IsCriticalPoint (𝓡 4) f p → HasMorseIndex 4 f p i →
      f p ≠ 0 ∧ (f p < 0 ↔ i ≤ 1)) :
    ∃ (k : ℕ) (g : E4 → M), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k) ∧
      InjOn g (Trisection.model k) ∧ g '' Trisection.model k = {x | f x ≤ 0} := by
  obtain ⟨g, hg, hgc, hgup, hlt, hone, -⟩ := Cerf.exists_one_minimum_below hf hinj (c := 0)
    (fun p hp => let ⟨i, hi⟩ := hidx p hp; (hsep p i hp hi).1)
    (fun p hp => let ⟨i, hi⟩ := hidx p hp; ⟨i, hi, (hsep p i hp hi).2⟩)
  have hgidx : ∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i, HasMorseIndex 4 g p i := fun p hp =>
    let ⟨i, hi⟩ := hidx p (hgc p hp).1; ⟨i, (Cerf.hasMorseIndex_congr (hgc p hp).2).2 hi⟩
  have hgsep : ∀ p i, IsCriticalPoint (𝓡 4) g p → HasMorseIndex 4 g p i →
      g p ≠ 0 ∧ (g p < 0 ↔ i ≤ 1) := fun p i hp hi => by
    rw [(hgc p hp).2.eq_of_nhds]
    exact hsep p i (hgc p hp).1 ((Cerf.hasMorseIndex_congr (hgc p hp).2).1 hi)
  have hle : ∀ x, g x ≤ 0 ↔ f x ≤ 0 := fun x => by
    rcases lt_or_ge (f x) 0 with h | h
    · exact iff_of_true ((hlt x).2 h).le h.le
    · rw [(hgup x h).eq_of_nhds]
  -- there is a minimum, and it is below
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hg fun p hp =>
    let ⟨i, hi⟩ := hgidx p hp; ⟨i, hi.2⟩
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX₀.1
  obtain ⟨-, p, hp, -⟩ := (hX₀.dense_setOf_tendsto_atBot_zero hg hφ).nonempty
  have hpc := hX₀.isCriticalPoint_of_field_eq_zero hp.field_eq_zero
  have hp0 : g p < 0 := (hgsep p 0 hpc ((hX₀.hasMorseIndex_iff hpc).2 hp)).2.2 zero_le_one
  obtain ⟨k, G, hG, hGi, hGe⟩ := exists_model_image_of_one_minimum o hg hgidx
    (fun q hq => let ⟨i, hi⟩ := hgidx q hq; (hgsep q i hq hi).1)
    (fun q i hq hi => (hgsep q i hq hi).2.1) (hone.anti fun q hq => ⟨hq.1, hq.2.2⟩) ⟨p, hp0⟩
  exact ⟨k, G, hG, hGi, hGe.trans (Set.ext fun x => hle x)⟩

end HandleCalculus.Trisect

end
