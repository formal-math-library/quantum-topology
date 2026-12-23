/-
Moving the heights of a special ribbon graph, and stackings of graphs of braids.
-/
import Canon.Lemmas.Hecke.CrossingFamily
import Canon.Lemmas.Hecke.FlagIsotopy
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Moving heights, and stackings of graphs of braids

A change of heights that fixes the two discs of the cylinder carries a special ribbon graph to an
isotopic one.  The graphs that arise so from graphs of separated braids run up at unit speed over
the strands of a braid, followed at some pace; this makes their stackings computable.

## Main results

* `Homfly.SpecialRibbonGraph.exists_isotopic_move`: the moved graph and the isotopy.
* `Homfly.SpecialRibbonGraph.HasProfile`: the flags run up over the strands of a braid at a pace.
* `Homfly.SpecialRibbonGraph.HasProfile.isStacking`: stackings of such graphs.
* `Homfly.SpecialRibbonGraph.exists_hasProfile`: a pace that rests near both discs is realised.
* `Homfly.SpecialRibbonGraph.exists_isStacking_braidGraph`: graphs of braids can be stacked.
* `Homfly.SpecialRibbonGraph.isStacking_assoc_braidGraph`: their stacking is associative up to
  isotopy.
* `Homfly.SpecialRibbonGraph.isStacking_unit_braidGraph`: the graph of the trivial braid is a unit
  for it up to isotopy.
-/

noncomputable section

open Set unitInterval

namespace Homfly

namespace SpecialRibbonGraph

variable {N : ℕ}

/-- A change of heights that fixes the two discs carries a graph to an isotopic one. -/
theorem exists_isotopic_move {ℓ₀ ℓ₁ : FramedPoints} (R : SpecialRibbonGraph N ℓ₀ ℓ₁)
    {g : ℝ → ℝ} (hc : Continuous g) (hm : StrictMono g) (h0 : g 0 = 0) (h1 : g 1 = 1)
    (hb : ∀ y, |g y - y| ≤ 1) : ∃ T : SpecialRibbonGraph N ℓ₀ ℓ₁, Isotopic R T ∧
      T.flags = (fun q => (fun u => ((q.1 u).1, g (q.1 u).2), q.2)) '' R.flags := by
  have key : ∀ r : I, ∃ e : (ℂ × ℝ) ≃ₜ (ℂ × ℝ),
      (⇑e = fun p => (p.1, p.2 + r * (g p.2 - p.2))) ∧
      ∃ T : SpecialRibbonGraph N ℓ₀ ℓ₁,
        T.flags = (fun q => (fun u => e (q.1 u), q.2)) '' R.flags := by
    intro r
    set f : ℝ → ℝ := fun y => y + r * (g y - y) with hf
    have hfm : StrictMono f := fun a b hab => by
      have hg := hm hab
      rcases eq_or_lt_of_le r.2.1 with h | h
      · simp only [hf, ← h, zero_mul, add_zero]; exact hab
      · have := mul_pos h (sub_pos.2 hg)
        have := mul_nonneg (sub_nonneg.2 r.2.2) (sub_nonneg.2 hab.le)
        simp only [hf]
        nlinarith
    have hfb : ∀ y, |f y - y| ≤ 1 := fun y => by
      simp only [hf, add_sub_cancel_left, abs_mul, abs_of_nonneg r.2.1]
      exact mul_le_one₀ r.2.2 (abs_nonneg _) (hb y)
    have hfc : Continuous f := by fun_prop
    have hs : Function.Surjective f := fun z => by
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc (by linarith : z - 1 ≤ z + 1) hfc.continuousOn
        (show z ∈ Icc (f (z - 1)) (f (z + 1)) from
          ⟨by linarith [(abs_le.1 (hfb (z - 1))).2], by linarith [(abs_le.1 (hfb (z + 1))).1]⟩)
      exact ⟨y, hy⟩
    let e : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
      (Homeomorph.refl ℂ).prodCongr (StrictMono.orderIsoOfSurjective f hfm hs).toHomeomorph
    have he : ∀ p, e p = (p.1, f p.2) := fun p => rfl
    have hf0 : f 0 = 0 := by simp [hf, h0]
    have hf1 : f 1 = 1 := by simp [hf, h1]
    let T : SpecialRibbonGraph N ℓ₀ ℓ₁ :=
      { R with
        toFun := ⟨fun z => e (R.toFun z), e.continuous.comp R.toFun.continuous⟩
        attach_spec := fun b d => by
          have h := R.attach_spec b d
          rcases ha : R.attach (b, d) with (p | p) | c <;> simp only [ha] at h ⊢
          · obtain ⟨hd, w, hw, hp⟩ := h
            exact ⟨hd, w, hw, fun s => by simp [he, hp s, hf0]⟩
          · obtain ⟨hd, w, hw, hp⟩ := h
            exact ⟨hd, w, hw, fun s => by simp [he, hp s, hf1]⟩
          · exact fun s => congrArg e (h s)
        injOn := e.injective.comp_injOn R.injOn
        mem := fun z => by
          refine ⟨(R.mem z).1, (R.mem z).2.imp_left fun hz => ?_⟩
          exact ⟨hf0.symm.trans_lt (hfm hz.1), (hfm hz.2).trans_eq hf1⟩
        tame := by
          obtain ⟨⟨F, hF, hF'⟩, hB, hA, hC⟩ := R.tame
          refine ⟨⟨⟨_, e.continuous.comp F.continuous⟩, fun z => congrArg e (hF z),
            e.injective.comp_injOn hF'⟩, fun b => ?_, fun a => ?_, fun c => ?_⟩
          · obtain ⟨G, hG, hG'⟩ := hB b
            exact ⟨⟨_, e.continuous.comp G.continuous⟩, fun u v => congrArg e (hG u v),
              e.injective.comp_injOn hG'⟩
          · obtain ⟨G, hG, hG'⟩ := hA a
            exact ⟨⟨_, e.continuous.comp G.continuous⟩, fun u v => congrArg e (hG u v),
              e.injective.comp_injOn hG'⟩
          · obtain ⟨G, hG, hG'⟩ := hC c
            exact ⟨⟨_, e.continuous.comp G.continuous⟩, fun u v => congrArg e (hG u v),
              e.injective.comp_injOn hG'⟩ }
    have hp : ∀ (h : I × I → ℂ × ℝ) (c : Bool), pieceFlags (fun p => e (h p)) c =
        (fun q => (fun u => e (q.1 u), q.2)) '' pieceFlags h c := fun h c => by
      ext q
      constructor
      · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩; exact ⟨a, b, ha, hb, rfl⟩
    have ha : ∀ h : ℝ × I → ℂ × ℝ, annulusFlags (fun p => e (h p)) =
        (fun q => (fun u => e (q.1 u), q.2)) '' annulusFlags h := fun h => by
      ext q
      constructor
      · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩; exact ⟨a, b, ha, hb, rfl⟩
    exact ⟨e, funext he, T, by
      simp only [flags, image_union, image_iUnion, ← hp, ← ha]; rfl⟩
  obtain ⟨e, he, T, hT⟩ := key 1
  have he1 : ∀ p, e p = (p.1, g p.2) := fun p => by simp [congrFun he p]
  refine ⟨T, ⟨⟨fun z => (z.2.1, z.2.2 + z.1 * (g z.2.2 - z.2.2)), by fun_prop⟩,
    fun r => (key r).imp fun e h => h.1, fun p => by simp, fun r => ?_, ?_⟩, ?_⟩
  · obtain ⟨e, he, T, hT⟩ := key r
    exact ⟨T, by rw [hT]; simp [he]⟩
  · rw [hT]; simp [he]
  · rw [hT]; simp [he1]

variable {n : ℕ}

/-- The point over a strand position, at the parameter `s` across the band. -/
def stripPoint (n : ℕ) (p : ℝ × ℝ) (s : ℝ) : ℂ :=
  ((1 / 4 : ℝ) : ℂ) * ⟨(4 * p.1 + 1 + s) / (4 * n) - 1 / 2, p.2 / n⟩

/-- The flags of `R` are those of bands that run up at unit speed over the strands of `δ`, which
is at its time `τ y` at the height `y`. -/
def HasProfile {ℓ₀ ℓ₁ : FramedPoints} (R : SpecialRibbonGraph N ℓ₀ ℓ₁) (δ : GeometricBraid n)
    (τ : ℝ → I) : Prop :=
  ∀ q, q ∈ R.flags ↔ ∃ j, ∃ t s : C(I, I), Monotone t ∧ Monotone s ∧
    q = (fun u => (stripPoint n (δ.strand j (τ (t u))) (s u), (t u : ℝ)), false)

/-- The graph of a braid follows it at the pace `boxTime`. -/
theorem hasProfile_braidGraph {δ : GeometricBraid n} (hδ : δ.IsSeparated) :
    (braidGraph N δ hδ).HasProfile δ boxTime := fun q => by
  have e : ∀ j (t s : ℝ), braidChart δ j (t, s, 0) =
      (stripPoint n (δ.strand j (boxTime t)) s, t) := fun j t s => by
    simp [braidChart, braidPoint, stripPoint]
  simp only [flags_braidGraph, mem_iUnion, pieceFlags, mem_ofPred_eq, e]

/-- Graphs with a profile, one on the other, are stacked by a graph whose profile has their
strands in its halves. -/
theorem HasProfile.isStacking {ℓ₀ ℓ₁ ℓ₂ : FramedPoints} {R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁}
    {R₂ : SpecialRibbonGraph N ℓ₁ ℓ₂} {R : SpecialRibbonGraph N ℓ₀ ℓ₂}
    {δ₁ δ₂ δ : GeometricBraid n} {τ₁ τ₂ τ : ℝ → I} (h₁ : R₁.HasProfile δ₁ τ₁)
    (h₂ : R₂.HasProfile δ₂ τ₂) (h : R.HasProfile δ τ) (π : Equiv.Perm (Fin n))
    (hlow : ∀ j, ∀ y : I, δ.strand j (τ ((y : ℝ) / 2)) = δ₁.strand j (τ₁ y))
    (hhigh : ∀ j, ∀ y : I, δ.strand j (τ ((1 + (y : ℝ)) / 2)) = δ₂.strand (π j) (τ₂ y)) :
    R₁.IsStacking R₂ R := by
  constructor <;> ext q <;> simp only [mem_ofPred_eq, mem_image, h q, h₁ _, h₂ _]
  · constructor
    · rintro ⟨⟨j, t, s, ht, hs, rfl⟩, hu⟩
      have ht' : Continuous fun u => (t u : ℝ) := continuous_subtype_val.comp t.continuous
      have hy : ∀ u, 2 * (t u : ℝ) ∈ Icc (0 : ℝ) 1 := fun u =>
        ⟨by linarith [(t u).2.1], by linarith [hu u]⟩
      refine ⟨_, ⟨j, ⟨fun u => ⟨2 * t u, hy u⟩, (continuous_const.mul ht').subtype_mk hy⟩, s, fun u v huv => ?_, hs, rfl⟩,
        Prod.ext (funext fun u => Prod.ext ?_ ?_) rfl⟩
      · show 2 * (t u : ℝ) ≤ 2 * (t v : ℝ)
        linarith [show (t u : ℝ) ≤ t v from ht huv]
      · show stripPoint n (δ₁.strand j (τ₁ ((⟨2 * t u, hy u⟩ : I) : ℝ))) (s u) = _
        rw [← hlow]
        simp
      · show 2 * (t u : ℝ) / 2 = t u
        ring
    · rintro ⟨_, ⟨j, t, s, ht, hs, rfl⟩, rfl⟩
      have ht' : Continuous fun u => (t u : ℝ) := continuous_subtype_val.comp t.continuous
      have hy : ∀ u, (t u : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := fun u =>
        ⟨by linarith [(t u).2.1], by linarith [(t u).2.2]⟩
      refine ⟨⟨j, ⟨fun u => ⟨t u / 2, hy u⟩, (ht'.div_const 2).subtype_mk hy⟩, s, fun u v huv => ?_, hs,
        Prod.ext (funext fun u => Prod.ext ?_ rfl) rfl⟩, fun u => ?_⟩
      · show (t u : ℝ) / 2 ≤ (t v : ℝ) / 2
        linarith [show (t u : ℝ) ≤ t v from ht huv]
      · exact congrArg (fun p => stripPoint n p (s u)) (hlow j (t u)).symm
      · show (t u : ℝ) / 2 ≤ 1 / 2
        linarith [(t u).2.2]
  · constructor
    · rintro ⟨⟨j, t, s, ht, hs, rfl⟩, hu⟩
      have ht' : Continuous fun u => (t u : ℝ) := continuous_subtype_val.comp t.continuous
      have hy : ∀ u, 2 * (t u : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := fun u =>
        ⟨by linarith [hu u], by linarith [(t u).2.2]⟩
      refine ⟨_, ⟨π j, ⟨fun u => ⟨2 * t u - 1, hy u⟩, ((continuous_const.mul ht').sub continuous_const).subtype_mk hy⟩, s, fun u v huv => ?_, hs,
        rfl⟩, Prod.ext (funext fun u => Prod.ext ?_ ?_) rfl⟩
      · show 2 * (t u : ℝ) - 1 ≤ 2 * (t v : ℝ) - 1
        linarith [show (t u : ℝ) ≤ t v from ht huv]
      · show stripPoint n (δ₂.strand (π j) (τ₂ ((⟨2 * t u - 1, hy u⟩ : I) : ℝ))) (s u) = _
        rw [← hhigh]
        simp
      · show (1 + (2 * (t u : ℝ) - 1)) / 2 = t u
        ring
    · rintro ⟨_, ⟨j, t, s, ht, hs, rfl⟩, rfl⟩
      have ht' : Continuous fun u => (t u : ℝ) := continuous_subtype_val.comp t.continuous
      have hy : ∀ u, (1 + (t u : ℝ)) / 2 ∈ Icc (0 : ℝ) 1 := fun u =>
        ⟨by linarith [(t u).2.1], by linarith [(t u).2.2]⟩
      refine ⟨⟨π.symm j, ⟨fun u => ⟨(1 + t u) / 2, hy u⟩, ((continuous_const.add ht').div_const 2).subtype_mk hy⟩, s, fun u v huv => ?_, hs,
        Prod.ext (funext fun u => Prod.ext ?_ rfl) rfl⟩, fun u => ?_⟩
      · show (1 + (t u : ℝ)) / 2 ≤ (1 + (t v : ℝ)) / 2
        linarith [show (t u : ℝ) ≤ t v from ht huv]
      · have e := hhigh (π.symm j) (t u)
        rw [Equiv.apply_symm_apply] at e
        exact congrArg (fun p => stripPoint n p (s u)) e.symm
      · show 1 / 2 ≤ (1 + (t u : ℝ)) / 2
        linarith [(t u).2.1]

/-- A change of heights changes the pace of a profile, up to isotopy. -/
theorem HasProfile.exists_move {ℓ₀ ℓ₁ : FramedPoints} {R : SpecialRibbonGraph N ℓ₀ ℓ₁}
    {δ : GeometricBraid n} {τ τ' : ℝ → I} (h : R.HasProfile δ τ) {g : ℝ → ℝ} (hc : Continuous g)
    (hm : StrictMono g) (h0 : g 0 = 0) (h1 : g 1 = 1) (hb : ∀ y, |g y - y| ≤ 1)
    (hτ : ∀ y : I, τ' (g y) = τ y) :
    ∃ T : SpecialRibbonGraph N ℓ₀ ℓ₁, Isotopic R T ∧ T.HasProfile δ τ' := by
  obtain ⟨T, hT, hTf⟩ := exists_isotopic_move R hc hm h0 h1 hb
  have hs : Function.Surjective g := fun z => by
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (by linarith : z - 1 ≤ z + 1) hc.continuousOn
      (show z ∈ Icc (g (z - 1)) (g (z + 1)) from
        ⟨by linarith [(abs_le.1 (hb (z - 1))).2], by linarith [(abs_le.1 (hb (z + 1))).1]⟩)
    exact ⟨y, hy⟩
  let e := StrictMono.orderIsoOfSurjective g hm hs
  have he : ∀ y, g (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨T, hT, fun q => ?_⟩
  simp only [hTf, mem_image, h _]
  constructor
  · rintro ⟨_, ⟨j, t, s, ht, hs, rfl⟩, rfl⟩
    have ht' : Continuous fun u => (t u : ℝ) := continuous_subtype_val.comp t.continuous
    have hy : ∀ u, g (t u) ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨h0.symm.trans_le (hm.monotone (t u).2.1), (hm.monotone (t u).2.2).trans_eq h1⟩
    refine ⟨j, ⟨fun u => ⟨g (t u), hy u⟩, (hc.comp ht').subtype_mk hy⟩, s, fun u v huv => hm.monotone (ht huv), hs,
      Prod.ext (funext fun u => Prod.ext ?_ rfl) rfl⟩
    exact congrArg (fun v => stripPoint n (δ.strand j v) (s u)) (hτ (t u)).symm
  · rintro ⟨j, t, s, ht, hs, rfl⟩
    have e0 : e.symm 0 = 0 := e.symm_apply_eq.2 h0.symm
    have e1 : e.symm 1 = 1 := e.symm_apply_eq.2 h1.symm
    have hy : ∀ u, e.symm (t u) ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨e0.symm.trans_le (e.symm.monotone (t u).2.1), (e.symm.monotone (t u).2.2).trans_eq e1⟩
    refine ⟨_, ⟨j, ⟨fun u => ⟨e.symm (t u), hy u⟩,
      (e.symm.continuous.comp (continuous_subtype_val.comp t.continuous)).subtype_mk _⟩, s,
      fun u v huv => e.symm.monotone (ht huv), hs, rfl⟩,
      Prod.ext (funext fun u => Prod.ext ?_ (he _)) rfl⟩
    have := hτ ⟨e.symm (t u), hy u⟩
    rw [he] at this
    exact congrArg (fun v => stripPoint n (δ.strand j v) (s u)) this.symm

/-- Every pace that rests below some height at most `1/4` and above some height at least `3/4`
is that of a graph. -/
theorem exists_hasProfile {δ : GeometricBraid n} (hδ : δ.IsSeparated) {τ : ℝ → I}
    (hτ : Continuous τ) {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4) (hb : 3 / 4 ≤ b) (hb' : b < 1)
    (hlow : ∀ y, y ≤ a → τ y = 0) (hhigh : ∀ y, b ≤ y → τ y = 1) :
    ∃ R : SpecialRibbonGraph N (slots n) (slots n), R.HasProfile δ τ := by
  let ρ : I → I := fun v => τ (a + (b - a) * v)
  have hρ : Continuous ρ := hτ.comp (by fun_prop)
  have hρ0 : ρ 0 = 0 := hlow _ (by simp)
  have hρ1 : ρ 1 = 1 := hhigh _ (by simp)
  let δ' : GeometricBraid n := ⟨δ.perm, fun j => (δ.strand j).reparam ρ hρ hρ0 hρ1,
    fun t => δ.injective (ρ t)⟩
  let mid : ℝ → ℝ := fun y => a + 2 * (b - a) * (y - 1 / 4)
  let h : ℝ → ℝ := fun y => min (max (4 * a * y) (mid y)) (b + 4 * (1 - b) * (y - 3 / 4))
  have hstrict : StrictMono h := fun y z hyz => by
    have e1 := mul_pos ha (sub_pos.2 hyz)
    have e2 := mul_pos (sub_pos.2 hb') (sub_pos.2 hyz)
    have e3 := mul_pos (show (0 : ℝ) < b - a by linarith) (sub_pos.2 hyz)
    refine min_lt_min (max_lt_max ?_ ?_) ?_
    · nlinarith
    · show a + _ < a + _
      nlinarith
    · nlinarith
  let c : ℝ → ℝ := fun y => max 0 (min y 1)
  let g : ℝ → ℝ := fun y => h (c y) + (y - c y)
  have hcc : ∀ y, y ∈ Icc (0 : ℝ) 1 → c y = y := fun y hy => by
    simp [c, hy.1, hy.2]
  have hh : ∀ y ∈ Icc (0 : ℝ) 1, (y ≤ 1 / 4 → h y = 4 * a * y) ∧
      (1 / 4 ≤ y → y ≤ 3 / 4 → h y = mid y) ∧
      (3 / 4 ≤ y → h y = b + 4 * (1 - b) * (y - 3 / 4)) := by
    intro y hy
    refine ⟨fun hq => ?_, fun hq hq' => ?_, fun hq => ?_⟩
    · show min (max _ _) _ = _
      rw [max_eq_left (by dsimp only [mid]; nlinarith [hy.1]),
        min_eq_left (by nlinarith [hy.1])]
    · show min (max _ _) _ = _
      rw [max_eq_right (by dsimp only [mid]; nlinarith),
        min_eq_left (by dsimp only [mid]; nlinarith)]
    · show min (max _ _) _ = _
      rw [max_eq_right (by dsimp only [mid]; nlinarith),
        min_eq_right (by dsimp only [mid]; nlinarith)]
  have h0 : h 0 = 0 := by simpa using (hh 0 ⟨le_rfl, zero_le_one⟩).1 (by norm_num)
  have h1 : h 1 = 1 := by
    rw [(hh 1 ⟨zero_le_one, le_rfl⟩).2.2 (by norm_num)]
    ring
  have hcmem : ∀ y, c y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hgb : ∀ y, |g y - y| ≤ 1 := fun y => by
    have l := (h0.symm.trans_le (hstrict.monotone (hcmem y).1))
    have u := (hstrict.monotone (hcmem y).2).trans_eq h1
    rw [abs_le]
    constructor <;> dsimp only [g] <;> linarith [(hcmem y).1, (hcmem y).2]
  have hgm : StrictMono g := fun y z hyz => by
    have hcm : c y ≤ c z := max_le_max le_rfl (min_le_min hyz.le le_rfl)
    have hdm : y - c y ≤ z - c z := by
      simp only [c]
      rcases le_total y 1 with p | p <;> rcases le_total z 1 with p' | p' <;>
        rcases le_total 0 y with r | r <;> rcases le_total 0 z with r' | r' <;>
        simp [*] <;> linarith
    rcases hcm.eq_or_lt with e | e
    · dsimp only [g]; rw [e] at hdm ⊢; linarith
    · dsimp only [g]; linarith [hstrict e]
  have hτ' : ∀ y : I, τ (g y) = ρ (boxTime y) := by
    intro y
    have hy := y.2
    have eg : g y = h y := by simp [g, hcc _ hy]
    rw [eg]
    rcases le_total (y : ℝ) (1 / 4) with hq | hq
    · rw [(hh _ hy).1 hq, hlow _ (by nlinarith [hy.1]),
        show boxTime y = 0 from projIcc_of_le_left _ (by linarith), hρ0]
    rcases le_total (3 / 4) (y : ℝ) with hr | hr
    · rw [(hh _ hy).2.2 hr, hhigh _ (by nlinarith),
        show boxTime y = 1 from projIcc_of_right_le _ (by linarith), hρ1]
    · rw [(hh _ hy).2.1 hq hr]
      simp only [ρ, boxTime, mid, projIcc_of_mem zero_le_one
        (show 2 * (y : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)]
      congr 1
      ring
  have hp : (braidGraph N δ' fun t => hδ (ρ t)).HasProfile δ fun y => ρ (boxTime y) := fun q =>
    hasProfile_braidGraph (δ := δ') (fun t => hδ (ρ t)) q
  obtain ⟨T, -, hT⟩ := hp.exists_move (τ' := τ) (g := g) (by fun_prop) hgm
    (by simp [g, hcc, h0]) (by simp [g, hcc, h1]) hgb hτ'
  exact ⟨T, hT⟩

/-- The pace of the stacking of two graphs of braids. -/
def pairTime (y : ℝ) : I :=
  projIcc 0 1 zero_le_one (((boxTime (2 * y) : ℝ) + boxTime (2 * y - 1)) / 2)

/-- The pace of a stacking of a stacking with a third graph of a braid. -/
def leftTime (y : ℝ) : I :=
  projIcc 0 1 zero_le_one (((boxTime (4 * y) : ℝ) + boxTime (4 * y - 1)) / 4 +
    boxTime (2 * y - 1) / 2)

/-- The pace of a stacking of a graph of a braid with a stacking. -/
def rightTime (y : ℝ) : I :=
  projIcc 0 1 zero_le_one (((boxTime (2 * y) : ℝ) + boxTime (4 * y - 2)) / 4 +
    boxTime (4 * y - 3) / 2)

/-- Below `1/4` the box time is `0`. -/
theorem boxTime_of_le {y : ℝ} (h : y ≤ 1 / 4) : boxTime y = 0 :=
  projIcc_of_le_left _ (by linarith)

/-- Above `3/4` the box time is `1`. -/
theorem boxTime_of_ge {y : ℝ} (h : 3 / 4 ≤ y) : boxTime y = 1 :=
  projIcc_of_right_le _ (by linarith)

/-- The box time is continuous. -/
theorem continuous_boxTime : Continuous boxTime :=
  continuous_projIcc.comp (by fun_prop)

/-- The strand of a product at the first half. -/
theorem trans_strand_low (β γ : GeometricBraid n) (j : Fin n) (v : I) :
    (β.trans γ).strand j (projIcc 0 1 zero_le_one ((v : ℝ) / 2)) = β.strand j v := by
  have h : (v : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
  have hv : (v : ℝ) / 2 ≤ 1 / 2 := by linarith [v.2.2]
  rw [projIcc_of_mem zero_le_one h]
  refine (Path.trans_apply _ _ _).trans ?_
  rw [dif_pos hv]
  congr 1
  exact Subtype.ext (show 2 * ((v : ℝ) / 2) = v by ring)

/-- The strand of a product at the second half. -/
theorem trans_strand_high (β γ : GeometricBraid n) (j : Fin n) (v : I) :
    (β.trans γ).strand j (projIcc 0 1 zero_le_one ((1 + (v : ℝ)) / 2)) =
      γ.strand (β.perm j) v := by
  have h : (1 + (v : ℝ)) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
  rw [projIcc_of_mem zero_le_one h]
  refine (Path.trans_apply _ _ _).trans ?_
  by_cases hv : (1 + (v : ℝ)) / 2 ≤ 1 / 2
  · have e : v = 0 := Subtype.ext (le_antisymm (show (v : ℝ) ≤ 0 by linarith) v.2.1)
    subst e
    rw [dif_pos hv, (γ.strand (β.perm j)).source]
    convert (β.strand j).target using 2
    exact Subtype.ext (by norm_num)
  · rw [dif_neg hv]
    congr 1
    exact Subtype.ext (show 2 * ((1 + (v : ℝ)) / 2) - 1 = v by ring)

/-- Graphs of separated braids can be stacked, and so can a stacking with a third one. -/
theorem exists_hasProfile_trans {β γ ε : GeometricBraid n} (hβ : β.IsSeparated)
    (hγ : γ.IsSeparated) (hε : ε.IsSeparated) :
    (∃ A : SpecialRibbonGraph N (slots n) (slots n), A.HasProfile (β.trans γ) pairTime) ∧
      ∃ T : SpecialRibbonGraph N (slots n) (slots n),
        T.HasProfile ((β.trans γ).trans ε) leftTime := by
  refine ⟨exists_hasProfile (hβ.trans hγ) (a := 1 / 8) (b := 7 / 8) ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun y hy => ?_) fun y hy => ?_,
    exists_hasProfile ((hβ.trans hγ).trans hε) (a := 1 / 16) (b := 7 / 8) ?_ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (fun y hy => ?_) fun y hy => ?_⟩
  · unfold pairTime
    have := continuous_boxTime
    fun_prop
  · unfold pairTime
    rw [boxTime_of_le (show 2 * y ≤ 1 / 4 by linarith),
      boxTime_of_le (show 2 * y - 1 ≤ 1 / 4 by linarith)]
    exact projIcc_of_le_left _ (by simp)
  · unfold pairTime
    rw [boxTime_of_ge (show 3 / 4 ≤ 2 * y by linarith),
      boxTime_of_ge (show 3 / 4 ≤ 2 * y - 1 by linarith)]
    exact projIcc_of_right_le _ (by norm_num)
  · unfold leftTime
    have := continuous_boxTime
    fun_prop
  · unfold leftTime
    rw [boxTime_of_le (show 4 * y ≤ 1 / 4 by linarith),
      boxTime_of_le (show 4 * y - 1 ≤ 1 / 4 by linarith),
      boxTime_of_le (show 2 * y - 1 ≤ 1 / 4 by linarith)]
    exact projIcc_of_le_left _ (by simp)
  · unfold leftTime
    rw [boxTime_of_ge (show 3 / 4 ≤ 4 * y by linarith),
      boxTime_of_ge (show 3 / 4 ≤ 4 * y - 1 by linarith),
      boxTime_of_ge (show 3 / 4 ≤ 2 * y - 1 by linarith)]
    exact projIcc_of_right_le _ (by norm_num)

/-- A graph of the pace `pairTime` stacks the graphs of two braids. -/
theorem isStacking_of_pairTime {β γ : GeometricBraid n} (hβ : β.IsSeparated) (hγ : γ.IsSeparated)
    {A : SpecialRibbonGraph N (slots n) (slots n)} (hA : A.HasProfile (β.trans γ) pairTime) :
    (braidGraph N β hβ).IsStacking (braidGraph N γ hγ) A := by
  refine (hasProfile_braidGraph hβ).isStacking (hasProfile_braidGraph hγ) hA β.perm
    (fun j y => ?_) fun j y => ?_
  · rw [← trans_strand_low β γ j (boxTime y)]
    congr 1
    unfold pairTime
    rw [boxTime_of_le (show 2 * ((y : ℝ) / 2) - 1 ≤ 1 / 4 by linarith [y.2.2])]
    congr 1
    rw [show 2 * ((y : ℝ) / 2) = y by ring]
    simp
  · rw [← trans_strand_high β γ j (boxTime y)]
    congr 1
    unfold pairTime
    rw [boxTime_of_ge (show 3 / 4 ≤ 2 * ((1 + (y : ℝ)) / 2) by linarith [y.2.1]),
      show 2 * ((1 + (y : ℝ)) / 2) - 1 = y by ring]
    congr 1

/-- Two graphs of separated braids can be stacked. -/
theorem exists_isStacking_braidGraph {β γ : GeometricBraid n} (hβ : β.IsSeparated)
    (hγ : γ.IsSeparated) :
    ∃ A, (braidGraph N β hβ).IsStacking (braidGraph N γ hγ) A :=
  (exists_hasProfile_trans hβ hγ GeometricBraid.isSeparated_refl).1.imp fun _ =>
    isStacking_of_pairTime hβ hγ

/-- Stackings of three graphs of separated braids exist in both orders and are isotopic. -/
theorem isStacking_assoc_braidGraph {β γ ε : GeometricBraid n} (hβ : β.IsSeparated)
    (hγ : γ.IsSeparated) (hε : ε.IsSeparated) :
    ∃ A B T T', (braidGraph N β hβ).IsStacking (braidGraph N γ hγ) A ∧
      A.IsStacking (braidGraph N ε hε) T ∧ (braidGraph N γ hγ).IsStacking (braidGraph N ε hε) B ∧
      (braidGraph N β hβ).IsStacking B T' ∧ Isotopic T T' := by
  obtain ⟨⟨A, hA⟩, T, hT⟩ := exists_hasProfile_trans (N := N) hβ hγ hε
  obtain ⟨B, hB⟩ := (exists_hasProfile_trans (N := N) hγ hε GeometricBraid.isSeparated_refl).1
  let g : ℝ → ℝ := fun y => max y (min (min (2 * y) (y + 1 / 4)) (y / 2 + 1 / 2))
  have hgm : StrictMono g := fun a b h =>
    max_lt_max h (min_lt_min (min_lt_min (by linarith) (by linarith)) (by linarith))
  have hg : ∀ y : I, rightTime (g y) = leftTime y := by
    intro y
    have hy := y.2
    have eg : g y = min (min (2 * (y : ℝ)) (y + 1 / 4)) (y / 2 + 1 / 2) :=
      max_eq_right (le_min (le_min (by linarith [hy.1]) (by linarith)) (by linarith [hy.2]))
    unfold leftTime rightTime
    rw [eg]
    congr 1
    rcases le_total (y : ℝ) (1 / 4) with h | h
    · rw [min_eq_left (by linarith : 2 * (y : ℝ) ≤ y + 1 / 4),
        min_eq_left (by linarith : 2 * (y : ℝ) ≤ y / 2 + 1 / 2),
        boxTime_of_le (show 4 * (2 * (y : ℝ)) - 2 ≤ 1 / 4 by linarith),
        boxTime_of_le (show 4 * (2 * (y : ℝ)) - 3 ≤ 1 / 4 by linarith),
        boxTime_of_le (show 4 * (y : ℝ) - 1 ≤ 1 / 4 by linarith),
        boxTime_of_le (show 2 * (y : ℝ) - 1 ≤ 1 / 4 by linarith)]
      ring_nf
    rcases le_total (y : ℝ) (1 / 2) with h' | h'
    · rw [min_eq_right (by linarith : (y : ℝ) + 1 / 4 ≤ 2 * y),
        min_eq_left (by linarith : (y : ℝ) + 1 / 4 ≤ y / 2 + 1 / 2),
        boxTime_of_ge (show 3 / 4 ≤ 2 * ((y : ℝ) + 1 / 4) by linarith),
        boxTime_of_le (show 4 * ((y : ℝ) + 1 / 4) - 3 ≤ 1 / 4 by linarith),
        boxTime_of_ge (show 3 / 4 ≤ 4 * (y : ℝ) by linarith),
        boxTime_of_le (show 2 * (y : ℝ) - 1 ≤ 1 / 4 by linarith),
        show 4 * ((y : ℝ) + 1 / 4) - 2 = 4 * y - 1 by ring]
    · rw [min_eq_right (by linarith : (y : ℝ) + 1 / 4 ≤ 2 * y),
        min_eq_right (by linarith : (y : ℝ) / 2 + 1 / 2 ≤ y + 1 / 4),
        boxTime_of_ge (show 3 / 4 ≤ 2 * ((y : ℝ) / 2 + 1 / 2) by linarith),
        boxTime_of_ge (show 3 / 4 ≤ 4 * ((y : ℝ) / 2 + 1 / 2) - 2 by linarith),
        boxTime_of_ge (show 3 / 4 ≤ 4 * (y : ℝ) by linarith),
        boxTime_of_ge (show 3 / 4 ≤ 4 * (y : ℝ) - 1 by linarith),
        show 4 * ((y : ℝ) / 2 + 1 / 2) - 3 = 2 * y - 1 by ring]
  obtain ⟨T', hTT', hT'⟩ := hT.exists_move (τ' := rightTime) (g := g) (by fun_prop) hgm
    (by norm_num [g]) (by norm_num [g]) (fun y => by
      simp only [g]
      rcases max_cases y (min (min (2 * y) (y + 1 / 4)) (y / 2 + 1 / 2)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        rw [abs_le] <;> constructor <;>
        linarith [min_le_left (min (2 * y) (y + 1 / 4)) (y / 2 + 1 / 2),
          min_le_right (2 * y) (y + 1 / 4)]) hg
  refine ⟨A, B, T, T', isStacking_of_pairTime hβ hγ hA,
    hA.isStacking (hasProfile_braidGraph hε) hT (β.trans γ).perm (fun j y => ?_) (fun j y => ?_),
    isStacking_of_pairTime hγ hε hB,
    (hasProfile_braidGraph hβ).isStacking hB hT' β.perm (fun j y => ?_) (fun j y => ?_), hTT'⟩
  · rw [← trans_strand_low (β.trans γ) ε j (pairTime y)]
    congr 1
    unfold leftTime pairTime
    rw [boxTime_of_le (show 2 * ((y : ℝ) / 2) - 1 ≤ 1 / 4 by linarith [y.2.2]),
      projIcc_of_mem (x := ((boxTime (2 * (y : ℝ)) : ℝ) + boxTime (2 * (y : ℝ) - 1)) / 2) _
        ⟨by linarith [(boxTime (2 * (y : ℝ))).2.1, (boxTime (2 * (y : ℝ) - 1)).2.1],
          by linarith [(boxTime (2 * (y : ℝ))).2.2, (boxTime (2 * (y : ℝ) - 1)).2.2]⟩,
      show 4 * ((y : ℝ) / 2) = 2 * y by ring]
    congr 1
    simp
    ring
  · rw [← trans_strand_high (β.trans γ) ε j (boxTime y)]
    congr 1
    unfold leftTime
    rw [boxTime_of_ge (show 3 / 4 ≤ 4 * ((1 + (y : ℝ)) / 2) by linarith [y.2.1]),
      boxTime_of_ge (show 3 / 4 ≤ 4 * ((1 + (y : ℝ)) / 2) - 1 by linarith [y.2.1]),
      show 2 * ((1 + (y : ℝ)) / 2) - 1 = y by ring]
    congr 1
    simp
    ring
  · rw [← trans_strand_low β γ j (boxTime y),
      ← trans_strand_low (β.trans γ) ε j (projIcc 0 1 zero_le_one ((boxTime y : ℝ) / 2))]
    congr 1
    unfold rightTime
    rw [boxTime_of_le (show 4 * ((y : ℝ) / 2) - 2 ≤ 1 / 4 by linarith [y.2.2]),
      boxTime_of_le (show 4 * ((y : ℝ) / 2) - 3 ≤ 1 / 4 by linarith [y.2.2]),
      show 2 * ((y : ℝ) / 2) = y by ring,
      projIcc_of_mem (x := (boxTime (y : ℝ) : ℝ) / 2) _
        ⟨by linarith [(boxTime (y : ℝ)).2.1], by linarith [(boxTime (y : ℝ)).2.2]⟩]
    congr 1
    simp
    ring
  · rcases le_total (y : ℝ) (1 / 2) with h | h
    · have eB : pairTime y = projIcc 0 1 zero_le_one ((boxTime (2 * (y : ℝ)) : ℝ) / 2) := by
        unfold pairTime
        rw [boxTime_of_le (show 2 * (y : ℝ) - 1 ≤ 1 / 4 by linarith)]
        simp
      rw [eB, trans_strand_low, ← trans_strand_high β γ j,
        ← trans_strand_low (β.trans γ) ε j]
      congr 1
      unfold rightTime
      rw [boxTime_of_ge (show 3 / 4 ≤ 2 * ((1 + (y : ℝ)) / 2) by linarith [y.2.1]),
        boxTime_of_le (show 4 * ((1 + (y : ℝ)) / 2) - 3 ≤ 1 / 4 by linarith),
        show 4 * ((1 + (y : ℝ)) / 2) - 2 = 2 * y by ring,
        projIcc_of_mem (x := (1 + (boxTime (2 * (y : ℝ)) : ℝ)) / 2) _
          ⟨by linarith [(boxTime (2 * (y : ℝ))).2.1], by linarith [(boxTime (2 * (y : ℝ))).2.2]⟩]
      congr 1
      simp
      ring
    · have eB : pairTime y =
          projIcc 0 1 zero_le_one ((1 + (boxTime (2 * (y : ℝ) - 1) : ℝ)) / 2) := by
        unfold pairTime
        rw [boxTime_of_ge (show 3 / 4 ≤ 2 * (y : ℝ) by linarith)]
        simp
      rw [eB, trans_strand_high,
        show ε.strand (γ.perm (β.perm j)) _ = ε.strand ((β.trans γ).perm j) _ from rfl,
        ← trans_strand_high (β.trans γ) ε j]
      congr 1
      unfold rightTime
      rw [boxTime_of_ge (show 3 / 4 ≤ 2 * ((1 + (y : ℝ)) / 2) by linarith),
        boxTime_of_ge (show 3 / 4 ≤ 4 * ((1 + (y : ℝ)) / 2) - 2 by linarith),
        show 4 * ((1 + (y : ℝ)) / 2) - 3 = 2 * y - 1 by ring]
      congr 1
      simp
      ring

/-- The graph of the trivial braid is vertical. -/
theorem isVertical_braidGraph_refl (N n : ℕ) :
    (braidGraph N (.refl n) GeometricBraid.isSeparated_refl).IsVertical := by
  refine ⟨rfl, rfl, fun b => ⟨slotEquiv n b, 1 / (16 * n), ?_, fun t s => ?_⟩⟩
  · have : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos (show Fin n from b))
    positivity
  · show braidChart (.refl n) b ((t : ℝ), (s : ℝ), 0) = (slotPoint n b + _ * ((1 : Circle) : ℂ), _)
    rw [Circle.coe_one, mul_one, if_pos (show (slots n).sign _ = 1 from rfl)]
    exact braidChart_end _ b b rfl s

/-- Below or above the graph of a separated braid the graph of the trivial braid can be stacked,
and the result is isotopic to that graph. -/
theorem isStacking_unit_braidGraph {β : GeometricBraid n} (hβ : β.IsSeparated) :
    (∃ T, (braidGraph N (.refl n) GeometricBraid.isSeparated_refl).IsStacking
        (braidGraph N β hβ) T ∧ Isotopic (braidGraph N β hβ) T) ∧
      ∃ T, (braidGraph N β hβ).IsStacking
        (braidGraph N (.refl n) GeometricBraid.isSeparated_refl) T ∧
          Isotopic (braidGraph N β hβ) T := by
  have hR := hasProfile_braidGraph (N := N) hβ
  have hV := hasProfile_braidGraph (N := N) (GeometricBraid.isSeparated_refl (n := n))
  constructor
  · let g : ℝ → ℝ := fun y => max y (min (5 / 2 * y) (y / 2 + 1 / 2))
    let h : ℝ → ℝ := fun y => min y (max (2 / 5 * y) (2 * y - 1))
    have hg : ∀ y : I, boxTime (h (g y)) = boxTime y := fun y => by
      congr 1
      have hy := y.2
      rcases le_total (y : ℝ) (1 / 4) with k | k
      · simp only [g, h, min_eq_left (show 5 / 2 * (y : ℝ) ≤ y / 2 + 1 / 2 by linarith),
          max_eq_right (show (y : ℝ) ≤ 5 / 2 * y by linarith [hy.1])]
        rw [max_eq_left (by linarith), min_eq_right (by linarith [hy.1])]
        ring
      · simp only [g, h, min_eq_right (show (y : ℝ) / 2 + 1 / 2 ≤ 5 / 2 * y by linarith),
          max_eq_right (show (y : ℝ) ≤ y / 2 + 1 / 2 by linarith [hy.2])]
        rw [max_eq_right (by linarith), min_eq_right (by linarith [hy.2])]
        ring
    obtain ⟨T, hT, hT'⟩ := hR.exists_move (τ' := fun y => boxTime (h y)) (g := g) (by fun_prop)
      (fun a b hab => max_lt_max hab (min_lt_min (by linarith) (by linarith)))
      (by norm_num [g]) (by norm_num [g]) (fun y => by
        simp only [g]
        rcases max_cases y (min (5 / 2 * y) (y / 2 + 1 / 2)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
          rcases min_cases (5 / 2 * y) (y / 2 + 1 / 2) with ⟨k, k'⟩ | ⟨k, k'⟩ <;>
          rw [abs_le] <;> constructor <;> linarith) hg
    refine ⟨T, hV.isStacking hR hT' (Equiv.refl _) (fun j y => ?_) (fun j y => ?_), hT⟩
    · have e : boxTime (h ((y : ℝ) / 2)) = 0 := boxTime_of_le (min_le_of_right_le
        (max_le (by linarith [y.2.2]) (by linarith [y.2.2])))
      rw [e, (β.strand j).source]
      rfl
    · congr 1
      rcases le_total (1 / 4) (y : ℝ) with k | k
      · congr 1
        simp only [h]
        rw [max_eq_right (by linarith), min_eq_right (by linarith [y.2.2])]
        ring
      · rw [boxTime_of_le k, boxTime_of_le]
        exact min_le_of_right_le (max_le (by linarith) (by linarith))
  · let g : ℝ → ℝ := fun y => min y (max (5 / 2 * y - 3 / 2) (y / 2))
    let h : ℝ → ℝ := fun y => max y (min (2 * y) (2 / 5 * y + 3 / 5))
    have hg : ∀ y : I, boxTime (h (g y)) = boxTime y := fun y => by
      congr 1
      have hy := y.2
      rcases le_total (y : ℝ) (3 / 4) with k | k
      · simp only [g, h, max_eq_right (show 5 / 2 * (y : ℝ) - 3 / 2 ≤ y / 2 by linarith),
          min_eq_right (show (y : ℝ) / 2 ≤ y by linarith [hy.1])]
        rw [min_eq_left (by linarith), max_eq_right (by linarith [hy.1])]
        ring
      · simp only [g, h, max_eq_left (show (y : ℝ) / 2 ≤ 5 / 2 * y - 3 / 2 by linarith),
          min_eq_right (show 5 / 2 * (y : ℝ) - 3 / 2 ≤ y by linarith [hy.2])]
        rw [min_eq_right (by linarith), max_eq_right (by linarith [hy.2])]
        ring
    obtain ⟨T, hT, hT'⟩ := hR.exists_move (τ' := fun y => boxTime (h y)) (g := g) (by fun_prop)
      (fun a b hab => min_lt_min hab (max_lt_max (by linarith) (by linarith)))
      (by norm_num [g]) (by norm_num [g]) (fun y => by
        simp only [g]
        rcases min_cases y (max (5 / 2 * y - 3 / 2) (y / 2)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
          rcases max_cases (5 / 2 * y - 3 / 2) (y / 2) with ⟨k, k'⟩ | ⟨k, k'⟩ <;>
          rw [abs_le] <;> constructor <;> linarith) hg
    refine ⟨T, hR.isStacking hV hT' β.perm (fun j y => ?_) (fun j y => ?_), hT⟩
    · congr 1
      rcases le_total (y : ℝ) (3 / 4) with k | k
      · congr 1
        simp only [h]
        rw [min_eq_left (by linarith), max_eq_right (by linarith [y.2.1])]
        ring
      · rw [boxTime_of_ge k, boxTime_of_ge]
        exact le_max_of_le_right (le_min (by linarith) (by linarith))
    · have e : boxTime (h ((1 + (y : ℝ)) / 2)) = 1 := boxTime_of_ge (le_max_of_le_right
        (le_min (by linarith [y.2.1]) (by linarith [y.2.1])))
      rw [e, (β.strand j).target]
      rfl

end SpecialRibbonGraph

end Homfly

end
