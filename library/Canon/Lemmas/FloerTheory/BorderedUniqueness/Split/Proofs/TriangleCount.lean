/-
The numbers of rigid triangles of families near a split one.
-/
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleStability

/-!
# Counts near a split family

Where, along families tending to `F₀`, the triangles of index zero avoiding the basepoints from some
starts to some ends eventually avoid further points `w`, the stability of the classes avoiding `w`
makes the rigid triangles avoiding the basepoints eventually as many as those of `F₀` avoiding `w`.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_ncard_rigidTriangles_eq_of_ends`: the counts from tops
  to given ends.
* `FloerTheory.BorderedUniqueness.eventually_ncard_rigidTriangles_eq_of_top`: the counts from tops.
* `FloerTheory.BorderedUniqueness.eventually_ncard_rigidTriangles_eq`: the counts when all discs at
  the first vertex have index at least one.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {m : ℕ} {w : Fin m → D.Surface}

/-- The rigid triangles avoiding points are the triangles of their classes. -/
theorem nonempty_rigidTriangles_equiv_sigma (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    Nonempty (↥(rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) w K
        x.1 y.1 v.1) ≃
      Σ c : {c : D.TriClass x y v // IsWFreeTriangle w c ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0},
        ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c.1)) := by
  have huniq := fun c : D.TriClass x y v => Polygon.existsUnique_isTriangleIndex
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) c
  refine ⟨(Equiv.ofBijective (fun t => ⟨t.2.1, t.1.1, t.1.2.1, fun μ =>
    ⟨fun hμ => (huniq t.1.1).unique hμ t.1.2.2, fun hμ => hμ ▸ t.1.2.2⟩, t.2.2⟩) ⟨?_, ?_⟩).symm⟩
  · rintro ⟨⟨c, hc⟩, u, hu⟩ ⟨⟨c', hc'⟩, u', hu'⟩ h
    obtain rfl : u = u' := congrArg Subtype.val h
    obtain rfl : c = c' := hu.snd.1.symm.trans hu'.snd.1
    rfl
  · rintro ⟨u, c, hw, hμ, hu⟩
    exact ⟨⟨⟨c, hw, (hμ 0).2 rfl⟩, u, hu⟩, rfl⟩

/-- Families with finitely many and as many triangles in each class have as many rigid
triangles. -/
theorem ncard_rigidTriangles_eq_of_classes (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {K K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (h : ∀ c : D.TriClass x y v, IsWFreeTriangle w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Finite ∧
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' c).Finite ∧
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).ncard =
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' c).ncard) :
    (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) w K
        x.1 y.1 v.1).ncard =
      (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) w K'
        x.1 y.1 v.1).ncard := by
  obtain ⟨e⟩ := nonempty_rigidTriangles_equiv_sigma (w := w) hij hjl hil K x y v
  obtain ⟨e'⟩ := nonempty_rigidTriangles_equiv_sigma (w := w) hij hjl hil K' x y v
  have hcls : ∀ c : {c : D.TriClass x y v // IsWFreeTriangle w c ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0},
      Nonempty (↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c.1) ≃
        ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' c.1)) := fun c => by
    obtain ⟨h₁, h₂, h₃⟩ := h c.1 c.2.1 c.2.2
    have := h₁.to_subtype
    have := h₂.to_subtype
    exact ⟨(Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans h₃)).trans
      (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (e.trans ((Equiv.sigmaCongrRight fun c => (hcls c).some).trans e'.symm))

variable (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hadm : D.IsAdmissible) (hw : ∀ o, w o ∉ ⋃ a, familySet D.curve a)
  (hbase : range D.w ⊆ range w)
  (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ k))
  (hF₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
  (hd₁ : ∀ (g g' : D.Generator i j) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ ν)
  (hd₂ : ∀ (g g' : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ ν)
  (hd₃ : ∀ (g g' : D.Generator i l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 2) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ ν)
  {Start : D.Generator i j → D.Generator j l → Prop}
  (hstart₁ : ∀ (g g' : D.Generator i j) (h : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g' h)
  (hstart₂ : ∀ (g : D.Generator i j) (h h' : D.Generator j l) (φ : D.DiscClass h h'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) h.1 h'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g h')
  (hreg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (c : D.TriClass x y v) (μ : ℤ), Start x y → μ ≤ 0 → IsWFreeTriangle w c →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c,
      IsRegularTriangle p F₀ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)
  {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
  {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
  (hFlim : Tendsto F atTop (𝓝 F₀))
  (hJlim : Tendsto (fun n => J n 1) atTop (𝓝 (P₀ 1)))
  {Top : D.Generator i j → Prop}
  (hd₁top : ∀ (g g' : D.Generator i j) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ (Top g → 1 ≤ ν) ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ ν)

include hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁top hd₂ hd₃ hstart₁ hstart₂ hreg hJ hF hFlim
  hJlim in
/-- **Counts at given ends near a split family.**  If the counted triangles from starts at tops
to given ends eventually avoid `w`, then eventually there are as many to these ends as the ones of
`F₀` avoiding `w`. -/
theorem eventually_ncard_rigidTriangles_eq_of_ends
    {End : D.Generator i j → D.Generator j l → D.Generator i l → Prop}
    (hfree : ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (c : D.TriClass x y v), Start x y → Top x → End x y v →
      IsWFreeTriangle D.w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).Nonempty → IsWFreeTriangle w c) :
    ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l),
      Start x y → Top x → End x y v →
      (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w (F n)
          x.1 y.1 v.1).ncard =
        (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) w F₀
          x.1 y.1 v.1).ncard := by
  filter_upwards [hfree, eventually_forall_triangle_ncard_eq_of_top Δ hij hjl hil hp hp' hadm hw
    hbase hP₀ hF₀ hd₂ hd₃ hstart₁ hstart₂ hreg hJ hF hFlim hd₁top hJlim]
    with n hn hst x y v hs hx he
  have hlim := eventually_forall_triangle_ncard_eq_of_top Δ hij hjl hil hp hp' hadm hw hbase hP₀
    hF₀ hd₂ hd₃ hstart₁ hstart₂ hreg (J := fun _ => P₀) (fun _ => hP₀) (F := fun _ => F₀)
    (fun _ => hF₀) tendsto_const_nhds hd₁top tendsto_const_nhds
  obtain ⟨_, h₀⟩ := hlim.exists
  refine (congrArg Set.ncard (Set.ext fun u => ⟨?_, ?_⟩)).trans
    (ncard_rigidTriangles_eq_of_classes hij hjl hil fun c hc hc0 =>
      ⟨(hst x y v c hs hx hc hc0).1, (h₀ x y v c hs hx hc hc0).1, (hst x y v c hs hx hc hc0).2⟩)
  · rintro ⟨c, hc, hμ, hu⟩
    exact ⟨c, hn x y v c hs hx he hc ((hμ 0).2 rfl) ⟨u, hu⟩, hμ, hu⟩
  · rintro ⟨c, hc, hμ, hu⟩
    refine ⟨c, D.isWFreeTriangle_of_zero fun o => ?_, hμ, hu⟩
    obtain ⟨o', ho'⟩ := hbase (mem_range_self o)
    exact ho' ▸ (hc o' 0).2 rfl

include hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁top hd₂ hd₃ hstart₁ hstart₂ hreg hJ hF hFlim
  hJlim in
/-- **Counts near a split family.**  If the counted triangles from starts at tops eventually
avoid `w`, then eventually there are as many as the ones of `F₀` avoiding `w`. -/
theorem eventually_ncard_rigidTriangles_eq_of_top
    (hfree : ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (c : D.TriClass x y v), Start x y → Top x → IsWFreeTriangle D.w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).Nonempty → IsWFreeTriangle w c) :
    ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l),
      Start x y → Top x →
      (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w (F n)
          x.1 y.1 v.1).ncard =
        (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) w F₀
          x.1 y.1 v.1).ncard :=
  (eventually_ncard_rigidTriangles_eq_of_ends Δ hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₂ hd₃
    hstart₁ hstart₂ hreg hJ hF hFlim hJlim hd₁top (End := fun _ _ _ => True)
    (hfree.mono fun _ h x y v c hs hx _ => h x y v c hs hx)).mono
    fun _ h x y v hs hx => h x y v hs hx trivial

include hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁ hd₂ hd₃ hstart₁ hstart₂ hreg hJ hF hFlim
  hJlim in
/-- **Counts near a split family** when all discs at the first vertex have index at least one. -/
theorem eventually_ncard_rigidTriangles_eq
    (hfree : ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (c : D.TriClass x y v), Start x y → IsWFreeTriangle D.w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).Nonempty → IsWFreeTriangle w c) :
    ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l),
      Start x y →
      (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w (F n)
          x.1 y.1 v.1).ncard =
        (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) w F₀
          x.1 y.1 v.1).ncard :=
  (eventually_ncard_rigidTriangles_eq_of_top Δ hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₂ hd₃
    hstart₁ hstart₂ hreg hJ hF hFlim hJlim (Top := fun _ => True)
    (fun g g' φ hφ u hu hne => (hd₁ g g' φ hφ u hu hne).imp
      fun _ h => ⟨by linarith [h.1], fun _ => h.1, h.2⟩)
    (hfree.mono fun _ h x y v c hs _ => h x y v c hs)).mono fun _ h x y v hs => h x y v hs trivial

end FloerTheory.BorderedUniqueness

end
