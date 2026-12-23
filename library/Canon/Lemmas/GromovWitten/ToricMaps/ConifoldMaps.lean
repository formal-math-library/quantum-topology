/-
The stable maps to the resolved conifold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap
import Canon.Lemmas.GromovWitten.ToricMaps.Graph
import Canon.Lemmas.GromovWitten.ToricMaps.StableMap
import Canon.Lemmas.GromovWitten.ToricSpace.InvariantCurves

/-!
# The stable maps to the resolved conifold

A stable map to the projective line gives one to every toric threefold with an invariant curve.  For
the resolved conifold these are all stable maps of positive degree, because the functions on it are
constant on a compact curve.

## Main definitions

* `GromovWitten.ToricTriangulation.InteriorSide.stableMap`: stable maps to an invariant curve.
* `GromovWitten.conifoldModuliEquiv`: the moduli space of stable maps to the resolved conifold.

## Main results

* `GromovWitten.bijective_stableMap_conifoldCurve`: the stable maps to the resolved conifold.
* `GromovWitten.conifoldModuliEquiv_mem_fixedLocus_iff`: those that the torus fixes.
-/

open Function Set StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {a b c : ℤ} {g n d : ℕ}

/-! ### Functions on the threefold -/

/-- A monomial vanishes on the divisors of the vertices at which its exponent is not zero. -/
theorem character_eq_zero_iff {x : X.ComplexPoints} : character a b c x = 0 ↔
    ∃ p : X.Vertex, a * p.1.1 + b * p.1.2 + c ≠ 0 ∧ x ∉ X.piece {p.1}ᶜ := by
  obtain ⟨z, rfl⟩ := point_surjective x
  refine Finset.prod_eq_zero_iff.trans ?_
  simp only [Finset.mem_univ, true_and, point_mem_piece]
  refine exists_congr fun p => ⟨fun h => ⟨fun h0 => ?_, fun h1 => ?_⟩, fun ⟨h, h1⟩ => ?_⟩
  · rw [h0, zpow_zero] at h
    exact one_ne_zero h
  · exact zpow_ne_zero _ (h1 p (by simp)) h
  · push Not at h1
    obtain ⟨q, hq, h0⟩ := h1
    obtain rfl : q = p := Subtype.ext (not_not.1 hq)
    rw [h0, zero_zpow _ h]

/-- A monomial whose exponents are not negative is holomorphic. -/
theorem mdifferentiable_character
    (h : ∀ σ i, 0 ≤ a * (X.vertex σ i).1 + b * (X.vertex σ i).2 + c) :
    MDifferentiable 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ) (character (X := X) a b c) := fun x => by
  obtain ⟨σ, hσ⟩ := exists_mem_piece x
  have h1 : Differentiable ℂ fun u : Fin 3 → ℂ =>
      ∏ j, u j ^ (a * (X.vertex σ j).1 + b * (X.vertex σ j).2 + c) := fun u => by
    have h2 (j : Fin 3) := (differentiableAt_apply (𝕜 := ℂ) j u).zpow (.inr (h σ j))
    simp only [Fin.prod_univ_three]
    exact ((h2 0).mul (h2 1)).mul (h2 2)
  refine ((h1 _).mdifferentiableAt.comp x (mdifferentiableAt_chart hσ)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_piece _).mem_nhds hσ] with y hy
  rw [comp_apply, ← character_chartMap, chartMap_chart hy]

/-- A holomorphic function on the threefold is constant on a stable map. -/
theorem StableMap.apply_toFun_eq {β : ℤ × ℤ →₀ ℤ} (f : X.StableMap g n β) {φ : X.ComplexPoints → ℂ}
    (hφ : MDifferentiable 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ) φ) (x y : f.curve.carrier) :
    φ (f.toFun x) = φ (f.toFun y) := by
  have := f.connected
  have h1 := (hφ.comp f.mdifferentiable).isLocallyConstant
  have h2 : IsLocallyConstant (Quot.lift (φ ∘ f.toFun) (by
      rintro _ _ ⟨k, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact congrArg φ (f.toFun_node k)) : f.curve.Glued → ℂ) := fun s =>
    isQuotientMap_quot_mk.isOpen_preimage.1 (h1 s)
  exact h2.apply_eq_of_preconnectedSpace (Quot.mk _ x) (Quot.mk _ y)

/-! ### Stable maps to an invariant curve -/

namespace InteriorSide

variable (e : X.InteriorSide)

/-- **Stable maps to an invariant curve**: a stable map of degree `d` to the projective line gives
one to the threefold, whose class is `d` times that of the curve. -/
def stableMap (f : FixedMaps.StableMap g n d) : X.StableMap g n (d • curveClass e) where
  curve := f.curve
  toFun x := e.line (f.toFun x)
  connected := f.connected
  genus_eq := f.genus_eq
  mdifferentiable := e.mdifferentiable_line.comp f.mdifferentiable
  toFun_node k := congrArg e.line (f.toFun_node k)
  hasClass := (hasClass_line_comp_iff e f.mdifferentiable).2 f.finite_ncard_ne
  stable x hx := f.stable x fun y hy => e.injective_line (hx y hy)

theorem injective_stableMap : Injective (e.stableMap : FixedMaps.StableMap g n d → _) := by
  rintro ⟨C, f, _, _, _, _, _, _⟩ ⟨C', f', _, _, _, _, _, _⟩ h
  obtain ⟨rfl, h⟩ := StableMap.mk.inj h
  obtain rfl : f = f' := funext fun x => e.injective_line (congrFun (eq_of_heq h) x)
  rfl

/-- The isomorphisms of stable maps to an invariant curve are those of the maps to the line. -/
theorem isIso_stableMap_iff {f f' : FixedMaps.StableMap g n d}
    {b : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier} :
    StableMap.IsIso (e.stableMap f) (e.stableMap f') b ↔ FixedMaps.StableMap.IsIso f f' b :=
  and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ => e.injective_line.eq_iff

/-- The torus of the threefold turns the line. -/
theorem smul_stableMap (s : X.volumeTorus) (f : FixedMaps.StableMap g n d) :
    s • e.stableMap f = e.stableMap (chartCharacter e.source.1 (e.source.2 + 2) s.1 • f) :=
  StableMap.ext rfl (heq_of_eq (funext fun _ => e.smul_line s.1 _))

end InteriorSide

end GromovWitten.ToricTriangulation

namespace GromovWitten

open ToricTriangulation

variable {g n d : ℕ}

/-- A stable map of positive degree to the resolved conifold lies in the zero section. -/
theorem mem_range_line_conifoldCurve (hd : 0 < d)
    (f : resolvedConifold.StableMap g n (conifoldClass d)) (x : f.curve.carrier) :
    f.toFun x ∈ range conifoldCurve.line := by
  -- the map meets the divisors of the two vertices off the diagonal
  have h0 {p : ℤ × ℤ} (hp : p = (0, 0) ∨ p = (1, 1)) :
      ∃ y, f.toFun y ∉ resolvedConifold.piece {p}ᶜ := by
    refine f.hasClass.exists_notMem_piece ?_
    have h1 (e : resolvedConifold.InteriorSide) :
        curveClass e (resolvedConifold.apex e.source) = 1 :=
      (e.curveClass_of_notMem e.apex_source_notMem).trans (if_pos rfl)
    have h : curveClass conifoldCurve p = 1 := by
      obtain rfl | rfl := hp
      · exact h1 conifoldCurve
      · exact resolvedConifold.curveClass_swap conifoldCurve ▸ h1 conifoldCurve.swap
    rw [conifoldClass, Finsupp.smul_apply, h]
    simpa using hd.ne'
  -- so the functions that vanish on one of these divisors are zero on the map
  have key {p r : ℤ × ℤ} {a b c : ℤ} (h : ∀ (σ : Fin 2) (i : Fin 3),
      0 ≤ a * (conifoldVertex σ i).1 + b * (conifoldVertex σ i).2 + c ∧
        (a * (conifoldVertex σ i).1 + b * (conifoldVertex σ i).2 + c ≠ 0 ↔
          conifoldVertex σ i = p ∨ conifoldVertex σ i = r)) (hp : p = (0, 0) ∨ p = (1, 1)) :
      f.toFun x ∉ resolvedConifold.piece {p}ᶜ ∨ f.toFun x ∉ resolvedConifold.piece {r}ᶜ := by
    obtain ⟨y, hy⟩ := h0 hp
    obtain ⟨σ, i, hσ⟩ : ∃ (σ : Fin 2) (i : Fin 3), conifoldVertex σ i = p := by
      obtain rfl | rfl := hp <;> decide
    have h2 : character a b c (f.toFun x) = 0 :=
      (f.apply_toFun_eq (mdifferentiable_character fun σ i => (h σ i).1) x y).trans
        (character_eq_zero_iff.2 ⟨⟨p, σ, i, hσ⟩, hσ ▸ (h σ i).2.2 (.inl hσ), hy⟩)
    obtain ⟨⟨q, τ, j, rfl⟩, h3, h4⟩ := character_eq_zero_iff.1 h2
    obtain rfl | rfl := (h τ j).2.1 h3
    exacts [.inl h4, .inr h4]
  -- no point lies on both divisors
  have h1 : f.toFun x ∈ resolvedConifold.piece {(0, 0)}ᶜ ∨
      f.toFun x ∈ resolvedConifold.piece {(1, 1)}ᶜ := by
    obtain ⟨σ, hσ⟩ := exists_mem_piece (f.toFun x)
    have h : ∀ σ : Fin 2, (∀ i, conifoldVertex σ i ≠ (0, 0)) ∨
        ∀ i, conifoldVertex σ i ≠ (1, 1) := by decide
    exact (h σ).imp (fun h => piece_mono (by rintro _ ⟨i, rfl⟩; exact h i) hσ)
      fun h => piece_mono (by rintro _ ⟨i, rfl⟩; exact h i) hσ
  refine conifoldCurve.mem_range_line_iff.2 (h1.elim (fun h1 => ⟨?_, ?_⟩) fun h1 => ⟨?_, ?_⟩)
  · exact (key (a := 0) (b := -1) (c := 1) (by decide) (.inl rfl)).resolve_left (not_not.2 h1)
  · exact (key (a := -1) (b := 0) (c := 1) (by decide) (.inl rfl)).resolve_left (not_not.2 h1)
  · exact (key (a := 1) (b := 0) (c := 0) (by decide) (.inr rfl)).resolve_left (not_not.2 h1)
  · exact (key (a := 0) (b := 1) (c := 0) (by decide) (.inr rfl)).resolve_left (not_not.2 h1)

/-- **The stable maps to the resolved conifold** of class `d [ℙ¹]`, for `d > 0`, are those of degree
`d` to its zero section. -/
theorem bijective_stableMap_conifoldCurve (hd : 0 < d) :
    Bijective (conifoldCurve.stableMap :
      FixedMaps.StableMap g n d → resolvedConifold.StableMap g n (conifoldClass d)) := by
  refine ⟨conifoldCurve.injective_stableMap, fun f => ?_⟩
  have hf := mem_range_line_conifoldCurve hd f
  have h1 (x) : conifoldCurve.line (conifoldCurve.lineCoordinate (f.toFun x)) = f.toFun x := by
    obtain ⟨q, hq⟩ := hf x
    rw [← hq, InteriorSide.lineCoordinate_line]
  have h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x => conifoldCurve.lineCoordinate (f.toFun x) :=
    fun x => conifoldCurve.mdifferentiableAt_lineCoordinate (f.mdifferentiable x) (.of_forall hf)
  exact ⟨{
    curve := f.curve
    toFun := fun x => conifoldCurve.lineCoordinate (f.toFun x)
    connected := f.connected
    genus_eq := f.genus_eq
    mdifferentiable := h2
    toFun_node := fun k => congrArg _ (f.toFun_node k)
    finite_ncard_ne := (hasClass_line_comp_iff conifoldCurve h2).1 (by
      simpa only [h1] using f.hasClass)
    stable := fun x hx => f.stable x fun y hy => by rw [← h1 y, ← h1 x, hx y hy] },
    StableMap.ext rfl (heq_of_eq (funext h1))⟩

/-- **The moduli space of stable maps to the resolved conifold** of class `d [ℙ¹]`, for `d > 0`, is
that of the stable maps of degree `d` to the projective line. -/
def conifoldModuliEquiv (g n : ℕ) (hd : 0 < d) : FixedMaps.StableMap.Moduli g n d ≃
    StableMap.Moduli resolvedConifold g n (conifoldClass d) :=
  Quotient.congr (.ofBijective _ (bijective_stableMap_conifoldCurve hd)) fun _ _ =>
    exists_congr fun _ => conifoldCurve.isIso_stableMap_iff.symm

/-- The torus of the resolved conifold turns the projective line. -/
theorem smul_conifoldModuliEquiv (hd : 0 < d) (s : resolvedConifold.volumeTorus)
    (q : FixedMaps.StableMap.Moduli g n d) :
    s • conifoldModuliEquiv g n hd q = conifoldModuliEquiv g n hd
      (chartCharacter conifoldCurve.source.1 (conifoldCurve.source.2 + 2) s.1 • q) :=
  Quotient.inductionOn q fun f => congrArg StableMap.toModuli (conifoldCurve.smul_stableMap s f)

/-- **The fixed locus**: the torus of the resolved conifold fixes a stable map exactly if the circle
fixes the map to the projective line. -/
theorem conifoldModuliEquiv_mem_fixedLocus_iff (hd : 0 < d)
    {q : FixedMaps.StableMap.Moduli g n d} :
    conifoldModuliEquiv g n hd q ∈ resolvedConifold.fixedLocus g n (conifoldClass d) ↔
      q ∈ FixedMaps.fixedLocus g n d := by
  refine ⟨fun h c => ?_, fun h s => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := conifoldCurve.exists_turn_eq c
    exact (conifoldModuliEquiv g n hd).injective
      ((smul_conifoldModuliEquiv hd ⟨s, hs⟩ q).symm.trans (h _))
  · exact (smul_conifoldModuliEquiv hd s q).trans (congrArg _ (h _))

end GromovWitten
