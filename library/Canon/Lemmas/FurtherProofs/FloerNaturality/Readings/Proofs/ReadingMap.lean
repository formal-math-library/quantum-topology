/-
The map of chains of a reading is an isomorphism of complexes.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.CarriedClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.ImageGenerators
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Reading

/-!
# The complex of a reading

A reading of a vertex on the surface of a diagram has the generators of the vertex, read on that
surface, and the same discs.  So the map of chains that it gives is an isomorphism of complexes.

## Main results

* `FurtherProofs.FloerNaturality.levelCount_of_carries`: the counts of discs correspond under a
  biholomorphism of surfaces.
* `FurtherProofs.FloerNaturality.IsReading.exists_equiv`: the generators are the same.
* `FurtherProofs.FloerNaturality.IsReading.isEquivariantChainMap`: the isomorphism.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **The counts of discs correspond** under a biholomorphism of the surfaces that carries the
circles, in any order, and the path. -/
theorem levelCount_of_carries {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {n n' : ℕ} {a b : Fin n → Set S} {a' b' : Fin n' → Set S'}
    {x y : SymmetricProductSpace S n} {x' y' : SymmetricProductSpace S' n'} (e : n' = n)
    {h : S ≃ₜ S'} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm)
    {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) (SymmetricProductSpace S' n')}
    (hJ : IntertwinesPaths h J J') {τ ρ : Fin n' ≃ Fin n} (ha : ∀ i, a' i = h '' a (τ i))
    (hb : ∀ i, b' i = h '' b (ρ i)) (hx : Carries h x x') (hy : Carries h y y') (z : S) (m : ℤ) :
    levelCount SymmetricProductSpace.mk a' b' (h z) J' x' y' m =
      levelCount SymmetricProductSpace.mk a b z J x y m := by
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_isCarriedClass e hh hh' hJ ha hb hx hy (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top
  unfold levelCount
  split_ifs with hm
  · rfl
  refine (finsum_comp_equiv Ψ).symm.trans (finsum_congr fun φ => ?_)
  have hμ := (hΨ φ).isMaslovIndex_iff
  have hn := (hΨ φ).isClassMultiplicity_iff z
  have hiff := and_congr (hμ 1) (and_congr
    (forall_congr' fun μ => imp_congr (hμ μ) (Iff.rfl (a := μ = 1)))
    (forall_congr' fun k => iff_congr (hn k) (Iff.rfl (a := k = m))))
  split_ifs with h1 h2 h2
  · exact congrArg (Nat.cast (R := ZMod 2))
      (Nat.card_congr (hΨ φ).nonempty_homeomorph.some.toEquiv).symm
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

section Tuples

variable {M : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {S S' : Type*}
  [TopologicalSpace S] [TopologicalSpace S'] {g g' : ℕ} {H₁ H₂ : Set M} {z : M}
  {s : Manifold.VectorFieldClass (𝓡 3) M} {ι : S → M} {ι' : S' → M} {h : S → S'}
  {α β : Fin g → Circle → S} {α' β' : Fin g' → Circle → S'} {π ρ : Fin g' ≃ Fin g}

/-- A map of surfaces in a manifold that carries the circles carries the tuples with one point on
every circle and with a given `Spin^c` structure to such tuples. -/
theorem exists_carries_of_circles (hι : ∀ p, ι' (h p) = ι p)
    (hα : ∀ i, range (α' i) = range (h ∘ α (π i))) (hβ : ∀ i, range (β' i) = range (h ∘ β (ρ i)))
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ α) ∩ torus (range ∘ β))
    (hs : ∃ p, SymmetricProductSpace.mk p = x ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ α i) (fun i => ι ∘ β i) z (ι ∘ p) s) :
    ∃ y ∈ torus (range ∘ α') ∩ torus (range ∘ β'), Carries h x y ∧
      ∃ p, SymmetricProductSpace.mk p = y ∧
        IsGeneratorSpinClass H₁ H₂ (fun i => ι' ∘ α' i) (fun i => ι' ∘ β' i) z (ι' ∘ p) s := by
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := hx
  obtain ⟨p₀, hp₀, hs⟩ := hs
  have mem : ∀ {c : Circle → S} {c' : Circle → S'} {u : S}, range c' = range (h ∘ c) →
      u ∈ range c → h u ∈ range c' := by
    rintro c c' _ e ⟨t, rfl⟩
    exact e ▸ mem_range_self t
  have key : ∀ {c : Circle → S} {c' : Circle → S'}, range c' = range (h ∘ c) →
      range (ι' ∘ c') = range (ι ∘ c) := by
    intro c c' hcc
    rw [range_comp, hcc, ← range_comp]
    exact congrArg range (funext fun t => hι (c t))
  have hpq : SymmetricProductSpace.mk (h ∘ q ∘ ρ) = SymmetricProductSpace.mk (h ∘ p ∘ π) := by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π.trans (σ.symm.trans ρ.symm), ?_⟩
    funext i
    simp
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p₀ p).1 (hp₀.trans hpx.symm)
  exact ⟨_, ⟨⟨h ∘ (p₀ ∘ τ) ∘ π, fun i => mem (hα i) (hp (π i)), rfl⟩, h ∘ q ∘ ρ,
    fun i => mem (hβ i) (hq (ρ i)), hpq⟩, ⟨p₀ ∘ τ, π, hpx, rfl⟩, _, rfl,
    isGeneratorSpinClass_of_equiv π ρ (π.trans τ) (fun i => key (hα i)) (fun i => key (hβ i))
      (fun k => hι _) hs⟩

end Tuples

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}
  {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface} {h : IsPair hd a b} {n : FloerVertex X f s}
  {Z : MarkedSurface B.Surface} {r : PathDatum (h.generators s) Z}
  {k : Z.Carrier ≃ₜ n.diagram.Surface}

namespace IsReading

variable (H : IsReading s h n Z r k)

include H

/-- The circles of the vertex are those of the reading in another order. -/
theorem exists_equiv_circles : ∃ π ρ : Fin (n.diagram.genus + 1 - 1) ≃ Fin (B.genus + 1 - 1),
    (∀ i, range (n.diagram.lower i) = range (k ∘ Z.map ∘ a (π i))) ∧
      ∀ i, range (n.diagram.upper i) = range (k ∘ Z.map ∘ b (ρ i)) := by
  have key : ∀ {c : Fin (B.genus + 1 - 1) → Circle → B.Surface}
      {c' : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      (Pairwise fun i j => Disjoint (range (n.diagram.inclusion ∘ c' i))
        (range (n.diagram.inclusion ∘ c' j))) →
      (range fun i => range (k ∘ Z.map ∘ c i)) = range (range ∘ c') →
        ∃ π : Fin (n.diagram.genus + 1 - 1) ≃ Fin (B.genus + 1 - 1),
          ∀ i, range (c' i) = range (k ∘ Z.map ∘ c (π i)) := by
    intro c c' hc hc' e
    refine IsConjugateDiagram.exists_equiv_of_range_eq (fun i j hij => ?_) (fun i j hij => ?_)
      (fun _ => range_nonempty _) (fun _ => range_nonempty _) e.symm
    · have h1 := (disjoint_image_iff (k.injective.comp Z.map.injective)).2 (hc hij)
      rwa [← range_comp, ← range_comp] at h1
    · have h1 := hc' hij
      simp only [range_comp n.diagram.inclusion] at h1
      exact h1.of_image
  obtain ⟨π, hπ⟩ := key h.lower.disjoint n.diagram.isDiagram.isPointed.lower_disjoint H.lower
  obtain ⟨ρ, hρ⟩ := key h.upper.disjoint n.diagram.isDiagram.isPointed.upper_disjoint H.upper
  exact ⟨π, ρ, hπ, hρ⟩

/-- **The generators of the vertex are those of the reading.** -/
theorem exists_equiv : ∃ e : n.diagram.spinGenerators s ≃ h.generators s,
    ∀ x y, Carries (k ∘ Z.map) y.1.1 x.1.1 ↔ y = e x := by
  obtain ⟨π, ρ, hπ, hρ⟩ := H.exists_equiv_circles
  let κ : B.Surface ≃ₜ n.diagram.Surface := Z.map.toHomeomorph.trans k
  have hκ : ∀ p, n.diagram.inclusion (κ p) = B.inclusion p := congrFun H.inclusion
  have h1 : ∀ y : h.generators s, ∃ x : n.diagram.spinGenerators s, Carries κ y.1.1 x.1.1 := by
    intro y
    obtain ⟨x, hx, hc, hs⟩ := exists_carries_of_circles hκ hπ hρ y.1.2 y.2
    rw [← H.bodies.1, ← H.bodies.2, ← hκ, show κ B.basepoint = _ from H.basepoint] at hs
    exact ⟨⟨⟨x, hx⟩, hs⟩, hc⟩
  have hsymm : ∀ {c : Circle → B.Surface} {c' : Circle → n.diagram.Surface},
      range c' = range (k ∘ Z.map ∘ c) → range c = range (κ.symm ∘ c') := by
    intro c c' e
    rw [range_comp κ.symm, e, ← range_comp]
    exact congrArg range (funext fun t => (κ.symm_apply_apply (c t)).symm)
  have h2 : ∀ x : n.diagram.spinGenerators s, ∃ y : h.generators s,
      Carries κ.symm x.1.1 y.1.1 := by
    intro x
    obtain ⟨y, hy, hc, hs⟩ := exists_carries_of_circles (ι' := B.inclusion) (h := κ.symm)
      (α' := a) (β' := b) (π := π.symm) (ρ := ρ.symm)
      (fun p => (hκ _).symm.trans (congrArg _ (κ.apply_symm_apply p)))
      (fun i => hsymm ((hπ _).trans (by rw [π.apply_symm_apply])))
      (fun i => hsymm ((hρ _).trans (by rw [ρ.apply_symm_apply]))) x.1.2 x.2
    rw [H.bodies.1, H.bodies.2, ← H.basepoint, show n.diagram.inclusion (k (Z.map _)) = _ from
      hκ _] at hs
    exact ⟨⟨⟨y, hy⟩, hs⟩, hc⟩
  choose u hu using h1
  choose v hv using h2
  refine ⟨⟨v, u, fun x => ?_, fun y => ?_⟩, fun x y => ?_⟩
  · exact Subtype.ext (Subtype.ext (Carries.unique (hu (v x)) (hv x).symm))
  · exact Subtype.ext (Subtype.ext (Carries.unique (hv (u y)) (hu y).symm))
  · refine ⟨fun hy => Subtype.ext (Subtype.ext (Carries.unique (h := κ.symm)
      (Carries.symm (h := κ) hy) (hv x))), ?_⟩
    rintro rfl
    exact (hv x).symm

/-- The numbers of discs of the reading are those of the vertex. -/
theorem markedCount_eq {x x' : n.diagram.spinGenerators s} {y y' : h.generators s}
    (hy : Carries (k ∘ Z.map) y.1.1 x.1.1) (hy' : Carries (k ∘ Z.map) y'.1.1 x'.1.1) (m : ℤ) :
    markedCount (D := h.diagram) 0 (h.generators s) Z r.2.1 y y' m =
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path x.1.1 x'.1.1 m := by
  obtain ⟨π, ρ, hπ, hρ⟩ := H.exists_equiv_circles
  have hc : ∀ {x : n.diagram.spinGenerators s} {y : h.generators s},
      Carries (k ∘ Z.map) y.1.1 x.1.1 → Carries k (markedGenerator h.diagram Z y).1 x.1.1 := by
    rintro x y ⟨p, σ, hp, hx⟩
    exact ⟨Z.map ∘ p, σ, (SymFamily.symmetricMap_mk Z.map p).symm.trans (congrArg _ hp), hx⟩
  rw [← H.basepoint]
  exact (levelCount_of_carries (Fin.equiv_iff_eq.1 ⟨π⟩) H.holomorphic.1 H.holomorphic.2 H.path
    (τ := π) (ρ := ρ) (fun i => (hπ i).trans (range_comp _ _))
    (fun i => (hρ i).trans (range_comp _ _)) (hc hy) (hc hy') _ m).symm

/-- **The map of chains of a reading is an isomorphism of complexes.** -/
theorem isEquivariantChainMap : IsEquivariantChainMap n.chainU n.chainDifferential
      (lowerLevel (ZMod 2) (h.generators s) f.levels)
      (levelDifferential (markedCount (D := h.diagram) 0 (h.generators s) Z r.2.1) f.levels)
      (readingMap s h n (k ∘ Z.map)) ∧ Bijective (readingMap s h n (k ∘ Z.map)) := by
  obtain ⟨e, he⟩ := H.exists_equiv
  rw [show readingMap s h n (k ∘ Z.map) = relabel (ZMod 2) f.levels e from
    levelMap_pointCoefficient_equiv e he f.levels]
  exact ⟨isEquivariantChainMap_relabel e fun x x' m =>
    H.markedCount_eq ((he x _).2 rfl) ((he x' _).2 rfl) m, bijective_relabel e⟩

end IsReading

end FurtherProofs.FloerNaturality
