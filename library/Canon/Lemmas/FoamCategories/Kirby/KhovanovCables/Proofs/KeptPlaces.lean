/-
Chain maps of labelled states of drawn links that keep what lies over a part of the plane.
-/
import Canon.Bridge.Proofs.KhRTwo.SaddledDiagram
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.IntegralParts

/-!
# Chain maps that keep a part of the plane

Chain maps of the labelled states of drawn links over any ring of coefficients may keep the
crossings and the dots over a part of the plane.  Such maps are combinations of integral ones, so
the theorems on these hold over a field: along a saddle they are multiples of the map of the saddle.

## Main definitions

* `Canon.LinkHomology.KeepsOver`: chain maps of one degree that keep a part of the plane.

## Main results

* `Canon.LinkHomology.KeepsOver.comp`: composites.
* `Canon.LinkHomology.keepsOver_extendStates`: integral maps.
* `Canon.LinkHomology.KeepsOver.exists_areIntegralParts`: all are combinations of integral ones.
* `Canon.LinkHomology.KeepsOver.exists_eq_smul_saddleMap`: maps along a saddle.
-/

noncomputable section

open Set KhRTwo

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] {Z W V : DrawnDiagram} {S : Set (ℝ × ℝ)} {s t : ℤ}

open scoped Classical in
/-- The chain map keeps what lies over the part `S` of the plane and raises the quantum degree by
`s`: it joins only labelled states that agree at the crossings over `S`, and it commutes with the
dots on the arcs there. -/
structure KeepsOver (Z W : DrawnDiagram) (S : Set (ℝ × ℝ)) (s : ℤ)
    (E : Chains R Z.diagram →ₗ[R] Chains R W.diagram) : Prop where
  comm : khovanovDifferential R W.diagram ∘ₗ E = E ∘ₗ khovanovDifferential R Z.diagram
  degree : ∀ g g', E (Pi.single g 1) g' ≠ 0 →
    g'.homologicalDegree = g.homologicalDegree ∧ g'.quantumDegree = g.quantumDegree + s
  state : ∀ g g', E (Pi.single g 1) g' ≠ 0 → ∀ x x', Z.drawing.crossingPoint x ∈ S →
    W.drawing.crossingPoint x' = Z.drawing.crossingPoint x → (x ∈ g.state ↔ x' ∈ g'.state)
  dot : ∀ y ∈ S, ∀ q q', IsOver Z q y → IsOver W q' y →
    signedDot R W q' ∘ₗ E = E ∘ₗ signedDot R Z q

/-- **Maps that keep a part of the plane compose**, if what the first link has there is found again
in the second. -/
theorem KeepsOver.comp {E : Chains R Z.diagram →ₗ[R] Chains R W.diagram}
    {E' : Chains R W.diagram →ₗ[R] Chains R V.diagram} (hE' : KeepsOver W V S t E')
    (hE : KeepsOver Z W S s E) (hm : Matches Z W id S) : KeepsOver Z V S (s + t) (E' ∘ₗ E) := by
  classical
  have key : ∀ g g'', (E' ∘ₗ E) (Pi.single g 1) g'' ≠ 0 →
      ∃ g', E (Pi.single g 1) g' ≠ 0 ∧ E' (Pi.single g' 1) g'' ≠ 0 := fun g g'' h => by
    have hsum : E (Pi.single g 1) = ∑ g', E (Pi.single g 1) g' • (Pi.single g' 1 : Chains R _) := by
      funext g'
      simp [Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.comp_apply, hsum, map_sum, Finset.sum_apply] at h
    obtain ⟨g', -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hg
    exact ⟨g', left_ne_zero_of_mul hg, right_ne_zero_of_mul hg⟩
  refine ⟨?_, fun g g'' h => ?_, fun g g'' h x x'' hx hx'' => ?_, fun y hy q q'' hq hq'' => ?_⟩
  · rw [← LinearMap.comp_assoc, hE'.comm, LinearMap.comp_assoc, hE.comm, LinearMap.comp_assoc]
  · obtain ⟨g', h₁, h₂⟩ := key g g'' (by convert h)
    obtain ⟨h₃, h₄⟩ := hE.degree g g' (by convert h₁)
    obtain ⟨h₅, h₆⟩ := hE'.degree g' g'' (by convert h₂)
    exact ⟨h₅.trans h₃, by omega⟩
  · obtain ⟨g', h₁, h₂⟩ := key g g'' (by convert h)
    obtain ⟨x', hx'⟩ := hm.crossing x hx
    exact (hE.state g g' (by convert h₁) x x' hx hx').trans
      (hE'.state g' g'' (by convert h₂) x' x'' (hx' ▸ hx) (hx''.trans hx'.symm))
  · obtain ⟨q', hq'⟩ := hm.arc y hy q hq
    rw [← LinearMap.comp_assoc, hE'.dot y hy q' q'' hq' hq'', LinearMap.comp_assoc,
      hE.dot y hy q q' hq hq', LinearMap.comp_assoc]

/-- A signed dot on an integral chain. -/
theorem signedDot_castStates (q : MarkedPoint Z.diagram.toUnorientedDiagram)
    (v : Chains ℤ Z.diagram) :
    signedDot R Z q (castStates R Z.diagram v) = castStates R Z.diagram (signedDot ℤ Z q v) := by
  simp only [signedDot, LinearMap.smul_apply, pointDot_castStates, map_zsmul]

/-- Integral maps keep over every ring what they keep over the integers. -/
theorem keepsOver_extendStates {G : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram}
    (hG : KeepsOutside Z W id S G) (hs : RaisesDegree Z W s G)
    (hd : khovanovDifferential ℤ W.diagram ∘ₗ G = G ∘ₗ khovanovDifferential ℤ Z.diagram) :
    KeepsOver Z W S s (extendStates R G) := by
  classical
  have key : ∀ g g', extendStates R G (Pi.single g 1) g' ≠ 0 → G (Pi.single g 1) g' ≠ 0 :=
    fun g g' h h0 => h (by
      rw [← castStates_single, extendStates_castStates, castStates_apply, h0, Int.cast_zero])
  have hone : ∀ g g₁ : KhovanovGenerator Z.diagram.toUnorientedDiagram,
      (Pi.single g 1 : Chains ℤ Z.diagram) g₁ ≠ 0 → g₁ = g := fun g g₁ h => by
    by_contra hne
    exact h (Pi.single_eq_of_ne hne _)
  refine ⟨hom_ext_castStates fun v => ?_, fun g g' h => ?_, fun g g' h x x' hx hx' => ?_,
    fun y hy q q' hq hq' => hom_ext_castStates fun v => ?_⟩
  · simp only [LinearMap.comp_apply, extendStates_castStates, khovanovDifferential_castStates]
    exact congrArg _ (LinearMap.congr_fun hd v)
  · obtain ⟨g₁, h₁, h₂, h₃⟩ := hs _ _ (key g g' (by convert h))
    obtain rfl := hone _ _ h₁
    exact ⟨h₂.symm, h₃.symm⟩
  · obtain ⟨g₁, h₁, h₂⟩ := hG.state _ _ (key g g' (by convert h))
    obtain rfl := hone _ _ h₁
    exact h₂ x x' hx hx'
  · simp only [LinearMap.comp_apply, extendStates_castStates, signedDot_castStates]
    exact congrArg _ (LinearMap.congr_fun (hG.dot y hy q q' hq hq') v)

/-- **Maps that keep a part of the plane are combinations of integral ones.** -/
theorem KeepsOver.exists_areIntegralParts [Module.IsTorsionFree ℤ R]
    {E : Chains R Z.diagram →ₗ[R] Chains R W.diagram} (hE : KeepsOver Z W S s E) :
    ∃ (n : ℕ) (b : Fin n → R) (P : Fin n → Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram),
      AreIntegralParts E b P ∧ ∀ j, KeepsOutside Z W id S (P j) ∧ RaisesDegree Z W s (P j) ∧
        khovanovDifferential ℤ W.diagram ∘ₗ P j = P j ∘ₗ khovanovDifferential ℤ Z.diagram := by
  classical
  obtain ⟨n, b, P, h⟩ := LinkHomology.exists_areIntegralParts E
  have hsingle : ∀ j v g', P j v g' ≠ 0 → ∃ g, v g ≠ 0 ∧ E (Pi.single g 1) g' ≠ 0 := by
    intro j v g' hv
    have hsum : v = ∑ g, v g • (Pi.single g 1 : Chains ℤ Z.diagram) := by
      funext g
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, map_sum, Finset.sum_apply] at hv
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    rw [map_zsmul, Pi.smul_apply] at hg
    refine ⟨g, left_ne_zero_of_smul hg, ?_⟩
    have := h.ne_zero (right_ne_zero_of_smul hg)
    rw [castStates_single] at this
    convert this
  refine ⟨n, b, P, h, fun j => ⟨⟨fun v g' hv => ?_, fun y hy q q' hq hq' => ?_⟩, fun v g' hv => ?_,
    h.comm khovanovDifferential_castStates khovanovDifferential_castStates hE.comm j⟩⟩
  · obtain ⟨g, hg, hg'⟩ := hsingle j v g' hv
    exact ⟨g, hg, hE.state g g' (by convert hg')⟩
  · exact h.comm (signedDot_castStates q) (signedDot_castStates q') (hE.dot y hy q q' hq hq') j
  · obtain ⟨g, hg, hg'⟩ := hsingle j v g' hv
    have := hE.degree g g' (by convert hg')
    exact ⟨g, hg, this.1.symm, this.2.symm⟩

/-- **Maps along a saddle** that keep what lies off it and lower the degree by one are multiples of
its map. -/
theorem KeepsOver.exists_eq_smul_saddleMap [Module.IsTorsionFree ℤ R] {C : LinkDiagram}
    {b : C.SaddleBand} {pre : Z.diagram.Relabelling C}
    {post : (C.saddle b).Relabelling W.diagram} {L L' : Link} (h : IsSaddled pre post)
    (V : C.Drawing L) (V' : (C.saddle b).Drawing L')
    (hcross : ∀ x, Z.drawing.crossingPoint x ∈ S)
    (hZ : ∀ B (k : Z.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ S, IsOver Z q y ∧
      markedCircle q B = k)
    (hW : ∀ B (k : W.diagram.toUnorientedDiagram.Circle B), ∃ q, ∃ y ∈ S, IsOver W q y ∧
      markedCircle q B = k)
    (hZW : ∀ y ∈ S, (∃ q, IsOver Z q y) ↔ ∃ q, IsOver W q y)
    {E : Chains R Z.diagram →ₗ[R] Chains R W.diagram} (hE : KeepsOver Z W S (-1) E) :
    ∃ c : R, E = c • extendStates R (saddleMap pre post) := by
  obtain ⟨n, b, P, hP, h'⟩ := hE.exists_areIntegralParts
  exact hP.exists_eq_smul fun j =>
    h.exists_eq_smul_saddleMap V V' hcross hZ hW hZW (h' j).1 (h' j).2.1 (h' j).2.2

end Canon.LinkHomology

end
