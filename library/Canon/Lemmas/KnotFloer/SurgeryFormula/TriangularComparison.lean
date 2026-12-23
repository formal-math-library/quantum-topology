/-
Comparison of a complex with a larger one through a triangular map.
-/
import Canon.Lemmas.FloerAnalysis.ALG.EnergyFiltration
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedHomology

/-!
# Triangular comparison maps

The comparison of the Floer complex of a surgery with the mapping cone of the last map of a
surgery triangle.  The generators of the target are those of the source, a set of further
generators and a second copy of these.  If a chain map has the first identification as leading
part and the differential of the target carries the further generators to their copies by leading
parts, then the map is bijective on homology.  For graded complexes the part of the map of the
degree of the leading part has the same properties, so the graded homology modules agree.

## Main results

* `KnotFloer.SurgeryFormula.quasiIso_of_triangular`: the map is bijective on homology.
* `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_of_triangular`: the graded modules agree.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp HeegaardFloer FloerAnalysis.EnergyFiltration

variable {B Q B' P : Type*} [Preorder P] {w : B' → P} (e : B ⊕ (Q ⊕ Q) ≃ B')
  {d : Module.End (ZMod 2) (B →₀ ZMod 2)} {d' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
  (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2))

/-- The further generators of the target, as a map of spans. -/
private def furtherIncl : (Q →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) fun q => e (Sum.inr (Sum.inl q))

/-- A source vector and two combinations of further generators, sent to the image of the first,
the second and the boundary of the third. -/
private def splitMap (d' : Module.End (ZMod 2) (B' →₀ ZMod 2)) :
    (B ⊕ (Q ⊕ Q) →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2) :=
  f.coprod ((furtherIncl e).coprod (d' ∘ₗ furtherIncl e)) ∘ₗ
    ((sumFinsuppLEquivProdFinsupp (ZMod 2)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
        (sumFinsuppLEquivProdFinsupp (ZMod 2)))).toLinearMap

private theorem splitMap_apply (d' : Module.End (ZMod 2) (B' →₀ ZMod 2)) (u : B →₀ ZMod 2)
    (x y : Q →₀ ZMod 2) :
    splitMap e f d' (sumElim u (sumElim x y)) = f u + (furtherIncl e x + d' (furtherIncl e y)) := by
  simp [splitMap]

/-- **A triangular comparison map is bijective on homology.** -/
theorem quasiIso_of_triangular (hwf : WellFounded fun x y : B' => w x < w y)
    (hd' : d' ∘ₗ d' = 0) (hfd : ∀ v, f (d v) = d' (f v))
    (hf : ∀ b, f (single b 1) - single (e (Sum.inl b)) 1 ∈
      supported (ZMod 2) (ZMod 2) {y | w y < w (e (Sum.inl b))})
    (hq : ∀ q, d' (single (e (Sum.inr (Sum.inl q))) 1) - single (e (Sum.inr (Sum.inr q))) 1 ∈
      supported (ZMod 2) (ZMod 2) {y | w y < w (e (Sum.inr (Sum.inr q)))}) :
    (∀ v, d v = 0 → f v ∈ LinearMap.range d' → v ∈ LinearMap.range d) ∧
      ∀ y, d' y = 0 → ∃ v, d v = 0 ∧ f v - y ∈ LinearMap.range d' := by
  have hbij : Function.Bijective (splitMap e f d') := by
    refine bijective_of_upperTriangular hwf e _ ?_
    rintro (b | q | q)
    · simpa [splitMap, furtherIncl] using hf b
    · simp [splitMap, furtherIncl]
    · simpa [splitMap, furtherIncl] using hq q
  have hd'' : ∀ y, d' (d' y) = 0 := fun y => LinearMap.congr_fun hd' y
  have hsplit : ∀ z, ∃ u x y, z = f u + (furtherIncl e x + d' (furtherIncl e y)) := fun z => by
    obtain ⟨c, rfl⟩ := hbij.2 z
    obtain ⟨u, c', rfl⟩ : ∃ u c', c = sumElim u c' :=
      ⟨c.comapDomain Sum.inl Sum.inl_injective.injOn,
        c.comapDomain Sum.inr Sum.inr_injective.injOn, Finsupp.ext fun i => by cases i <;> simp⟩
    obtain ⟨x, y, rfl⟩ : ∃ x y, c' = sumElim x y :=
      ⟨c'.comapDomain Sum.inl Sum.inl_injective.injOn,
        c'.comapDomain Sum.inr Sum.inr_injective.injOn, Finsupp.ext fun i => by cases i <;> simp⟩
    exact ⟨u, x, y, splitMap_apply e f d' u x y⟩
  have huniq : ∀ u x y v, f u + (furtherIncl e x + d' (furtherIncl e y)) = f v →
      u = v ∧ x = 0 ∧ y = 0 := fun u x y v h => by
    have h' := hbij.1 (a₁ := sumElim u (sumElim x y)) (a₂ := sumElim v (sumElim 0 0))
      (by rw [splitMap_apply, splitMap_apply, h]; simp)
    refine ⟨Finsupp.ext fun i => ?_, Finsupp.ext fun i => ?_, Finsupp.ext fun i => ?_⟩
    · simpa using DFunLike.congr_fun h' (Sum.inl i)
    · simpa using DFunLike.congr_fun h' (Sum.inr (Sum.inl i))
    · simpa using DFunLike.congr_fun h' (Sum.inr (Sum.inr i))
  refine ⟨fun v _ hv => ?_, fun z hz => ?_⟩
  · obtain ⟨c, hc⟩ := hv
    obtain ⟨u, x, y, rfl⟩ := hsplit c
    rw [map_add, map_add, hd'', add_zero, ← hfd] at hc
    have := huniq (d u) 0 x v (by simpa using hc)
    exact ⟨u, this.1⟩
  · obtain ⟨u, x, y, rfl⟩ := hsplit z
    rw [map_add, map_add, hd'', add_zero, ← hfd] at hz
    obtain ⟨hu, -, rfl⟩ := huniq (d u) 0 x 0 (by simpa using hz)
    refine ⟨u, hu, furtherIncl e y, ?_⟩
    simp only [map_zero, zero_add, sub_add_cancel_left, ZModModule.neg_eq_self]

/-- **The graded homology modules of a triangular comparison agree**: if the leading part has one
degree, the part of the map of that degree is again a triangular map of complexes over `F₂[U]`. -/
theorem hasRelativelyGradedEquiv_of_triangular {U : Module.End (ZMod 2) (B →₀ ZMod 2)}
    {U' : Module.End (ZMod 2) (B' →₀ ZMod 2)} {gr : B → ℤ} {gr' : B' → ℤ} {c : ℤ}
    (hwf : WellFounded fun x y : B' => w x < w y) (hd' : d' ∘ₗ d' = 0)
    (hc : Commute U d) (hc' : Commute U' d')
    (hδ : IsHomogeneous gr gr (-1) d) (hδ' : IsHomogeneous gr' gr' (-1) d')
    (hU : IsHomogeneous gr gr (-2) U) (hU' : IsHomogeneous gr' gr' (-2) U')
    (hfd : f ∘ₗ d = d' ∘ₗ f) (hfU : f ∘ₗ U = U' ∘ₗ f)
    (hlead : ∀ b, gr' (e (Sum.inl b)) = gr b + c)
    (hf : ∀ b, f (single b 1) - single (e (Sum.inl b)) 1 ∈
      supported (ZMod 2) (ZMod 2) {y | w y < w (e (Sum.inl b))})
    (hq : ∀ q, d' (single (e (Sum.inr (Sum.inl q))) 1) - single (e (Sum.inr (Sum.inr q))) 1 ∈
      supported (ZMod 2) (ZMod 2) {y | w y < w (e (Sum.inr (Sum.inr q)))}) :
    HasRelativelyGradedEquiv (R := ZMod 2) (homologyPiece U d gr) (homologyPiece U' d' gr') := by
  set g := homPart gr gr' c f
  have hgd : g ∘ₗ d = d' ∘ₗ g := by
    rw [← homPart_comp_right (k := c) (l := c - 1) f hδ (by omega), hfd,
      homPart_comp_left (k := c) hδ' f (by omega)]
  have hgU : g ∘ₗ U = U' ∘ₗ g := by
    rw [← homPart_comp_right (k := c) (l := c - 2) f hU (by omega), hfU,
      homPart_comp_left (k := c) hU' f (by omega)]
  have hg : ∀ b, g (single b 1) - single (e (Sum.inl b)) 1 ∈
      supported (ZMod 2) (ZMod 2) {y | w y < w (e (Sum.inl b))} := fun b => by
    rw [show g (single b 1) = (f (single b 1)).filter (gr' · = gr b + c) from homPart_single c f b,
      ← filter_single_of_pos (b := (1 : ZMod 2)) (gr' · = gr b + c) (hlead b), ← filter_sub,
      mem_supported]
    refine subset_trans ?_ ((mem_supported (ZMod 2) _).1 (hf b))
    rw [support_filter]
    exact Finset.coe_subset.2 (Finset.filter_subset _ _)
  obtain ⟨hinj, hsurj⟩ :=
    quasiIso_of_triangular e g hwf hd' (fun v => LinearMap.congr_fun hgd v) hg hq
  exact hasRelativelyGradedEquiv_of_quasiIso hc hc' hδ hδ' g
    (fun v => LinearMap.congr_fun hgd v) (fun v => LinearMap.congr_fun hgU v)
    (isHomogeneous_homPart c f) hinj hsurj

end KnotFloer.SurgeryFormula
