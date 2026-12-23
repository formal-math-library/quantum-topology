/-
Plain paths over marked surfaces of necks.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.GuardedPath
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckMarking

/-!
# Plain paths

A path of the old diagram that is the complex structure on the tuples with a point in the unit disc
gives a path over every marked surface of a neck: on the tuples with one point on the torus it is
the product with the complex structure, scaled by a cut-off of that point.

## Main definitions

* `FurtherProofs.FloerNaturality.glueTuple`: an old tuple with a point added.
* `FurtherProofs.FloerNaturality.NeckPlace.plainPath`: the path.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.plainPath_apply`: it is a product.
* `FurtherProofs.FloerNaturality.NeckPlace.plainPath_apply_of_forall`: where it is the complex
  structure.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer SymmetricProductSpace FloerAnalysis.Scaling
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Glue

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l ρ ρ' : ℝ} (Y : MarkedSurface (ModelSurface c)) {d : ℕ}

/-- The points outside a circle. -/
theorem mem_neckOuter_source [CompactSpace X] (hc : IsShrunkCoordinate c c₀ l) (hρ : 4 * l ≤ ρ)
    (hρ4 : ρ < 4) {R : Type*} [TopologicalSpace R] (h : ModelSurface c ≃ₜ R) {x : X} :
    x ∈ (neckOuter c₀ h ρ).source ↔ ¬ (x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ ≤ ρ) := by
  rw [← hc.mem_outerPiece_source hρ hρ4, neckOuter, OpenPartialHomeomorph.trans_source]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- An old tuple with a point of the marked surface added. -/
def glueTuple (p : SymmetricProductSpace X d × Y.Carrier) :
    SymmetricProductSpace Y.Carrier (d + 1) :=
  appendPoint (SymmetricProductSpace.map (Y.map ∘ oldMap c) p.1, p.2)

/-- Its points. -/
theorem points_glueTuple (p : SymmetricProductSpace X d × Y.Carrier) :
    points (glueTuple Y p) = p.2 ::ₘ (points p.1).map (Y.map ∘ oldMap c) := by
  rw [glueTuple, points_appendPoint, points_map]

/-- Gluing on a marked surface is gluing on the model. -/
theorem map_gluePoint (x : SymmetricProductSpace X d) (z : ModelSurface c) :
    SymmetricProductSpace.map Y.map (gluePoint (oldMap c) (x, z)) = glueTuple Y (x, Y.map z) := by
  refine SymmetricProductSpace.ext ?_
  rw [points_map, points_gluePoint, points_glueTuple, Multiset.map_cons, Multiset.map_map]

/-- The splitting at every circle is this map. -/
theorem coe_splitChart_neckOuter (hρ : ρ' ≤ ρ) :
    ⇑(splitChart (d := d) (neckOuter c₀ Y.map.toHomeomorph ρ)
      (isOpen_neckInner Y.map.toHomeomorph ρ')
      (disjoint_neckOuter_neckInner Y.map.toHomeomorph hρ)) = glueTuple Y := by
  have h1 : ⇑(neckOuter c₀ Y.map.toHomeomorph ρ) = Y.map ∘ oldMap c := rfl
  exact funext fun q => by rw [splitChart_apply, h1, glueTuple]

variable [Nonempty X]

/-- The derivative, between the model spaces. -/
def glueDeriv (p : SymmetricProductSpace X d × Y.Carrier) :
    ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (glueTuple Y) p

/-- It is the derivative of the splittings. -/
theorem splitDeriv_neckOuter (hρ : ρ' ≤ ρ) (p : SymmetricProductSpace X d × Y.Carrier) :
    splitDeriv (neckOuter c₀ Y.map.toHomeomorph ρ) (isOpen_neckInner Y.map.toHomeomorph ρ')
      (disjoint_neckOuter_neckInner Y.map.toHomeomorph hρ) p = glueDeriv Y p :=
  congrArg (fun g : SymmetricProductSpace X d × Y.Carrier →
      SymmetricProductSpace Y.Carrier (d + 1) =>
        (show ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin (d + 1) → ℂ) from
          mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) g p))
    (coe_splitChart_neckOuter Y hρ)

end Glue

variable {D : PointedDiagram} {N : NeckPlace D} {c : BoundaryCoordinates D.Surface 1} {l ρ : ℝ}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {Y : MarkedSurface (ModelSurface c)}

/-- A point of the marked surface inside the circle `‖ζ‖ = ρ` and a tuple outside. -/
def NeckPlace.IsSplitTuple (N : NeckPlace D) (Y : MarkedSurface (ModelSurface c)) (ρ : ℝ)
    (p : SymmetricProductSpace D.Surface D.d × Y.Carrier) : Prop :=
  (∀ a ∈ points p.1, ¬ (a ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 a‖ ≤ ρ)) ∧
    p.2 ∈ neckInner N.coord Y.map.toHomeomorph ρ

/-- They are the domain of the splitting. -/
theorem NeckPlace.isSplitTuple_iff (hc : IsShrunkCoordinate c N.coord l) (hρ : 4 * l ≤ ρ)
    (hρ4 : ρ < 4) {p : SymmetricProductSpace D.Surface D.d × Y.Carrier} :
    N.IsSplitTuple Y ρ p ↔ p ∈ (splitChart (d := D.d) (neckOuter N.coord Y.map.toHomeomorph ρ)
      (isOpen_neckInner Y.map.toHomeomorph ρ)
      (disjoint_neckOuter_neckInner Y.map.toHomeomorph le_rfl)).source := by
  rw [mem_splitChart_source]
  exact and_congr_left fun _ => forall₂_congr fun a _ =>
    (mem_neckOuter_source hc hρ hρ4 Y.map.toHomeomorph).symm

/-- **The derivative of gluing commutes with `i`.** -/
theorem glueDeriv_smul_I (hc : IsShrunkCoordinate c N.coord l) (hY : IsNeckMarking c P Y)
    (hρ : 4 * l ≤ ρ) (hρ4 : ρ < 4) {p : SymmetricProductSpace D.Surface D.d × Y.Carrier}
    (hp : N.IsSplitTuple Y ρ p) (ξ : Fin D.d → ℂ) (τ : ℂ) :
    glueDeriv Y p (Complex.I • ξ, Complex.I * τ) = Complex.I • glueDeriv Y p (ξ, τ) := by
  obtain ⟨hf, hf'⟩ := hY.contMDiffOn_neckOuter N.coord ρ
  rw [← splitDeriv_neckOuter Y (le_refl ρ)]
  exact mfderiv_splitChart_smul_I _ _ _ hf hf' ((N.isSplitTuple_iff hc hρ hρ4).1 hp) ξ τ

/-- It is bijective. -/
theorem bijective_glueDeriv (hc : IsShrunkCoordinate c N.coord l) (hY : IsNeckMarking c P Y)
    (hρ : 4 * l ≤ ρ) (hρ4 : ρ < 4) {p : SymmetricProductSpace D.Surface D.d × Y.Carrier}
    (hp : N.IsSplitTuple Y ρ p) : Bijective (glueDeriv Y p) := by
  obtain ⟨hf, hf'⟩ := hY.contMDiffOn_neckOuter N.coord ρ
  rw [← splitDeriv_neckOuter Y (le_refl ρ)]
  have h := splitDeriv_inverse _ _ _ hf hf' ((N.isSplitTuple_iff hc hρ hρ4).1 hp)
  exact ⟨LeftInverse.injective h.1, RightInverse.surjective h.2⟩

/-- The product of the path `J` with the complex structure, scaled by `χ` of the point on the torus,
on the tuples with one point inside the circle `‖ζ‖ = 1 / 2` and the others outside; the complex
structure on the other tuples. -/
def NeckPlace.plainPath (N : NeckPlace D) (χ : AngleTorus → ℝ) (J : D.target.Path D.d)
    (Y : MarkedSurface (ModelSurface c)) :
    EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace Y.Carrier (D.d + 1)) :=
  splitPath (neckOuter N.coord Y.map.toHomeomorph (1 / 2))
    (isOpen_neckInner Y.map.toHomeomorph (1 / 2))
    (disjoint_neckOuter_neckInner Y.map.toHomeomorph le_rfl) (torusFunction c χ ∘ Y.map.symm) J

variable {χ : AngleTorus → ℝ} {J : D.target.Path D.d} {s : ℝ}

/-- **Plain paths are products.** -/
theorem NeckPlace.plainPath_apply (hc : IsShrunkCoordinate c N.coord l) (hY : IsNeckMarking c P Y)
    (hJ : ∀ x ∈ N.discTuples, ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v)
    (hl : 4 * l ≤ ρ) (hρ : ρ ≤ 1 / 2) {p : SymmetricProductSpace D.Surface D.d × Y.Carrier}
    (hp : N.IsSplitTuple Y ρ p) (ξ : Fin D.d → ℂ) (τ : ℂ) :
    N.plainPath χ J Y s (glueTuple Y p) (glueDeriv Y p (ξ, τ)) =
      glueDeriv Y p (scaleToI (torusFunction c χ (Y.map.symm p.2)) (modelMap (J s p.1)) ξ,
        Complex.I * τ) := by
  classical
  have hl0 := hc.pos
  obtain ⟨hf, hf'⟩ := hY.contMDiffOn_neckOuter N.coord (1 / 2)
  have he : p.2 ∈ neckInner N.coord Y.map.toHomeomorph (1 / 2) :=
    image_mono (innerSide_mono hρ) hp.2
  by_cases h : N.IsSplitTuple Y (1 / 2) p
  · have h1 := splitPath_apply _ _ (disjoint_neckOuter_neckInner Y.map.toHomeomorph le_rfl) hf hf'
      (χ := torusFunction c χ ∘ Y.map.symm) (J := J) s
      ((N.isSplitTuple_iff hc (by linarith) (by norm_num)).1 h) ξ τ
    rw [splitDeriv_neckOuter Y le_rfl] at h1
    exact h1
  obtain ⟨a, ha, hac, ha2⟩ : ∃ a ∈ points p.1, a ∈ (N.coord.coord 0).source ∧
      ‖N.coord.coord 0 a‖ ≤ 1 / 2 := by
    by_contra h'
    push Not at h'
    exact h ⟨fun a ha h2 => (h' a ha h2.1).not_ge h2.2, he⟩
  have hI : modelMap (J s p.1) = mulI (Fin D.d → ℂ) := ContinuousLinearMap.ext
    (hJ p.1 ⟨a, ha, hac, mem_ball_zero_iff.2 (by linarith)⟩)
  rw [hI, scaleToI_mulI]
  refine (splitPath_apply_of_eq _ _ _ hf hf' (fun hy => ?_) _).trans
    (glueDeriv_smul_I hc hY hl (by linarith) hp ξ τ).symm
  obtain ⟨h1, h2⟩ := (mem_splitChart_target_iff _ _ _).1 hy
  rw [points_glueTuple, Multiset.countP_cons_of_pos _ he, Nat.add_eq_right,
    Multiset.countP_eq_zero] at h2
  have ha' := Multiset.mem_map_of_mem (Y.map ∘ oldMap c) ha
  have hao : a ∈ (oldMap c).source := hc.mem_oldMap_source fun h' =>
    hp.1 a ha ⟨hac, by linarith [h'.2]⟩
  rcases h1 _ (points_glueTuple Y p ▸ Multiset.mem_cons_of_mem ha') with h3 | h3
  · have hb := (neckOuter N.coord Y.map.toHomeomorph (1 / 2)).map_target h3
    have hba := Y.map.injective ((neckOuter N.coord Y.map.toHomeomorph (1 / 2)).right_inv h3)
    rw [(oldMap c).injOn hb.1.1 hao hba,
      mem_neckOuter_source hc (by linarith) (by norm_num)] at hb
    exact absurd ⟨hac, ha2⟩ hb
  · exact absurd h3 (h2 _ ha')

/-- **Where plain paths are the complex structure.** -/
theorem NeckPlace.plainPath_apply_of_forall (hc : IsShrunkCoordinate c N.coord l)
    (hY : IsNeckMarking c P Y) (hl : 4 * l ≤ 1 / 2) {y : SymmetricProductSpace Y.Carrier (D.d + 1)}
    (h : ∀ x : SymmetricProductSpace D.Surface D.d, ∀ e ∈ (newMap c).source,
      N.IsSplitTuple Y (1 / 2) (x, Y.map (newMap c e)) → glueTuple Y (x, Y.map (newMap c e)) = y →
        χ e ≠ 0 → ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v) (u : Fin (D.d + 1) → ℂ) :
    N.plainPath χ J Y s y u = Complex.I • u := by
  obtain ⟨hf, hf'⟩ := hY.contMDiffOn_neckOuter N.coord (1 / 2)
  refine splitPath_apply_of_eq _ _ _ hf hf' (fun hy => ?_) u
  have hq := (splitChart _ (isOpen_neckInner Y.map.toHomeomorph (1 / 2))
    (disjoint_neckOuter_neckInner (c₀ := N.coord) Y.map.toHomeomorph le_rfl)).map_target hy
  have hqy := (splitChart _ (isOpen_neckInner Y.map.toHomeomorph (1 / 2))
    (disjoint_neckOuter_neckInner (c₀ := N.coord) Y.map.toHomeomorph le_rfl)).right_inv hy
  rw [← N.isSplitTuple_iff hc hl (by norm_num)] at hq
  rw [coe_splitChart_neckOuter Y le_rfl] at hqy
  generalize (splitChart _ (isOpen_neckInner Y.map.toHomeomorph (1 / 2))
    (disjoint_neckOuter_neckInner (c₀ := N.coord) Y.map.toHomeomorph le_rfl)).symm y = q at hq hqy ⊢
  obtain ⟨x, e'⟩ := q
  rw [comp_apply, torusFunction]
  split_ifs with hn
  · have he := (newMap c).map_target hn
    have hee : Y.map (newMap c ((newMap c).symm (Y.map.symm e'))) = e' := by
      rw [(newMap c).right_inv hn, Y.map.apply_symm_apply]
    by_cases h0 : χ ((newMap c).symm (Y.map.symm e')) = 0
    · rw [h0, scaleToI_zero]
    · rw [show modelMap (J s x) = mulI (Fin D.d → ℂ) from ContinuousLinearMap.ext
        (h x _ he (by rwa [hee]) (by rwa [hee]) h0), scaleToI_mulI]
  · exact scaleToI_zero _

end FurtherProofs.FloerNaturality

end
