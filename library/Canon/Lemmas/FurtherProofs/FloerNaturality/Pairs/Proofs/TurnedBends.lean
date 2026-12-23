/-
Bend morphisms for other circles on the torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.SameCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusMotions

/-!
# Bend morphisms for other circles on the torus

Bend morphisms are defined by short necks with the coordinate circles on the torus.  An isotopy of
the torus with the disc at the puncture at rest carries these to other circles.  For short necks
with the other circles a bend morphism is the map `x ↦ x × {c'}` too, where `c'` is their crossing.

## Main results

* `FurtherProofs.FloerNaturality.symmetricHomeomorph_gluePoint`: the images of the generators.
* `FurtherProofs.FloerNaturality.IsBendOver.turned`: the morphism for the other circles.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The tuple with one more point on the torus is carried to the one with its image. -/
theorem symmetricHomeomorph_gluePoint {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
    (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y) {d : ℕ} {q : Fin d → X}
    (hq : ∀ i, q i ∉ (c.coord 0).source) {p : AngleTorus}
    (hp : p ∉ (torusCoordinates.coord 0).source) :
    symmetricHomeomorph (extendTorusDiffeomorph hσ hc)
        (gluePoint (oldMap c) (SymmetricProductSpace.mk q, newMap c p)) =
      gluePoint (oldMap c) (SymmetricProductSpace.mk q, newMap c (σ p)) := by
  rw [gluePoint_mk, gluePoint_mk]
  refine (SymFamily.symmetricMap_mk _ _).trans (congrArg SymmetricProductSpace.mk
    (funext fun i => i.cases ?_ fun j => ?_))
  · exact extendTorusDiffeomorph_newMap hσ hc (by
      rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates hp)
  · exact extendTorusDiffeomorph_oldMap hσ hc (by
      rw [oldMap_source]; exact notMem_small_disc c (hq j))

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)}

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)}
  (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀') {u : CircleVertex m f S Q a₀ b₀}
  (hu : u.IsGood N) {Z : MarkedSurface E.Surface}
  {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Z.Carrier E.d)}
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {g : u.complex ⟶ v.complex}

/-- **Bend morphisms for other circles on the torus**: a bend morphism is the map `x ↦ x × {σ c}`
for the short necks with the images of the coordinate circles under the end `σ` of an isotopy. -/
theorem IsBendOver.turned (hg : IsBendOver hB hQ' hR' hu Z J v g)
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)
    (hS' : DependsOnCircles S') (H : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
      X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    {α β : Circle → AngleTorus} (hα : range α = σ '' range torusLower)
    (hβ : range β = σ '' range torusUpper)
    {ha : IsDiagramFamily (N.model hc) (N.addCircle hc u.lower α)}
    {hb : IsDiagramFamily (N.model hc) (N.addCircle hc u.upper β)}
    {hx : CurveFamily.Crosses (N.addCircle hc u.lower α) (N.addCircle hc u.upper β)} {ra rb hs}
    (e : {x : (withCircles u.isLower u.isUpper u.crosses).Generator | x.1 ∈ S u.lower u.upper} ≃
      {x : (withCircles ha hb hx).Generator |
        x.1 ∈ S' (N.addCircle hc u.lower α) (N.addCircle hc u.upper β)})
    (he : ∀ x, (e x).1.1 = gluePoint (oldMap c) (x.1.1, newMap c (σ (AngleTorus.mk 1 1)))) :
    ∀ U ∈ 𝓝 (AngleTorus.mk 1 1), ∀ (K : ℝ≥0), ∀ l ∈ Ioc (0 : ℝ) 1, ∀ P, IsTorusStructure P →
      ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ (X : MarkedSurface (N.model hc).Surface) R,
        IsNeckOver (Z := Z) hu.place hc u.path.1 J U K l P b ((N.torusMotion hc hσ).marked X) R →
          ∀ A : AnalyticData (withCircles ha hb hx),
            (markedData (D := withCircles ha hb hx) X A).IsPath R →
            ∃ O ∈ 𝓝 R, ∀ q : LowPath A 3 {x : (withCircles ha hb hx).Generator |
                x.1 ∈ S' (N.addCircle hc u.lower α) (N.addCircle hc u.upper β)} X, q.1 ∈ O →
              ∃ h, g = VariableComplex.homMk (C := u.complex)
                (C' := circleComplex (E := N.model hc) m f (⟨A, q⟩ : CirclePath S' ha hb hx X))
                (relabel (ZMod 2) f.levels e) h ≫
                  (vertexIso hQ' hR' ⟨_, _, ha, hb, hx, ra, rb, hs, X, ⟨A, q⟩⟩ v).hom := by
  intro U hU K l hl P hP
  obtain ⟨δ, hδ, h⟩ := hg U hU K l hl P hP
  refine ⟨δ, hδ, fun b hb' X R hR A hA => ?_⟩
  let T := N.torusMotion hc hσ
  have hl : (range fun i => range (T.map ∘ N.addCircle hc u.lower torusLower i)) =
      range (range ∘ N.addCircle hc u.lower α) := by
    refine congrArg range (funext fun i => ?_)
    exact (congrArg range (congrFun (N.family_addCircle hc hσ hu.lower fun t =>
      (mk_notMem_torusCoord_source t).1) i)).trans
        (N.range_addCircle hc u.lower ((range_comp _ _).trans hα.symm) i)
  have hu' : (range fun i => range (T.map ∘ N.addCircle hc u.upper torusUpper i)) =
      range (range ∘ N.addCircle hc u.upper β) := by
    refine congrArg range (funext fun i => ?_)
    exact (congrArg range (congrFun (N.family_addCircle hc hσ hu.upper fun t =>
      (mk_notMem_torusCoord_source t).2) i)).trans
        (N.range_addCircle hc u.upper ((range_comp _ _).trans hβ.symm) i)
  have key (x) : (((hu.equiv hB).symm.trans e) x).1.1 = symmetricHomeomorph T.map x.1.1 := by
    obtain ⟨x, rfl⟩ := (hu.equiv hB).surjective x
    obtain ⟨q, hq, hqx⟩ := x.1.2.1
    have h1 := symmetricHomeomorph_gluePoint hc.target hσ.eq_self (q := q) (fun i h => by
      obtain ⟨t, ht⟩ : ∃ t, u.lower i t = q i := hq i
      exact hu.lower i t ((hc.mem_source _).1 (ht.symm ▸ h)).1) (mk_notMem_torusCoord_source 1).1
    rw [hqx] at h1
    refine Eq.trans ?_ h1.symm
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, he]
  obtain ⟨A', hA', -⟩ := exists_data_through (P := hu.place.model hc) (Q := withCircles ha hb hx)
    T.isOrientationPreservingOn rfl hl hu' (fun k => ⟨k, (congrFun T.comp_w k).symm⟩) A
  obtain ⟨O, hO, h'⟩ := h b hb' _ R hR A' (hA' X R hA)
  refine ⟨O, hO, fun q hq => ?_⟩
  let q' : LowPath A' 3 (hu.gens S') (T.marked X) :=
    ⟨q.1, hA' X q.1 q.2.1, isLowRegular_through (P := hu.place.model hc) (Q := withCircles ha hb hx)
      T.isOrientationPreservingOn rfl hl hu' (fun x hx =>
        ⟨_, (((hu.equiv hB).symm.trans e) ⟨x, hx⟩).2, by
          obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
          exact ⟨p, .refl _, hp, ((key ⟨x, hx⟩).trans (hp ▸ SymFamily.symmetricMap_mk _ p)).symm⟩⟩)
      q.2.2⟩
  obtain ⟨k, rfl⟩ := h' q' hq
  let w : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' :=
    ⟨_, _, ha, hb, hx, ra, rb, hs, X, ⟨A, q⟩⟩
  let t := hu.bend hB ⟨A', q'⟩
  obtain ⟨k', hk'⟩ := vertexIso_eq_homMk_of_isTrivial (E := N.model hc) hQ' hR' hS' (v := t)
    (w := w) H (N.isTrivial_torusMotion hc hσ) (q := ⟨A', q'⟩) rfl hl hu' key
  have e₁ : relabel (ZMod 2) f.levels ((hu.equiv hB).symm.trans e) ∘ₗ
      relabel (ZMod 2) f.levels (hu.equiv hB) = relabel (ZMod 2) f.levels e := by
    rw [← relabel_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  have e₂ : (vertexIso hQ' hR' t v).hom = VariableComplex.homMk (C := t.complex) (C' := w.complex)
      (relabel (ZMod 2) f.levels ((hu.equiv hB).symm.trans e)) k' ≫ (vertexIso hQ' hR' w v).hom :=
    (vertexIso_comp hQ' hR' t w v).symm.trans (congrArg (· ≫ (vertexIso hQ' hR' w v).hom) hk')
  rw [← e₁]
  exact ⟨k'.comp k, (congrArg (VariableComplex.homMk (C := u.complex) (C' := t.complex) _ k ≫ ·)
    e₂).trans (Category.assoc _ _ _).symm⟩

end FurtherProofs.FloerNaturality
