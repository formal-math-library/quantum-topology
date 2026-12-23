/-
The two maps of a sweep are homotopic when their web parts are proportional.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.SurvivorTest

/-!
# Twin maps

The maps of a sweep and of the opposite sweep are, up to homotopy, the identity plus a web part,
and the two web parts are proportional up to homotopy.  Both carry the dot of one strand of the
pair to the place of the other.  Where a survivor gives the two places different pigments both
maps have no diagonal entry, so the proportion is one and the maps agree on homology.

## Main results

* `FurtherProofs.LasagnaBraid.isHomotopic_of_proportional`: the maps are homotopic.
* `FurtherProofs.LasagnaBraid.exists_isSurvivor_dotValue_ne`: two strands get two pigments.
* `FurtherProofs.LasagnaBraid.homologyMap_eq_of_proportional`: **they agree on homology**.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D : DrawnDiagram}

/-- **Proportional web parts.**  Two maps that are, up to homotopy, the identity plus a part each,
the parts proportional up to homotopy, are homotopic if both carry a dot to one of another
value at a survivor. -/
theorem isHomotopic_of_proportional (hD : D.IsUncoloured)
    {f g f' g' P Q zP : GradedChainMap N D D 0} {z : ℤ}
    (hf : FoamKom.IsHomotopic f f') (hg : FoamKom.IsHomotopic g g')
    (hf' : ∀ i, f'.toFun i = LinearMap.id + P.toFun i)
    (hg' : ∀ i, g'.toFun i = LinearMap.id + Q.toFun i)
    (hzP : ∀ i, zP.toFun i = z • P.toFun i) (hQ : FoamKom.IsHomotopic zP Q)
    {α α' ι : Type*} {m₁ m₂ : α → Fin D.numCrossings} {n₁ n₂ : α' → Fin D.numCrossings}
    {π π' : ι → D.Piece} (hcf : IsCarried f m₁ m₂ π π') (hcg : IsCarried g n₁ n₂ π π')
    {x : Coloured N D} (hx : IsSurvivor x) {p : ι}
    (hne : dotValue x (π p) ≠ dotValue x (π' p)) : FoamKom.IsHomotopic f g := by
  let e := FoamKom.identity N D
  let g'' : GradedChainMap N D D 0 :=
    { toFun := fun i => LinearMap.id + z • P.toFun i
      comm := fun i i' => by
        rw [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_id, LinearMap.id_comp,
          LinearMap.comp_smul, LinearMap.smul_comp, P.comm]
      shifts := fun i j y hy =>
        add_mem (e.shifts i j y hy) (zsmul_mem (P.shifts i j y hy) z) }
  have hgg : FoamKom.IsHomotopic g'' g' := by
    obtain ⟨-, h, h0, hs, he⟩ := hQ
    refine ⟨rfl, h, h0, hs, fun i => ?_⟩
    rw [← he, hg' i, hzP i, add_sub_add_left_eq_sub]
  refine isHomotopic_of_twins hD hD (e := e) (p := P) hf (hg.trans hgg.symm) hf' (fun _ => rfl)
    hx hx (componentEntries_eq_zero_of_isCarried hD hD hcf hx hx hne)
    (componentEntries_eq_zero_of_isCarried hD hD hcg hx hx hne) ?_
  rw [componentEntries_identity, Matrix.one_apply_eq]
  exact one_ne_zero

/-- **Two strands get two pigments.**  Plain segments of different strands have different dots
at some survivor. -/
theorem exists_isSurvivor_dotValue_ne (hD : D.IsUncoloured) (hN : 2 ≤ N) {e e' : Fin D.numEdges}
    (he : D.IsPlain e) (he' : D.IsPlain e')
    (hsep : ¬ Relation.EqvGen (fun a b => D.tail b = D.head a) e e') :
    ∃ x : Coloured N D, IsSurvivor x ∧ dotValue x (.inl e) ≠ dotValue x (.inl e') := by
  classical
  let col : Fin D.numEdges → Fin N := fun a =>
    if Relation.EqvGen (fun a b => D.tail b = D.head a) e a then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hcol : ∀ a b, D.tail b = D.head a → col b = col a := fun a b h => by
    have hab : Relation.EqvGen (fun a b => D.tail b = D.head a) a b := .rel a b h
    exact if_congr ⟨fun hb => hb.trans _ _ _ (hab.symm _ _), fun ha => ha.trans _ _ _ hab⟩ rfl rfl
  obtain ⟨x, hx, hplain, -⟩ := exists_isSurvivor hD col hcol
  refine ⟨x, hx, fun h => ?_⟩
  rw [dotValue, dotValue, hplain e he, hplain e' he', Finset.sum_singleton,
    Finset.sum_singleton] at h
  have h' := MvPolynomial.X_injective
    (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) h)
  simp [col, hsep, Relation.EqvGen.refl] at h'

/-- **Proportional web parts give one map on homology.** -/
theorem homologyMap_eq_of_proportional (k : Type) [CommRing k] (hD : D.IsUncoloured)
    {f g f' g' P Q zP : GradedChainMap N D D 0} {z : ℤ}
    (hf : FoamKom.IsHomotopic f f') (hg : FoamKom.IsHomotopic g g')
    (hf' : ∀ i, f'.toFun i = LinearMap.id + P.toFun i)
    (hg' : ∀ i, g'.toFun i = LinearMap.id + Q.toFun i)
    (hzP : ∀ i, zP.toFun i = z • P.toFun i) (hQ : FoamKom.IsHomotopic zP Q)
    {α α' ι : Type*} {m₁ m₂ : α → Fin D.numCrossings} {n₁ n₂ : α' → Fin D.numCrossings}
    {π π' : ι → D.Piece} (hcf : IsCarried f m₁ m₂ π π') (hcg : IsCarried g n₁ n₂ π π')
    {x : Coloured N D} (hx : IsSurvivor x) {p : ι}
    (hne : dotValue x (π p) ≠ dotValue x (π' p)) : f.homologyMap k = g.homologyMap k :=
  FoamKom.homologyMap_eq_of_isHomotopic
    (isHomotopic_of_proportional hD hf hg hf' hg' hzP hQ hcf hcg hx hne)

end FurtherProofs.LasagnaBraid
