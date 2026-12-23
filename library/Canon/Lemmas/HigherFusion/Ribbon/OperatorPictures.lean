import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.Bordism.Higher.BoxImage

/-!
# Which pictures come from operators of cells

The functor `HigherFusion.BoxCell.toPicture` sends an operator of cells to the inclusion of the
boxes with the constant frame.  Here its values are found among all pictures: they are the pictures
that keep every point and have no rotation and a constant frame, when the intervals of the source
lie in those of the target.  The operator is then unique: as the intervals of a cell do not meet and
the simplex of parameters is connected, each interval of the source stays in one of the target.

## Main results

* `HigherFusion.BoxCell.existsUnique_interval`: an interval of the source stays in exactly one
  interval of the target.
* `HigherFusion.BoxCell.existsUnique_toPicture_map_eq_iff`: the pictures of operators.
-/

open CategoryTheory HigherBord

namespace HigherFusion.BoxCell

variable {J K : Cell} {p : Fin (J.dim + 1) →o Fin (K.dim + 1)} {i : Fin 3}

/-- If over `p` the intervals of the cell `J` in the direction `i` lie in the union of those of the
cell `K`, then each of them lies in exactly one of those, the same at all parameters. -/
theorem existsUnique_interval
    (h : ∀ x, J.InSlab i x → K.InSlab i (x.1, ExtSimplex.map p x.2)) (j : Fin (J.len i + 1)) :
    ∃! k, ∀ s, (K.I i).a k (ExtSimplex.map p s) ≤ (J.I i).a j s ∧
      (J.I i).b j s ≤ (K.I i).b k (ExtSimplex.map p s) := by
  have := ExtSimplex.preconnectedSpace J.dim
  -- the points of the interval, parametrised by the unit interval
  let y : unitInterval × ExtSimplex J.dim → ℝ := fun q =>
    (J.I i).a j q.2 + q.1 * ((J.I i).b j q.2 - (J.I i).a j q.2)
  have hy : Continuous y := by
    have ha := ((J.I i).continuous_a j).comp (continuous_snd (X := unitInterval))
    have hb := ((J.I i).continuous_b j).comp (continuous_snd (X := unitInterval))
    exact ha.add ((continuous_subtype_val.comp continuous_fst).mul (hb.sub ha))
  have hp : Continuous fun q : unitInterval × ExtSimplex J.dim => ExtSimplex.map p q.2 :=
    (ExtSimplex.continuous_map p).comp continuous_snd
  have hk : ∀ q, ∃ k, (K.I i).a k (ExtSimplex.map p q.2) ≤ y q ∧
      y q ≤ (K.I i).b k (ExtSimplex.map p q.2) := fun q => by
    have hlt := (J.I i).lt j q.2
    have h0 := q.1.2.1
    have h1 := q.1.2.2
    exact h (fun _ => y q, q.2) ⟨j, by dsimp only [y]; nlinarith, by dsimp only [y]; nlinarith⟩
  choose k hk using hk
  have huniq : ∀ q k', (K.I i).a k' (ExtSimplex.map p q.2) ≤ y q →
      y q ≤ (K.I i).b k' (ExtSimplex.map p q.2) → k' = k q := fun q k' h1 h2 => by
    rcases lt_trichotomy k' (k q) with h' | h' | h'
    · exact absurd ((hk q).1.trans h2) (K.separated i h' _).not_ge
    · exact h'
    · exact absurd (h1.trans (hk q).2) (K.separated i h' _).not_ge
  have hfibre : ∀ k', IsClosed (k ⁻¹' {k'}) := fun k' => by
    have : k ⁻¹' {k'} = {q | (K.I i).a k' (ExtSimplex.map p q.2) ≤ y q} ∩
        {q | y q ≤ (K.I i).b k' (ExtSimplex.map p q.2)} := by
      ext q
      exact ⟨fun e => by rw [← show k q = k' from e]; exact hk q,
        fun e => (huniq q k' e.1 e.2).symm⟩
    rw [this]
    exact (isClosed_le (((K.I i).continuous_a k').comp hp) hy).inter
      (isClosed_le hy (((K.I i).continuous_b k').comp hp))
  have hcont : Continuous k := continuous_iff_isClosed.2 fun T _ => by
    rw [← Set.biUnion_preimage_singleton]
    exact T.toFinite.isClosed_biUnion fun k' _ => hfibre k'
  let q₀ : unitInterval × ExtSimplex J.dim := (0, ExtSimplex.vertex 0)
  have hconst : ∀ q, k q = k q₀ := fun q => PreconnectedSpace.constant inferInstance hcont
  refine ⟨k q₀, fun s => ⟨?_, ?_⟩, fun k' h' => ?_⟩
  · have := (hk (0, s)).1
    rw [hconst] at this
    exact this.trans_eq (by simp [y])
  · have := (hk (1, s)).2
    rw [hconst] at this
    exact (by simp [y] : (J.I i).b j s = y (1, s)).trans_le this
  · have h1 := h' q₀.2
    have hlt := (J.I i).lt j q₀.2
    exact huniq q₀ k' (h1.1.trans_eq (by simp [y, q₀]))
      ((by simp [y, q₀] : y q₀ = (J.I i).a j q₀.2).trans_le (hlt.le.trans h1.2))

/-- If over `p` the intervals of `J` lie in those of `K`, then exactly one operator from `J` to `K`
acts on the parameters as `p`. -/
theorem existsUnique_operator
    (h : ∀ i x, J.InSlab i x → K.InSlab i (x.1, ExtSimplex.map p x.2)) :
    ∃! e : CellOperator J K, e.1.1 = p := by
  choose k hk hk' using fun i j => existsUnique_interval (h i) j
  have hmono : ∀ i, Monotone (k i) := fun i j j' hj => by
    by_contra hlt
    have h1 := K.separated i (not_le.1 hlt) (ExtSimplex.map p (ExtSimplex.vertex 0))
    have h2 := (hk i j (ExtSimplex.vertex 0)).1
    have h3 := (hk i j' (ExtSimplex.vertex 0)).2
    have h4 := (J.I i).a_mono j j' hj (ExtSimplex.vertex 0)
    have h5 := (J.I i).lt j' (ExtSimplex.vertex 0)
    linarith
  refine ⟨⟨(p, fun i => ⟨k i, hmono i⟩), hk⟩, rfl, ?_⟩
  rintro ⟨⟨q, f⟩, hf⟩ rfl
  exact Subtype.ext (Prod.ext rfl (funext fun i => OrderHom.ext _ _ (funext fun j =>
    hk' i j _ (hf i j))))

/-- **The pictures of operators** (`HigherFusion.BoxCell.toPicture`): a picture comes from an
operator of cells, and then from exactly one, just when over its parameters the intervals of the
source lie in those of the target, its strands are those of the target that meet the box of the
source, and it keeps every point, with the rotation `1` and the constant frame. -/
theorem existsUnique_toPicture_map_eq_iff {J K : BoxCell}
    (P : toPicture.obj J ⟶ toPicture.obj K) :
    (∃! e : J ⟶ K, toPicture.map e = P) ↔
      (∀ i x, J.cell.InSlab i x →
        K.cell.InSlab i (x.1, ExtSimplex.map (Picture.tube P).param x.2)) ∧
      (Picture.tube P).U = {x | x ∈ boxFamily J.cell.I ∧
        (x.1, ExtSimplex.map (Picture.tube P).param x.2) ∈ K.cell.tubeSpace} ∧
      Picture.rot P = 1 ∧
      ∀ x ∈ (Picture.tube P).U, (Picture.tube P).ψ x = x.1 ∧ ∀ t, Picture.frame P x t = 1 := by
  constructor
  · rintro ⟨e, rfl, -⟩
    exact ⟨fun i x hx => CellOperator.map_inSlab e i x hx, rfl, rfl, fun x hx =>
      ⟨Set.indicator_of_mem hx _, fun t => congrFun (Set.indicator_of_mem hx _) t⟩⟩
  · rintro ⟨hslab, hU, hrot, hψ⟩
    have key : ∀ e : J ⟶ K, toPicture.map e = P ↔ e.1.1 = (Picture.tube P).param := fun e => by
      refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
      have hU' : (CellOperator.tube e).U = (Picture.tube P).U := by
        rw [hU, ← h]
        rfl
      have hmem : ∀ x, x ∈ (CellOperator.tube e).U ↔ x ∈ (Picture.tube P).U := Set.ext_iff.1 hU'
      refine Picture.ext (TubeMap.ext h hU' (funext fun x => ?_)) hrot.symm
        (funext fun x => funext fun t => ?_)
      · by_cases hx : x ∈ (Picture.tube P).U
        · exact (Set.indicator_of_mem ((hmem x).2 hx) _).trans (hψ x hx).1.symm
        · exact (Set.indicator_of_notMem (mt (hmem x).1 hx) _).trans (TubeMap.eq_zero _ x hx).symm
      · by_cases hx : x ∈ (Picture.tube P).U
        · exact (congrFun (Set.indicator_of_mem ((hmem x).2 hx) _) t).trans ((hψ x hx).2 t).symm
        · exact (congrFun (Set.indicator_of_notMem (mt (hmem x).1 hx) _) t).trans
            (Picture.frame_eq_zero P x hx t).symm
    simp only [key]
    exact existsUnique_operator hslab

end HigherFusion.BoxCell
