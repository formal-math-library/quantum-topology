import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Pointed
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Cutting a simplex of pointed maps

The maps of `Δ[m + l] × Q` that are the base point over the vertices are, up to homotopy, the
pairs of such maps of the first `m` steps and of the last `l` steps: the simplex retracts onto
its two faces that meet at the vertex `m`, by maps that fix the vertices.

## Main definitions

* `HigherFusion.MapsExample.cutEquiv`: the homotopy equivalence.

## Main results

* `HigherFusion.MapsExample.isEquivalence_cut`: the equivalence of fundamental groupoids.
-/

open CategoryTheory Set Topology
open scoped unitInterval FundamentalGroupoid ContinuousMap

noncomputable section

namespace HigherFusion.MapsExample

/-- The simplex of dimension `a`. -/
abbrev Simplex (a : ℕ) : Type := stdSimplex ℝ (Fin (a + 1))

/-- The vertices of a simplex. -/
abbrev vertices (a : ℕ) : Set (Simplex a) := range stdSimplex.vertex

/-- The part over the vertices, or over a given part of the second factor. -/
abbrev overVertices {Q : Type} (a : ℕ) (t : Set Q) : Set (Simplex a × Q) :=
  {p | p.1 ∈ vertices a ∨ p.2 ∈ t}

/-- The point at the parameter `c` of the line from `p` to `q`. -/
def between {a : ℕ} (c : I) (p q : Simplex a) : Simplex a :=
  ⟨(1 - (c : ℝ)) • (p : Fin (a + 1) → ℝ) + (c : ℝ) • (q : Fin (a + 1) → ℝ),
    convex_stdSimplex ℝ _ p.2 q.2 (sub_nonneg.2 c.2.2) c.2.1 (sub_add_cancel 1 _)⟩

/-- The line from a point to itself. -/
theorem between_self {a : ℕ} (c : I) (p : Simplex a) : between c p p = p :=
  stdSimplex.ext (funext fun i => by
    change (1 - (c : ℝ)) * p i + (c : ℝ) * p i = p i
    ring)

/-- The line starts at its first point. -/
theorem between_zero {a : ℕ} (p q : Simplex a) : between 0 p q = p :=
  stdSimplex.ext (funext fun i => by
    change (1 - (0 : ℝ)) * p i + (0 : ℝ) * q i = p i
    ring)

/-- The line ends at its second point. -/
theorem between_one {a : ℕ} (p q : Simplex a) : between 1 p q = q :=
  stdSimplex.ext (funext fun i => by
    change (1 - (1 : ℝ)) * p i + (1 : ℝ) * q i = q i
    ring)

/-- The line is continuous in all data. -/
theorem continuous_between {a : ℕ} {Z : Type} [TopologicalSpace Z] {c : Z → I}
    {p q : Z → Simplex a} (hc : Continuous c) (hp : Continuous p) (hq : Continuous q) :
    Continuous fun z => between (c z) (p z) (q z) :=
  (((continuous_const.sub (continuous_subtype_val.comp' hc)).smul
    (continuous_subtype_val.comp' hp)).add
    ((continuous_subtype_val.comp' hc).smul (continuous_subtype_val.comp' hq))).subtype_mk _

/-- The straight line between two maps of a simplex. -/
def lineHomotopy {a : ℕ} {P : Type} [TopologicalSpace P] (φ ψ : C(P, Simplex a)) :
    φ.Homotopy ψ where
  toFun x := between x.1 (φ x.2) (ψ x.2)
  continuous_toFun := continuous_between continuous_fst (φ.continuous.comp' continuous_snd)
    (ψ.continuous.comp' continuous_snd)
  map_zero_left _ := between_zero _ _
  map_one_left _ := between_one _ _

variable (m l : ℕ)

/-- The indices up to `m`, the later ones sent to `m`. -/
def lowIndex (i : Fin (m + l + 1)) : Fin (m + 1) := ⟨min (i : ℕ) m, by omega⟩

/-- The indices from `m` on, the earlier ones sent to `m`. -/
def highIndex (i : Fin (m + l + 1)) : Fin (l + 1) := ⟨(i : ℕ) - m, by omega⟩

/-- The first face. -/
def lowFace (i : Fin (m + 1)) : Fin (m + l + 1) := ⟨i, by omega⟩

/-- The last face. -/
def highFace (i : Fin (l + 1)) : Fin (m + l + 1) := ⟨m + i, by omega⟩

/-- The weight of a point before the vertex `m`. -/
def lowWeight (t : Simplex (m + l)) : ℝ :=
  1 - stdSimplex.map (lowIndex m l) t (Fin.last m)

/-- The weight of a point after the vertex `m`. -/
def highWeight (t : Simplex (m + l)) : ℝ :=
  1 - stdSimplex.map (highIndex m l) t 0

/-- The weights are continuous. -/
theorem continuous_weights :
    Continuous (lowWeight m l) ∧ Continuous (highWeight m l) :=
  ⟨continuous_const.sub ((continuous_apply _).comp' (continuous_subtype_val.comp'
    (stdSimplex.continuous_map _))), continuous_const.sub ((continuous_apply _).comp'
    (continuous_subtype_val.comp' (stdSimplex.continuous_map _)))⟩

/-- The excess of one weight over the other, kept in the interval. -/
def excess (a b : ℝ) : I := projIcc 0 1 zero_le_one (a - b)

/-- The retraction to the first face. -/
def toLow : C(Simplex (m + l), Simplex m) :=
  ⟨fun t => between (excess (lowWeight m l t) (highWeight m l t))
      (stdSimplex.vertex (Fin.last m)) (stdSimplex.map (lowIndex m l) t),
    continuous_between (continuous_projIcc.comp'
      ((continuous_weights m l).1.sub (continuous_weights m l).2)) continuous_const
      (stdSimplex.continuous_map _)⟩

/-- The retraction to the last face. -/
def toHigh : C(Simplex (m + l), Simplex l) :=
  ⟨fun t => between (excess (highWeight m l t) (lowWeight m l t))
      (stdSimplex.vertex 0) (stdSimplex.map (highIndex m l) t),
    continuous_between (continuous_projIcc.comp'
      ((continuous_weights m l).2.sub (continuous_weights m l).1)) continuous_const
      (stdSimplex.continuous_map _)⟩

variable {m l}

/-- Where the weights agree the retractions are the middle vertices. -/
theorem retract_of_eq {t : Simplex (m + l)} (h : highWeight m l t = lowWeight m l t) :
    toLow m l t = stdSimplex.vertex (Fin.last m) ∧ toHigh m l t = stdSimplex.vertex 0 := by
  simp [toLow, toHigh, excess, h, between_zero]

/-- The weights of a vertex. -/
theorem weights_vertex (i : Fin (m + l + 1)) :
    lowWeight m l (stdSimplex.vertex i) = (if (i : ℕ) < m then 1 else 0) ∧
      highWeight m l (stdSimplex.vertex i) = if m < (i : ℕ) then 1 else 0 := by
  simp only [lowWeight, highWeight, stdSimplex.map_vertex, stdSimplex.vertex_coe, Pi.single_apply]
  constructor
  · by_cases h : (i : ℕ) < m
    · simp [h, lowIndex, Fin.ext_iff, min_eq_left h.le, h.ne']
    · simp [h, lowIndex, Fin.ext_iff, min_eq_right (not_lt.1 h)]
  · by_cases h : m < (i : ℕ)
    · simp [h, highIndex, Fin.ext_iff]
      omega
    · simp [h, highIndex, Nat.sub_eq_zero_of_le (not_lt.1 h)]

/-- The retractions at a vertex. -/
theorem retract_vertex (i : Fin (m + l + 1)) :
    toLow m l (stdSimplex.vertex i) = stdSimplex.vertex (lowIndex m l i) ∧
      toHigh m l (stdSimplex.vertex i) = stdSimplex.vertex (highIndex m l i) := by
  obtain ⟨h₁, h₂⟩ := weights_vertex (m := m) (l := l) i
  constructor
  · by_cases h : (i : ℕ) < m
    · have e : excess (lowWeight m l (stdSimplex.vertex i))
          (highWeight m l (stdSimplex.vertex i)) = 1 := by
        simp [excess, h₁, h₂, h, h.not_gt]
      simp [toLow, e, between_one]
    · have e : lowIndex m l i = Fin.last m := Fin.ext (min_eq_right (not_lt.1 h))
      simp [toLow, e, between_self]
  · by_cases h : m < (i : ℕ)
    · have e : excess (highWeight m l (stdSimplex.vertex i))
          (lowWeight m l (stdSimplex.vertex i)) = 1 := by
        simp [excess, h₁, h₂, h, h.not_gt]
      simp [toHigh, e, between_one]
    · have e : highIndex m l i = 0 := Fin.ext (Nat.sub_eq_zero_of_le (not_lt.1 h))
      simp [toHigh, e, between_self]

variable (m l)

/-- The retraction of the simplex to the union of the two faces. -/
def retraction : C(Simplex (m + l), Simplex (m + l)) :=
  ⟨fun t => if highWeight m l t ≤ lowWeight m l t then stdSimplex.map (lowFace m l) (toLow m l t)
      else stdSimplex.map (highFace m l) (toHigh m l t),
    Continuous.if_le ((stdSimplex.continuous_map _).comp' (toLow m l).continuous)
      ((stdSimplex.continuous_map _).comp' (toHigh m l).continuous)
      (continuous_weights m l).2 (continuous_weights m l).1 fun t h => by
        rw [(retract_of_eq h).1, (retract_of_eq h).2, stdSimplex.map_vertex, stdSimplex.map_vertex]
        exact congrArg stdSimplex.vertex (Fin.ext (by simp [lowFace, highFace]))⟩

/-- The retraction fixes the vertices. -/
theorem retraction_vertex (i : Fin (m + l + 1)) :
    retraction m l (stdSimplex.vertex i) = stdSimplex.vertex i := by
  obtain ⟨h₁, h₂⟩ := weights_vertex (m := m) (l := l) i
  change (if _ then _ else _) = _
  rw [(retract_vertex i).1, (retract_vertex i).2, h₁, h₂, stdSimplex.map_vertex,
    stdSimplex.map_vertex]
  by_cases h : (i : ℕ) ≤ m
  · rw [if_pos]
    · exact congrArg stdSimplex.vertex (Fin.ext (min_eq_left h))
    · simp [h.not_gt]
      split_ifs <;> norm_num
  · rw [not_le] at h
    rw [if_neg]
    · exact congrArg stdSimplex.vertex (Fin.ext (by
        change m + ((i : ℕ) - m) = i
        omega))
    · simp [h, h.not_gt]

variable {X : Type} [TopologicalSpace X] {o : X} {Q : Type} [TopologicalSpace Q]
  [LocallyCompactSpace Q] (t : Set Q)

/-- A map of the simplices that keeps the vertices, as a map of the products. -/
def onFirst {a b : ℕ} (φ : C(Simplex a, Simplex b)) : C(Simplex a × Q, Simplex b × Q) :=
  φ.prodMap (ContinuousMap.id Q)

omit [LocallyCompactSpace Q] in
/-- Such a map keeps the parts. -/
theorem mapsTo_onFirst {a b : ℕ} {φ : C(Simplex a, Simplex b)}
    (hφ : MapsTo φ (vertices a) (vertices b)) :
    MapsTo (onFirst φ) (overVertices a t) (overVertices b t) :=
  fun _ hp => hp.imp (fun h => hφ h) id

/-- Operators keep the vertices. -/
theorem mapsTo_vertices {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    MapsTo (stdSimplex.map (S := ℝ) f) (vertices a) (vertices b) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨f i, (stdSimplex.map_vertex f i).symm⟩

/-- An operator of simplices on pointed maps. -/
def operate {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    C(PointedMaps o (overVertices b t), PointedMaps o (overVertices a t)) :=
  PointedMaps.pre (onFirst ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩)
    (mapsTo_onFirst t (mapsTo_vertices f))

open scoped Classical in
/-- Gluing maps of the two faces. -/
def glue : C(PointedMaps o (overVertices m t) × PointedMaps o (overVertices l t),
    PointedMaps o (overVertices (m + l) t)) :=
  PointedMaps.ofValues
    ⟨fun p => if highWeight m l p.2.1 ≤ lowWeight m l p.2.1
        then p.1.1.eval (toLow m l p.2.1, p.2.2) else p.1.2.eval (toHigh m l p.2.1, p.2.2),
      Continuous.if_le
        (PointedMaps.continuous_eval.comp' (((continuous_fst.comp continuous_fst).prodMk
          (((toLow m l).continuous.comp' (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)))))
        (PointedMaps.continuous_eval.comp' (((continuous_snd.comp continuous_fst).prodMk
          (((toHigh m l).continuous.comp' (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)))))
        ((continuous_weights m l).2.comp' (continuous_fst.comp continuous_snd))
        ((continuous_weights m l).1.comp' (continuous_fst.comp continuous_snd))
        fun p h => (p.1.1.eval_of_mem (Or.inl ⟨_, (retract_of_eq h).1.symm⟩)).trans
          (p.1.2.eval_of_mem (Or.inl ⟨_, (retract_of_eq h).2.symm⟩)).symm⟩
    fun z x hx => by
      change (if _ then _ else _) = o
      rcases hx with ⟨i, hi⟩ | hx
      · split_ifs
        · exact z.1.eval_of_mem (Or.inl ⟨_, (hi ▸ (retract_vertex i).1).symm⟩)
        · exact z.2.eval_of_mem (Or.inl ⟨_, (hi ▸ (retract_vertex i).2).symm⟩)
      · split_ifs
        · exact z.1.eval_of_mem (Or.inr hx)
        · exact z.2.eval_of_mem (Or.inr hx)

/-- Cutting a map to its two faces. -/
def cut : C(PointedMaps o (overVertices (m + l) t),
    PointedMaps o (overVertices m t) × PointedMaps o (overVertices l t)) :=
  (operate t (lowFace m l)).prodMk (operate t (highFace m l))

/-- Gluing the cut pieces is precomposing with the retraction. -/
theorem glue_comp_cut :
    (glue (o := o) m l t).comp (cut m l t) = PointedMaps.pre (onFirst (retraction m l))
      (mapsTo_onFirst t fun _ h => by
        obtain ⟨i, rfl⟩ := h
        exact ⟨i, (retraction_vertex m l i).symm⟩) := by
  refine ContinuousMap.ext fun g => PointedMaps.ext fun p => ?_
  change (if _ then _ else _) = g.eval (onFirst (retraction m l) p)
  change _ = g.eval ((if _ then _ else _), p.2)
  split_ifs <;> rfl

variable {m l}

/-- The weights on the first face. -/
theorem weights_lowFace (s : Simplex m) :
    lowWeight m l (stdSimplex.map (lowFace m l) s) = 1 - s (Fin.last m) ∧
      highWeight m l (stdSimplex.map (lowFace m l) s) = 0 := by
  have h₁ : lowIndex m l ∘ lowFace m l = id := funext fun i => Fin.ext (min_eq_left (Fin.is_le i))
  have h₂ : highIndex m l ∘ lowFace m l = fun _ => 0 :=
    funext fun i => Fin.ext (Nat.sub_eq_zero_of_le (Fin.is_le i))
  constructor
  · rw [lowWeight, stdSimplex.map_comp_apply, h₁, stdSimplex.map_id_apply]
  · rw [highWeight, stdSimplex.map_comp_apply, h₂, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply]
    simp

/-- The weights on the last face. -/
theorem weights_highFace (s : Simplex l) :
    lowWeight m l (stdSimplex.map (highFace m l) s) = 0 ∧
      highWeight m l (stdSimplex.map (highFace m l) s) = 1 - s 0 := by
  have h₁ : lowIndex m l ∘ highFace m l = fun _ => Fin.last m :=
    funext fun i => Fin.ext (min_eq_right (Nat.le_add_right m i))
  have h₂ : highIndex m l ∘ highFace m l = id :=
    funext fun i => Fin.ext (Nat.add_sub_cancel_left m i)
  constructor
  · rw [lowWeight, stdSimplex.map_comp_apply, h₁, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply]
    simp
  · rw [highWeight, stdSimplex.map_comp_apply, h₂, stdSimplex.map_id_apply]

/-- The values of glued maps on the first face. -/
theorem eval_glue_low (g : PointedMaps o (overVertices m t))
    (h : PointedMaps o (overVertices l t)) (s : Simplex m) (q : Q) :
    (glue m l t (g, h)).eval (stdSimplex.map (lowFace m l) s, q) =
      g.eval (toLow m l (stdSimplex.map (lowFace m l) s), q) :=
  if_pos ((weights_lowFace s).2.le.trans
    ((weights_lowFace (l := l) s).1 ▸ sub_nonneg.2 (stdSimplex.le_one s _)))

/-- The values of glued maps on the last face. -/
theorem eval_glue_high (g : PointedMaps o (overVertices m t))
    (h : PointedMaps o (overVertices l t)) (s : Simplex l) (q : Q) :
    (glue m l t (g, h)).eval (stdSimplex.map (highFace m l) s, q) =
      h.eval (toHigh m l (stdSimplex.map (highFace m l) s), q) := by
  refine ite_eq_right_iff.2 fun hle => ?_
  obtain ⟨h₁, h₂⟩ := weights_highFace (m := m) s
  obtain ⟨e₁, e₂⟩ := retract_of_eq (le_antisymm hle
    (h₁.le.trans (h₂ ▸ sub_nonneg.2 (stdSimplex.le_one s _))))
  exact (g.eval_of_mem (Or.inl ⟨_, e₁.symm⟩)).trans (h.eval_of_mem (Or.inl ⟨_, e₂.symm⟩)).symm

variable (m l)

/-- A self map of a simplex that fixes the vertices is homotopic to the identity on pointed
maps. -/
theorem homotopic_pre_self {a : ℕ} (φ : C(Simplex a, Simplex a))
    (hφ : ∀ i, φ (stdSimplex.vertex i) = stdSimplex.vertex i)
    (h : MapsTo (onFirst (Q := Q) φ) (overVertices a t) (overVertices a t)) :
    (PointedMaps.pre (o := o) (onFirst φ) h).Homotopic (ContinuousMap.id _) := by
  let H : (onFirst (Q := Q) φ).Homotopy (ContinuousMap.id (Simplex a × Q)) :=
    (ContinuousMap.Homotopy.prodMap (lineHomotopy φ (ContinuousMap.id _))
      (ContinuousMap.Homotopy.refl (ContinuousMap.id Q))).cast rfl rfl
  refine ⟨(PointedMaps.homotopyPre (hψ := mapsTo_id _) H fun r x hx => ?_).cast rfl rfl⟩
  refine hx.imp ?_ id
  rintro ⟨i, hi⟩
  refine ⟨i, ?_⟩
  change _ = between r (φ x.1) x.1
  rw [← hi, hφ, between_self]

/-- **Cutting is a homotopy equivalence.** -/
def cutEquiv : PointedMaps o (overVertices (m + l) t) ≃ₕ
    PointedMaps o (overVertices m t) × PointedMaps o (overVertices l t) where
  toFun := cut m l t
  invFun := glue m l t
  left_inv := glue_comp_cut (o := o) m l t ▸ homotopic_pre_self t (retraction m l)
    (retraction_vertex m l) _
  right_inv := by
    let p : C(Simplex m, Simplex m) :=
      (toLow m l).comp ⟨stdSimplex.map (lowFace m l), stdSimplex.continuous_map _⟩
    let q : C(Simplex l, Simplex l) :=
      (toHigh m l).comp ⟨stdSimplex.map (highFace m l), stdSimplex.continuous_map _⟩
    have hp : ∀ i, p (stdSimplex.vertex i) = stdSimplex.vertex i := fun i => by
      change toLow m l (stdSimplex.map _ _) = _
      rw [stdSimplex.map_vertex, (retract_vertex _).1]
      exact congrArg stdSimplex.vertex (Fin.ext (min_eq_left (Fin.is_le i)))
    have hq : ∀ i, q (stdSimplex.vertex i) = stdSimplex.vertex i := fun i => by
      change toHigh m l (stdSimplex.map _ _) = _
      rw [stdSimplex.map_vertex, (retract_vertex _).2]
      exact congrArg stdSimplex.vertex (Fin.ext (Nat.add_sub_cancel_left m i))
    have mp : ∀ {a : ℕ} {φ : C(Simplex a, Simplex a)},
        (∀ i, φ (stdSimplex.vertex i) = stdSimplex.vertex i) →
        MapsTo (onFirst φ) (overVertices a t) (overVertices a t) := fun hφ =>
      mapsTo_onFirst t fun _ ⟨i, hi⟩ => ⟨i, hi ▸ (hφ i).symm⟩
    have e : (cut m l t).comp (glue m l t) =
        (PointedMaps.pre (o := o) (onFirst p) (mp hp)).prodMap
          (PointedMaps.pre (onFirst q) (mp hq)) :=
      ContinuousMap.ext fun z => Prod.ext
        (PointedMaps.ext fun x => eval_glue_low t z.1 z.2 x.1 x.2)
        (PointedMaps.ext fun x => eval_glue_high t z.1 z.2 x.1 x.2)
    rw [e]
    exact (homotopic_pre_self t p hp (mp hp)).prodMap (homotopic_pre_self t q hq (mp hq))

/-- **Cutting is an equivalence of fundamental groupoids.** -/
theorem isEquivalence_cut :
    ((FundamentalGroupoid.map (operate (o := o) t (lowFace m l))).prod'
      (FundamentalGroupoid.map (operate t (highFace m l)))).IsEquivalence := by
  let A := PointedMaps o (overVertices m t)
  let B := PointedMaps o (overVertices l t)
  let F := (FundamentalGroupoid.map (operate (o := o) t (lowFace m l))).prod'
    (FundamentalGroupoid.map (operate t (highFace m l)))
  let J : FundamentalGroupoid A × FundamentalGroupoid B ⥤ FundamentalGroupoid (A × B) :=
    FundamentalGroupoidFunctor.prodToProdTop (TopCat.of A) (TopCat.of B)
  have hJ : J.IsEquivalence :=
    (Cat.equivOfIso ((Grpd.forgetToCat).mapIso
      (FundamentalGroupoidFunctor.prodIso (TopCat.of A) (TopCat.of B)))).isEquivalence_functor
  have e : F ⋙ J = FundamentalGroupoid.map (cut m l t) := by
    refine CategoryTheory.Functor.hext (fun x => rfl) fun x y p => ?_
    induction p using Quotient.inductionOn with
    | h p => exact heq_of_eq (congrArg Quotient.mk'' (Path.ext rfl))
  have hc : (F ⋙ J).IsEquivalence := e ▸
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      (cutEquiv (o := o) m l t)).isEquivalence_functor
  exact Functor.isEquivalence_of_comp_right F J

end HigherFusion.MapsExample

end
