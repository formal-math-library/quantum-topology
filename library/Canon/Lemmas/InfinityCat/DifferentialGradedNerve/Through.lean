import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Glue

/-!
# Simplices read through a vertex

A simplex of dimension `a + 1` and one of dimension `n + 1`, glued at the last vertex of the first,
give a simplex of dimension `a + n + 1` on the other vertices: the simplex read through that
vertex.  It is the first simplex without its last vertex on the first `a + 1` vertices, the second
without its first on the others, and it is compatible with restriction on both sides.

## Main definitions and results

* `InfinityCat.DGNerve.joinHom`: a monotone map on each of the two parts.
* `InfinityCat.DGNerve.Simplex.IsThrough`: the relation.
* `InfinityCat.DGNerve.Simplex.exists_isThrough`, `InfinityCat.DGNerve.Simplex.IsThrough.unique`,
  `InfinityCat.DGNerve.Simplex.IsThrough.map`.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory

variable {a b n m : ℕ}

/-- The first `a + 1` vertices of a simplex of dimension `a + n + 1`. -/
def joinLeft (a n : ℕ) : Fin (a + 1) →o Fin (a + n + 1 + 1) :=
  ⟨fun z => ⟨z, by omega⟩, fun _ _ h => h⟩

/-- The last `n + 1` vertices of a simplex of dimension `a + n + 1`. -/
def joinRight (a n : ℕ) : Fin (n + 1) →o Fin (a + n + 1 + 1) :=
  ⟨fun z => ⟨a + 1 + z, by omega⟩, fun _ _ h => Fin.mk_le_mk.2 (Nat.add_le_add_left h _)⟩

/-- A monotone map on each of the two parts. -/
def joinHom (f : Fin (b + 1) →o Fin (a + 1)) (θ : Fin (m + 1) →o Fin (n + 1)) :
    Fin (b + m + 1 + 1) →o Fin (a + n + 1 + 1) :=
  ⟨fun z => if h : (z : ℕ) < b + 1 then joinLeft a n (f ⟨z, h⟩)
    else joinRight a n (θ ⟨z - (b + 1), by omega⟩), fun x y hxy => by
      have hxy' := Fin.le_def.1 hxy
      dsimp only
      split_ifs with hx hy
      · exact (joinLeft a n).monotone (f.monotone hxy')
      · refine Fin.le_def.2 ?_
        show ((f ⟨x, hx⟩ : Fin _) : ℕ) ≤ a + 1 + _
        have := (f ⟨x, hx⟩).isLt
        omega
      · omega
      · exact (joinRight a n).monotone (θ.monotone (Fin.mk_le_mk.2 (by omega)))⟩

/-- A map of joins is the first map on the left. -/
theorem joinHom_joinLeft (f : Fin (b + 1) →o Fin (a + 1)) (θ : Fin (m + 1) →o Fin (n + 1))
    (z : Fin (b + 1)) : joinHom f θ (joinLeft b m z) = joinLeft a n (f z) :=
  dif_pos z.isLt

/-- A map of joins is the second map on the right. -/
theorem joinHom_joinRight (f : Fin (b + 1) →o Fin (a + 1)) (θ : Fin (m + 1) →o Fin (n + 1))
    (z : Fin (m + 1)) : joinHom f θ (joinRight b m z) = joinRight a n (θ z) :=
  (dif_neg (Nat.not_lt.2 (Nat.le_add_right (b + 1) z))).trans
    (congrArg _ (congrArg θ (Fin.ext (Nat.add_sub_cancel_left (b + 1) z))))

/-- A monotone map extended by one more vertex at the end. -/
def extendLast (f : Fin (b + 1) →o Fin (a + 1)) : Fin (b + 1 + 1) →o Fin (a + 1 + 1) :=
  ⟨fun z => if h : (z : ℕ) < b + 1 then (f ⟨z, h⟩).castSucc else Fin.last (a + 1),
    fun x y hxy => by
      dsimp only
      split_ifs with hx hy
      · exact Fin.castSucc_le_castSucc_iff.2 (f.monotone hxy)
      · exact Fin.le_last _
      · exact absurd (Fin.le_def.1 hxy) (by omega)
      · exact le_rfl⟩

/-- A monotone map extended by one more vertex at the start. -/
def extendFirst (θ : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 1 + 1) →o Fin (n + 1 + 1) :=
  ⟨Fin.cases 0 fun z => (θ z).succ, fun x y hxy => by
    induction x using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ x =>
      induction y using Fin.cases with
      | zero => exact absurd hxy (not_le.2 (Fin.succ_pos x))
      | succ y => simpa using Fin.succ_le_succ_iff.2 (θ.monotone (Fin.succ_le_succ_iff.1 hxy))⟩

/-- An extension at the end keeps the new vertex. -/
theorem extendLast_last (f : Fin (b + 1) →o Fin (a + 1)) :
    extendLast f (Fin.last (b + 1)) = Fin.last (a + 1) :=
  dif_neg (by simp)

/-- An extension at the end is the map on the old vertices. -/
theorem extendLast_castSucc (f : Fin (b + 1) →o Fin (a + 1)) (z : Fin (b + 1)) :
    extendLast f z.castSucc = (f z).castSucc :=
  dif_pos z.isLt

/-- An extension at the start keeps the new vertex. -/
theorem extendFirst_zero (θ : Fin (m + 1) →o Fin (n + 1)) : extendFirst θ 0 = 0 :=
  rfl

/-- An extension at the start is the map on the old vertices. -/
theorem extendFirst_succ (θ : Fin (m + 1) →o Fin (n + 1)) (z : Fin (m + 1)) :
    extendFirst θ z.succ = (θ z).succ :=
  rfl

namespace Simplex

/-- The vertices other than the one at which two simplices are glued. -/
def joinSkip (a n : ℕ) : Fin (a + n + 1 + 1) →o Fin (a + 1 + (n + 1) + 1) :=
  ⟨fun z => ⟨if (z : ℕ) < a + 1 then z else z + 1, by split_ifs <;> omega⟩, fun x y hxy => by
    have := Fin.le_def.1 hxy
    refine Fin.le_def.2 ?_
    dsimp only
    split_ifs <;> omega⟩

/-- Skipping the junction keeps the first vertices. -/
theorem joinSkip_joinLeft (z : Fin (a + 1)) :
    joinSkip a n (joinLeft a n z) = inFirst (a + 1) (n + 1) z.castSucc :=
  Fin.ext (if_pos z.isLt)

/-- Skipping the junction shifts the last vertices. -/
theorem joinSkip_joinRight (z : Fin (n + 1)) :
    joinSkip a n (joinRight a n z) = inSecond (a + 1) (n + 1) z.succ :=
  Fin.ext ((if_neg (Nat.not_lt.2 (Nat.le_add_right (a + 1) z))).trans
    (show a + 1 + (z : ℕ) + 1 = a + 1 + ((z : ℕ) + 1) from Nat.add_assoc _ _ _))

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- Restrictions compose. -/
theorem map_map {N M L : ℕ} (x : Simplex k C N) (α : Fin (M + 1) →o Fin (N + 1))
    (β : Fin (L + 1) →o Fin (M + 1)) : (x.map α).map β = x.map (α.comp β) :=
  rfl

/-- The simplex `z` is read off `x` and `y` through their common vertex. -/
def IsThrough (x : Simplex k C (a + 1)) (y : Simplex k C (n + 1))
    (z : Simplex k C (a + n + 1)) : Prop :=
  ∃ g : Simplex k C (a + 1 + (n + 1)), g.IsGlued (junction (a + 1) (n + 1)) ∧
    g.map (inFirst (a + 1) (n + 1)) = x ∧ g.map (inSecond (a + 1) (n + 1)) = y ∧
      g.map (joinSkip a n) = z

/-- Two simplices with a common vertex can be read through it. -/
theorem exists_isThrough (x : Simplex k C (a + 1)) (y : Simplex k C (n + 1))
    (e : x.obj (Fin.last (a + 1)) = y.obj 0) : ∃ z, IsThrough x y z := by
  obtain ⟨g, hx, hy, hg⟩ := exists_glue x y e
  exact ⟨_, g, hg, hx, hy, rfl⟩

variable {x : Simplex k C (a + 1)} {y : Simplex k C (n + 1)} {z z' : Simplex k C (a + n + 1)}

/-- A simplex read through a vertex is determined by the two parts. -/
theorem IsThrough.unique (h : IsThrough x y z) (h' : IsThrough x y z') : z = z' := by
  obtain ⟨g, hg, hx, hy, rfl⟩ := h
  obtain ⟨g', hg', hx', hy', rfl⟩ := h'
  exact congrArg (fun w : Simplex k C _ => w.map (joinSkip a n))
    (hg.ext rfl hg' (inFirst _ _) (fun _ => rfl) (inSecond _ _) (fun _ => rfl)
      (hx.trans hx'.symm) (hy.trans hy'.symm))

/-- A simplex read through a vertex is the first part on the first vertices. -/
theorem IsThrough.map_left (h : IsThrough x y z) :
    z.map (joinLeft a n) = x.map Fin.castSuccOrderEmb.toOrderHom := by
  obtain ⟨g, -, rfl, -, rfl⟩ := h
  rw [map_map, map_map]
  exact congrArg g.map (OrderHom.ext _ _ (funext fun z => joinSkip_joinLeft (n := n) z))

/-- A simplex read through a vertex is the second part on the last vertices. -/
theorem IsThrough.map_right (h : IsThrough x y z) :
    z.map (joinRight a n) = y.map (Fin.succOrderEmb _).toOrderHom := by
  obtain ⟨g, -, -, rfl, rfl⟩ := h
  rw [map_map, map_map]
  exact congrArg g.map (OrderHom.ext _ _ (funext fun z => joinSkip_joinRight (a := a) z))

/-- Reading through a vertex commutes with restriction on both parts. -/
theorem IsThrough.map (h : IsThrough x y z) (f : Fin (b + 1) →o Fin (a + 1))
    (θ : Fin (m + 1) →o Fin (n + 1)) :
    IsThrough (x.map (extendLast f)) (y.map (extendFirst θ)) (z.map (joinHom f θ)) := by
  obtain ⟨g, hg, rfl, rfl, rfl⟩ := h
  let α : Fin (b + 1 + (m + 1) + 1) →o Fin (a + 1 + (n + 1) + 1) :=
    ⟨fun z => if (z : ℕ) ≤ b + 1 then inFirst _ _ (extendLast f (toFirst _ _ z))
      else inSecond _ _ (extendFirst θ (toSecond _ _ z)), fun x y hxy => by
      have hxy' := Fin.le_def.1 hxy
      dsimp only
      split_ifs with hx hy
      · exact (inFirst _ _).monotone ((extendLast f).monotone ((toFirst _ _).monotone hxy))
      · refine Fin.le_def.2 ?_
        have h₁ := (extendLast f (toFirst (b + 1) (m + 1) x)).isLt
        show ((extendLast f (toFirst (b + 1) (m + 1) x) : Fin _) : ℕ) ≤
          a + 1 + (extendFirst θ (toSecond (b + 1) (m + 1) y) : Fin _)
        omega
      · omega
      · exact (inSecond _ _).monotone ((extendFirst θ).monotone ((toSecond _ _).monotone hxy))⟩
  have hα₁ : ∀ z, α (inFirst _ _ z) = inFirst _ _ (extendLast f z) := fun z =>
    (if_pos (Fin.is_le z)).trans
      (congrArg (fun w => inFirst _ _ (extendLast f w)) (Fin.ext (min_eq_left (Fin.is_le z))))
  have hα₂ : ∀ z, α (inSecond _ _ z) = inSecond _ _ (extendFirst θ z) := fun z => by
    induction z using Fin.cases with
    | zero =>
      show (if b + 1 + 0 ≤ b + 1 then _ else _) = _
      rw [if_pos (by omega), show toFirst (b + 1) (m + 1) (inSecond (b + 1) (m + 1) 0) =
        Fin.last (b + 1) from Fin.ext (show min (b + 1 + 0) (b + 1) = b + 1 by omega), extendLast_last]
      exact Fin.ext (show a + 1 = a + 1 + 0 from rfl)
    | succ z =>
      exact (if_neg (show ¬ b + 1 + ((z : ℕ) + 1) ≤ b + 1 by omega)).trans (congrArg (fun w => inSecond _ _ (extendFirst θ w))
        (Fin.ext (Nat.add_sub_cancel_left (b + 1) _)))
  refine ⟨g.map α, hg.map α (junction _ _) ?_ fun z hz => ?_, ?_, ?_, ?_⟩
  · refine (hα₁ (Fin.last (b + 1))).trans ?_
    rw [extendLast_last]
    rfl
  · rcases Nat.lt_or_ge (b + 1) z with hzb | hzb
    · have e : α z = inSecond _ _ (extendFirst θ (toSecond _ _ z)) := if_neg (by omega)
      obtain ⟨w, hw⟩ : ∃ w, toSecond (b + 1) (m + 1) z = Fin.succ w :=
        Fin.exists_succ_eq.2 (Fin.ne_of_val_ne (show (z : ℕ) - (b + 1) ≠ 0 by omega)) |>.imp fun _ h => h.symm
      rw [e, hw, extendFirst_succ] at hz
      exact absurd (congrArg Fin.val hz) (show ¬ a + 1 + ((θ w : ℕ) + 1) = a + 1 by omega)
    · by_contra hne
      have e : α z = inFirst _ _ (extendLast f (toFirst _ _ z)) := if_pos hzb
      obtain ⟨w, hw⟩ : ∃ w, toFirst (b + 1) (m + 1) z = Fin.castSucc w :=
        Fin.exists_castSucc_eq.2 (fun h => hne (Fin.ext (show (z : ℕ) = b + 1 by
          have : min (z : ℕ) (b + 1) = b + 1 := congrArg Fin.val h
          omega))) |>.imp fun _ h => h.symm
      rw [e, hw, extendLast_castSucc] at hz
      exact absurd (congrArg Fin.val hz) (show ¬ (f w : ℕ) = a + 1 from (f w).isLt.ne)
  · rw [map_map, map_map]
    exact congrArg g.map (OrderHom.ext _ _ (funext hα₁))
  · rw [map_map, map_map]
    exact congrArg g.map (OrderHom.ext _ _ (funext hα₂))
  · rw [map_map, map_map]
    refine congrArg g.map (OrderHom.ext _ _ (funext fun z => ?_))
    rcases Nat.lt_or_ge (z : ℕ) (b + 1) with hz | hz
    · obtain ⟨w, rfl⟩ : ∃ w, joinLeft b m w = z := ⟨⟨z, hz⟩, rfl⟩
      show α (joinSkip b m _) = joinSkip a n (joinHom f θ _)
      rw [joinSkip_joinLeft, hα₁, extendLast_castSucc, joinHom_joinLeft, joinSkip_joinLeft]
    · obtain ⟨w, rfl⟩ : ∃ w, joinRight b m w = z :=
        ⟨⟨z - (b + 1), by omega⟩, Fin.ext (show b + 1 + ((z : ℕ) - (b + 1)) = z by omega)⟩
      show α (joinSkip b m _) = joinSkip a n (joinHom f θ _)
      rw [joinSkip_joinRight, hα₂, extendFirst_succ, joinHom_joinRight, joinSkip_joinRight]

end Simplex

end InfinityCat.DGNerve
