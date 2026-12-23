import Canon.Lemmas.Diagram.Realization.Planar
import Canon.Lemmas.FurtherNotions.PlaneDrawing.BlownCode
import Canon.Lemmas.FurtherNotions.PlaneDrawing.CodeArcs

/-!
# A map of genus zero is drawn in the plane

A finite combinatorial map of genus zero, with rotation `σ` and edge involution `α`, is drawn in
the plane by curves: one curve for each edge, two ends of curves being the same point exactly when
their darts belong to the same vertex. The map with blown up vertices has a drawing by straight
segments, and contracting the circles of the vertices gives the curves.

## Main results

* `FurtherNotions.exists_arcs_of_genusZero`: the drawing.
-/

open Set Diagram Diagram.PD CombinatorialMapB

noncomputable section

namespace FurtherNotions

section Code

variable {P : PD} {path : P.Dart → List (ℝ × ℝ)}

variable (path) in
/-- The point of a crossing: the midpoint of its diagonals. -/
def crossingPoint (c : P.Crossing) : ℂ :=
  planePoint (segPoint (path (c, 0)).headI (path (c, 2)).headI (1 / 2))

/-- Every half diagonal starts at the point of its crossing. -/
theorem codeCurve_inl_zero (h : P.IsDrawing path) (d : P.Dart) :
    codeCurve path (.inl d) 0 = crossingPoint path d.1 := by
  obtain ⟨c, i⟩ := d
  have ha := h.corner_add c
  have a1 := congrArg Prod.fst ha
  have a2 := congrArg Prod.snd ha
  simp only [Prod.fst_add, Prod.snd_add] at a1 a2
  have key : ∀ i : ZMod 4, (i = 0 ∧ i + 2 = 2) ∨ (i = 1 ∧ i + 2 = 3) ∨ (i = 2 ∧ i + 2 = 0) ∨
      (i = 3 ∧ i + 2 = 1) := by decide
  change planePoint (segPoint (path (c, i)).headI (path (c, i + 2)).headI ((1 - 0) / 2)) =
    planePoint (segPoint (path (c, 0)).headI (path (c, 2)).headI (1 / 2))
  refine congrArg planePoint ?_
  rcases key i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1] <;>
    refine Prod.ext ?_ ?_ <;> simp only [segPoint] <;> linarith

/-- Every half diagonal ends at the end of its dart. -/
theorem codeCurve_inl_one (h : P.IsDrawing path) (d : P.Dart) :
    codeCurve path (.inl d) 1 = planePoint ((path d)[0]'(h.length_pos d)) := by
  change planePoint (segPoint (path d).headI (path (P.opp d)).headI ((1 - 1) / 2)) = _
  rw [← h.headI_eq, sub_self, zero_div, segPoint_zero]

/-- The first end of a segment of a path. -/
theorem codeCurve_inr_zero (d : P.Dart) (r : ℕ) (hr : r + 1 < (path d).length) :
    codeCurve path (.inr (d, r)) 0 = planePoint (path d)[r] := by
  change planePoint (segPoint ((path d).getD r 0) ((path d).getD (r + 1) 0) 0) = _
  rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hr), segPoint_zero]

/-- The second end of a segment of a path. -/
theorem codeCurve_inr_one (d : P.Dart) (r : ℕ) (hr : r + 1 < (path d).length) :
    codeCurve path (.inr (d, r)) 1 = planePoint (path d)[r + 1] := by
  change planePoint (segPoint ((path d).getD r 0) ((path d).getD (r + 1) 0) 1) = _
  rw [List.getD_eq_getElem _ _ hr]
  refine congrArg planePoint (Prod.ext ?_ ?_) <;> simp only [segPoint] <;> ring

/-- Different crossings have different points. -/
theorem crossingPoint_injective (h : P.IsDrawing path) :
    Function.Injective (crossingPoint path) := by
  intro c c' hcc
  rcases h.diag_diag (c, 0) (c', 0) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (planePoint_injective hcc) with h1 | ⟨h1 | h1, -⟩
  · exact h1.symm
  · norm_num at h1
  · norm_num at h1

/-- The point of a crossing lies on no path. -/
theorem crossingPoint_ne (h : P.IsDrawing path) (c : P.Crossing) (d : P.Dart) (r : ℕ)
    (hr : r < (path d).length) : crossingPoint path c ≠ planePoint (path d)[r] := by
  intro hcd
  have heq := planePoint_injective hcd
  have h2 := h.two_le_length d
  have key : ∀ (r' : ℕ) (hr' : r' + 1 < (path d).length) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      segPoint (path d)[r'] (path d)[r' + 1] t ≠
        segPoint (path (c, 0)).headI (path (c, 2)).headI (1 / 2) := by
    intro r' hr' t ht he
    rcases (h.seg_diag d r' hr' (c, 0) t (1 / 2) ht (by norm_num) he).2 with h1 | h1
    · norm_num at h1
    · norm_num at h1
  by_cases hr1 : r + 1 < (path d).length
  · refine key r hr1 0 (by norm_num) ?_
    rw [segPoint_zero, heq]
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine key r' hr 1 (by norm_num) ?_
    rw [heq]
    refine Prod.ext ?_ ?_ <;> simp only [segPoint] <;> ring

end Code

/-- **A map of genus zero is drawn in the plane.** Let `σ` and `α` be the rotation and the edge
involution of a finite map of genus zero, and let `T` contain one of the two darts of every edge.
Then there is a system of arcs in the plane, one for each dart of `T`, in which two ends are the
same point exactly when their darts, `d` at the beginning and `α d` at the end of the curve of
`d`, belong to the same vertex. -/
theorem exists_arcs_of_genusZero {D : Type*} [Finite D] {σ α : Equiv.Perm D}
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (euler : numOrbits ({σ} : Set (Equiv.Perm D)) + numOrbits ({σ * α} : Set (Equiv.Perm D)) =
      numOrbits ({α} : Set (Equiv.Perm D)) + 2 * numOrbits ({σ, α} : Set (Equiv.Perm D)))
    {T : Set D} (hT : ∀ d, α d ∈ T ↔ d ∉ T) :
    ∃ γ : D → ℝ → ℂ, IsArcSystem T γ ∧ ∀ d ∈ T, ∀ e ∈ T, ∀ b c : Bool,
      γ d (endParam b) = γ e (endParam c) ↔
        σ.SameCycle (if b then α d else d) (if c then α e else e) := by
  classical
  obtain ⟨P, ε, hedge⟩ := exists_blown_code hα hα' euler
  obtain ⟨path, h⟩ := P.isPlanar.exists_isDrawing
  have e0 : ∀ d, P.edge (ε d, 0) = (ε (α d), 1) := fun d => hedge d 0
  have e1 : ∀ d, P.edge (ε d, 1) = (ε (α d), 0) := fun d => hedge d 1
  have e2 : ∀ d, P.edge (ε d, 2) = (ε (σ d), 3) := fun d => hedge d 2
  have e3 : ∀ d, P.edge (ε (σ d), 3) = (ε d, 2) := fun d => by rw [← e2, P.edge_edge]
  -- the darts whose paths are used
  let U : Set P.Dart := {x | x.2 = 2 ∨ x.2 = 0 ∧ ε.symm x.1 ∈ T}
  have hU : ∀ x ∈ U, P.edge x ∉ U := by
    have h4 : (3 : ZMod 4) ≠ 2 ∧ (3 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 0 := by
      decide
    rintro ⟨c, i⟩ hx
    obtain ⟨d, rfl⟩ := ε.surjective c
    rcases hx with hx | ⟨hx, -⟩
    · obtain rfl : i = 2 := hx
      rw [e2]
      rintro (h5 | ⟨h5, -⟩)
      exacts [h4.1 h5, h4.2.1 h5]
    · obtain rfl : i = 0 := hx
      rw [e0]
      rintro (h5 | ⟨h5, -⟩)
      exacts [h4.2.2.1 h5, h4.2.2.2 h5]
  -- the curves that are contracted and those that remain
  let F : Set (P.Dart ⊕ P.Dart × ℕ) :=
    (Sum.inl '' {x | x.2 = 2 ∨ x.2 = 3 ∨ x.2 = 1 ∧ ε.symm x.1 ∉ T}) ∪
      Sum.inr '' {x | x.1 ∈ U ∧ x.2 + 1 < (path x.1).length}
  let K : Set (P.Dart ⊕ P.Dart × ℕ) := (fun d => Sum.inl (ε d, 0)) '' T
  have hFfin : F.Finite := by
    refine ((Set.toFinite _).image _).union (Set.Finite.image _ ?_)
    refine (Set.finite_range fun x : Σ d : P.Dart, Fin (path d).length =>
      (x.1, (x.2 : ℕ))).subset ?_
    rintro ⟨d, r⟩ ⟨-, hr⟩
    exact ⟨⟨d, r, Nat.lt_of_succ_lt hr⟩, rfl⟩
  have hFK : F ⊆ F ∪ K := subset_union_left
  have hsys : IsArcSystem (F ∪ K) (codeCurve path) := by
    refine (isArcSystem_codeCurve h hU).mono (union_subset (union_subset ?_ ?_) ?_)
    · exact fun x ⟨y, _, hy⟩ => Or.inl ⟨y, hy⟩
    · exact subset_union_right
    · exact fun x ⟨y, _, hy⟩ => Or.inl ⟨_, hy⟩
  obtain ⟨γ, hγ, hend⟩ := hsys.exists_contract hFfin hFK
  have hK : ∀ d ∈ T, (Sum.inl (ε d, 0) : P.Dart ⊕ P.Dart × ℕ) ∈ (F ∪ K) \ F := by
    have h4 : (0 : ZMod 4) ≠ 2 ∧ (0 : ZMod 4) ≠ 3 ∧ (0 : ZMod 4) ≠ 1 := by decide
    intro d hd
    refine ⟨Or.inr ⟨d, hd, rfl⟩, ?_⟩
    rintro (⟨x, hx, hxd⟩ | ⟨x, -, hxd⟩)
    · rw [Sum.inl.inj hxd] at hx
      rcases hx with hx | hx | ⟨hx, -⟩
      exacts [h4.1 hx, h4.2.1 hx, h4.2.2 hx]
    · simp at hxd
  have hU2 : ∀ d, (ε d, 2) ∈ U := fun d => Or.inl rfl
  have hU0 : ∀ d ∈ T, (ε d, 0) ∈ U := fun d hd => Or.inr ⟨rfl, by rwa [Equiv.symm_apply_apply]⟩
  have hσ : ∀ d, σ.SameCycle (σ d) d := fun d => ⟨-1, by simp⟩
  -- the end of a dart is the last point of the path of the dart at the other end of the arc
  have hlast : ∀ y : P.Dart, codeCurve path (.inl (P.edge y)) 1 =
      planePoint ((path y)[(path y).length - 1]'(by have := h.length_pos y; omega)) := fun y => by
    rw [codeCurve_inl_one h, ← h.headI_eq, h.headI_edge]
  -- the vertex of a point of the drawing
  let l : P.Dart → D := fun x => if x.2 = 0 then α (ε.symm x.1) else ε.symm x.1
  have l2 : ∀ d, l (ε d, 2) = d := fun d => ε.symm_apply_apply d
  have l0 : ∀ d, l (ε d, 0) = α d := fun d => congrArg α (ε.symm_apply_apply d)
  let Lab : ℂ → D → Prop := fun x v =>
    (∃ d, σ.SameCycle d v ∧ x = crossingPoint path (ε d)) ∨
      ∃ y ∈ U, ∃ (r : ℕ) (hr : r < (path y).length), σ.SameCycle (l y) v ∧
        x = planePoint ((path y)[r]'hr)
  have hclosed : ∀ {x v w}, Lab x v → σ.SameCycle v w → Lab x w := by
    rintro x v w (⟨d, h1, h2⟩ | ⟨y, hy, r, hr, h1, h2⟩) hvw
    · exact Or.inl ⟨d, h1.trans hvw, h2⟩
    · exact Or.inr ⟨y, hy, r, hr, h1.trans hvw, h2⟩
  have huniq : ∀ {x v w}, Lab x v → Lab x w → σ.SameCycle v w := by
    rintro x v w (⟨d, h1, h2⟩ | ⟨y, hy, r, hr, h1, h2⟩)
      (⟨d', h1', h2'⟩ | ⟨y', hy', r', hr', h1', h2'⟩)
    · have : d = d' := ε.injective (crossingPoint_injective h (h2.symm.trans h2'))
      exact h1.symm.trans (this ▸ h1')
    · exact absurd (h2.symm.trans h2') (crossingPoint_ne h _ _ _ _)
    · exact absurd (h2'.symm.trans h2) (crossingPoint_ne h _ _ _ _)
    · rcases h.point_inj y y' r r' hr hr' (planePoint_injective (h2.symm.trans h2')) with
        ⟨h3, -⟩ | ⟨h3, -⟩
      · subst h3
        exact h1.symm.trans h1'
      · exact absurd hy' (h3 ▸ hU y hy)
  have hstep : ∀ k ∈ F, ∃ v, Lab (codeCurve path k 0) v ∧ Lab (codeCurve path k 1) v := by
    rintro _ (⟨⟨c, i⟩, hx, rfl⟩ | ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩)
    · obtain ⟨d, rfl⟩ := ε.surjective c
      refine ⟨d, Or.inl ⟨d, .refl _ _, codeCurve_inl_zero h _⟩, Or.inr ?_⟩
      rcases hx with hx | hx | ⟨hx, hd⟩
      · obtain rfl : i = 2 := hx
        exact ⟨(ε d, 2), hU2 d, 0, h.length_pos _, by rw [l2], codeCurve_inl_one h _⟩
      · obtain rfl : i = 3 := hx
        obtain ⟨d, rfl⟩ := σ.surjective d
        refine ⟨(ε d, 2), hU2 d, _, _, ?_, e2 d ▸ hlast (ε d, 2)⟩
        rw [l2]
        exact (hσ d).symm
      · obtain rfl : i = 1 := hx
        rw [Equiv.symm_apply_apply] at hd
        have hd' : α d ∈ T := (hT d).2 hd
        have hd1 : P.edge (ε (α d), 0) = (ε d, 1) := by rw [e0, hα]
        refine ⟨(ε (α d), 0), hU0 _ hd', _, _, ?_, hd1 ▸ hlast (ε (α d), 0)⟩
        rw [l0, hα]
    · exact ⟨l y, Or.inr ⟨y, hy, r, Nat.lt_of_succ_lt hr, .refl _ _, codeCurve_inr_zero y r hr⟩,
        Or.inr ⟨y, hy, r + 1, hr, .refl _ _, codeCurve_inr_one y r hr⟩⟩
  have hjoin : ∀ {x y}, JoinedBy F (codeCurve path) x y → ∀ v, Lab x v ↔ Lab y v := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨k, hk, rfl, rfl⟩ := hxy
      obtain ⟨w, h1, h2⟩ := hstep k hk
      exact fun v => ⟨fun h3 => hclosed h2 (huniq h1 h3), fun h3 => hclosed h1 (huniq h2 h3)⟩
    | refl x => exact fun v => Iff.rfl
    | symm x y _ ih => exact fun v => (ih v).symm
    | trans x y z _ _ ih₁ ih₂ => exact fun v => (ih₁ v).trans (ih₂ v)
  have hlab : ∀ d ∈ T, ∀ b : Bool,
      Lab (codeCurve path (.inl (ε d, 0)) (endParam b)) (if b then α d else d) := by
    rintro d hd (_ | _)
    · exact Or.inl ⟨d, .refl _ _, codeCurve_inl_zero h _⟩
    · exact Or.inr ⟨(ε d, 0), hU0 d hd, 0, h.length_pos _, by rw [l0]; exact .refl _ _,
        codeCurve_inl_one h _⟩
  -- points of one vertex are joined
  have hpath : ∀ y ∈ U, ∀ (r : ℕ) (hr : r < (path y).length),
      JoinedBy F (codeCurve path) (codeCurve path (.inl y) 1) (planePoint ((path y)[r]'hr)) := by
    intro y hy r
    induction r with
    | zero =>
      intro hr
      rw [codeCurve_inl_one h]
      exact .refl _
    | succ r ih =>
      intro hr
      refine (ih (Nat.lt_of_succ_lt hr)).trans _ _ _ (.rel _ _ ⟨.inr (y, r), ?_, ?_, ?_⟩)
      · exact Or.inr ⟨(y, r), ⟨hy, hr⟩, rfl⟩
      · exact (codeCurve_inr_zero y r hr).symm
      · exact (codeCurve_inr_one y r hr).symm
  have hedgeJoin : ∀ y ∈ U, JoinedBy F (codeCurve path) (codeCurve path (.inl y) 1)
      (codeCurve path (.inl (P.edge y)) 1) := fun y hy => by
    rw [hlast]
    exact hpath y hy _ _
  have hhalf : ∀ y : P.Dart, (Sum.inl y : P.Dart ⊕ P.Dart × ℕ) ∈ F →
      JoinedBy F (codeCurve path) (crossingPoint path y.1) (codeCurve path (.inl y) 1) :=
    fun y hy => .rel _ _ ⟨.inl y, hy, (codeCurve_inl_zero h y).symm, rfl⟩
  have hF2 : ∀ d, (Sum.inl (ε d, 2) : P.Dart ⊕ P.Dart × ℕ) ∈ F := fun d =>
    Or.inl ⟨(ε d, 2), Or.inl rfl, rfl⟩
  have hF3 : ∀ d, (Sum.inl (ε d, 3) : P.Dart ⊕ P.Dart × ℕ) ∈ F := fun d =>
    Or.inl ⟨(ε d, 3), Or.inr (Or.inl rfl), rfl⟩
  have hF1 : ∀ d ∉ T, (Sum.inl (ε d, 1) : P.Dart ⊕ P.Dart × ℕ) ∈ F := fun d hd =>
    Or.inl ⟨(ε d, 1), Or.inr (Or.inr ⟨rfl, by rwa [Equiv.symm_apply_apply]⟩), rfl⟩
  have hcirc : ∀ d, JoinedBy F (codeCurve path) (crossingPoint path (ε d))
      (crossingPoint path (ε (σ d))) := fun d => by
    refine (hhalf (ε d, 2) (hF2 d)).trans _ _ _ ((hedgeJoin _ (hU2 d)).trans _ _ _ ?_)
    rw [e2]
    exact (hhalf (ε (σ d), 3) (hF3 _)).symm _ _
  have hcyc : ∀ {d e}, σ.SameCycle d e → JoinedBy F (codeCurve path) (crossingPoint path (ε d))
      (crossingPoint path (ε e)) := by
    rintro d e hde
    obtain ⟨i, rfl⟩ := hde.exists_nat_pow_eq
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih ⟨i, rfl⟩).trans _ _ _ (hcirc _)
  have hends : ∀ d ∈ T, ∀ b : Bool, JoinedBy F (codeCurve path)
      (codeCurve path (.inl (ε d, 0)) (endParam b))
      (crossingPoint path (ε (if b then α d else d))) := by
    rintro d hd (_ | _)
    · have e : codeCurve path (.inl (ε d, 0)) (endParam false) = crossingPoint path (ε d) :=
        codeCurve_inl_zero h _
      rw [e]
      exact .refl _
    · have hd' : α d ∉ T := fun h5 => (hT d).1 h5 hd
      refine (hedgeJoin _ (hU0 d hd)).trans _ _ _ ?_
      rw [e0]
      exact (hhalf (ε (α d), 1) (hF1 _ hd')).symm _ _
  refine ⟨fun d => γ (.inl (ε d, 0)), ⟨fun d hd => hγ.continuousOn _ (hK d hd),
    fun d hd e he s hs t ht hst => ?_⟩, fun d hd e he b c => ?_⟩
  · obtain ⟨h1, h2⟩ := hγ.inj _ (hK d hd) _ (hK e he) s hs t ht hst
    exact ⟨ε.injective (congrArg Prod.fst (Sum.inl.inj h1)), h2⟩
  · rw [hend _ (hK d hd) _ (hK e he)]
    constructor
    · exact fun h1 => huniq ((hjoin h1 _).1 (hlab d hd b)) (hlab e he c)
    · exact fun h1 => (hends d hd b).trans _ _ _ ((hcyc h1).trans _ _ _ ((hends e he c).symm _ _))

end FurtherNotions
