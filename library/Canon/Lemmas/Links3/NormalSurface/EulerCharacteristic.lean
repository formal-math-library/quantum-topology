/-
The Euler characteristic of a normal surface from its piece coordinates and from its discs.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors
import Canon.Published3.NormalSurface.PieceCoordinates

/-!
# Two formulas for the Euler characteristic

A closed normal surface of glued tetrahedra has an Euler characteristic, the number of its points on
the edges of the triangulation less its arcs plus its discs.  It is the Euler characteristic of its
piece coordinates. -/

noncomputable section

namespace Published3.NormalSurface

open Finset TuraevViro GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- An edge of the tetrahedron as a pair of vertices and as a set of vertices. -/
def edgeEquiv : TetrahedronEdge ≃ TetEdge :=
  Equiv.ofBijective (fun s => ⟨s.1.toFinset, Sym2.card_toFinset_of_not_isDiag _ s.2⟩)
    (by decide +kernel)

/-- A weight on the classes is the sum over their elements of its fractions. -/
theorem sum_div_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (φ : α → β)
    (hφ : Function.Surjective φ) (w : β → ℚ) :
    ∑ x, w (φ x) / #{x' | φ x' = φ x} = ∑ e, w e := by
  rw [← Finset.sum_fiberwise univ φ]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨x, rfl⟩ := hφ e
  have h0 : (#{x' | φ x' = φ x} : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ x, rfl⟩))
  rw [sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ h0]

/-- The edge of the triangulation at an edge of a tetrahedron. -/
def toEdge (x : T.Tet × TetrahedronEdge) : T.Edge :=
  T.edge x.1 (edgeEquiv x.2)

theorem toEdge_surjective : Function.Surjective (toEdge (T := T)) := by
  rintro ⟨t, s⟩
  exact ⟨(t, edgeEquiv.symm s), congrArg (T.edge t) (edgeEquiv.apply_symm_apply s)⟩

variable {g : TetrahedralGluing T.Tet}

theorem edgeStep_of_side (hg : T.HasSamePairings g) {x y : T.Tet × TetrahedronEdge} {a : Fin 4}
    (ha : a ∉ (x.2 : Sym2 (Fin 4))) (ht : (g.partner (x.1, a)).1 = y.1)
    (hy : (y.2 : Sym2 (Fin 4)) = (x.2 : Sym2 (Fin 4)).map (g.vertexMap (x.1, a))) {f : T.Face}
    (hf : T.side (f, false) = (x.1, a)) :
    T.EdgeStep (x.1, edgeEquiv x.2) (y.1, edgeEquiv y.2) := by
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rw [hf]
  · rw [hf]
    exact fun h => ha (Sym2.mem_toFinset.1 h)
  · rw [← (hg f).1, hf]
    exact ht.symm
  · rw [← (hg f).2, hf]
    refine (congrArg Sym2.toFinset hy).trans (Finset.ext fun i => ?_)
    simp [edgeEquiv, Sym2.mem_map]

theorem toEdge_eq_of_edgeGlued (hg : T.HasSamePairings g) {x y : T.Tet × TetrahedronEdge}
    (h : g.EdgeGlued x y) : toEdge x = toEdge y := by
  obtain ⟨a, ha, ht, hy⟩ := h
  obtain ⟨⟨f, b⟩, hf⟩ := T.side.surjective (x.1, a)
  cases b
  · exact Quot.sound (edgeStep_of_side hg ha ht hy hf)
  · have hp : g.partner (x.1, a) = T.side (f, false) := by
      rw [← hf, ← (hg f).1, g.partner_partner]
    have hq : (y.1, (g.partner (x.1, a)).2) = g.partner (x.1, a) := Prod.ext ht.symm rfl
    have hσ : g.vertexMap (x.1, a) a = (g.partner (x.1, a)).2 := g.vertexMap_self (x.1, a)
    refine (Quot.sound (edgeStep_of_side hg (a := (g.partner (x.1, a)).2) (fun h => ?_) ?_ ?_
      (hp.symm.trans hq.symm))).symm
    · rw [hy, Sym2.mem_map] at h
      obtain ⟨i, hi, h⟩ := h
      exact ha ((g.vertexMap (x.1, a)).injective (h.trans hσ.symm) ▸ hi)
    · rw [hq, g.partner_partner]
    · rw [hq, g.vertexMap_partner, hy, Sym2.map_map]
      have h : ⇑(g.vertexMap (x.1, a))⁻¹ ∘ ⇑(g.vertexMap (x.1, a)) = id :=
        funext (g.vertexMap (x.1, a)).symm_apply_apply
      rw [h, Sym2.map_id, id]

theorem mk_eq_mk_of_edgeStep (hg : T.HasSamePairings g) {x y : T.Tet × TetEdge}
    (h : T.EdgeStep x y) : Quot.mk g.EdgeGlued (x.1, edgeEquiv.symm x.2) =
      Quot.mk g.EdgeGlued (y.1, edgeEquiv.symm y.2) := by
  obtain ⟨f, hx, ha, hy, hs⟩ := h
  obtain ⟨s, hs₁⟩ := edgeEquiv.surjective x.2
  obtain ⟨s', hs₂⟩ := edgeEquiv.surjective y.2
  have hq : (x.1, (T.side (f, false)).2) = T.side (f, false) := Prod.ext hx rfl
  refine Quot.sound ⟨(T.side (f, false)).2, ?_, ?_, ?_⟩
  · rw [← hs₁, Equiv.symm_apply_apply]
    exact fun h => ha (hs₁ ▸ Sym2.mem_toFinset.2 h)
  · rw [hq, (hg f).1, hy]
  · rw [hq, (hg f).2, ← hs₁, ← hs₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have h : s'.1.toFinset = (s.1.map (T.perm f)).toFinset := by
      refine ((congrArg Subtype.val hs₂).trans hs).trans (Finset.ext fun i => ?_)
      rw [← hs₁]
      simp [edgeEquiv, Sym2.mem_map]
    exact Sym2.ext fun i => by rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset]

theorem toEdge_eq_iff (hg : T.HasSamePairings g) (x y : T.Tet × TetrahedronEdge) :
    toEdge x = toEdge y ↔ Quot.mk g.EdgeGlued x = Quot.mk g.EdgeGlued y := by
  refine ⟨fun h => ?_, fun h => congrArg (Quot.lift toEdge fun _ _ => toEdge_eq_of_edgeGlued hg) h⟩
  have := congrArg (Quot.lift (fun x : T.Tet × TetEdge =>
    Quot.mk g.EdgeGlued (x.1, edgeEquiv.symm x.2)) fun _ _ => mk_eq_mk_of_edgeStep hg) h
  simpa only [toEdge, GluedTetrahedra.edge, Equiv.symm_apply_apply] using this

/-- A sum over the types of pieces of a normal surface. -/
theorem sum_mul_pieceCoordinates (N : T.NormalSurface) (t : T.Tet) (w : Fin 10 → ℕ) :
    ∑ k, w k * N.pieceCoordinates (t, k) =
      ∑ a : Fin 4, w (a.castLE (by norm_num)) * N.tri t a +
        ∑ j : Fin 3, w ((j.natAdd 4).castLE (by norm_num)) * N.quad t j := by
  let F : Fin (4 + 3 + 3) → ℕ := fun k => w k * N.pieceCoordinates (t, k)
  have h : ∑ o : Fin 3, F (o.natAdd 7) = 0 := sum_eq_zero fun o _ =>
    mul_eq_zero_of_right _ (N.pieceCoordinates_octagon t o)
  refine (Fin.sum_univ_add F).trans ?_
  rw [h, add_zero, Fin.sum_univ_add]
  exact congrArg₂ _ (sum_congr rfl fun a _ => congrArg _ (N.pieceCoordinates_tri t a))
    (sum_congr rfl fun j _ => congrArg _ (N.pieceCoordinates_quad t j))

/-- The points on an edge, counted by pieces and by discs. -/
theorem sum_edgePoints (N : T.NormalSurface) (x : T.Tet × TetrahedronEdge) :
    ∑ k, edgePoints k x.2 * N.pieceCoordinates (x.1, k) = N.edgeWeight (toEdge x) := by
  have h : ∀ (s : TetrahedronEdge), (∀ a : Fin 4, edgePoints (a.castLE (by norm_num)) s =
      if a ∈ (edgeEquiv s).1 then 1 else 0) ∧
      ∀ j : Fin 3, edgePoints ((j.natAdd 4).castLE (by norm_num)) s =
        if j ≠ (edgeEquiv s).parameterIndex then 1 else 0 := by
    decide +kernel
  change _ = N.weightAt x.1 (edgeEquiv x.2)
  rw [GluedTetrahedra.NormalSurface.weightAt, sum_mul_pieceCoordinates]
  simp only [(h x.2).1, (h x.2).2, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, sum_filter]

theorem arcCount_pieceCoordinates (N : T.NormalSurface) (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    arcCount N.pieceCoordinates t a b = faceArcs N.tri N.quad t a b := by
  have h : ∀ a b : Fin 4, a ≠ b →
      (∀ i : Fin 4, i.castLE (by norm_num) ∈ arcTypes a b ↔ i = b) ∧
        ∀ j : Fin 3, (j.natAdd 4).castLE (by norm_num) ∈ arcTypes a b ↔ j = pairType a b := by
    unfold pairType
    decide +kernel
  have h' := sum_mul_pieceCoordinates N t fun k => if k ∈ arcTypes a b then 1 else 0
  simp only [h a b ‹_›, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, sum_ite_eq', mem_univ,
    if_true] at h'
  exact h'

/-- **The Euler characteristic of a normal surface**, given by its discs, is that of its piece
coordinates. -/
theorem eulerCharacteristic_pieceCoordinates (hg : T.HasSamePairings g) (N : T.NormalSurface) :
    eulerCharacteristic g N.pieceCoordinates = N.eulerChar := by
  classical
  have hV : ∑ e : T.Tet × TetrahedronEdge,
      (∑ k, edgePoints k e.2 * N.pieceCoordinates (e.1, k) : ℕ) / (valency g e : ℚ) =
        ∑ e, (N.edgeWeight e : ℚ) := by
    rw [← sum_div_card toEdge toEdge_surjective]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_edgePoints, valency, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [toEdge_eq_iff hg]
  have hE : (∑ t, ∑ a, ∑ b with b ≠ a, arcCount N.pieceCoordinates t a b : ℕ) =
      2 * ∑ f, ∑ c with c ≠ (T.side (f, false)).2,
        faceArcs N.tri N.quad (T.side (f, false)).1 (T.side (f, false)).2 c := by
    rw [← Fintype.sum_prod_type (f := fun z : T.Tet × Fin 4 =>
      ∑ b with b ≠ z.2, arcCount N.pieceCoordinates z.1 z.2 b), ← T.side.sum_comp,
      Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [Fintype.sum_bool, two_mul]
    refine congrArg₂ _ ?_ (sum_congr rfl fun c hc =>
      arcCount_pieceCoordinates N _ (mem_filter.1 hc).2.symm)
    refine (sum_bij (fun c _ => T.perm f c) (fun c hc => ?_)
      (fun _ _ _ _ h => (T.perm f).injective h) (fun c hc => ?_) fun c hc => ?_).symm
    · rw [mem_filter] at hc ⊢
      exact ⟨mem_univ _, fun h => hc.2 ((T.perm f).injective (h.trans (T.perm_apex f).symm))⟩
    · refine ⟨(T.perm f).symm c, mem_filter.2 ⟨mem_univ _, fun h => (mem_filter.1 hc).2 ?_⟩,
        (T.perm f).apply_symm_apply c⟩
      rw [← T.perm_apex f, ← h, Equiv.apply_symm_apply]
    · have h := (mem_filter.1 hc).2
      rw [arcCount_pieceCoordinates, N.matching f c h]
      exact fun e => h ((T.perm f).injective (e.symm.trans (T.perm_apex f).symm))
  have hF : ∑ p, N.pieceCoordinates p = ∑ t, (∑ a, N.tri t a + ∑ j, N.quad t j) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    simpa using sum_mul_pieceCoordinates N t 1
  rw [eulerCharacteristic, hV, hE, hF, GluedTetrahedra.NormalSurface.eulerChar]
  push_cast
  ring

end Published3.NormalSurface
