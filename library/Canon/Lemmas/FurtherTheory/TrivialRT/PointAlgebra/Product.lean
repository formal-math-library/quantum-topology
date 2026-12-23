import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Operator

/-!
# Products of point insertions on a surface

A central element of the algebra of a surface that acts at an edge of one factor of a product of
state spaces acts at this edge of the disjoint union.  So the product of two point insertions on a
surface, each given by a central element at an edge, is given by the product of these elements.

## Main results

* `FurtherTheory.EulerRT.centralOp_tmul_left`, `FurtherTheory.EulerRT.centralOp_tmul_right`: the
  action on products of states.
* `FurtherTheory.EulerRT.pointInsertion_mul`: products of point insertions.
-/

universe u

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Ribbonisation
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.EulerRT

section Label

variable {n : ℕ} {D : DefectData.{u} n} {X Y : DefectObj D} {s : Finset ℕ}

/-- The labels of the first part of a disjoint union. -/
theorem label_tensor_left (hs : s ∈ X.complex.faces) :
    (X.tensor Y).complex.label (s.image (Nat.bit false)) = X.complex.label s := by
  have h := (Sub.union_left (X.complex.map (2 * ·)) (Y.complex.map (2 * · + 1))).label_eq _
    ((mem_faces_map (injOn_two_mul _)).2 ⟨s, hs, rfl⟩)
  rw [label_map_image (injOn_two_mul _) (subset_vertexFinset hs)] at h
  rw [Nat.bit_false]
  exact h

/-- The labels of the second part of a disjoint union. -/
theorem label_tensor_right (hs : s ∈ Y.complex.faces) :
    (X.tensor Y).complex.label (s.image (Nat.bit true)) = Y.complex.label s := by
  have h := (Sub.union_right_of_disjoint (disjoint_map_two X.complex Y.complex)).label_eq _
    ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨s, hs, rfl⟩)
  rw [label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset hs)] at h
  rw [Nat.bit_true]
  exact h

end Label

theorem bit_injective (b : Bool) : Function.Injective (Nat.bit b) := by
  cases b
  · rw [Nat.bit_false]
    exact fun x y h => by simpa using h
  · rw [Nat.bit_true]
    exact fun x y h => by simpa using h

theorem image_bit_ne {s t : Finset ℕ} (hs : s.Nonempty) :
    s.image (Nat.bit false) ≠ t.image (Nat.bit true) := fun h => by
  obtain ⟨v, hv⟩ := hs
  obtain ⟨w, -, hw⟩ := mem_image.1 (h ▸ mem_image_of_mem (Nat.bit false) hv)
  simp only [Nat.bit_false, Nat.bit_true] at hw
  omega

variable {k : Type u} [Field k] (z : ∀ σ : SurfaceLabel k, Subalgebra.center k σ.carrier)

section Agree

variable {P P' : Type (u + 1)} {M : StratifiedComplex (trivialRTLabels k P) 1}
  {M' : StratifiedComplex (trivialRTLabels k P') 1} {f : ℕ → ℕ} {μ : EndFraming M}
  {a : EndColouring M} {μ' : EndFraming M'} {a' : EndColouring M'}

/-- An edge of a surface is not empty. -/
theorem nonempty_cell (s : SurfaceCell M) : s.cell.Nonempty :=
  card_pos.1 (by have := s.card_eq; omega)

theorem cell_mem_faces (s : SurfaceCell M) : s.cell ∈ M.faces :=
  mem_faces.2 (Option.isSome_of_eq_some s.label_eq)

/-- Edges of surfaces at simplices with the same label. -/
theorem label_eq_label {s : SurfaceCell M} {s' : SurfaceCell M'}
    (h : M'.label s'.cell = some ⟨2, s.label⟩) : s'.label = s.label :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj (s'.label_eq.symm.trans h))).2

open Classical in
/-- Indices that agree along a map of vertices still do when those at an edge and at its image are
changed to the same index. -/
theorem agreeAlong_update (hf : Function.Injective f) (h : AgreeAlong f μ a μ' a')
    {s : SurfaceCell M} {s' : SurfaceCell M'} (hs : s'.cell = s.cell.image f)
    {v : Fin s.label.rank} {v' : Fin s'.label.rank} (hv : (v' : ℕ) = v) :
    AgreeAlong f μ (Function.update a.1 s v, a.2) μ' (Function.update a'.1 s' v', a'.2) := by
  refine ⟨fun t t' ht => ?_, h.2⟩
  by_cases hts : t = s
  · subst hts
    obtain rfl : t' = s' := SurfaceCell.ext_cell (ht.trans hs.symm)
    simpa using hv
  · have : t' ≠ s' := fun h' => hts (SurfaceCell.ext_cell (image_injective hf
      (by rw [← ht, ← hs, h'])))
    simpa [hts, this] using h.1 t t' ht

open Classical in
/-- Indices that agree along a map of vertices still do when one away from its image is changed. -/
theorem agreeAlong_update_of_ne (h : AgreeAlong f μ a μ' a') {s' : SurfaceCell M'}
    (hs : ∀ s : SurfaceCell M, s'.cell ≠ s.cell.image f) (v' : Fin s'.label.rank) :
    AgreeAlong f μ a μ' (Function.update a'.1 s' v', a'.2) := by
  refine ⟨fun t t' ht => ?_, h.2⟩
  have : t' ≠ s' := fun h' => hs t (h' ▸ ht)
  simpa [this] using h.1 t t' ht

open Classical in
/-- Multiplication at an edge and at its image, for functions that are proportional along these
edges. -/
theorem mulEdge_eq_mul {s : SurfaceCell M} {s' : SurfaceCell M'} (hl : s'.label = s.label)
    (ha : (a'.1 s' : ℕ) = a.1 s) {g : EndColouring M → k} {g' : EndColouring M' → k} {r : k}
    (hg : ∀ (v : Fin s.label.rank) (v' : Fin s'.label.rank), (v' : ℕ) = v →
      g' (Function.update a'.1 s' v', a'.2) = g (Function.update a.1 s v, a.2) * r) :
    mulEdge s' (z s'.label) g' a' = mulEdge s (z s.label) g a * r := by
  have hcoord : ∀ {σ τ : SurfaceLabel k} (_ : σ = τ) (i j : ℕ),
      σ.coord i (z σ * σ.vec j) = τ.coord i (z τ * τ.vec j) := by
    rintro σ _ rfl i j
    rfl
  rw [mulEdge_apply, mulEdge_apply, sum_mul]
  have hr : s'.label.rank = s.label.rank := by rw [hl]
  refine Fintype.sum_equiv (finCongr hr) _ _ fun v => ?_
  rw [hg (finCongr hr v) v rfl, mul_assoc, hcoord hl, ha]
  rfl

end Agree

variable {Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
  {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    Z.obj X →ₗ[k] (EndColouring X.complex → k)} (hZ : IsEulerRTTheory Z ι)

/-- A central element that acts at an edge of the first factor. -/
theorem centralOp_tmul_left {X Y : DefectObj (eulerRTData k)} {s : SurfaceCell X.complex}
    {s' : SurfaceCell (X.tensor Y).complex} (hs : s'.cell = s.cell.image (Nat.bit false))
    (x : Z.obj X) (y : Z.obj Y) :
    (Functor.LaxMonoidal.μ Z X Y).hom (centralOp hZ s z x ⊗ₜ y) =
      centralOp hZ s' z ((Functor.LaxMonoidal.μ Z X Y).hom (x ⊗ₜ y)) := by
  classical
  obtain ⟨μ⟩ := nonempty_endFraming X
  obtain ⟨ν⟩ := nonempty_endFraming Y
  obtain ⟨ρ, hρ⟩ := exists_agreeAlong μ ν
  refine hZ.1 (X.tensor Y) ρ (funext fun c => ?_)
  obtain ⟨a, b, ha, hb⟩ := hρ c
  refine (hZ.2.2.2 _ _ _ _ _ a b c ha hb _ y).trans (Eq.symm ?_)
  rw [apply_centralOp, apply_centralOp]
  refine mulEdge_eq_mul z (label_eq_label (hs ▸ (label_tensor_left (cell_mem_faces s)).trans
    s.label_eq)) (ha.1 s s' hs) fun v v' hv => hZ.2.2.2 _ _ _ _ _ _ b _
      (agreeAlong_update (bit_injective _) ha hs hv)
        (agreeAlong_update_of_ne hb (fun t ht => ?_) _) x y
  exact image_bit_ne (nonempty_cell s) (hs.symm.trans ht)

/-- A central element that acts at an edge of the second factor. -/
theorem centralOp_tmul_right {X Y : DefectObj (eulerRTData k)} {s : SurfaceCell Y.complex}
    {s' : SurfaceCell (X.tensor Y).complex} (hs : s'.cell = s.cell.image (Nat.bit true))
    (x : Z.obj X) (y : Z.obj Y) :
    (Functor.LaxMonoidal.μ Z X Y).hom (x ⊗ₜ centralOp hZ s z y) =
      centralOp hZ s' z ((Functor.LaxMonoidal.μ Z X Y).hom (x ⊗ₜ y)) := by
  classical
  obtain ⟨μ⟩ := nonempty_endFraming X
  obtain ⟨ν⟩ := nonempty_endFraming Y
  obtain ⟨ρ, hρ⟩ := exists_agreeAlong μ ν
  refine hZ.1 (X.tensor Y) ρ (funext fun c => ?_)
  obtain ⟨a, b, ha, hb⟩ := hρ c
  refine (hZ.2.2.2 _ _ _ _ _ a b c ha hb x _).trans ((mul_comm _ _).trans (Eq.symm ?_))
  rw [apply_centralOp, apply_centralOp]
  refine mulEdge_eq_mul z (label_eq_label (hs ▸ (label_tensor_right (cell_mem_faces s)).trans
    s.label_eq)) (hb.1 s s' hs) fun v v' hv => (hZ.2.2.2 _ _ _ _ _ a _ _
      (agreeAlong_update_of_ne ha (fun t ht => ?_) _)
        (agreeAlong_update (bit_injective _) hb hs hv) x y).trans (mul_comm _ _)
  exact image_bit_ne (nonempty_cell t) (ht.symm.trans hs)

section Triangle

variable {M N : DefectObj (eulerRTData k)} (W : DefectBordism M N)

theorem exists_triangle {O : DefectObj (eulerRTData k)} {f : ℕ → ℕ}
    (hf : Set.InjOn f O.complex.vertices)
    (hl : ∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s)
    (s : SurfaceCell O.complex) (h : s.cell.image f ∈
      (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces) :
    ∃ t : SurfaceCell W.complex, s.cell.image f ⊆ t.cell := by
  refine (existsUnique_of_mem (P := PEmpty) W.isDecorated.hasFacets ?_
    ((hl _ (cell_mem_faces s)).trans s.label_eq) h).exists
  rw [card_image_of_injOn (hf.mono fun v hv => mem_vertices_of_mem (cell_mem_faces s) hv)]
  exact Nat.add_right_cancel s.card_eq

/-- There is a triangle at an edge in which a surface meets the incoming end. -/
theorem exists_triangle_in (s : SurfaceCell M.complex) :
    ∃ t : SurfaceCell W.complex, s.cell.image W.inMap ⊆ t.cell :=
  exists_triangle W W.injOn_in W.label_in s (.inl ⟨_, cell_mem_faces s, rfl⟩)

/-- There is a triangle at an edge in which a surface meets the outgoing end. -/
theorem exists_triangle_out (s : SurfaceCell N.complex) :
    ∃ t : SurfaceCell W.complex, s.cell.image W.outMap ⊆ t.cell :=
  exists_triangle W W.injOn_out W.label_out s (.inr ⟨_, cell_mem_faces s, rfl⟩)

end Triangle

section Tensor

variable {S : DefectObj (eulerRTData k)} {W : DefectBordism (S.tensor S) S}
  (hW : ∀ t t' : SurfaceCell W.complex, SurfaceJoined W.complex ∅ t t') (s : SurfaceCell S.complex)

include hW in
/-- A bordism with connected surfaces takes the action at any edge to that at any other. -/
theorem map_centralOp_of_joined (s' : SurfaceCell (S.tensor S).complex) (v : Z.obj (S.tensor S)) :
    (Z.map W.toHom).hom (centralOp hZ s' z v) = centralOp hZ s z ((Z.map W.toHom).hom v) := by
  obtain ⟨t, ht⟩ := exists_triangle_in W s'
  obtain ⟨t', ht'⟩ := exists_triangle_out W s
  exact map_centralOp hZ ht ht' (hW t t') z v

include hW in
/-- A central element that acts on the first of two states. -/
theorem map_centralOp_tmul (v w : Z.obj S) :
    (Z.map W.toHom).hom ((Functor.LaxMonoidal.μ Z S S).hom (centralOp hZ s z v ⊗ₜ w)) =
      centralOp hZ s z ((Z.map W.toHom).hom ((Functor.LaxMonoidal.μ Z S S).hom (v ⊗ₜ w))) := by
  rw [centralOp_tmul_left _ hZ (s' := .mk (s.cell.image (Nat.bit false)) s.label
    ((label_tensor_left (cell_mem_faces s)).trans s.label_eq)
    ((congrArg (· + 1) (card_image_of_injective _ (bit_injective false))).trans s.card_eq)) rfl]
  exact map_centralOp_of_joined z hZ hW s _ _

include hW in
/-- A central element that acts on the second of two states. -/
theorem map_tmul_centralOp (v w : Z.obj S) :
    (Z.map W.toHom).hom ((Functor.LaxMonoidal.μ Z S S).hom (v ⊗ₜ centralOp hZ s z w)) =
      centralOp hZ s z ((Z.map W.toHom).hom ((Functor.LaxMonoidal.μ Z S S).hom (v ⊗ₜ w))) := by
  rw [centralOp_tmul_right _ hZ (s' := .mk (s.cell.image (Nat.bit true)) s.label
    ((label_tensor_right (cell_mem_faces s)).trans s.label_eq)
    ((congrArg (· + 1) (card_image_of_injective _ (bit_injective true))).trans s.card_eq)) rfl]
  exact map_centralOp_of_joined z hZ hW s _ _

/-- Two central elements that act one after the other. -/
theorem pointInsertion_pointInsertion (β : Z.obj S) (a b : Subalgebra.center k s.label.carrier) :
    pointInsertion hZ s (pointInsertion hZ s β b) a = pointInsertion hZ s β (a * b) := by
  classical
  have h := Pi.single_mul (α := fun σ : SurfaceLabel k => Subalgebra.center k σ.carrier)
    s.label a b
  simp only [pointInsertion_eq]
  rw [h, map_mul (centralOp hZ s)]
  rfl

include hW in
/-- **Products of point insertions.**  Let the surfaces of `W` be connected, and let `W` take the
state `β` and itself to `β`.  Then it takes the states that two central elements make of `β` to that
of their product. -/
theorem pointInsertion_mul {β : Z.obj S}
    (hβ : (Z.map W.toHom).hom ((Functor.LaxMonoidal.μ Z S S).hom (β ⊗ₜ β)) = β)
    (a b : Subalgebra.center k s.label.carrier) :
    pointInsertion hZ s β (a * b) = (Z.map W.toHom).hom ((Functor.LaxMonoidal.μ Z S S).hom
      (pointInsertion hZ s β a ⊗ₜ pointInsertion hZ s β b)) := by
  refine (pointInsertion_pointInsertion hZ s β a b).symm.trans (Eq.symm ?_)
  refine (map_centralOp_tmul _ hZ hW s β _).trans (congrArg (centralOp hZ s _) ?_)
  exact (map_tmul_centralOp _ hZ hW s β β).trans (congrArg (centralOp hZ s _) hβ)

end Tensor

end FurtherTheory.EulerRT
