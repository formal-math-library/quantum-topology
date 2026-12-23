import Canon.Lemmas.StringNet.GappedBoundary.PlaquetteTerm

/-!
# The abstract plaquette projectors and the terms of the lattice model

`TensorCat.GappedBoundary.plaquetteProjector` makes a projector out of any operators `J s` given for
the colourings `s` of the plaquettes by objects.  For the operators that insert the loops of a
colouring into the lattice model with boundary it is the term `B_p` of the model.

## Main results

* `plaquetteProjector_apply`: the two agree on the states that all vertex terms fix.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory TensorCat StringNet StringNet.SurfaceLattice
open TensorCat.GappedBoundary
open scoped TensorProduct

namespace Published3.Links.PlaquetteProjector

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} {L : SurfaceLattice V W E} [Fintype E] [Fintype W]
  [DecidableEq E] [DecidableEq W] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

/-- After the term of a bulk vertex the labels match at this vertex too. -/
theorem vertexTerm_mul_matchOperator (v : V) (act : V → Prop) (actB : W → Prop) :
    L.vertexTerm k C M v * L.matchOperator k C M act actB =
      L.matchOperator k C M (fun u => u = v ∨ act u) actB := by
  classical
  rw [matchOperator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [vertexTerm, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.sum_eq_single l.1]
  · rw [matchTerm, siteMap_mul]
    refine congr (congr (congr (congrArg (L.siteMap k C M) ?_) ?_) ?_) ?_
    · exact funext fun e => (isIdempotentElem_relabel (l.1 e)).eq
    · exact one_mul _
    · funext u
      rcases eq_or_ne u v with rfl | h
      · by_cases hu : act u <;> simp [hu, single_comp_proj_mul]
      · simp [h]
    · exact one_mul _
  · intro l' _ h
    obtain ⟨e, he⟩ := Function.ne_iff.1 h
    rw [matchTerm, siteMap_mul]
    exact siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by simp [relabel_mul, he.symm])
  · simp

/-- After the term of a boundary vertex the labels match at this vertex too. -/
theorem boundaryVertexTerm_mul_matchOperator (w : W) (act : V → Prop) (actB : W → Prop) :
    L.boundaryVertexTerm k C M w * L.matchOperator k C M act actB =
      L.matchOperator k C M act fun u => u = w ∨ actB u := by
  classical
  rw [matchOperator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [boundaryVertexTerm, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.sum_eq_single l]
  · rw [matchTerm, siteMap_mul]
    refine congr (congr (congr (congrArg (L.siteMap k C M) ?_) ?_) ?_) ?_
    · exact funext fun e => (isIdempotentElem_relabel (l.1 e)).eq
    · exact funext fun e => (isIdempotentElem_relabel (l.2 e)).eq
    · exact one_mul _
    · funext u
      rcases eq_or_ne u w with rfl | h
      · by_cases hu : actB u <;> simp [hu, single_comp_proj_mul]
      · simp [h]
  · intro l' _ h
    rw [matchTerm, siteMap_mul]
    by_cases h₁ : l'.1 = l.1
    · obtain ⟨e, he⟩ := Function.ne_iff.1 fun h₂ => h (Prod.ext h₁ h₂)
      exact siteMap_eq_zero_of_boundaryEdge _ _ _ _ (w := e) (by simp [relabel_mul, he.symm])
    · obtain ⟨e, he⟩ := Function.ne_iff.1 h₁
      exact siteMap_eq_zero_of_edge _ _ _ _ (e := e) (by simp [relabel_mul, he.symm])
  · simp

/-- Asking nothing of the vertices is the identity. -/
theorem matchOperator_false :
    L.matchOperator k C M (fun _ => False) (fun _ => False) = 1 := by
  have hE := MultilinearMap.map_sum (PiTensorProduct.mapMultilinear k
    (fun _ : E => SimpleClass C → k) fun _ => SimpleClass C → k) fun _ y => relabel k y y
  have hW := MultilinearMap.map_sum (PiTensorProduct.mapMultilinear k
    (fun _ : W => SimpleClass M → k) fun _ => SimpleClass M → k) fun _ y => relabel k y y
  simp only [sum_relabel, PiTensorProduct.mapMultilinear_apply] at hE hW
  let B : Module.End k (⨂[k] _ : E, (SimpleClass C → k)) →
      Module.End k (⨂[k] _ : W, (SimpleClass M → k)) → Module.End k (L.Space k C M) :=
    fun A A' => TensorProduct.map (TensorProduct.map A A')
      (TensorProduct.map (PiTensorProduct.map 1) (PiTensorProduct.map 1))
  have h : ∀ l, L.matchTerm k C M (fun _ => False) (fun _ => False) l =
      B (PiTensorProduct.map fun e => relabel k (l.1 e) (l.1 e))
        (PiTensorProduct.map fun w => relabel k (l.2 w) (l.2 w)) := fun l => by
    simp only [matchTerm, if_false]
    rfl
  have h₁ : ∀ A, ∑ m : W → SimpleClass M,
      B A (PiTensorProduct.map fun w => relabel k (m w) (m w)) = B A (PiTensorProduct.map 1) :=
    fun A => (map_sum (AddMonoidHom.mk' (B A) fun x y => by
      simp only [B, TensorProduct.map_add_left, TensorProduct.map_add_right]; rfl) _ _).symm.trans
        (congrArg (B A) hW.symm)
  have h₂ : ∀ A, ∑ l : E → SimpleClass C,
      B (PiTensorProduct.map fun e => relabel k (l e) (l e)) A = B (PiTensorProduct.map 1) A :=
    fun A => (map_sum (AddMonoidHom.mk' (B · A) fun x y => by
      simp only [B, TensorProduct.map_add_left]; rfl) _ _).symm.trans (congrArg (B · A) hE.symm)
  rw [matchOperator, Fintype.sum_prod_type]
  simp only [h, h₁, h₂]
  simp only [B, Module.End.one_eq_id, Pi.one_def, PiTensorProduct.map_id, TensorProduct.map_id]
  rfl

/-- In a state that all vertex terms fix the labels match at every vertex. -/
theorem matchOperator_apply_of_fixed {ψ : L.Space k C M} (hv : ∀ v, L.vertexTerm k C M v ψ = ψ)
    (hw : ∀ w, L.boundaryVertexTerm k C M w ψ = ψ) :
    L.matchOperator k C M (fun _ => True) (fun _ => True) ψ = ψ := by
  classical
  have := L.finite_vertex
  let _ := Fintype.ofFinite V
  have key : ∀ (s : Finset V) (t : Finset W),
      L.matchOperator k C M (· ∈ s) (· ∈ t) ψ = ψ := fun s t => by
    induction s using Finset.induction_on with
    | empty =>
      induction t using Finset.induction_on with
      | empty => simp [matchOperator_false]
      | insert w t _ ih =>
        have h := LinearMap.congr_fun
          (boundaryVertexTerm_mul_matchOperator (k := k) (M := M) (L := L) w (· ∈ (∅ : Finset V))
            (· ∈ t)) ψ
        rw [Module.End.mul_apply, ih, hw] at h
        simpa using h.symm
    | insert v s _ ih =>
      have h := LinearMap.congr_fun
        (vertexTerm_mul_matchOperator (k := k) (M := M) (L := L) v (· ∈ s) (· ∈ t)) ψ
      rw [Module.End.mul_apply, ih, hv] at h
      simpa using h.symm
  simpa using key Finset.univ Finset.univ

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [IsModuleCategory k C M] [IsSemisimple M]

/-- For the operators that insert the loops of a colouring into the lattice model,
`TensorCat.GappedBoundary.plaquetteProjector` is the term `B_p` of the model after the projection
onto the states whose labels match at all vertices. -/
theorem plaquetteProjector_eq_mul (p : L.Plaquette) :
    plaquetteProjector k (fun s => L.colourOperator k C M s (fun _ => True) fun _ => True) p =
      L.plaquetteTerm k C M p * L.matchOperator k C M (fun _ => True) fun _ => True := by
  have h : ∀ X, L.plaquetteLoop k C M p X * L.matchOperator k C M (fun _ => True) (fun _ => True) =
      L.colourOperator k C M (L.onePlaquette p X) (fun _ => True) fun _ => True := fun X => by
    rw [plaquetteLoop_eq_onePlaquette, colourOperator_mul_matchOperator
      (L.trivialOutside_onePlaquette p X (fun _ => id) fun _ => id)]
    simp only [or_true]
  rw [plaquetteTerm_eq_loopProjector, plaquetteProjector, loopProjector, loopProjector,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, smul_mul_assoc, Finset.sum_mul]
  simp only [smul_mul_assoc, h]

/-- On the states that all vertex terms fix, `TensorCat.GappedBoundary.plaquetteProjector`, for the
operators that insert the loops of a colouring into the lattice model, is the term
`StringNet.SurfaceLattice.plaquetteTerm` of the model. -/
theorem plaquetteProjector_apply (p : L.Plaquette) {ψ : L.Space k C M}
    (hv : ∀ v, L.vertexTerm k C M v ψ = ψ) (hw : ∀ w, L.boundaryVertexTerm k C M w ψ = ψ) :
    plaquetteProjector k (fun s => L.colourOperator k C M s (fun _ => True) fun _ => True) p ψ =
      L.plaquetteTerm k C M p ψ := by
  rw [plaquetteProjector_eq_mul, Module.End.mul_apply, matchOperator_apply_of_fixed hv hw]

end Published3.Links.PlaquetteProjector
