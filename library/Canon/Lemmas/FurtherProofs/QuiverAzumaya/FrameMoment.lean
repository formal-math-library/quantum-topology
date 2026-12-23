/-
The old arrows of the framed quiver and their algebra.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FamilyHom
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameQuiver

/-!
# The old arrows of the framed quiver

The matrices of the old arrows of the framed quiver satisfy the relations of the quiver without the
new arrows, so its quantised algebra maps to that of the framed quiver.

* `FurtherProofs.QuiverAzumaya.momentProduct_frameQuiver`: the moment matrix at an old vertex is
  the product of the factors of the new arrows and the moment matrix of the old ones.
* `FurtherProofs.QuiverAzumaya.isLocalizedFamily_oldFamily`: the relations of the old arrows.
* `FurtherProofs.QuiverAzumaya.exists_oldHom`: the homomorphism of the algebras, with its values
  on the coordinate functions and on the moment matrices.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
  FurtherTheory.QuiverAzumaya

namespace FurtherProofs.QuiverAzumaya

/-- The exchange relation of two arrows depends on the vertices only through their dimensions and
on which of them are equal. -/
theorem isBraidPair_comp {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
    {V W : Type*} [DecidableEq V] [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    {δ : W → ℕ} {r s r' s' : V} {P : Matrix (Fin (δ (f r))) (Fin (δ (f s))) B}
    {P' : Matrix (Fin (δ (f r'))) (Fin (δ (f s'))) B} (h : IsBraidPair q δ P P') :
    IsBraidPair q (fun v => δ (f v)) P P' := by
  have e : ∀ (q : kˣ) (v w : V), (vertexRMatrix q δ (f v) (f w) : Matrix _ _ B) =
      vertexRMatrix q (fun v => δ (f v)) v w := fun q v w => by
    unfold vertexRMatrix
    by_cases hv : v = w
    · rw [dif_pos hv, dif_pos (congrArg f hv)]
    · rw [dif_neg hv, dif_neg (hf.ne hv)]
  unfold IsBraidPair at h ⊢
  rwa [e, e, e, e] at h

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]

section Family

variable {k : Type*} [CommRing k] {B : Type} [Ring B] [Algebra k B] {c : k}
  {G : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) B}

/-- The factor at the source of an old arrow. -/
theorem sourceFactor_oldFamily (e : Q.I₁) :
    sourceFactor c (oldFamily G) e = sourceFactor c G (toLex (.inl e)) := by
  have h' : (frameQuiver d v₀).s (toLex (.inl e)) = (frameQuiver d v₀).t (toLex (.inl e)) ↔
    Q.s e = Q.t e := Sum.inl_injective.eq_iff
  by_cases h : Q.s e = Q.t e
  · have e' : sourceFactor c G (toLex (.inl e)) = _ := dif_pos (h'.2 h)
    exact (dif_pos h).trans e'.symm
  · have e' : sourceFactor c G (toLex (.inl e)) = _ := dif_neg (mt h'.1 h)
    exact (dif_neg h).trans e'.symm

/-- The factor at the target of an old arrow. -/
theorem targetFactor_oldFamily (e : Q.I₁) :
    targetFactor c (oldFamily G) e = targetFactor c G (toLex (.inl e)) := by
  have h' : (frameQuiver d v₀).s (toLex (.inl e)) = (frameQuiver d v₀).t (toLex (.inl e)) ↔
    Q.s e = Q.t e := Sum.inl_injective.eq_iff
  by_cases h : Q.s e = Q.t e
  · have e' : targetFactor c G (toLex (.inl e)) = _ := dif_pos (h'.2 h)
    exact (dif_pos h).trans e'.symm
  · have e' : targetFactor c G (toLex (.inl e)) = _ := dif_neg (mt h'.1 h)
    exact (dif_neg h).trans e'.symm

variable {Gs : ∀ e, Matrix (Fin (frameDim d v₀ ((frameQuiver d v₀).s e)))
    (Fin (frameDim d v₀ ((frameQuiver d v₀).s e))) B}
  {Gt : ∀ e, Matrix (Fin (frameDim d v₀ ((frameQuiver d v₀).t e)))
    (Fin (frameDim d v₀ ((frameQuiver d v₀).t e))) B}

/-- The moment matrix of an old arrow at an old vertex. -/
theorem arrowMoment_oldFamily (v : Q.I₀) (e : Q.I₁) :
    arrowMoment c (oldFamily G) (fun e => Gs (toLex (.inl e))) (fun e => Gt (toLex (.inl e))) v e =
      arrowMoment c G Gs Gt (Sum.inl v) (toLex (.inl e)) := by
  have hs : (frameQuiver d v₀).s (toLex (.inl e)) = Sum.inl v ↔ Q.s e = v :=
    Sum.inl_injective.eq_iff
  have ht : (frameQuiver d v₀).t (toLex (.inl e)) = Sum.inl v ↔ Q.t e = v :=
    Sum.inl_injective.eq_iff
  by_cases h : Q.s e = v <;> by_cases h' : Q.t e = v
  · have e' : arrowMoment c G Gs Gt (Sum.inl v) (toLex (.inl e)) = _ :=
      (dif_pos (hs.2 h)).trans (dif_pos (ht.2 h'))
    refine ((dif_pos h).trans (dif_pos h')).trans (Eq.trans ?_ e'.symm)
    rw [sourceFactor_oldFamily, targetFactor_oldFamily]
    rfl
  · have e' : arrowMoment c G Gs Gt (Sum.inl v) (toLex (.inl e)) = _ :=
      (dif_pos (hs.2 h)).trans (dif_neg (mt ht.1 h'))
    exact ((dif_pos h).trans (dif_neg h')).trans e'.symm
  · have e' : arrowMoment c G Gs Gt (Sum.inl v) (toLex (.inl e)) = _ :=
      (dif_neg (mt hs.1 h)).trans (dif_pos (ht.2 h'))
    refine ((dif_neg h).trans (dif_pos h')).trans (Eq.trans ?_ e'.symm)
    rw [targetFactor_oldFamily]
    rfl
  · have e' : arrowMoment c G Gs Gt (Sum.inl v) (toLex (.inl e)) = _ :=
      (dif_neg (mt hs.1 h)).trans (dif_neg (mt ht.1 h'))
    exact ((dif_neg h).trans (dif_neg h')).trans e'.symm

variable [LinearOrder Q.I₁] [LinearOrder (Frame d)]

/-- **The matrices of the old arrows** satisfy the relations of the quiver without the new ones. -/
theorem isLocalizedFamily_oldFamily {q : kˣ} (h : IsLocalizedFamily q G Gs Gt) :
    IsLocalizedFamily q (oldFamily G) (fun e => Gs (toLex (.inl e)))
      (fun e => Gt (toLex (.inl e))) where
  loop e he := h.loop (toLex (.inl e)) (congrArg Sum.inl he)
  edge e he := h.edge (toLex (.inl e)) (Sum.inl_injective.ne he)
  braid x y hxy := by
    rcases x with e | e <;> rcases y with f | f
    exacts [isBraidPair_comp Sum.inl_injective (h.braid (.inl (toLex (.inl e)))
        (.inl (toLex (.inl f))) (Sum.Lex.inl_lt_inl_iff.2 hxy)),
      isBraidPair_comp Sum.inl_injective (h.braid (.inl (toLex (.inl e))) (.inr (toLex (.inl f)))
        (Sum.Lex.inl_lt_inl_iff.2 hxy)),
      isBraidPair_comp Sum.inl_injective (h.braid (.inr (toLex (.inl e))) (.inl (toLex (.inl f)))
        (Sum.Lex.inl_lt_inl_iff.2 hxy)),
      isBraidPair_comp Sum.inl_injective (h.braid (.inr (toLex (.inl e))) (.inr (toLex (.inl f)))
        (Sum.Lex.inl_lt_inl_iff.2 hxy))]
  source_mul e := by
    rw [sourceFactor_oldFamily]
    exact h.source_mul (toLex (.inl e))
  mul_source e := by
    rw [sourceFactor_oldFamily]
    exact h.mul_source (toLex (.inl e))
  target_mul e := by
    rw [targetFactor_oldFamily]
    exact h.target_mul (toLex (.inl e))
  mul_target e := by
    rw [targetFactor_oldFamily]
    exact h.mul_target (toLex (.inl e))

variable [Fintype Q.I₀] [Fintype Q.I₁]

omit [DecidableEq Q.I₀] in
/-- The descending list of the arrows begins with the new ones. -/
theorem sort_reverse_frameQuiver : (Finset.univ : Finset (Q.I₁ ⊕ₗ Frame d)).sort.reverse =
    ((Finset.univ : Finset (Frame d)).sort.reverse.map fun o => toLex (.inr o)) ++
      (Finset.univ : Finset Q.I₁).sort.reverse.map fun e => toLex (.inl e) := by
  have hp : (Finset.univ : Finset (Q.I₁ ⊕ₗ Frame d)).sort.reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise
  refine List.Pairwise.eq_of_mem_iff hp (List.pairwise_append.2 ⟨List.pairwise_map.2
    ((List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise).imp fun h =>
      Sum.Lex.inr_lt_inr_iff.2 h), List.pairwise_map.2
    ((List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise).imp fun h =>
      Sum.Lex.inl_lt_inl_iff.2 h), ?_⟩) fun a => ?_
  · intro a ha b hb
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
    exact Sum.Lex.inl_lt_inr _ _
  · obtain ⟨a, rfl⟩ := (toLex (α := Q.I₁ ⊕ Frame d)).surjective a
    rcases a with a | a <;> simp

variable (c G Gs Gt) in
/-- The product of the factors of the new arrows at an old vertex. -/
def frameMoment (v : Q.I₀) : Matrix (Fin (d v)) (Fin (d v)) B :=
  ((Finset.univ : Finset (Frame d)).sort.reverse.map fun o =>
    (arrowMoment c G Gs Gt (Sum.inl v) (frame d v₀ o) : Matrix (Fin (d v)) (Fin (d v)) B)).prod

/-- **The moment matrix at an old vertex** is the product of the factors of the new arrows and the
moment matrix of the old ones. -/
theorem momentProduct_frameQuiver (v : Q.I₀) :
    (momentProduct c G Gs Gt (Sum.inl v) : Matrix (Fin (d v)) (Fin (d v)) B) =
      frameMoment c G Gs Gt v * momentProduct c (oldFamily G) (fun e => Gs (toLex (.inl e)))
        (fun e => Gt (toLex (.inl e))) v := by
  have e : (momentProduct c G Gs Gt (Sum.inl v) : Matrix (Fin (d v)) (Fin (d v)) B) =
      ((Finset.univ : Finset (Q.I₁ ⊕ₗ Frame d)).sort.reverse.map fun e =>
        (arrowMoment c G Gs Gt (Sum.inl v) e : Matrix (Fin (d v)) (Fin (d v)) B)).prod := rfl
  rw [e, sort_reverse_frameQuiver, List.map_append, List.prod_append, List.map_map, List.map_map]
  exact congrArg (fun Z : Matrix (Fin (d v)) (Fin (d v)) B => frameMoment c G Gs Gt v * Z)
    (congrArg List.prod (List.map_congr_left fun e _ => (arrowMoment_oldFamily v e).symm))

end Family

variable [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}

/-- **The algebra of the old arrows** maps to that of the framed quiver. -/
theorem exists_oldHom (v₀ : Q.I₀) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ π : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ]
        DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀),
      (∀ x i j, π (DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j) =
        oldFamily (DetLocalizedQuantumQuiverAlgebra.gen q (frameQuiver d v₀) (frameDim d v₀))
          x i j) ∧
      (∀ x i j, π (frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d x i j)) =
        frobeniusEmbedding (frameQuiver d v₀) (frameDim d v₀) hℓ hℓ1 hq
          (oldFamily (FramedCoordinateRing.gen ℂ (frameQuiver d v₀) (frameDim d v₀)) x i j)) ∧
      ∀ v, (DetLocalizedQuantumQuiverAlgebra.momentMap q (frameQuiver d v₀) (frameDim d v₀)
          (Sum.inl v) : Matrix (Fin (d v)) (Fin (d v)) _) =
        frameMoment ((q : ℂ) - ↑q⁻¹)
          (DetLocalizedQuantumQuiverAlgebra.gen q (frameQuiver d v₀) (frameDim d v₀))
          (fun e => Ring.inverse (sourceFactor ((q : ℂ) - ↑q⁻¹)
            (DetLocalizedQuantumQuiverAlgebra.gen q (frameQuiver d v₀) (frameDim d v₀)) e))
          (fun e => Ring.inverse (targetFactor ((q : ℂ) - ↑q⁻¹)
            (DetLocalizedQuantumQuiverAlgebra.gen q (frameQuiver d v₀) (frameDim d v₀)) e)) v *
        (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map π := by
  obtain ⟨π, hπ, hμ⟩ := exists_algHom_of_isLocalizedFamily (isLocalizedFamily_oldFamily
    (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := frameQuiver d v₀)
      (d := frameDim d v₀)))
  have hπ' : ∀ x i j, π (DetLocalizedQuantumQuiverAlgebra.gen q Q d x i j) =
      oldFamily (DetLocalizedQuantumQuiverAlgebra.gen q (frameQuiver d v₀) (frameDim d v₀))
        x i j := fun x i j => congrFun (congrFun (hπ x) i) j
  obtain ⟨hedge, hloop⟩ := isFramedPowerMap_frobeniusEmbedding Q d hℓ hℓ1 hq
  obtain ⟨hedge', hloop'⟩ :=
    isFramedPowerMap_frobeniusEmbedding (frameQuiver d v₀) (frameDim d v₀) hℓ hℓ1 hq
  refine ⟨π, hπ', fun x i j => ?_, fun v => ?_⟩
  · rcases x with e | e
    · by_cases he : Q.s e = Q.t e
      · obtain ⟨C, f, hC, hv⟩ := hloop (.inl e) he
        obtain ⟨C', f', hC', hv'⟩ := hloop' (.inl (toLex (.inl e))) (congrArg Sum.inl he)
        obtain rfl := hC.eq_reflectionCoeff hℓ1
        obtain rfl := hC'.eq_reflectionCoeff hℓ1
        have hf : π.comp f = f' := reflectionAlgHom_ext fun a b =>
          (congrArg π (hv a b).1).trans ((hπ' (.inl e) _ _).trans (hv' a b).1.symm)
        exact (congrArg π (hv i (Fin.cast (congrArg d he.symm) j)).2).trans
          ((DFunLike.congr_fun hf _).trans (hv' i (Fin.cast (congrArg d he.symm) j)).2.symm)
      · refine (congrArg π (hedge e he i j).1).trans (Eq.trans ?_
          (hedge' (toLex (.inl e)) (Sum.inl_injective.ne he) i j).1.symm)
        rw [map_smul, map_pow, hπ']
        rfl
    · by_cases he : Q.s e = Q.t e
      · obtain ⟨C, f, hC, hv⟩ := hloop (.inr e) he.symm
        obtain ⟨C', f', hC', hv'⟩ := hloop' (.inr (toLex (.inl e))) (congrArg Sum.inl he.symm)
        obtain rfl := hC.eq_reflectionCoeff hℓ1
        obtain rfl := hC'.eq_reflectionCoeff hℓ1
        have hf : π.comp f = f' := reflectionAlgHom_ext fun a b =>
          (congrArg π (hv a b).1).trans ((hπ' (.inr e) _ _).trans (hv' a b).1.symm)
        exact (congrArg π (hv i (Fin.cast (congrArg d he) j)).2).trans
          ((DFunLike.congr_fun hf _).trans (hv' i (Fin.cast (congrArg d he) j)).2.symm)
      · refine (congrArg π (hedge e he j i).2).trans (Eq.trans ?_
          (hedge' (toLex (.inl e)) (Sum.inl_injective.ne he) j i).2.symm)
        rw [map_pow, hπ']
        rfl
  · exact (DetLocalizedQuantumQuiverAlgebra.momentMap_eq q _).trans
      ((momentProduct_frameQuiver v).trans (congrArg _ (hμ v).symm))

end FurtherProofs.QuiverAzumaya

end
