import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Words
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Closure

/-!
# The rotation of the operators between words

The rotation of the fibres permutes the variables of the unfolded datum. It carries operators
between words to operators between the rotated words, and a word of fibres has the same operators
as its rotation.

* `FurtherTheorems.CanonicalBasis.rotate`: the rotation of the operators.
* `FurtherTheorems.CanonicalBasis.rotate_mem_gradedOperators`.
-/

open MvPolynomial

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ}

/-- The entry product of a word as a product over all pairs of variables. -/
theorem entryProduct_eq_prod (w : Word ν) :
    entryProduct C ν w Polynomial.X = ∏ x : Var ν, ∏ y : Var ν, if place w y < place w x then
      (Polynomial.X + Polynomial.C (X y - X x)) ^ arrows C x.1 y.1 else 1 := by
  rw [entryProduct_eq_lineProduct, lineProduct, entries, Finset.prod_filter,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
  by_cases hp : place w y < place w x
  · by_cases hxy : x.1 < y.1
    · simp [hp, hxy]
    · simp [hp, hxy, arrows_eq_zero C hxy]
  · simp [hp]

/-- A permutation of the variables that keeps the order of the joined ones in a word. -/
theorem map_rename_entryProduct_perm {π : Equiv.Perm (Var ν)}
    (ha : ∀ x y, arrows C (π x).1 (π y).1 = arrows C x.1 y.1) {u v : Word ν}
    (h : ∀ x y, arrows C x.1 y.1 ≠ 0 →
      (place v (π y) < place v (π x) ↔ place u y < place u x)) :
    (entryProduct C ν u Polynomial.X).map (rename (R := ℝ) π).toRingHom =
      entryProduct C ν v Polynomial.X := by
  rw [entryProduct_eq_prod, entryProduct_eq_prod, Polynomial.map_prod]
  refine Fintype.prod_equiv π _ _ fun x => ?_
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv π _ _ fun y => ?_
  rw [ha]
  by_cases h0 : arrows C x.1 y.1 = 0
  · simp [h0]
  · rw [if_congr (h x y h0) rfl rfl]
    split_ifs <;> simp

omit [Fintype I] [LinearOrder I] in
variable (ν) in
/-- The action of the permutations of the variables on the operators. -/
noncomputable def permOperators :
    Equiv.Perm (Var ν) →* (Module.End ℝ (Pol ν) ≃ₐ[ℝ] Module.End ℝ (Pol ν)) where
  toFun π := (renameEquiv ℝ π).toLinearEquiv.conjAlgEquiv ℝ
  map_one' := AlgEquiv.ext fun f => LinearMap.ext fun p => by
    change rename id (f (rename id p)) = f p
    rw [rename_id_apply, rename_id_apply]
  map_mul' π π' := AlgEquiv.ext fun f => LinearMap.ext fun p => by
    change rename (π ∘ π') (f (rename (π'.symm ∘ π.symm) p)) =
      rename π (rename π' (f (rename π'.symm (rename π.symm p))))
    rw [rename_rename, rename_rename]

omit [Fintype I] [LinearOrder I] in
theorem permOperators_apply (π : Equiv.Perm (Var ν)) (f : Module.End ℝ (Pol ν)) (p : Pol ν) :
    permOperators ν π f p = rename π (f (rename π.symm p)) := rfl

/-- A permutation of the variables that keeps the symmetric polynomials and the entry products of
two words keeps the operators between them. -/
theorem permOperators_mem_gradedOperators (hC : ∀ i, C.pairing i i = 2) {π : Equiv.Perm (Var ν)}
    (hπ : ∀ s ∈ symmetricPart ν, rename π.symm s ∈ symmetricPart ν) {u v u' v' : Word ν}
    (hu : (entryProduct C ν u Polynomial.X).map (rename (R := ℝ) π).toRingHom =
      entryProduct C ν u' Polynomial.X)
    (hv : (entryProduct C ν v Polynomial.X).map (rename (R := ℝ) π).toRingHom =
      entryProduct C ν v' Polynomial.X) {N : ℤ} {f : Module.End ℝ (Pol ν)}
    (hf : f ∈ gradedOperators C ν u v N) : permOperators ν π f ∈ gradedOperators C ν u' v' N := by
  have hroots : ∀ {w w' : Word ν}, (entryProduct C ν w Polynomial.X).map
      (rename (R := ℝ) π).toRingHom = entryProduct C ν w' Polynomial.X →
        entryRoots C ν w' = rename π (entryRoots C ν w) := fun h => by
    rw [entryRoots, ← h, Polynomial.coeff_map]
    rfl
  have hdeg : ∀ {w w' : Word ν}, (entryProduct C ν w Polynomial.X).map
      (rename (R := ℝ) π).toRingHom = entryProduct C ν w' Polynomial.X →
        (entryProduct C ν w' Polynomial.X).natDegree =
          (entryProduct C ν w Polynomial.X).natDegree := fun h => by
      rw [← h]
      exact Polynomial.natDegree_map_eq_of_injective (f := (rename (R := ℝ) π).toRingHom)
        (rename_injective _ π.injective) _
  have hinv : ∀ p : Pol ν, rename π (rename π.symm p) = p := fun p => by
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  obtain ⟨hlin, hdvd⟩ := (mem_operators_iff C hC).1 hf.1
  refine ⟨(mem_operators_iff C hC).2 ⟨fun s hs g => ?_, fun g => ?_⟩, fun n p hp => ?_⟩
  · rw [permOperators_apply, map_mul, hlin _ (hπ s hs), map_mul, hinv, permOperators_apply]
  · have h := map_dvd (rename (R := ℝ) π) (hdvd (rename π.symm g))
    rw [hroots hu, hroots hv, permOperators_apply, map_mul, rename_rename, Equiv.symm_comp_self,
      rename_id_apply]
    exact h
  · have h := hf.2 n _ (hp.rename_isHomogeneous (f := π.symm))
    refine (iSup₂_le fun l hl q hq => ?_ : _ ≤ Submodule.comap (rename (R := ℝ) π).toLinearMap
      (⨆ (l : ℕ) (_ : operatorDegree C ν u' v' ((l : ℤ) - n) = N),
        MvPolynomial.homogeneousSubmodule (Var ν) ℝ l)) h
    refine Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem ?_ (hq.rename_isHomogeneous))
    rw [← hl, operatorDegree, operatorDegree, hdeg hu, hdeg hv]

end QuantumGroup.PositivityRoute

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup QuantumGroup.PositivityRoute

variable {I : Type} [LinearOrder I] (C : CartanDatum I) (ν : I → ℕ)

/-- The rotation of the variables. -/
def rotateVar : Equiv.Perm (Var (foldWeight C ν)) where
  toFun x := ⟨rotation C x.1, x.2⟩
  invFun x := ⟨(rotation C).symm x.1, x.2⟩
  left_inv := fun ⟨⟨i, s⟩, r⟩ => congrArg (fun t => (⟨⟨i, t⟩, r⟩ : Var (foldWeight C ν)))
    ((finRotate _).symm_apply_apply s)
  right_inv := fun ⟨⟨i, s⟩, r⟩ => congrArg (fun t => (⟨⟨i, t⟩, r⟩ : Var (foldWeight C ν)))
    ((finRotate _).apply_symm_apply s)

variable {ν}

/-- The rotation of a word. -/
def rotateWord (u : Word (foldWeight C ν)) : Word (foldWeight C ν) :=
  ⟨u.1.map (rotation C), fun x => by
    rw [← (rotation C).apply_symm_apply x, List.count_map_of_injective _ _ (rotation C).injective,
      u.2]
    rfl⟩

variable [Fintype I]

/-- The places of the rotated variables in the rotated word. -/
theorem place_rotateWord (u : Word (foldWeight C ν)) (x : Var (foldWeight C ν)) :
    place (rotateWord C u) (rotateVar C ν x) = place u x := by
  refine Fin.ext ((place_eq (rotateWord C u) (fun y => place u ((rotateVar C ν).symm y))
    (fun y => ?_) (fun i r r' h => place_lt_place u h) _).trans (by rw [Equiv.symm_apply_apply]))
  obtain ⟨x, rfl⟩ := (rotateVar C ν).surjective y
  rw [Equiv.symm_apply_apply, rotateWord, List.getElem?_map, List.getElem?_eq_getElem
    (lt_of_lt_of_eq (place u x).2 (length_word u).symm), getElem_place]
  rfl

omit [Fintype I] in
/-- The arrows do not change under the rotation. -/
theorem arrows_rotation (x y : FoldVertex C) :
    arrows (unfold C) (rotation C x) (rotation C y) = arrows (unfold C) x y := by
  rw [arrows, arrows, pairing_unfold_rotation]
  by_cases h : x.vertex = y.vertex
  · by_cases hxy : x = y
    · simp [hxy]
    · simp [pairing_unfold_of_vertex_eq C h hxy]
  · exact if_congr ((foldVertex_lt_iff C (x := rotation C x) (y := rotation C y) h).trans
      (foldVertex_lt_iff C h).symm) rfl rfl

omit [Fintype I] in
/-- Joined vertices are not orthogonal. -/
theorem pairing_ne_zero_of_arrows_ne_zero {x y : FoldVertex C} (h : arrows (unfold C) x y ≠ 0) :
    (unfold C).pairing x y ≠ 0 := fun e => h (by simp [arrows, e])

variable (ν) in
/-- The rotation of the operators. -/
noncomputable abbrev rotate :
    Module.End ℝ (Pol (foldWeight C ν)) ≃ₐ[ℝ] Module.End ℝ (Pol (foldWeight C ν)) :=
  permOperators _ (rotateVar C ν)

omit [LinearOrder I] [Fintype I] in
/-- The rotation keeps the symmetric polynomials. -/
theorem rename_rotateVar_symm_mem (s : Pol (foldWeight C ν)) (hs : s ∈ symmetricPart _) :
    rename (rotateVar C ν).symm s ∈ symmetricPart _ := fun σ => by
  rw [rename_rename]
  conv_rhs => rw [← hs fun x => σ ((rotation C).symm x), rename_rename]
  rfl

/-- The entries of a rotated word. -/
theorem map_rename_entryProduct_rotateWord (u : Word (foldWeight C ν)) :
    (entryProduct (unfold C) _ u Polynomial.X).map (rename (R := ℝ) (rotateVar C ν)).toRingHom =
      entryProduct (unfold C) _ (rotateWord C u) Polynomial.X :=
  map_rename_entryProduct_perm _ (fun x y => arrows_rotation C x.1 y.1) fun x y _ => by
    rw [place_rotateWord, place_rotateWord]

/-- The rotation takes operators to operators between the rotated words. -/
theorem rotate_mem_gradedOperators {u v : Word (foldWeight C ν)} {N : ℤ}
    {f : Module.End ℝ (Pol (foldWeight C ν))} (hf : f ∈ gradedOperators (unfold C) _ u v N) :
    rotate C ν f ∈ gradedOperators (unfold C) _ (rotateWord C u) (rotateWord C v) N :=
  permOperators_mem_gradedOperators (unfold C) (pairing_unfold_self C)
    (rename_rotateVar_symm_mem C) (map_rename_entryProduct_rotateWord C u)
    (map_rename_entryProduct_rotateWord C v) hf

/-- The rotation keeps the order of variables that are not orthogonal in a word of fibres. -/
theorem place_rotateVar_lt_iff (w : Word ν) {x y : Var (foldWeight C ν)}
    (h : (unfold C).pairing x.1 y.1 ≠ 0) :
    place (foldWord C w) (rotateVar C ν x) < place (foldWord C w) (rotateVar C ν y) ↔
      place (foldWord C w) x < place (foldWord C w) y := by
  obtain ⟨x, r⟩ := x
  obtain ⟨y, r'⟩ := y
  by_cases he : (⟨x.vertex, r⟩ : Var ν) = ⟨y.vertex, r'⟩
  · obtain rfl : x = y := by
      by_contra hxy
      exact h (pairing_unfold_of_vertex_eq C (congrArg Sigma.fst he) hxy)
    obtain rfl : r = r' := eq_of_heq (Sigma.mk.inj_iff.1 he).2
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact (place_foldWord_lt_iff C w (x := rotation C x) (y := rotation C y) he).trans
      (place_foldWord_lt_iff C w he).symm

/-- The entries of a word of fibres do not change under the rotation. -/
theorem map_rename_entryProduct_foldWord (w : Word ν) :
    (entryProduct (unfold C) _ (foldWord C w) Polynomial.X).map
        (rename (R := ℝ) (rotateVar C ν)).toRingHom =
      entryProduct (unfold C) _ (foldWord C w) Polynomial.X :=
  map_rename_entryProduct_perm _ (fun x y => arrows_rotation C x.1 y.1) fun x y h =>
    place_rotateVar_lt_iff C w (x := y) (y := x)
      (ne_of_eq_of_ne ((unfold C).symm y.1 x.1) (pairing_ne_zero_of_arrows_ne_zero C h))

/-- The rotation acts on the operators between words of fibres. -/
theorem rotate_mem_foldWord {w w' : Word ν} {N : ℤ} {f : Module.End ℝ (Pol (foldWeight C ν))}
    (hf : f ∈ gradedOperators (unfold C) _ (foldWord C w) (foldWord C w') N) :
    rotate C ν f ∈ gradedOperators (unfold C) _ (foldWord C w) (foldWord C w') N :=
  permOperators_mem_gradedOperators (unfold C) (pairing_unfold_self C)
    (rename_rotateVar_symm_mem C) (map_rename_entryProduct_foldWord C w)
    (map_rename_entryProduct_foldWord C w') hf

/-- A word of fibres and its rotation have the same operators. -/
theorem one_mem_rotateWord (w : Word ν) :
    (1 : Module.End ℝ (Pol (foldWeight C ν))) ∈
        gradedOperators (unfold C) _ (foldWord C w) (rotateWord C (foldWord C w)) 0 ∧
      (1 : Module.End ℝ (Pol (foldWeight C ν))) ∈
        gradedOperators (unfold C) _ (rotateWord C (foldWord C w)) (foldWord C w) 0 := by
  have h1 := permOperators_mem_gradedOperators (unfold C) (pairing_unfold_self C)
    (rename_rotateVar_symm_mem C) (map_rename_entryProduct_foldWord C w)
    (map_rename_entryProduct_rotateWord C (foldWord C w))
    (one_mem_gradedOperators (unfold C) (foldWord C w))
  have h2 := permOperators_mem_gradedOperators (unfold C) (pairing_unfold_self C)
    (rename_rotateVar_symm_mem C) (map_rename_entryProduct_rotateWord C (foldWord C w))
    (map_rename_entryProduct_foldWord C w) (one_mem_gradedOperators (unfold C) (foldWord C w))
  rw [map_one] at h1 h2
  exact ⟨h1, h2⟩

end FurtherTheorems.CanonicalBasis
