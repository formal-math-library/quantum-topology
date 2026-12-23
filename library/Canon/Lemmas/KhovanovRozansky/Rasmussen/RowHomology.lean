/-
The homology of the normal form of the level wiring of a closed braid, from a splitting of its
tensor product over the cube of resolutions.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RowPotential
import Canon.Lemmas.MatrixFactorization.SplittingIterated

/-!
# The homology of the normal form of the level wiring

The complex `rowComplex n w` of the normal form of the level wiring of the closed braid of `w`
is a complex of graded factorizations of the zero potential.  When its tensor product is split
over the cube `Fin w.length → Bool`, with the summand of a vertex the Koszul factorization of
the Koszul pairs of its resolution and the edges of the cube the maps between the two
resolutions of a crossing, the homology of the complex of cohomologies is computed on the cube
of Rasmussen over the polynomial ring on the marks: it is the homology of the map induced by
`d_v` on the homology of `d₊ + d₋`.

The vertex `t` of the cube of the complexes of two terms corresponds to the resolution
`vertexRes w t`, and `vertexRes w` is an involution; the product of the coordinates of the
summands, reindexed by it, carries the differentials of the summands to `d₊ + d₋`, the matrix
of the differential of the complex to `d_v` up to the sign `(-1)^|I|`, which is constant on the
elements of one parity, and the homogeneous families to the pieces `krPiece`.

## Main results

* `KhovanovRozansky.Rasmussen.vertexRes_vertexRes`: the passage between the vertices of the
  cube and the resolutions is an involution.
* `KhovanovRozansky.Rasmussen.nonempty_rowComplex_homology_linearEquiv_of_splitting`: the
  homology of the cohomologies of `rowComplex n w` in one parity, from a splitting over the
  cube in Koszul coordinates.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The resolution of a vertex of the cube determines the vertex: the passage between the two
is an involution. -/
theorem vertexRes_vertexRes (t : Fin w.length → Bool) : vertexRes w (vertexRes w t) = t := by
  funext j
  unfold vertexRes
  cases t j <;> cases (w.get j).2 <;> rfl

/-- The resolution of a vertex changed at one letter. -/
theorem vertexRes_update (t : Fin w.length → Bool) (j : Fin w.length) (b : Bool) :
    vertexRes w (Function.update t j b) =
      Function.update (vertexRes w t) j (b == !(w.get j).2) := by
  funext l
  unfold vertexRes
  by_cases h : l = j
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- A sum over the vertices of a cube of a function that vanishes away from the vertices below
a vertex `t'` along one edge is the sum over the edges. -/
theorem sum_eq_sum_update_false {L : ℕ} {A : Type*} [AddCommMonoid A] (t' : Fin L → Bool)
    (f : (Fin L → Bool) → A)
    (hf : ∀ t, (∀ j, t' j = true → t ≠ Function.update t' j false) → f t = 0) :
    ∑ t, f t = ∑ j, if t' j = true then f (Function.update t' j false) else 0 := by
  rw [← Finset.sum_filter]
  have hinj : ∀ a ∈ Finset.univ.filter (fun j => t' j = true),
      ∀ b ∈ Finset.univ.filter (fun j => t' j = true),
      Function.update t' a false = Function.update t' b false → a = b := by
    intro a ha b _ hab
    by_contra hne
    have h1 := congrFun hab a
    rw [Function.update_self, Function.update_of_ne hne] at h1
    rw [(Finset.mem_filter.mp ha).2] at h1
    exact Bool.false_ne_true h1
  rw [← Finset.sum_image hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => hf t fun j hj h => ht ?_
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, h.symm⟩

/-- The homology of the normal form of the level wiring, one parity at a time, from a splitting
of the tensor product over the cube: let the summand of a vertex `t` have coordinates `Φ t` in
`Finset (Mark w) → ℚ[Mark w]` in which its differential is the Koszul differential
`wedge a + contract b` of the Koszul pairs of the resolution `vertexRes w t`, the homogeneous
elements of parity `e` and degree `j` are the families with coefficients at the sets of parity
`e` only, of the degrees of `krPiece`, and the matrix of the differential is `d_v` without the
sign `(-1)^|I|`.  Then the homology of the complex of cohomologies in the parity `e` and the
degree `j` is the iterated homology of `d₊ + d₋` and `d_v` on the part of parity `e` of the
pieces of the cube: on that part the sign `(-1)^|I|` is the constant `(-1)^e`. -/
theorem nonempty_rowComplex_homology_linearEquiv_of_splitting
    (S : Splitting (complex.Piece.tensorList (rowPieces n w)).2 (Fin w.length → Bool))
    (Φ : ∀ t, (S.obj t).carrier ≃ₗ[MvPolynomial (Mark w) ℚ]
      (Finset (Mark w) → MvPolynomial (Mark w) ℚ))
    (hdeg : ∀ t, S.deg t = cubeDegree w (vertexRes w t))
    (hd : ∀ t x, Φ t ((S.obj t).d x) =
      wedge (fun r => (rowPair n w MvPolynomial.X (vertexRes w t) r).1) (Φ t x) +
        contract (fun r => (rowPair n w MvPolynomial.X (vertexRes w t) r).2) (Φ t x))
    (hhom : ∀ t (e : ZMod 2) (j : ℤ) x, (S.obj t).IsHomogeneous e j x ↔
      ∀ I : Finset (Mark w), ((I.card : ZMod 2) ≠ e → Φ t x I = 0) ∧
        HasDegree (Φ t x I)
          (j + m - n * writhe w + (n - 1) * (I.card : ℤ) - qShift w (vertexRes w t) I))
    (hmat0 : ∀ t t', (∀ j, t j = false → t' ≠ Function.update t j true) → S.mat t t' = 0)
    (hmat : ∀ t j, t j = false → ∀ x I,
      Φ (Function.update t j true) ((S.mat t (Function.update t j true)).1 x) I =
        (-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ vertexRes w t l = true).card *
          (if decide (secondMark w j ∈ I) = (w.get j).2 then chiFactor w MvPolynomial.X j
            else 1) * Φ t x I)
    (e : ZMod 2) (i j : ℤ) :
    Nonempty ((((toHmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false) ⋙
        cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (rowComplex n w)).homology i ≃ₗ[ℚ]
      iterHomology (dKoszulPoly n w) (dVertPoly w)
        (krPiece n w (i - 1) j ⊓ LinearMap.range (parityProj w e))
        (krPiece n w i j ⊓ LinearMap.range (parityProj w e))) := by
  have h0 := tensorList_rowPieces_fst n w
  rw [rowComplex_eq]
  let S' := S.map (ofEqFunctor h0)
  let inst1 : ∀ t, Module ℚ (S'.obj t).carrier := fun t =>
    Module.compHom _ (algebraMap ℚ (MvPolynomial (Mark w) ℚ))
  have inst2 : ∀ t, IsScalarTower ℚ (MvPolynomial (Mark w) ℚ) (S'.obj t).carrier := fun t =>
    ⟨fun q p x => by
      change (q • p) • x = (algebraMap ℚ (MvPolynomial (Mark w) ℚ) q) • (p • x)
      rw [Algebra.smul_def, mul_smul]⟩
  obtain ⟨e1⟩ := Splitting.nonempty_homology_linearEquiv_iterHomology S'
    (noBoundary_injective (Mark w)) e i j
  obtain ⟨e2⟩ : Nonempty (iterHomology S'.carrierD S'.carrierE (S'.carrierPiece e j (i - 1))
      (S'.carrierPiece e j i) ≃ₗ[ℚ]
      iterHomology (dKoszulPoly n w) (dVertPoly w)
        (krPiece n w (i - 1) j ⊓ LinearMap.range (parityProj w e))
        (krPiece n w i j ⊓ LinearMap.range (parityProj w e))) := by
    have hσ : ∀ t, vertexRes w (vertexRes w t) = t := vertexRes_vertexRes w
    let Φ' : ∀ t, (S'.obj t).carrier ≃ₗ[ℚ] (Finset (Mark w) → MvPolynomial (Mark w) ℚ) :=
      fun t =>
        { toFun := fun x => Φ t x
          map_add' := fun x y => map_add (Φ t) x y
          map_smul' := fun q x =>
            ((Φ t).map_smul (algebraMap ℚ (MvPolynomial (Mark w) ℚ) q) x).trans
              (algebraMap_smul (MvPolynomial (Mark w) ℚ) q (Φ t x))
          invFun := fun y => (Φ t).symm y
          left_inv := (Φ t).left_inv
          right_inv := (Φ t).right_inv }
    let Ψ : (∀ t, (S'.obj t).carrier) ≃ₗ[ℚ] CubeSpace w (MvPolynomial (Mark w) ℚ) :=
      (LinearEquiv.piCongrRight Φ').trans
        (LinearEquiv.funCongrLeft ℚ (Finset (Mark w) → MvPolynomial (Mark w) ℚ)
          (Function.Involutive.toPerm (vertexRes w) hσ))
    have hΨ : ∀ v ε, Ψ v ε = Φ (vertexRes w ε) (v (vertexRes w ε)) := fun v ε => rfl
    have hΨ' : ∀ v t, Ψ v (vertexRes w t) = Φ t (v t) := by
      intro v t
      rw [hΨ]
      have key : ∀ t' (_ : t' = t), Φ t' (v t') = Φ t (v t) := by
        intro t' h
        subst h
        rfl
      exact key _ (hσ t)
    -- the differentials of the summands are `d₊ + d₋`
    have hDt : ∀ (ε : Fin w.length → Bool) (x : (S.obj (vertexRes w ε)).carrier),
        Φ (vertexRes w ε) ((S.obj (vertexRes w ε)).d x) =
          contract (fun r => (rowPair n w MvPolynomial.X ε r).2) (Φ (vertexRes w ε) x) +
            wedge (fun r => (rowPair n w MvPolynomial.X ε r).1) (Φ (vertexRes w ε) x) := by
      intro ε x
      rw [hd, hσ, add_comm]
    have hD : ∀ v, Ψ (S'.carrierD v) = dKoszulPoly n w (Ψ v) := by
      intro v
      funext ε
      exact hDt ε (v (vertexRes w ε))
    -- the matrix of the differential is `d_v` without the sign of the exterior degree
    have hEt : ∀ (u : ∀ t, (S.obj t).carrier) (ε : Fin w.length → Bool) (I : Finset (Mark w)),
        Φ (vertexRes w ε) (∑ t, (S.mat t (vertexRes w ε)).1 (u t)) I = ∑ j : Fin w.length,
          if ε j = !(w.get j).2 then
            ((-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card *
              (if decide (secondMark w j ∈ I) = (w.get j).2 then chiFactor w MvPolynomial.X j
                else 1)) *
              Φ (vertexRes w (Function.update ε j (w.get j).2))
                (u (vertexRes w (Function.update ε j (w.get j).2))) I
          else 0 := by
      intro u ε I
      rw [map_sum, Finset.sum_apply]
      have key : ∀ (t t' : Fin w.length → Bool) (j : Fin w.length), t j = false →
          t' = Function.update t j true → ∀ x,
          Φ t' ((S.mat t t').1 x) I =
            ((-1) ^ (Finset.univ.filter fun l : Fin w.length =>
                l < j ∧ vertexRes w t l = true).card *
              (if decide (secondMark w j ∈ I) = (w.get j).2 then chiFactor w MvPolynomial.X j
                else 1)) * Φ t x I := by
        intro t t' j htj ht' x
        subst ht'
        exact hmat t j htj x I
      have key2 : ∀ (t t' : Fin w.length → Bool), t = t' → Φ t (u t) I = Φ t' (u t') I := by
        intro t t' h
        subst h
        rfl
      rw [sum_eq_sum_update_false (vertexRes w ε)
        (fun t => Φ (vertexRes w ε) ((S.mat t (vertexRes w ε)).1 (u t)) I)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hcond : (vertexRes w ε j = true) ↔ (ε j = !(w.get j).2) := by
          unfold vertexRes
          cases ε j <;> cases (w.get j).2 <;> simp
        by_cases hj : ε j = !(w.get j).2
        · rw [if_pos (hcond.mpr hj), if_pos hj]
          have hres : Function.update (vertexRes w ε) j false =
              vertexRes w (Function.update ε j (w.get j).2) := by
            rw [vertexRes_update]
            congr 1
            cases (w.get j).2 <;> rfl
          have hres' : vertexRes w (Function.update (vertexRes w ε) j false) =
              Function.update ε j (w.get j).2 := by
            rw [hres, hσ]
          rw [key (Function.update (vertexRes w ε) j false) (vertexRes w ε) j
            (Function.update_self _ _ _)
            (by
              rw [Function.update_idem]
              exact (Function.update_eq_self_iff.mpr (hcond.mpr hj).symm).symm),
            key2 _ _ hres]
          congr 4
          refine Finset.filter_congr fun l _ => ?_
          rw [hres']
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, by rwa [Function.update_of_ne h1.ne] at h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, by rwa [Function.update_of_ne h1.ne]⟩
        · rw [if_neg (fun h => hj (hcond.mp h)), if_neg hj]
      · intro t ht
        rw [hmat0 t (vertexRes w ε) fun j htj h => ht j (by rw [h, Function.update_self]) (by
          rw [h, Function.update_idem]
          exact (Function.update_eq_self_iff.mpr htj.symm).symm)]
        simp
    have hEgen : ∀ v ε I, Ψ (S'.carrierE v) ε I = ∑ j : Fin w.length,
        if ε j = !(w.get j).2 then
          ((-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ ε l = true).card *
            (if decide (secondMark w j ∈ I) = (w.get j).2 then chiFactor w MvPolynomial.X j
              else 1)) * Ψ v (Function.update ε j (w.get j).2) I
        else 0 := by
      intro v ε I
      have h1 : S'.carrierE v (vertexRes w ε) = ∑ t, (S'.mat t (vertexRes w ε)).1 (v t) :=
        S'.carrierE_apply v (vertexRes w ε)
      have h2 : ∀ t, (S'.mat t (vertexRes w ε)).1 = (S.mat t (vertexRes w ε)).1 := fun t =>
        congrArg Subtype.val (Splitting.map_mat S (ofEqFunctor h0) t (vertexRes w ε))
      have h3 : Ψ (S'.carrierE v) ε I =
          Φ (vertexRes w ε) (∑ t, (S.mat t (vertexRes w ε)).1 (v t)) I := by
        rw [hΨ, h1]
        simp only [h2]
        rfl
      exact h3.trans (hEt v ε I)
    -- membership in the pieces
    have hmem : ∀ (k : ℤ) (v : ∀ t, (S'.obj t).carrier), v ∈ S'.carrierPiece e j k ↔
        ∀ t, (S.obj t).IsHomogeneous e j (v t) ∧ (S.deg t ≠ k → v t = 0) := fun k v => Iff.rfl
    -- the elements of the pieces live in the parity `e`
    have hpar : ∀ (k : ℤ) (v : ∀ t, (S'.obj t).carrier), v ∈ S'.carrierPiece e j k →
        ∀ ε (I : Finset (Mark w)), (I.card : ZMod 2) ≠ e → Ψ v ε I = 0 := by
      intro k v hv ε I hI
      exact (((hhom (vertexRes w ε) e j (v (vertexRes w ε))).mp
        (((hmem k v).mp hv) (vertexRes w ε)).1) I).1 hI
    have hpar2 : ∀ v ∈ S'.carrierPiece e j i ⊔ S'.carrierPiece e j (i - 1),
        ∀ ε (I : Finset (Mark w)), (I.card : ZMod 2) ≠ e → Ψ v ε I = 0 := by
      intro v hv ε I hI
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add, Pi.add_apply, Pi.add_apply, hpar i a ha ε I hI, hpar (i - 1) b hb ε I hI,
        add_zero]
    let c : ℚ := (-1) ^ e.val
    have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcI : ∀ I : Finset (Mark w), (I.card : ZMod 2) = e →
        c • ((-1 : MvPolynomial (Mark w) ℚ) ^ I.card) = 1 := by
      intro I hI
      have h1 : e.val = I.card % 2 := by rw [← hI, ZMod.val_natCast]
      have h2 : c = (-1) ^ I.card := by
        change (-1 : ℚ) ^ e.val = _
        rw [h1, ← neg_one_pow_eq_pow_mod_two]
      rw [h2, MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one, ← mul_pow]
      simp
    have hE : ∀ v ∈ S'.carrierPiece e j i ⊔ S'.carrierPiece e j (i - 1),
        Ψ (S'.carrierE v) = (c • dVertPoly w) (Ψ v) := by
      intro v hv
      funext ε I
      rw [hEgen, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply]
      change _ = c • dVert w MvPolynomial.X (Ψ v) ε I
      rw [dVert_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : ε l = !(w.get l).2
      · rw [if_pos hl, if_pos hl]
        by_cases hI : (I.card : ZMod 2) = e
        · rw [pow_add, mul_assoc ((-1 : MvPolynomial (Mark w) ℚ) ^ I.card),
            mul_assoc ((-1 : MvPolynomial (Mark w) ℚ) ^ I.card), ← smul_mul_assoc, hcI I hI,
            one_mul]
          rfl
        · rw [hpar2 v hv _ I hI, mul_zero, mul_zero, smul_zero]
      · rw [if_neg hl, if_neg hl, smul_zero]
    have hP : ∀ k : ℤ, (S'.carrierPiece e j k).map Ψ.toLinearMap =
        krPiece n w k j ⊓ LinearMap.range (parityProj w e) := by
      intro k
      ext z
      rw [Submodule.mem_map, Submodule.mem_inf, mem_krPiece_iff, LinearMap.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv' := (hmem k v).mp hv
        refine ⟨fun ε I => ⟨fun hε => ?_, fun hε => ?_⟩, Ψ v, ?_⟩
        · have h1 := (((hhom (vertexRes w ε) e j (v (vertexRes w ε))).mp
            (hv' (vertexRes w ε)).1) I).2
          rw [hσ] at h1
          exact h1
        · have h1 : v (vertexRes w ε) = (0 : (S.obj (vertexRes w ε)).carrier) :=
            (hv' (vertexRes w ε)).2 (by
              rw [hdeg, hσ]
              exact hε)
          exact (congrArg (fun y => Φ (vertexRes w ε) y I) h1).trans
            (congrFun (map_zero (Φ (vertexRes w ε))) I)
        · funext ε I
          rw [parityProj_apply]
          split_ifs with hI
          · rfl
          · exact (hpar k v hv ε I hI).symm
      · rintro ⟨hz, z', rfl⟩
        refine ⟨Ψ.symm (parityProj w e z'), (hmem k _).mpr fun t => ?_, Ψ.apply_symm_apply _⟩
        have hΦ : Φ t (Ψ.symm (parityProj w e z') t) = parityProj w e z' (vertexRes w t) := by
          rw [← hΨ', Ψ.apply_symm_apply]
        refine ⟨(hhom t e j _).mpr fun I => ⟨fun hI => ?_, ?_⟩, fun ht => ?_⟩
        · rw [hΦ, parityProj_apply, if_neg hI]
        · rw [hΦ]
          by_cases hk : cubeDegree w (vertexRes w t) = k
          · exact (hz (vertexRes w t) I).1 hk
          · rw [(hz (vertexRes w t) I).2 hk]
            exact HasDegree.zero _
        · refine (Φ t).injective (hΦ.trans (Eq.trans ?_ (map_zero (Φ t)).symm))
          funext I
          exact (hz (vertexRes w t) I).2 (by rwa [← hdeg])
    obtain ⟨e3⟩ := nonempty_iterHomology_linearEquiv_of_linearEquiv S'.carrierD S'.carrierE
      (dKoszulPoly n w) (c • dVertPoly w) (S'.carrierPiece e j (i - 1)) (S'.carrierPiece e j i)
      _ _ Ψ hD hE (hP (i - 1)) (hP i)
    obtain ⟨e4⟩ := nonempty_iterHomology_linearEquiv_of_smul (dKoszulPoly n w) (dVertPoly w)
      (c • dVertPoly w) (krPiece n w (i - 1) j ⊓ LinearMap.range (parityProj w e))
      (krPiece n w i j ⊓ LinearMap.range (parityProj w e)) c hc fun v _ => rfl
    exact ⟨e3.trans e4.symm⟩
  exact ⟨e1.trans e2⟩

end Rasmussen

end KhovanovRozansky
