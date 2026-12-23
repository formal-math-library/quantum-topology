import Canon.Lemmas.Soergel.CochainComplex
import Canon.Soergel.HomotopyData
import Canon.Soergel.Rouquier

/-!
# Examples for twisted complexes of graded bimodules

* `FurtherTheory.SoergelTwist.coneMappingConeIso`: in each internal degree the cone of a
  degree-zero chain map `g : Y → Z`, formed on `Y[1]` and `Z`, is Mathlib's mapping cone of `g`.
* `FurtherTheory.SoergelTwist.polyBimod`: the polynomial ring with the two actions permuted by
  maps of the variables.
* `FurtherTheory.SoergelTwist.idCone`: the cone of the identity of `ℚ[x]`, a complex with a
  differential that is not zero.
-/

open CategoryTheory CochainComplex HomComplex
open Soergel Soergel.BimoduleComplex

noncomputable section

namespace FurtherTheory

namespace SoergelTwist

variable {k : Type} [CommRing k] {n : ℕ}

/-- The differential of `Y[1]`, which is `shift 0 (-1) Y`, is minus the differential of `Y`. -/
theorem shift_down_d (Y : BimoduleComplex k n) (y : Y.carrier) :
    (Y.shift 0 (-1)).d y = -Y.d y := by
  change (((-1 : ℤ).negOnePow : ℤ) : k) • Y.d y = _
  simp

/-- The part of bidegree `(a, b)` of `Y[1]` is the part of bidegree `(a, b + 1)` of `Y`. -/
theorem mem_shift_down_piece (Y : BimoduleComplex k n) (a b : ℤ) (y : Y.carrier) :
    y ∈ (Y.shift 0 (-1)).piece a b ↔ y ∈ Y.piece a (b + 1) := by
  change y ∈ Y.piece (a - 0) (b - -1) ↔ _
  rw [sub_zero, sub_neg_eq_add]

/-- The identity, from a complex to its shift, is a bimodule map of the bidegree of the shift. -/
theorem isBimodHom_id_shift (M : BimoduleComplex k n) (a b : ℤ) :
    IsBimodHom M (M.shift a b) a b LinearMap.id where
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q m hm := by
    change m ∈ M.piece (p + a - a) (q + b - b)
    rwa [add_sub_cancel_right, add_sub_cancel_right]

section MappingCone

variable (Y Z : BimoduleComplex k n) (g : (Y.shift 0 (-1)).carrier →ₗ[k] Z.carrier)
  (hg : Y.IsHom Z 0 g)
  (hc : (g : Y.carrier →ₗ[k] Z.carrier) ∘ₗ Y.d = Z.d ∘ₗ (g : Y.carrier →ₗ[k] Z.carrier))
  (hf : (Y.shift 0 (-1)).IsHom Z 1 g) (hd : Z.d ∘ₗ g + g ∘ₗ (Y.shift 0 (-1)).d = 0) (a : ℤ)

/-- The first component of the cone, as an element of `Y` one homological degree higher. -/
def fstHom (p q : ℤ) (h : p + 1 = q) :
    ((cone (Y.shift 0 (-1)) Z g hf hd).strand a).X p ⟶ (Y.strand a).X q :=
  ModuleCat.ofHom ((LinearMap.fst k Y.carrier Z.carrier).restrict fun m hm => by
    subst h
    exact (mem_shift_down_piece Y a p _).1 hm.1)

/-- The second component of the cone. -/
def sndHom (p : ℤ) : ((cone (Y.shift 0 (-1)) Z g hf hd).strand a).X p ⟶ (Z.strand a).X p :=
  ModuleCat.ofHom ((LinearMap.snd k Y.carrier Z.carrier).restrict fun _ hm => hm.2)

/-- The inclusion of `Y` into the cone, one homological degree lower. -/
def inlHom (p q : ℤ) (h : p + 1 = q) :
    (Y.strand a).X q ⟶ ((cone (Y.shift 0 (-1)) Z g hf hd).strand a).X p :=
  ModuleCat.ofHom ((LinearMap.inl k Y.carrier Z.carrier).restrict fun m hm => by
    subst h
    exact ⟨(mem_shift_down_piece Y a p _).2 hm, zero_mem _⟩)

/-- The inclusion of `Z` into the cone. -/
def inrHom (p : ℤ) : (Z.strand a).X p ⟶ ((cone (Y.shift 0 (-1)) Z g hf hd).strand a).X p :=
  ModuleCat.ofHom ((LinearMap.inr k Y.carrier Z.carrier).restrict fun _ hm => ⟨zero_mem _, hm⟩)

/-- Inclusion of the first summand and first component compose to the identity. -/
@[reassoc]
theorem inlHom_fst (p q : ℤ) (h : p + 1 = q) :
    inlHom Y Z g hf hd a p q h ≫ fstHom Y Z g hf hd a p q h = 𝟙 _ := by
  ext m
  rfl

/-- Inclusion of the first summand has no second component. -/
@[reassoc]
theorem inlHom_snd (p q : ℤ) (h : p + 1 = q) :
    inlHom Y Z g hf hd a p q h ≫ sndHom Y Z g hf hd a p = 0 := by
  ext m
  rfl

/-- Inclusion of the second summand has no first component. -/
@[reassoc]
theorem inrHom_fst (p q : ℤ) (h : p + 1 = q) :
    inrHom Y Z g hf hd a p ≫ fstHom Y Z g hf hd a p q h = 0 := by
  ext m
  rfl

/-- Inclusion of the second summand and second component compose to the identity. -/
@[reassoc]
theorem inrHom_snd (p : ℤ) :
    inrHom Y Z g hf hd a p ≫ sndHom Y Z g hf hd a p = 𝟙 _ := by
  ext m
  rfl

/-- The two components followed by the two inclusions add up to the identity of the cone. -/
theorem fstHom_inl_add (p q : ℤ) (h : p + 1 = q) :
    fstHom Y Z g hf hd a p q h ≫ inlHom Y Z g hf hd a p q h +
      sndHom Y Z g hf hd a p ≫ inrHom Y Z g hf hd a p = 𝟙 _ := by
  ext m
  apply Subtype.ext
  change ((Subtype.val m).1, (0 : Z.carrier)) + ((0 : (Y.shift 0 (-1)).carrier),
    (Subtype.val m).2) = (Subtype.val m : (Y.shift 0 (-1)).carrier × Z.carrier)
  rw [Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- On the first summand the differential of the cone is minus that of `Y`. -/
theorem fstHom_d (p q r : ℤ) (h : p + 1 = q) (h' : q + 1 = r) :
    fstHom Y Z g hf hd a p q h ≫ (Y.strand a).d q r =
      -(((cone (Y.shift 0 (-1)) Z g hf hd).strand a).d p q ≫
        fstHom Y Z g hf hd a q r h') := by
  ext m
  apply Subtype.ext
  rw [strand_d _ _ _ _ h', strand_d _ _ _ _ h]
  change Y.d (Subtype.val m).1 = -((Y.shift 0 (-1)).d (Subtype.val m).1)
  exact (neg_neg _).symm.trans (congrArg Neg.neg (shift_down_d Y (Subtype.val m).1).symm)

/-- The second component of the differential of the cone is `g` of the first component plus the
differential of `Z`. -/
theorem fstHom_map_add (p q : ℤ) (h : p + 1 = q) :
    fstHom Y Z g hf hd a p q h ≫ (strandMap hg hc a).f q +
      sndHom Y Z g hf hd a p ≫ (Z.strand a).d p q =
      ((cone (Y.shift 0 (-1)) Z g hf hd).strand a).d p q ≫ sndHom Y Z g hf hd a q := by
  ext m
  apply Subtype.ext
  rw [strand_d _ _ _ _ h, strand_d _ _ _ _ h]
  rfl

/-- In one homological degree, the cone formed on `Y[1]` and `Z` is Mathlib's mapping cone. -/
def coneMappingConeXIso (p : ℤ) :
    ((cone (Y.shift 0 (-1)) Z g hf hd).strand a).X p ≅ (mappingCone (strandMap hg hc a)).X p where
  hom := fstHom Y Z g hf hd a p (p + 1) rfl ≫
      (mappingCone.inl (strandMap hg hc a)).v (p + 1) p (by omega) +
    sndHom Y Z g hf hd a p ≫ (mappingCone.inr (strandMap hg hc a)).f p
  inv := (mappingCone.fst (strandMap hg hc a)).1.v p (p + 1) rfl ≫
      inlHom Y Z g hf hd a p (p + 1) rfl +
    (mappingCone.snd (strandMap hg hc a)).v p p (add_zero p) ≫ inrHom Y Z g hf hd a p
  hom_inv_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_fst_v_assoc,
      mappingCone.inr_f_snd_v_assoc, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
    exact fstHom_inl_add Y Z g hf hd a p (p + 1) rfl
  inv_hom_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      inlHom_fst_assoc, inlHom_snd_assoc, inrHom_fst_assoc, inrHom_snd_assoc,
      Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
    exact mappingCone.id_X _ p (p + 1) rfl

/-- In each internal degree, the cone `(Y[1] → Z)` of a degree-zero chain map `g : Y → Z` is
Mathlib's mapping cone of the restriction of `g`. -/
def coneMappingConeIso :
    (cone (Y.shift 0 (-1)) Z g hf hd).strand a ≅ mappingCone (strandMap hg hc a) :=
  HomologicalComplex.Hom.isoOfComponents (coneMappingConeXIso Y Z g hg hc hf hd a)
    (fun p q hpq => by
    have hpq' : p + 1 = q := hpq
    subst hpq'
    refine mappingCone.ext_to _ (p + 1) (p + 1 + 1) rfl ?_ ?_
    · simp only [coneMappingConeXIso, Preadditive.add_comp, Category.assoc,
        mappingCone.d_fst_v _ p (p + 1) (p + 1 + 1) rfl rfl, Preadditive.comp_neg,
        mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc, Limits.zero_comp,
        Limits.comp_zero, add_zero, mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v,
        Category.comp_id, Preadditive.comp_add]
      rw [fstHom_d Y Z g hf hd a p (p + 1) (p + 1 + 1) rfl rfl, neg_neg, neg_zero, add_zero]
    · simp only [coneMappingConeXIso, Preadditive.add_comp, Category.assoc,
        mappingCone.d_snd_v _ p (p + 1) rfl, Preadditive.comp_add,
        mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc,
        mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc, Limits.zero_comp,
        Limits.comp_zero, add_zero, zero_add, mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v,
        Category.comp_id]
      exact fstHom_map_add Y Z g hg hc hf hd a p (p + 1) rfl)

end MappingCone

/-- The terms of a complex with the differential forgotten: the direct sum of its shifted terms. -/
def termSum (M : BimoduleComplex k n) : BimoduleComplex k n :=
  { M with
    d := 0
    d_xl := fun i => by simp
    d_xr := fun i => by simp
    d_mem := fun a b m _ => by simp
    d_comp_d := by simp }

variable (k) in
/-- The polynomial ring in homological degree zero, with `x_i` acting on the left as
multiplication by `x (l i)` and on the right as multiplication by `x (r i)`. -/
def polyBimod (l r : Fin n → Fin n) : BimoduleComplex k n where
  carrier := MvPolynomial (Fin n) k
  xl i := (regular k n).xl (l i)
  xr i := (regular k n).xr (r i)
  xl_comm i j := (regular k n).xl_comm (l i) (l j)
  xr_comm i j := (regular k n).xr_comm (r i) (r j)
  xl_xr_comm i j := (regular k n).xl_xr_comm (l i) (r j)
  piece := (regular k n).piece
  isInternal := (regular k n).isInternal
  xl_mem i := (regular k n).xl_mem (l i)
  xr_mem i := (regular k n).xr_mem (r i)
  d := (regular k n).d
  d_xl i := (regular k n).d_xl (l i)
  d_xr i := (regular k n).d_xr (r i)
  d_mem := (regular k n).d_mem
  d_comp_d := (regular k n).d_comp_d

/-- On the left of the polynomial ring `x_i` is multiplication by the variable. -/
theorem regular_xl_apply (i : Fin n) (f : MvPolynomial (Fin n) k) :
    (regular k n).xl i f = MvPolynomial.X i * f := rfl

/-- On the right of the polynomial ring `x_i` is multiplication by the variable. -/
theorem regular_xr_apply (i : Fin n) (f : MvPolynomial (Fin n) k) :
    (regular k n).xr i f = MvPolynomial.X i * f := rfl

/-- On the left of a shift of `polyBimod k l r` the variable `x_i` is multiplication by
`x (l i)`. -/
theorem polyBimod_shift_xl_apply (l r : Fin n → Fin n) (a b : ℤ) (i : Fin n)
    (f : MvPolynomial (Fin n) k) :
    ((polyBimod k l r).shift a b).xl i f = MvPolynomial.X (l i) * f := rfl

/-- On the right of a shift of `polyBimod k l r` the variable `x_i` is multiplication by
`x (r i)`. -/
theorem polyBimod_shift_xr_apply (l r : Fin n → Fin n) (a b : ℤ) (i : Fin n)
    (f : MvPolynomial (Fin n) k) :
    ((polyBimod k l r).shift a b).xr i f = MvPolynomial.X (r i) * f := rfl

/-- The identity of the polynomials, into the shift by `T` of `polyBimod k l r`. -/
def polyBimodId (l r : Fin n → Fin n) :
    (regular k n).carrier →ₗ[k] ((polyBimod k l r).shift 0 1).carrier :=
  (LinearMap.id : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k)

/-- The identity into `polyBimod k l r` fixes every polynomial. -/
theorem polyBimodId_apply (l r : Fin n → Fin n) (f : MvPolynomial (Fin n) k) :
    polyBimodId l r f = f := rfl

/-- The identity respects a left action that is not permuted. -/
theorem polyBimodId_xl (r : Fin n → Fin n) (i : Fin n) (f : (regular k n).carrier) :
    polyBimodId id r ((regular k n).xl i f) =
      ((polyBimod k id r).shift 0 1).xl i (polyBimodId id r f) := rfl

/-- The identity respects a right action that is not permuted. -/
theorem polyBimodId_xr (l : Fin n → Fin n) (i : Fin n) (f : (regular k n).carrier) :
    polyBimodId l id ((regular k n).xr i f) =
      ((polyBimod k l id).shift 0 1).xr i (polyBimodId l id f) := rfl

/-- The identity into `polyBimod k l r` has bidegree `(0, 1)`. -/
theorem polyBimodId_mem (l r : Fin n → Fin n) (p q : ℤ) (f : (regular k n).carrier)
    (hf : f ∈ (regular k n).piece p q) :
    polyBimodId l r f ∈ ((polyBimod k l r).shift 0 1).piece p (q + 1) := by
  change f ∈ (regular k n).piece (p - 0) (q + 1 - 1)
  rw [sub_zero, add_sub_cancel_right]
  exact hf

/-- The identity into `polyBimod k l r` anticommutes with the differentials, which vanish. -/
theorem polyBimodId_anti (l r : Fin n → Fin n) (f : (regular k n).carrier) :
    polyBimodId l r ((regular k n).d f) +
      ((polyBimod k l r).shift 0 1).d (polyBimodId l r f) = 0 := by
  have e : ((polyBimod k l r).shift 0 1).d = 0 := shift_d_eq_zero _ _ _ rfl
  have e' : (regular k n).d f = 0 := rfl
  rw [e, e', map_zero, LinearMap.zero_apply, add_zero]

/-- The unit of the polynomial ring is not in a part of non-zero homological degree. -/
theorem one_not_mem_piece {a b : ℤ} (hb : b ≠ 0) :
    (1 : MvPolynomial (Fin n) ℚ) ∉ (regular ℚ n).piece a b := by
  intro h
  change (1 : MvPolynomial (Fin n) ℚ) ∈ (if b = 0 then polyPiece ℚ n a else ⊥) at h
  rw [if_neg hb, Submodule.mem_bot] at h
  exact one_ne_zero h

/-- The unit of the polynomial ring has bidegree `(0, 0)`. -/
theorem one_mem_piece :
    (1 : MvPolynomial (Fin n) k) ∈ (regular k n).piece 0 0 := by
  change (1 : MvPolynomial (Fin n) k) ∈ (if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥)
  rw [if_pos rfl]
  exact one_mem_polyPiece k n

/-- A non-zero polynomial of one internal degree is not of another one. -/
theorem not_mem_piece_of_ne {a b : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n a)
    (h0 : f ≠ 0) (hab : a ≠ b) : f ∉ (regular k n).piece b 0 := by
  intro h
  change f ∈ (if (0 : ℤ) = 0 then polyPiece k n b else ⊥) at h
  rw [if_pos rfl] at h
  exact h0 (Submodule.disjoint_def.1
    ((isInternal_polyPiece k n).submodule_iSupIndep.pairwiseDisjoint hab) f hf h)

/-- The cone of the identity of `ℚ[x]`, with its source in homological degree `-1`. -/
def idCone : BimoduleComplex ℚ 1 :=
  cone ((regular ℚ 1).shift 0 (-1)) (regular ℚ 1) LinearMap.id
    ⟨fun _ => rfl, fun _ => rfl, fun a b m hm => (mem_shift_down_piece (regular ℚ 1) a b m).1 hm⟩
    (comp_add_comp_eq_zero _ _ _ (shift_d_eq_zero _ _ _ rfl) rfl)

/-- The differential of the cone of the identity sends `(x, y)` to `(0, x)`. -/
theorem idCone_d_apply (x y : MvPolynomial (Fin 1) ℚ) :
    idCone.d (x, y) = ((0, x) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ) := by
  refine Prod.ext ?_ ?_
  · change ((((-1 : ℤ).negOnePow : ℤ) : ℚ) • (0 : MvPolynomial (Fin 1) ℚ)) = 0
    simp
  · change x + (0 : MvPolynomial (Fin 1) ℚ) = x
    simp

/-- The differential of the cone of the identity of `ℚ[x]` is not zero on `(1, 0)`. -/
theorem idCone_d_one_ne_zero :
    idCone.d ((1, 0) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ) ≠ 0 := fun h =>
  one_ne_zero (α := MvPolynomial (Fin 1) ℚ)
    (congrArg Prod.snd ((idCone_d_apply 1 0).symm.trans h))

/-- Nor is that of its shift by one homological degree. -/
theorem idCone_shift_d_one_ne_zero :
    (idCone.shift 0 1).d ((1, 0) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ) ≠ 0 := by
  intro h
  change (((1 : ℤ).negOnePow : ℤ) : ℚ) • idCone.d
    ((1, 0) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ) = 0 at h
  rw [Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
    one_smul, neg_eq_zero] at h
  exact idCone_d_one_ne_zero h

/-- The sign of the homological degree on the cone of the identity, into its shift `T`: it is
`-1` on the summand of degree `-1` and `1` on that of degree `0`. -/
def idConeSign : idCone.carrier →ₗ[ℚ] (idCone.shift 0 1).carrier :=
  (-(LinearMap.id : MvPolynomial (Fin 1) ℚ →ₗ[ℚ] MvPolynomial (Fin 1) ℚ)).prodMap LinearMap.id

/-- The sign map is a bimodule map of bidegree `(0, 1)`. -/
theorem idConeSign_isBimodHom : IsBimodHom idCone (idCone.shift 0 1) 0 1 idConeSign where
  xl i m := Prod.ext (map_neg ((regular ℚ 1).xl i) _).symm rfl
  xr i m := Prod.ext (map_neg ((regular ℚ 1).xr i) _).symm rfl
  mem p q m hm := by
    change idConeSign m ∈ idCone.piece (p + 0 - 0) (q + 1 - 1)
    rw [add_zero, sub_zero, add_sub_cancel_right]
    exact ⟨neg_mem hm.1, hm.2⟩

/-- The sign map commutes with the differentials. -/
theorem idConeSign_d (m : idCone.carrier) :
    idConeSign (idCone.d m) = (idCone.shift 0 1).d (idConeSign m) := by
  obtain ⟨x, y⟩ := m
  refine (congrArg idConeSign (idCone_d_apply x y)).trans (Eq.trans ?_
    (congrArg (fun u : idCone.carrier => (((1 : ℤ).negOnePow : ℤ) : ℚ) • u)
      (idCone_d_apply (-x) y)).symm)
  refine Prod.ext ?_ ?_
  · change -(0 : MvPolynomial (Fin 1) ℚ) = (((1 : ℤ).negOnePow : ℤ) : ℚ) • 0
    simp
  · change x = (((1 : ℤ).negOnePow : ℤ) : ℚ) • (-x)
    simp

end SoergelTwist

end FurtherTheory

end
