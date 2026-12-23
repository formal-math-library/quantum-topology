/-
Interchange lemmas for the operators of the cups and caps of the second duality.
-/
import Canon.Lemmas.KacMoody.Brundan.CalcLeft
import Canon.Lemmas.KacMoody.CalcSwapInv

/-!
# Interchange of the cups and caps of the second duality in Rouquier's 2-category

The operators `KacMoody.ZlunitA` and `KacMoody.ZlcounitA` of the images in Rouquier's
2-category of the cup `η'` and the cap `ε'` are composites of operators of generators. This
file shows that they are concentrated at the word where they start and only see the entries at
the word where they end (`KacMoody.P_ZlunitA` to `KacMoody.ZlcounitA_P`), and that they
satisfy the interchange law with every generator standing on their left or on their right
(`KacMoody.Zgen_ZlunitA_exch` to `KacMoody.ZlcounitA_Zgen_exch`).

The lemmas named `sw_K₁_K₂_g` after these are the instances for single generators that the
proof of Brundan's theorem uses, in the form of `Canon.Lemmas.KacMoody.CalcSwap`: the operator
`K₁` and, on its right behind `g` letters, the operator `K₂` can be applied in either order,
where one of the two is `lunit` (the cup `η'`) or `lcounit` (the cap `ε'`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {c : X → I → kˣ}

/-- The operator of the cup of the second duality is concentrated in the entries at the word
where it starts. -/
theorem P_ZlunitA (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    P a ur' w' (ZlunitA c a ur i v f) = ZlunitA c a ur i v f := by
  by_cases hd : 0 < h i (wordAct (act α) v a)
  · rw [ZlunitA_of_pos a ur i v hd, map_smul, P_Zphi a _ _ _ _ _ _ hw]
  · rw [ZlunitA_of_nonpos a ur i v (not_lt.1 hd), map_neg, map_smul, P_Zunit a _ _ _ _ _ hw]

/-- The operator of the cup of the second duality only sees the entries at the word where it
ends. -/
theorem ZlunitA_P (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: (-1, i) :: v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v (P a ur' w' f) = ZlunitA c a ur i v f := by
  by_cases hd : 0 < h i (wordAct (act α) v a)
  · rw [ZlunitA_of_pos a ur i v hd, ZlunitA_of_pos a ur i v hd, Zphi_P a _ _ _ _ _ _ hw]
  · rw [ZlunitA_of_nonpos a ur i v (not_lt.1 hd), ZlunitA_of_nonpos a ur i v (not_lt.1 hd),
      Zpsi_P a _ _ _ _ _ _ hw]

/-- The operator of the cap of the second duality is concentrated in the entries at the word
where it starts. -/
theorem P_ZlcounitA (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, i) :: (1, i) :: v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    P a ur' w' (ZlcounitA c a ur i v f) = ZlcounitA c a ur i v f := by
  by_cases hd : h i (wordAct (act α) v a) < 0
  · rw [ZlcounitA_of_neg a ur i v hd, map_smul, P_Zchi a _ _ _ _ _ _ hw]
  · rw [ZlcounitA_of_nonneg a ur i v (not_lt.1 hd), map_smul, P_Zpsi a _ _ _ _ _ _ hw]

/-- The operator of the cap of the second duality only sees the entries at the word where it
ends. -/
theorem ZlcounitA_P (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i v (P a ur' w' f) = ZlcounitA c a ur i v f := by
  by_cases hd : h i (wordAct (act α) v a) < 0
  · rw [ZlcounitA_of_neg a ur i v hd, ZlcounitA_of_neg a ur i v hd, Zchi_P a _ _ _ _ _ _ hw]
  · rw [ZlcounitA_of_nonneg a ur i v (not_lt.1 hd), ZlcounitA_of_nonneg a ur i v (not_lt.1 hd),
      Zcounit_P a _ _ _ _ _ hw]

/-- Interchange: a generator and, on its right behind the word `q`, a cup of the second duality
can be applied in either order. -/
theorem Zgen_ZlunitA_exch {γ : X → Option (Gen I X (InvGen h))} {d₀ c₀ : List (Letter I)}
    (hγ : IsGenFam α (invReg h) (invDom h) (invCod h) γ d₀ c₀) (a : X)
    (ur q r : List (Letter I)) (i : I)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zgen a ur γ (q ++ r) (ZlunitA c a (q.reverse ++ c₀.reverse ++ ur) i r f) =
      ZlunitA c a (q.reverse ++ d₀.reverse ++ ur) i r
        (Zgen a ur γ (q ++ (1, i) :: (-1, i) :: r) f) := by
  by_cases hd : 0 < h i (wordAct (act α) r a)
  · rw [ZlunitA_of_pos a _ i r hd, ZlunitA_of_pos a _ i r hd, map_smul]
    congr 1
    have e := Zgen_exch hγ (isGenFam_phi i ((h i (wordAct (act α) r a)).toNat - 1)) a ur q r f
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at e ⊢
    exact e
  · rw [ZlunitA_of_nonpos a _ i r (not_lt.1 hd), ZlunitA_of_nonpos a _ i r (not_lt.1 hd),
      map_neg, map_smul]
    congr 2
    have e1 := fun g => Zgen_exch (k := k) (R := R) hγ (isGenFam_unit i) a ur q r g
    have e2 := fun g =>
      Zgen_exch (k := k) (R := R) hγ (isGenFam_dot i) a ur (q ++ [(-1, i)]) r g
    have e3 := fun g => Zgen_exch (k := k) (R := R) hγ (isGenFam_psi i i) a ur q r g
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil] at e1 e2 e3 ⊢
    rw [Zunit, Zpsi, Zdot, e1, pow_apply_comm_right e2, e3]
    rfl

/-- Interchange: a cup of the second duality and, on its right behind the word `q`, a generator
can be applied in either order. -/
theorem ZlunitA_Zgen_exch {γ' : X → Option (Gen I X (InvGen h))} {d' c' : List (Letter I)}
    (hγ' : IsGenFam α (invReg h) (invDom h) (invCod h) γ' d' c') (a : X)
    (ur q r : List (Letter I)) (i : I)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i (q ++ d' ++ r) (Zgen a (q.reverse ++ (-1, i) :: (1, i) :: ur) γ' r f) =
      Zgen a (q.reverse ++ ur) γ' r (ZlunitA c a ur i (q ++ c' ++ r) f) := by
  have hw : wordAct (act α) (q ++ d' ++ r) a = wordAct (act α) (q ++ c' ++ r) a := by
    rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, hγ'.target]
  by_cases hd : 0 < h i (wordAct (act α) (q ++ c' ++ r) a)
  · rw [ZlunitA_of_pos a _ i _ (hw ▸ hd), ZlunitA_of_pos a _ i _ hd, map_smul, hw]
    congr 1
    have e := Zgen_exch (k := k) (R := R)
      (isGenFam_phi i ((h i (wordAct (act α) (q ++ c' ++ r) a)).toNat - 1)) hγ' a ur q r f
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_cons, List.reverse_nil] at e ⊢
    exact e
  · rw [ZlunitA_of_nonpos a _ i _ (hw ▸ not_lt.1 hd), ZlunitA_of_nonpos a _ i _ (not_lt.1 hd),
      map_neg, map_smul, hw]
    congr 2
    have e1 := fun g => Zgen_exch (k := k) (R := R) (isGenFam_unit i) hγ' a ur q r g
    have e2 := fun g =>
      Zgen_exch (k := k) (R := R) (isGenFam_dot i) hγ' a ((-1, i) :: ur) q r g
    have e3 := fun g => Zgen_exch (k := k) (R := R) (isGenFam_psi i i) hγ' a ur q r g
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_cons, List.reverse_nil] at e1 e2 e3 ⊢
    rw [Zunit, Zpsi, Zdot, e3, pow_apply_comm_left e2, e1]
    rfl

/-- Interchange: a generator and, on its right behind the word `q`, a cap of the second duality
can be applied in either order. -/
theorem Zgen_ZlcounitA_exch {γ : X → Option (Gen I X (InvGen h))} {d₀ c₀ : List (Letter I)}
    (hγ : IsGenFam α (invReg h) (invDom h) (invCod h) γ d₀ c₀) (a : X)
    (ur q r : List (Letter I)) (i : I)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zgen a ur γ (q ++ (-1, i) :: (1, i) :: r)
        (ZlcounitA c a (q.reverse ++ c₀.reverse ++ ur) i r f) =
      ZlcounitA c a (q.reverse ++ d₀.reverse ++ ur) i r (Zgen a ur γ (q ++ r) f) := by
  by_cases hd : h i (wordAct (act α) r a) < 0
  · rw [ZlcounitA_of_neg a _ i r hd, ZlcounitA_of_neg a _ i r hd, map_smul]
    congr 1
    have e := Zgen_exch hγ (isGenFam_chi i ((-h i (wordAct (act α) r a)).toNat - 1)) a ur q r f
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at e ⊢
    exact e
  · rw [ZlcounitA_of_nonneg a _ i r (not_lt.1 hd), ZlcounitA_of_nonneg a _ i r (not_lt.1 hd),
      map_smul]
    congr 1
    have e1 := fun g => Zgen_exch (k := k) (R := R) hγ (isGenFam_psi i i) a ur q r g
    have e2 := fun g =>
      Zgen_exch (k := k) (R := R) hγ (isGenFam_dot i) a ur q ((-1, i) :: r) g
    have e3 := fun g => Zgen_exch (k := k) (R := R) hγ (isGenFam_counit i) a ur q r g
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at e1 e2 e3 ⊢
    rw [Zcounit, Zpsi, Zdot, e1, pow_apply_comm_right e2, e3]
    rfl

/-- Interchange: a cap of the second duality and, on its right behind the word `q`, a generator
can be applied in either order. -/
theorem ZlcounitA_Zgen_exch {γ' : X → Option (Gen I X (InvGen h))} {d' c' : List (Letter I)}
    (hγ' : IsGenFam α (invReg h) (invDom h) (invCod h) γ' d' c') (a : X)
    (ur q r : List (Letter I)) (i : I)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i (q ++ d' ++ r) (Zgen a (q.reverse ++ ur) γ' r f) =
      Zgen a (q.reverse ++ (1, i) :: (-1, i) :: ur) γ' r
        (ZlcounitA c a ur i (q ++ c' ++ r) f) := by
  have hw : wordAct (act α) (q ++ d' ++ r) a = wordAct (act α) (q ++ c' ++ r) a := by
    rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, hγ'.target]
  by_cases hd : h i (wordAct (act α) (q ++ c' ++ r) a) < 0
  · rw [ZlcounitA_of_neg a _ i _ (hw ▸ hd), ZlcounitA_of_neg a _ i _ hd, map_smul, hw]
    congr 1
    have e := Zgen_exch (k := k) (R := R)
      (isGenFam_chi i ((-h i (wordAct (act α) (q ++ c' ++ r) a)).toNat - 1)) hγ' a ur q r f
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_cons, List.reverse_nil] at e ⊢
    exact e
  · rw [ZlcounitA_of_nonneg a _ i _ (hw ▸ not_lt.1 hd),
      ZlcounitA_of_nonneg a _ i _ (not_lt.1 hd), map_smul, hw]
    congr 1
    have e1 := fun g => Zgen_exch (k := k) (R := R) (isGenFam_psi i i) hγ' a ur q r g
    have e2 := fun g =>
      Zgen_exch (k := k) (R := R) (isGenFam_dot i) hγ' a ur ((-1, i) :: q) r g
    have e3 := fun g => Zgen_exch (k := k) (R := R) (isGenFam_counit i) hγ' a ur q r g
    simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_cons, List.reverse_nil] at e1 e2 e3 ⊢
    rw [Zcounit, Zpsi, Zdot, e3, pow_apply_comm_left e2, e1]
    rfl

/-- Interchange: a dot and, on its right next to it, a cup `η'` can be applied in either order. -/
theorem sw_dot_lunit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zdot a ur i₁ v (ZlunitA c a ((1, i₁) :: ur) i₂ v f) =
      ZlunitA c a ((1, i₁) :: ur) i₂ v (Zdot a ur i₁ ((1, i₂) :: (-1, i₂) :: v) f) :=
  Zgen_ZlunitA_exch (isGenFam_dot i₁) a ur [] v i₂ f

/-- Interchange: a cup `η'` and, on its right next to it, a dot can be applied in either order. -/
theorem sw_lunit_dot_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i₁ ((1, i₂) :: v) (Zdot a ((-1, i₁) :: (1, i₁) :: ur) i₂ v f) =
      Zdot a ur i₂ v (ZlunitA c a ur i₁ ((1, i₂) :: v) f) :=
  ZlunitA_Zgen_exch (isGenFam_dot i₂) a ur [] v i₁ f

/-- Interchange: a unit and, on its right next to it, a cup `η'` can be applied in either order.
-/
theorem sw_unit_lunit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i₁ v (ZlunitA c a ((1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      ZlunitA c a ur i₂ v (Zunit a ur i₁ ((1, i₂) :: (-1, i₂) :: v) f) :=
  Zgen_ZlunitA_exch (isGenFam_unit i₁) a ur [] v i₂ f

/-- Interchange: a cup `η'` and, on its right next to it, a counit can be applied in either order.
-/
theorem sw_lunit_counit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i₁ ((1, i₂) :: (-1, i₂) :: v) (Zcounit a ((-1, i₁) :: (1, i₁) :: ur) i₂ v f) =
      Zcounit a ur i₂ v (ZlunitA c a ur i₁ v f) :=
  ZlunitA_Zgen_exch (isGenFam_counit i₂) a ur [] v i₁ f

/-- Interchange: a generator `ψ` and, on its right next to it, a cup `η'` can be applied in either
order. -/
theorem sw_psi_lunit_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zpsi a ur i₁ j₁ v (ZlunitA c a ((-1, j₁) :: (1, i₁) :: ur) i₂ v f) =
      ZlunitA c a ((1, i₁) :: (-1, j₁) :: ur) i₂ v (Zpsi a ur i₁ j₁ ((1, i₂) :: (-1, i₂) :: v) f) :=
  Zgen_ZlunitA_exch (isGenFam_psi i₁ j₁) a ur [] v i₂ f

/-- Interchange: a generator `φ` and, on its right next to it, a cup `η'` can be applied in either
order. -/
theorem sw_phi_lunit_0 (a : X) (ur : List (Letter I)) (i₁ : I) (n₁ : ℕ) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i₁ n₁ v (ZlunitA c a ((-1, i₁) :: (1, i₁) :: ur) i₂ v f) =
      ZlunitA c a ur i₂ v (Zphi a ur i₁ n₁ ((1, i₂) :: (-1, i₂) :: v) f) :=
  Zgen_ZlunitA_exch (isGenFam_phi i₁ n₁) a ur [] v i₂ f

/-- Interchange: a power of a dot and, on its right next to it, a cup `η'` can be applied in
either order. -/
theorem sw_dots_lunit_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    (Zdot a ur i₁ v ^ m₁) (ZlunitA c a ((1, i₁) :: ur) i₂ v f) =
      ZlunitA c a ((1, i₁) :: ur) i₂ v ((Zdot a ur i₁ ((1, i₂) :: (-1, i₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_lunit_0 a ur i₁ i₂ v g) m₁ f

/-- Interchange: a dot and, on its right next to it, a cap `ε'` can be applied in either order. -/
theorem sw_dot_lcounit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zdot a ur i₁ ((-1, i₂) :: (1, i₂) :: v) (ZlcounitA c a ((1, i₁) :: ur) i₂ v f) =
      ZlcounitA c a ((1, i₁) :: ur) i₂ v (Zdot a ur i₁ v f) :=
  Zgen_ZlcounitA_exch (isGenFam_dot i₁) a ur [] v i₂ f

/-- Interchange: a cap `ε'` and, on its right next to it, a dot can be applied in either order. -/
theorem sw_lcounit_dot_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i₁ ((1, i₂) :: v) (Zdot a ur i₂ v f) =
      Zdot a ((1, i₁) :: (-1, i₁) :: ur) i₂ v (ZlcounitA c a ur i₁ ((1, i₂) :: v) f) :=
  ZlcounitA_Zgen_exch (isGenFam_dot i₂) a ur [] v i₁ f

/-- Interchange: a unit and, on its right next to it, a cap `ε'` can be applied in either order.
-/
theorem sw_unit_lcounit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i₁ ((-1, i₂) :: (1, i₂) :: v) (ZlcounitA c a ((1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      ZlcounitA c a ur i₂ v (Zunit a ur i₁ v f) :=
  Zgen_ZlcounitA_exch (isGenFam_unit i₁) a ur [] v i₂ f

/-- Interchange: a cap `ε'` and, on its right next to it, a unit can be applied in either order.
-/
theorem sw_lcounit_unit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i₁ v (Zunit a ur i₂ v f) =
      Zunit a ((1, i₁) :: (-1, i₁) :: ur) i₂ v (ZlcounitA c a ur i₁ ((-1, i₂) :: (1, i₂) :: v) f) :=
  ZlcounitA_Zgen_exch (isGenFam_unit i₂) a ur [] v i₁ f

/-- Interchange: a cap `ε'` and, on its right next to it, a counit can be applied in either order.
-/
theorem sw_lcounit_counit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i₁ ((1, i₂) :: (-1, i₂) :: v) (Zcounit a ur i₂ v f) =
      Zcounit a ((1, i₁) :: (-1, i₁) :: ur) i₂ v (ZlcounitA c a ur i₁ v f) :=
  ZlcounitA_Zgen_exch (isGenFam_counit i₂) a ur [] v i₁ f

/-- Interchange: a cap `ε'` and, on its right next to it, a generator `ψ` can be applied in either
order. -/
theorem sw_lcounit_psi_0 (a : X) (ur : List (Letter I)) (i₁ i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i₁ ((-1, j₂) :: (1, i₂) :: v) (Zpsi a ur i₂ j₂ v f) =
      Zpsi a ((1, i₁) :: (-1, i₁) :: ur) i₂ j₂ v (ZlcounitA c a ur i₁ ((1, i₂) ::
          (-1, j₂) :: v) f) :=
  ZlcounitA_Zgen_exch (isGenFam_psi i₂ j₂) a ur [] v i₁ f

/-- Interchange: a cap `ε'` and, on its right next to it, a power of a dot can be applied in
either order. -/
theorem sw_lcounit_dots_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i₁ ((1, i₂) :: v) ((Zdot a ur i₂ v ^ m₂) f) =
      (Zdot a ((1, i₁) :: (-1, i₁) :: ur) i₂ v ^ m₂) (ZlcounitA c a ur i₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_lcounit_dot_0 a ur i₁ i₂ v g) m₂ f

/-- Interchange: a unit and, on its right behind one letter, a cup `η'` can be applied in either
order. -/
theorem sw_unit_lunit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i₁ (p :: v) (ZlunitA c a (p :: (1, i₁) :: (-1, i₁) :: ur) i₂ v f) =
      ZlunitA c a (p :: ur) i₂ v (Zunit a ur i₁ (p :: (1, i₂) :: (-1, i₂) :: v) f) :=
  Zgen_ZlunitA_exch (isGenFam_unit i₁) a ur [p] v i₂ f

/-- Interchange: a cap `ε'` and, on its right behind one letter, a crossing can be applied in
either order. -/
theorem sw_lcounit_cross_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i₁ (p :: (1, i₂) :: (1, j₂) :: v) (Zcross a (p :: ur) i₂ j₂ v f) =
      Zcross a (p :: (1, i₁) :: (-1, i₁) :: ur) i₂ j₂ v (ZlcounitA c a ur i₁ (p :: (1, j₂) ::
          (1, i₂) :: v) f) :=
  ZlcounitA_Zgen_exch (isGenFam_cross i₂ j₂) a ur [p] v i₁ f

/-- Interchange: a cap `ε'` and, on its right behind one letter, a counit can be applied in either
order. -/
theorem sw_lcounit_counit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i₁ (p :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (p :: ur) i₂ v f) =
      Zcounit a (p :: (1, i₁) :: (-1, i₁) :: ur) i₂ v (ZlcounitA c a ur i₁ (p :: v) f) :=
  ZlcounitA_Zgen_exch (isGenFam_counit i₂) a ur [p] v i₁ f

/-- Interchange: a cap `ε'` and, on its right behind two letters, a counit can be applied in
either order. -/
theorem sw_lcounit_counit_2 (a : X) (ur : List (Letter I)) (i₁ : I) (p q : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i₁ (p :: q :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (q :: p :: ur) i₂ v f) =
      Zcounit a (q :: p :: (1, i₁) :: (-1, i₁) :: ur) i₂ v (ZlcounitA c a ur i₁ (p :: q :: v) f) :=
  ZlcounitA_Zgen_exch (isGenFam_counit i₂) a ur [p, q] v i₁ f

/-- Interchange: a cap `ε'` and, on its right next to it, a sideways crossing can be applied in
either order. -/
theorem sw_lcounit_sigma_0 (a : X) (ur : List (Letter I)) (i₁ i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i₁ ((1, i₂) :: (-1, j₂) :: v) (Zsigma a ur i₂ j₂ v f) =
      Zsigma a ((1, i₁) :: (-1, i₁) :: ur) i₂ j₂ v (ZlcounitA c a ur i₁ ((-1, j₂) ::
          (1, i₂) :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_lcounit_unit_0, sw_lcounit_cross_1, sw_lcounit_counit_2]

end KacMoody
