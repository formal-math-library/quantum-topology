/-
The signs of glued solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfProblem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts

/-!
# The signs of glued solutions

On a long neck the sign of a glued solution is the product of the signs on the halves, up to a sign
which only depends on the parameters and on the conditions: the operators on the halves have the
basis of their parameters and of their conditions, the glued one has a basis of the products.

## Main definitions

* `FurtherProofs.InstantonKnot.productSign V W`: the sign of the basis of a product against those
  of the factors.
* `FurtherProofs.InstantonKnot.gluedSign`: the sign of glued problems.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.IsGlued.eventually_signOf_eq`: the signs of glued
  operators with parameters and conditions.
* `FurtherProofs.InstantonKnot.LongNeck.eventually_sgn_eq`: the signs of glued solutions.
-/

open scoped Manifold ContDiff
open MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Bases

variable {E F Λ Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {p q : ℕ}

/-- An operator in the coordinates of bases of the unknowns and of the conditions. -/
private def inBases (b : Basis (Fin p) ℝ Λ) (c : Basis (Fin q) ℝ Φ) (L : E × Λ →L[ℝ] F × Φ) :
    E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ) :=
  (ContinuousLinearMap.id ℝ F).prodMap (c.equivFunL : Φ →L[ℝ] Fin q → ℝ) ∘L L ∘L
    (ContinuousLinearMap.id ℝ E).prodMap (b.equivFunL.symm : (Fin p → ℝ) →L[ℝ] Λ)

private theorem bordered_eq [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    (L : Λ × E →L[ℝ] F × Φ) : bordered L = inBases (finBasis ℝ Λ) (finBasis ℝ Φ)
      (L ∘L (ContinuousLinearEquiv.prodComm ℝ E Λ : _ →L[ℝ] _)) := rfl

variable {L : E × Λ →L[ℝ] F × Φ}

private theorem isInvertible_inBases (hL : L.IsInvertible) (b : Basis (Fin p) ℝ Λ)
    (c : Basis (Fin q) ℝ Φ) : (inBases b c L).IsInvertible :=
  ((isInvertible_id F).prodMap ⟨_, rfl⟩).comp (hL.comp ((isInvertible_id E).prodMap ⟨_, rfl⟩))

private theorem corner_inBases (b : Basis (Fin p) ℝ Λ) (c : Basis (Fin q) ℝ Φ) :
    corner (inBases b c L) = corner L :=
  ContinuousLinearMap.ext fun x => by
    change (L (x, b.equivFunL.symm 0)).1 = (L (x, 0)).1
    rw [map_zero]

private theorem det_equivFun (b b' : Basis (Fin p) ℝ Λ) :
    LinearMap.det (b.equivFun.toLinearMap ∘ₗ b'.equivFun.symm.toLinearMap) = b.det b' := by
  rw [← LinearMap.det_toMatrix', Basis.det_apply]
  congr 1
  ext i j
  simp [LinearMap.toMatrix'_apply, Basis.toMatrix_apply]

private theorem sign_det_comm (b b' : Basis (Fin p) ℝ Λ) :
    SignType.sign (b.det b') = SignType.sign (b'.det b) := by
  have h1 := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one, ← Basis.det_apply, ← Basis.det_apply] at h1
  have h2 : SignType.sign (b.det b') * SignType.sign (b'.det b) = 1 := by
    rw [← sign_mul, h1, sign_one]
  revert h2
  generalize SignType.sign (b.det b') = s
  generalize SignType.sign (b'.det b) = t
  decide +revert

/-- **The sign in other bases.** -/
private theorem sign_inBases (hL : L.IsInvertible) (b b' : Basis (Fin p) ℝ Λ)
    (c c' : Basis (Fin q) ℝ Φ) : sign (inBases b c L) (inBases b' c' L) =
      SignType.sign (b'.det b) * SignType.sign (c'.det c) := by
  have h1 := sign_comp_id_prodMap (isInvertible_inBases hL b c)
    (A := (b.equivFunL : Λ →L[ℝ] _) ∘L (b'.equivFunL.symm : _ →L[ℝ] Λ))
    (B := (c'.equivFunL : Φ →L[ℝ] _) ∘L (c.equivFunL.symm : _ →L[ℝ] Φ)) (.comp ⟨_, rfl⟩ ⟨_, rfl⟩)
    (.comp ⟨_, rfl⟩ ⟨_, rfl⟩)
  have h2 : inBases b' c' L = (ContinuousLinearMap.id ℝ F).prodMap
      ((c'.equivFunL : Φ →L[ℝ] _) ∘L (c.equivFunL.symm : _ →L[ℝ] Φ)) ∘L inBases b c L ∘L
        (ContinuousLinearMap.id ℝ E).prodMap
          ((b.equivFunL : Λ →L[ℝ] _) ∘L (b'.equivFunL.symm : _ →L[ℝ] Λ)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change ((L (x.1, b'.equivFunL.symm x.2)).1, c'.equivFunL (L (x.1, b'.equivFunL.symm x.2)).2) =
      ((L (x.1, b.equivFunL.symm (b.equivFunL (b'.equivFunL.symm x.2)))).1,
        c'.equivFunL (c.equivFunL.symm (c.equivFunL
          (L (x.1, b.equivFunL.symm (b.equivFunL (b'.equivFunL.symm x.2)))).2)))
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h3 := (det_equivFun b b').symm ▸ sign_det_comm b b'
  rw [h2, h1]
  exact congrArg₂ (fun s t : SignType => (s : ℤ) * t) h3
    (congrArg SignType.sign (det_equivFun c' c))

/-- **The sign in bases with other index sets.** -/
private theorem sign_inBases_reindex {p' q' : ℕ} (hL : L.IsInvertible) {b : Basis (Fin p) ℝ Λ}
    {c : Basis (Fin q) ℝ Φ} {b' : Basis (Fin p') ℝ Λ} {c' : Basis (Fin q') ℝ Φ} (hp : p = p')
    (hq : q = q') : sign (inBases b c L) (inBases b' c' L) =
      SignType.sign (b'.det (b.reindex (finCongr hp))) *
        SignType.sign (c'.det (c.reindex (finCongr hq))) := by
  subst hp hq
  rw [sign_inBases hL]
  simp

end Bases

section Product

variable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The basis of a product: the bases of the factors one after the other. -/
private def joinedBasis : Basis (Fin (finrank ℝ V + finrank ℝ W)) ℝ (V × W) :=
  ((finBasis ℝ V).prod (finBasis ℝ W)).reindex finSumFinEquiv

/-- The sign of the basis of a product against those of the factors. -/
def productSign : ℤ :=
  SignType.sign ((finBasis ℝ (V × W)).det (((finBasis ℝ V).prod (finBasis ℝ W)).reindex
    (finSumFinEquiv.trans (finCongr (finrank_prod (R := ℝ) (M := V) (M' := W)).symm))))

variable {V W}

private theorem productSign_eq : productSign V W = SignType.sign ((finBasis ℝ (V × W)).det
    ((joinedBasis V W).reindex (finCongr (finrank_prod (R := ℝ) (M := V) (M' := W)).symm))) := by
  unfold productSign joinedBasis
  congr 4
  exact Basis.eq_of_apply_eq fun i => by simp only [Basis.reindex_apply]; rfl

private theorem equivFunL_joinedBasis : (joinedBasis V W).equivFunL =
    ((finBasis ℝ V).equivFunL.prodCongr (finBasis ℝ W).equivFunL).trans (append _ _) := by
  refine ContinuousLinearEquiv.ext (funext fun x => funext fun i => ?_)
  change _ = append _ _ ((finBasis ℝ V).equivFunL x.1, (finBasis ℝ W).equivFunL x.2) i
  rw [append_apply]
  refine i.addCases (fun i => ?_) fun i => ?_ <;> simp [joinedBasis]

end Product

section Splitting

/-- Operators with the same corner differ by one of finite rank. -/
private theorem sub_mem_of_corner_eq {E F U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {S S' : E × U →L[ℝ] F × W} (h : corner S' = corner S) :
    S' - S ∈ approximable (E × U) (F × W) := by
  refine mem_approximable_prod (mem_approximable_coprod ?_
    (mem_approximable_of_finiteDimensional _ (.inl inferInstance)))
      (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  convert zero_mem (approximable E F) using 1
  refine ContinuousLinearMap.ext fun x => ?_
  exact sub_eq_zero.2 (DFunLike.congr_fun h x)

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {E' F' U W : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {P : ∀ i, Pieces (E i) (F i) E' F'} {T : ∀ i, E i × U →L[ℝ] F i × W}
  {S : E' × U →L[ℝ] F' × W}

private theorem norm_mk_apply_le {X V V' : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] (C : V →L[ℝ] V') (x : X × V) :
    ‖(x.1, C x.2)‖ ≤ max 1 ‖C‖ * ‖x‖ :=
  norm_prod_le_iff.2 ⟨(norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg x)
    (le_max_left _ _)), (C.le_opNorm x.2).trans (mul_le_mul (le_max_right _ _) (norm_snd_le x)
      (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))⟩

private theorem norm_mk_sub_mk_le {X V V' : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] (C : V →L[ℝ] V') (x y : X × V) :
    ‖((x.1, C x.2) - (y.1, C y.2) : X × V')‖ ≤ max 1 ‖C‖ * ‖x - y‖ := by
  have h1 := norm_mk_apply_le C (x - y)
  rwa [Prod.snd_sub, map_sub] at h1

/-- Operators which split in the limit, in the coordinates of bases. -/
private theorem IsSplitting.inBases (h : IsSplitting l (fun i => (P i).extend U W) T S) {p q : ℕ}
    (b : Basis (Fin p) ℝ U) (c : Basis (Fin q) ℝ W) :
    IsSplitting l (fun i => (P i).extend (Fin p → ℝ) (Fin q → ℝ))
      (fun i => InstantonKnot.inBases b c (T i)) (InstantonKnot.inBases b c S) := by
  intro ε hε
  let B : (Fin p → ℝ) →L[ℝ] U := (b.equivFunL.symm : (Fin p → ℝ) →L[ℝ] U)
  let C : W →L[ℝ] (Fin q → ℝ) := (c.equivFunL : W →L[ℝ] (Fin q → ℝ))
  have hB : 0 < max 1 ‖B‖ := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < max 1 ‖C‖ := zero_lt_one.trans_le (le_max_left _ _)
  have key : ∀ {a b d : ℝ}, a ≤ max 1 ‖C‖ * b → b ≤ ε / (max 1 ‖C‖ * max 1 ‖B‖) * d →
      ∀ {e}, d ≤ max 1 ‖B‖ * e → a ≤ ε * e := fun {a b d} h1 h2 {e} h3 => by
    refine (h1.trans (mul_le_mul_of_nonneg_left (h2.trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))) hC.le)).trans_eq ?_
    field_simp
  filter_upwards [h _ (div_pos hε (mul_pos hC hB))] with i hi
  exact ⟨fun x => key (norm_mk_sub_mk_le C _ _) (hi.comm_cut (x.1, B x.2)) (norm_mk_apply_le B x),
    fun v => key (norm_mk_sub_mk_le C _ _) (hi.comm_glue (v.1, B v.2)) (norm_mk_apply_le B v)⟩

/-- The corners of operators which split in the limit. -/
theorem IsSplitting.corner (h : IsSplitting l (fun i => (P i).extend U W) T S) :
    IsSplitting l P (fun i => InstantonKnot.corner (T i)) (InstantonKnot.corner S) := fun ε hε => by
  filter_upwards [h ε hε] with i hi
  exact ⟨fun u => (norm_fst_le _).trans ((hi.comm_cut (u, 0)).trans_eq (by simp)),
    fun v => (norm_fst_le _).trans ((hi.comm_glue (v, 0)).trans_eq (by simp))⟩

end Splitting

section Signs

variable {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  [FiniteDimensional ℝ Φ''] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

private theorem together_bordered (L' : Λ' × E₁ →L[ℝ] F₁ × Φ') (L'' : Λ'' × E₂ →L[ℝ] F₂ × Φ'') :
    together (bordered L') (bordered L'') = inBases (E := E₁ × E₂) (F := F₁ × F₂)
      (joinedBasis Λ' Λ'') (joinedBasis Φ' Φ'')
        (beside (L' ∘L (ContinuousLinearEquiv.prodComm ℝ E₁ Λ' : _ →L[ℝ] _))
          (L'' ∘L (ContinuousLinearEquiv.prodComm ℝ E₂ Λ'' : _ →L[ℝ] _))) := by
  unfold inBases
  rw [equivFunL_joinedBasis, equivFunL_joinedBasis]
  rfl

variable (Λ' Λ'' Φ' Φ'') in
/-- The sign of glued problems. -/
def gluedSign : ℤ :=
  productSign Λ' Λ'' * productSign Φ' Φ'' *
    (-1) ^ (finrank ℝ Λ' * (finrank ℝ Λ'' + finrank ℝ Φ''))

variable {ι : Type*} {l : Filter ι} {E F Z : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, TopologicalSpace (Z i)] {Z₁ Z₂ : Type*} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  {D : ∀ i, Z i → E i →L[ℝ] F i} {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂}
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ : ι → Z₁ → Z₂ → ℤ}
  {o : ∀ i, Orientation (D i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- **The signs of glued operators** with parameters and conditions. -/
theorem Orientation.IsGlued.eventually_signOf_eq [∀ i, CompleteSpace (E i)]
    [∀ i, CompleteSpace (F i)] [CompleteSpace E₁] [CompleteSpace E₂]
    (h : IsGlued l P χ o o₁ o₂) (hP : IsExhausting l P) {z₁ : Z₁} {z₂ : Z₂}
    {L' : Λ' × E₁ →L[ℝ] F₁ × Φ'} {L'' : Λ'' × E₂ →L[ℝ] F₂ × Φ''}
    {L : ∀ i, (Λ' × Λ'') × E i →L[ℝ] F i × (Φ' × Φ'')}
    (h₁ : .fst ℝ F₁ Φ' ∘L L' ∘L .inr ℝ Λ' E₁ = D₁ z₁)
    (h₂ : .fst ℝ F₂ Φ'' ∘L L'' ∘L .inr ℝ Λ'' E₂ = D₂ z₂) (hL' : L'.IsInvertible)
    (hL'' : L''.IsInvertible) (hsplit : IsSplitting l
      (fun i => (P i).extend (Λ' × Λ'') (Φ' × Φ''))
      (fun i => L i ∘L (ContinuousLinearEquiv.prodComm ℝ (E i) (Λ' × Λ'') : _ →L[ℝ] _))
      (beside (L' ∘L (ContinuousLinearEquiv.prodComm ℝ E₁ Λ' : _ →L[ℝ] _))
        (L'' ∘L (ContinuousLinearEquiv.prodComm ℝ E₂ Λ'' : _ →L[ℝ] _)))) :
    ∀ᶠ i in l, ∀ z : Z i, .fst ℝ (F i) (Φ' × Φ'') ∘L L i ∘L .inr ℝ (Λ' × Λ'') (E i) = D i z →
      (o i).signOf z (L i) =
        gluedSign Λ' Λ'' Φ' Φ'' * χ i z₁ z₂ * (o₁.signOf z₁ L' * o₂.signOf z₂ L'') := by
  have hi' := isInvertible_bordered hL'
  have hi'' := isInvertible_bordered hL''
  obtain ⟨ε, hε, hglue⟩ := h z₁ z₂ _ _ _ _ (bordered L') (bordered L'')
    ((corner_bordered _).trans h₁) ((corner_bordered _).trans h₂) hi' hi''
  have hS := isInvertible_together hi' hi''
  set S := together (bordered L') (bordered L'') with hSdef
  have hB' : (L' ∘L (ContinuousLinearEquiv.prodComm ℝ E₁ Λ' : _ →L[ℝ] _)).IsInvertible :=
    hL'.comp ⟨.prodComm ℝ E₁ Λ', rfl⟩
  have hB'' : (L'' ∘L (ContinuousLinearEquiv.prodComm ℝ E₂ Λ'' : _ →L[ℝ] _)).IsInvertible :=
    hL''.comp ⟨.prodComm ℝ E₂ Λ'', rfl⟩
  have hinv := hP.extend.eventually_isInvertible hsplit (isInvertible_beside hB' hB'')
  have hbor := hsplit.inBases (joinedBasis Λ' Λ'') (joinedBasis Φ' Φ'')
  rw [← together_bordered, ← hSdef] at hbor
  have hcor : IsSplitting l P (fun i => .fst ℝ (F i) (Φ' × Φ'') ∘L L i ∘L .inr ℝ (Λ' × Λ'') (E i))
      (corner (E := E₁ × E₂) (F := F₁ × F₂) S) := by
    rw [hSdef, together_bordered, corner_inBases]
    exact hsplit.corner
  have hc : HasCompactBorder (E' := E₁ × E₂) (F' := F₁ × F₂) S :=
    ⟨mem_approximable_of_finiteDimensional _ (.inl inferInstance),
      mem_approximable_of_finiteDimensional _ (.inr inferInstance)⟩
  have hglu := hP.isSplitting_glued hcor hc
  have hrel := hP.extend.eventually_relSign_eq hglu hbor hS hS (by
    rw [sub_self]
    exact zero_mem _) (.of_forall fun i => sub_mem_of_corner_eq (by
      rw [corner_inBases, Pieces.corner_glued]
      rfl))
  filter_upwards [hglue, hP.extend.eventually_isInvertible hglu hS, hinv, hrel, hcor ε hε]
    with i h2 h3 h4 h5 h6 z hz
  rw [hz, hSdef, corner_together, corner_bordered, corner_bordered, h₁, h₂] at h6
  rw [hz] at h3 h5
  have h7 : (L i).IsInvertible := by
    obtain ⟨e, he⟩ := h4
    exact ⟨(ContinuousLinearEquiv.prodComm ℝ (E i) (Λ' × Λ'')).symm.trans e,
      ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x.swap⟩
  have h8 := isInvertible_inBases h4 (joinedBasis Λ' Λ'') (joinedBasis Φ' Φ'')
  have h9 : corner ((P i).glued (D i z) S) = D i z := Pieces.corner_glued
  have h10 := (corner_bordered (L i)).trans hz
  have h11 : corner (inBases (joinedBasis Λ' Λ'') (joinedBasis Φ' Φ'')
      (L i ∘L (ContinuousLinearEquiv.prodComm ℝ (E i) (Λ' × Λ'') : E i × Λ' × Λ'' →L[ℝ] _))) =
      D i z := (corner_inBases _ _).trans ((ContinuousLinearMap.ext fun _ => rfl).trans hz)
  have h0 {X Y : E i →L[ℝ] F i} (hX : X = D i z) (hY : Y = D i z) :
      Y - X ∈ approximable (E i) (F i) := by
    rw [hX, hY, sub_self]
    exact zero_mem _
  have h12 : (o i).signOf z (L i) = (o i).sign z ((P i).glued (D i z) S) *
      InstantonKnot.sign ((P i).glued (D i z) S) (bordered (L i)) :=
    (o i).sign_eq_mul_relSign h9 h10 h3 (isInvertible_bordered h7)
  rw [h12, ← sign_mul_sign h3 h8 (isInvertible_bordered h7) (h0 h9 h11) (h0 h11 h10),
    sign_eq_relSign h3 h8 (sub_mem_of_corner_eq (h11.trans h9.symm)), h5, relSign_self, one_mul,
    bordered_eq, sign_inBases_reindex h4 finrank_prod.symm finrank_prod.symm, h2 z h6]
  rw [gluedSign, productSign_eq, productSign_eq, signOf, signOf]
  ring

end Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  [FiniteDimensional ℝ Φ'']
  {Q' : Family F' Λ'} {Q'' : Family F'' Λ''} {Q : ∀ i, Family (F i) (Λ' × Λ'')}
  {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  (hQ : ∀ i, (X i).IsGluedProblem ((Q i).problem (c i)) (Q'.problem c') (Q''.problem c''))

include hQ in
/-- **The signs of glued solutions** are the products of the signs. -/
theorem LongNeck.eventually_sgn_eq {K' : Set (Λ' × (L → FormSpace))}
    {K'' : Set (Λ'' × (R → FormSpace))} {K : ∀ i, Set ((Λ' × Λ'') × (M i → FormSpace))}
    {o' : (Q'.problem fun _ _ => ()).Signs K'} {o'' : (Q''.problem fun _ _ => ()).Signs K''}
    {o : ∀ i, ((Q i).problem fun _ _ => ()).Signs (K i)} {χ : ι → ℤ} (hr : Tendsto r l atTop)
    (hχ : Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
      (hQ i).left.isIdentification_imaginaryForms (hQ i).right.isIdentification_imaginaryForms)
        (fun i _ _ => χ i) o o' o'')
    {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}
    {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)} (hz' : z' ∈ K') (hz'' : z'' ∈ K'')
    (hz : ∀ᶠ i in l, z i ∈ K i)
    {D' : Λ' × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    {D'' : Λ'' × F''.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T''.volume × Φ''}
    {D : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
    (hD' : (Q'.problem c').IsLinearization z' D') (hD'' : (Q''.problem c'').IsLinearization z'' D'')
    (hD : ∀ᶠ i in l, ((Q i).problem (c i)).IsLinearization (z i) (D i))
    (hA' : F'.theory.IsField z'.2) (hA'' : F''.theory.IsField z''.2)
    (hA : ∀ᶠ i in l, (F i).theory.IsField (z i).2)
    (hi' : D'.IsInvertible) (hi'' : D''.IsInvertible)
    (hsplit : IsSplitting l (fun i => ((X i).pieces (ImaginaryForm 4)
        (hQ i).left.isIdentification_imaginaryForms
        (hQ i).right.isIdentification_imaginaryForms).extend (Λ' × Λ'') (Φ' × Φ''))
      (fun i => D i ∘L (ContinuousLinearEquiv.prodComm ℝ (F i).imaginaryForms.jets (Λ' × Λ'') :
        _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.imaginaryForms.jets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.imaginaryForms.jets Λ'' : _ →L[ℝ] _)))) :
    ∀ᶠ i in l, (o i).sgn (z i) (D i) =
      gluedSign Λ' Λ'' Φ' Φ'' * χ i * (o'.sgn z' D' * o''.sgn z'' D'') := by
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
  · exact .of_forall fun i => (h0.false i).elim
  have hs : Measurable s := (X i₀).isNeckTime_left.contMDiff.continuous.measurable
  have hs' : Measurable s' := (X i₀).isNeckTime_right.contMDiff.continuous.measurable
  have hP := LongNeck.isExhausting_pieces (ImaginaryForm 4) X hr hs hs'
    (fun i => (hQ i).left.isIdentification_imaginaryForms)
    fun i => (hQ i).right.isIdentification_imaginaryForms
  filter_upwards [hχ.eventually_signOf_eq hP (z₁ := ⟨z', hz'⟩) (z₂ := ⟨z'', hz''⟩)
    (Family.fst_comp_eq_fieldOperator hD' hA') (Family.fst_comp_eq_fieldOperator hD'' hA'')
    hi' hi'' hsplit, hz, hD, hA] with i h1 h2 h3 h6
  have h4 : o'.sgn z' D' = o'.signOf ⟨z', hz'⟩ D' := dif_pos hz'
  have h5 : o''.sgn z'' D'' = o''.signOf ⟨z'', hz''⟩ D'' := dif_pos hz''
  rw [h4, h5]
  exact (dif_pos h2).trans (h1 ⟨z i, h2⟩ (Family.fst_comp_eq_fieldOperator h3 h6))

end FurtherProofs.InstantonKnot
