/-
A letter at the end of a word, and the rotation of generated maps.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylElementary

/-!
# A letter at the end of a word

The bimodule of `w ++ [a]` consists of two copies of that of `w`, the coefficients of `1 ⊗ 1` and
`1 ⊗ xᵢ` of the last thick edge.  Every generated map of words has one of the longer words that
acts on both coefficients alike.  Between a cup and a cap of the letter `a` this turns generated
maps of `a :: w` from or to the empty word into such maps of `w ++ [a]`, with the same classes in
the trace quotient.

* `GlFoam.Vinyl.appendEquiv`, `GlFoam.Vinyl.appendFst`, `GlFoam.Vinyl.appendSnd`.
* `GlFoam.Vinyl.exists_appended`: maps extended by a letter at the end.
* `GlFoam.Vinyl.exists_rotated_from_nil`, `GlFoam.Vinyl.exists_rotated_to_nil`.
* `GlFoam.Vinyl.exists_rotationEquiv`: rotation keeps the trace quotient.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {k : ℕ} {a : ℕ} (h : a + 1 < k)

/-- The bimodule of a word with a letter at its end. -/
noncomputable def appendEquiv : ∀ w, bottSamelson k (w ++ [a]) ≃ₗ[Sides k]
    (thick ⟨a, by omega⟩ ⟨a + 1, h⟩ (bottSamelson k w).op).op
  | [] => (consEquiv [] h).trans ((thickRegularOpEquiv (letter_ne h)).symm.trans
      (Bimodule.opCongr (thickCongr _ _ regularOpEquiv.symm)))
  | b :: w =>
    if hb : b + 1 < k then
      (consEquiv (w ++ [a]) hb).trans ((thickCongr _ _ (appendEquiv w)).trans
        ((thickExchangeEquiv (letter_ne h) (letter_ne hb) (bottSamelson k w)).symm.trans
          (Bimodule.opCongr (thickCongr _ _ (Bimodule.opCongr (consEquiv w hb).symm)))))
    else
      (eqEquiv (bottSamelson_cons_of_le hb)).trans ((appendEquiv w).trans
        (Bimodule.opCongr (thickCongr _ _
          (Bimodule.opCongr (eqEquiv (bottSamelson_cons_of_le hb)).symm))))

/-- The coefficient of `1 ⊗ 1` of the last letter. -/
noncomputable def appendFst (w : List ℕ) : bottSamelson k (w ++ [a]) →+ bottSamelson k w :=
  (bottSamelson k w).toOp.symm.toAddMonoidHom.comp (thick.fst.comp
    ((thick _ _ (bottSamelson k w).op).toOp.symm.toAddMonoidHom.comp
      (appendEquiv h w).toLinearMap.toAddMonoidHom))

/-- The coefficient of `1 ⊗ xᵢ` of the last letter. -/
noncomputable def appendSnd (w : List ℕ) : bottSamelson k (w ++ [a]) →+ bottSamelson k w :=
  (bottSamelson k w).toOp.symm.toAddMonoidHom.comp (thick.snd.comp
    ((thick _ _ (bottSamelson k w).op).toOp.symm.toAddMonoidHom.comp
      (appendEquiv h w).toLinearMap.toAddMonoidHom))

/-- An element of the longer word is given by its two coefficients. -/
theorem appendEquiv_eq (w : List ℕ) (z : bottSamelson k (w ++ [a])) :
    appendEquiv h w z = (thick _ _ (bottSamelson k w).op).toOp (thick.mk _ _ _
      ((bottSamelson k w).toOp (appendFst h w z), (bottSamelson k w).toOp (appendSnd h w z))) := by
  simp [appendFst, appendSnd]

/-- An element of the longer word is determined by its two coefficients. -/
theorem append_ext {w : List ℕ} {z z' : bottSamelson k (w ++ [a])}
    (h₀ : appendFst h w z = appendFst h w z') (h₁ : appendSnd h w z = appendSnd h w z') :
    z = z' :=
  (appendEquiv h w).injective (by rw [appendEquiv_eq, appendEquiv_eq, h₀, h₁])

/-- The first coefficient commutes with the left variables. -/
theorem appendFst_left (w : List ℕ) (p : Fin k) (z : bottSamelson k (w ++ [a])) :
    appendFst h w ((X (.inl p) : Sides k) • z) = (X (.inl p) : Sides k) • appendFst h w z := by
  refine ((bottSamelson k w).toOp).injective ?_
  have e := map_smul (appendEquiv h w) (X (.inl p) : Sides k) z
  rw [appendEquiv_eq h w z, appendEquiv_eq h w, Bimodule.toOp_smul, rename_X, Sum.swap_inl,
    thick.variable_right, EmbeddingLike.apply_eq_iff_eq] at e
  have e₀ := congrArg thick.fst e
  simpa using e₀

/-- The second coefficient commutes with the left variables. -/
theorem appendSnd_left (w : List ℕ) (p : Fin k) (z : bottSamelson k (w ++ [a])) :
    appendSnd h w ((X (.inl p) : Sides k) • z) = (X (.inl p) : Sides k) • appendSnd h w z := by
  refine ((bottSamelson k w).toOp).injective ?_
  have e := map_smul (appendEquiv h w) (X (.inl p) : Sides k) z
  rw [appendEquiv_eq h w z, appendEquiv_eq h w, Bimodule.toOp_smul, rename_X, Sum.swap_inl,
    thick.variable_right, EmbeddingLike.apply_eq_iff_eq] at e
  have e₁ := congrArg thick.snd e
  simpa using e₁

/-- Both coefficients act coefficientwise below a first letter. -/
theorem append_cons {b : ℕ} (hb : b + 1 < k) (w : List ℕ)
    (u v : bottSamelson k (w ++ [a])) :
    appendFst h (b :: w) ((consEquiv (w ++ [a]) hb).symm (thick.mk _ _ _ (u, v))) =
        (consEquiv w hb).symm (thick.mk _ _ _ (appendFst h w u, appendFst h w v)) ∧
      appendSnd h (b :: w) ((consEquiv (w ++ [a]) hb).symm (thick.mk _ _ _ (u, v))) =
        (consEquiv w hb).symm (thick.mk _ _ _ (appendSnd h w u, appendSnd h w v)) := by
  have e : appendEquiv h (b :: w) ((consEquiv (w ++ [a]) hb).symm (thick.mk _ _ _ (u, v))) =
      Bimodule.opCongr (thickCongr _ _ (Bimodule.opCongr (consEquiv w hb).symm))
        ((thickExchangeEquiv (letter_ne h) (letter_ne hb) (bottSamelson k w)).symm
          (thick.mk _ _ _ (appendEquiv h w u, appendEquiv h w v))) := by
    rw [appendEquiv, dif_pos hb]
    simp [thickCongr]
  rw [appendEquiv_eq h w u, appendEquiv_eq h w v, thickExchangeEquiv_symm_mk,
    appendEquiv_eq h (b :: w)] at e
  simp [Bimodule.opCongr, thickCongr] at e
  have e₀ := congrArg thick.fst e
  have e₁ := congrArg thick.snd e
  simp only [thick.fst_mk, thick.snd_mk, EmbeddingLike.apply_eq_iff_eq] at e₀ e₁
  exact ⟨e₀, e₁⟩

/-- For the empty word the coefficients are the change of basis of the thick edge. -/
theorem append_nil (u v : regular k) :
    (toPolynomial (appendFst h [] ((consEquiv [] h).symm (thick.mk _ _ _ (u, v)))),
      toPolynomial (appendSnd h [] ((consEquiv [] h).symm (thick.mk _ _ _ (u, v))))) =
      changeBasis ⟨a, by omega⟩ ⟨a + 1, h⟩ (toPolynomial u, toPolynomial v) := by
  obtain ⟨⟨p, q⟩, hpq⟩ : ∃ z, changeBasis ⟨a, by omega⟩ ⟨a + 1, h⟩
      (toPolynomial u, toPolynomial v) = z := ⟨_, rfl⟩
  have e₁ : (thickRegularOpEquiv (letter_ne h)).symm (thick.mk _ _ _ (u, v)) =
      (thick _ _ (regular k)).toOp
        (thick.mk _ _ _ (toPolynomial.symm p, toPolynomial.symm q)) := by
    rw [LinearEquiv.symm_apply_eq]
    refine Eq.symm (thick.coordinates.injective ?_)
    have e₂ := changeBasis_changeBasis (letter_ne h) (toPolynomial u, toPolynomial v)
    rw [hpq] at e₂
    exact Prod.ext (congrArg Prod.fst e₂) (congrArg Prod.snd e₂)
  have e : appendEquiv h [] ((consEquiv [] h).symm (thick.mk _ _ _ (u, v))) =
      (thick _ _ (bottSamelson k []).op).toOp (thick.mk _ _ _
        ((bottSamelson k []).toOp (toPolynomial.symm p),
          (bottSamelson k []).toOp (toPolynomial.symm q))) := by
    rw [appendEquiv]
    refine (LinearEquiv.trans_apply _).trans ?_
    refine (congrArg ((thickRegularOpEquiv (letter_ne h)).symm.trans
      (Bimodule.opCongr (thickCongr _ _ regularOpEquiv.symm)))
      ((consEquiv [] h).apply_symm_apply _)).trans ?_
    refine (congrArg (Bimodule.opCongr (thickCongr _ _ regularOpEquiv.symm)) e₁).trans ?_
    rfl
  rw [appendEquiv_eq, EmbeddingLike.apply_eq_iff_eq] at e
  rw [hpq]
  exact Prod.ext
    (congrArg (fun x => toPolynomial ((bottSamelson k []).toOp.symm (thick.fst x))) e)
    (congrArg (fun x => toPolynomial ((bottSamelson k []).toOp.symm (thick.snd x))) e)

/-- A coefficient of the last letter: additive, linear for the left variables and acting
coefficientwise above the letters before. -/
structure IsAppendPart (π : ∀ w, bottSamelson k (w ++ [a]) →+ bottSamelson k w) : Prop where
  left : ∀ w p z, π w ((X (.inl p) : Sides k) • z) = (X (.inl p) : Sides k) • π w z
  cons : ∀ {b : ℕ} (hb : b + 1 < k) (w : List ℕ) (u v : bottSamelson k (w ++ [a])),
    π (b :: w) ((consEquiv (w ++ [a]) hb).symm (thick.mk _ _ _ (u, v))) =
      (consEquiv w hb).symm (thick.mk _ _ _ (π w u, π w v))

/-- The first coefficient is a part of the last letter. -/
theorem isAppendPart_appendFst : IsAppendPart (k := k) (appendFst h) where
  left w p z := appendFst_left h w p z
  cons hb w u v := (append_cons h hb w u v).1

/-- The second coefficient is a part of the last letter. -/
theorem isAppendPart_appendSnd : IsAppendPart (k := k) (appendSnd h) where
  left w p z := appendSnd_left h w p z
  cons hb w u v := (append_cons h hb w u v).2

/-! ### Naturality of the elementary maps -/

section Natural

variable {i j l m : Fin k} {M M' : Bimodule k}

/-- An additive map applied to both coefficients. -/
noncomputable def thickCoefficientwise (i j : Fin k) (g : M →+ M') : thick i j M →+ thick i j M' :=
  (thick.mk i j M').comp ((g.comp thick.fst).prod (g.comp thick.snd))

/-- An additive map applied coefficientwise, evaluated. -/
@[simp]
theorem thickCoefficientwise_apply (g : M →+ M') (z : thick i j M) :
    thickCoefficientwise i j g z = thick.mk i j M' (g (thick.fst z), g (thick.snd z)) := rfl

variable (g : M →+ M') (hg : ∀ p z, g ((X (.inl p) : Sides k) • z) = (X (.inl p) : Sides k) • g z)

include hg in
/-- The unit map commutes with maps applied coefficientwise. -/
theorem unitMap_natural (hij : i ≠ j) (z : M) :
    thickCoefficientwise i j g (unitMap i j M hij z) = unitMap i j M' hij (g z) := by
  simp [unitMap, hg]

include hg in
/-- The counit map commutes with maps applied coefficientwise. -/
theorem counitMap_natural (hij : i ≠ j) (z : thick i j M) :
    g (counitMap i j M hij z) = counitMap i j M' hij (thickCoefficientwise i j g z) := by
  simp [counitMap, hg]

/-- The splitting map commutes with maps applied coefficientwise. -/
theorem splitMap_natural (hij : i ≠ j) (z : thick i j M) :
    thickCoefficientwise i j (thickCoefficientwise i j g) (splitMap i j M hij z) =
      splitMap i j M' hij (thickCoefficientwise i j g z) := by
  simp [splitMap]

/-- The merging map commutes with maps applied coefficientwise. -/
theorem mergeMap_natural (hij : i ≠ j) (z : thick i j (thick i j M)) :
    thickCoefficientwise i j g (mergeMap i j M hij z) =
      mergeMap i j M' hij (thickCoefficientwise i j (thickCoefficientwise i j g) z) := by
  simp [mergeMap]

/-- The exchange of distant thick edges commutes with maps applied coefficientwise. -/
theorem thickCommEquiv_natural (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (z : thick i j (thick l m M)) :
    thickCoefficientwise l m (thickCoefficientwise i j g)
      (thickCommEquiv hij hlm hil him hjl hjm M z) =
      thickCommEquiv hij hlm hil him hjl hjm M'
        (thickCoefficientwise i j (thickCoefficientwise l m g) z) := rfl

include hg in
/-- The braid map commutes with maps applied coefficientwise. -/
theorem braidMap_natural (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (z : thick i j (thick j l (thick i j M))) :
    thickCoefficientwise j l (thickCoefficientwise i j (thickCoefficientwise j l g))
      (braidMap i j l M hij hjl hil z) =
      braidMap i j l M' hij hjl hil
        (thickCoefficientwise i j (thickCoefficientwise j l (thickCoefficientwise i j g)) z) := by
  simp [braidMap, mk₃, hg]

/-- The braid map backwards commutes with maps applied coefficientwise. -/
theorem braidMapBack_natural (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (z : thick j l (thick i j (thick j l M))) :
    thickCoefficientwise i j (thickCoefficientwise j l (thickCoefficientwise i j g))
      (braidMapBack i j l M hij hjl hil z) =
      braidMapBack i j l M' hij hjl hil
        (thickCoefficientwise j l (thickCoefficientwise i j (thickCoefficientwise j l g)) z) := by
  simp [braidMapBack, mk₃]

end Natural

variable {h}

/-- A part of the last letter acts coefficientwise below one letter. -/
theorem IsAppendPart.consEquiv_apply {π : ∀ w, bottSamelson k (w ++ [a]) →+ bottSamelson k w}
    (hπ : IsAppendPart π) {b : ℕ} (hb : b + 1 < k) (w : List ℕ)
    (z : bottSamelson k ((b :: w) ++ [a])) :
    consEquiv w hb (π (b :: w) z) = thickCoefficientwise _ _ (π w) (consEquiv (w ++ [a]) hb z) := by
  obtain ⟨⟨u, v⟩, hz⟩ : ∃ u, thick.mk _ _ _ u = consEquiv (w ++ [a]) hb z :=
    ⟨_, thick.mk_fst_snd _⟩
  obtain rfl := (LinearEquiv.eq_symm_apply _).2 hz.symm
  rw [hπ.cons hb, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp

/-- A part of the last letter acts coefficientwise below two letters. -/
theorem IsAppendPart.consEquiv₂_apply {π : ∀ w, bottSamelson k (w ++ [a]) →+ bottSamelson k w}
    (hπ : IsAppendPart π) {b c : ℕ} (hb : b + 1 < k) (hc : c + 1 < k) (w : List ℕ)
    (z : bottSamelson k ((b :: c :: w) ++ [a])) :
    consEquiv₂ w hb hc (π (b :: c :: w) z) =
      thickCoefficientwise _ _ (thickCoefficientwise _ _ (π w))
        (consEquiv₂ (w ++ [a]) hb hc z) := by
  refine (congrArg (thickCongr _ _ (consEquiv w hc)) (hπ.consEquiv_apply hb (c :: w) z)).trans ?_
  refine thick.ext ?_ ?_ <;> exact hπ.consEquiv_apply hc w _

/-- A part of the last letter acts coefficientwise below three letters. -/
theorem IsAppendPart.consEquiv₃_apply {π : ∀ w, bottSamelson k (w ++ [a]) →+ bottSamelson k w}
    (hπ : IsAppendPart π) {b c d : ℕ} (hb : b + 1 < k) (hc : c + 1 < k) (hd : d + 1 < k)
    (w : List ℕ) (z : bottSamelson k ((b :: c :: d :: w) ++ [a])) :
    consEquiv₃ w hb hc hd (π (b :: c :: d :: w) z) =
      thickCoefficientwise _ _ (thickCoefficientwise _ _ (thickCoefficientwise _ _ (π w)))
        (consEquiv₃ (w ++ [a]) hb hc hd z) := by
  refine (congrArg (thickCongr _ _ (consEquiv₂ w hc hd))
    (hπ.consEquiv_apply hb (c :: d :: w) z)).trans ?_
  refine thick.ext ?_ ?_ <;> exact hπ.consEquiv₂_apply hc hd w _

/-- The letters of the words of a generated map lie on the strands together. -/
theorem Generated.letters_iff {v v' : List ℕ}
    {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'} (hf : Generated k f) :
    (∀ x ∈ v, x + 1 < k) ↔ ∀ x ∈ v', x + 1 < k := by
  induction hf with
  | id => exact Iff.rfl
  | comp _ _ ih ih' => exact ih.trans ih'
  | cons hb _ ih => simp [hb, ih]
  | variableMul => exact Iff.rfl
  | _ => simp [*]

/-- A generated map with one more letter at the end. -/
theorem exists_appended {v v' : List ℕ} {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    (hf : Generated k f) (hv : ∀ x ∈ v, x + 1 < k) (a : ℕ) :
    ∃ f' : bottSamelson k (v ++ [a]) →ₗ[Sides k] bottSamelson k (v' ++ [a]), Generated k f' ∧
      ∀ π, IsAppendPart (k := k) (a := a) π → ∀ z, π v' (f' z) = f (π v z) := by
  induction hf with
  | id v => exact ⟨_, .id _, fun π _ z => rfl⟩
  | @comp v v' v'' f g hf hg ih ih' =>
    obtain ⟨f', hf', e⟩ := ih hv
    obtain ⟨g', hg', e'⟩ := ih' (hf.letters_iff.1 hv)
    exact ⟨g'.comp f', hf'.comp hg', fun π hπ z => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e' π hπ, e π hπ]⟩
  | @cons b hb v v' f hf ih =>
    obtain ⟨f', hf', e⟩ := ih fun x hx => hv x (List.mem_cons_of_mem b hx)
    refine ⟨consMap hb f', .cons hb hf', fun π hπ z => ?_⟩
    refine (consEquiv v' hb).injective ?_
    rw [hπ.consEquiv_apply hb]
    obtain ⟨⟨u, w⟩, hz⟩ : ∃ u, thick.mk _ _ _ u = consEquiv (v ++ [a]) hb z :=
      ⟨_, thick.mk_fst_snd _⟩
    simp [consMap, hπ.consEquiv_apply hb, ← hz, e π hπ]
  | variableMul v x =>
    rcases x with p | p
    · exact ⟨_, .variableMul _ (.inl p), fun π hπ z => by simp [hπ.left]⟩
    induction v with
    | nil => exact ⟨_, .variableMul _ (.inl p), fun π hπ z => by
        show π [] ((X (.inl p) : Sides k) • z) = (X (.inr p) : Sides k) • π [] z
        rw [hπ.left]
        exact regular_left_smul p (π [] z)⟩
    | cons b v ih =>
      have hb := hv b (by simp)
      obtain ⟨f', hf', e⟩ := ih fun x hx => hv x (List.mem_cons_of_mem b hx)
      refine ⟨consMap hb f', .cons hb hf', fun π hπ z => (consEquiv v hb).injective ?_⟩
      obtain ⟨⟨u, w⟩, hz⟩ : ∃ u, thick.mk _ _ _ u = consEquiv (v ++ [a]) hb z :=
        ⟨_, thick.mk_fst_snd _⟩
      rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, hπ.consEquiv_apply hb,
        hπ.consEquiv_apply hb, ← hz, thickCoefficientwise_apply, thickCoefficientwise_apply,
          thick.variable_right]
      simp [consMap, ← hz, e π hπ]
  | @unit b hb v =>
    refine ⟨_, .unit hb (v ++ [a]), fun π hπ z => (consEquiv v hb).injective ?_⟩
    exact (hπ.consEquiv_apply hb v _).trans (by
      simpa using unitMap_natural (π v) (hπ.left v) (letter_ne hb) z)
  | @counit b hb v =>
    refine ⟨_, .counit hb (v ++ [a]), fun π hπ z => ?_⟩
    show π v (counitMap _ _ _ (letter_ne hb) (consEquiv _ hb z)) =
      counitMap _ _ _ (letter_ne hb) (consEquiv v hb (π _ z))
    rw [hπ.consEquiv_apply hb, counitMap_natural (π v) (hπ.left v)]
  | @split b hb v =>
    refine ⟨_, .split hb (v ++ [a]), fun π hπ z => (consEquiv₂ v hb hb).injective ?_⟩
    rw [hπ.consEquiv₂_apply hb hb]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [hπ.consEquiv_apply hb, ← splitMap_natural]
  | @merge b hb v =>
    refine ⟨_, .merge hb (v ++ [a]), fun π hπ z => (consEquiv v hb).injective ?_⟩
    rw [hπ.consEquiv_apply hb]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [hπ.consEquiv₂_apply hb hb, ← mergeMap_natural]
  | @exchange b c hb hc hbc v =>
    refine ⟨_, .exchange hb hc hbc (v ++ [a]), fun π hπ z => (consEquiv₂ v hc hb).injective ?_⟩
    rw [hπ.consEquiv₂_apply hc hb]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [hπ.consEquiv₂_apply hb hc, ← thickCommEquiv_natural]
  | @braid b hb v =>
    refine ⟨_, .braid hb (v ++ [a]), fun π hπ z =>
      (consEquiv₃ v hb (by omega) hb).injective ?_⟩
    rw [hπ.consEquiv₃_apply hb (by omega) hb]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [hπ.consEquiv₃_apply (by omega) hb (by omega), ← braidMap_natural _ (hπ.left v)]
  | @braidBack b hb v =>
    refine ⟨_, .braidBack hb (v ++ [a]), fun π hπ z =>
      (consEquiv₃ v (by omega) hb (by omega)).injective ?_⟩
    rw [hπ.consEquiv₃_apply (by omega) hb (by omega)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [hπ.consEquiv₃_apply hb (by omega) hb, ← braidMapBack_natural]

/-! ### Rotation -/

variable (h)

/-- An element of the bimodule of the empty word as a polynomial. -/
noncomputable def nilPolynomial : bottSamelson k [] ≃+ MvPolynomial (Fin k) ℚ :=
  toPolynomial

/-- The polynomial of the empty word turns scalars into their folds. -/
@[simp]
theorem nilPolynomial_smul (s : Sides k) (m : bottSamelson k []) :
    nilPolynomial (s • m) = fold k s * nilPolynomial m := rfl

/-- On a single letter the second coefficient of `1 ⊗ u` is the Demazure operator of `u`. -/
theorem nilPolynomial_appendSnd (u : bottSamelson k []) :
    nilPolynomial (appendSnd h [] ((consEquiv [] h).symm (thick.mk _ _ _ (u, 0)))) =
      Soergel.demazure ⟨a, by omega⟩ ⟨a + 1, h⟩ (nilPolynomial u) := by
  refine (congrArg Prod.snd (append_nil h u 0)).trans ?_
  rw [changeBasis_apply, map_zero toPolynomial, map_zero, mul_zero, add_zero]
  rfl

/-- The second coordinate of a single letter in terms of its two coefficients. -/
theorem consEquiv_nil_snd (z : bottSamelson k [a]) :
    nilPolynomial (thick.snd (consEquiv [] h z)) =
      Soergel.demazure ⟨a, by omega⟩ ⟨a + 1, h⟩ (nilPolynomial (appendFst h [] z)) +
        X (⟨a, by omega⟩ : Fin k) *
          Soergel.demazure ⟨a, by omega⟩ ⟨a + 1, h⟩ (nilPolynomial (appendSnd h [] z)) := by
  obtain ⟨z, rfl⟩ := (consEquiv [] h).symm.surjective z
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ u, thick.mk _ _ _ u = z := ⟨_, thick.mk_fst_snd z⟩
  have e := congrArg (changeBasis ⟨a, by omega⟩ ⟨a + 1, h⟩) (append_nil h u v)
  rw [changeBasis_changeBasis (letter_ne h), changeBasis_apply, Prod.mk.injEq] at e
  rw [LinearEquiv.apply_symm_apply]
  exact e.2.symm

/-- A map between a cup and a cap of the letter `a`. -/
theorem exists_capped {v v' : List ℕ}
    {g : bottSamelson k (a :: v) →ₗ[Sides k] bottSamelson k (a :: v')} (hg : Generated k g) :
    ∃ g' : bottSamelson k v →ₗ[Sides k] bottSamelson k v', Generated k g' ∧ ∀ z,
      g' z = thick.snd (consEquiv v' h (g ((consEquiv v h).symm
            (thick.mk _ _ _ (-((X (.inl ⟨a + 1, h⟩) : Sides k) • z), 0))))) +
        (X (.inl ⟨a, by omega⟩) : Sides k) • thick.snd (consEquiv v' h (g ((consEquiv v h).symm
            (thick.mk _ _ _ (z, 0))))) := by
  refine ⟨_, (((Generated.unit h v).comp (Generated.split h v)).comp (Generated.cons h hg)).comp
    ((Generated.merge h v').comp (Generated.counit h v')), fun z => ?_⟩
  simp [consMap, unitMap, splitMap, mergeMap, counitMap, consEquiv₂, thickCongr]

/-- A generated map from the empty word into `a :: w` gives one into `w ++ [a]` with the same
coefficient. -/
theorem exists_rotated_from_nil {w : List ℕ}
    {f : bottSamelson k [] →ₗ[Sides k] bottSamelson k (a :: w)} (hf : Generated k f) :
    ∃ f' : bottSamelson k [] →ₗ[Sides k] bottSamelson k (w ++ [a]), Generated k f' ∧
      ∀ one : bottSamelson k [], nilPolynomial one = 1 →
        appendSnd h w (f' one) = thick.snd (consEquiv w h (f one)) := by
  obtain ⟨g, hg, eg⟩ := exists_appended hf (by simp) a
  obtain ⟨f', hf', ef⟩ := exists_capped h (v := []) (v' := w ++ [a]) hg
  refine ⟨f', hf', fun one hone => ?_⟩
  have hval : ∀ u : bottSamelson k ([] ++ [a]),
      appendSnd h w (thick.snd (consEquiv (w ++ [a]) h (g u))) =
        thick.snd (consEquiv w h (f (appendSnd h [] u))) := fun u => by
    rw [← eg _ (isAppendPart_appendSnd h) u,
      (isAppendPart_appendSnd h).consEquiv_apply h w (g u)]
    rfl
  have h₁ : appendSnd h [] ((consEquiv [] h).symm
      (thick.mk _ _ _ (-((X (.inl ⟨a + 1, h⟩) : Sides k) • one), 0))) = one := by
    refine (nilPolynomial).injective ((nilPolynomial_appendSnd h _).trans ?_)
    rw [map_neg, nilPolynomial_smul, hone]
    simp [fold, Soergel.demazure_X_right (letter_ne h)]
  have h₀ : appendSnd h [] ((consEquiv [] h).symm (thick.mk _ _ _ (one, 0))) = 0 := by
    refine (nilPolynomial).injective ((nilPolynomial_appendSnd h _).trans ?_)
    rw [hone, Soergel.demazure_of_invariant (letter_ne h) (by simp)]
    exact (map_zero nilPolynomial).symm
  rw [ef, map_add, appendSnd_left, hval, hval, h₁, h₀]
  simp

/-- A generated map from `a :: w` into the empty word gives one from `w ++ [a]` with the same top
coefficient. -/
theorem exists_rotated_to_nil (N : ℕ) {w : List ℕ} (hw : ∀ x ∈ w, x + 1 < k)
    {g : bottSamelson k (a :: w) →ₗ[Sides k] bottSamelson k []} (hg : Generated k g) :
    ∃ g' : bottSamelson k (w ++ [a]) →ₗ[Sides k] bottSamelson k [], Generated k g' ∧
      ∀ z m, appendFst h w z = -((X (.inl ⟨a + 1, h⟩) : Sides k) • m) → appendSnd h w z = m →
        topCoefficient N k (g' z) = topCoefficient N k
          (g ((consEquiv w h).symm
            (thick.mk _ _ _ (-((X (.inr ⟨a + 1, h⟩) : Sides k) • m), m)))) := by
  obtain ⟨g₁, hg₁, eg⟩ := exists_appended hg
    (List.forall_mem_cons.2 ⟨h, hw⟩) a
  obtain ⟨g', hg', eg'⟩ := exists_capped h (v := w ++ [a]) (v' := []) hg₁
  refine ⟨g', hg', fun z m hz₀ hz₁ => ?_⟩
  set i : Fin k := ⟨a, by omega⟩
  set j : Fin k := ⟨a + 1, h⟩
  have hij : i ≠ j := letter_ne h
  let φ : thick i j (bottSamelson k w) →ₗ[Sides k] regular k :=
    g.comp (consEquiv w h).symm.toLinearMap
  let ψ : bottSamelson k w →+ regular k := φ.toAddMonoidHom.comp
    ((thick.mk i j _).comp ((AddMonoidHom.id _).prod (0 : bottSamelson k w →+ bottSamelson k w)))
  have hψ : IsThickDual i j ψ := isThickDual_restrict hij φ
  let θ : bottSamelson k w → MvPolynomial (Fin k) ℚ :=
    fun u => Soergel.demazure i j (toPolynomial (ψ u))
  have hg₀ : ∀ π, IsAppendPart (k := k) (a := a) π → ∀ u : bottSamelson k (w ++ [a]),
      π [] (g₁ ((consEquiv (w ++ [a]) h).symm (thick.mk _ _ _ (u, 0)))) = ψ (π w u) := by
    intro π hπ u
    refine (eg π hπ _).trans ?_
    rw [hπ.cons h, map_zero]
    rfl
  have hsnd : ∀ u : bottSamelson k (w ++ [a]), nilPolynomial
      (thick.snd (consEquiv [] h (g₁ ((consEquiv (w ++ [a]) h).symm
        (thick.mk _ _ _ (u, 0)))))) = θ (appendFst h w u) + X i * θ (appendSnd h w u) := by
    intro u
    refine (consEquiv_nil_snd h _).trans ?_
    rw [hg₀ _ (isAppendPart_appendFst h), hg₀ _ (isAppendPart_appendSnd h)]
    rfl
  have lin : ∀ u v, θ (u + v) = θ u + θ v := fun u v => by
    simp only [θ]
    rw [map_add ψ, map_add toPolynomial, map_add]
  have neg : ∀ u, θ (-u) = -θ u := fun u => by
    simp only [θ]
    rw [map_neg ψ, map_neg toPolynomial, map_neg]
  have θsum : θ (sumLeft i j • (X (.inl j) : Sides k) • m) =
      (X i + X j) * θ ((X (.inl j) : Sides k) • m) := by
    simp only [θ]
    rw [hψ.sum, toPolynomial_smul]
    simp only [sumLeft, fold, map_add, rename_X, Sum.elim_inl, id_eq]
    exact Soergel.demazure_invariant_mul hij (by simp [add_comm]) _
  have θsum' : θ (sumLeft i j • m) = (X i + X j) * θ m := by
    simp only [θ]
    rw [hψ.sum, toPolynomial_smul]
    simp only [sumLeft, fold, map_add, rename_X, Sum.elim_inl, id_eq]
    exact Soergel.demazure_invariant_mul hij (by simp [add_comm]) _
  have θprod : θ (prodLeft i j • m) = X i * X j * θ m := by
    simp only [θ]
    rw [hψ.prod, toPolynomial_smul]
    simp only [prodLeft, fold, map_mul, rename_X, Sum.elim_inl, id_eq]
    exact Soergel.demazure_invariant_mul hij (by simp [mul_comm]) _
  have hjj : θ ((X (.inl j) : Sides k) • (X (.inl j) : Sides k) • m) =
      (X i + X j) * θ ((X (.inl j) : Sides k) • m) - X i * X j * θ m := by
    rw [← θsum, ← θprod, eq_sub_iff_add_eq, ← lin]
    congr 1
    simp only [sumLeft, prodLeft]
    module
  have hi : θ ((X (.inl i) : Sides k) • m) =
      (X i + X j) * θ m - θ ((X (.inl j) : Sides k) • m) := by
    rw [← θsum', eq_sub_iff_add_eq, ← lin, sumLeft, add_smul]
  have left : nilPolynomial (g' z) =
      (X i - X j) * (θ ((X (.inl i) : Sides k) • m) - X j * θ m) := by
    rw [eg', map_add, nilPolynomial_smul, hsnd, hsnd, map_neg, map_neg, appendFst_left,
      appendSnd_left, hz₀, hz₁, smul_neg, neg_neg, neg, hjj, hi]
    simp only [fold, rename_X, Sum.elim_inl, id_eq]
    ring
  have right : nilPolynomial (g ((consEquiv w h).symm
      (thick.mk i j _ (-((X (.inr j) : Sides k) • m), m)))) =
      (X i - X j) * toPolynomial (ψ m) := by
    have hsplit : thick.mk i j _ (-((X (.inr j) : Sides k) • m), m) =
        (X (.inl i) : Sides k) • thick.mk i j _ (m, 0) -
          (X (.inr j) : Sides k) • thick.mk i j (bottSamelson k w) (m, 0) := by
      rw [thick.variable_left_self, thick.variable_right, ← map_sub]
      simp
    show toPolynomial (φ _) = _
    rw [hsplit, map_sub, map_smul, map_smul, map_sub, toPolynomial_smul, toPolynomial_smul,
      sub_mul]
    simp [fold, ψ]
  have key := topCoefficient_demazure (i := i) (j := j) N
    (toPolynomial (ψ ((X (.inl i) : Sides k) • m))) (toPolynomial (ψ m))
  change topCoefficient N k (toPolynomial.symm
    ((X i - X j) * (θ ((X (.inl i) : Sides k) • m) - X j * θ m))) = _ at key
  rw [← left, ← right] at key
  exact key

/-- An isomorphism of bimodules carries the kernel of the pairing to that of the other. -/
theorem map_mem_pairingKernel_iff (N : ℕ) {M M' : Bimodule k} (e : M ≃ₗ[Sides k] M')
    {m : invariants M} {z : invariants M'} (hz : e m.1 = z.1) :
    z ∈ pairingKernel N M' ↔ m ∈ pairingKernel N M := by
  constructor
  · intro hk φ
    simpa [← hz] using hk (φ.comp e.symm.toLinearMap)
  · intro hk φ
    simpa [← hz] using hk (φ.comp e.toLinearMap)

/-- An invariant of `w ++ [a]` is determined by its coefficient of `1 ⊗ xᵢ`. -/
theorem appendFst_of_mem_invariants {w : List ℕ} {z : bottSamelson k (w ++ [a])}
    (hz : z ∈ invariants (bottSamelson k (w ++ [a]))) :
    appendSnd h w z ∈ thickInvariants ⟨a, by omega⟩ ⟨a + 1, h⟩ (bottSamelson k w) ∧
      appendFst h w z = -((X (.inl ⟨a + 1, h⟩) : Sides k) • appendSnd h w z) := by
  have hinv := map_mem_invariants (appendEquiv h w).toLinearMap hz
  rw [LinearEquiv.coe_coe, appendEquiv_eq, toOp_mem_invariants_iff] at hinv
  obtain ⟨h₁, h₂⟩ := eq_mk_of_mem_invariants (letter_ne h) hinv
  rw [thick.snd_mk, toOp_mem_thickInvariants_iff] at h₁
  refine ⟨h₁, (bottSamelson k w).toOp.injective ?_⟩
  have h₃ := congrArg thick.fst h₂
  simp only [thick.fst_mk, thick.snd_mk, Bimodule.toOp_smul, rename_X, Sum.swap_inr] at h₃
  rw [h₃, map_neg]

/-- Rotation keeps the trace quotient: classes with the same coefficient correspond. -/
theorem exists_rotationEquiv (N : ℕ) (w : List ℕ) :
    ∃ e : traceQuotient N (bottSamelson k (a :: w)) ≃ₗ[ℚ]
        traceQuotient N (bottSamelson k (w ++ [a])),
      ∀ (y : invariants (bottSamelson k (a :: w))) (z : invariants (bottSamelson k (w ++ [a]))),
        appendSnd h w z.1 = thick.snd (consEquiv w h y.1) →
          e (Submodule.Quotient.mk y) = Submodule.Quotient.mk z := by
  have hij := letter_ne h
  have hy : ∀ y : invariants (bottSamelson k (a :: w)),
      thick.snd (consEquiv w h y.1) ∈ thickInvariants ⟨a, by omega⟩ ⟨a + 1, h⟩ (bottSamelson k w) ∧
        consEquiv w h y.1 = thick.mk ⟨a, by omega⟩ ⟨a + 1, h⟩ (bottSamelson k w)
          (-((X (.inr ⟨a + 1, h⟩) : Sides k) • thick.snd (consEquiv w h y.1)),
            thick.snd (consEquiv w h y.1)) := fun y =>
    eq_mk_of_mem_invariants hij (map_mem_invariants (consEquiv w h).toLinearMap y.2)
  have hz := fun z : invariants (bottSamelson k (w ++ [a])) =>
    appendFst_of_mem_invariants h z.2
  have ext_z : ∀ z z' : invariants (bottSamelson k (w ++ [a])),
      appendSnd h w z.1 = appendSnd h w z'.1 → z = z' := fun z z' e =>
    Subtype.ext (append_ext h (by rw [(hz z).2, (hz z').2, e]) e)
  have ext_y : ∀ y y' : invariants (bottSamelson k (a :: w)),
      thick.snd (consEquiv w h y.1) = thick.snd (consEquiv w h y'.1) → y = y' := fun y y' e =>
    Subtype.ext ((consEquiv w h).injective (by rw [(hy y).2, (hy y').2, e]))
  have from_y : ∀ y : invariants (bottSamelson k (a :: w)),
      ∃ z : invariants (bottSamelson k (w ++ [a])),
        appendSnd h w z.1 = thick.snd (consEquiv w h y.1) := fun y => by
    have hm := (toOp_mem_thickInvariants_iff _).2 (hy y).1
    have hinv := (toOp_mem_invariants_iff _).2 (mk_mem_invariants hij hm)
    refine ⟨⟨_, map_mem_invariants (appendEquiv h w).symm.toLinearMap hinv⟩, ?_⟩
    simp [appendSnd]
  choose τ hτ using from_y
  have τ_add : ∀ y y', τ (y + y') = τ y + τ y' := fun y y' =>
    ext_z _ _ (by simp [hτ])
  let t : invariants (bottSamelson k (a :: w)) →ₗ[ℚ] invariants (bottSamelson k (w ++ [a])) :=
    (AddMonoidHom.mk' τ τ_add).toRatLinearMap
  have bij : Function.Bijective t := by
    refine ⟨fun y y' e => ext_y y y' ?_, fun z => ?_⟩
    · rw [← hτ, ← hτ]
      exact congrArg (fun x => appendSnd h w x.1) e
    · have hinv := map_mem_invariants (consEquiv w h).symm.toLinearMap
        (mk_mem_invariants hij (hz z).1)
      refine ⟨⟨_, hinv⟩, ext_z _ _ ((hτ _).trans ?_)⟩
      simp
  have ker : ∀ y, t y ∈ pairingKernel N (bottSamelson k (w ++ [a])) ↔
      y ∈ pairingKernel N (bottSamelson k (a :: w)) := fun y => by
    have hm := (hy y).1
    rw [← map_mem_pairingKernel_iff N (consEquiv w h) (m := y)
      (z := ⟨_, mk_mem_invariants hij hm⟩) (hy y).2,
      mk_mem_pairingKernel_iff N hij ⟨_, hm⟩, ← toOp_mem_thickKernel_iff N hij ⟨_, hm⟩,
      ← mk_mem_pairingKernel_iff N hij,
      ← toOp_mem_pairingKernel_iff N (M := thick _ _ (bottSamelson k w).op)]
    refine (map_mem_pairingKernel_iff N (appendEquiv h w) (m := t y) ?_).symm
    show appendEquiv h w (τ y).1 = _
    rw [appendEquiv_eq, (hz (τ y)).2, hτ]
    simp [rename_X]
  let t' := LinearEquiv.ofBijective t bij
  refine ⟨(Submodule.Quotient.restrictScalarsEquiv ℚ _).symm.trans
    ((Submodule.Quotient.equiv ((pairingKernel N (bottSamelson k (a :: w))).restrictScalars ℚ)
      ((pairingKernel N (bottSamelson k (w ++ [a]))).restrictScalars ℚ) t' ?_).trans
    (Submodule.Quotient.restrictScalarsEquiv ℚ _)), fun y z e => ?_⟩
  · ext z
    obtain ⟨y, rfl⟩ := t'.surjective z
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    exact (ker y).symm
  · refine congrArg Submodule.Quotient.mk (ext_z _ z ?_)
    exact (hτ y).trans e.symm

end Vinyl

end GlFoam
