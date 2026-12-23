import Canon.Lemmas.KLR.Positivity.RedStrandBraid
import Canon.KLR.OrientedDatum

/-!
# Webster's algebra as a quotient of the algebra of a larger quiver

For a quiver on `I` and red strands with weights `λ_1, …, λ_l`, let the larger quiver have the
extra vertices `1', …, l'`, `λ_m^i` arrows from `m'` to `i` and one arrow from `m'` to `m''` for
`m < m''`. Killing the dots on the red strands and their crossings with each other maps its
Khovanov–Lauda–Rouquier algebra, for one strand of each extra colour, onto `T^λ`, degree by
degree.

* `KLR.redStrandQuiver`, `KLR.redStrandForm`: the larger quiver and its form.
* `KLR.StendhalAlgebra.ofRedStrands`, `KLR.TensorProductAlgebra.ofRedStrands`: the homomorphisms.
* `KLR.TensorProductAlgebra.map_grading_ofRedStrands`: it is onto in every degree.
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff orientedDatum)
open StendhalTriple (allLabels)

variable {I : Type u} {l : ℕ}

/-- The quiver with the red strands as further vertices: `lam m i` arrows from the `m`-th red
strand to `i` and one arrow between two red strands, from left to right. -/
@[implicit_reducible]
def redStrandQuiver (Γ : Quiver.{0} I) (lam : Fin l → I → ℕ) : Quiver.{0} (I ⊕ Fin l) where
  Hom
    | Sum.inl i, Sum.inl j => Γ.Hom i j
    | Sum.inl _, Sum.inr _ => PEmpty
    | Sum.inr m, Sum.inl i => Fin (lam m i)
    | Sum.inr m, Sum.inr m' => PLift (m < m')

/-- The form on the labels of all strands: that of `I`, minus the degree of a crossing for a
black and a red label, and the form of a complete graph for two red labels. -/
def redStrandForm (c : I → I → ℤ) (lam : Fin l → I → ℕ) : I ⊕ Fin l → I ⊕ Fin l → ℤ
  | Sum.inl i, Sum.inl j => c i j
  | Sum.inl i, Sum.inr m => -(lam m i)
  | Sum.inr m, Sum.inl i => -(lam m i)
  | Sum.inr m, Sum.inr m' => if m = m' then 2 else -1

variable (Γ : Quiver.{0} I) (lam : Fin l → I → ℕ)

/-- A height that rises along the arrows of a quiver between different vertices gives one for
the larger quiver. -/
theorem redStrandQuiver_rank {ρ : I → ℕ}
    (h : ∀ i j, i ≠ j → Nat.card (Γ.Hom i j) ≠ 0 → ρ i < ρ j) (x y : I ⊕ Fin l) (hxy : x ≠ y)
    (hne : Nat.card ((redStrandQuiver Γ lam).Hom x y) ≠ 0) :
    Sum.elim (fun i => l + ρ i) (fun m : Fin l => (m : ℕ)) x <
      Sum.elim (fun i => l + ρ i) (fun m : Fin l => (m : ℕ)) y := by
  rcases x with i | m <;> rcases y with j | m' <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · exact Nat.add_lt_add_left (h i j (fun e => hxy (congrArg _ e)) hne) l
  · exact absurd (Nat.card_of_isEmpty (α := PEmpty)) hne
  · have := m.isLt
    omega
  · obtain ⟨⟨e⟩, -⟩ := Nat.card_ne_zero.1 hne
    exact Fin.lt_def.1 e.down

/-- The form is `2` on the diagonal. -/
theorem redStrandForm_self {c : I → I → ℤ} (hc : ∀ i, c i i = 2) (x : I ⊕ Fin l) :
    redStrandForm c lam x x = 2 := by
  rcases x with i | m
  · exact hc i
  · exact if_pos rfl

/-- The form is that of the larger quiver. -/
theorem redStrandForm_eq {c : I → I → ℤ} (hc : ∀ i j, i ≠ j →
      c i j = -((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ))
    {x y : I ⊕ Fin l} (hxy : x ≠ y) :
    redStrandForm c lam x y = -((Nat.card ((redStrandQuiver Γ lam).Hom x y) +
      Nat.card ((redStrandQuiver Γ lam).Hom y x) : ℕ) : ℤ) := by
  rcases x with i | m <;> rcases y with j | m'
  · exact hc i j fun e => hxy (congrArg _ e)
  · show -((lam m' i : ℕ) : ℤ) = -((Nat.card PEmpty + Nat.card (Fin (lam m' i)) : ℕ) : ℤ)
    simp
  · show -((lam m j : ℕ) : ℤ) = -((Nat.card (Fin (lam m j)) + Nat.card PEmpty : ℕ) : ℤ)
    simp
  · show (if m = m' then (2 : ℤ) else -1) =
      -((Nat.card (PLift (m < m')) + Nat.card (PLift (m' < m)) : ℕ) : ℤ)
    rw [KLRAlgebra.card_plift_prop, KLRAlgebra.card_plift_prop]
    have hne : m ≠ m' := fun e => hxy (congrArg _ e)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_neg hne, if_pos h, if_neg h.not_gt]
      rfl
    · rw [if_neg hne, if_neg h.not_gt, if_pos h]
      rfl

variable {k : Type v} [CommRing k]

/-- The coefficient of `v ^ n` in `(v - u) ^ n` is `1`. -/
theorem coeff_single_one_pow (n : ℕ) :
    ((MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ n).coeff
      (Finsupp.single 1 n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_mul_X',
      MvPolynomial.coeff_mul_X']
    simp [ih]

/-- The matrix of the larger quiver restricts to the relations of Stendhal diagrams. -/
theorem isRedStrandDatum_orientedDatum :
    StendhalAlgebra.IsRedStrandDatum (orientedDatum (k := k) Γ) lam
      (orientedDatum (redStrandQuiver Γ lam)) where
  black i j hij := by
    unfold orientedDatum
    rw [if_neg hij, if_neg fun e => hij (Sum.inl_injective e)]
    rfl
  blackRed i m r := by
    have hne : (Sum.inl i : I ⊕ Fin l) ≠ Sum.inr m := Sum.inl_ne_inr
    have h0 : Nat.card ((redStrandQuiver Γ lam).Hom (Sum.inl i) (Sum.inr m)) = 0 :=
      Nat.card_of_isEmpty (α := PEmpty)
    have h1 : Nat.card ((redStrandQuiver Γ lam).Hom (Sum.inr m) (Sum.inl i)) = lam m i :=
      Nat.card_fin _
    split_ifs with hr
    · have h := KLRAlgebra.coeff_single_orientedDatum (k := k) (redStrandQuiver Γ lam) hne
      rwa [h0, h1, zero_add, pow_zero, ← hr] at h
    · have h := KLRAlgebra.orientedDatum_isHomogeneous (k := k) (redStrandQuiver Γ lam) hne
      rw [h0, h1, zero_add] at h
      exact h.coeff_eq_zero (by simpa [Finsupp.degree_single] using hr)
  redBlack i m r := by
    have hne : (Sum.inr m : I ⊕ Fin l) ≠ Sum.inl i := Sum.inr_ne_inl
    have h0 : Nat.card ((redStrandQuiver Γ lam).Hom (Sum.inl i) (Sum.inr m)) = 0 :=
      Nat.card_of_isEmpty (α := PEmpty)
    have h1 : Nat.card ((redStrandQuiver Γ lam).Hom (Sum.inr m) (Sum.inl i)) = lam m i :=
      Nat.card_fin _
    split_ifs with hr
    · subst hr
      unfold orientedDatum
      rw [if_neg hne, h0, h1, add_zero, ← mul_pow, neg_one_mul, neg_sub, coeff_single_one_pow]
    · have h := KLRAlgebra.orientedDatum_isHomogeneous (k := k) (redStrandQuiver Γ lam) hne
      rw [h0, h1, add_zero] at h
      exact h.coeff_eq_zero (by simpa [Finsupp.degree_single] using hr)
  red m m' hne := by
    have hne' : (Sum.inr m : I ⊕ Fin l) ≠ Sum.inr m' := fun e => hne (Sum.inr_injective e)
    have h0 : Nat.card ((redStrandQuiver Γ lam).Hom (Sum.inr m) (Sum.inr m')) +
        Nat.card ((redStrandQuiver Γ lam).Hom (Sum.inr m') (Sum.inr m)) ≠ 0 := by
      change Nat.card (PLift (m < m')) + Nat.card (PLift (m' < m)) ≠ 0
      rw [KLRAlgebra.card_plift_prop, KLRAlgebra.card_plift_prop]
      rcases lt_or_gt_of_ne hne with h | h <;> simp [h]
    exact (KLRAlgebra.orientedDatum_isHomogeneous (k := k) (redStrandQuiver Γ lam)
      hne').coeff_eq_zero (by simpa using h0.symm)

namespace StendhalAlgebra

variable (Q : I → I → MvPolynomial (Fin 2) k) {Q' : I ⊕ Fin l → I ⊕ Fin l → MvPolynomial (Fin 2) k}
  {ν : Multiset I}

/-- The values of the generators. -/
noncomputable def redStrandValue :
    KLRAlgebra.Gen (allLabels l ν) → StendhalAlgebra Q lam ν :=
  Sum.elim (imageIdem Q lam) (Sum.elim (fun x => imageDot Q lam x.1 x.2)
    fun x => imageCross Q lam x.1 x.2)

variable {Q lam}

/-- The values of the generators satisfy the relations. -/
theorem IsRedStrandDatum.lift_eq (hQ : IsRedStrandDatum Q lam Q')
    ⦃p q : FreeAlgebra k (KLRAlgebra.Gen (allLabels l ν))⦄
    (h : KLRAlgebra.Rel Q' (allLabels l ν) p q) :
    FreeAlgebra.lift k (redStrandValue lam Q) p = FreeAlgebra.lift k (redStrandValue lam Q) q := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ |
    ⟨a, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩ | ⟨a, i, he, rfl, rfl⟩ | ⟨a, i, he, rfl, rfl⟩ |
    ⟨a, b, i, hab, rfl, rfl⟩ | ⟨a, b, i, hb1, hb2, rfl, rfl⟩ | ⟨a, i, he, rfl, rfl⟩ |
    ⟨a, i, he, rfl, rfl⟩ | ⟨a, i, he, rfl, rfl⟩ | ⟨a, i, he, rfl, rfl⟩ |
    ⟨a, b, i, hab, he, rfl, rfl⟩ | ⟨a, b, i, hab, he1, he2, rfl, rfl⟩ <;>
    simp only [map_mul, map_add, map_zero, map_one, KLRAlgebra.map_evalTwo,
      KLRAlgebra.map_divDiff, KLRAlgebra.idemF, KLRAlgebra.dotF, KLRAlgebra.crossF,
      FreeAlgebra.lift_ι_apply, redStrandValue, Sum.elim_inl, Sum.elim_inr]
  · exact imageIdem_mul_self Q lam i
  · exact imageIdem_mul_of_ne Q lam hij
  · refine ((AddMonoidHomClass.toAddMonoidHom (FreeAlgebra.lift k _)).map_finsum
      (Set.toFinite _)).trans ((finsum_congr fun i => ?_).trans (finsum_imageIdem Q lam))
    exact FreeAlgebra.lift_ι_apply _ _
  · exact imageIdem_mul_imageDot Q lam a i
  · exact imageIdem_mul_imageCross Q lam i
  · exact imageDot_mul_comm Q lam a b i
  · exact imageCross_square_of_eq Q lam he
  · exact hQ.imageCross_square he
  · exact imageCross_far Q lam (Or.inl hab) i
  · rw [imageCross_mul_imageDot Q lam b (Or.inr ⟨hb1, hb2⟩), Equiv.swap_apply_of_ne_of_ne hb1 hb2]
  · rw [imageCross_mul_imageDot Q lam (lo a) (Or.inl he), Equiv.swap_apply_left]
  · rw [imageCross_mul_imageDot Q lam (hi a) (Or.inl he), Equiv.swap_apply_right]
  · exact (imageCross_mul_imageDot_of_eq Q lam he).1
  · exact (imageCross_mul_imageDot_of_eq Q lam he).2
  · exact imageCross_braid Q lam hab i he
  · exact hQ.imageCross_braid_of_eq hab i he1 he2

/-- The homomorphism that kills the dots and the crossings of red strands. -/
noncomputable def ofRedStrands (hQ : IsRedStrandDatum Q lam Q') :
    KLRAlgebra Q' (allLabels l ν) →ₐ[k] StendhalAlgebra Q lam ν :=
  KLRAlgebra.lift Q' (redStrandValue lam Q) hQ.lift_eq

variable {c : I → I → ℤ}

/-- The value of a generator is `0` or a generator of the same degree. -/
theorem redStrandValue_eq (hc : ∀ i, c i i = 2) (g : KLRAlgebra.Gen (allLabels l ν)) :
    redStrandValue lam Q g = 0 ∨ ∃ g' : Gen lam ν,
      genDegree c 1 lam g' = KLRAlgebra.genDegree (redStrandForm c lam) g ∧
        redStrandValue lam Q g = mk Q lam (FreeAlgebra.ι k g') := by
  rcases g with i | ⟨p, i⟩ | ⟨p, i⟩ <;>
    by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
  · obtain ⟨s, rfl⟩ := hi'
    exact Or.inr ⟨Sum.inl s, rfl, imageIdem_withRedStrands Q lam s⟩
  · exact Or.inl (imageIdem_eq_zero Q lam hi')
  · obtain ⟨s, rfl⟩ := hi'
    obtain ⟨x | m, rfl⟩ := s.strandPos.surjective p
    · refine Or.inr ⟨Sum.inr (Sum.inl (x, s)), ?_, imageDot_black Q lam s x⟩
      simp [genDegree, KLRAlgebra.genDegree, s.withRedStrands_strandPos, redStrandForm, hc]
    · exact Or.inl (imageDot_red Q lam (s.withRedStrands_strandPos (Sum.inr m)))
  · exact Or.inl (imageDot_eq_zero Q lam p hi')
  · obtain ⟨s, rfl⟩ := hi'
    rcases s.pos_cases p with ⟨a, h, h1, h2⟩ | ⟨m, t, h, hp⟩ | ⟨m, r, h, hp⟩ | ⟨m, m', h1, h2⟩
    · refine Or.inr ⟨Sum.inr (Sum.inr (Sum.inl ⟨(a, s), h⟩)), ?_, imageCross_black h h1 h2⟩
      simp [genDegree, KLRAlgebra.genDegree, h1, h2, s.withRedStrands_strandPos, redStrandForm]
    · refine Or.inr ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), h⟩))), ?_,
        imageCross_up h hp⟩
      simp [genDegree, KLRAlgebra.genDegree, hp, h.hi_eq hp, s.withRedStrands_strandPos,
        redStrandForm]
    · refine Or.inr ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, r, s), h⟩))), ?_,
        imageCross_down h hp⟩
      simp [genDegree, KLRAlgebra.genDegree, h.lo_eq hp, h.hi_eq_red hp,
        s.withRedStrands_strandPos, redStrandForm, h.seq_eq]
    · exact Or.inl (imageCross_red Q lam h1 h2)
  · exact Or.inl (imageCross_eq_zero Q lam p hi')

/-- Every generator is the value of a generator of the same degree. -/
theorem exists_redStrandValue_eq (hc : ∀ i, c i i = 2) (g : Gen lam ν) :
    ∃ g' : KLRAlgebra.Gen (allLabels l ν),
      KLRAlgebra.genDegree (redStrandForm c lam) g' = genDegree c 1 lam g ∧
        redStrandValue lam Q g' = mk Q lam (FreeAlgebra.ι k g) := by
  rcases g with s | ⟨x, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact ⟨Sum.inl s.withRedStrands, rfl, imageIdem_withRedStrands Q lam s⟩
  · refine ⟨Sum.inr (Sum.inl (s.strandPos (Sum.inl x), s.withRedStrands)), ?_,
      imageDot_black Q lam s x⟩
    simp [genDegree, KLRAlgebra.genDegree, s.withRedStrands_strandPos, redStrandForm, hc]
  · obtain ⟨p, h1, h2⟩ := s.pos_of_adjacent h
    refine ⟨Sum.inr (Sum.inr (p, s.withRedStrands)), ?_, imageCross_black h h1 h2⟩
    simp [genDegree, KLRAlgebra.genDegree, h1, h2, s.withRedStrands_strandPos, redStrandForm]
  · obtain ⟨p, hp, -⟩ := h.exists_pos
    refine ⟨Sum.inr (Sum.inr (p, s.withRedStrands)), ?_, imageCross_up h hp⟩
    simp [genDegree, KLRAlgebra.genDegree, hp, h.hi_eq hp, s.withRedStrands_strandPos,
      redStrandForm]
  · obtain ⟨p, hp, -⟩ := h.exists_pos
    refine ⟨Sum.inr (Sum.inr (p, t.withRedStrands)), ?_, imageCross_down h hp⟩
    simp [genDegree, KLRAlgebra.genDegree, h.lo_eq hp, h.hi_eq_red hp,
      t.withRedStrands_strandPos, redStrandForm]
    exact congrArg (lam m) (congrFun (congrArg Subtype.val h.seq_eq) _)

/-- The homomorphism on a generator. -/
theorem ofRedStrands_mk_ι (hQ : IsRedStrandDatum Q lam Q')
    (g : KLRAlgebra.Gen (allLabels l ν)) :
    ofRedStrands hQ (KLRAlgebra.mk Q' (FreeAlgebra.ι k g)) = redStrandValue lam Q g := by
  rw [ofRedStrands, KLRAlgebra.lift_mk, FreeAlgebra.lift_ι_apply]

/-- The homomorphism is onto in every degree. -/
theorem map_grading_ofRedStrands (hQ : IsRedStrandDatum Q lam Q') (hc : ∀ i, c i i = 2) (n : ℤ) :
    (KLRAlgebra.grading (redStrandForm c lam) Q' (allLabels l ν) n).map
        (ofRedStrands hQ).toLinearMap = grading c 1 Q lam ν n := by
  unfold KLRAlgebra.grading grading
  rw [Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
    suffices h : (w.map (ofRedStrands hQ ∘ fun g => KLRAlgebra.mk Q' (FreeAlgebra.ι k g))).prod =
        0 ∨ ∃ w' : List (Gen lam ν),
          (w'.map (genDegree c 1 lam)).sum =
              (w.map (KLRAlgebra.genDegree (redStrandForm c lam))).sum ∧
            (w.map (ofRedStrands hQ ∘ fun g => KLRAlgebra.mk Q' (FreeAlgebra.ι k g))).prod =
              (w'.map fun g => mk Q lam (FreeAlgebra.ι k g)).prod by
      rcases h with h | ⟨w', h1, h2⟩
      · rw [h]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨w', h1.trans hw, h2⟩
    clear hw
    induction w with
    | nil => exact Or.inr ⟨[], rfl, rfl⟩
    | cons g w ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, Function.comp_apply,
        ofRedStrands_mk_ι]
      rcases ih with ih | ⟨w', h1, h2⟩
      · exact Or.inl (by rw [ih, mul_zero])
      · rcases redStrandValue_eq hc (Q := Q) g with hg | ⟨g', hg1, hg2⟩
        · exact Or.inl (by rw [hg, zero_mul])
        · refine Or.inr ⟨g' :: w', ?_, ?_⟩
          · rw [List.map_cons, List.sum_cons, hg1, h1]
          · rw [List.map_cons, List.prod_cons, hg2, h2]
  · rintro _ ⟨w, hw, rfl⟩
    choose f hf1 hf2 using exists_redStrandValue_eq (ν := ν) (Q := Q) hc
    refine ⟨_, ⟨w.map f, ?_, rfl⟩, ?_⟩
    · rw [List.map_map, ← hw]
      exact congrArg List.sum (List.map_congr_left fun g _ => hf1 g)
    · rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun g _ => ?_)
      rw [Function.comp_apply, Function.comp_apply, ofRedStrands_mk_ι, hf2]

end StendhalAlgebra

namespace TensorProductAlgebra

variable {Q : I → I → MvPolynomial (Fin 2) k} {Q' : I ⊕ Fin l → I ⊕ Fin l → MvPolynomial (Fin 2) k}
  {lam} {ν : Multiset I}

/-- The homomorphism onto the tensor product algebra. -/
noncomputable def ofRedStrands (hQ : StendhalAlgebra.IsRedStrandDatum Q lam Q') :
    KLRAlgebra Q' (allLabels l ν) →ₐ[k] TensorProductAlgebra Q lam ν :=
  (mk Q lam).comp (StendhalAlgebra.ofRedStrands hQ)

/-- The homomorphism is onto in every degree. -/
theorem map_grading_ofRedStrands (hQ : StendhalAlgebra.IsRedStrandDatum Q lam Q')
    {c : I → I → ℤ} (hc : ∀ i, c i i = 2) (n : ℤ) :
    (KLRAlgebra.grading (redStrandForm c lam) Q' (allLabels l ν) n).map
        (ofRedStrands hQ).toLinearMap = grading c 1 Q lam ν n := by
  rw [ofRedStrands, AlgHom.comp_toLinearMap, Submodule.map_comp,
    StendhalAlgebra.map_grading_ofRedStrands hQ hc]
  rfl

end TensorProductAlgebra

end KLR
