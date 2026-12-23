import Canon.Lemmas.InfinityCat.DerivedRectification.Functor
import Canon.Lemmas.InfinityCat.DerivedRectification.MixedEquation

/-!
# Simplices joining first vertices to totalisations

A frame is a string of operators on a base simplex.  Together with a monotone choice, at each
place of the string, between the first vertex and the totalisation, it gives a simplex of the
differential graded nerve: its values are those of the base between first vertices, the
restrictions between totalisations and the mixed cochains from first vertices to totalisations.
These simplices restrict as the frames and the choices do.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.DerivedRectification

open DGNerve EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {n l : ℕ}

/-- The totalisation of a simplex equal to a restriction, seen in the reindexed chain complex. -/
def toTotal (σ : Simplex ℤ (ChainComplex A ℤ) n) (θ : Fin (l + 1) →o Fin (n + 1))
    {z : Simplex ℤ (ChainComplex A ℤ) l} (h : z = σ.map θ) :
    totalComplex (σ.map θ) ⟶ reindexUp A (totalChain z) :=
  eqToHom (congrArg totalComplex h.symm) ≫
    (ChainComplex.cochainComplexEquivalence A).counitIso.inv.app (totalComplex z)

/-- A chain map of totalisations, read between reindexed chain complexes. -/
abbrev reindexMap {K L : CochainComplex A ℤ} (g : K ⟶ L) :
    reindexUp A ((ChainComplex.cochainComplexEquivalence A).inverse.obj K) ⟶
      reindexUp A ((ChainComplex.cochainComplexEquivalence A).inverse.obj L) :=
  (ChainComplex.cochainComplexEquivalence A).functor.map
    ((ChainComplex.cochainComplexEquivalence A).inverse.map g)

/-- The mixed cochain of a restriction followed by a transition is the mixed cochain of the
composite restriction. -/
theorem mixedSeq_comp_transition (σ : Simplex ℤ (ChainComplex A ℤ) n)
    {θ : Fin (l + 1) →o Fin (n + 1)} {l' : ℕ} {T : Fin (l' + 1) →o Fin (l + 1)}
    {θ' : Fin (l' + 1) →o Fin (n + 1)} (hθ : θ' = θ.comp T)
    {z : Simplex ℤ (ChainComplex A ℤ) l} (hz : z = σ.map θ)
    {z' : Simplex ℤ (ChainComplex A ℤ) l'} (hz' : z' = σ.map θ') (hT : z' = z.map T)
    {m : ℕ} (a : Fin (n + 1)) (c : Fin m → Fin (n + 1)) (q : ℤ) (hq : -(m : ℤ) + q = -(m : ℤ))
    (hq₀ : (0 : ℤ) = q) :
    ((mixedSeq σ θ a c).comp (Cochain.ofHom (toTotal σ θ hz)) (add_zero _)).comp
        (hq₀ ▸ Cochain.ofHom (reindexMap (totalMap z T z' hT))) hq =
      (mixedSeq σ θ' a c).comp (Cochain.ofHom (toTotal σ θ' hz')) (add_zero _) := by
  subst hq₀ hθ hz
  subst hz'
  ext p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.comp_zero_cochain_v, Cochain.comp_zero_cochain_v,
    Cochain.ofHom_v, Cochain.ofHom_v, Cochain.ofHom_v]
  have hnat := HomologicalComplex.congr_hom
    ((ChainComplex.cochainComplexEquivalence A).counitIso.inv.naturality
      (totalMap (σ.map θ) T (σ.map (θ.comp T)) hT)) q
  simp only [toTotal, eqToHom_refl, Category.id_comp, Functor.id_map, Functor.comp_map,
    HomologicalComplex.comp_f] at hnat ⊢
  rw [Category.assoc]
  refine (congrArg ((mixedSeq σ θ a c).v p q hpq ≫ ·) hnat.symm).trans ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_ (mixed_v_restrictX σ θ T m (seq a c) p q hpq)
  exact congrArg ((mixedSeq σ θ a c).v p q hpq ≫ ·)
    (HomologicalComplex.congr_hom (totalMap_rfl (σ.map θ) T) q)

/-- Composition with a fixed cochain of degree zero on the right commutes with sums. -/
theorem sum_comp_zero_cochain {J : Type*} (S : Finset J) {F G K : CochainComplex A ℤ} {d : ℤ}
    (z : J → Cochain F G d) (w : Cochain G K 0) :
    (∑ t ∈ S, z t).comp w (add_zero d) = ∑ t ∈ S, (z t).comp w (add_zero d) :=
  map_sum (AddMonoidHom.mk' (fun y : Cochain F G d => y.comp w (add_zero d))
    fun y y' => Cochain.add_comp y y' w _) z S

/-- Maps of totalisations along equal operators are equal. -/
theorem totalMap_congr (σ : Simplex ℤ (ChainComplex A ℤ) n) (z : Simplex ℤ (ChainComplex A ℤ) l)
    {T T' : Fin (l + 1) →o Fin (n + 1)} (e : T = T') (h : z = σ.map T) (h' : z = σ.map T') :
    totalMap σ T z h = totalMap σ T' z h' := by
  subst e
  rfl

/-- A string of operators on a base simplex. -/
structure Frame (A : Type u) [Category.{v} A] [Abelian A] (n l : ℕ) where
  /-- The base simplex. -/
  base : Simplex ℤ (ChainComplex A ℤ) n
  /-- The dimensions along the string. -/
  len : Fin (l + 1) → ℕ
  /-- The simplices along the string. -/
  simplex : ∀ j, Simplex ℤ (ChainComplex A ℤ) (len j)
  /-- The operators from the base. -/
  op : ∀ j, Fin (len j + 1) →o Fin (n + 1)
  /-- The operators along the string. -/
  trans : ∀ i j, i ≤ j → Fin (len j + 1) →o Fin (len i + 1)
  /-- The operators from the base are compatible with those along the string. -/
  op_eq : ∀ i j (h : i ≤ j), op j = (op i).comp (trans i j h)
  /-- The simplices along the string are restrictions of the base. -/
  simplex_eq : ∀ j, simplex j = base.map (op j)
  /-- The operator of an empty part of the string is the identity. -/
  trans_self : ∀ i (h : i ≤ i), trans i i h = OrderHom.id
  /-- The operators along the string compose. -/
  trans_comp : ∀ i j k (h : i ≤ j) (h' : j ≤ k),
    trans i k (h.trans h') = (trans i j h).comp (trans j k h')

namespace Frame

variable (F : Frame A n l)

/-- A simplex along the string is the restriction of an earlier one. -/
theorem simplex_trans (i j : Fin (l + 1)) (h : i ≤ j) :
    F.simplex j = (F.simplex i).map (F.trans i j h) := by
  rw [F.simplex_eq j, F.simplex_eq i, F.op_eq i j h]
  rfl

/-- The first vertices along the string. -/
def vertex : Fin (l + 1) →o Fin (n + 1) where
  toFun j := F.op j 0
  monotone' i j h := by
    dsimp only
    rw [F.op_eq i j h]
    exact (F.op i).monotone (Fin.zero_le _)

/-- The restriction of a frame along a monotone map of the string. -/
def restrict {l' : ℕ} (α : Fin (l' + 1) →o Fin (l + 1)) : Frame A n l' where
  base := F.base
  len j := F.len (α j)
  simplex j := F.simplex (α j)
  op j := F.op (α j)
  trans i j h := F.trans (α i) (α j) (α.monotone h)
  op_eq _ _ _ := F.op_eq _ _ _
  simplex_eq _ := F.simplex_eq _
  trans_self _ _ := F.trans_self _ _
  trans_comp _ _ _ _ _ := F.trans_comp _ _ _ _ _

/-- The vertex of the joined simplex for each choice. -/
abbrev endpoint (b : Bool) (j : Fin (l + 1)) : ChainComplex A ℤ :=
  Bool.rec (motive := fun _ => ChainComplex A ℤ) (F.base.obj (F.vertex j))
    (totalChain (F.simplex j)) b

/-- A value of the joined simplex for given choices at the two ends. -/
def piece (g : Fin (l + 1) → Bool) : ∀ (bi bj : Bool) (m : ℕ) (i j : Fin (l + 1))
    (c : Fin m → Fin (l + 1)) (_ : IsChain i j c),
    Cochain (reindexUp A (F.endpoint bi i)) (reindexUp A (F.endpoint bj j)) (-(m : ℤ))
  | false, false, m, i, j, c, h =>
    value F.base m (F.vertex i) (F.vertex j) (F.vertex ∘ c) (h.map F.vertex)
  | false, true, _, i, j, c, _ =>
    if ∀ t, g (c t) = false then
      (mixedSeq F.base (F.op j) (F.vertex i) (F.vertex ∘ c)).comp
        (Cochain.ofHom (toTotal F.base (F.op j) (F.simplex_eq j))) (add_zero _)
    else 0
  | true, false, _, _, _, _, _ => 0
  | true, true, 0, i, j, _, h =>
    Cochain.ofHom (reindexMap
      (totalMap (F.simplex i) (F.trans i j h.le) (F.simplex j) (F.simplex_trans i j h.le)))
  | true, true, _ + 1, _, _, _, _ => 0

variable (g : Fin (l + 1) → Bool)

/-- The composite of two pieces depends on the middle choice alone. -/
theorem piece_comp_congr {bi bj : Bool} {m₁ m₂ : ℕ} {i x j : Fin (l + 1)}
    {c₁ : Fin m₁ → Fin (l + 1)} {c₂ : Fin m₂ → Fin (l + 1)} (h₁ : IsChain i x c₁)
    (h₂ : IsChain x j c₂) {b : Bool} (hb : g x = b) (d : ℤ) (hd : -(m₁ : ℤ) + -(m₂ : ℤ) = d) :
    (F.piece g bi (g x) m₁ i x c₁ h₁).comp (F.piece g (g x) bj m₂ x j c₂ h₂) hd =
      (F.piece g bi b m₁ i x c₁ h₁).comp (F.piece g b bj m₂ x j c₂ h₂) hd := by
  subst hb
  rfl

variable {g}

/-- A piece between totalisations of positive length is zero. -/
theorem piece_true_true_of_pos {m : ℕ} (hm : 0 < m) (i j : Fin (l + 1)) (c : Fin m → Fin (l + 1))
    (h : IsChain i j c) : F.piece g true true m i j c h = 0 := by
  cases m with
  | zero => omega
  | succ m => rfl

/-- A piece between totalisations of length zero is the transition. -/
theorem piece_true_true_zero {m : ℕ} (hm : m = 0) (i j : Fin (l + 1)) (c : Fin m → Fin (l + 1))
    (h : IsChain i j c) (h₀ : (0 : ℤ) = -(m : ℤ)) :
    F.piece g true true m i j c h = h₀ ▸ Cochain.ofHom (reindexMap
      (totalMap (F.simplex i) (F.trans i j h.le) (F.simplex j) (F.simplex_trans i j h.le))) := by
  subst hm
  rfl

/-- A mixed piece with a choice of the totalisation inside vanishes. -/
theorem piece_false_true_eq_zero {m : ℕ} {i j : Fin (l + 1)} {c : Fin m → Fin (l + 1)}
    (h : IsChain i j c) (t : Fin m) (ht : g (c t) = true) : F.piece g false true m i j c h = 0 :=
  if_neg fun hall => by simp [hall t] at ht

/-- A mixed piece with no choice of the totalisation inside is the mixed cochain. -/
theorem piece_false_true_eq {m : ℕ} {i j : Fin (l + 1)} {c : Fin m → Fin (l + 1)}
    (h : IsChain i j c) (hc : ∀ t, g (c t) = false) :
    F.piece g false true m i j c h =
      (mixedSeq F.base (F.op j) (F.vertex i) (F.vertex ∘ c)).comp
        (Cochain.ofHom (toTotal F.base (F.op j) (F.simplex_eq j))) (add_zero _) :=
  if_pos hc

/-- The pieces are cycles in length zero. -/
theorem δ_piece_zero {i j : Fin (l + 1)} {c : Fin 0 → Fin (l + 1)}
    (h : IsChain i j c) (bi bj : Bool) :
    δ (-((0 : ℕ) : ℤ)) 1 (F.piece g bi bj 0 i j c h) = 0 := by
  match bi, bj with
  | false, false => exact F.base.d_f_zero' _ _ _ (h.map F.vertex)
  | false, true =>
    rw [F.piece_false_true_eq h fun t => t.elim0, δ_comp_ofHom,
      δ_mixed_zero F.base (F.op j) (h.map F.vertex) le_rfl, Cochain.zero_comp]
  | true, false => exact δ_zero _ _
  | true, true => exact δ_ofHom _

/-- The equation of the joined simplex. -/
theorem δ_piece_succ (hg : Monotone g) (m : ℕ) {i j : Fin (l + 1)}
    {c : Fin (m + 1) → Fin (l + 1)} (h : IsChain i j c) {bi bj : Bool} (hi : g i = bi)
    (hj : g j = bj) :
    δ (-((m + 1 : ℕ) : ℤ)) (-(m : ℤ)) (F.piece g bi bj (m + 1) i j c h) =
      ∑ t : Fin (m + 1), ((m + 1 - t : ℕ) : ℤ).negOnePow •
        (F.piece g bi bj m i j (c ∘ t.succAbove) (h.delete t) -
          (F.piece g bi (g (c t)) t i (c t) (lowerPart c t) (h.lower t)).comp
            (F.piece g (g (c t)) bj (m - t) (c t) j (upperPart c t) (h.upper t))
            (show -((t : ℕ) : ℤ) + -((m - t : ℕ) : ℤ) = -(m : ℤ) by omega)) := by
  match bi, bj, hi, hj with
  | false, false, _, hj =>
    have hc : ∀ t, g (c t) = false := fun t => by
      have := hg (h.le_right t)
      rw [hj] at this
      exact le_antisymm this (Bool.false_le _)
    refine (F.base.d_f_succ' m _ _ _ (h.map F.vertex)).trans
      (Finset.sum_congr rfl fun t _ => ?_)
    rw [F.piece_comp_congr g _ _ (hc t)]
    rfl
  | true, false, hi, hj =>
    have := hg h.le
    rw [hi, hj] at this
    exact absurd this (by decide)
  | true, true, hi, _ =>
    have hc : ∀ t, g (c t) = true := fun t => by
      have := hg (h.left_le t)
      rw [hi] at this
      exact le_antisymm (Bool.le_true _) this
    refine (δ_zero _ _).trans (Finset.sum_eq_zero fun t _ => ?_).symm
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    rw [F.piece_comp_congr g _ _ (hc t)]
    have ht := t.isLt
    cases m with
    | zero =>
      obtain rfl : t = 0 := Fin.fin_one_eq_zero t
      refine Eq.symm ?_
      change (Cochain.ofHom _).comp (Cochain.ofHom _) (zero_add 0) = Cochain.ofHom _
      rw [← Cochain.ofHom_comp, reindexMap, reindexMap, reindexMap, ← Functor.map_comp,
        ← Functor.map_comp]
      refine congrArg (fun φ => Cochain.ofHom (reindexMap φ)) ?_
      exact (totalMap_comp (F.simplex i) _ (F.simplex_trans i (c 0) (h.left_le 0)) _
        (F.simplex_trans (c 0) j (h.le_right 0)) (by
          rw [← F.trans_comp i (c 0) j (h.left_le 0) (h.le_right 0)]
          exact F.simplex_trans i j h.le)).symm.trans
        (totalMap_congr _ _ (F.trans_comp i (c 0) j (h.left_le 0) (h.le_right 0)).symm _ _)
    | succ m' =>
      rw [F.piece_true_true_of_pos (Nat.succ_pos _)]
      by_cases h0 : 0 < (t : ℕ)
      · rw [F.piece_true_true_of_pos h0, Cochain.zero_comp]
      · rw [F.piece_true_true_of_pos (show 0 < m' + 1 - (t : ℕ) by omega), Cochain.comp_zero]
  | false, true, hi, hj =>
    by_cases hall : ∀ t, g (c t) = false
    · rw [F.piece_false_true_eq h hall, δ_comp_ofHom,
        δ_mixed_seq F.base (F.op j) (h.map F.vertex) le_rfl, sum_comp_zero_cochain]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Cochain.units_smul_comp, Cochain.sub_comp,
        F.piece_comp_congr g _ _ (hall t),
        F.piece_false_true_eq (h.delete t) (fun s => hall _),
        F.piece_false_true_eq (h.upper t) (fun s => hall _), Cochain.comp_assoc_of_third_is_zero_cochain]
      rfl
    · obtain ⟨r, hr⟩ := not_forall.1 hall
      rw [Bool.not_eq_false] at hr
      have hlast : g (c (Fin.last m)) = true := by
        have := hg (h.mono (Fin.le_last r))
        rw [hr] at this
        exact le_antisymm (Bool.le_true _) this
      rw [F.piece_false_true_eq_zero h r hr, δ_zero]
      refine (Finset.sum_eq_zero fun t _ => smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)).symm
      have ht := t.isLt
      by_cases htl : t = Fin.last m
      · subst htl
        rw [F.piece_comp_congr g _ _ hlast]
        have hm0 : m - (Fin.last m : ℕ) = 0 := by simp
        rw [F.piece_true_true_zero hm0 _ _ _ _ (by simp)]
        by_cases hlow : ∀ s : Fin m, g (c s.castSucc) = false
        · rw [F.piece_false_true_eq (h.delete (Fin.last m))
              (fun s => by simpa [Fin.succAbove_last] using hlow s),
            F.piece_false_true_eq (h.lower (Fin.last m)) (fun s => hlow s),
            mixedSeq_comp_transition F.base (F.op_eq (c (Fin.last m)) j (h.le_right _))
              (F.simplex_eq _) (F.simplex_eq j)]
          congr 2
          funext s
          simp [lowerPart, Fin.succAbove_last]
          rfl
        · obtain ⟨s, hs⟩ := not_forall.1 hlow
          rw [Bool.not_eq_false] at hs
          rw [F.piece_false_true_eq_zero (h.delete (Fin.last m)) s
              (by simpa [Fin.succAbove_last] using hs),
            F.piece_false_true_eq_zero (h.lower (Fin.last m)) s (by exact hs), Cochain.zero_comp]
      · have htm : (t : ℕ) < m := lt_of_le_of_ne (by omega) fun e => htl (Fin.ext e)
        have hsu : t.succAbove (⟨m - 1, by omega⟩ : Fin m) = Fin.last m := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
          exact Fin.ext (by simp; omega)
        rw [F.piece_false_true_eq_zero (h.delete t) ⟨m - 1, by omega⟩ (by simp [hsu, hlast])]
        refine Eq.symm ?_
        rcases hgt : g (c t) with _ | _
        · rw [F.piece_false_true_eq_zero (h.upper t) ⟨m - t - 1, by omega⟩ (by
              simp only [upperPart]
              rw [show (⟨(t : ℕ) + 1 + (m - (t : ℕ) - 1), by omega⟩ : Fin (m + 1)) = Fin.last m from
                Fin.ext (by simp; omega)]
              exact hlast), Cochain.comp_zero]
        · rw [F.piece_true_true_of_pos (show 0 < m - (t : ℕ) by omega), Cochain.comp_zero]

end Frame

end InfinityCat.DerivedRectification
