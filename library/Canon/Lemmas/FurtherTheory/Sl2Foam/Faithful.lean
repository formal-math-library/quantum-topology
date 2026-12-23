/-
The evaluation of sl2 foams in colourings is faithful between all ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.EndBottom
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Evaluation
import Canon.Lemmas.FoamCategories.Sl2.LadderDecomposition

/-!
# The evaluation of foams is faithful between all ladders

A combination of foams between any two ladders, over any labels, vanishes as soon as it acts by
zero on every colouring of the ladder below it.  So the relations of foams are all the relations
that hold in the evaluation.

The property passes along factorisations, along the adjunctions that move a rung to the other side
and along invertible ladders.  Ladders reduce to cups above caps and these to the trivial ladder,
whose endomorphisms are combinations of products of parameters and dots; the colourings separate
those that use each dot at most once.

## Main definitions and results

* `FurtherTheory.Sl2Foam.Invisible`: acting by zero on all colourings of a ladder.
* `FurtherTheory.Sl2Foam.mem_foamIdeal_iff_invisible`: exactly these combinations vanish.
* `FurtherTheory.Sl2Foam.ideal_listedRelations`: the listed relations generate all of them.
-/

open PresentedBicategory FoamCat FoamCat.Sl2 Polynomial

noncomputable section

namespace FurtherTheory.Sl2Foam

variable {m : ℕ} {K : Type*} [Field K] {σ : Bool → K}
  {x y z : Option (Labels m)} {u v w Q Q' : List (Rung m)} {c : Cell m}

/-- The combination acts by zero on every colouring of the ladder `u` over `x`. -/
def Invisible (σ : Bool → K) (x : Option (Labels m)) (u : List (Rung m)) (c : Cell m) : Prop :=
  ∀ s, IsPath Colouring.fits Colouring.rungMove x u s →
    pathOp ℤ (Colouring.genOp σ) c (Finsupp.single s 1) = 0

variable [FoamRelations m] in
/-- Only vanishing foams from `u` to `v` are invisible. -/
def Faithful (σ : Bool → K) (x : Option (Labels m)) (u v : List (Rung m)) : Prop :=
  ∀ c ∈ foamCells x u v, Invisible σ x u c → c ∈ foamIdeal x u v

/-- What is invisible stays so after any foam. -/
theorem Invisible.mul_left {α : Cell m} (hc : Invisible σ x u c)
    (hα : α ∈ foamCells x w u) : Invisible σ x w (α * c) := fun s hs => by
  rw [pathOp_mul, LinearMap.comp_apply]
  exact map_eq_zero_of_forall_single (pathOp ℤ (Colouring.genOp σ) c) hc
    (pathOp_mem_paths Colouring.fits_step Colouring.genOp_mem hα
      (Finsupp.single_mem_supported K 1 hs))

/-- What is invisible stays so before any foam. -/
theorem Invisible.mul_right (hc : Invisible σ x u c) (β : Cell m) :
    Invisible σ x u (c * β) := fun s hs => by
  rw [pathOp_mul, LinearMap.comp_apply, hc s hs, map_zero]

/-- What is invisible stays so between further rungs. -/
theorem Invisible.whisk (p q : List (Rung m))
    (hc : Invisible σ (wordAct Rung.act q x) u c) :
    Invisible σ x (p ++ u ++ q) (PresentedBicategory.whisk ℤ p q c) := fun s hs => by
  obtain ⟨pre, t, post, rfl, hpre, hpost, ht, -⟩ := hs.exists_context Colouring.fits_step
  have h := DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (Colouring.genOp σ) p q hpre
    hpost c) (Finsupp.single t 1)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, embed_single, hc t ht, map_zero] at h

variable [FoamRelations m]

/-- An invisible combination after a factorisation of the ladder below. -/
theorem faithful_of_factors_left {S : Set (List (Rung m))} (hu : Factors S x u)
    (h : ∀ w ∈ S, Faithful σ x w v) : Faithful σ x u v := by
  intro c hc hk
  obtain ⟨s, hs, i, hi, hsum⟩ := Submodule.mem_sup.1 hu
  have e : c = s * c + i * c := by rw [← add_mul, hsum, one_mul]
  rw [e]
  refine add_mem ?_ (mul_mem_ideal_of_mem_cells hi hc)
  clear hsum e
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨w, hw, α, β, hα, hβ, rfl⟩ := hs
    rw [mul_assoc]
    exact mul_mem_ideal_of_mem_cells' hα
      (h w hw _ (mul_mem_cells hβ hc) (hk.mul_left hβ))
  | zero => simp
  | add s s' _ _ ih ih' =>
    rw [add_mul]
    exact add_mem ih ih'
  | smul r s _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

/-- An invisible combination before a factorisation of the ladder above. -/
theorem faithful_of_factors_right {S : Set (List (Rung m))} (hv : Factors S x v)
    (h : ∀ w ∈ S, Faithful σ x u w) : Faithful σ x u v := by
  intro c hc hk
  obtain ⟨s, hs, i, hi, hsum⟩ := Submodule.mem_sup.1 hv
  have e : c = c * s + c * i := by rw [← mul_add, hsum, mul_one]
  rw [e]
  refine add_mem ?_ (mul_mem_ideal_of_mem_cells' hc hi)
  clear hsum e
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨w, hw, α, β, hα, hβ, rfl⟩ := hs
    rw [← mul_assoc]
    exact mul_mem_ideal_of_mem_cells (h w hw _ (mul_mem_cells hc hα) (hk.mul_right α)) hβ
  | zero => simp
  | add s s' _ _ ih ih' =>
    rw [mul_add]
    exact add_mem ih ih'
  | smul r s _ ih =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r ih

/-- Isomorphic ladders factor through each other. -/
theorem factors_of_iso (h : LadderIso x u v) : Factors {v} x u := by
  obtain ⟨α, hα, β, hβ, h1, -⟩ := h
  exact factors_singleton_of_sub_mem (r := 1) (one_mul 1) hα.1 hβ.1 (by rwa [one_smul])

/-- A split ladder factors through its summand. -/
theorem factors_of_splitsTwo (h : SplitsTwo x u v) : Factors {v} x u := by
  obtain ⟨p, hp, q, hq, p', hp', q', hq', -, -, -, -, e5⟩ := h
  rw [Factors, show (1 : Cell m) = p * q + p' * q' - (p * q + p' * q' - 1) by abel]
  exact sub_mem (add_mem (mul_mem_throughSet rfl hp.1 hq.1) (mul_mem_throughSet rfl hp'.1 hq'.1))
    (ideal_le_throughSet e5)

/-- A ladder that reduces factors through cups above caps. -/
theorem exists_normalLadder_factors {s t : Labels m} (h : Reduces s t u) :
    ∃ N, NormalLadder s t N ∧ Factors {N} (some s) u := by
  induction h with
  | normal hN hi => exact ⟨_, hN, factors_of_iso hi⟩
  | split hsp _ ih =>
    obtain ⟨N, hN, hf⟩ := ih
    exact ⟨N, hN, (factors_of_splitsTwo hsp).trans fun w hw => by
      obtain rfl := Set.mem_singleton_iff.1 hw
      exact hf⟩

variable {a : Step m} {ℓ ℓ' : Labels m}

/-- A rung on top of the source comes from the opposite one on top of the target. -/
theorem Faithful.cons (h : Faithful σ x u (.single a.reverse :: v)) :
    Faithful σ x (.single a :: u) v := by
  intro c hc hk
  have hC : foamCell x [] (.create a.reverse) u ∈
      foamCells x u (.single a.reverse :: .single a :: u) :=
    foamCell_mem_of_eq rfl (by simp [Piece.cod])
  have hw : PresentedBicategory.whisk ℤ [.single a.reverse] [] c ∈
      foamCells x (.single a.reverse :: .single a :: u) (.single a.reverse :: v) :=
    whisk_left_mem_cells [Rung.single a.reverse] hc
  have hinv : Invisible σ x u (topMate x a u c) := by
    have h' := Invisible.whisk (x := x) [.single a.reverse] [] hk
    simp only [List.append_nil, List.cons_append, List.nil_append] at h'
    exact h'.mul_left hC
  simpa using sub_mem (topMateBack_mem_foamIdeal (h (topMate x a u c) (mul_mem_cells hC hw) hinv))
    (topMateBack_topMate hc)

/-- A rung on top of the target comes from the opposite one on top of the source. -/
theorem Faithful.uncons (h : Faithful σ x (.single a :: u) v) :
    Faithful σ x u (.single a.reverse :: v) := by
  intro c hc hk
  have hA : foamCell x [] (.annihilate a) v ∈
      foamCells x (.single a :: .single a.reverse :: v) v :=
    foamCell_mem_of_eq (by simp [Piece.dom]) rfl
  have hw : PresentedBicategory.whisk ℤ [.single a] [] c ∈
      foamCells x (.single a :: u) (.single a :: .single a.reverse :: v) :=
    whisk_left_mem_cells [Rung.single a] hc
  have hinv : Invisible σ x (.single a :: u) (topMateBack x a v c) := by
    have h' := Invisible.whisk (x := x) [.single a] [] hk
    simp only [List.append_nil, List.cons_append, List.nil_append] at h'
    exact h'.mul_right _
  simpa using sub_mem (topMate_mem_foamIdeal (h (topMateBack x a v c) (mul_mem_cells hw hA) hinv))
    (topMate_topMateBack hc)

/-- A rung at the bottom of the source comes from the opposite one at the bottom of the target. -/
theorem Faithful.concat (ha : (Rung.single a).act (some ℓ) = some ℓ')
    (h : Faithful σ (some ℓ') u (v ++ [.single a.reverse])) :
    Faithful σ (some ℓ) (u ++ [.single a]) v := by
  intro c hc hk
  have hC : foamCell (some ℓ') u (.create a) [] ∈
      foamCells (some ℓ') u (u ++ [.single a] ++ [.single a.reverse]) :=
    foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod])
  have hm : bottomMate (some ℓ') a u c ∈ foamCells (some ℓ') u (v ++ [.single a.reverse]) :=
    mul_mem_cells hC (whisk_right_mem_cells _ (act_below ha) hc)
  have hinv : Invisible σ (some ℓ') u (bottomMate (some ℓ') a u c) := by
    have h' := Invisible.whisk (σ := σ) (x := some ℓ') [] [.single a.reverse]
      (show Invisible σ _ (u ++ [.single a]) c by rw [act_below ha]; exact hk)
    rw [List.nil_append] at h'
    exact h'.mul_left hC
  simpa using sub_mem (bottomMateBack_mem_foamIdeal ha (h _ hm hinv))
    (bottomMateBack_bottomMate ha hc)

/-- A foam is faithful as soon as its copy under an invertible ladder is. -/
theorem Faithful.of_whisk_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hf : Faithful σ x (Q ++ u) (Q ++ v)) : Faithful σ x u v := fun c hc hk =>
  h.mem_foamIdeal_of_whisk_left hu hc (hf _ (whisk_left_mem_cells Q hc)
    (by simpa using Invisible.whisk (x := x) Q [] hk))

/-- A foam is faithful as soon as its copy over an invertible ladder is. -/
theorem Faithful.of_whisk_right (h : InversePair z x Q Q')
    (hf : Faithful σ z (u ++ Q) (v ++ Q)) : Faithful σ x u v := by
  intro c hc hk
  refine h.mem_foamIdeal_of_whisk_right hc (hf _ (whisk_right_mem_cells Q h.act hc) ?_)
  rw [← h.act] at hk
  simpa using Invisible.whisk [] Q hk

/-- An invertible ladder on top of the source comes from its inverse on top of the target. -/
theorem Faithful.append_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hf : Faithful σ x u (Q' ++ v)) : Faithful σ x (Q ++ u) v := by
  refine Faithful.of_whisk_left h.symm (wordAct_append_of_eq hu h.act)
    (faithful_of_factors_left (factors_of_iso ?_) fun w hw => Set.mem_singleton_iff.1 hw ▸ hf)
  simpa using h.iso.whisk_right u hu

/-- An invertible ladder on top of the target comes from its inverse on top of the source. -/
theorem Faithful.unappend_left (h : InversePair y z Q Q') (hu : wordAct Rung.act u x = y)
    (hv : wordAct Rung.act v x = z) (hf : Faithful σ x (Q ++ u) v) :
    Faithful σ x u (Q' ++ v) := by
  refine Faithful.of_whisk_left h hu
    (faithful_of_factors_right (factors_of_iso ?_) fun w hw => Set.mem_singleton_iff.1 hw ▸ hf)
  simpa using h.iso'.whisk_right v hv

/-- An invertible ladder below the source comes from its inverse below the target. -/
theorem Faithful.append_right (h : InversePair z x Q Q') (hf : Faithful σ x u (v ++ Q')) :
    Faithful σ z (u ++ Q) v := by
  refine Faithful.of_whisk_right h.symm
    (faithful_of_factors_left (factors_of_iso ?_) fun w hw => Set.mem_singleton_iff.1 hw ▸ hf)
  simpa using h.iso'.whisk_left u

/-! ### The trivial ladder -/

/-- The combinations of products of parameters and of each of the dots on the uprights of `L` at
most once, up to relations. -/
def squareFree (x : Option (Labels m)) : List (Fin m) → Submodule ℤ (Cell m)
  | [] => LinearMap.range (aeval (foamCell x [] .param [])).toLinearMap ⊔ foamIdeal x [] []
  | j :: L => squareFree x L ⊔
      (squareFree x L).map (LinearMap.mulLeft ℤ (foamCell x [] (.dot j) []))

variable {L : List (Fin m)}

/-- What vanishes is such a combination. -/
theorem ideal_le_squareFree : foamIdeal x [] [] ≤ squareFree x L := by
  induction L with
  | nil => exact le_sup_right
  | cons j L ih => exact ih.trans le_sup_left

/-- These combinations are foams. -/
theorem squareFree_le_cells : squareFree x L ≤ foamCells x [] [] := by
  induction L with
  | nil =>
    refine sup_le ?_ (ideal_le_cells _ _ _)
    rintro _ ⟨f, rfl⟩
    have hP : foamCell x [] .param [] ∈ foamCells x [] [] := foamCell_mem_of_eq rfl rfl
    show aeval _ f ∈ _
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add]
      exact add_mem hf hg
    | monomial n r =>
      rw [aeval_monomial, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (pow_mem_cells hP n)
  | cons j L ih =>
    refine sup_le ih ?_
    rintro _ ⟨a, ha, rfl⟩
    exact mul_mem_cells (foamCell_mem_of_eq rfl rfl) (ih ha)

/-- An endomorphism of the trivial ladder passes a decoration. -/
theorem commute_sub_mem {d d' : Cell m} (hd : d ∈ foamCells x [] [])
    (hd' : d' ∈ foamCells x [] []) : d * d' - d' * d ∈ foamIdeal x [] [] := by
  simpa [whisk_nil] using (bottom_of_mem_foamCells hd).commute hd'

/-- Left products with a dot on a listed upright or with the parameter keep the combinations. -/
theorem mul_mem_squareFree {d a : Cell m}
    (hd : d = foamCell x [] .param [] ∨ ∃ i ∈ L, d = foamCell x [] (.dot i) [])
    (ha : a ∈ squareFree x L) (hL : ∀ ℓ, x = some ℓ → ∀ i ∈ L, ℓ i = 1) :
    d * a ∈ squareFree x L := by
  induction L generalizing d a with
  | nil =>
    obtain rfl := hd.resolve_right (by simp)
    obtain ⟨_, ⟨f, rfl⟩, i, hi, rfl⟩ := Submodule.mem_sup.1 ha
    rw [mul_add]
    refine add_mem (Submodule.mem_sup_left ⟨Polynomial.X * f, ?_⟩)
      (ideal_le_squareFree (mul_mem_ideal_of_mem_cells' (foamCell_mem_of_eq rfl rfl) hi))
    show aeval _ (Polynomial.X * f) = _ * aeval _ f
    rw [map_mul, aeval_X]
  | cons j L ih =>
    have hL' : ∀ ℓ, x = some ℓ → ∀ i ∈ L, ℓ i = 1 := fun ℓ e i hi =>
      hL ℓ e i (List.mem_cons_of_mem _ hi)
    obtain ⟨b, hb, _, ⟨b', hb', rfl⟩, rfl⟩ := Submodule.mem_sup.1 ha
    set D := foamCell x [] (.dot j) [] with hDdef
    have hD : D ∈ foamCells x [] [] := foamCell_mem_of_eq rfl rfl
    have hdc : d ∈ foamCells x [] [] := by
      rcases hd with rfl | ⟨i, -, rfl⟩ <;> exact foamCell_mem_of_eq rfl rfl
    rw [LinearMap.mulLeft_apply, mul_add]
    by_cases hj : d = D
    · subst hj
      refine add_mem (Submodule.mem_sup_right ⟨b, hb, rfl⟩) (Submodule.mem_sup_left ?_)
      have hP : D * D - foamCell x [] .param [] ∈ foamIdeal x [] [] := by
        rcases hx : x with _ | ν
        · exact mem_foamIdeal_of_none (Or.inl rfl)
            (sub_mem (mul_mem_cells (hx ▸ hD) (hx ▸ hD)) (foamCell_mem_of_eq rfl rfl))
        · subst hx
          exact dot_sq j rfl (hL ν rfl j List.mem_cons_self)
      rw [← mul_assoc, show D * D * b' = foamCell x [] .param [] * b' +
        (D * D - foamCell x [] .param []) * b' by noncomm_ring]
      exact add_mem (ih (Or.inl rfl) hb' hL')
        (ideal_le_squareFree (mul_mem_ideal_of_mem_cells hP (squareFree_le_cells hb')))
    have hd' : d = foamCell x [] .param [] ∨ ∃ i ∈ L, d = foamCell x [] (.dot i) [] := by
      rcases hd with h | ⟨i, hi, rfl⟩
      · exact Or.inl h
      rcases List.mem_cons.1 hi with rfl | hi
      · exact absurd rfl hj
      · exact Or.inr ⟨i, hi, rfl⟩
    rw [← mul_assoc, show d * D * b' = D * (d * b') + (d * D - D * d) * b' by noncomm_ring]
    exact add_mem (Submodule.mem_sup_left (ih hd' hb hL'))
      (add_mem (Submodule.mem_sup_right ⟨_, ih hd' hb' hL', rfl⟩)
        (ideal_le_squareFree (mul_mem_ideal_of_mem_cells (commute_sub_mem hdc hD)
          (squareFree_le_cells hb'))))

/-- The uprights labelled `1`. -/
def thinUprights (ℓ : Labels m) : List (Fin m) :=
  (List.finRange m).filter fun j => ℓ j = 1

/-- Every endomorphism of a trivial ladder is a combination with each dot at most once. -/
theorem mem_squareFree_of_mem_cells (hc : c ∈ foamCells (some ℓ) [] []) :
    c ∈ squareFree (some ℓ) (thinUprights ℓ) := by
  set S := squareFree (some ℓ) (thinUprights ℓ)
  have key : ∀ u v d, Generated (BottomAtom (some ℓ)) (some ℓ) u v d →
      d ∈ foamCells (some ℓ) u v ∧ (d ∈ foamIdeal (some ℓ) u v ∨
        u = v ∧ (u = [] → ∀ a ∈ S, d * a ∈ S)) := by
    intro u v d hd
    induction hd with
    | ideal h => exact ⟨ideal_le_cells _ _ _ h, Or.inl h⟩
    | one u => exact ⟨one_mem_cells _ _, Or.inr ⟨rfl, fun _ a ha => by rwa [one_mul]⟩⟩
    | @add u v d d' _ _ ih ih' =>
      obtain ⟨hd, h | ⟨huv, h⟩⟩ := ih <;> obtain ⟨hd', h' | ⟨huv', h'⟩⟩ := ih'
      · exact ⟨add_mem hd hd', Or.inl (add_mem h h')⟩
      all_goals refine ⟨add_mem hd hd', Or.inr ⟨by assumption, fun e a ha => ?_⟩⟩
      all_goals obtain rfl : u = v := by assumption
      all_goals subst e
      all_goals rw [add_mul]
      · exact add_mem (ideal_le_squareFree (mul_mem_ideal_of_mem_cells h (squareFree_le_cells ha)))
          (h' rfl a ha)
      · exact add_mem (h rfl a ha)
          (ideal_le_squareFree (mul_mem_ideal_of_mem_cells h' (squareFree_le_cells ha)))
      · exact add_mem (h rfl a ha) (h' rfl a ha)
    | smul r _ ih =>
      refine ⟨Submodule.smul_mem _ r ih.1, ih.2.imp (Submodule.smul_mem _ r) fun h => ?_⟩
      refine ⟨h.1, fun e a ha => ?_⟩
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r (h.2 e a ha)
    | mul _ _ ih ih' =>
      obtain ⟨hd, h | ⟨rfl, h⟩⟩ := ih <;> obtain ⟨hd', h' | ⟨rfl, h'⟩⟩ := ih'
      · exact ⟨mul_mem_cells hd hd', Or.inl (mul_mem_ideal_of_mem_cells h hd')⟩
      · exact ⟨mul_mem_cells hd hd', Or.inl (mul_mem_ideal_of_mem_cells h hd')⟩
      · exact ⟨mul_mem_cells hd hd', Or.inl (mul_mem_ideal_of_mem_cells' hd h')⟩
      · refine ⟨mul_mem_cells hd hd', Or.inr ⟨rfl, fun e a ha => ?_⟩⟩
        rw [mul_assoc]
        exact h e _ (h' e a ha)
    | atom h =>
      obtain ⟨d, hd⟩ := h
      refine ⟨foamCell_mem_of_eq (by cases hd <;> rfl) (by cases hd <;> rfl),
        Or.inr ⟨rfl, fun _ a ha => ?_⟩⟩
      have hL : ∀ ν, some ℓ = some ν → ∀ i ∈ thinUprights ℓ, ν i = 1 := fun ν e i hi => by
        obtain rfl := Option.some.inj e
        simpa [thinUprights] using hi
      cases hd with
      | dot j =>
        by_cases hj : ℓ j = 1
        · exact mul_mem_squareFree (Or.inr ⟨j, by simp [thinUprights, hj], rfl⟩) ha hL
        · rw [show foamCell (some ℓ) [] (.dot j) [] = 0 from dif_neg fun h => hj h.2.2, zero_mul]
          exact zero_mem _
      | param => exact mul_mem_squareFree (Or.inl rfl) ha hL
  obtain ⟨-, h | ⟨-, h⟩⟩ := key [] [] c (bottom_of_mem_foamCells hc)
  · exact ideal_le_squareFree h
  have h1 : ∀ L : List (Fin m), (1 : Cell m) ∈ squareFree (some ℓ) L := fun L => by
    induction L with
    | nil => exact Submodule.mem_sup_left ⟨1, map_one (aeval _)⟩
    | cons j L ih => exact Submodule.mem_sup_left ih
  simpa using h rfl 1 (h1 _)

variable (hne : σ false ≠ σ true) (hadd : σ false + σ true = 0)
  (hval : ∀ f : Polynomial ℤ, f.eval₂ (Int.castRingHom K) (σ false ^ 2) = 0 → f = 0)

include hne hadd in
/-- Such a combination scales each colouring by a number that depends on the colours of the listed
uprights alone. -/
theorem exists_scale (ha : c ∈ squareFree x L) :
    ∃ val : Colouring m → K,
      (∀ R, Colouring.fits x R → pathOp ℤ (Colouring.genOp σ) c (Finsupp.single [R] 1) =
        val R • Finsupp.single [R] 1) ∧
      ∀ R R' : Colouring m, (∀ i ∈ L, ∀ p, R p i = R' p i) → val R = val R' := by
  induction L generalizing c with
  | nil =>
    obtain ⟨_, ⟨f, rfl⟩, i, hi, rfl⟩ := Submodule.mem_sup.1 ha
    refine ⟨fun _ => aeval (σ false ^ 2) f, fun R hR => ?_, fun _ _ _ => rfl⟩
    rw [map_add, LinearMap.add_apply, Colouring.pathOp_eq_zero_of_mem_ideal_relations hne hadd hi
      (Finsupp.single_mem_supported K 1 (show [R] ∈ {s | IsPath Colouring.fits Colouring.rungMove
        x [] s} from ⟨⟨R, rfl⟩, R, rfl, hR⟩)), add_zero]
    exact Colouring.pathOp_aeval_param hR f
  | cons j L ih =>
    obtain ⟨b, hb, _, ⟨b', hb', rfl⟩, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨f, hf, hf'⟩ := ih hb
    obtain ⟨g, hg, hg'⟩ := ih hb'
    refine ⟨fun R => f R + Colouring.dotValue σ R j * g R, fun R hR => ?_, fun R R' h => ?_⟩
    · rw [map_add, LinearMap.add_apply, hf R hR, LinearMap.mulLeft_apply, pathOp_mul,
        LinearMap.comp_apply, Colouring.pathOp_foamCell (u := []) (v := []) (.dot j)
          (show IsPath Colouring.fits Colouring.rungMove x _ [R] from ⟨⟨R, rfl⟩, R, rfl, hR⟩)]
      have e := Colouring.labelOp_dot_piece (x := σ) (pre := []) (post := []) (R := R) j
        (u := 0) (v := 0) rfl rfl
      simp only [List.nil_append, List.append_nil] at e
      rw [List.length_nil, e, map_smul, hg R hR, smul_smul, add_smul]
    · have hj := h j List.mem_cons_self
      have hd : Colouring.dotValue σ R j = Colouring.dotValue σ R' j := by
        simp only [Colouring.dotValue, Colouring.number, hj]
        congr
      simp only [hd, hf' R R' fun i hi => h i (List.mem_cons_of_mem _ hi),
        hg' R R' fun i hi => h i (List.mem_cons_of_mem _ hi)]

include hne hadd hval in
/-- The colourings separate the combinations with each dot at most once. -/
theorem mem_foamIdeal_of_squareFree (hnd : L.Nodup) (hL : ∀ i ∈ L, ℓ i = 1)
    (ha : c ∈ squareFree (some ℓ) L) (hk : Invisible σ (some ℓ) [] c) :
    c ∈ foamIdeal (some ℓ) [] [] := by
  induction L generalizing c with
  | nil =>
    obtain ⟨_, ⟨f, rfl⟩, i, hi, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨R, hR⟩ := Colouring.exists_fits ℓ
    have hs : IsPath Colouring.fits Colouring.rungMove (some ℓ) ([] : List (Rung m)) [R] :=
      ⟨⟨R, rfl⟩, R, rfl, hR⟩
    have e := hk [R] hs
    rw [map_add, LinearMap.add_apply, Colouring.pathOp_eq_zero_of_mem_ideal_relations hne hadd hi
      (Finsupp.single_mem_supported K 1 hs), add_zero] at e
    have e' : aeval (σ false ^ 2) f • Finsupp.single [R] (1 : K) = 0 :=
      (Colouring.pathOp_aeval_param hR f).symm.trans e
    rw [Finsupp.smul_single, Finsupp.single_eq_zero, smul_eq_mul, mul_one, aeval_def,
      algebraMap_int_eq] at e'
    obtain rfl := hval f e'
    show aeval _ (0 : Polynomial ℤ) + i ∈ _
    rw [map_zero, zero_add]
    exact hi
  | cons j L ih =>
    obtain ⟨hjL, hnd⟩ := List.nodup_cons.1 hnd
    have hL' : ∀ i ∈ L, ℓ i = 1 := fun i hi => hL i (List.mem_cons_of_mem _ hi)
    obtain ⟨b, hb, _, ⟨b', hb', rfl⟩, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨f, hf, hf'⟩ := exists_scale hne hadd hb
    obtain ⟨g, hg, hg'⟩ := exists_scale hne hadd hb'
    have key : ∀ R, Colouring.fits (some ℓ) R → f R + Colouring.dotValue σ R j * g R = 0 := by
      intro R hR
      have e := hk [R] ⟨⟨R, rfl⟩, R, rfl, hR⟩
      rw [map_add, LinearMap.add_apply, hf R hR, LinearMap.mulLeft_apply, pathOp_mul,
        LinearMap.comp_apply, Colouring.pathOp_foamCell (u := []) (v := []) (.dot j)
          (show IsPath Colouring.fits Colouring.rungMove (some ℓ) _ [R] from
            ⟨⟨R, rfl⟩, R, rfl, hR⟩)] at e
      have e' := Colouring.labelOp_dot_piece (x := σ) (pre := []) (post := []) (R := R) j
        (u := 0) (v := 0) rfl rfl
      simp only [List.nil_append, List.append_nil] at e'
      rw [List.length_nil, e', map_smul, hg R hR, smul_smul, ← add_smul, Finsupp.smul_single,
        Finsupp.single_eq_zero, smul_eq_mul, mul_one] at e
      exact e
    have hb'0 : b' ∈ foamIdeal (some ℓ) [] [] := by
      refine ih hnd hL' hb' fun s hs => ?_
      obtain ⟨⟨R, rfl⟩, R₀, hR₀, hR⟩ := hs
      obtain rfl : R = R₀ := by simpa using hR₀
      let R' : Colouring m := fun p i => if i = j then R (!p) i else R p i
      have hR' : Colouring.fits (some ℓ) R' := by
        refine hR.trans (congrArg some (funext fun i => Fin.ext ?_))
        simp only [Colouring.labels_val, Colouring.number, R']
        split_ifs <;> simp [add_comm]
      have same : ∀ i ∈ L, ∀ p, R' p i = R p i := fun i hi p =>
        if_neg fun e => hjL (by rwa [e] at hi)
      have h1 := key R hR
      have h2 := key R' hR'
      rw [hf' R' R same, hg' R' R same] at h2
      have hn : (R false j).toNat + (R true j).toNat = 1 := by
        have := congrArg (fun ν : Labels m => ((ν j : ℕ))) (Option.some.inj hR)
        simpa [hL j List.mem_cons_self, Colouring.number] using this.symm
      have hd : Colouring.dotValue σ R j - Colouring.dotValue σ R' j ≠ 0 := by
        simp only [Colouring.dotValue, Colouring.number, R', if_true, Bool.not_false,
          Bool.not_true, add_comm ((R true j).toNat), hn]
        rcases hf : R false j <;> rcases ht : R true j <;>
          simp [hf, ht, sub_eq_zero, hne, hne.symm] at hn ⊢
      have hz : g R = 0 :=
        (mul_eq_zero.1 (by linear_combination h1 - h2 :
          (Colouring.dotValue σ R j - Colouring.dotValue σ R' j) * g R = 0)).resolve_left hd
      rw [hg R hR, hz, zero_smul]
    refine add_mem (ih hnd hL' hb fun s hs => ?_)
      (mul_mem_ideal_of_mem_cells' (foamCell_mem_of_eq rfl rfl) hb'0)
    obtain ⟨⟨R, rfl⟩, R₀, hR₀, hR⟩ := hs
    obtain rfl : R = R₀ := by simpa using hR₀
    have hg0 : g R = 0 := by
      have := Colouring.pathOp_eq_zero_of_mem_ideal_relations hne hadd hb'0
        (Finsupp.single_mem_supported K 1 (show [R] ∈ {s | IsPath Colouring.fits Colouring.rungMove
          (some ℓ) [] s} from ⟨⟨R, rfl⟩, R, rfl, hR⟩))
      simpa [hg R hR] using this
    have := key R hR
    rw [hg0, mul_zero, add_zero] at this
    rw [hf R hR, this, zero_smul]

include hne hadd hval in
/-- The evaluation is faithful on every trivial ladder. -/
theorem faithful_nil : Faithful σ (some ℓ) ([] : List (Rung m)) [] := fun _ hc hk =>
  mem_foamIdeal_of_squareFree hne hadd hval ((List.nodup_finRange m).filter _)
    (fun i hi => by simpa [thinUprights] using hi) (mem_squareFree_of_mem_cells hc) hk

/-! ### All ladders -/

variable {s t : Labels m} {S T : List (Rung m)}

include hne hadd hval in
/-- The evaluation is faithful between ladders of cups above caps. -/
theorem faithful_normalLadder (hS : NormalLadder s t S) (hT : NormalLadder s t T) :
    Faithful σ (some s) S T := by
  induction h : ones s + ones t using Nat.strong_induction_on generalizing s t S T with
  | _ n ih =>
    cases hS with
    | @cup _ t' C S hC hS =>
      have hlt : ones s + ones t' < n := by have := hC.ones_add_two; omega
      obtain ⟨N, hN, hf⟩ : ∃ N, NormalLadder s t' N ∧ Factors {N} (some s) (C ++ T) := by
        rcases exists_push hT hC with ⟨N, hN, hi⟩ | ⟨N, hN, hsp, -⟩
        · exact ⟨N, hN, factors_of_iso hi⟩
        · exact ⟨N, hN, factors_of_splitsTwo hsp⟩
      have h' : Faithful σ (some s) S (C ++ T) := faithful_of_factors_right hf fun w hw =>
        Set.mem_singleton_iff.1 hw ▸ ih _ hlt hS hN rfl
      obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := hC
      rw [revWord_append, revWord_singleton]
      refine Faithful.cons (a := (upStep i).reverse) ?_
      rw [Step.reverse_reverse]
      exact Faithful.append_left hQ.inversePair.symm hS.act (by simpa using h')
    | caps hS =>
      cases hT with
      | @cup _ t' C T hC hT =>
        have hlt : ones s + ones t' < n := by have := hC.ones_add_two; omega
        have h' := ih _ hlt (.caps (hS.cap_top hC)) hT rfl
        obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := hC
        rw [revWord_append, revWord_singleton]
        refine Faithful.uncons (a := upStep i) ?_
        exact Faithful.unappend_left hQ.inversePair
          (wordAct_append_of_eq (u := [_]) hS.act (act_single_melt h2 h1)) hT.act
          (by simpa using h')
      | caps hT =>
        cases hS with
        | nil hs =>
          cases hT with
          | nil _ => exact faithful_nil hne hadd hval
          | @cons _ s' _ C w hC hw =>
            have h1 := hC.ones_add_two
            have h2 : ∀ {a b : Labels m} {v : List (Rung m)}, CapLadder a b v →
                ones b ≤ ones a := by
              intro a b v hv
              induction hv with
              | nil _ => rfl
              | cons hC _ ih => have := hC.ones_add_two; omega
            have := h2 hw
            omega
        | @cons _ s' _ C S hC hS =>
          have hlt : ones s' + ones t < n := by have := hC.ones_add_two; omega
          obtain ⟨N, hN, hf⟩ : ∃ N, NormalLadder s' t N ∧
              Factors {N} (some s') (T ++ revWord C) := by
            rcases exists_push_below hT hC with ⟨N, hN, hi⟩ | ⟨N, hN, hsp, -⟩
            · exact ⟨N, hN, factors_of_iso hi⟩
            · exact ⟨N, .caps hN, factors_of_splitsTwo hsp⟩
          have h' : Faithful σ (some s') S (T ++ revWord C) := faithful_of_factors_right hf
            fun w hw => Set.mem_singleton_iff.1 hw ▸ ih _ hlt (.caps hS) hN rfl
          obtain ⟨_, -, i, Q, h1, h2, hQ, rfl, -⟩ := hC
          rw [revWord_append, revWord_singleton, ← List.append_assoc] at h'
          rw [← List.append_assoc]
          exact Faithful.concat (act_single_melt h2 h1)
            (Faithful.append_right hQ.inversePair h')

include hne hadd hval in
/-- **The evaluation is faithful between all ladders.** -/
theorem faithful (x : Option (Labels m)) (u v : List (Rung m)) : Faithful σ x u v := by
  intro c hc hk
  rcases hu : wordAct Rung.act u x with _ | ℓ'
  · exact mem_foamIdeal_of_none (Or.inl hu) hc
  rcases eq_zero_or_act_eq hc with rfl | huv
  · exact zero_mem _
  rcases x with _ | ℓ
  · simp [wordAct_none] at hu
  obtain ⟨s, P, hP⟩ := exists_sorting ℓ
  obtain ⟨t, Q, hQ⟩ := exists_sorting ℓ'
  obtain ⟨N, hN, hNu⟩ := exists_normalLadder_factors (exists_reduces hu hP hQ)
  obtain ⟨M, hM, hMv⟩ := exists_normalLadder_factors (exists_reduces (huv.symm.trans hu) hP hQ)
  refine Faithful.of_whisk_left hQ.inversePair hu
    (Faithful.of_whisk_right hP.inversePair.symm (faithful_of_factors_left hNu fun w hw => ?_))
    c hc hk
  obtain rfl := Set.mem_singleton_iff.1 hw
  refine faithful_of_factors_right hMv fun w' hw' => ?_
  obtain rfl := Set.mem_singleton_iff.1 hw'
  exact faithful_normalLadder hne hadd hval hN hM

include hne hadd hval in
/-- **The foams that vanish are exactly the invisible ones.** -/
theorem mem_foamIdeal_iff_invisible (hc : c ∈ foamCells x u v) :
    c ∈ foamIdeal x u v ↔ Invisible σ x u c :=
  ⟨fun h _ hs => Colouring.pathOp_eq_zero_of_mem_ideal_relations hne hadd h
      (Finsupp.single_mem_supported K 1 hs),
    faithful hne hadd hval x u v c hc⟩

omit [FoamRelations m] in
/-- **The listed relations of foams generate all of them**: isotopies, the list of local relations
and the vanishing of the zero object have the same consequences as the relations that hold in the
evaluation. -/
theorem ideal_listedRelations (x : Option (Labels m)) (u v : List (Rung m)) :
    ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod listedRelations x u v =
      ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relations x u v := by
  have h (I : FoamRelations m) {c : Cell m} (hc : c ∈ foamCells x u v) :
      c ∈ foamIdeal x u v ↔ Invisible Colouring.genericVar x u c :=
    mem_foamIdeal_iff_invisible Colouring.genericVar_ne Colouring.genericVar_add
      (fun _ => Colouring.eq_zero_of_eval₂_genericVar) hc
  refine Submodule.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩
  · exact (h .all (ideal_le_cells _ _ _ hc)).2 ((h .listed (ideal_le_cells _ _ _ hc)).1 hc)
  · exact (h .listed (ideal_le_cells _ _ _ hc)).2 ((h .all (ideal_le_cells _ _ _ hc)).1 hc)

end FurtherTheory.Sl2Foam
