/-
Foams keep the lattices of webs.
-/
import Canon.Lemmas.FoamCategories.SymModel.FacetPolynomials
import Canon.Lemmas.FoamCategories.SymModel.LatticeLayer
import Canon.Lemmas.FoamCategories.SymModel.SubsetSums
import Mathlib.Data.List.GetD

/-!
# Foams on the lattices of webs

Each piece of a foam sends the polynomial functions on the colourings of the web below it to
polynomial functions on those of the web above it.  Below all pieces but the cap the path is
determined by the path above, by facets that are copies or unions of facets above; the zip needs
that its weight vanishes when the path below does not exist; at a cap the sum over the colourings
of the digon is polynomial in the facet above.

* `FoamCat.SymModel.pieceSum_mem`: the pieces.
* `FoamCat.SymModel.stateOp_mem_webLattice`: every combination of foams keeps the lattices.
-/

namespace FoamCat.SymModel

open PresentedBicategory Finsupp

variable {n : ℕ} {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {x : Fin n → K}
  {T : Type*} {R : Subalgebra k (T → K)}

/-- Inserting facets in place of others in a polynomial colouring. -/
theorem isColouringPolynomial_replace {c : T → List (Finset (Fin n))}
    (hc : IsColouringPolynomial x R c) {p r : ℕ} (hp : ∀ t, p ≤ (c t).length)
    (M : List (T → Finset (Fin n))) (hM : ∀ f ∈ M, IsFacetPolynomial x R f) :
    IsColouringPolynomial x R fun t => (c t).take p ++ M.map (fun f => f t) ++ (c t).drop r :=
  isColouringPolynomial_splice hc hc hp r M hM

section Splice

variable {σ : T → List (List (Finset (Fin n)))} {p r : ℕ}
  (hσ : ∀ i, IsColouringPolynomial x R fun t => (σ t).getD i [])
  (hp : ∀ t, p ≤ (σ t).length)
include hσ hp

/-- A polynomial function of a path with some regions replaced. -/
theorem aeval_replace_mem (M : List (T → List (Finset (Fin n))))
    (hM : ∀ f ∈ M, IsColouringPolynomial x R f) (P : MvPolynomial (ℕ × ℕ × ℕ) k) :
    (fun t => MvPolynomial.aeval (fun q =>
      pathVar x q ((σ t).take p ++ M.map (fun f => f t) ++ (σ t).drop r)) P) ∈ R :=
  aeval_pathVar_mem (forall_getD_splice [] (IsColouringPolynomial x R) hσ hσ hp r M hM) P

variable {cR cL : T → List (Finset (Fin n))} (hcR : IsColouringPolynomial x R cR)
  (hcL : IsColouringPolynomial x R cL)
include hcR hcL

/-- One coloured path below, with its weight. -/
theorem sum_mul_aeval_mem_of_unique {S : T → Finset (List (List (Finset (Fin n))))}
    {m : T → List (Finset (Fin n))} (hm : IsColouringPolynomial x R m)
    (hS : ∀ t, S t = {[cL t, m t, cR t]}) {W : T → List (List (Finset (Fin n))) → K}
    {w : T → K} (hw : w ∈ R) (hW : ∀ t, W t [cL t, m t, cR t] = w t)
    (P : MvPolynomial (ℕ × ℕ × ℕ) k) :
    (fun t => ∑ s ∈ S t, W t s * MvPolynomial.aeval (fun q =>
      pathVar x q ((σ t).take p ++ s ++ (σ t).drop r)) P) ∈ R := by
  have e := aeval_replace_mem hσ hp (r := r) [cL, m, cR] (by simp [hcL, hcR, hm]) P
  simp only [List.map_cons, List.map_nil] at e
  convert mul_mem hw e using 1
  funext t
  rw [hS, Finset.sum_singleton, hW, Pi.mul_apply]

omit hcL in
/-- No vertex below, with a weight that vanishes where the ends differ. -/
theorem sum_mul_aeval_mem_of_nil {W : T → List (List (Finset (Fin n))) → K} {w : T → K}
    (hw : w ∈ R) (hne : ∀ t, cL t ≠ cR t → w t = 0) (hW : ∀ t, cL t = cR t → W t [cR t] = w t)
    (P : MvPolynomial (ℕ × ℕ × ℕ) k) :
    (fun t => ∑ s ∈ pathsBetween webSucc [] (cR t) (cL t), W t s * MvPolynomial.aeval (fun q =>
      pathVar x q ((σ t).take p ++ s ++ (σ t).drop r)) P) ∈ R := by
  have e := aeval_replace_mem hσ hp (r := r) [cR] (by simp [hcR]) P
  simp only [List.map_cons, List.map_nil] at e
  convert mul_mem hw e using 1
  funext t
  rw [Pi.mul_apply]
  by_cases h : cL t = cR t
  · rw [show pathsBetween webSucc [] (cR t) (cL t) = {[cR t]} by
      ext s
      simp [mem_pathsBetween, IsPath, h], Finset.sum_singleton, hW t h]
  · rw [show pathsBetween webSucc [] (cR t) (cL t) = ∅ by
      ext s
      simp [mem_pathsBetween, IsPath, h], Finset.sum_empty, hne t h, zero_mul]

end Splice

/-- The place next to the facets left of a window. -/
theorem getD_append_window {CL t₀ CR : List (Finset (Fin n))} {i : ℕ} (hi : i < t₀.length) :
    (CL ++ t₀ ++ CR).getD (CL.length + i) ∅ = t₀.getD i ∅ := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hi]

variable {g : FoamGen} {σ : T → List (List (Finset (Fin n)))} {p r : ℕ}
  {cR cL : T → List (Finset (Fin n))}
  (hσ : ∀ i, IsColouringPolynomial x R fun t => (σ t).getD i [])
  (hp : ∀ t, p ≤ (σ t).length)
  (hcR : IsColouringPolynomial x R cR) (hcL : IsColouringPolynomial x R cL)
  (hok : ∀ t, disjointOk g.reg (cR t))
  (htop : ∀ t, ∃ s, IsPath (succStep webSucc) g.cod (cR t) (cL t) s)
include hσ hp hcR hcL hok htop

omit hcL in
/-- The cap. -/
theorem pieceSum_mem_cap [CharZero k] (hx : Function.Injective x) {a b : ℕ}
    (hπ : g.piece = .cap a b) (P : MvPolynomial (ℕ × ℕ × ℕ) k) :
    (fun t => ∑ s ∈ pathsBetween webSucc g.dom (cR t) (cL t), foamWeight x g s [] *
      MvPolynomial.aeval (fun q => pathVar x q ((σ t).take p ++ s ++ (σ t).drop r)) P) ∈ R := by
  classical
  have key : ∀ t, ∃ CL S CR, CL.length = g.left.length ∧ cR t = CL ++ [S] ++ CR ∧ cL t = cR t ∧
      S.card = a + b ∧ pathsBetween webSucc g.dom (cR t) (cL t) =
        if 0 < a ∧ 0 < b then (S.powersetCard a).image fun A =>
          [cR t, CL ++ [A, S \ A] ++ CR, cR t] else ∅ := by
    intro t
    obtain ⟨s, hs⟩ := htop t
    obtain ⟨CL, t₀, t₀', CR, s₀, hl, e₁, e₂, hsrc, -, hs₀, hb⟩ := exists_window (hok t) hs
    rw [hπ] at hsrc hs₀ hb
    obtain ⟨rfl, -⟩ := hs₀
    obtain ⟨S, rfl, hS⟩ := exists_of_map_card_singleton hsrc
    refine ⟨CL, S, CR, hl, e₁, e₂.trans e₁.symm, hS, hb.trans ?_⟩
    ext s'
    simp only [Finset.mem_image, mem_pathsBetween, FoamPiece.bottom, isPath_pair,
      mem_webSucc_split_zero]
    constructor
    · rintro ⟨s₁, ⟨d, ⟨⟨ha, hab⟩, A, hA, rfl⟩, -, rfl⟩, rfl⟩
      rw [if_pos ⟨ha, by omega⟩, Finset.mem_image]
      exact ⟨A, hA, by simp [e₁]⟩
    · intro h
      split_ifs at h with hab
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
        refine ⟨_, ⟨_, ⟨⟨hab.1, by omega⟩, A, hA, rfl⟩, ?_, rfl⟩, by simp [e₁]⟩
        rw [mem_webSucc_merge_zero, Finset.card_sdiff_of_subset hAS,
          Finset.union_sdiff_of_subset hAS]
        exact ⟨⟨Finset.disjoint_sdiff, by omega, by omega⟩, rfl⟩
      · simp at h
  choose CL S CR hl hc hLR hS hpaths using key
  by_cases hab : 0 < a ∧ 0 < b
  swap
  · simp only [hpaths, if_neg hab, Finset.sum_empty]
    exact zero_mem R
  have hSg : S = fun t => (cR t).getD g.left.length ∅ := funext fun t => by
    rw [hc t, ← hl t]
    exact (getD_append_window (CL := CL t) (t₀ := [S t]) (CR := CR t) (i := 0) (by simp)).symm
  have he : ∀ j, (fun t => elemOn x (S t) j) ∈ R := hSg ▸ hcR g.left.length
  let Φ : MvPolynomial (Fin a) R →ₐ[k] ({q : T × Finset (Fin n) //
      q.2 ∈ (S q.1).powersetCard a} → K) :=
    { toRingHom := RingHom.pi fun q => pointEval R q.1.1 fun i : Fin a => elemOn x q.1.2 (i + 1)
      commutes' := fun c => funext fun q => by
        simp [pointEval] }
  have hlift : ∀ f : T → List (Finset (Fin n)), IsColouringPolynomial x R f →
      IsColouringPolynomial x Φ.range fun q => f q.1.1 := fun f hf i j =>
    ⟨MvPolynomial.C ⟨_, hf i j⟩, funext fun q => by simp [Φ, pointEval]⟩
  have hA : IsFacetPolynomial x Φ.range fun q => q.1.2 := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨1, funext fun q => by simp [Φ]⟩
    by_cases hja : j ≤ a
    · exact ⟨MvPolynomial.X ⟨j - 1, by omega⟩, funext fun q => by
        simp [Φ, pointEval, Nat.sub_add_cancel hj]⟩
    · exact ⟨0, funext fun q => by
        have := (Finset.mem_powersetCard.1 q.2).2
        simp [Φ, elemOn_eq_zero x q.1.2 (show q.1.2.card < j by omega)]⟩
  have hB : IsFacetPolynomial x Φ.range fun q => S q.1.1 \ q.1.2 := fun j => by
    obtain ⟨Q, hQ⟩ := exists_eval_elemOn_sdiff he a j
    exact ⟨Q, funext fun q => hQ q.1.1 q.1.2 (Finset.mem_powersetCard.1 q.2).1
      (Finset.mem_powersetCard.1 q.2).2⟩
  have hlen : ∀ t, g.left.length ≤ (cR t).length := fun t => by simp [hc t, hl t]
  have hm := isColouringPolynomial_replace (R := Φ.range) (hlift cR hcR)
    (p := g.left.length) (r := g.left.length + 1) (fun q => hlen q.1.1)
    [fun q => q.1.2, fun q => S q.1.1 \ q.1.2] (by simp [hA, hB])
  have hσ' : ∀ i, IsColouringPolynomial x Φ.range fun q => (σ q.1.1).getD i [] := fun i =>
    hlift _ (hσ i)
  obtain ⟨Q, hQ⟩ := aeval_replace_mem hσ' (fun q => hp q.1.1) (r := r)
    [fun q => cR q.1.1, fun q => (cR q.1.1).take g.left.length ++ [q.1.2, S q.1.1 \ q.1.2] ++
      (cR q.1.1).drop (g.left.length + 1), fun q => cR q.1.1]
    (by
      simp only [List.map_cons, List.map_nil] at hm
      simp [hlift cR hcR]
      simpa using hm) P
  convert sum_powersetCard_mem he hx hS Q using 1
  funext t
  rw [hpaths t, if_pos hab, Finset.sum_image fun A hA A' hA' e => by
    simp only [List.cons.injEq, List.append_cancel_right_eq, List.append_cancel_left_eq] at e
    exact e.2.1.1]
  refine Finset.sum_congr rfl fun A hA => ?_
  have e := congrFun hQ ⟨(t, A), hA⟩
  simp only [List.map_cons, List.map_nil] at e
  rw [show (cR t).take g.left.length = CL t by simp [hc t, ← hl t],
    show (cR t).drop (g.left.length + 1) = CR t by simp [hc t, ← hl t]] at e
  rw [mul_comm (pointEval _ _ _ _), show pointEval R t (fun i : Fin a => elemOn x A (i + 1)) Q =
    MvPolynomial.aeval (fun q => pathVar x q ((σ t).take p ++
      [cR t, CL t ++ [A, S t \ A] ++ CR t, cR t] ++ (σ t).drop r)) P from e]
  simp [foamWeight, hπ, ← hl t, List.getD_eq_getElem?_getD]

/-- **The pieces keep polynomiality.** -/
theorem pieceSum_mem [CharZero k] (hx : Function.Injective x) (P : MvPolynomial (ℕ × ℕ × ℕ) k) :
    (fun t => ∑ s ∈ pathsBetween webSucc g.dom (cR t) (cL t), foamWeight x g s [] *
      MvPolynomial.aeval (fun q => pathVar x q ((σ t).take p ++ s ++ (σ t).drop r)) P) ∈ R := by
  classical
  have window := fun t => (htop t).elim fun s hs => exists_window (hok t) hs
  choose CL t₀ t₀' CR s₀ hl hcR' hcL' hsrc hdisj hs₀ hb using window
  have hget : ∀ t i, i < (t₀ t).length →
      (cR t).getD (g.left.length + i) ∅ = (t₀ t).getD i ∅ := fun t i hi => by
    rw [hcR', ← hl t]
    exact getD_append_window hi
  have hgetL : ∀ t i, i < (t₀' t).length →
      (cL t).getD (g.left.length + i) ∅ = (t₀' t).getD i ∅ := fun t i hi => by
    rw [hcL', ← hl t]
    exact getD_append_window hi
  cases hπ : g.piece with
  | cap a b => exact pieceSum_mem_cap hσ hp hcR hok htop hx hπ P
  | dot a j =>
    rw [show g.dom = [] by simp [FoamGen.dom, hπ, FoamPiece.bottom]]
    refine sum_mul_aeval_mem_of_nil hσ hp hcR (hcR g.left.length (j + 1))
      (fun t h => absurd ?_ h) (fun t _ => by simp [foamWeight, hπ]) P
    have h := hs₀ t
    rw [hπ] at h
    rw [hcL', hcR', h.1]
  | cup a b =>
    rw [show g.dom = [] by simp [FoamGen.dom, hπ, FoamPiece.bottom]]
    refine sum_mul_aeval_mem_of_nil hσ hp hcR (one_mem R)
      (fun t h => absurd ?_ h) (fun t _ => by simp [foamWeight, hπ]) P
    have h := hs₀ t
    have h' := hsrc t
    rw [hπ] at h h'
    obtain ⟨S, e, -⟩ := exists_of_map_card_singleton h'
    simp only [FoamPiece.top, isPath_pair, e, mem_webSucc_split_zero] at h
    obtain ⟨d, ⟨-, A, hA, rfl⟩, hd, -⟩ := h
    rw [mem_webSucc_merge_zero, Finset.union_sdiff_of_subset (Finset.mem_powersetCard.1 hA).1] at hd
    rw [hcL', hcR', e, hd.2]
  | zip a b =>
    rw [show g.dom = [] by simp [FoamGen.dom, hπ, FoamPiece.bottom]]
    have key : ∀ t, ∃ A B A' B', t₀ t = [A, B] ∧ t₀' t = [A', B'] ∧ A.card = a ∧ B.card = b ∧
        A'.card = a ∧ (A ≠ A' → ¬ Disjoint B A') ∧ (A = A' → B = B') := fun t => by
      have h := hs₀ t
      have h' := hsrc t
      rw [hπ] at h h'
      obtain ⟨A, B, e, hA, hB⟩ := exists_of_map_card_pair h'
      simp only [FoamPiece.top, isPath_pair, e, mem_webSucc_merge_zero] at h
      obtain ⟨d, ⟨⟨hAB, -⟩, rfl⟩, hd, -⟩ := h
      rw [mem_webSucc_split_zero] at hd
      obtain ⟨-, A', hA', e'⟩ := hd
      obtain ⟨hA'S, hA'c⟩ := Finset.mem_powersetCard.1 hA'
      refine ⟨A, B, A', _, e, e', hA, hB, hA'c, fun hne hd => hne ?_, fun he => ?_⟩
      · exact (Finset.eq_of_subset_of_card_le (fun q hq => (Finset.mem_union.1 (hA'S hq)).resolve_right
          fun hq' => Finset.disjoint_left.1 hd hq' hq) (by omega)).symm
      · rw [← he, Finset.union_sdiff_cancel_left hAB]
    choose A B A' B' e e' hA hB hA' hne heq using key
    have hBg : B = fun t => (cR t).getD (g.left.length + 1) ∅ := funext fun t => by
      rw [hget t 1 (by simp [e t]), e t]
      rfl
    have hAg : A' = fun t => (cL t).getD (g.left.length + 0) ∅ := funext fun t => by
      rw [hgetL t 0 (by simp [e' t]), e' t]
      rfl
    refine sum_mul_aeval_mem_of_nil hσ hp hcR
      (discriminant_mem (x := x) hB hA' (hBg ▸ hcR _) (hAg ▸ hcL _)) (fun t h => ?_)
      (fun t h => ?_) P
    · refine discriminant_eq_zero x (hne t fun hAA => h ?_)
      rw [hcL', hcR', e, e', hAA, heq t hAA]
    · rw [hcL' t, hcR' t, e, e'] at h
      obtain ⟨hAA, -⟩ : A' t = A t ∧ B' t = B t := by simpa using h
      simp only [foamWeight, hπ, List.headI_cons]
      rw [hget t 1 (by simp [e t]), ← Nat.add_zero g.left.length, hget t 0 (by simp [e t]), e t,
        hAA]
      rfl
  | unzip a b =>
    have key : ∀ t, ∃ A B, t₀ t = [A, B] ∧ A.card = a ∧ B.card = b ∧ Disjoint A B ∧
        t₀' t = t₀ t := fun t => by
      have h := hs₀ t
      have h' := hsrc t
      have hd := hdisj t
      rw [hπ] at h h'
      obtain ⟨A, B, e, hA, hB⟩ := exists_of_map_card_pair h'
      rw [e] at hd
      exact ⟨A, B, e, hA, hB, by simpa using hd, h.1⟩
    choose A B e hA hB hAB he using key
    by_cases hab : 0 < a ∧ 0 < b
    swap
    · convert zero_mem R using 1
      funext t
      rw [hb t, Finset.sum_eq_zero]
      · rfl
      intro s hs
      simp only [Finset.mem_image, mem_pathsBetween, hπ, FoamPiece.bottom, isPath_pair, e t,
        mem_webSucc_merge_zero, hA t, hB t] at hs
      obtain ⟨_, ⟨_, ⟨⟨-, h₁, h₂⟩, -⟩, -⟩, -⟩ := hs
      exact absurd ⟨h₁, h₂⟩ hab
    have hm := isColouringPolynomial_replace hcR (p := g.left.length) (r := g.left.length + 2)
      (fun t => by simp [hcR' t, hl t]) [fun t => A t ∪ B t] (by
        simp only [List.mem_singleton, forall_eq]
        refine IsFacetPolynomial.union ?_ ?_ hAB
        · rw [show A = fun t => (cR t).getD (g.left.length + 0) ∅ from funext fun t => by
            rw [hget t 0 (by simp [e t]), e t]; rfl]
          exact hcR _
        · rw [show B = fun t => (cR t).getD (g.left.length + 1) ∅ from funext fun t => by
            rw [hget t 1 (by simp [e t]), e t]; rfl]
          exact hcR _)
    refine sum_mul_aeval_mem_of_unique hσ hp hcR hcL hm (fun t => ?_) (one_mem R)
      (fun t => by simp [foamWeight, hπ]) P
    rw [hb t]
    ext s
    simp only [Finset.mem_image, mem_pathsBetween, hπ, FoamPiece.bottom, isPath_pair, e t,
      mem_webSucc_merge_zero, List.map_cons, List.map_nil]
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨s₁, ⟨d, ⟨-, rfl⟩, -, rfl⟩, rfl⟩
      simp [hcL', hcR', e, he, ← hl t]
    · rintro rfl
      refine ⟨[t₀' t, [A t ∪ B t], [A t, B t]], ⟨_, ⟨⟨hAB t, by simp [hA t, hab], by
        simp [hB t, hab]⟩, rfl⟩, ?_, rfl⟩, by simp [hcL', hcR', e, he, ← hl t]⟩
      rw [mem_webSucc_split_zero, he t, e t, Finset.card_union_of_disjoint (hAB t), hA t, hB t]
      exact ⟨⟨hab.1, by omega⟩, A t, Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hA t⟩,
        by rw [Finset.union_sdiff_cancel_left (hAB t)]⟩
  | assoc a b c =>
    have key : ∀ t, ∃ A B C S, t₀ t = [S] ∧ t₀' t = [A, B, C] ∧ Disjoint A B ∧
        (0 < a ∧ 0 < b ∧ 0 < C.card) ∧ A.card = a ∧ B.card = b ∧ C.card = c ∧
        Disjoint (A ∪ B) C ∧ S = A ∪ B ∪ C := fun t => by
      have h := hs₀ t
      have h' := hsrc t
      rw [hπ] at h h'
      obtain ⟨S, e, hS⟩ := exists_of_map_card_singleton h'
      simp only [FoamPiece.top, isPath_pair, e, mem_webSucc_split_zero] at h
      obtain ⟨d, ⟨⟨ha, -⟩, A, hA, rfl⟩, hd, -⟩ := h
      rw [mem_webSucc_split_one] at hd
      obtain ⟨d', hd', e'⟩ := hd
      rw [mem_webSucc_split_zero] at hd'
      obtain ⟨⟨hb', hb''⟩, B, hB, rfl⟩ := hd'
      obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.1 hA
      obtain ⟨hBS, hBc⟩ := Finset.mem_powersetCard.1 hB
      have hAB : Disjoint A B := Finset.disjoint_sdiff.mono_right hBS
      have hC : ((S \ A) \ B).card = c := by
        rw [Finset.card_sdiff_of_subset hBS, Finset.card_sdiff_of_subset hAS, hS, hAc, hBc]
        omega
      have hu : A ∪ B ⊆ S := Finset.union_subset hAS (hBS.trans Finset.sdiff_subset)
      refine ⟨A, B, (S \ A) \ B, S, e, e', hAB, ⟨ha, hb', ?_⟩, hAc, hBc, hC, ?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset hBS]
        omega
      · rw [sdiff_sdiff]
        exact Finset.disjoint_sdiff
      · rw [sdiff_sdiff, Finset.sup_eq_union, Finset.union_sdiff_of_subset hu]
    choose A B C S e e' hAB hpos hA hB hC hABC hS using key
    have hm := isColouringPolynomial_replace hcL (p := g.left.length) (r := g.left.length + 2)
      (fun t => by simp [hcL' t, hl t]) [fun t => A t ∪ B t] (by
        simp only [List.mem_singleton, forall_eq]
        refine IsFacetPolynomial.union ?_ ?_ hAB
        · rw [show A = fun t => (cL t).getD (g.left.length + 0) ∅ from funext fun t => by
            rw [hgetL t 0 (by simp [e' t]), e' t]; rfl]
          exact hcL _
        · rw [show B = fun t => (cL t).getD (g.left.length + 1) ∅ from funext fun t => by
            rw [hgetL t 1 (by simp [e' t]), e' t]; rfl]
          exact hcL _)
    refine sum_mul_aeval_mem_of_unique hσ hp hcR hcL hm (fun t => ?_) (one_mem R)
      (fun t => by simp [foamWeight, hπ]) P
    obtain ⟨ha, hb', hc'⟩ := hpos t
    have hu : (A t ∪ B t).card = a + b := by rw [Finset.card_union_of_disjoint (hAB t), hA, hB]
    rw [hb t]
    ext s
    simp only [Finset.mem_image, mem_pathsBetween, hπ, FoamPiece.bottom, isPath_pair, e t, e' t,
      mem_webSucc_split_zero, List.map_cons, List.map_nil]
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨s₁, ⟨d, ⟨-, D, hD, rfl⟩, hd, rfl⟩, rfl⟩
      rw [mem_webSucc_split_zero] at hd
      obtain ⟨-, A₁, hA₁, h₁⟩ := hd
      simp only [List.cons.injEq, and_true] at h₁
      obtain ⟨rfl, h₂, h₃⟩ := h₁
      obtain ⟨hA₁D, -⟩ := Finset.mem_powersetCard.1 hA₁
      have hD' : D = A t ∪ B t := by rw [h₂, Finset.union_sdiff_of_subset hA₁D]
      rw [hD', hS t, Finset.union_sdiff_cancel_left (hABC t)]
      simp [hcL', hcR', e, e', hS t, ← hl t]
    · rintro rfl
      refine ⟨[t₀' t, [A t ∪ B t, C t], t₀ t], ⟨[A t ∪ B t, C t], ⟨⟨by omega, ?_⟩, A t ∪ B t,
        Finset.mem_powersetCard.2 ⟨hS t ▸ Finset.subset_union_left, hu⟩, ?_⟩, ?_, by
          simp [e, e']⟩, by simp [hcL', hcR', e, e', ← hl t]⟩
      · rw [hS t, Finset.card_union_of_disjoint (hABC t)]
        omega
      · rw [hS t, Finset.union_sdiff_cancel_left (hABC t)]
      · rw [mem_webSucc_split_zero]
        exact ⟨⟨ha, by omega⟩, A t, Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hA t⟩,
          by rw [Finset.union_sdiff_cancel_left (hAB t)]⟩
  | coassoc a b c =>
    have key : ∀ t, ∃ A B C S, t₀ t = [S] ∧ t₀' t = [A, B, C] ∧ Disjoint A (B ∪ C) ∧
        Disjoint B C ∧ (0 < a ∧ 0 < b ∧ 0 < C.card) ∧ A.card = a ∧ B.card = b ∧
        S = A ∪ (B ∪ C) := fun t => by
      have h := hs₀ t
      have h' := hsrc t
      rw [hπ] at h h'
      obtain ⟨S, e, hS⟩ := exists_of_map_card_singleton h'
      simp only [FoamPiece.top, isPath_pair, e, mem_webSucc_split_zero] at h
      obtain ⟨d, ⟨⟨hab, habS⟩, D, hD, rfl⟩, hd, -⟩ := h
      rw [mem_webSucc_split_zero] at hd
      obtain ⟨⟨ha, haD⟩, A, hA, e'⟩ := hd
      obtain ⟨hDS, hDc⟩ := Finset.mem_powersetCard.1 hD
      obtain ⟨hAD, hAc⟩ := Finset.mem_powersetCard.1 hA
      have hB : (D \ A).card = b := by
        rw [Finset.card_sdiff_of_subset hAD, hDc, hAc]
        omega
      refine ⟨A, D \ A, S \ D, S, e, e', ?_, ?_, ⟨ha, by omega, ?_⟩, hAc, hB, ?_⟩
      · exact Finset.disjoint_union_right.2
          ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff.mono_left hAD⟩
      · exact Finset.disjoint_sdiff.mono_left Finset.sdiff_subset
      · rw [Finset.card_sdiff_of_subset hDS]
        omega
      · rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hAD,
          Finset.union_sdiff_of_subset hDS]
    choose A B C S e e' hA' hBC hpos hA hB hS using key
    have hm := isColouringPolynomial_replace hcL (p := g.left.length + 1)
      (r := g.left.length + 3) (fun t => by simp [hcL' t, hl t, e' t]) [fun t => B t ∪ C t] (by
        simp only [List.mem_singleton, forall_eq]
        refine IsFacetPolynomial.union ?_ ?_ hBC
        · rw [show B = fun t => (cL t).getD (g.left.length + 1) ∅ from funext fun t => by
            rw [hgetL t 1 (by simp [e' t]), e' t]; rfl]
          exact hcL _
        · rw [show C = fun t => (cL t).getD (g.left.length + 2) ∅ from funext fun t => by
            rw [hgetL t 2 (by simp [e' t]), e' t]; rfl]
          exact hcL _)
    refine sum_mul_aeval_mem_of_unique hσ hp hcR hcL hm (fun t => ?_) (one_mem R)
      (fun t => by simp [foamWeight, hπ]) P
    obtain ⟨ha, hb', hc'⟩ := hpos t
    rw [hb t]
    ext s
    simp only [Finset.mem_image, mem_pathsBetween, hπ, FoamPiece.bottom, isPath_pair, e t, e' t,
      mem_webSucc_split_zero, List.map_cons, List.map_nil]
    rw [Finset.mem_singleton]
    constructor
    · rintro ⟨s₁, ⟨d, ⟨-, A₁, hA₁, rfl⟩, hd, rfl⟩, rfl⟩
      rw [mem_webSucc_split_one] at hd
      obtain ⟨d', hd', h₁⟩ := hd
      simp only [List.cons.injEq] at h₁
      obtain ⟨rfl, rfl⟩ := h₁
      rw [hS t, Finset.union_sdiff_cancel_left (hA' t)]
      simp [hcL', hcR', e, e', hS t, ← hl t, List.take_append, List.drop_append, List.take_of_length_le, List.drop_eq_nil_of_le]
    · rintro rfl
      refine ⟨[t₀' t, [A t, B t ∪ C t], t₀ t], ⟨[A t, B t ∪ C t], ⟨⟨ha, ?_⟩, A t,
        Finset.mem_powersetCard.2 ⟨hS t ▸ Finset.subset_union_left, hA t⟩, ?_⟩, ?_, by
          simp [e, e']⟩, by simp [hcL', hcR', e, e', ← hl t, List.take_append, List.drop_append, List.take_of_length_le,
            List.drop_eq_nil_of_le]⟩
      · rw [hS t, Finset.card_union_of_disjoint (hA' t), Finset.card_union_of_disjoint (hBC t),
          hA t]
        omega
      · rw [hS t, Finset.union_sdiff_cancel_left (hA' t)]
      · rw [mem_webSucc_split_one]
        refine ⟨[B t, C t], mem_webSucc_split_zero.2 ⟨⟨hb', ?_⟩, B t,
          Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hB t⟩,
          by rw [Finset.union_sdiff_cancel_left (hBC t)]⟩, rfl⟩
        rw [Finset.card_union_of_disjoint (hBC t), hB t]
        omega
  | interchange u M v =>
    have key : ∀ t, ∃ U N V U' V', U.length = u.input.length ∧ N.length = M.length ∧
        V.length = v.input.length ∧ U' ∈ webSucc (u.step 0) U ∧ V' ∈ webSucc (v.step 0) V ∧
        t₀ t = U ++ N ++ V ∧ t₀' t = U' ++ N ++ V' := fun t => by
      have h := hs₀ t
      have h' := hsrc t
      rw [hπ] at h h'
      obtain ⟨c₁, V, e, h₁, hV⟩ := List.map_eq_append_iff.1 h'
      obtain ⟨U, N, rfl, hU, hN⟩ := List.map_eq_append_iff.1 h₁
      rw [e] at h
      have hU' := (List.length_map _).symm.trans (congrArg List.length hU)
      have hN' := (List.length_map _).symm.trans (congrArg List.length hN)
      have hV' := (List.length_map _).symm.trans (congrArg List.length hV)
      simp only [FoamPiece.top, ← hN'] at h
      obtain ⟨U', hU₁, V', hV₁, e', -⟩ := (isPath_distant' hU' hV').1 h
      exact ⟨U, N, V, U', V', hU', hN', hV', hU₁, hV₁, e, e'⟩
    choose U N V U' V' hU hN hV hU' hV' e e' using key
    have hm : IsColouringPolynomial x R fun t =>
        (cR t).take (g.left.length + u.input.length + M.length) ++
          ([] : List (T → Finset (Fin n))).map (fun f => f t) ++
          (cL t).drop (g.left.length + u.output.length + M.length) :=
      isColouringPolynomial_splice hcR hcL (fun t => by
        simp [hcR' t, e t, hl t, hU t, hN t]
        omega) _ [] (by simp)
    refine sum_mul_aeval_mem_of_unique hσ hp hcR hcL hm (fun t => ?_) (one_mem R)
      (fun t => by simp [foamWeight, hπ]) P
    have hlU' := length_of_mem_webSucc (hU t ▸ stepLength_vertex u) (hU' t)
    rw [hb t, show pathsBetween webSucc g.piece.bottom (t₀ t) (t₀' t) =
        {[t₀' t, U t ++ N t ++ V' t, t₀ t]} by
      ext s
      rw [mem_pathsBetween, Finset.mem_singleton, hπ, e t]
      simp only [FoamPiece.bottom, ← hN t]
      rw [isPath_distant (hU t) (hV t)]
      constructor
      · rintro ⟨A, hA, B, hB, h, rfl⟩
        rw [e' t] at h ⊢
        rw [List.append_assoc, List.append_assoc] at h
        obtain ⟨rfl, h'⟩ := List.append_inj h (by
          rw [hlU', length_of_mem_webSucc (hU t ▸ stepLength_vertex u) hA])
        obtain rfl := List.append_cancel_left h'
        rfl
      · rintro rfl
        exact ⟨U' t, hU' t, V' t, hV' t, e' t, by rw [e' t]⟩, Finset.image_singleton]
    rw [hcR' t, hcL' t, e t, e' t, show CL t ++ (U t ++ N t ++ V t) ++ CR t =
        (CL t ++ U t ++ N t) ++ (V t ++ CR t) by simp,
      show CL t ++ (U' t ++ N t ++ V' t) ++ CR t = (CL t ++ U' t ++ N t) ++ (V' t ++ CR t) by simp,
      List.take_left' (by simp [hl t, hU t, hN t, Nat.add_assoc]),
      List.drop_left' (by simp [hl t, hlU', hN t, Nat.add_assoc])]
    simp
  | interchangeInv u M v =>
    have key : ∀ t, ∃ U N V U' V', U.length = u.input.length ∧ N.length = M.length ∧
        V.length = v.input.length ∧ U' ∈ webSucc (u.step 0) U ∧ V' ∈ webSucc (v.step 0) V ∧
        t₀ t = U ++ N ++ V ∧ t₀' t = U' ++ N ++ V' := fun t => by
      have h := hs₀ t
      have h' := hsrc t
      rw [hπ] at h h'
      obtain ⟨c₁, V, e, h₁, hV⟩ := List.map_eq_append_iff.1 h'
      obtain ⟨U, N, rfl, hU, hN⟩ := List.map_eq_append_iff.1 h₁
      rw [e] at h
      have hU' := (List.length_map _).symm.trans (congrArg List.length hU)
      have hN' := (List.length_map _).symm.trans (congrArg List.length hN)
      have hV' := (List.length_map _).symm.trans (congrArg List.length hV)
      simp only [FoamPiece.top, ← hN'] at h
      obtain ⟨U', hU₁, V', hV₁, e', -⟩ := (isPath_distant hU' hV').1 h
      exact ⟨U, N, V, U', V', hU', hN', hV', hU₁, hV₁, e, e'⟩
    choose U N V U' V' hU hN hV hU' hV' e e' using key
    have hlU' := fun t => length_of_mem_webSucc (hU t ▸ stepLength_vertex u) (hU' t)
    have hm : IsColouringPolynomial x R fun t =>
        (cL t).take (g.left.length + u.output.length + M.length) ++
          ([] : List (T → Finset (Fin n))).map (fun f => f t) ++
          (cR t).drop (g.left.length + u.input.length + M.length) :=
      isColouringPolynomial_splice hcL hcR (fun t => by
        simp [hcL' t, e' t, hl t, hlU' t, hN t]
        omega) _ [] (by simp)
    refine sum_mul_aeval_mem_of_unique hσ hp hcR hcL hm (fun t => ?_) (one_mem R)
      (fun t => by simp [foamWeight, hπ]) P
    rw [hb t, show pathsBetween webSucc g.piece.bottom (t₀ t) (t₀' t) =
        {[t₀' t, U' t ++ N t ++ V t, t₀ t]} by
      ext s
      rw [mem_pathsBetween, Finset.mem_singleton, hπ, e t]
      simp only [FoamPiece.bottom, ← hN t]
      rw [isPath_distant' (hU t) (hV t)]
      constructor
      · rintro ⟨A, hA, B, hB, h, rfl⟩
        rw [e' t] at h ⊢
        rw [List.append_assoc, List.append_assoc] at h
        obtain ⟨rfl, h'⟩ := List.append_inj h (by
          rw [hlU', length_of_mem_webSucc (hU t ▸ stepLength_vertex u) hA])
        obtain rfl := List.append_cancel_left h'
        rfl
      · rintro rfl
        exact ⟨U' t, hU' t, V' t, hV' t, e' t, by rw [e' t]⟩, Finset.image_singleton]
    rw [hcR' t, hcL' t, e t, e' t, show CL t ++ (U t ++ N t ++ V t) ++ CR t =
        (CL t ++ U t ++ N t) ++ (V t ++ CR t) by simp,
      show CL t ++ (U' t ++ N t ++ V' t) ++ CR t = (CL t ++ U' t ++ N t) ++ (V' t ++ CR t) by simp,
      List.take_left' (by simp [hl t, hlU' t, hN t, Nat.add_assoc]),
      List.drop_left' (by simp [hl t, hU t, hN t, Nat.add_assoc])]
    simp

omit hσ hp hcR hcL hok htop

variable {o : Option (List ℕ)}

/-- The local operators keep the ends of disjointly coloured paths. -/
theorem keepsEnds_foamLoc_disjointOk :
    KeepsEnds (succStep (webSucc (n := n))) disjointOk FoamGen.reg FoamGen.dom FoamGen.cod
      (foamLoc x) :=
  keepsEnds_weightLoc webSucc FoamGen.cod disjointOk FoamGen.reg FoamGen.dom (foamWeight x)

/-- **One layer keeps the lattices.** -/
theorem stateOp_layer_mem_webLattice [CharZero k] (hx : Function.Injective x) {u v : List WebStep}
    {g : FoamGen} (hg : g.reg = wordAct (webAct n) v o)
    {w : List (List (Finset (Fin n))) →₀ K} (hw : w ∈ webLattice k x o (u ++ g.dom ++ v)) :
    stateOp (foamLoc x) (FreeAlgebra.ι K (u, g, v)) w ∈ webLattice k x o (u ++ g.cod ++ v) := by
  obtain ⟨P, hP⟩ := exists_aeval_eq_of_mem_webLattice hw
  refine mem_webLattice.2 ⟨?_, ?_⟩
  · refine map_mem_of_forall_single _ (fun s hs => ?_) (mem_webLattice.1 hw).1
    rw [stateOp_ι]
    exact labelOp_mem_pathStates stepsAllowed_disjointOk keepsEnds_foamLoc_disjointOk (l := (u, g, v))
      hg hs
  set T := disjointStates (n := n) o (u ++ g.cod ++ v) with hT
  have key : ∀ s : T, ∃ c c₁ c₂ c₃ pre t post, s.1 = pre ++ t ++ post ∧ pre.length = u.length ∧
      post.length = v.length ∧ disjointOk o c ∧ disjointOk g.reg c₁ ∧
      IsPath (succStep webSucc) u c₂ c₃ (pre ++ [c₂]) ∧ IsPath (succStep webSucc) g.cod c₁ c₂ t ∧
      IsPath (succStep webSucc) v c c₁ (c₁ :: post) ∧ s.1.take u.length = pre ∧
      s.1.drop (u.length + g.cod.length + 1) = post ∧ s.1.getD u.length [] = c₂ ∧
      s.1.getD (u.length + g.cod.length) [] = c₁ := fun s => by
    obtain ⟨c, c₁, c₂, c₃, pre, t, post, e, hpre, hpost, hc, hc₁, hu, ht, hv⟩ :=
      IsPathState.exists_context stepsAllowed_disjointOk s.2
    have hlt := ht.length_eq
    obtain ⟨r, hr⟩ := ht.exists_cons
    obtain ⟨q, hq⟩ := ht.exists_concat
    refine ⟨c, c₁, c₂, c₃, pre, t, post, e, hpre, hpost, hc, hg ▸ hc₁, hu, ht, hv, ?_, ?_, ?_, ?_⟩
    · rw [e, ← hpre, List.append_assoc, List.take_left']
      rfl
    · rw [e, List.drop_left']
      simp [hpre, hlt, Nat.add_assoc]
    · rw [e, hr, ← hpre]
      simp
    · have hql : q.length = g.cod.length := by
        simpa [hq] using hlt
      rw [e, hq, ← hpre, ← hql]
      simp
  have hsum := pieceSum_mem (T := T) (R := pathPolynomials k x T) (g := g) (σ := fun s => s.1)
    (p := u.length) (r := u.length + g.cod.length + 1)
    (cR := fun s => s.1.getD (u.length + g.cod.length) []) (cL := fun s => s.1.getD u.length [])
    (fun i => isColouringPolynomial_getD i)
    (fun s => by
      obtain ⟨c, c₁, c₂, c₃, pre, t, post, e, hpre, -⟩ := key s
      simp [e, hpre])
    (isColouringPolynomial_getD _) (isColouringPolynomial_getD _)
    (fun s => by
      obtain ⟨c, c₁, c₂, c₃, pre, t, post, -, -, -, -, hc₁, -, -, -, -, -, -, e⟩ := key s
      simp only [e]
      exact hc₁)
    (fun s => by
      obtain ⟨c, c₁, c₂, c₃, pre, t, post, -, -, -, -, -, -, ht, -, -, -, e₁, e₂⟩ := key s
      exact ⟨t, by simpa only [e₁, e₂] using ht⟩)
    hx P
  convert hsum using 1
  funext s
  obtain ⟨c, c₁, c₂, c₃, pre, t, post, e, hpre, hpost, hc, -, hu, ht, hv, e₁, e₂, e₃, e₄⟩ := key s
  rw [e₁, e₂, e₃, e₄, e, stateOp_layer_apply x (mem_webLattice.1 hw).1 hpre hpost ht]
  refine Finset.sum_congr rfl fun t₀ ht₀ => ?_
  rw [hP]
  · rfl
  refine ⟨c, c₃, hc, ?_⟩
  have h₀ := (mem_pathsBetween webSucc).1 ht₀
  obtain ⟨q, rfl⟩ := h₀.exists_concat
  rw [List.append_assoc]
  refine isPath_append.2 ⟨c₂, pre, q ++ [c₁] ++ post, hu, ?_, by simp⟩
  exact isPath_append.2 ⟨c₁, q, c₁ :: post, h₀, hv, by simp⟩

/-- **Foams keep the lattices**: a combination of foams over `k` sends the polynomial functions
on the colourings of its source to those of its target. -/
theorem stateOp_mem_webLattice [CharZero k] (hx : Function.Injective x) {y z : List WebStep}
    {m : FoamCell k} (hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o y z)
    {v : List (List (Finset (Fin n))) →₀ K} (hv : v ∈ webLattice k x o y) :
    stateOp (foamLoc x) (FreeAlgebra.lift k (FreeAlgebra.ι K) m) v ∈ webLattice k x o z := by
  induction hm using Submodule.span_induction generalizing v with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing y v with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using hv
    | cons l d ih =>
      obtain ⟨h1, h2, rfl, h4⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, map_mul, stateOp_mul, LinearMap.comp_apply,
        FreeAlgebra.lift_ι_apply]
      exact ih (stateOp_layer_mem_webLattice hx h1 hv) h4
  | zero => simp
  | add m m' _ _ ihm ihm' =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact add_mem (ihm hv) (ihm' hv)
  | smul c m _ ihm =>
    rw [map_smul, ← algebraMap_smul K c, map_smul, LinearMap.smul_apply, algebraMap_smul]
    exact Submodule.smul_mem _ _ (ihm hv)

end FoamCat.SymModel
