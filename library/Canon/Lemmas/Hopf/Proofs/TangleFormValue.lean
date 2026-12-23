import Canon.Bridge.Proofs.Hopf.PieceEntries
import Canon.Lemmas.Hopf.Proofs.TangleFormEvents
import Canon.Lyubashenko.Proofs.Contraction.NoClose

/-!
# The value of a tangle diagram coloured by a module

The strands of a tangle diagram without upper ends and without closed components are coloured by a
module `V` of a ribbon Hopf algebra `(A, R, κ)`.  In the ribbon category of modules the diagram then
has a value, a linear form on a tensor product of copies of `V` and of its dual.  On tensors of
basis vectors this is the state sum of the diagram.

## Main definitions

* `Hopf.IsLineVec`: the tensors of basis vectors on a line of strands coloured by `V`.

## Main results

* `Hopf.IsLineVec.zv_apply`: the value of a word of events is its state sum `Hopf.eventForm`.
-/

open CategoryTheory MonoidalCategory TensorProduct Canon Canon.SlicedTangle
open Lyubashenko.Contraction

namespace Hopf

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {n : ℕ} {V : FDRep k A}
  (b : Module.Basis (Fin n) k V.V)

/-- `x` is the tensor of the basis vectors of the strands of a line in given states. -/
inductive IsLineVec : List (Bool × Fin n) → ∀ L : List (TangleEnd (FDRep k A)),
    (lineObj L).V → Prop
  | nil : IsLineVec [] [] (1 : k)
  | cons {L : List (TangleEnd (FDRep k A))} {l : List (Bool × Fin n)} {x : (lineObj L).V}
      (s : Bool × Fin n) (h : IsLineVec l L x) :
      IsLineVec (s :: l) ((V, s.1) :: L) (stateVec b s ⊗ₜ[k] x)

variable {b}

/-- The states of a line determine it. -/
theorem IsLineVec.eq_map {L : List (TangleEnd (FDRep k A))} {l : List (Bool × Fin n)}
    {x : (lineObj L).V} (h : IsLineVec b l L x) : L = l.map fun s => (V, s.1) := by
  induction h with
  | nil => rfl
  | cons s _ ih => rw [ih]; rfl

/-- The tensors of two lines side by side. -/
theorem IsLineVec.append {L L' : List (TangleEnd (FDRep k A))} {l l' : List (Bool × Fin n)}
    {x : (lineObj L).V} {y : (lineObj L').V} (h : IsLineVec b l L x) (h' : IsLineVec b l' L' y) :
    IsLineVec b (l ++ l') (L ++ L')
      ((tensorListAppendIso (endObject id) L L').inv.1 (x ⊗ₜ[k] y)) := by
  induction h with
  | nil =>
    have : (tensorListAppendIso (endObject (id : FDRep k A → FDRep k A)) [] L').inv.1
        ((1 : k) ⊗ₜ[k] y) = y := one_smul k y
    rwa [this]
  | cons s _ ih => exact ih.cons s

/-- The tensor of a line splits into the tensors of its two parts. -/
theorem IsLineVec.exists_append : ∀ {L L' : List (TangleEnd (FDRep k A))}
    {l : List (Bool × Fin n)} {z : (lineObj (L ++ L')).V}, IsLineVec b l (L ++ L') z →
    ∃ l₁ l₂ x y, l = l₁ ++ l₂ ∧ IsLineVec b l₁ L x ∧ IsLineVec b l₂ L' y ∧
      (tensorListAppendIso (endObject id) L L').hom.1 z = x ⊗ₜ[k] y
  | [], L', l, z, h => ⟨[], l, (1 : k), z, rfl, .nil, h, rfl⟩
  | a :: L, L', l, z, h => by
    cases h with
    | cons s h =>
      obtain ⟨l₁, l₂, x, y, rfl, hx, hy, e⟩ := h.exists_append
      exact ⟨s :: l₁, l₂, _, y, rfl, hx.cons s, hy, congrArg
        (fun t => (TensorProduct.assoc k _ _ _).symm (stateVec b s ⊗ₜ[k] t)) e⟩

/-- A line has as many strands as states. -/
theorem IsLineVec.length_eq {L : List (TangleEnd (FDRep k A))} {l : List (Bool × Fin n)}
    {x : (lineObj L).V} (h : IsLineVec b l L x) : L.length = l.length := by
  rw [h.eq_map, List.length_map]

/-- A morphism beside identities, followed by a morphism to the unit, on the vector of a line. -/
theorem IsLineVec.padEnds_apply {P S T R : List (TangleEnd (FDRep k A))}
    {f : lineObj S ⟶ lineObj T} {p s r : List (Bool × Fin n)} {ι : Type*} [Fintype ι] {c : ι → k}
    {t : ι → List (Bool × Fin n)}
    (hf : ∀ m, IsLineVec b s S m → ∃ m' : ι → (lineObj T).V, (∀ u, IsLineVec b (t u) T (m' u)) ∧
      f.1 m = ∑ u, c u • m' u)
    (hp : p.length = P.length) (hs : s.length = S.length) {z : (lineObj (P ++ (S ++ R))).V}
    (hz : IsLineVec b (p ++ (s ++ r)) (P ++ (S ++ R)) z)
    {K : lineObj (P ++ (T ++ R)) ⟶ 𝟙_ (FDRep k A)} {G : List (Bool × Fin n) → k}
    (hK : ∀ l x, IsLineVec b l (P ++ (T ++ R)) x → K.1 x = G l) :
    (padEnds id P R f ≫ K).1 z = ∑ u, c u * G (p ++ (t u ++ r)) := by
  obtain ⟨p', q, x, y, e, hx, hy, hxy⟩ := hz.exists_append
  obtain ⟨rfl, rfl⟩ := List.append_inj e (hp.trans hx.length_eq)
  obtain ⟨s', r', m, w, e, hm, hw, hmw⟩ := hy.exists_append
  obtain ⟨rfl, rfl⟩ := List.append_inj e (hs.trans hm.length_eq)
  obtain ⟨m', hm', hfm⟩ := hf m hm
  let Λ : (lineObj T).V →ₗ[k] k := K.1 ∘ₗ
    (tensorListAppendIso (endObject id) P (T ++ R)).inv.1 ∘ₗ TensorProduct.mk k _ _ x ∘ₗ
      (tensorListAppendIso (endObject id) T R).inv.1 ∘ₗ (TensorProduct.mk k _ _).flip w
  have h1 : (padEnds id P R f ≫ K).1 z = Λ (f.1 m) := by
    change K.1 ((tensorListAppendIso (endObject id) P (T ++ R)).inv.1
      ((lineObj P ◁ ((tensorListAppendIso (endObject id) S R).hom ≫ f ▷ lineObj R ≫
        (tensorListAppendIso (endObject id) T R).inv)).1
        ((tensorListAppendIso (endObject id) P (S ++ R)).hom.1 z))) = _
    rw [hxy]
    change K.1 ((tensorListAppendIso (endObject id) P (T ++ R)).inv.1
      (x ⊗ₜ[k] (tensorListAppendIso (endObject id) T R).inv.1 ((f ▷ lineObj R).1
        ((tensorListAppendIso (endObject id) S R).hom.1 y)))) = _
    rw [hmw]
    rfl
  rw [h1, hfm, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg _ (hK _ _ (hx.append ((hm' u).append hw)))

variable {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)

/-- A crossing on the vector of its two strands. -/
theorem IsLineVec.eval_crossing (i : ℕ) (o : Bool) (x₀ x₁ : Bool × Fin n) :
    letI := FDRep.braidedCategory hR
    ∀ [Canon.RibbonCategory (FDRep k A)] (m : (lineObj [(V, x₀.1), (V, x₁.1)]).V),
      IsLineVec b [x₀, x₁] [(V, x₀.1), (V, x₁.1)] m →
      ∃ m' : Fin n × Fin n → (lineObj [(V, x₁.1), (V, x₀.1)]).V,
        (∀ q, IsLineVec b [(x₁.1, q.1), (x₀.1, q.2)] [(V, x₁.1), (V, x₀.1)] (m' q)) ∧
        (Generator.eval id boxMap
            (Generator.crossing (Coupon := Box (FDRep k A)) (V, x₀.1) (V, x₁.1) o)).1 m =
          ∑ q, pieceWeight (toMatrixRep b) R κ (eventPiece (.cross i o)).1 [x₀, x₁]
            [(x₁.1, q.1), (x₀.1, q.2)] • m' q := by
  let _ := FDRep.braidedCategory hR
  intro _ m hm
  refine ⟨fun q => stateVec b (x₁.1, q.1) ⊗ₜ[k] (stateVec b (x₀.1, q.2) ⊗ₜ[k] (1 : k)),
    fun q => (IsLineVec.nil.cons (x₀.1, q.2)).cons (x₁.1, q.1), ?_⟩
  obtain _ | ⟨_, _ | ⟨_, _ | _⟩⟩ := hm
  let Λ : (endObject id (V, x₁.1) ⊗ endObject id (V, x₀.1) : FDRep k A).V →ₗ[k]
      (lineObj [(V, x₁.1), (V, x₀.1)]).V :=
    (endObject (id : FDRep k A → FDRep k A) (V, x₁.1) ◁
      (ρ_ (endObject (id : FDRep k A → FDRep k A) (V, x₀.1))).inv).1
  change Λ ((crossingMap id (V, x₀.1) (V, x₁.1) o).1
    (stateVec b x₀ ⊗ₜ[k] ((1 : k) • stateVec b x₁))) = _
  rw [one_smul, crossingMap_stateVec b hR (κ := κ), map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul Λ _ _

variable (hκ : IsPivotalElem k κ) {θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)}
  (hθ : letI := FDRep.braidedCategory hR; TensorCat.IsRibbon θ)
  (ht : ∀ X : FDRep k A, (θ.hom.app X).1 = X.ρ (twistElement k R κ))

include hκ ht in
/-- A maximum on the vector of its two strands. -/
theorem IsLineVec.eval_cap (x₀ : Bool × Fin n) (j : Fin n) :
    letI := FDRep.braidedCategory hR
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ∀ (m : (lineObj [(V, x₀.1), (V, !x₀.1)]).V),
      IsLineVec b [x₀, (!x₀.1, j)] [(V, x₀.1), (V, !x₀.1)] m →
      ∃ m' : Unit → (lineObj ([] : List (TangleEnd (FDRep k A)))).V,
        (∀ u, IsLineVec b [] [] (m' u)) ∧
        (Generator.eval id boxMap (Generator.cap (Coupon := Box (FDRep k A)) (V, x₀.1))).1 m =
          ∑ u, pieceWeight (toMatrixRep b) R κ .max [x₀, (!x₀.1, j)] [] • m' u := by
  let _ := FDRep.braidedCategory hR
  let _ := TensorCat.toOtherRibbonCategory θ hθ
  intro m hm
  obtain _ | ⟨_, _ | ⟨_, _ | _⟩⟩ := hm
  refine ⟨fun _ => (1 : k), fun _ => .nil, ?_⟩
  change (capMap id (V, x₀.1)).1 (stateVec b x₀ ⊗ₜ[k] ((1 : k) • stateVec b (!x₀.1, j))) = _
  rw [one_smul, capMap_stateVec b hR hκ hθ ht x₀ j, Fintype.sum_unique]
  exact (mul_one _).symm

include hκ ht in
/-- A minimum. -/
theorem IsLineVec.eval_cup (d : Bool) :
    letI := FDRep.braidedCategory hR
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ∀ (m : (lineObj ([] : List (TangleEnd (FDRep k A)))).V), IsLineVec b [] [] m →
      ∃ m' : Fin n × Fin n → (lineObj [(V, d), (V, !d)]).V,
        (∀ q, IsLineVec b [(d, q.1), (!d, q.2)] [(V, d), (V, !d)] (m' q)) ∧
        (Generator.eval id boxMap (Generator.cup (Coupon := Box (FDRep k A)) (V, d))).1 m =
          ∑ q, pieceWeight (toMatrixRep b) R κ .min [] [(d, q.1), (!d, q.2)] • m' q := by
  let _ := FDRep.braidedCategory hR
  let _ := TensorCat.toOtherRibbonCategory θ hθ
  rintro _ ⟨⟩
  refine ⟨fun q => stateVec b (d, q.1) ⊗ₜ[k] (stateVec b (!d, q.2) ⊗ₜ[k] (1 : k)),
    fun q => (IsLineVec.nil.cons (!d, q.2)).cons (d, q.1), ?_⟩
  let Λ : (endObject id (V, d) ⊗ endObject id (V, !d) : FDRep k A).V →ₗ[k]
      (lineObj [(V, d), (V, !d)]).V :=
    (endObject (id : FDRep k A → FDRep k A) (V, d) ◁
      (ρ_ (endObject (id : FDRep k A → FDRep k A) (V, !d))).inv).1
  refine (congrArg Λ (cupMap_stateVec b hR hκ hθ ht d)).trans ((map_sum Λ _ _).trans ?_)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ =>
    (map_sum Λ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul Λ _ _)

include hκ ht in
/-- **The value of a word of events on a tensor of basis vectors is its state sum.** The word has no
closed component, and its strands are coloured by one module. -/
theorem IsLineVec.zv_apply :
    letI := FDRep.braidedCategory hR
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ∀ {F : FDRep k A} (j : ∀ X : FDRep k A, (Xᘁ : FDRep k A) ⊗ X ⟶ F)
      (α : 𝟙_ (FDRep k A) ⟶ F) {w : List Ev} {l : List (Bool × Fin n)}
      {L : List (TangleEnd (FDRep k A))} {x : (lineObj L).V}, IsLineVec b l L x →
      Valid w (L.map Prod.snd) → NoClose w →
        (zv j α w L).1 x = eventForm (toMatrixRep b) R κ w l := by
  let _ := FDRep.braidedCategory hR
  let _ := TensorCat.toOtherRibbonCategory θ hθ
  intro F j α w
  induction w with
  | nil =>
    intro l L x h hV _
    obtain rfl := List.map_eq_nil_iff.1 hV
    cases h
    exact congrArg (fun f : 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A) => f.1 (1 : k))
      (single_self ([] : List (TangleEnd (FDRep k A))) (𝟙 (𝟙_ (FDRep k A))))
  | cons e w ih =>
    intro l L x h hV hN
    cases e with
    | cross i o =>
      obtain ⟨hi, hV⟩ := hV
      obtain ⟨p, x₀, x₁, r, rfl, hp⟩ := exists_split_two (L := l)
        (by rwa [List.length_map, h.length_eq] at hi)
      have hL := h.eq_map
      simp only [List.map_append, List.map_cons] at hL
      subst hL
      rw [eventForm_cross o w hp]
      obtain rfl : i = (p.map fun s => (V, s.1)).length := by rw [List.length_map, hp]
      rw [zv_cross_append]
      refine (congrArg (fun f => f.1 x) (pullW_singleton_src ⟨_, .crossing _ _ o, _⟩
        (zv j α w))).trans ?_
      refine IsLineVec.padEnds_apply (IsLineVec.eval_crossing hR _ o x₀ x₁) hp rfl h
        (G := eventForm (toMatrixRep b) R κ w) fun l x hx => ih hx ?_ hN
      rw [List.map_append, List.map_cons, List.map_cons, ← List.length_map (f := Prod.snd),
        swapAt_append] at hV
      simpa [Slice.tgt, Generator.tgt] using hV
    | cap i =>
      obtain ⟨hi, hd, hV⟩ := hV
      obtain ⟨p, x₀, ⟨d, y⟩, r, rfl, hp⟩ := exists_split_two (L := l)
        (by rwa [List.length_map, h.length_eq] at hi)
      have hL := h.eq_map
      simp only [List.map_append, List.map_cons] at hL
      subst hL
      obtain rfl : d = !x₀.1 := by simpa [← hp] using hd
      rw [eventForm_cap w hp]
      obtain rfl : i = (p.map fun s => (V, s.1)).length := by rw [List.length_map, hp]
      rw [zv_cap_append]
      refine (congrArg (fun f => f.1 x) (pullW_singleton_src ⟨_, .cap _, _⟩
        (zv j α w))).trans ?_
      refine (IsLineVec.padEnds_apply (IsLineVec.eval_cap hR hκ hθ ht x₀ y) hp rfl h
        (G := eventForm (toMatrixRep b) R κ w) fun l x hx => ih hx ?_ hN).trans
          (Fintype.sum_unique _)
      rw [List.map_append, List.map_cons, List.map_cons, ← List.length_map (f := Prod.snd),
        erase2_append] at hV
      simpa [Slice.tgt, Generator.tgt] using hV
    | cup i d =>
      obtain ⟨p, r, rfl, hp⟩ : ∃ p r, l = p ++ r ∧ p.length = i :=
        ⟨l.take i, l.drop i, (List.take_append_drop _ _).symm, List.length_take_of_le
          (by simpa [h.length_eq] using hV.1)⟩
      have hL := h.eq_map
      rw [List.map_append] at hL
      subst hL
      have hV' := hV.2.mate
      have hi : i < (insert2 (((p.map fun s => (V, s.1)) ++ r.map fun s => (V, s.1)).map Prod.snd)
        i d !d).length := by
        rw [length_insert2 hV.1]
        exact Nat.lt_add_right 1 (Nat.lt_succ_of_le hV.1)
      have hj : joinColour w ((p.map fun s => (V, s.1)) ++ r.map fun s => (V, s.1)) i = V := by
        have hlt := hV'.lt i hi
        rw [length_insert2 hV.1] at hlt
        have hk := del2_lt hV.1 hlt (hV'.ne hi) hN.1
        rw [List.length_map, ← List.map_append] at hk
        rw [joinColour, endAt, ← List.map_append, List.getD_eq_getElem _ _ hk, List.getElem_map]
      rw [eventForm_cup_of_mate_ne hp (by simpa [Function.comp_def] using hV) hN.1]
      obtain rfl : i = (p.map fun s => (V, s.1)).length := by rw [List.length_map, hp]
      rw [zv_cup_join _ _ _ _ hN.1, hj]
      refine (congrArg (fun f : lineObj ((p.map fun s => (V, s.1)) ++ r.map fun s => (V, s.1)) ⟶
        𝟙_ (FDRep k A) => f.1 x) (pullW_singleton_src ⟨_, .cup (V, d), _⟩ (zv j α w))).trans ?_
      refine IsLineVec.padEnds_apply (IsLineVec.eval_cup hR hκ hθ ht d) hp rfl h
        (G := eventForm (toMatrixRep b) R κ w) fun l x hx => ih hx ?_ hN.2
      have hV := hV.2
      rw [List.map_append, ← List.length_map (f := Prod.snd), insert2_append] at hV
      simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using hV

end Hopf
