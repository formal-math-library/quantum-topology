/-
Locality of the scalar state sum.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Locality of the scalar state sum

The number of indices of a face may be read off from either of its sides, the symbol of a
tetrahedron depends only on the order, the labels and the indices at that tetrahedron, and the
state sum splits over a division of the edges, faces and tetrahedra into an outer and an inner
part. These are the facts behind the invariance under the moves.

## Main results

* `SpineCalculus.SymbolSystem.IsRankFree`: the state sums do not depend on the order of vertices.
* `SpineCalculus.TetComplex.sideMult_eq_faceMult`: both sides of a face have the same indices.
* `SpineCalculus.TetComplex.tetSymbol_congr`: the symbol of a relisted tetrahedron.
* `SpineCalculus.TetComplex.rankedSum_split`: the state sum split into outer and inner part.
-/

open scoped Classical

namespace SpineCalculus

universe w₁ w v

variable {G : Type w₁} [AddCommGroup G] {X : Set G} {k : Type w} [Field k] {Λ : Type v}
  [DecidableEq Λ]

/-- The state sums of a system of symbols do not depend on the order of the vertices, for all
complexes and admissible colourings. -/
def SymbolSystem.IsRankFree (S : SymbolSystem G X k Λ) : Prop :=
  ∀ (K : TetComplex) (Φ : K.Colouring G), Φ.IsAdmissible X →
    ∀ rk rk' : K.Vertex ↪ ℕ, K.rankedSum rk S Φ = K.rankedSum rk' S Φ

/-- A finite type has an order in which given distinct points come increasingly. -/
theorem exists_rank_strictMono {V : Type*} [Fintype V] {n : ℕ} (p : Fin n → V)
    (hp : Function.Injective p) : ∃ rk : V ↪ ℕ, StrictMono (rk ∘ p) := by
  let f : V → ℕ := fun v => if h : v ∈ Set.range p then (h.choose : ℕ) else n + Fintype.equivFin V v
  have hf : ∀ i, f (p i) = i := fun i => by
    have h : p i ∈ Set.range p := ⟨i, rfl⟩
    rw [show f (p i) = (h.choose : ℕ) from dif_pos h, hp h.choose_spec]
  refine ⟨⟨f, fun u v huv => ?_⟩, fun i j hij => by
    show f (p i) < f (p j)
    rw [hf, hf]
    exact hij⟩
  by_cases hu : u ∈ Set.range p <;> by_cases hv : v ∈ Set.range p
  · obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    rw [hf, hf] at huv
    rw [Fin.ext huv]
  · obtain ⟨i, rfl⟩ := hu
    rw [hf, show f v = n + Fintype.equivFin V v from dif_neg hv] at huv
    have := i.isLt
    omega
  · obtain ⟨j, rfl⟩ := hv
    rw [hf, show f u = n + Fintype.equivFin V u from dif_neg hu] at huv
    have := j.isLt
    omega
  · simp only [f, dif_neg hu, dif_neg hv, add_right_inj] at huv
    exact (Fintype.equivFin V).injective (Fin.ext huv)

/-- The four ways of leaving out one of four places. -/
theorem succAbove_fin_four :
    Fin.succAbove (0 : Fin 4) = ![1, 2, 3] ∧ Fin.succAbove (1 : Fin 4) = ![0, 2, 3] ∧
      Fin.succAbove (2 : Fin 4) = ![0, 1, 3] ∧ Fin.succAbove (3 : Fin 4) = ![0, 1, 2] := by
  decide

section Sums

variable {A : Type*} [AddCommMonoid A]

/-- A sum over the choice functions on a disjoint union is a double sum. -/
theorem sum_piFinset_sumEquiv {ι ι₀ ι₁ : Type*} [Fintype ι] [Fintype ι₀] [Fintype ι₁]
    {_ : DecidableEq ι} [DecidableEq ι₀] [DecidableEq ι₁] {β : Type*} (e : ι₀ ⊕ ι₁ ≃ ι)
    (s : ι → Finset β) (F : (ι → β) → A) :
    ∑ c ∈ Fintype.piFinset s, F c =
      ∑ a ∈ Fintype.piFinset fun x => s (e (.inl x)),
        ∑ b ∈ Fintype.piFinset fun x => s (e (.inr x)), F (Sum.elim a b ∘ e.symm) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun c => (fun x => c (e (.inl x)), fun x => c (e (.inr x))))
    (fun p => Sum.elim p.1 p.2 ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp_all
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_product, Fintype.mem_piFinset] at h ⊢
    intro i
    obtain ⟨x | x, rfl⟩ := e.surjective i <;> simp [h]
  · intro c _
    funext i
    obtain ⟨x | x, rfl⟩ := e.surjective i <;> simp
  · rintro ⟨a, b⟩ _
    simp
  · intro c _
    congr 1
    funext i
    obtain ⟨x | x, rfl⟩ := e.surjective i <;> simp

/-- A sum over the choice functions on two points. -/
theorem sum_piFinset_fin_two [DecidableEq (Fin 2)] {β : Type*}
    (s : Fin 2 → Finset β) (F : (Fin 2 → β) → A) :
    ∑ c ∈ Fintype.piFinset s, F c = ∑ x ∈ s 0, ∑ y ∈ s 1, F ![x, y] := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun c => (c 0, c 1)) (fun p => ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp_all
  · rintro ⟨x, y⟩ h
    simpa [Fin.forall_fin_two] using h
  · intro c _
    funext i
    fin_cases i <;> rfl
  · intro p _
    simp
  · intro c _
    congr 1
    funext i
    fin_cases i <;> rfl

/-- A sum over the choice functions on three points. -/
theorem sum_piFinset_fin_three [DecidableEq (Fin 3)] {β : Type*}
    (s : Fin 3 → Finset β) (F : (Fin 3 → β) → A) :
    ∑ c ∈ Fintype.piFinset s, F c =
      ∑ x ∈ s 0, ∑ y ∈ s 1, ∑ z ∈ s 2, F ![x, y, z] := by
  simp only [← Finset.sum_product']
  refine Finset.sum_nbij' (fun c => (c 0, c 1, c 2)) (fun p => ![p.1, p.2.1, p.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp_all
  · rintro ⟨x, y, z⟩ h
    simp only [Finset.mem_product, Fintype.mem_piFinset] at h ⊢
    intro i
    fin_cases i <;> simp [h]
  · intro c _
    funext i
    fin_cases i <;> rfl
  · intro p _
    simp
  · intro c _
    congr 1
    funext i
    fin_cases i <;> rfl

/-- A sum over the choice functions on one point. -/
theorem sum_piFinset_unit [DecidableEq Unit] {β : Type*}
    (s : Unit → Finset β) (F : (Unit → β) → A) :
    ∑ c ∈ Fintype.piFinset s, F c = ∑ x ∈ s (), F fun _ => x := by
  refine Finset.sum_nbij' (fun c => c ()) (fun x _ => x) ?_ ?_ ?_ ?_ ?_ <;> simp +contextual

end Sums

namespace TetComplex

variable {K K' : TetComplex}

/-- The face of a side of a face. -/
theorem faceOf_side (x : K.Face × Bool) : K.faceOf (K.side x).1 (K.side x).2 = x.1 := by
  simp [faceOf]

variable (rk : K.Vertex ↪ ℕ) (rk' : K'.Vertex ↪ ℕ)

/-- The listed vertices of a side avoid the opposite one. -/
theorem sideVertex_ne (t : K.Tet) (a : Fin 4) (q : Fin 3) : K.sideVertex rk t a q ≠ a := by
  intro h
  rw [sideVertex, ← Equiv.eq_symm_apply] at h
  exact Fin.succAbove_ne _ _ h

/-- The ranks along the listing of a side increase strictly. -/
theorem strictMono_sideVertex (t : K.Tet) (a : Fin 4) :
    StrictMono fun q => rk (K.vertex t (K.sideVertex rk t a q)) :=
  (K.strictMono_rankOrder rk t).comp (Fin.strictMono_succAbove _)

/-- Vertices of a side with increasing ranks are the listed ones. -/
theorem sideVertex_eq {t : K.Tet} {a : Fin 4} {v : Fin 3 → Fin 4} (hne : ∀ q, v q ≠ a)
    (hmono : StrictMono fun q => rk (K.vertex t (v q))) : K.sideVertex rk t a = v := by
  have hcard : (Finset.univ.erase a).card = 3 := by simp
  have himg : ∀ w : Fin 3 → Fin 4, (∀ q, w q ≠ a) → Function.Injective w →
      Finset.univ.image w = Finset.univ.erase a := fun w hw hinj =>
    Finset.eq_of_subset_of_card_le
      (fun x hx => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_erase.2 ⟨hw q, Finset.mem_univ _⟩)
      (by rw [Finset.card_image_of_injective _ hinj, hcard]; simp)
  have h1 := K.strictMono_sideVertex rk t a
  have hr : Set.range (fun q => rk (K.vertex t (v q))) =
      Set.range fun q => rk (K.vertex t (K.sideVertex rk t a q)) := by
    have hi := (himg v hne fun x y h => hmono.injective (by simp [h])).trans
      (himg _ (K.sideVertex_ne rk t a) fun x y h => h1.injective (by simp [h])).symm
    have hs : Set.range v = Set.range (K.sideVertex rk t a) := by
      simpa using congrArg ((↑) : Finset (Fin 4) → Set (Fin 4)) hi
    show Set.range ((fun x => rk (K.vertex t x)) ∘ v) =
      Set.range ((fun x => rk (K.vertex t x)) ∘ K.sideVertex rk t a)
    rw [Set.range_comp, Set.range_comp, hs]
  funext q
  exact ((K.vertex_injective t) (rk.injective (congrFun ((hmono.range_inj h1).1 hr) q))).symm

variable (S : SymbolSystem G X k Λ)

/-- The number of indices of a face in a state. -/
noncomputable def faceMult (c : K.Edge → Λ) (f : K.Face) : ℕ :=
  K.sideMult rk S c (K.side (f, false)).1 (K.side (f, false)).2

/-- Both sides of a face have the same number of indices. -/
theorem sideMult_eq_faceMult (c : K.Edge → Λ) (t : K.Tet) (a : Fin 4) :
    K.sideMult rk S c t a = K.faceMult rk S c (K.faceOf t a) := by
  obtain ⟨⟨f, b⟩, hx⟩ := K.side.surjective (t, a)
  obtain rfl : (K.side (f, b)).1 = t := congrArg Prod.fst hx
  obtain rfl : (K.side (f, b)).2 = a := congrArg Prod.snd hx
  rw [faceOf_side]
  cases b
  · rfl
  · set t₀ := (K.side (f, false)).1
    set a₀ := (K.side (f, false)).2
    have hv : K.sideVertex rk (K.side (f, true)).1 (K.side (f, true)).2 =
        fun q => K.perm f (K.sideVertex rk t₀ a₀ q) := by
      refine K.sideVertex_eq rk (fun q => ?_) fun q q' hq => ?_
      · rw [← K.perm_apex]
        exact (K.perm f).injective.ne (K.sideVertex_ne rk _ _ q)
      · simp only [K.vertex_perm f _ (K.sideVertex_ne rk t₀ a₀ _)]
        exact K.strictMono_sideVertex rk t₀ a₀ hq
    have he : ∀ q q', q ≠ q' → K.edge (K.side (f, true)).1 (K.perm f (K.sideVertex rk t₀ a₀ q))
        (K.perm f (K.sideVertex rk t₀ a₀ q')) =
          K.edge t₀ (K.sideVertex rk t₀ a₀ q) (K.sideVertex rk t₀ a₀ q') := fun q q' h =>
      K.edge_perm f _ _ (fun he => h ((K.strictMono_sideVertex rk t₀ a₀).injective (by simp [he])))
        (K.sideVertex_ne rk t₀ a₀ q) (K.sideVertex_ne rk t₀ a₀ q')
    simp only [sideMult, faceMult, hv]
    rw [he 0 2 (by decide), he 0 1 (by decide), he 1 2 (by decide)]

/-- The number of indices of the face opposite to the vertex in a place of the listing by
rank. -/
theorem faceMult_rankFace (c : K.Edge → Λ) (t : K.Tet) (p : Fin 4) :
    K.faceMult rk S c (K.rankFace rk t p) =
      S.mult (c (K.rankEdge rk t (p.succAbove 0) (p.succAbove 2)))
        (c (K.rankEdge rk t (p.succAbove 0) (p.succAbove 1)))
        (c (K.rankEdge rk t (p.succAbove 1) (p.succAbove 2))) := by
  rw [rankFace, ← sideMult_eq_faceMult]
  simp [sideMult, sideVertex, rankEdge]

/-- A tetrahedron relisted by a permutation that keeps the order of ranks has the permuted
listing. -/
theorem rankOrder_relist {t : K.Tet} {t' : K'.Tet} (π : Equiv.Perm (Fin 4))
    (hmono : ∀ a b, rk (K.vertex t a) < rk (K.vertex t b) →
      rk' (K'.vertex t' (π a)) < rk' (K'.vertex t' (π b))) :
    K'.rankOrder rk' t' = π * K.rankOrder rk t :=
  K'.rankOrder_eq rk' fun _ _ h => hmono _ _ (K.strictMono_rankOrder rk t h)

/-- The symbols of two tetrahedra agree when an even relisting keeps the order of the ranks, the
labels and the indices. -/
theorem tetSymbol_congr {t : K.Tet} {t' : K'.Tet} {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = 1)
    (hmono : ∀ a b, rk (K.vertex t a) < rk (K.vertex t b) →
      rk' (K'.vertex t' (π a)) < rk' (K'.vertex t' (π b)))
    {c : K.Edge → Λ} {c' : K'.Edge → Λ} {r : K.Face → ℕ} {r' : K'.Face → ℕ}
    (he : ∀ a b, a ≠ b → c' (K'.edge t' (π a) (π b)) = c (K.edge t a b))
    (hf : ∀ a, r' (K'.faceOf t' (π a)) = r (K.faceOf t a)) :
    K'.tetSymbol rk' S c' r' t' = K.tetSymbol rk S c r t := by
  have h := rankOrder_relist rk rk' π hmono
  simp only [tetSymbol, rankEdge, rankFace, h, map_mul, hπ, one_mul, Equiv.Perm.mul_apply, hf]
  simp [he, (K.rankOrder rk t).injective.ne]

/-- Two sides have the same number of indices when a relisting keeps the order of the ranks and
the labels of the side. -/
theorem sideMult_congr {t : K.Tet} {t' : K'.Tet} {π : Equiv.Perm (Fin 4)}
    (hmono : ∀ a b, rk (K.vertex t a) < rk (K.vertex t b) →
      rk' (K'.vertex t' (π a)) < rk' (K'.vertex t' (π b)))
    {c : K.Edge → Λ} {c' : K'.Edge → Λ} (a : Fin 4)
    (he : ∀ x y, x ≠ a → y ≠ a → x ≠ y → c' (K'.edge t' (π x) (π y)) = c (K.edge t x y)) :
    K'.sideMult rk' S c' t' (π a) = K.sideMult rk S c t a := by
  have hv : K'.sideVertex rk' t' (π a) = fun q => π (K.sideVertex rk t a q) :=
    K'.sideVertex_eq rk' (fun q => π.injective.ne (K.sideVertex_ne rk t a q))
      fun q q' hq => hmono _ _ (K.strictMono_sideVertex rk t a hq)
  have hne : ∀ q q', q ≠ q' → K.sideVertex rk t a q ≠ K.sideVertex rk t a q' := fun q q' h he' =>
    h ((K.strictMono_sideVertex rk t a).injective (by simp [he']))
  simp only [sideMult, hv]
  simp [he, K.sideVertex_ne, hne]

/-- The numbers of indices of two faces agree when a relisting of a side keeps the order of the
ranks and the labels of the side. -/
theorem faceMult_congr {t : K.Tet} {t' : K'.Tet} {π : Equiv.Perm (Fin 4)}
    (hmono : ∀ a b, rk (K.vertex t a) < rk (K.vertex t b) →
      rk' (K'.vertex t' (π a)) < rk' (K'.vertex t' (π b)))
    {c : K.Edge → Λ} {c' : K'.Edge → Λ} (a : Fin 4)
    (he : ∀ x y, x ≠ a → y ≠ a → x ≠ y → c' (K'.edge t' (π x) (π y)) = c (K.edge t x y)) :
    K'.faceMult rk' S c' (K'.faceOf t' (π a)) = K.faceMult rk S c (K.faceOf t a) := by
  rw [← sideMult_eq_faceMult, ← sideMult_eq_faceMult]
  exact sideMult_congr rk rk' S hmono a he

/-- Every face is the face of a side. -/
theorem exists_faceOf_eq (f : K.Face) : ∃ t a, K.faceOf t a = f :=
  ⟨_, _, K.faceOf_side (f, false)⟩

variable (Φ : K.Colouring G)

/-- The labels of the degree of an edge seen from its higher end. -/
noncomputable def edgeLabels (e : K.Edge) : Finset Λ :=
  S.label (Φ.value e (K.topEnd rk e))

/-- The state sum split along a division of the edges, faces and tetrahedra into an outer and an
inner part, when the outer faces and tetrahedra only see the outer part. -/
theorem rankedSum_split {E₀ E₁ F₀ F₁ T₀ T₁ : Type} [Fintype E₀] [Fintype E₁] [Fintype F₀]
    [Fintype F₁] [Fintype T₀] [Fintype T₁] (eE : E₀ ⊕ E₁ ≃ K.Edge) (eF : F₀ ⊕ F₁ ≃ K.Face)
    (eT : T₀ ⊕ T₁ ≃ K.Tet) (M : (E₀ → Λ) → F₀ → ℕ) (W : (E₀ → Λ) → (F₀ → ℕ) → T₀ → k)
    (hM : ∀ co ca y, K.faceMult rk S (Sum.elim co ca ∘ eE.symm) (eF (.inl y)) = M co y)
    (hW : ∀ co ca ro ra x,
      K.tetSymbol rk S (Sum.elim co ca ∘ eE.symm) (Sum.elim ro ra ∘ eF.symm) (eT (.inl x)) =
        W co ro x) :
    K.rankedSum rk S Φ =
      ∑ co ∈ Fintype.piFinset fun x => K.edgeLabels rk S Φ (eE (.inl x)),
        ∑ ro ∈ Fintype.piFinset fun y => Finset.range (M co y),
          ((∏ x, K.labelWeight S (eE (.inl x)) (co x)) * ∏ x, W co ro x) *
            ∑ ca ∈ Fintype.piFinset fun x => K.edgeLabels rk S Φ (eE (.inr x)),
              (∏ x, K.labelWeight S (eE (.inr x)) (ca x)) *
                ∑ ra ∈ Fintype.piFinset fun y =>
                    Finset.range (K.faceMult rk S (Sum.elim co ca ∘ eE.symm) (eF (.inr y))),
                  ∏ x, K.tetSymbol rk S (Sum.elim co ca ∘ eE.symm) (Sum.elim ro ra ∘ eF.symm)
                    (eT (.inr x)) := by
  have hs : K.rankedSum rk S Φ = ∑ c ∈ Fintype.piFinset (K.edgeLabels rk S Φ),
      (∏ e, K.labelWeight S e (c e)) *
        ∑ r ∈ Fintype.piFinset fun f => Finset.range (K.faceMult rk S c f),
          ∏ t, K.tetSymbol rk S c r t := rfl
  rw [hs, sum_piFinset_sumEquiv eE]
  refine Finset.sum_congr rfl fun co _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ca _ => ?_
  rw [sum_piFinset_sumEquiv eF, ← Equiv.prod_comp eE, Fintype.prod_sum_type]
  simp only [hM, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun ro _ => Finset.sum_congr rfl fun ra _ => ?_
  rw [← Equiv.prod_comp eT, Fintype.prod_sum_type]
  simp only [hW]
  ring

end TetComplex

end SpineCalculus
