/-
Framings written one after the other frame the product of the maps.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SignAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting

/-!
# Framings of products of several maps

Framings of maps, written one after the other, frame the product of the maps.  The relative sign of
two such framings is the product of the relative signs if the numbers of their unknowns have one
parity.

## Main definitions

* `FarFloer.Taubes.chain b f`: the border `b` followed by the borders `f`.
* `FarFloer.Taubes.onBase`, `onPiece`: borders for the factors of a product.

## Main results

* `FarFloer.Taubes.isFraming_chain`, `relSign_chain`.
-/

open FloerAnalysis.Orientation Set
open FarTopology.InstantonClosed (BorderEquiv isFraming_append_prod relSign_append_prod)
open SingularInstanton (Border relSign relSign_comm)

noncomputable section

namespace FarFloer.Taubes

section Carry

variable {U T U' T' : Type*}

/-- A border carried by maps of the right-hand sides and of the unknowns. -/
private def carry (e : T → T') (r : U' → U) (b : Border U T) : Border U' T' :=
  ⟨b.m, b.n, fun j => e (b.ψ j), fun x => b.Q (r x), b.M⟩

private theorem carry_append (e : T → T') (r : U' → U) (b c : Border U T) :
    carry e r (b.append c) = (carry e r b).append (carry e r c) := by
  have h : (fun j => e (Fin.append b.ψ c.ψ j)) = Fin.append (carry e r b).ψ (carry e r c).ψ :=
    funext (Fin.addCases (by simp [carry, Border.ψ]) (by simp [carry, Border.ψ]))
  exact congrArg (fun ψ => (⟨b.m + c.m, b.n + c.n, ψ, _, _⟩ : Border U' T')) h

end Carry

section Product

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T'] {U0 : Submodule ℝ U}
  {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T} {U0' : Submodule ℝ U'}
  {T0' : Submodule ℝ T'} {Q0' : Set (U' → ℝ)} {D' : U' → T'}

private theorem relSign_stabilise_both (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 univ) (hg : g.IsFraming D U0 T0 univ) (a b : ℕ) :
    relSign D (U0 : Set U) T0 univ (stabilise f a) (stabilise g b) =
      relSign D (U0 : Set U) T0 univ f g := by
  have hf' := isFraming_stabilise (mem_univ _) hf a
  have hg' := isFraming_stabilise (mem_univ _) hg b
  rw [← relSign_trans hD hf' hf hg', relSign_stabilise hD (mem_univ _) hf, one_mul,
    ← relSign_trans hD hf hg hg', relSign_comm hD (f := g), relSign_stabilise hD (mem_univ _) hg,
    mul_one]

/-- Two borders side by side. -/
private def beside (f : Border U T) (f' : Border U' T') : Border (U × U') (T × T') :=
  (carry (fun w => (w, 0)) Prod.fst f).append (carry (fun w => (0, w)) Prod.snd f')

private theorem isFraming_beside {f : Border U T} {f' : Border U' T'} (hf : f.IsFraming D U0 T0 Q0)
    (hf' : f'.IsFraming D' U0' T0' Q0') :
    (beside f f').IsFraming (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U'))
      (T0.prod T0') ((fun q p => q p.1) '' Q0 ∪ (fun q p => q p.2) '' Q0') :=
  isFraming_append_prod (ψ := f.ψ) (Q := f.Q) (A := f.M) (φ := f'.ψ) (R := f'.Q) (B := f'.M) hf hf'

private theorem isFraming_beside_univ {f : Border U T} {f' : Border U' T'}
    (hf : f.IsFraming D U0 T0 univ) (hf' : f'.IsFraming D' U0' T0' univ) :
    (beside f f').IsFraming (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U'))
      (T0.prod T0') univ :=
  ⟨(isFraming_beside hf hf').1, fun _ => trivial, (isFraming_beside hf hf').2.2⟩

private theorem isLinearMap_prod (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) :
    IsLinearMap ℝ fun p : (U0.prod U0' : Submodule ℝ (U × U')) =>
      (D (p : U × U').1, D' (p : U × U').2) :=
  ⟨fun p q => Prod.ext (hD.map_add ⟨_, p.2.1⟩ ⟨_, q.2.1⟩) (hD'.map_add ⟨_, p.2.2⟩ ⟨_, q.2.2⟩),
    fun c p => Prod.ext (hD.map_smul c ⟨_, p.2.1⟩) (hD'.map_smul c ⟨_, p.2.2⟩)⟩

/-- Stabilised framings side by side. -/
private theorem relSign_beside_stabilise (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) {f : Border U T} {f' : Border U' T'}
    (hf : f.IsFraming D U0 T0 univ) (hf' : f'.IsFraming D' U0' T0' univ) (a a' : ℕ) :
    relSign (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U')) (T0.prod T0') univ
      (beside (stabilise f a) (stabilise f' a')) (beside f f') = (-1) ^ (a * (f'.m + f'.n)) := by
  have hl := isLinearMap_prod hD hD'
  have hs := isFraming_stabilise (mem_univ _) hf a
  have hs' := isFraming_stabilise (mem_univ _) hf' a'
  have h1 : beside (stabilise f a) f' = (stabilise (carry (fun w => (w, 0)) Prod.fst f) a).append
      (carry (fun w => (0, w)) Prod.snd f') :=
    congrArg (Border.append · _) (carry_append _ _ _ _)
  have h2 : beside (stabilise f a) (stabilise f' a') =
      (carry (fun w => (w, 0)) Prod.fst (stabilise f a)).append
        ((carry (fun w => (0, w)) Prod.snd f').append ⟨a', a', 0, fun _ => 0, 1⟩) :=
    congrArg (Border.append _) (carry_append _ _ _ _)
  have hff := isFraming_beside_univ hf hf'
  have hsf := isFraming_beside_univ hs hf'
  have hss := isFraming_beside_univ hs hs'
  have h3 := relSign_stabilise_append hl (mem_univ _) hff a
  obtain ⟨h4, h5⟩ := relSign_append_assoc hl (h2 ▸ hss)
  have h6 : relSign (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U')) (T0.prod T0')
      univ (stabilise (beside (stabilise f a) f') a') (beside (stabilise f a) f') = 1 :=
    relSign_stabilise hl (mem_univ _) hsf a'
  rw [← relSign_trans hl hss hsf hff, ← relSign_trans hl hss h4 hsf, h2, relSign_comm hl, h5,
    one_mul]
  refine (congrArg₂ (· * ·) h6 ?_).trans (one_mul _)
  exact (congrArg (relSign _ _ _ _ · _) h1).trans h3

/-- The sign of a product, for framings of one parity. -/
private theorem relSign_beside (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hD' : IsLinearMap ℝ fun u : U0' => D' u) {f g : Border U T} {f' g' : Border U' T'}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0)
    (hf' : f'.IsFraming D' U0' T0' Q0') (hg' : g'.IsFraming D' U0' T0' Q0')
    (hm : Even (f.m + g.m)) :
    relSign (fun p : U × U' => (D p.1, D' p.2)) (U0.prod U0' : Set (U × U')) (T0.prod T0')
      ((fun q p => q p.1) '' Q0 ∪ (fun q p => q p.2) '' Q0') (beside f f') (beside g g') =
      relSign D (U0 : Set U) T0 Q0 f g * relSign D' (U0' : Set U') T0' Q0' f' g' := by
  rw [relSign_eq_univ (isFraming_beside hf hf') (isFraming_beside hg hg'), relSign_eq_univ hf hg,
    relSign_eq_univ hf' hg']
  replace hf : f.IsFraming D U0 T0 univ := ⟨hf.1, fun _ => trivial, hf.2.2⟩
  replace hg : g.IsFraming D U0 T0 univ := ⟨hg.1, fun _ => trivial, hg.2.2⟩
  replace hf' : f'.IsFraming D' U0' T0' univ := ⟨hf'.1, fun _ => trivial, hf'.2.2⟩
  replace hg' : g'.IsFraming D' U0' T0' univ := ⟨hg'.1, fun _ => trivial, hg'.2.2⟩
  have hl := isLinearMap_prod hD hD'
  have hsf := isFraming_stabilise (mem_univ _) hf g.m
  have hsg := isFraming_stabilise (mem_univ _) hg f.m
  have hsf' := isFraming_stabilise (mem_univ _) hf' g'.m
  have hsg' := isFraming_stabilise (mem_univ _) hg' f'.m
  have h1 := relSign_append_prod hD hD' hsf hsg hsf' hsg'
    (by rw [(stabilise_level _ _).1, (stabilise_level _ _).1, add_comm])
    (by rw [(stabilise_level _ _).1, (stabilise_level _ _).1, add_comm])
  have h2 := relSign_beside_stabilise hD hD' hf hf' g.m g'.m
  have h3 := relSign_beside_stabilise hD hD' hg hg' f.m f'.m
  replace h1 := ((relSign_eq_univ (isFraming_beside hsf hsf')
    (isFraming_beside hsg hsg')).symm.trans h1).trans
      (congrArg₂ (· * ·) (relSign_stabilise_both hD hf hg g.m f.m)
        (relSign_stabilise_both hD' hf' hg' g'.m f'.m))
  have hi := hf'.index_eq hD' hg'
  have h5 : Even (g.m * (f'.m + f'.n) + f.m * (g'.m + g'.n)) := by
    have h6 : Even (f'.m + f'.n + (g'.m + g'.n)) := ⟨g'.n + f'.m, by omega⟩
    rw [Nat.even_add] at h6 hm ⊢
    rw [Nat.even_mul, Nat.even_mul, h6, hm]
  have hff := isFraming_beside_univ hf hf'
  have hgg := isFraming_beside_univ hg hg'
  have hss := isFraming_beside_univ hsf hsf'
  rw [← relSign_trans hl hff hss hgg,
    ← relSign_trans hl hss (isFraming_beside_univ hsg hsg') hgg, relSign_comm hl, h2, h3]
  refine (congrArg (fun s : ℤ => _ * (s * _)) h1).trans ?_
  rw [mul_comm (relSign _ _ _ _ _ _ * _), ← mul_assoc, ← pow_add, h5.neg_one_pow, one_mul]

end Product

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {n : ℕ}

/-- Borders written one after the other. -/
def chain (b : Border X Y) (f : Fin n → Border X Y) : Border X Y :=
  (List.finRange n).foldl (fun g k => g.append (f k)) b

omit [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] in
theorem chain_m (b : Border X Y) (f : Fin n → Border X Y) : (chain b f).m = b.m + ∑ k, (f k).m := by
  have h (L : List (Fin n)) : ∀ b : Border X Y, (L.foldl (fun g k => g.append (f k)) b).m =
      b.m + (L.map fun k => (f k).m).sum := by
    induction L with
    | nil => exact fun b => rfl
    | cons k L ih => exact fun b => (ih _).trans (Nat.add_assoc b.m (f k).m _)
  exact (h _ b).trans (by rw [Fin.sum_univ_def])

variable (Y n) in
/-- A border for a map of the first factor. -/
def onBase (b : Border X X) : Border (X × (Fin n → Y)) (X × (Fin n → Y)) :=
  ⟨b.m, b.n, fun j => (b.ψ j, 0), fun x => b.Q x.1, b.M⟩

variable (X) in
/-- A border for a map of the factor `k` of the second one. -/
def onPiece (k : Fin n) (b : Border Y Y) : Border (X × (Fin n → Y)) (X × (Fin n → Y)) :=
  ⟨b.m, b.n, fun j => (0, Pi.single k (b.ψ j)), fun x => b.Q (x.2 k), b.M⟩

variable (Y n) in
/-- The forms that depend on one factor. -/
def pieceForms (Q₀ : Set (X → ℝ)) (Q₁ : Set (Y → ℝ)) : Set (X × (Fin n → Y) → ℝ) :=
  {q | (∃ q₀ ∈ Q₀, q = fun x => q₀ x.1) ∨ ∃ k, ∃ q₁ ∈ Q₁, q = fun x => q₁ (x.2 k)}

variable (n) in
/-- The product of `U` and `n` copies of `V`. -/
def pieceSpace (U : Submodule ℝ X) (V : Submodule ℝ Y) : Submodule ℝ (X × (Fin n → Y)) :=
  U.prod (Submodule.pi univ fun _ => V)

variable (X Y n) in
/-- The last factor apart. -/
private def splitLast : (X × (Fin (n + 1) → Y)) ≃ₗ[ℝ] (X × (Fin n → Y)) × Y where
  toFun x := ((x.1, fun k => x.2 k.castSucc), x.2 (Fin.last n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := (z.1.1, Fin.snoc (α := fun _ => Y) z.1.2 z.2)
  left_inv x := Prod.ext rfl (Fin.snoc_init_self x.2)
  right_inv z := by simp

variable {D : X → X} {D' : Fin n → Y → Y} {U : Submodule ℝ X} {V : Submodule ℝ Y}
  {Q₀ : Set (X → ℝ)} {Q₁ : Set (Y → ℝ)} {b b' : Border X X} {f f' : Fin n → Border Y Y}

/-- A chain without its last border. -/
private theorem chain_succ (b : Border X X) (f : Fin (n + 1) → Border Y Y) :
    chain (onBase Y (n + 1) b) (fun k => onPiece X k (f k)) =
      carry (splitLast X Y n).symm (splitLast X Y n)
        (beside (chain (onBase Y n b) fun k => onPiece X k (f k.castSucc)) (f (Fin.last n))) := by
  let φ (c : Border (X × (Fin n → Y)) (X × (Fin n → Y))) :=
    carry (splitLast X Y n).symm (splitLast X Y n) (carry (fun w => (w, (0 : Y))) Prod.fst c)
  have h0 : φ (onBase Y n b) = onBase Y (n + 1) b :=
    congrArg (fun ψ => (⟨b.m, b.n, ψ, _, _⟩ : Border _ _)) (funext fun j =>
      (splitLast X Y n).symm_apply_eq.2 rfl)
  have h1 (k : Fin n) (c : Border Y Y) : φ (onPiece X k c) = onPiece X k.castSucc c := by
    refine congrArg (fun ψ => (⟨c.m, c.n, ψ, _, _⟩ : Border _ _)) (funext fun j =>
      (splitLast X Y n).symm_apply_eq.2 (Prod.ext (Prod.ext rfl (funext fun l => ?_)) ?_))
    · show Pi.single (M := fun _ => Y) k (c.ψ j) l =
        Pi.single (M := fun _ => Y) k.castSucc (c.ψ j) l.castSucc
      simp [Pi.single_apply]
    · show 0 = Pi.single (M := fun _ => Y) k.castSucc (c.ψ j) (Fin.last n)
      simp [(Fin.castSucc_lt_last k).ne']
  have h2 (c : Border Y Y) : carry (splitLast X Y n).symm (splitLast X Y n)
      (carry (fun w => (0, w)) Prod.snd c) = onPiece X (Fin.last n) c := by
    refine congrArg (fun ψ => (⟨c.m, c.n, ψ, _, _⟩ : Border _ _)) (funext fun j =>
      (splitLast X Y n).symm_apply_eq.2 (Prod.ext (Prod.ext rfl (funext fun l => ?_)) ?_))
    · show 0 = Pi.single (M := fun _ => Y) (Fin.last n) (c.ψ j) l.castSucc
      simp [(Fin.castSucc_lt_last l).ne]
    · exact (Pi.single_eq_same (M := fun _ => Y) (Fin.last n) (c.ψ j)).symm
  have h3 : φ (chain (onBase Y n b) fun k => onPiece X k (f k.castSucc)) =
      (List.finRange n).foldl (fun g k => g.append (onPiece X k.castSucc (f k.castSucc)))
        (onBase Y (n + 1) b) := by
    rw [← h0, chain, List.foldl_hom φ (g₁ := fun g k => g.append (onPiece X k (f k.castSucc)))]
    intro g k
    rw [← h1]
    exact ((congrArg _ (carry_append _ _ _ _)).trans (carry_append _ _ _ _)).symm
  rw [beside, carry_append, h2, chain, List.finRange_succ_last, List.foldl_append, List.foldl_map]
  exact congrArg (fun c => c.append (onPiece X (Fin.last n) (f (Fin.last n)))) h3.symm

variable (n U V Q₀ Q₁) in
/-- The last factor apart: admitted unknowns, right-hand sides and forms correspond. -/
private def pieceEquiv :
    BorderEquiv ((pieceSpace n U V).prod V : Set ((X × (Fin n → Y)) × Y))
      ((pieceSpace n U V).prod V : Set ((X × (Fin n → Y)) × Y))
      ((fun q p => q p.1) '' pieceForms Y n Q₀ Q₁ ∪ (fun q p => q p.2) '' Q₁)
      (pieceSpace (n + 1) U V : Set (X × (Fin (n + 1) → Y)))
      (pieceSpace (n + 1) U V : Set (X × (Fin (n + 1) → Y))) (pieceForms Y (n + 1) Q₀ Q₁) := by
  have h (z : (X × (Fin n → Y)) × Y) : (splitLast X Y n).symm z ∈ pieceSpace (n + 1) U V ↔
      z ∈ (pieceSpace n U V).prod V := by
    obtain ⟨x, rfl⟩ := (splitLast X Y n).surjective z
    rw [LinearEquiv.symm_apply_apply]
    refine ⟨fun h => ⟨⟨h.1, fun k _ => h.2 _ trivial⟩, h.2 _ trivial⟩, fun h => ⟨h.1.1, ?_⟩⟩
    exact fun k _ => Fin.lastCases (motive := fun k => x.2 k ∈ V) h.2 (fun k => h.1.2 k trivial) k
  refine ⟨(splitLast X Y n).symm, (splitLast X Y n).symm, h, h, fun q => ?_⟩
  have h1 {q' : X × (Fin (n + 1) → Y) → ℝ} : (fun u => q (splitLast X Y n u)) = q' ↔
      q = fun z => q' ((splitLast X Y n).symm z) :=
    ⟨fun h => h ▸ funext fun z => congrArg q ((splitLast X Y n).apply_symm_apply z).symm,
      fun h => h ▸ funext fun z => congrArg q' ((splitLast X Y n).symm_apply_apply z)⟩
  constructor
  · rintro (⟨q₀, h0, h⟩ | ⟨k, q₁, h0, h⟩)
    · exact .inl ⟨_, .inl ⟨q₀, h0, rfl⟩, (h1.1 h).symm⟩
    · induction k using Fin.lastCases with
      | last =>
        exact .inr ⟨q₁, h0, (h1.1 h).symm ▸ funext fun z => congrArg q₁
          (Fin.snoc_last (α := fun _ => Y) z.2 z.1.2).symm⟩
      | cast k =>
        exact .inl ⟨_, .inr ⟨k, q₁, h0, rfl⟩, (h1.1 h).symm ▸ funext fun z => congrArg q₁
          (Fin.snoc_castSucc (α := fun _ => Y) z.2 z.1.2 k).symm⟩
  · rintro (⟨_, ⟨q₀, h0, rfl⟩ | ⟨k, q₁, h0, rfl⟩, rfl⟩ | ⟨q₁, h0, rfl⟩)
    · exact .inl ⟨q₀, h0, rfl⟩
    · exact .inr ⟨k.castSucc, q₁, h0, rfl⟩
    · exact .inr ⟨Fin.last n, q₁, h0, rfl⟩

/-- The last factor apart: the products of the maps correspond. -/
private theorem pieceEquiv_apply (D' : Fin (n + 1) → Y → Y) (z : (X × (Fin n → Y)) × Y) :
    (fun x : X × (Fin (n + 1) → Y) => (D x.1, fun k => D' k (x.2 k)))
        ((pieceEquiv n U V Q₀ Q₁).unknown z) =
      (pieceEquiv n U V Q₀ Q₁).rhs ((D z.1.1, fun k => D' k.castSucc (z.1.2 k)),
        D' (Fin.last n) z.2) := by
  obtain ⟨x, rfl⟩ := (splitLast X Y n).surjective z
  refine (splitLast X Y n).injective ?_
  show splitLast X Y n (D ((splitLast X Y n).symm (splitLast X Y n x)).1,
    fun k => D' k (((splitLast X Y n).symm (splitLast X Y n x)).2 k)) =
      splitLast X Y n ((splitLast X Y n).symm _)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rfl

variable (X Y) in
/-- A product without further factors. -/
private def splitNone : X ≃ₗ[ℝ] X × (Fin 0 → Y) where
  toFun x := (x, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' c _ := Prod.ext rfl (smul_zero c).symm
  invFun := Prod.fst
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

variable (Y U V Q₀ Q₁) in
/-- A product without further factors: admitted unknowns, right-hand sides and forms correspond. -/
private def baseEquiv : BorderEquiv (U : Set X) (U : Set X) Q₀
    (pieceSpace 0 U V : Set (X × (Fin 0 → Y))) (pieceSpace 0 U V : Set (X × (Fin 0 → Y)))
    (pieceForms Y 0 Q₀ Q₁) where
  unknown := splitNone X Y
  rhs := splitNone X Y
  mem_unknown u := ⟨fun h => h.1, fun h => ⟨h, fun k => k.elim0⟩⟩
  mem_rhs u := ⟨fun h => h.1, fun h => ⟨h, fun k => k.elim0⟩⟩
  mem_form q := by
    refine ⟨?_, fun h => .inl ⟨q, h, rfl⟩⟩
    rintro (⟨q₀, h0, h⟩ | ⟨k, -⟩)
    · exact (funext fun x => (congrFun h (x, 0) :) : q = q₀) ▸ h0
    · exact k.elim0

/-- **Framings written one after the other** frame the product of the maps. -/
theorem isFraming_chain (hb : b.IsFraming D U U Q₀) (hf : ∀ k, (f k).IsFraming (D' k) V V Q₁) :
    (chain (onBase Y n b) fun k => onPiece X k (f k)).IsFraming
      (fun x => (D x.1, fun k => D' k (x.2 k))) (pieceSpace n U V) (pieceSpace n U V)
      (pieceForms Y n Q₀ Q₁) := by
  induction n with
  | zero =>
    exact ((baseEquiv Y U V Q₀ Q₁).isFraming_push_iff (D := D)
      (D' := fun x => (D x.1, fun k => D' k (x.2 k)))
      (fun x => Prod.ext rfl (Subsingleton.elim _ _)) b).2 hb
  | succ n ih =>
    rw [chain_succ]
    exact ((pieceEquiv n U V Q₀ Q₁).isFraming_push_iff (pieceEquiv_apply D') _).2
      (isFraming_beside (ih fun k => hf k.castSucc) (hf (Fin.last n)))

/-- **The relative sign** of framings written one after the other. -/
theorem relSign_chain (hD : IsLinearMap ℝ fun u : U => D u)
    (hD' : ∀ k, IsLinearMap ℝ fun u : V => D' k u) (hb : b.IsFraming D U U Q₀)
    (hb' : b'.IsFraming D U U Q₀) (hf : ∀ k, (f k).IsFraming (D' k) V V Q₁)
    (hf' : ∀ k, (f' k).IsFraming (D' k) V V Q₁) (hm : Even (b.m + b'.m))
    (hm' : ∀ k, Even ((f k).m + (f' k).m)) :
    relSign (fun x : X × (Fin n → Y) => (D x.1, fun k => D' k (x.2 k)))
        (pieceSpace n U V) (pieceSpace n U V) (pieceForms Y n Q₀ Q₁)
        (chain (onBase Y n b) fun k => onPiece X k (f k))
        (chain (onBase Y n b') fun k => onPiece X k (f' k)) =
      relSign D U U Q₀ b b' * ∏ k, relSign (D' k) V V Q₁ (f k) (f' k) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact (baseEquiv Y U V Q₀ Q₁).relSign_push (D := D)
      (D' := fun x => (D x.1, fun k => D' k (x.2 k)))
      (fun x => Prod.ext rfl (Subsingleton.elim _ _)) (fun _ hw _ hw' => U.sub_mem hw hw')
      U.zero_mem b b'
  | succ n ih =>
    rw [chain_succ, chain_succ, Fin.prod_univ_castSucc, ← mul_assoc,
      ← ih (fun k => hD' k.castSucc) (fun k => hf k.castSucc) (fun k => hf' k.castSucc)
        fun k => hm' k.castSucc]
    refine ((pieceEquiv n U V Q₀ Q₁).relSign_push (pieceEquiv_apply D')
      (fun _ hw _ hw' => Submodule.sub_mem _ hw hw') (Submodule.zero_mem _) _ _).trans ?_
    refine relSign_beside ?_ (hD' _) (isFraming_chain hb fun k => hf k.castSucc)
      (isFraming_chain hb' fun k => hf' k.castSucc) (hf _) (hf' _) ?_
    · exact ⟨fun p q => Prod.ext (hD.map_add ⟨_, p.2.1⟩ ⟨_, q.2.1⟩) (funext fun k =>
          (hD' k.castSucc).map_add ⟨_, p.2.2 k trivial⟩ ⟨_, q.2.2 k trivial⟩),
        fun c p => Prod.ext (hD.map_smul c ⟨_, p.2.1⟩) (funext fun k =>
          (hD' k.castSucc).map_smul c ⟨_, p.2.2 k trivial⟩)⟩
    · have h : Even (∑ k : Fin n, ((f k.castSucc).m + (f' k.castSucc).m)) :=
        Finset.even_sum _ fun k _ => hm' k.castSucc
      rw [chain_m, chain_m]
      rw [Finset.sum_add_distrib] at h
      exact (add_add_add_comm b.m _ b'.m _).symm ▸ hm.add h

end FarFloer.Taubes
