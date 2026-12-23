import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# Base change of underlying n-fold Segal spaces

The underlying n-fold Segal space asks for degenerate faces where an index other than the last one
is zero.  So if a map of n-uple simplicial spaces is a weak equivalence at these indices, then the
underlying n-fold Segal space of its source consists of the cells that lie over that of its target.

## Main results

* `HigherCat.isHomotopyPullback_underlyingSegalCounit`
* `HigherCat.isHomotopyPullback_truncation_underlyingSegalCounit`: the levels with last index zero.
-/

universe u

open CategoryTheory Simplicial Opposite
open CobordismSingularities.Pullback

namespace HigherCat

open NUpleSimplicialSpace (truncation)

/-- A homotopy fibre product is the base change of another one if the two other sides are weakly
equivalent. -/
theorem isHomotopyPullback_hoPullback_fst {X Y Z X' Y' Z' : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X'] [SSet.KanComplex Y']
    [SSet.KanComplex Z'] {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (α : X ⟶ X')
    {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hβ : IsWeakEquivalence β) (hγ : IsWeakEquivalence γ)
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    IsHomotopyPullback (hoPullback.fst f g) (hoPullback.map α β γ hf hg) α
      (hoPullback.fst f' g') := by
  have sq {A B : SSet.{u}} (h : A ⟶ B) : IsHomotopyPullback (𝟙 A) h h (𝟙 B) :=
    (isHomotopyPullback_id_right_iff _ _ _).2 ⟨Category.id_comp _, isWeakEquivalence_id _⟩
  have sY : IsHomotopyPullback g β γ g' := (isHomotopyPullback_flip_iff _ _ _ _).1
    ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ hγ).2 ⟨hg.symm, hβ⟩)
  have key := (sq α).hoPullback_map sY (sq γ) (f := f) (f₁ := f) (f₂ := f') (f₀ := f') (g := g)
    (g₁ := 𝟙 Z) (g₂ := g') (g₀ := 𝟙 Z') (by simp) hf hf (by simp) (by simp) hg (by simp) (by simp)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_fst_of_isIso f (𝟙 Z)) (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_fst_of_isIso f' (𝟙 Z')) ?_ ?_ ?_ ?_ key.w ?_).1 key <;> simp

variable {n : ℕ}

/-- The step in the first direction commutes with base change along a map that is a weak equivalence
where the first index is zero. -/
theorem isHomotopyPullback_restrictObjectsι {S T : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (σ : S ⟶ T) (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (hT : ∀ a k, SSet.KanComplex ((T.obj a).obj k)) (a : SimplexCategoryᵒᵖ)
    (k : (Fin n → SimplexCategory)ᵒᵖ)
    (h : IsWeakEquivalence ((σ.app (op ⦋0⦌)).app (op (zeroIndex n))))
    (h' : IsWeakEquivalence ((σ.app (op ⦋0⦌)).app k)) :
    IsHomotopyPullback ((((restrictObjectsι n).app S).app a).app k)
      ((((restrictObjects n).map σ).app a).app k) ((σ.app a).app k)
      ((((restrictObjectsι n).app T).app a).app k) := by
  have := hS
  have := hT
  have kv (W : SimplicialObject (NUpleSimplicialSpace.{u} n))
      (hW : ∀ a k, SSet.KanComplex ((W.obj a).obj k)) (l) :=
    have := hW (op ⦋0⦌) l
    kanComplex_vertexPower a ((W.obj (op ⦋0⦌)).obj l)
  have := kv S hS
  have := kv T hT
  obtain ⟨hf, hg, e⟩ := restrictObjects_map_app_app T σ a k
  rw [restrictObjectsι_app_app_app, restrictObjectsι_app_app_app, e]
  exact isHomotopyPullback_hoPullback_fst (X := (S.obj a).obj k) (X' := (T.obj a).obj k)
    (Z := (vertexPower.obj a).obj ((S.obj (op ⦋0⦌)).obj k))
    (Z' := (vertexPower.obj a).obj ((T.obj (op ⦋0⦌)).obj k)) _ (h.vertexPower_map a)
    (h'.vertexPower_map a) hf hg

/-- **Base change of underlying n-fold Segal spaces.**  Let `p` be a map of n-uple simplicial spaces
of Kan complexes that is a weak equivalence where an index other than the last one is zero.  Then
the underlying n-fold Segal space of the source is the base change of that of the target.  It is
enough to consider the levels whose last index is in a class `P` that contains `⦋0⦌`. -/
theorem isHomotopyPullback_underlyingSegalCounit {P : SimplexCategory → Prop} (hP : P ⦋0⦌) :
    ∀ (n : ℕ) {X Y : NUpleSimplicialSpace.{u} n} (p : X ⟶ Y),
      (∀ k, SSet.KanComplex (X.obj k)) → (∀ k, SSet.KanComplex (Y.obj k)) →
      (∀ (K : Fin n → SimplexCategory) (i : Fin n), i.val + 1 < n → K i = ⦋0⦌ →
        (∀ j : Fin n, j.val + 1 = n → P (K j)) → IsWeakEquivalence (p.app (op K))) →
      ∀ K : Fin n → SimplexCategory, (∀ j : Fin n, j.val + 1 = n → P (K j)) →
        IsHomotopyPullback (((underlyingSegalCounit n).app X).app (op K))
          (((underlyingSegal n).map p).app (op K)) (p.app (op K))
          (((underlyingSegalCounit n).app Y).app (op K)) := by
  have sq {A B : SSet.{u}} (h : A ⟶ B) : IsHomotopyPullback (𝟙 A) h h (𝟙 B) :=
    (isHomotopyPullback_id_right_iff _ _ _).2 ⟨Category.id_comp _, isWeakEquivalence_id _⟩
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ => sq _
  | succ m ih =>
    cases m with
    | zero => exact fun _ _ _ _ _ _ => sq _
    | succ n =>
      intro X Y p hX hY h K hK
      let σ := (splitFirst (n + 1)).map p
      let L (κ : Fin (n + 1) → SimplexCategory) := ∀ j : Fin (n + 1), j.val + 1 = n + 1 → P (κ j)
      have hS {W : NUpleSimplicialSpace.{u} (n + 2)} (hW : ∀ k, SSet.KanComplex (W.obj k)) (a k) :
          SSet.KanComplex ((((splitFirst (n + 1)).obj W).obj a).obj k) :=
        hW (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
      have hr (W : NUpleSimplicialSpace.{u} (n + 2)) :
          IsWeakEquivalence (W.map (relabelFirst (n + 1) K).op) :=
        @isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso W (relabelFirst (n + 1) K).op)
      have hσ (a) (κ) (i : Fin (n + 2)) (hi : i.val + 1 < n + 2)
          (h₀ : (consFunctor (n + 1)).obj (a, κ) i = ⦋0⦌) (hκ : L κ) :
          IsWeakEquivalence ((σ.app (op a)).app (op κ)) :=
        h _ i hi h₀ (Fin.cases (by simp) fun j hj => hκ j (by simpa using hj))
      have sqB (a κ) (hκ : L κ) := isHomotopyPullback_restrictObjectsι σ (hS hX) (hS hY) a (op κ)
        (hσ _ _ 0 (by simp) rfl fun _ _ => hP) (hσ _ _ 0 (by simp) rfl hκ)
      have hL : L fun j => K j.succ := fun j hj => hK j.succ (by simpa using hj)
      have sqA := ih (((restrictObjects (n + 1)).map σ).app (op (K 0)))
        (kanComplex_restrictObjects_obj_obj _ (hS hX) _)
        (kanComplex_restrictObjects_obj_obj _ (hS hY) _) (fun κ i hi h₀ hκ =>
          ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
            (hσ _ κ i.succ (by simpa using hi) h₀ hκ)).1
              ((isHomotopyPullback_flip_iff _ _ _ _).1 (sqB (op (K 0)) κ hκ))).2) _ hL
      have sqAB := (isHomotopyPullback_paste_iff (sqB (op (K 0)) _ hL) sqA.w).1 sqA
      have sqC : IsHomotopyPullback (X.map (relabelFirst (n + 1) K).op)
          ((σ.app (op (K 0))).app (op fun j => K j.succ)) (p.app (op K))
          (Y.map (relabelFirst (n + 1) K).op) :=
        (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ (hr Y)).2 ⟨p.naturality _, hr X⟩
      exact underlyingSegalCounit_induction n (P := fun G η => IsHomotopyPullback
        ((η.app X).app (op K)) ((G.map p).app (op K)) (p.app (op K)) ((η.app Y).app (op K)))
        ((isHomotopyPullback_paste_iff sqC sqAB.w).1 sqAB)

/-- **Base change of truncated fold Segal spaces.**  At the levels with last index zero it is enough
that `p` is a weak equivalence where another index is zero as well. -/
theorem isHomotopyPullback_truncation_underlyingSegalCounit {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (p : X ⟶ Y) (hX : ∀ k, SSet.KanComplex (X.obj k)) (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (h : ∀ (K : Fin n → SimplexCategory) (i : Fin n), K i = ⦋0⦌ →
      IsWeakEquivalence (((truncation n 1).map p).app (op K))) (K) :
    IsHomotopyPullback (((truncation n 1).map ((underlyingSegalCounit (n + 1)).app X)).app K)
      (((truncation n 1).map ((underlyingSegal (n + 1)).map p)).app K)
      (((truncation n 1).map p).app K)
      (((truncation n 1).map ((underlyingSegalCounit (n + 1)).app Y)).app K) := by
  refine isHomotopyPullback_underlyingSegalCounit (P := (· = ⦋0⦌)) rfl (n + 1) p hX hY
    (fun K i hi h₀ hK => ?_) ((appendZeroFunctor n 1).obj K.unop) fun j hj => ?_
  · have e : K = (appendZeroFunctor n 1).obj fun j => K j.castSucc := funext (Fin.lastCases
      ((hK _ rfl).trans (appendZeroFunctor_obj_last n _).symm)
      fun j => (appendZeroFunctor_obj_castSucc n (fun j => K j.castSucc) j).symm)
    rw [e]
    exact h _ ⟨i, by omega⟩ h₀
  · obtain rfl : j = Fin.last n := Fin.ext (by simpa using hj)
    exact appendZeroFunctor_obj_last n _

end HigherCat
