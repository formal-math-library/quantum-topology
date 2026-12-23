import Canon.Lemmas.HigherCat.LevelNerve
import Canon.Lemmas.HigherCat.LocallyTrivial
import Canon.Lemmas.HigherCat.ObjectSquares
import Canon.Lemmas.HigherCat.StrictSegalSpace

/-!
# The Segal condition for simplicial categories

The nerve of a simplicial category satisfies the Segal condition up to homotopy when every object
over a simplex is isomorphic to a constant one: the arrows with a given source are then a product
over every simplex.

## Main results

* `HigherCat.hasSegalSquares_levelNerve`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open AdditionalLemmas.PBordSegal (isHomotopyPullback_of_isSharp)

namespace HigherCat

/-- An arrow with the source of an invertible one factors through it in exactly one way. -/
theorem existsUnique_comp_eq {C : Type u} [Category.{u} C] {f z : ComposableArrows C 1}
    (hf : IsIso (f.map' 0 1)) (h : f.obj 0 = z.obj 0) :
    ∃! x : ComposableArrows C 2, (nerve C).δ 2 x = f ∧ (nerve C).δ 1 x = z := by
  obtain ⟨X₀, X₁, f, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨Y₀, Y₁, z, rfl⟩ := ComposableArrows.mk₁_surjective z
  obtain rfl : X₀ = Y₀ := h
  have : IsIso f := hf
  refine ⟨.mk₂ f (inv f ≫ z), ⟨nerve.δ₂_mk₂_eq _ _, ?_⟩, fun x hx => ?_⟩
  · rw [nerve.δ₁_mk₂_eq, IsIso.hom_inv_id_assoc]
  · obtain ⟨Z₀, Z₁, Z₂, g, k, rfl⟩ := ComposableArrows.mk₂_surjective x
    rw [nerve.δ₂_mk₂_eq, nerve.δ₁_mk₂_eq] at hx
    obtain rfl : Z₀ = X₀ := Functor.congr_obj hx.1 0
    obtain rfl : Z₁ = X₁ := Functor.congr_obj hx.1 1
    obtain rfl : Z₂ = Y₁ := Functor.congr_obj hx.2 1
    obtain rfl : g = f := eq_of_heq (congr_arg_heq (fun F : ComposableArrows C 1 => F.hom) hx.1)
    obtain rfl : g ≫ k = z :=
      eq_of_heq (congr_arg_heq (fun F : ComposableArrows C 1 => F.hom) hx.2)
    rw [IsIso.inv_hom_id_assoc]

variable {𝒞 : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}

/-- Composition with invertible arrows identifies the arrows out of their targets with those out of
their sources. -/
theorem isPullback_comp_of_isIso {K P : SSet.{u}} {i : K ⟶ (levelNerve 𝒞) _⦋1⦌}
    (hi : ∀ L k, IsIso (ComposableArrows.map' (C := 𝒞.obj L) (n := 1) (i.app L k) 0 1))
    {m : P ⟶ (levelNerve 𝒞) _⦋1 + 1⦌} {r : P ⟶ K} (sq : IsPullback m r
      ((levelNerve 𝒞).map (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).op) i) :
    IsPullback (m ≫ (levelNerve 𝒞).map (SimplexCategory.δ (n := 1) 1).op) r
      ((levelNerve 𝒞).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (i ≫ (levelNerve 𝒞).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
  have e : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    ext i : 3
    fin_cases i <;> rfl
  rw [e] at sq
  refine .of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app (?_ : _ ≫ _ = _ ≫ _) L, fun p p' h => ?_, fun z k h => ?_⟩
  · rw [← reassoc_of% sq.w, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  · have hp := fun p => ConcreteCategory.congr_hom (NatTrans.congr_app sq.w L) p
    exact Types.ext_of_isPullback (sq.app L) ((existsUnique_comp_eq (hi L (r.app L p))
      (z := (nerve (𝒞.obj L)).δ 1 (m.app L p)) (congrArg (Functor.obj · 0) (hp p)).symm).unique
        ⟨hp p, rfl⟩ ⟨(hp p').trans (congrArg (i.app L) h.2.symm), h.1.symm⟩) h.2
  · obtain ⟨x, hx, -⟩ := existsUnique_comp_eq (hi L k) (congrArg (Functor.obj · 0) h).symm
    obtain ⟨p, hp, hp'⟩ := Types.exists_of_isPullback (sq.app L) x k hx.1
    exact ⟨p, (congrArg _ hp).trans hx.2, hp'⟩

/-- The strings of arrows of a simplicial category are determined by their arrows. -/
theorem isPullback_levelNerve (𝒞 : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) (m n : ℕ) :
    IsPullback
      ((levelNerve 𝒞).map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      ((levelNerve 𝒞).map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      ((levelNerve 𝒞).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      ((levelNerve 𝒞).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) :=
  isPullback_of_isStrictSegal (X := levelNerve 𝒞)
    (fun L => inferInstanceAs (SSet.IsStrictSegal (nerve (𝒞.obj L)))) m n

section

variable (h : ∀ (q : ℕ) (x : 𝒞.obj (op ⦋q⦌)), ∃ s : 𝒞.obj (op ⦋0⦌),
  Nonempty (x ≅ (𝒞.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op).toFunctor.obj s))

include h

/-- The source of an arrow, as a map of simplicial sets, is sharp when every object over a simplex
is isomorphic to a constant one. -/
theorem isSharp_levelNerve :
    Published2.SharpMap.IsSharp ((levelNerve 𝒞).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
  refine isSharp_of_isPullback_tensor fun q b => ?_
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  obtain ⟨s, ⟨ι⟩⟩ := h q (ComposableArrows.obj' x 0)
  let source := (levelNerve 𝒞).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let i : Δ[q] ⟶ (levelNerve 𝒞) _⦋1⦌ :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ι.hom : ComposableArrows (𝒞.obj (op ⦋q⦌)) 1)
  let c : Δ[0] ⟶ (levelNerve 𝒞) _⦋0⦌ :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₀ s : ComposableArrows (𝒞.obj (op ⦋0⦌)) 0)
  let t : (Δ[q] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0)
  have hi : i ≫ (levelNerve 𝒞).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op = t ≫ c := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans (congrArg _ ?_)
      (SSet.yonedaEquiv_symm_naturality_left (X := (levelNerve 𝒞) _⦋0⦌) _ _).symm)
    exact ComposableArrows.ext₀ rfl
  have hi₀ : i ≫ source = SSet.yonedaEquiv.symm x := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_)
    exact ComposableArrows.ext₀ rfl
  have sq : IsPullback (fst (pullback source c) Δ[q]) (snd _ _) (pullback.snd source c) t := by
    have T := SSet.stdSimplex.isTerminalObj₀.{u}
    have := IsPullback.of_is_product' (tensorProductIsBinaryProduct (pullback source c) Δ[q]) T
    rwa [T.hom_ext (T.from _) t, T.hom_ext (T.from _) (pullback.snd source c)] at this
  have sq' := sq.paste_horiz (IsPullback.of_hasPullback source c)
  rw [← hi] at sq'
  exact ⟨_, _, hi₀ ▸ isPullback_comp_of_isIso (i := i) (fun L k =>
    (inferInstance : IsIso ((𝒞.map (SSet.stdSimplex.objEquiv k).op).toFunctor.map ι.hom)))
      (sq'.of_right' (isPullback_levelNerve 𝒞 1 1).flip)⟩

/-- **The nerve of a simplicial category satisfies the Segal condition** when every object over a
simplex is isomorphic to a constant one. -/
theorem hasSegalSquares_levelNerve : HasSegalSquares (levelNerve 𝒞) :=
  hasSegalSquares_of_forall_one fun m =>
    isHomotopyPullback_of_isSharp (isSharp_levelNerve h) (isPullback_levelNerve 𝒞 m 1)

end

end HigherCat
