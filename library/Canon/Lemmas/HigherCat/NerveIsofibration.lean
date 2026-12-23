/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean
  Copyright (c) 2023 Johan Commelin. Authors: Johan Commelin, Joël Riou
-/
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.Nerve
import Mathlib.CategoryTheory.Products.Basic

/-!
# Nerves of isofibrations of groupoids

A functor `P : E ⥤ B` between groupoids lifts arrows when every arrow of `B` whose source is the
image of an object `e` is the image of an arrow of `E` with source `e`. Such a functor induces a
Kan fibration between the nerves: a horn of dimension at least two in the nerve of a groupoid
has exactly one filler, so that a filler upstairs lies over any given filler downstairs, and a
horn of dimension one is a lifting problem for one arrow.

The nerve of a product of categories is the product of the nerves, so that two functors out of
a groupoid that lift pairs of arrows induce a Kan fibration into the product of two nerves.

The fibre of such a map over a pair of vertices is a discrete simplicial set when the only
arrows that both functors send to identities are identities: a chain of arrows lying over
constant chains is then constant.

## Main results

* `HigherCat.fibration_of_forall_exists_lift`: Kan fibrations in terms of families of faces.
* `HigherCat.fibration_nerveMap_of_exists_lift`: the nerve of a functor of groupoids that lifts
  arrows is a Kan fibration.
* `HigherCat.nerveProdIso`: the nerve of a product of two categories.
* `HigherCat.fibration_lift_nerveMap_of_exists_lift`: the same for a pair of functors.
* `HigherCat.isPullback_discrete_nerve`: discrete fibres as pullback squares.
-/

universe v u

open CategoryTheory Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalCategory
  CartesianMonoidalCategory Opposite

namespace HigherCat

/-- A map of simplicial sets is a Kan fibration as soon as every compatible family of faces of
a horn, lying over the faces of a simplex of the target, is the family of faces of a simplex
lying over that simplex. -/
theorem fibration_of_forall_exists_lift {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 2)⦄ (f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X)
      (_ : SSet.horn.IsCompatible f) (b : Δ[n + 1] ⟶ Y)
      (_ : ∀ (j : Fin (n + 2)) (hj : j ≠ i), f j hj ≫ p = SSet.stdSimplex.δ j ≫ b),
      ∃ φ : Δ[n + 1] ⟶ X,
        (∀ (j : Fin (n + 2)) (hj : j ≠ i), SSet.stdSimplex.δ j ≫ φ = f j hj) ∧ φ ≫ p = b) :
    Fibration p := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨φ, hφ, hφ'⟩ := h _ (SSet.horn.IsCompatible.of_hom t) b (fun j hj => by
    rw [Category.assoc, sq.w, SSet.horn.ι_ι_assoc])
  exact ⟨⟨{ l := φ
            fac_left := SSet.horn.hom_ext' (by simpa using hφ)
            fac_right := hφ' }⟩⟩

section Groupoid

variable {G : Type u} [Groupoid.{v} G]

/-- A chain of at least two composable arrows in a groupoid is determined by its faces other
than the `i`-th one: every vertex is joined to the vertex `i` inside one of these faces. -/
theorem chain_ext_of_faces {m : ℕ} (i : Fin (m + 3)) {y y' : Fin (m + 3) ⥤ G}
    (h : ∀ j : Fin (m + 3), j ≠ i → cofaceFunctor j ⋙ y = cofaceFunctor j ⋙ y') : y = y' := by
  have hface : ∀ p : Fin (m + 3), ∃ (j : Fin (m + 3)) (_ : j ≠ i) (b p' : Fin (m + 2)),
      j.succAbove b = i ∧ j.succAbove p' = p := by
    intro p
    obtain ⟨j, hji, hjp⟩ : ∃ j : Fin (m + 3), j ≠ i ∧ j ≠ p := by
      by_cases h0 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ i ∧ (⟨0, by omega⟩ : Fin (m + 3)) ≠ p
      · exact ⟨_, h0⟩
      by_cases h1 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ i ∧ (⟨1, by omega⟩ : Fin (m + 3)) ≠ p
      · exact ⟨_, h1⟩
      refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;>
      · simp only [ne_eq, Fin.ext_iff, not_and_or, not_not] at h0 h1 ⊢
        omega
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hji.symm
    obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq hjp.symm
    exact ⟨j, hji, b, p', hb, hp'⟩
  have hB : y'.obj i = y.obj i := by
    obtain ⟨j, hj, b, -, hb, -⟩ := hface i
    have h' := congrArg (fun F => F.obj b) (h j hj)
    simp only [Functor.comp_obj, cofaceFunctor_obj, hb] at h'
    exact h'.symm
  have key : ∀ p, chainPoint y i rfl p = chainPoint y' i hB p := by
    intro p
    obtain ⟨j, hj, b, p', hb, rfl⟩ := hface p
    have h1 : y.obj ((cofaceFunctor j).obj b) = y.obj i := by rw [cofaceFunctor_obj, hb]
    have h2 : y'.obj ((cofaceFunctor j).obj b) = y.obj i := by
      rw [cofaceFunctor_obj, hb]
      exact hB
    calc chainPoint y i rfl (j.succAbove p') = chainPoint y _ h1 ((cofaceFunctor j).obj p') :=
          chainPoint_congr rfl hb.symm _ _ _
      _ = chainPoint (cofaceFunctor j ⋙ y) b h1 p' := (chainPoint_whisker _ _ _ _ _).symm
      _ = chainPoint (cofaceFunctor j ⋙ y') b h2 p' := chainPoint_congr (h j hj) rfl _ _ _
      _ = chainPoint y' _ h2 ((cofaceFunctor j).obj p') := chainPoint_whisker _ _ _ _ _
      _ = chainPoint y' i hB (j.succAbove p') := chainPoint_congr rfl hb _ _ _
  refine CategoryTheory.Functor.hext (fun p => congrArg Sigma.fst (key p)) (fun p q f => ?_)
  exact ((heq_of_eq (chainPoint_inv_comp y i rfl f).symm).trans
    (heq_inv_comp (key p) (key q))).trans (heq_of_eq (chainPoint_inv_comp y' i hB f))

end Groupoid

section Fibration

variable {E : Type u} [Groupoid.{v} E] {B : Type u} [Groupoid.{v} B]

/-- A functor `P` between groupoids such that every arrow of the target whose source is the
image of an object `e` is the image of an arrow with source `e`, up to an equality of the
targets, induces a Kan fibration between the nerves. -/
theorem fibration_nerveMap_of_exists_lift (P : E ⥤ B)
    (hP : ∀ (e : E) (b : B) (β : P.obj e ⟶ b), ∃ (e' : E) (ε : e ⟶ e') (h : P.obj e' = b),
      P.map ε = β ≫ eqToHom h.symm) :
    Fibration (nerveMap P) := by
  refine fibration_of_forall_exists_lift _ (fun n i f hf b hb => ?_)
  cases n with
  | zero =>
    have hi : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hi with rfl | rfl
    · -- the horn is the source of the edge
      let e : ComposableArrows E 0 := SSet.yonedaEquiv (f 1 (by decide))
      let bb : ComposableArrows B 1 := SSet.yonedaEquiv b
      have h0 : e ⋙ P = cofaceFunctor 1 ⋙ bb := by
        have h1 := congrArg SSet.yonedaEquiv (hb 1 (by decide))
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h1
        exact h1
      have hobj : P.obj (e.obj 0) = bb.obj 0 := congrArg (fun F => F.obj 0) h0
      obtain ⟨e', ε, h, hε⟩ := hP (e.obj 0) (bb.obj 1) (eqToHom hobj ≫ bb.map' 0 1)
      let φ : (nerve E) _⦋0 + 1⦌ := ComposableArrows.mk₁ ε
      refine ⟨SSet.yonedaEquiv.symm φ, fun j hj => ?_, ?_⟩
      · obtain rfl : j = 1 := by
          have h1 := j.isLt
          have h2 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          exact Fin.ext (by simp; omega)
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        refine ComposableArrows.ext₁ (F := ComposableArrows.mk₁ ε ⋙ P) (G := bb) hobj h ?_
        change P.map ε = eqToHom hobj ≫ bb.map' 0 1 ≫ eqToHom h.symm
        rw [hε, Category.assoc]
    · -- the horn is the target of the edge
      let e : ComposableArrows E 0 := SSet.yonedaEquiv (f 0 (by decide))
      let bb : ComposableArrows B 1 := SSet.yonedaEquiv b
      have h0 : e ⋙ P = cofaceFunctor 0 ⋙ bb := by
        have h1 := congrArg SSet.yonedaEquiv (hb 0 (by decide))
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h1
        exact h1
      have hobj : P.obj (e.obj 0) = bb.obj 1 := congrArg (fun F => F.obj 0) h0
      obtain ⟨e', ε, h, hε⟩ := hP (e.obj 0) (bb.obj 0) (eqToHom hobj ≫ inv (bb.map' 0 1))
      let φ : (nerve E) _⦋0 + 1⦌ := ComposableArrows.mk₁ (inv ε)
      refine ⟨SSet.yonedaEquiv.symm φ, fun j hj => ?_, ?_⟩
      · obtain rfl : j = 0 := by
          have h1 := j.isLt
          have h2 : j.val ≠ 1 := fun h => hj (Fin.ext h)
          exact Fin.ext (by simp; omega)
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        refine ComposableArrows.ext₁ (F := ComposableArrows.mk₁ (inv ε) ⋙ P) (G := bb) h hobj ?_
        change P.map (inv ε) = eqToHom h ≫ bb.map' 0 1 ≫ eqToHom hobj.symm
        rw [Functor.map_inv]
        refine IsIso.inv_eq_of_hom_inv_id ?_
        rw [hε]
        simp
  | succ m =>
    obtain ⟨y, hy⟩ := exists_horn_filler (i := i) (fun j hj => SSet.yonedaEquiv (f j hj))
      (fun j k hj hk hjk => by
        have h := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
        exact h)
    let y' : (nerve E) _⦋m + 1 + 1⦌ := y
    refine ⟨SSet.yonedaEquiv.symm y', fun j hj => ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
      have e : SSet.yonedaEquiv (SSet.yonedaEquiv.symm y') = y' :=
        Equiv.apply_symm_apply _ _
      exact (congrArg ((nerve E).δ j) e).trans (hy j hj)
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine chain_ext_of_faces i (fun j hj => ?_)
      have h1 := congrArg SSet.yonedaEquiv (hb j hj)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h1
      have h2 : cofaceFunctor j ⋙ y ⋙ P = SSet.yonedaEquiv (f j hj) ⋙ P := by
        rw [← hy j hj]
        rfl
      exact h2.trans h1

end Fibration

/-! ### Products -/

section Prod

variable (A B : Type u) [Category.{v} A] [Category.{v} B]

/-- The nerve of a product of two categories is the product of their nerves: a chain of
composable arrows of the product is a pair of chains. -/
def nerveProdIso : nerve (A × B) ≅ nerve A ⊗ nerve B where
  hom := lift (nerveMap (CategoryTheory.Prod.fst A B)) (nerveMap (CategoryTheory.Prod.snd A B))
  inv :=
    { app := fun n => ↾fun p => (Functor.prod' p.1 p.2 : Fin (n.unop.len + 1) ⥤ A × B)
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end Prod

section FibrationPair

variable {E B₁ B₂ : Type u} [Groupoid.{v} E] [Groupoid.{v} B₁] [Groupoid.{v} B₂]

/-- Two functors `P₁` and `P₂` out of a groupoid `E` into groupoids, such that every pair of
arrows of the targets whose sources are the images of one object `e` is the image of an arrow
with source `e`, up to equalities of the targets, induce a Kan fibration from the nerve of `E`
to the product of the nerves of the targets. -/
theorem fibration_lift_nerveMap_of_exists_lift (P₁ : E ⥤ B₁) (P₂ : E ⥤ B₂)
    (hP : ∀ (e : E) (b₁ : B₁) (b₂ : B₂) (β₁ : P₁.obj e ⟶ b₁) (β₂ : P₂.obj e ⟶ b₂),
      ∃ (e' : E) (ε : e ⟶ e') (h₁ : P₁.obj e' = b₁) (h₂ : P₂.obj e' = b₂),
        P₁.map ε = β₁ ≫ eqToHom h₁.symm ∧ P₂.map ε = β₂ ≫ eqToHom h₂.symm) :
    Fibration (lift (nerveMap P₁) (nerveMap P₂)) := by
  have : Fibration (nerveMap (P₁.prod' P₂)) :=
    fibration_nerveMap_of_exists_lift _ (fun e b β => by
      obtain ⟨e', ε, h₁, h₂, hε₁, hε₂⟩ := hP e b.1 b.2 β.1 β.2
      refine ⟨e', ε, Prod.ext h₁ h₂, Prod.hom_ext ?_ ?_⟩
      · rw [prod_comp_fst, CategoryTheory.eqToHom_fst]
        exact hε₁
      · rw [prod_comp_snd, CategoryTheory.eqToHom_snd]
        exact hε₂)
  have sq : IsPullback (𝟙 (nerve E)) (lift (nerveMap P₁) (nerveMap P₂))
      (nerveMap (P₁.prod' P₂)) (nerveProdIso B₁ B₂).inv :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  exact fibration_of_isPullback sq

end FibrationPair

/-! ### Discrete fibres -/

section Fibre

variable {E : Type u} [Category.{v} E]

/-- A chain of arrows all of whose arrows out of the first object are identities is constant:
its restrictions along any two functors between finite ordinals are equal. -/
theorem comp_eq_comp_of_forall_eqToHom {m n : ℕ} (G : Fin (n + 1) ⥤ E)
    (hG : ∀ i : Fin (n + 1), ∃ h : G.obj 0 = G.obj i,
      G.map (homOfLE (Fin.zero_le i)) = eqToHom h)
    (θ θ' : Fin (m + 1) ⥤ Fin (n + 1)) : θ ⋙ G = θ' ⋙ G := by
  have key : ∀ {a b : Fin (n + 1)} (g : a ⟶ b),
      ∃ h : G.obj a = G.obj b, G.map g = eqToHom h := by
    intro a b g
    obtain ⟨ha, ea⟩ := hG a
    obtain ⟨hb, eb⟩ := hG b
    refine ⟨ha.symm.trans hb, ?_⟩
    have h1 : G.map (homOfLE (Fin.zero_le a)) ≫ G.map g = G.map (homOfLE (Fin.zero_le b)) := by
      rw [← G.map_comp]
      exact congrArg G.map (Subsingleton.elim _ _)
    rw [ea, eb] at h1
    rw [← eqToHom_trans ha.symm hb, ← h1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hobj : ∀ i, G.obj (θ.obj i) = G.obj (θ'.obj i) := fun i =>
    (hG (θ.obj i)).choose.symm.trans (hG (θ'.obj i)).choose
  refine CategoryTheory.Functor.ext hobj (fun i j f => ?_)
  obtain ⟨h, e⟩ := key (θ.map f)
  obtain ⟨h', e'⟩ := key (θ'.map f)
  simp only [Functor.comp_map, e, e', eqToHom_trans]

/-- If the composite of a functor `G` with `P` factors through the ordinal with one element,
then `P` sends every arrow in the image of `G` to an identity. -/
theorem exists_map_eq_eqToHom_of_comp_eq {J : Type*} [Category J] {B : Type u} [Category.{v} B]
    (G : J ⥤ E) (P : E ⥤ B) (c : J ⥤ Fin 1) (b : Fin 1 ⥤ B) (h : G ⋙ P = c ⋙ b) {x y : J}
    (f : x ⟶ y) : ∃ h' : P.obj (G.obj x) = P.obj (G.obj y), P.map (G.map f) = eqToHom h' := by
  have hxy : c.obj x = c.obj y := Subsingleton.elim _ _
  refine ⟨(Functor.congr_obj h x).trans
    ((congrArg b.obj hxy).trans (Functor.congr_obj h y).symm), ?_⟩
  have h1 := Functor.congr_hom h f
  rw [Functor.comp_map, Functor.comp_map, Subsingleton.elim (c.map f) (eqToHom hxy), eqToHom_map,
    eqToHom_trans, eqToHom_trans] at h1
  exact h1

variable {B₁ B₂ : Type u} [Category.{v} B₁] [Category.{v} B₂]

/-- The fibre of the map from the nerve of `E` to the product of the nerves of `B₁` and `B₂`
induced by functors `P₁` and `P₂`, over a pair of vertices, is a discrete simplicial set when
the only arrows of `E` that both functors send to identities are identities. Then a map `k`
from a discrete simplicial set to the nerve of `E` that is a bijection from its vertices onto
the vertices over the given pair is the pullback of the inclusion of that pair. -/
theorem isPullback_discrete_nerve {S : Type (max u v)} (k : discrete.obj S ⟶ nerve E)
    (q : discrete.obj S ⟶ Δ[0]) (P₁ : E ⥤ B₁) (P₂ : E ⥤ B₂) (v₁ : (nerve B₁) _⦋0⦌)
    (v₂ : (nerve B₂) _⦋0⦌)
    (hP : ∀ (e e' : E) (ε : e ⟶ e') (h₁ : P₁.obj e = P₁.obj e') (h₂ : P₂.obj e = P₂.obj e'),
      P₁.map ε = eqToHom h₁ → P₂.map ε = eqToHom h₂ → ∃ h : e = e', ε = eqToHom h)
    (hinj : Function.Injective (k.app (op ⦋0⦌)))
    (hmem : ∀ s : S, (nerveMap P₁).app _ (k.app (op ⦋0⦌) s) = v₁ ∧
      (nerveMap P₂).app _ (k.app (op ⦋0⦌) s) = v₂)
    (hsurj : ∀ w : (nerve E) _⦋0⦌, (nerveMap P₁).app _ w = v₁ → (nerveMap P₂).app _ w = v₂ →
      ∃ s : S, k.app (op ⦋0⦌) s = w) :
    IsPullback k q (lift (nerveMap P₁) (nerveMap P₂)) (lift (SSet.const v₁) (SSet.const v₂)) := by
  have hid : ∀ {B : Type u} [Category.{v} B] (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)
      (b : (nerve B) _⦋0⦌), (nerve B).map θ.op b = b := by
    intro B _ θ b
    rw [Subsingleton.elim θ (𝟙 _)]
    simp
  have w : k ≫ lift (nerveMap P₁) (nerveMap P₂) = q ≫ lift (SSet.const v₁) (SSet.const v₂) := by
    refine discrete_source_hom_ext (fun s => Prod.ext ?_ ?_)
    · exact (hmem s).1.trans (hid _ v₁).symm
    · exact (hmem s).2.trans (hid _ v₂).symm
  refine IsPullback.of_forall_isPullback_app (fun n => ?_)
  induction n using Opposite.rec with | _ n
  rw [Limits.Types.isPullback_iff]
  refine ⟨congrArg (fun φ => φ.app (op n)) w, ?_, ?_⟩
  · rintro s s' ⟨h, -⟩
    apply hinj
    have h₁ := NatTrans.naturality_apply k (SimplexCategory.const ⦋0⦌ n 0).op s
    have h₂ := NatTrans.naturality_apply k (SimplexCategory.const ⦋0⦌ n 0).op s'
    exact h₁.trans ((congrArg _ h).trans h₂.symm)
  · intro G x₃ hG
    have hG₁ : (nerveMap P₁).app (op n) G = (nerve B₁).map (n.const ⦋0⦌ 0).op v₁ :=
      congrArg Prod.fst hG
    have hG₂ : (nerveMap P₂).app (op n) G = (nerve B₂).map (n.const ⦋0⦌ 0).op v₂ :=
      congrArg Prod.snd hG
    let G' : Fin (n.len + 1) ⥤ E := G
    have hc : ∀ i : Fin (n.len + 1), ∃ h : G'.obj 0 = G'.obj i,
        G'.map (homOfLE (Fin.zero_le i)) = eqToHom h := by
      intro i
      obtain ⟨h₁, e₁⟩ := exists_map_eq_eqToHom_of_comp_eq G' P₁ _ v₁ hG₁
        (homOfLE (Fin.zero_le i))
      obtain ⟨h₂, e₂⟩ := exists_map_eq_eqToHom_of_comp_eq G' P₂ _ v₂ hG₂
        (homOfLE (Fin.zero_le i))
      exact hP _ _ _ h₁ h₂ e₁ e₂
    have hv : ∀ {B : Type u} [Category.{v} B] (P : E ⥤ B) (b : (nerve B) _⦋0⦌),
        (nerveMap P).app (op n) G = (nerve B).map (n.const ⦋0⦌ 0).op b →
        (nerveMap P).app (op ⦋0⦌) ((nerve E).map (SimplexCategory.const ⦋0⦌ n 0).op G) = b := by
      intro B _ P b hb
      have h₁ := congrArg ((nerve B).map (SimplexCategory.const ⦋0⦌ n 0).op) hb
      rw [← Functor.map_comp_apply, ← op_comp, hid] at h₁
      exact h₁
    obtain ⟨s, hs⟩ := hsurj ((nerve E).map (SimplexCategory.const ⦋0⦌ n 0).op G) (hv P₁ v₁ hG₁)
      (hv P₂ v₂ hG₂)
    refine ⟨s, ?_, SSet.yonedaEquiv.symm.injective SSet.stdSimplex.ext₀⟩
    have h₁ := NatTrans.naturality_apply k (n.const ⦋0⦌ 0).op s
    refine h₁.trans ?_
    rw [hs]
    exact comp_eq_comp_of_forall_eqToHom G' hc
      ((SimplexCategory.toCat.map (n.const ⦋0⦌ 0)).toFunctor ⋙
        (SimplexCategory.toCat.map (SimplexCategory.const ⦋0⦌ n 0)).toFunctor) (𝟭 _)

end Fibre

end HigherCat

