/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.EdgeArrows
import Canon.Lemmas.HigherFusion.FusionTwo.SuperDelooping
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Monodromy

/-!
# The fundamental group of the Witt space at super vector spaces

The fundamental group of `Witt(sVect)` at `sVect` is trivial.  An edge of the Witt space is a Witt
equivalence followed by a weak equivalence, so a map from the Witt space to the nerve of a groupoid
is a monodromy of contexts.  For the fundamental groupoid of the realisation, all arrows between
vertices are composites of arrows of edges and of their inverses, and such composites are trivial if
they are loops at super vector spaces.

## Main definitions and results

* `HigherFusion.WittContext.monodromy F`: the monodromy of contexts of a map `F` from the Witt space
  to the nerve of a groupoid.
* `HigherFusion.WittContext.isComposite_toPoint`: every arrow between vertices in the fundamental
  groupoid is a composite of Witt equivalences.
* `HigherFusion.WittContext.subsingleton_fundamentalGroup_witt`: the fundamental group of the Witt
  space at super vector spaces is trivial.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherFusion

namespace HigherFusion.WittContext

variable {k : Type u} [Field k] {n : ℕ}

variable (k n) in
/-- Witt equivalences between `n + 1` braided multifusion categories. -/
abbrev Chain := WittContext.{u, u} k n

variable (k) in
/-- The vertices of the Witt space. -/
abbrev Vertex := (witt k).X _⦋0⦌

/-- The vertex of the Witt space at an object of a string. -/
noncomputable abbrev vertexAt (T : Chain k n) (i : Fin (n + 1)) : Vertex k :=
  ComposableArrows.mk₀ ((reindex fun _ : Fin 1 => i).obj T)

/-- The edge of the Witt space given by a weak equivalence of strings and two objects. -/
noncomputable def edgeAt {T T' : Chain k n} (Φ : T ⟶ T') (f : Fin 2 → Fin (n + 1))
    {i j : Fin (n + 1)} (hi : f 0 = i) (hj : f 1 = j) :
    SSet.Edge (vertexAt T i) (vertexAt T' j) :=
  .mk (ComposableArrows.mk₁ ((reindex f).map Φ))
    (ComposableArrows.ext₀ (congrArg (fun g => (reindex g).obj T) (funext fun x => by
      obtain rfl := Fin.eq_zero x
      exact hi)))
    (ComposableArrows.ext₀ (congrArg (fun g => (reindex g).obj T') (funext fun x => by
      obtain rfl := Fin.eq_zero x
      exact hj)))

/-- The faces of the triangle of two weak equivalences of strings and three objects. -/
theorem exists_triangle_edgeAt {T T' T'' : Chain k n} (Φ : T ⟶ T') (Ψ : T' ⟶ T'')
    {f₀ f₁ f₂ : Fin 2 → Fin (n + 1)} {i j l : Fin (n + 1)} (h₀ : f₀ 0 = j) (h₀' : f₀ 1 = l)
    (h₁ : f₁ 0 = i) (h₁' : f₁ 1 = l) (h₂ : f₂ 0 = i) (h₂' : f₂ 1 = j) :
    Nonempty (SSet.Edge.CompStruct (edgeAt Φ f₂ h₂ h₂') (edgeAt Ψ f₀ h₀ h₀')
      (edgeAt (Φ ≫ Ψ) f₁ h₁ h₁')) := by
  let g : Fin 3 → Fin (n + 1) := ![i, j, l]
  let x : (witt k).X _⦋2⦌ := ComposableArrows.mk₂ ((reindex g).map Φ) ((reindex g).map Ψ)
  have e₂ : g ∘ (SimplexCategory.δ (2 : Fin 3)).toOrderHom = f₂ := by
    funext a
    fin_cases a
    exacts [h₂.symm, h₂'.symm]
  have e₀ : g ∘ (SimplexCategory.δ (0 : Fin 3)).toOrderHom = f₀ := by
    funext a
    fin_cases a
    exacts [h₀.symm, h₀'.symm]
  have e₁ : g ∘ (SimplexCategory.δ (1 : Fin 3)).toOrderHom = f₁ := by
    funext a
    fin_cases a
    exacts [h₁.symm, h₁'.symm]
  refine ⟨.mk x ?_ ?_ ?_⟩
  · subst e₂
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · subst e₀
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · subst e₁
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### Values in a groupoid -/

section Monodromy

open FurtherProofs.MultifusionClassification
open BimoduleContext (nonzeroMap nonzeroPart toWitt)

variable {G : Type (u + 1)} [Groupoid.{u + 1} G] (F : (witt k).X ⟶ nerve G)

/-- The value at an object of a string. -/
noncomputable def objAt (T : Chain k n) (i : Fin (n + 1)) : G :=
  nerveEquiv (F.app _ (vertexAt T i))

/-- The value at a weak equivalence of strings and two objects. -/
noncomputable def arrowAt {T T' : Chain k n} (Φ : T ⟶ T') (i j : Fin (n + 1)) :
    objAt F T i ⟶ objAt F T' j :=
  nerve.homEquiv ((edgeAt Φ ![i, j] rfl rfl).map F)

/-- Values compose. -/
theorem arrowAt_comp {T T' T'' : Chain k n} (Φ : T ⟶ T') (Ψ : T' ⟶ T'')
    (i j l : Fin (n + 1)) : arrowAt F Φ i j ≫ arrowAt F Ψ j l = arrowAt F (Φ ≫ Ψ) i l :=
  nerve.homEquiv_comp ((exists_triangle_edgeAt Φ Ψ (f₀ := ![j, l]) (f₁ := ![i, l]) (f₂ := ![i, j])
    rfl rfl rfl rfl rfl rfl).some.map F)

/-- The value of an identity. -/
theorem arrowAt_id (T : Chain k n) (i : Fin (n + 1)) : arrowAt F (𝟙 T) i i = 𝟙 _ :=
  (cancel_epi (arrowAt F (𝟙 T) i i)).1 ((arrowAt_comp F (𝟙 T) (𝟙 T) i i i).trans
    ((congrArg (fun Φ => arrowAt F Φ i i) (Category.comp_id (𝟙 T))).trans
      (Category.comp_id _).symm))

theorem edgeAt_congr {T T' : Chain k n} (Φ : T ⟶ T') {f f' : Fin 2 → Fin (n + 1)}
    {i j : Fin (n + 1)} (h : f = f') (hi : f 0 = i) (hj : f 1 = j) (hi' : f' 0 = i)
    (hj' : f' 1 = j) : edgeAt Φ f hi hj = edgeAt Φ f' hi' hj' := by
  subst h
  rfl

/-- The values of a restriction. -/
theorem arrowAt_reindex {m : ℕ} {T T' : Chain k n} (Φ : T ⟶ T')
    (f : Fin (m + 1) → Fin (n + 1)) (i j : Fin (m + 1)) :
    arrowAt F ((reindex f).map Φ) i j = arrowAt F Φ (f i) (f j) :=
  congrArg (fun e => nerve.homEquiv (SSet.Edge.map e F))
    (edgeAt_congr Φ (f := f ∘ ![i, j]) (f' := ![f i, f j])
      (funext fun a => by fin_cases a <;> rfl) rfl rfl rfl rfl)

/-- The nonzero objects in a corner are those of the context. -/
noncomputable def nonzeroCorner (T : BimoduleContext k n) (i : Fin (n + 1)) :
    ((corner i).obj T).nonzeroPart ⟶ (reindex fun _ : Fin 1 => i).obj T.nonzeroPart :=
  nonzeroMap (𝟙 _)

/-- The comparison of nonzero objects is natural. -/
theorem nonzeroCorner_naturality {T T' : BimoduleContext k n} (Φ : T ⟶ T') (i : Fin (n + 1)) :
    (toWitt k 0).map ((corner i).map Φ) ≫ nonzeroCorner T' i =
      nonzeroCorner T i ≫ (reindex fun _ : Fin 1 => i).map ((toWitt k n).map Φ) := by
  have h₁ := BimoduleContext.nonzeroMap_comp (f := fun _ : Fin 1 => i) (e := id)
    (𝟙 ((corner i).obj T')) ((corner i).map Φ)
  have h₂ := BimoduleContext.nonzeroMap_comp (f := id) (e := fun _ : Fin 1 => i) Φ
    (𝟙 ((corner i).obj T))
  exact h₁.symm.trans (Eq.trans (congrArg nonzeroMap
    ((Category.comp_id _).trans (Category.id_comp _).symm)) h₂)

/-- The nonzero objects in a corner of a restriction. -/
theorem nonzeroCorner_reindex {m : ℕ} (T : BimoduleContext k n) (f : Fin (m + 1) → Fin (n + 1))
    (i : Fin (m + 1)) : nonzeroCorner T (f i) =
      nonzeroCorner ((BimoduleContext.reindex f).obj T) i ≫
        (reindex fun _ : Fin 1 => i).map (nonzeroMap (𝟙 ((BimoduleContext.reindex f).obj T))) := by
  have h := BimoduleContext.nonzeroMap_comp (f := f) (e := fun _ : Fin 1 => i)
    (𝟙 ((BimoduleContext.reindex f).obj T))
    (𝟙 ((corner i).obj ((BimoduleContext.reindex f).obj T)))
  exact Eq.trans (congrArg nonzeroMap (Category.comp_id _).symm) h

/-- The values at the nonzero objects in a corner and at those of the context. -/
noncomputable def cornerAt (T : BimoduleContext k n) (i : Fin (n + 1)) :
    objAt F ((corner i).obj T).nonzeroPart 0 ⟶ objAt F T.nonzeroPart i :=
  arrowAt F (nonzeroCorner T i) 0 0

/-- The comparison of values is natural. -/
theorem cornerAt_naturality {T T' : BimoduleContext k n} (Φ : T ⟶ T') (i : Fin (n + 1)) :
    arrowAt F ((toWitt k 0).map ((corner i).map Φ)) 0 0 ≫ cornerAt F T' i =
      cornerAt F T i ≫ arrowAt F ((toWitt k n).map Φ) i i := by
  refine (arrowAt_comp F _ (nonzeroCorner T' i) 0 0 0).trans
    ((congrArg (fun Ψ => arrowAt F Ψ 0 0) (nonzeroCorner_naturality Φ i)).trans
      ((arrowAt_comp F (nonzeroCorner T i) _ 0 0 0).symm.trans ?_))
  exact congrArg (cornerAt F T i ≫ ·) (arrowAt_reindex F ((toWitt k n).map Φ) (fun _ => i) 0 0)

/-- The comparison of values in a restriction. -/
theorem cornerAt_reindex {m : ℕ} (T : BimoduleContext k n) (f : Fin (m + 1) → Fin (n + 1))
    (i : Fin (m + 1)) : cornerAt F T (f i) = cornerAt F ((BimoduleContext.reindex f).obj T) i ≫
      arrowAt F (nonzeroMap (𝟙 ((BimoduleContext.reindex f).obj T))) i i := by
  refine (congrArg (fun Ψ => arrowAt F Ψ 0 0) (nonzeroCorner_reindex T f i)).trans
    ((arrowAt_comp F _ _ 0 0 0).symm.trans ?_)
  exact congrArg (cornerAt F ((BimoduleContext.reindex f).obj T) i ≫ ·)
    (arrowAt_reindex F (nonzeroMap (𝟙 ((BimoduleContext.reindex f).obj T))) (fun _ => i) 0 0)

/-- Conjugation of a square in a groupoid. -/
theorem conj_comp_eq {a a' b b' x x' y y' : G} {c : a ⟶ x} {d : b ⟶ y} {c' : a' ⟶ x'} {d' : b' ⟶ y'}
    {e : x ⟶ y} {e' : x' ⟶ y'} {v : a ⟶ a'} {w : b ⟶ b'} {φ : x ⟶ x'} {ψ : y ⟶ y'}
    (h : v ≫ c' = c ≫ φ) (h' : w ≫ d' = d ≫ ψ) (he : e ≫ ψ = φ ≫ e') :
    (c ≫ e ≫ inv d) ≫ w = v ≫ c' ≫ e' ≫ inv d' := by
  have h₁ : inv d ≫ w = ψ ≫ inv d' := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← h', Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [Category.assoc, Category.assoc, h₁, reassoc_of% h, reassoc_of% he]

/-- Conjugation of an arrow in a groupoid, followed by a square. -/
theorem conj_comp_comp_eq {a b b' x y y' z : G} (c : a ⟶ x) (e : x ⟶ y) (t : y' ⟶ z) {d : b ⟶ y}
    {d' : b' ⟶ y'} {w : b ⟶ b'} {ψ : y ⟶ y'} (h : w ≫ d' = d ≫ ψ) :
    ((c ≫ e ≫ inv d) ≫ w) ≫ d' ≫ t = c ≫ e ≫ ψ ≫ t := by
  simp [reassoc_of% h]

/-- The monodromy of a map of the Witt space to the nerve of a groupoid. -/
noncomputable def monodromy : BimoduleContext.Monodromy k G where
  value :=
    { obj A := objAt F A.nonzeroPart 0
      map φ := arrowAt F ((toWitt k 0).map φ) 0 0
      map_id A := (congrArg (fun Φ => arrowAt F Φ 0 0) ((toWitt k 0).map_id A)).trans
        (arrowAt_id F _ 0)
      map_comp φ ψ := (congrArg (fun Φ => arrowAt F Φ 0 0) ((toWitt k 0).map_comp φ ψ)).trans
        (arrowAt_comp F _ _ 0 0 0).symm }
  arrow T i j := cornerAt F T i ≫ arrowAt F (𝟙 T.nonzeroPart) i j ≫ inv (cornerAt F T j)
  arrow_comp T i j l := by
    have h := arrowAt_comp F (𝟙 T.nonzeroPart) (𝟙 T.nonzeroPart) i j l
    rw [Category.comp_id] at h
    simp [← h]
  naturality {n T T'} Φ i j := conj_comp_eq (cornerAt_naturality F Φ i) (cornerAt_naturality F Φ j)
    ((arrowAt_comp F (𝟙 T.nonzeroPart) ((toWitt k n).map Φ) i j j).trans
      ((congrArg (fun Ψ => arrowAt F Ψ i j)
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
          (arrowAt_comp F ((toWitt k n).map Φ) (𝟙 T'.nonzeroPart) i i j).symm))
  arrow_reindex {m n} f T i j := by
    let μ := nonzeroMap (𝟙 ((BimoduleContext.reindex f).obj T))
    have h := conj_comp_eq (v := 𝟙 _) (w := 𝟙 _)
      ((Category.id_comp _).trans (cornerAt_reindex F T f i))
      ((Category.id_comp _).trans (cornerAt_reindex F T f j))
      ((arrowAt_comp F (𝟙 _) μ i j j).trans ((congrArg (fun Ψ => arrowAt F Ψ i j)
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
          (arrowAt_comp F μ (𝟙 _) i i j).symm))
    refine (Category.comp_id _).symm.trans (h.trans ((Category.id_comp _).trans ?_))
    exact congrArg (fun e => cornerAt F T (f i) ≫ e ≫ inv (cornerAt F T (f j)))
      (arrowAt_reindex F (𝟙 T.nonzeroPart) f i j)

/-! ### Contexts without zero objects -/

open BimoduleContext (ofWitt toWittTrans)

/-- A string is equivalent to its nonzero objects. -/
noncomputable def nonzeroHom (T : Chain k n) : ((ofWitt k n).obj T).nonzeroPart ⟶ T :=
  ⟨((toWittTrans k n).app ((ofWitt k n).obj T)).1,
    isEquivalence_endMap ((toWittTrans k n).app ((ofWitt k n).obj T)).2⟩

theorem nonzeroHom_naturality {T T' : Chain k n} (Φ : T ⟶ T') :
    (toWitt k n).map ((ofWitt k n).map Φ) ≫ nonzeroHom T' = nonzeroHom T ≫ Φ :=
  InducedWideCategory.Hom.ext
    (congrArg Subtype.val ((toWittTrans k n).naturality ((ofWitt k n).map Φ)))

theorem nonzeroHom_reindex (T : Chain k n) (i : Fin (n + 1)) :
    nonzeroHom ((reindex fun _ : Fin 1 => i).obj T) =
      nonzeroCorner ((ofWitt k n).obj T) i ≫ (reindex fun _ : Fin 1 => i).map (nonzeroHom T) :=
  InducedWideCategory.Hom.ext ((BimoduleContext.nonzeroMap_inclusion (f := fun _ : Fin 1 => i)
    (Y := (ofWitt k n).obj T) (𝟙 _)).trans (Category.comp_id _)).symm

/-- The value of a string is that of its nonzero objects. -/
noncomputable def valueAt (A : Chain k 0) :
    (monodromy F).value.obj ((ofWitt k 0).obj A) ⟶ objAt F A 0 :=
  arrowAt F (nonzeroHom A) 0 0

/-- The value of a string at one of its objects. -/
theorem valueAt_reindex (T : Chain k n) (i : Fin (n + 1)) :
    valueAt F ((reindex fun _ : Fin 1 => i).obj T) =
      cornerAt F ((ofWitt k n).obj T) i ≫ arrowAt F (nonzeroHom T) i i := by
  refine (congrArg (fun Ψ => arrowAt F Ψ 0 0) (nonzeroHom_reindex T i)).trans
    ((arrowAt_comp F _ _ 0 0 0).symm.trans ?_)
  exact congrArg (cornerAt F ((ofWitt k n).obj T) i ≫ ·)
    (arrowAt_reindex F (nonzeroHom T) (fun _ => i) 0 0)

/-- The value of an edge of the Witt space is the composite of a Witt equivalence with a weak
equivalence. -/
theorem valueAt_arrowAt {T T' : Chain k 1} (Φ : T ⟶ T') :
    valueAt F ((reindex fun _ : Fin 1 => 0).obj T) ≫ arrowAt F Φ 0 1 =
      ((monodromy F).arrow ((ofWitt k 1).obj T) 0 1 ≫
        (monodromy F).value.map ((corner 1).map ((ofWitt k 1).map Φ))) ≫
          valueAt F ((reindex fun _ : Fin 1 => 1).obj T') := by
  have h := conj_comp_comp_eq (cornerAt F ((ofWitt k 1).obj T) 0)
    (arrowAt F (𝟙 ((ofWitt k 1).obj T).nonzeroPart) 0 1) (arrowAt F (nonzeroHom T') 1 1)
    (cornerAt_naturality F ((ofWitt k 1).map Φ) 1)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine (congrArg (· ≫ arrowAt F Φ 0 1) (valueAt_reindex F T 0)).trans
      ((Category.assoc _ _ _).trans (congrArg (cornerAt F ((ofWitt k 1).obj T) 0 ≫ ·) ?_))
    refine (arrowAt_comp F (nonzeroHom T) Φ 0 0 1).trans
      ((congrArg (fun Ψ => arrowAt F Ψ 0 1) ((nonzeroHom_naturality Φ).symm.trans
        (Category.id_comp _).symm)).trans ?_)
    refine (arrowAt_comp F _ _ 0 1 1).symm.trans
      (congrArg (arrowAt F (𝟙 ((ofWitt k 1).obj T).nonzeroPart) 0 1 ≫ ·)
        (arrowAt_comp F _ _ 1 1 1).symm)
  · exact congrArg (((monodromy F).arrow ((ofWitt k 1).obj T) 0 1 ≫
      (monodromy F).value.map ((corner 1).map ((ofWitt k 1).map Φ))) ≫ ·)
        (valueAt_reindex F T' 1).symm

end Monodromy

/-! ### The fundamental group -/

open FurtherProofs.MultifusionClassification
open BimoduleContext (ofWitt)
open CobordismGeneral.Monodromy

/-- Every edge of the Witt space is given by a weak equivalence of Witt equivalences. -/
theorem edge_induction {P : ∀ v w : Vertex k, SSet.Edge v w → Prop}
    (h : ∀ {T T' : Chain k 1} (Φ : T ⟶ T'), P _ _ (edgeAt Φ ![0, 1] rfl rfl))
    {v w : Vertex k} (e : SSet.Edge v w) : P v w e := by
  obtain ⟨T, T', Φ, hΦ⟩ := ComposableArrows.mk₁_surjective e.edge
  have hf : ∀ f : Fin 2 → Fin 2, f = id →
      ComposableArrows.mk₁ ((reindex f).map Φ) = ComposableArrows.mk₁ Φ := by
    rintro _ rfl
    rfl
  have hx : (edgeAt Φ ![0, 1] rfl rfl).edge = e.edge :=
    (hf ![0, 1] (funext fun i => by fin_cases i <;> rfl)).trans hΦ.symm
  have hv : vertexAt T 0 = v :=
    (edgeAt Φ ![0, 1] rfl rfl).src_eq.symm.trans ((congrArg _ hx).trans e.src_eq)
  have hw : vertexAt T' 1 = w :=
    (edgeAt Φ ![0, 1] rfl rfl).tgt_eq.symm.trans ((congrArg _ hx).trans e.tgt_eq)
  subst hv hw
  have he : edgeAt Φ ![0, 1] rfl rfl = e := SSet.Edge.ext hx
  exact he ▸ h Φ

theorem vertexAt_obj (v : Vertex k) : vertexAt (v.obj 0) 0 = v :=
  ComposableArrows.ext₀ (by
    have hf : ∀ f : Fin 1 → Fin 1, f = id → (reindex f).obj (v.obj 0) = v.obj 0 := by
      rintro _ rfl
      rfl
    exact hf _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _))

variable (k) in
/-- The monodromy of contexts in the fundamental groupoid of the Witt space. -/
noncomputable abbrev edgeMonodromy :
    BimoduleContext.Monodromy k (FundamentalGroupoid (SSet.toTop.obj (witt k).X)) :=
  monodromy (edgeNerve (witt k).X)

/-- The value of a vertex is its point. -/
noncomputable def toPoint (v : Vertex k) :
    (edgeMonodromy k).value.obj ((ofWitt k 0).obj (v.obj 0)) ⟶ point v :=
  valueAt _ (v.obj 0) ≫ eqToHom (congrArg point (vertexAt_obj v))

theorem toPoint_vertexAt (T : Chain k n) (i : Fin (n + 1)) :
    toPoint (vertexAt T i) = valueAt _ ((reindex fun _ : Fin 1 => i).obj T) :=
  Category.comp_id _

theorem comp_comp_inv_eq {G : Type v} [Groupoid.{w} G] {a b c d : G} {f : a ⟶ b} {g : b ⟶ c}
    {h : a ⟶ d} {t : d ⟶ c} (e : f ≫ g = h ≫ t) : f ≫ g ≫ inv t = h := by
  rw [← Category.assoc, e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Every arrow between points at vertices is a composite of Witt equivalences. -/
theorem isComposite_toPoint (v w : Vertex k) (g : point v ⟶ point w) :
    (edgeMonodromy k).IsComposite (toPoint v ≫ g ≫ inv (toPoint w)) := by
  refine forall_of_edgeArrow (fun v w g =>
    (edgeMonodromy k).IsComposite (toPoint v ≫ g ≫ inv (toPoint w)))
    (fun {u v w} g h hg hh => ?_) (fun {v w} g hg => ?_) (fun {v w} e => ?_) v w g
  · simpa using hg.comp hh
  · simpa using hg.inv
  · refine edge_induction (P := fun v w e =>
      (edgeMonodromy k).IsComposite (toPoint v ≫ edgeArrow e ≫ inv (toPoint w)))
      (fun {T T'} Φ => ?_) e
    have h : toPoint (vertexAt T 0) ≫ edgeArrow (edgeAt Φ ![0, 1] rfl rfl) =
        ((edgeMonodromy k).arrow ((ofWitt k 1).obj T) 0 1 ≫
          (edgeMonodromy k).value.map ((corner 1).map ((ofWitt k 1).map Φ))) ≫
            toPoint (vertexAt T' 1) := by
      rw [toPoint_vertexAt, toPoint_vertexAt]
      exact valueAt_arrowAt (edgeNerve (witt k).X) Φ
    exact comp_comp_inv_eq h ▸ .comp (.arrow _) (.map _)

/-- **The fundamental group of the Witt space is trivial** at a vertex whose braided category is
that of super vector spaces. -/
theorem subsingleton_fundamentalGroup_witt [IsAlgClosed k] [CharZero k] (x : (witt k).X _⦋0⦌)
    (hx : ((x.obj 0).1.central.fn 0).IsEquivalence) :
    Subsingleton (FundamentalGroup (SSet.toTop.obj (witt k).X) ((witt k).X.toTopVertex x)) := by
  have h (g : point x ⟶ point x) : g = 𝟙 _ := by
    have h := (IsIso.comp_inv_eq (toPoint x)).1
      ((Category.assoc _ _ _).trans ((isComposite_toPoint x x g).eq_id hx))
    exact (cancel_epi (toPoint x)).1
      (h.trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  rw [point_eq] at h
  exact ⟨fun g g' => (h g).trans (h g').symm⟩

/-- **The fundamental group of the Witt space at super vector spaces is trivial.** -/
theorem subsingleton_fundamentalGroup_witt_superContext (k : Type 1) [Field k] [IsAlgClosed k]
    [CharZero k] : Subsingleton (FundamentalGroup (SSet.toTop.obj (witt k).X)
      ((witt k).X.toTopVertex (ComposableArrows.mk₀ (Delooping.superContext k)))) := by
  have h := (endUnit (Delooping.superContext k)).embedding_linear.2.2
  exact subsingleton_fundamentalGroup_witt _
    { faithful := h.2, full := h.1, essSurj := inferInstanceAs (Delooping.superWord k).EssSurj }

end HigherFusion.WittContext
