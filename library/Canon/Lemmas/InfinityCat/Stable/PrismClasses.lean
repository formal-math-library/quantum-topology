import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.Stable.CofibreArrows
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Classes of edges of a family of cofibre diagrams

The prism `(Δ[2] ⊗ Δ[1]) ⊗ Δ[1]` and its simplicial set of arrows have at most one edge between
two vertices, so in their homotopy categories parallel maps agree.  For a map `H` of the prism
to `C` a map of the homotopy category of `C` between values of `H` at two points is a class of
`H` when it is the image of the map between these points; classes compose and are unique.

## Main definitions and results

* `InfinityCat.prismArrow`: the arrows of the prism.
* `InfinityCat.IsPrismClass`: classes of a map of the prism, with composition and uniqueness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The prism over the rectangle. -/
abbrev rectanglePrism : SSet.{u} := ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]

/-- A simplex of the prism is given by a chain of its points. -/
def prismSimplex {n : ℕ} (v : Fin (n + 1) →o Fin 3 × Fin 2 × Fin 2) :
    rectanglePrism.{u} _⦋n⦌ :=
  ((stdSimplex.objMk ⟨fun a => (v a).1, fun _ _ h => (v.monotone h).1⟩,
    stdSimplex.objMk ⟨fun a => (v a).2.1, fun _ _ h => (v.monotone h).2.1⟩),
    stdSimplex.objMk ⟨fun a => (v a).2.2, fun _ _ h => (v.monotone h).2.2⟩)

/-- A point of the prism. -/
def prismPoint (P : Fin 3 × Fin 2 × Fin 2) : rectanglePrism.{u} _⦋0⦌ :=
  ((stdSimplex.obj₀Equiv.symm P.1, stdSimplex.obj₀Equiv.symm P.2.1),
    stdSimplex.obj₀Equiv.symm P.2.2)

/-- An arrow of the prism, as an object. -/
def prismArrow (v : Fin 2 →o Fin 3 × Fin 2 × Fin 2) :
    ((ihom (Δ[1] : SSet.{u})).obj rectanglePrism.{u}) _⦋0⦌ :=
  homVertexEquiv _ _ (SSet.yonedaEquiv.symm (prismSimplex v))

/-- Maps to a standard simplex agree when they agree on vertices. -/
theorem stdSimplex_hom_ext_vertices {K : SSet.{u}} {n : ℕ} {f g : K ⟶ Δ[n]}
    (h : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  have hv := h (K.map (SimplexCategory.const ⦋0⦌ d.unop l).op x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hv
  exact congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ => stdSimplex.asOrderHom z 0) hv

/-- Maps to the prism agree when they agree on vertices. -/
theorem rectanglePrism_hom_ext {K : SSet.{u}} {f g : K ⟶ rectanglePrism.{u}}
    (h : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  all_goals refine stdSimplex_hom_ext_vertices fun v => ?_
  · exact congrArg (fun z => z.1.1) (h v)
  · exact congrArg (fun z => z.1.2) (h v)
  · exact congrArg (fun z => z.2) (h v)

/-- The prism is an ∞-category. -/
instance quasicategory_rectanglePrism : Quasicategory rectanglePrism.{u} := by
  have h₁ : Quasicategory (Δ[1] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  have h₂ : Quasicategory (Δ[2] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex.{u} 2
  have := quasicategory_tensorObj (Δ[2] : SSet.{u}) Δ[1]
  exact quasicategory_tensorObj _ _

/-- If arrows are determined by their ends, parallel maps of the homotopy category agree. -/
theorem subsingleton_hom_of_arrows {X : SSet.{u}} [Quasicategory X]
    (hX : ∀ f g : (Δ[1] : SSet.{u}) ⟶ X, (∀ i : Fin 2,
      f.app _ (stdSimplex.obj₀Equiv.symm i) = g.app _ (stdSimplex.obj₀Equiv.symm i)) → f = g)
    (a b : hoFunctor.obj X) : Subsingleton (a ⟶ b) := by
  obtain ⟨a, rfl⟩ : ∃ w, a = hoObj w := ⟨a.1.as, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ w, b = hoObj w := ⟨b.1.as, rfl⟩
  refine ⟨fun m m' => ?_⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
  obtain rfl : e = e' := by
    refine Edge.ext (SSet.yonedaEquiv.symm.injective (hX _ _ fun i => ?_))
    fin_cases i
    · exact (yonedaEquiv_symm_app_zero _).trans
        (e.src_eq.trans (e'.src_eq.symm.trans (yonedaEquiv_symm_app_zero _).symm))
    · exact (yonedaEquiv_symm_app_one _).trans
        (e.tgt_eq.trans (e'.tgt_eq.symm.trans (yonedaEquiv_symm_app_one _).symm))
  rfl

/-- Parallel maps between points of the prism agree. -/
theorem subsingleton_hom_rectanglePrism (a b : hoFunctor.obj rectanglePrism.{u}) :
    Subsingleton (a ⟶ b) :=
  subsingleton_hom_of_arrows (fun f g h => rectanglePrism_hom_ext fun v => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    exact h i) a b

/-- Parallel maps between arrows of the prism agree. -/
theorem subsingleton_hom_prismArrows
    (a b : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj rectanglePrism.{u})) :
    Subsingleton (a ⟶ b) :=
  subsingleton_hom_of_arrows (fun f g h => MonoidalClosed.uncurry_injective
    (rectanglePrism_hom_ext fun (⟨p, q⟩ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective q
      have e : ∀ k : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj rectanglePrism.{u},
          (MonoidalClosed.uncurry k).app _ (p, stdSimplex.obj₀Equiv.symm i) =
            (homOfVertex (k.app _ (stdSimplex.obj₀Equiv.symm i))).app _ p := fun k => by
        rw [show homOfVertex (k.app _ (stdSimplex.obj₀Equiv.symm i)) =
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ MonoidalClosed.uncurry k from
            homVertexEquiv_symm_app_eq_lift_comp_uncurry k _]
        exact congrArg ((MonoidalClosed.uncurry k).app _)
          (Prod.ext rfl (const_app_vertex (stdSimplex.obj₀Equiv.symm i) p).symm)
      rw [e, e, h i])) a b

/-- An identification is the conjugate of an identity. -/
theorem eqToHom_eq_conj_id {A : Type*} [Category A] {a b c : A} (h : a = c) (p : a = b)
    (q : b = c) : eqToHom h = eqToHom p ≫ 𝟙 b ≫ eqToHom q := by
  subst p q
  simp

/-- Conjugates by identifications compose. -/
theorem conj_eqToHom_trans {A : Type*} [Category A] {a b c d e k : A} (f : b ⟶ c) (g : c ⟶ d)
    (p : a = b) (q : c = e) (q' : e = c) (r : d = k) :
    (eqToHom p ≫ f ≫ eqToHom q) ≫ eqToHom q' ≫ g ≫ eqToHom r =
      eqToHom p ≫ (f ≫ g) ≫ eqToHom r := by
  subst p q r
  simp

/-- A map between values of `H` at two points is their class if it is the image of a map between
them. -/
def IsPrismClass (H : rectanglePrism.{u} ⟶ C) (x y : rectanglePrism.{u} _⦋0⦌)
    {A B : hoFunctor.obj C} (f : A ⟶ B) : Prop :=
  ∃ (hA : A = hoObj (H.app _ x)) (hB : hoObj (H.app _ y) = B) (m : hoObj x ⟶ hoObj y),
    f = eqToHom hA ≫ (hoFunctor.map H).toFunctor.map m ≫ eqToHom hB

variable {H : rectanglePrism.{u} ⟶ C} {x y z : rectanglePrism.{u} _⦋0⦌}

/-- An equality between values at a point is a class. -/
theorem isPrismClass_eqToHom {A B : hoFunctor.obj C} (h : A = B) (hA : A = hoObj (H.app _ x)) :
    IsPrismClass H x x (eqToHom h) := by
  refine ⟨hA, hA.symm.trans h, 𝟙 _, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact eqToHom_eq_conj_id h hA _

/-- The image of an edge is a class. -/
theorem isPrismClass_of_edge {a b : C _⦋0⦌} (e : Edge a b) (E : Edge x y)
    (h : e.edge = H.app _ E.edge) :
    IsPrismClass H x y (HomotopyCategory.homMk e.toTruncated) := by
  have ha : a = H.app _ x :=
    e.src_eq.symm.trans ((congrArg (C.δ 1) h).trans (E.map H).src_eq)
  have hb : b = H.app _ y :=
    e.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans (E.map H).tgt_eq)
  exact ⟨congrArg hoObj ha, congrArg hoObj hb.symm, HomotopyCategory.homMk E.toTruncated,
    homMk_eq_conj_of_edge_eq e (E.map H) h ha hb⟩

/-- Classes compose. -/
theorem IsPrismClass.comp {A B B' : hoFunctor.obj C} {f : A ⟶ B} {g : B ⟶ B'}
    (hf : IsPrismClass H x y f) (hg : IsPrismClass H y z g) : IsPrismClass H x z (f ≫ g) := by
  obtain ⟨hA, hB, m, rfl⟩ := hf
  obtain ⟨hB', hB'', m', rfl⟩ := hg
  refine ⟨hA, hB'', m ≫ m', ?_⟩
  rw [Functor.map_comp]
  exact conj_eqToHom_trans _ _ hA hB hB' hB''

/-- Parallel classes agree. -/
theorem IsPrismClass.unique {A B : hoFunctor.obj C} {f g : A ⟶ B}
    (hf : IsPrismClass H x y f) (hg : IsPrismClass H x y g) : f = g := by
  obtain ⟨hA, hB, m, rfl⟩ := hf
  obtain ⟨hA', hB', m', rfl⟩ := hg
  rw [@Subsingleton.elim _ (subsingleton_hom_rectanglePrism _ _) m m']

/-- A class at a single point is an equality. -/
theorem IsPrismClass.eq_eqToHom {A B : hoFunctor.obj C} {f : A ⟶ B}
    (hf : IsPrismClass H x x f) : ∃ h : A = B, f = eqToHom h :=
  ⟨hf.1.trans hf.2.1, hf.unique (isPrismClass_eqToHom _ hf.1)⟩

/-- A class at a single point is invertible. -/
theorem IsPrismClass.isIso {A B : hoFunctor.obj C} {f : A ⟶ B}
    (hf : IsPrismClass H x x f) : IsIso f := by
  obtain ⟨h, rfl⟩ := hf.eq_eqToHom
  infer_instance

/-- An inverse of a class at a single point is a class. -/
theorem IsPrismClass.of_comp_eq_id {A B : hoFunctor.obj C} {f : A ⟶ B} {g : B ⟶ A}
    (hf : IsPrismClass H x x f) (h : f ≫ g = 𝟙 A) : IsPrismClass H x x g := by
  obtain ⟨e, rfl⟩ := hf.eq_eqToHom
  have hg : g = eqToHom e.symm := by
    rw [← cancel_epi (eqToHom e), h, eqToHom_trans, eqToHom_refl]
  exact hg ▸ isPrismClass_eqToHom _ (e.symm.trans hf.1)

end InfinityCat
