/-
The Čech nerve on the nonempty intersections.
-/
import Canon.Lemmas.FurtherNotions.CechNonempty.Extension
import Canon.Lemmas.SimplicialPresheaf.CechSimplices
import Canon.Lemmas.SimplicialPresheaf.Discrete

/-!
# The Čech nerve on the nonempty intersections

The Čech nerve of a family `fᵢ : Uᵢ ⟶ V` has a summand for every tuple of indices.  Let `P` be the
class of the empty objects.  The summands of the tuples to which an object outside `P` maps
compatibly, that is, of the tuples with nonempty intersection, form a subpresheaf.  If every empty
object is covered by the empty family, then both nerves have the same ∞-sheaves.

## Main definitions

* `FurtherNotions.CechNonempty.nonemptyNerve P f`: the subpresheaf.
* `FurtherNotions.CechNonempty.HasNonemptyDescent P K X`: `X` is an ∞-sheaf for these nerves.

## Main results

* `FurtherNotions.CechNonempty.isInfinitySheaf_iff`: the ∞-sheaves of both nerves agree.
-/

open CategoryTheory HigherCat Limits Opposite Presheaf Presheaf.cechNerve Simplicial
open SimplicialPresheaf

noncomputable section

universe u

namespace FurtherNotions.CechNonempty

variable {C : Type u} [SmallCategory C] (P : C → Prop) {I : Type u} {U : I → C} {V : C}
  (f : ∀ i, U i ⟶ V)

/-- A simplex of the Čech nerve lies in the summand of a tuple `α` with nonempty intersection: some
object outside `P` maps compatibly to all the `U (α k)`. -/
def IsNonempty {W : Cᵒᵖ} {n : SimplexCategoryᵒᵖ} (x : ((cechNerve f).obj W).obj n) : Prop :=
  ∃ α : Fin (n.unop.len + 1) → I,
    (∀ k, vertex f (W := W.unop) (m := n.unop.len) x k ∈
      Set.range ((Sigma.ι (fun i => yoneda.obj (U i)) (α k)).app W)) ∧
    ∃ X, ¬ P X ∧ ∃ g : ∀ k, X ⟶ U (α k), ∀ k l, g k ≫ f (α k) = g l ≫ f (α l)

variable {P f}

/-- Nonempty intersections stay nonempty under faces and degeneracies. -/
theorem IsNonempty.map {W : Cᵒᵖ} {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n')
    {x : ((cechNerve f).obj W).obj n} (h : IsNonempty P f x) :
    IsNonempty P f (((cechNerve f).obj W).map φ x) := by
  obtain ⟨α, hα, X, hX, g, hg⟩ := h
  refine ⟨α ∘ φ.unop.toOrderHom, fun k => ?_, X, hX, fun k => g _, fun k l => hg _ _⟩
  have := vertex_map f (W := W.unop) (m := n.unop.len) (n := n'.unop.len) φ.unop x k
  exact this ▸ hα _

/-- Nonempty intersections stay nonempty under restrictions. -/
theorem IsNonempty.restrict {W W' : Cᵒᵖ} (v : W ⟶ W') {n : SimplexCategoryᵒᵖ}
    {x : ((cechNerve f).obj W).obj n} (h : IsNonempty P f x) :
    IsNonempty P f (((cechNerve f).map v).app n x) := by
  obtain ⟨α, hα, h⟩ := h
  refine ⟨α, fun k => ?_, h⟩
  obtain ⟨y, hy⟩ := hα k
  refine ⟨(yoneda.obj (U (α k))).map v y, ?_⟩
  rw [NatTrans.naturality_apply, hy]
  exact (NatTrans.naturality_apply
    (WidePullback.π (fun _ : Fin (n.unop.len + 1) => (cechNerveArrow f).hom) k) v x).symm

variable (P f)

/-- The Čech nerve on the nonempty intersections: the simplices of the Čech nerve that lie in the
summand of a tuple with nonempty intersection. -/
def nonemptyNerve : Cᵒᵖ ⥤ SSet.{u} where
  obj W :=
    { obj n := {x : ((cechNerve f).obj W).obj n // IsNonempty P f x}
      map φ := ↾fun x => ⟨((cechNerve f).obj W).map φ x.1, x.2.map φ⟩
      map_id n := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
        (Functor.map_id_apply ((cechNerve f).obj W) n x.1)
      map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
        (Functor.map_comp_apply ((cechNerve f).obj W) φ ψ x.1) }
  map v :=
    { app n := ↾fun x => ⟨((cechNerve f).map v).app n x.1, x.2.restrict v⟩
      naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
        (NatTrans.naturality_apply ((cechNerve f).map v) φ x.1) }
  map_id W := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((cechNerve f).map_id W) n) x.1))
  map_comp v w := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((cechNerve f).map_comp v w) n) x.1))

/-- The inclusion in the whole Čech nerve. -/
def nonemptyInclusion : nonemptyNerve P f ⟶ cechNerve f where
  app W := { app n := ↾Subtype.val }

instance : Mono (nonemptyInclusion P f) := by
  have : ∀ W, Mono ((nonemptyInclusion P f).app W) := fun W => by
    have : ∀ n, Mono (((nonemptyInclusion P f).app W).app n) := fun n =>
      (mono_iff_injective _).2 Subtype.val_injective
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- Over an object that is not empty every simplex lies in a nonempty intersection. -/
theorem isIso_nonemptyInclusion_app {W : C} (hW : ¬ P W) :
    IsIso ((nonemptyInclusion P f).app (op W)) := by
  have : ∀ n, IsIso (((nonemptyInclusion P f).app (op W)).app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun x => ⟨⟨x, by
      obtain ⟨p, rfl⟩ := (simplex_bijective f W n.unop.len).2 x
      exact ⟨fun k => (p.1 k).1, fun k => ⟨(p.1 k).2, (vertex_simplex f p k).symm⟩, W, hW,
        fun k => (p.1 k).2, p.2⟩⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The discrete simplicial presheaf on a representable presheaf, in two notations. -/
def discreteIso (E : C) : SSet.MappingSpace.discreteCoyoneda (op E) ≅
    ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj E)).flip :=
  NatIso.ofComponents fun W => NatIso.ofComponents fun _ => (opEquiv (op E) W).toIso

/-- Restriction along an isomorphism is a weak equivalence of mapping spaces. -/
theorem weakEquivalences_precomp_of_isIso {A B : Cᵒᵖ ⥤ SSet.{u}} (i : A ⟶ B) [IsIso i]
    (Z : Cᵒᵖ ⥤ SSet.{u}) : SSet.weakEquivalences (mappingSpacePrecomp i Z) := by
  have : IsIso (mappingSpacePrecomp i Z) := ⟨mappingSpacePrecomp (inv i) Z, by
    rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, IsIso.inv_hom_id,
      SSet.KanHomotopy.mappingSpacePrecomp_id], by
    rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, IsIso.hom_inv_id,
      SSet.KanHomotopy.mappingSpacePrecomp_id]⟩
  exact SSet.KanHomotopy.weakEquivalences_isIso _

/-- If restriction to a presheaf without simplices is a weak equivalence of the mapping spaces from
`Y_E` to `Z`, then `Z` is contractible at `E`. -/
theorem isWeakEquivalence_of_isEmpty {E : C} {Z A : Cᵒᵖ ⥤ SSet.{u}}
    (hA : ∀ W n, IsEmpty ((A.obj W).obj n))
    (t : A ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj E)).flip)
    (ht : SSet.weakEquivalences (mappingSpacePrecomp t Z)) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Z.obj (op E))) := by
  rw [← weakEquivalences_iff_isWeakEquivalence,
    ← SSet.MappingSpace.weakEquivalences_mappingSpacePrecomp_initial_iff]
  have hi : IsIso (initial.to A) := by
    have : ∀ W, IsIso ((initial.to A).app W) := fun W => by
      have : ∀ n, IsIso (((initial.to A).app W).app n) := fun n => by
        have := hA W n
        exact (isIso_iff_bijective _).2
          ⟨fun a => isEmptyElim (((initial.to A).app W).app n a), fun b => isEmptyElim b⟩
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  rw [initial.hom_ext (initial.to _) (initial.to A ≫ t ≫ (discreteIso E).inv),
    SSet.KanHomotopy.mappingSpacePrecomp_comp, SSet.KanHomotopy.mappingSpacePrecomp_comp]
  exact SSet.KanHomotopy.weakEquivalences_comp (SSet.KanHomotopy.weakEquivalences_comp
    (weakEquivalences_precomp_of_isIso _ Z) ht) (weakEquivalences_precomp_of_isIso _ Z)

/-- The simplicial presheaf `X` is an ∞-sheaf for the Čech nerves on the nonempty intersections:
this is `SimplicialPresheaf.IsInfinitySheaf` with the smaller nerves. -/
def HasNonemptyDescent (K : Precoverage C) (X : Cᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ (R : Cᵒᵖ ⥤ SSet.{u}) (j : X ⟶ R), injectiveWeakEquivalences Cᵒᵖ j →
    injectiveFibrations Cᵒᵖ (terminal.from R) → ∀ (V : C), ∀ S ∈ K.coverings V,
      SSet.weakEquivalences (mappingSpacePrecomp
        (nonemptyInclusion P (fun i : S.uncurry => i.1.2) ≫
          cechNerveAugmentation fun i : S.uncurry => i.1.2) R)

/-- **Agreement.**  If every empty object is covered by the empty family, then the ∞-sheaves for the
Čech nerves are those for the Čech nerves on the nonempty intersections. -/
theorem isInfinitySheaf_iff {P : C → Prop} (hP : ∀ {X Y : C}, (X ⟶ Y) → P Y → P X)
    (K : Precoverage C) (hK : ∀ E, P E → (⊥ : Presieve E) ∈ K.coverings E) (X : Cᵒᵖ ⥤ SSet.{u}) :
    IsInfinitySheaf K X ↔ HasNonemptyDescent P K X := by
  let f₀ := fun (E : C) (i : (⊥ : Presieve E).uncurry) => i.1.2
  have h0 : ∀ E W n, IsEmpty (((cechNerve (f₀ E)).obj W).obj n) := fun E W n => ⟨fun x => by
    obtain ⟨p, -⟩ := (simplex_bijective (f₀ E) W.unop n.unop.len).2 x
    exact (p.1 0).1.2.elim⟩
  refine forall_congr' fun R => forall_congr' fun j => imp_congr_right fun _ =>
    imp_congr_right fun hR => ⟨fun h V S hS => ?_, fun h V S hS => ?_⟩
  · have := isWeakEquivalence_precomp_of_isIso hP (nonemptyInclusion P fun i : S.uncurry => i.1.2)
      (fun W hW => isIso_nonemptyInclusion_app P _ hW) hR fun E hE =>
        isWeakEquivalence_of_isEmpty (h0 E) _ (h E ⊥ (hK E hE))
    rw [SSet.KanHomotopy.mappingSpacePrecomp_comp]
    exact SSet.KanHomotopy.weakEquivalences_comp (h V S hS)
      ((weakEquivalences_iff_isWeakEquivalence _).2 this)
  · have := isWeakEquivalence_precomp_of_isIso hP (nonemptyInclusion P fun i : S.uncurry => i.1.2)
      (fun W hW => isIso_nonemptyInclusion_app P _ hW) hR fun E hE =>
        isWeakEquivalence_of_isEmpty (A := nonemptyNerve P (f₀ E))
          (fun W n => ⟨fun x => (h0 E W n).elim x.1⟩) _ (h E ⊥ (hK E hE))
    have h' := h V S hS
    rw [SSet.KanHomotopy.mappingSpacePrecomp_comp, weakEquivalences_iff_isWeakEquivalence] at h'
    exact (weakEquivalences_iff_isWeakEquivalence _).2 (this.of_comp_right h')

end FurtherNotions.CechNonempty
