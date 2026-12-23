import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.PathArrows
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherFusion.Ribbon.Examples.LoopTruncation

/-!
# The twist of the empty labelling

Paths of objects that come from a weakly contractible space depend only on their ends in the
homotopy category.  The turned value of a point pulled back from a cell without gaps comes from
such a space, so the full turn is trivial at it.

## Main results

* `HigherFusion.haveSameHom_of_toUnit`: paths from a contractible space.
* `HigherFusion.RotatedPictureExtension.endHom_emptyValue`: the full turn at a value without strands.
* `HigherFusion.RotatedPictureExtension.FullTurnTwistComparisons.app_unit`: the twist at the unit.
-/

open CategoryTheory HigherBord Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Paths

variable {X : NUpleSimplicialSpace.{0} (0 + 1)} {Z : SSet.{0}}

/-- The space of objects, in the space of objects of the underlying simplicial space. -/
abbrev objectsMap (X : NUpleSimplicialSpace.{0} (0 + 1)) :
    X.obj (op (zeroIndex (0 + 1))) ⟶ X.zeroSlice _⦋0⦌ :=
  X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op

/-- The vertex of an interval's image. -/
def simplexPathEnd (p : Δ[1] ⟶ Z) (i : Fin 2) : Z _⦋0⦌ :=
  SSet.yonedaEquiv (intervalVertex i ≫ p)

/-- An end of a path as a constant map. -/
theorem intervalVertex_comp (p : Δ[1] ⟶ Z) (i : Fin 2) :
    intervalVertex i ≫ p = SSet.const (simplexPathEnd p i) := by
  rw [simplexPathEnd, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The morphism of a path in a space over the objects. -/
def pushedHom (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (p : Δ[1] ⟶ Z) :
    hoCat.mk (X := X) (f.app (op ⦋0⦌) (simplexPathEnd p 0)) ⟶ hoCat.mk (f.app (op ⦋0⦌) (simplexPathEnd p 1)) :=
  hoCat.homOfPath (X := X) (p ≫ f ≫ objectsMap X)
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp]; rfl)
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp]; rfl)

/-- A morphism of a path read at other names of its ends. -/
theorem homOfPath_eq_pushedHom (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (p : Δ[1] ⟶ Z)
    {x y : X.Obj} (hx : f.app (op ⦋0⦌) (simplexPathEnd p 0) = x)
    (hy : f.app (op ⦋0⦌) (simplexPathEnd p 1) = y) {q : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (hq : q = p ≫ f ≫ objectsMap X) (h₀ h₁) :
    hoCat.homOfPath (x := x) (y := y) q h₀ h₁ =
      eqToHom (congrArg hoCat.mk hx.symm) ≫ pushedHom f p ≫ eqToHom (congrArg hoCat.mk hy) := by
  subst hx hy hq
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The sides of a triangle compose. -/
theorem pushedHom_triangle (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (τ : Δ[2] ⟶ Z)
    {p q r : Δ[1] ⟶ Z} (hp : SSet.stdSimplex.δ 2 ≫ τ = p) (hq : SSet.stdSimplex.δ 0 ≫ τ = q)
    (hr : SSet.stdSimplex.δ 1 ≫ τ = r) (a : simplexPathEnd p 1 = simplexPathEnd q 0)
    (b : simplexPathEnd p 0 = simplexPathEnd r 0) (c : simplexPathEnd q 1 = simplexPathEnd r 1) :
    pushedHom f r = eqToHom (by rw [b]) ≫ pushedHom f p ≫ eqToHom (by rw [a]) ≫
      pushedHom f q ≫ eqToHom (by rw [c]) := by
  have h := BraidedDualizability.FFT.homOfPath_comp (X := X) (τ ≫ f ≫ objectsMap X)
    (p ≫ f ≫ objectsMap X) (q ≫ f ≫ objectsMap X) (r ≫ f ≫ objectsMap X)
    (x := f.app (op ⦋0⦌) (simplexPathEnd p 0)) (y := f.app (op ⦋0⦌) (simplexPathEnd p 1))
    (z := f.app (op ⦋0⦌) (simplexPathEnd q 1))
    (by rw [← hp]; rfl) (by rw [← hq]; rfl) (by rw [← hr]; rfl)
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp]; rfl)
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp]; rfl)
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp, a]; rfl)
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp]; rfl)
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp, b]; rfl)
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp, c]; rfl)
  rw [homOfPath_eq_pushedHom f p rfl rfl rfl, homOfPath_eq_pushedHom f q (congrArg _ a.symm) rfl rfl,
    homOfPath_eq_pushedHom f r (congrArg _ b.symm) (congrArg _ c.symm) rfl] at h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [← cancel_epi (eqToHom (by rw [b]) : hoCat.mk (X := X) (f.app (op ⦋0⦌) (simplexPathEnd p 0)) ⟶
      hoCat.mk (f.app (op ⦋0⦌) (simplexPathEnd r 0))),
    ← cancel_mono (eqToHom (by rw [c]) : hoCat.mk (X := X) (f.app (op ⦋0⦌) (simplexPathEnd r 1)) ⟶
      hoCat.mk (f.app (op ⦋0⦌) (simplexPathEnd q 1)))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  exact h.symm

/-- The morphism of a path is an isomorphism. -/
instance isIso_pushedHom (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (p : Δ[1] ⟶ Z) :
    IsIso (pushedHom f p) :=
  LoopExample.isIso_homOfPath_path (X := X) (x := f.app (op ⦋0⦌) (simplexPathEnd p 0))
    (y := f.app (op ⦋0⦌) (simplexPathEnd p 1)) _ _ _

/-- Two paths with the same ends that give the same morphism. -/
def HaveSameHom (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (p q : Δ[1] ⟶ Z) : Prop :=
  ∃ (h₀ : simplexPathEnd p 0 = simplexPathEnd q 0) (h₁ : simplexPathEnd p 1 = simplexPathEnd q 1),
    pushedHom f p ≫ eqToHom (by rw [h₁]) = eqToHom (by rw [h₀]) ≫ pushedHom f q

/-- The image of a vertex of a path. -/
theorem pathEnd_comp {W : SSet.{0}} (p : Δ[1] ⟶ W) (g : W ⟶ Z) (i : Fin 2) :
    simplexPathEnd (p ≫ g) i = g.app (op ⦋0⦌) (simplexPathEnd p i) := by
  rw [simplexPathEnd, ← Category.assoc, SSet.yonedaEquiv_comp, simplexPathEnd]

/-- Vertices of the sides of a triangle. -/
theorem pathEnd_δ (τ : Δ[2] ⟶ Z) (j : Fin 3) (i : Fin 2) :
    simplexPathEnd (SSet.stdSimplex.δ j ≫ τ) i =
      τ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (j.succAbove i)) := by
  rw [pathEnd_comp]
  refine congrArg (τ.app (op ⦋0⦌)) ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  funext a
  rfl

/-- **The square of a homotopy**: the images of a path under two homotopic maps differ by the
paths of its ends. -/
theorem pushedHom_homotopy {W : SSet.{0}} (f : Z ⟶ X.obj (op (zeroIndex (0 + 1))))
    {g g' : W ⟶ Z} (H : SSet.Homotopy g g') (p q : Δ[1] ⟶ W)
    (h₀ : simplexPathEnd p 0 = simplexPathEnd q 0) (h₁ : simplexPathEnd p 1 = simplexPathEnd q 1) :
    HaveSameHom f (p ≫ g) (q ≫ g) ↔ HaveSameHom f (p ≫ g') (q ≫ g') := by
  let L : W _⦋0⦌ → (Δ[1] ⟶ Z) := fun x => lift (SSet.const x) (𝟙 _) ≫ H.h
  let T₁ : (Δ[2] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (SSet.stdSimplex.σ 1) (SSet.stdSimplex.σ 0)
  let T₂ : (Δ[2] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (SSet.stdSimplex.σ 0) (SSet.stdSimplex.σ 1)
  have key : ∀ r : Δ[1] ⟶ W,
      ∃ (a₀ : simplexPathEnd (r ≫ g) 0 = simplexPathEnd (L (simplexPathEnd r 0)) 0)
        (a₁ : simplexPathEnd (r ≫ g) 1 = simplexPathEnd (L (simplexPathEnd r 1)) 0)
        (b₀ : simplexPathEnd (L (simplexPathEnd r 0)) 1 = simplexPathEnd (r ≫ g') 0)
        (b₁ : simplexPathEnd (L (simplexPathEnd r 1)) 1 = simplexPathEnd (r ≫ g') 1),
        pushedHom f (r ≫ g) ≫ eqToHom (by rw [a₁]) ≫ pushedHom f (L (simplexPathEnd r 1)) =
          eqToHom (by rw [a₀]) ≫ pushedHom f (L (simplexPathEnd r 0)) ≫ eqToHom (by rw [b₀]) ≫
            pushedHom f (r ≫ g') ≫ eqToHom (by rw [b₁]) := by
    intro r
    let K : Δ[1] ⊗ Δ[1] ⟶ Z := r ▷ _ ≫ H.h
    have hid : ∀ (j : Fin 3) (i : Fin 2), SimplexCategory.δ j ≫ SimplexCategory.σ i = 𝟙 ⦋1⦌ →
        SSet.stdSimplex.δ j ≫ (SSet.stdSimplex.σ i : (Δ[2] : SSet.{0}) ⟶ Δ[1]) = 𝟙 _ :=
      fun j i h => (SSet.stdSimplex.map_comp _ _).symm.trans
        ((congrArg SSet.stdSimplex.map h).trans (SSet.stdSimplex.map_id _))
    have hconst : ∀ (j : Fin 3) (i : Fin 2) (v : Fin 2),
        SimplexCategory.δ j ≫ SimplexCategory.σ i = SimplexCategory.const ⦋1⦌ ⦋1⦌ v →
        SSet.stdSimplex.δ j ≫ (SSet.stdSimplex.σ i : (Δ[2] : SSet.{0}) ⟶ Δ[1]) =
          SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) := fun j i v h =>
      (SSet.stdSimplex.map_comp _ _).symm.trans (congrArg SSet.stdSimplex.map h)
    have hr : ∀ v : Fin 2, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) :
        (Δ[1] : SSet.{0}) ⟶ Δ[1]) ≫ r = SSet.const (simplexPathEnd r v) := fun v => by
      rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})),
        Category.assoc]
      exact (congrArg (_ ≫ ·) (intervalVertex_comp r v)).trans (SSet.comp_const _ _)
    have e₁ : SSet.stdSimplex.δ 2 ≫ T₁ ≫ K = r ≫ g := by
      refine Eq.trans ?_ (congrArg (r ≫ ·) H.h₀)
      simp only [T₁, K, comp_lift_assoc, lift_whiskerRight_assoc]
      rw [reassoc_of% (hid 2 1 (by decide)), hconst 2 0 0 (by decide)]
      simp [SSet.ι₀, comp_lift_assoc]
    have e₂ : SSet.stdSimplex.δ 0 ≫ T₁ ≫ K = L (simplexPathEnd r 1) := by
      simp only [T₁, K, L, comp_lift_assoc, lift_whiskerRight_assoc]
      rw [reassoc_of% (hconst 0 1 1 (by decide)), hid 0 0 (by decide), hr]
    have e₃ : SSet.stdSimplex.δ 2 ≫ T₂ ≫ K = L (simplexPathEnd r 0) := by
      simp only [T₂, K, L, comp_lift_assoc, lift_whiskerRight_assoc]
      rw [reassoc_of% (hconst 2 0 0 (by decide)), hid 2 1 (by decide), hr]
    have e₄ : SSet.stdSimplex.δ 0 ≫ T₂ ≫ K = r ≫ g' := by
      refine Eq.trans ?_ (congrArg (r ≫ ·) H.h₁)
      simp only [T₂, K, comp_lift_assoc, lift_whiskerRight_assoc]
      rw [reassoc_of% (hid 0 0 (by decide)), hconst 0 1 1 (by decide)]
      simp [SSet.ι₁, comp_lift_assoc]
    have e₅ : SSet.stdSimplex.δ 1 ≫ T₂ ≫ K = SSet.stdSimplex.δ 1 ≫ T₁ ≫ K := by
      simp only [T₁, T₂, K, comp_lift_assoc]
      rw [hid 1 0 (by decide), hid 1 1 (by decide)]
    obtain ⟨a₁, p₀, p₁⟩ : simplexPathEnd (r ≫ g) 1 = simplexPathEnd (L (simplexPathEnd r 1)) 0 ∧
        simplexPathEnd (r ≫ g) 0 = simplexPathEnd (SSet.stdSimplex.δ 1 ≫ T₁ ≫ K) 0 ∧
        simplexPathEnd (L (simplexPathEnd r 1)) 1 = simplexPathEnd (SSet.stdSimplex.δ 1 ≫ T₁ ≫ K) 1 := by
      rw [← e₁, ← e₂]
      exact ⟨(pathEnd_δ _ _ _).trans (pathEnd_δ _ _ _).symm,
        (pathEnd_δ _ _ _).trans (pathEnd_δ _ _ _).symm,
        (pathEnd_δ _ _ _).trans (pathEnd_δ _ _ _).symm⟩
    obtain ⟨b₀, q₀, q₁⟩ : simplexPathEnd (L (simplexPathEnd r 0)) 1 = simplexPathEnd (r ≫ g') 0 ∧
        simplexPathEnd (L (simplexPathEnd r 0)) 0 = simplexPathEnd (SSet.stdSimplex.δ 1 ≫ T₁ ≫ K) 0 ∧
        simplexPathEnd (r ≫ g') 1 = simplexPathEnd (SSet.stdSimplex.δ 1 ≫ T₁ ≫ K) 1 := by
      rw [← e₅, ← e₃, ← e₄]
      exact ⟨(pathEnd_δ _ _ _).trans (pathEnd_δ _ _ _).symm,
        (pathEnd_δ _ _ _).trans (pathEnd_δ _ _ _).symm,
        (pathEnd_δ _ _ _).trans (pathEnd_δ _ _ _).symm⟩
    refine ⟨p₀.trans q₀.symm, a₁, b₀, p₁.trans q₁.symm |>.trans rfl, ?_⟩
    have t₁ := pushedHom_triangle f (T₁ ≫ K) e₁ e₂ rfl a₁ p₀ p₁
    have t₂ := pushedHom_triangle f (T₂ ≫ K) e₃ e₄ e₅ b₀ q₀ q₁
    rw [t₁, ← cancel_epi (eqToHom (congrArg (fun z => hoCat.mk (X := X) (f.app (op ⦋0⦌) z)) p₀)),
      ← cancel_mono (eqToHom (congrArg (fun z => hoCat.mk (X := X) (f.app (op ⦋0⦌) z)) p₁.symm))]
      at t₂
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id] at t₂ ⊢
    exact t₂
  obtain ⟨a₀, a₁, b₀, b₁, k⟩ := key p
  obtain ⟨a₀', a₁', b₀', b₁', k'⟩ := key q
  have hL : ∀ {x x' : W _⦋0⦌} (h : x = x'), pushedHom f (L x) =
      eqToHom (by rw [h]) ≫ pushedHom f (L x') ≫ eqToHom (by rw [h]) := by
    rintro x _ rfl
    simp
  rw [hL h₁, hL h₀] at k
  have u : ∀ (v : W ⟶ Z), simplexPathEnd (p ≫ v) 0 = simplexPathEnd (q ≫ v) 0 ∧
      simplexPathEnd (p ≫ v) 1 = simplexPathEnd (q ≫ v) 1 := fun v => by
    rw [pathEnd_comp, pathEnd_comp, pathEnd_comp, pathEnd_comp, h₀, h₁]
    exact ⟨rfl, rfl⟩
  have ep : pushedHom f (p ≫ g') = eqToHom (by rw [← b₀, h₀]) ≫
      inv (pushedHom f (L (simplexPathEnd q 0))) ≫ eqToHom (by rw [← h₀, a₀]) ≫ pushedHom f (p ≫ g) ≫
        eqToHom (by rw [a₁, h₁]) ≫ pushedHom f (L (simplexPathEnd q 1)) ≫ eqToHom (by rw [← h₁, b₁]) := by
    have k₂ := congrArg (· ≫ eqToHom (congrArg (fun z => hoCat.mk (X := X)
      (f.app (op ⦋0⦌) z)) b₁)) k
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at k₂ ⊢
    rw [k₂]
    simp
  have eq' : pushedHom f (q ≫ g') = eqToHom (by rw [← b₀']) ≫
      inv (pushedHom f (L (simplexPathEnd q 0))) ≫ eqToHom (by rw [a₀']) ≫ pushedHom f (q ≫ g) ≫
        eqToHom (by rw [a₁']) ≫ pushedHom f (L (simplexPathEnd q 1)) ≫ eqToHom (by rw [b₁']) := by
    rw [reassoc_of% k']
    simp
  refine ⟨fun ⟨_, _, e⟩ => ⟨(u g').1, (u g').2, ?_⟩, fun ⟨_, _, e⟩ => ⟨(u g).1, (u g).2, ?_⟩⟩
  · have e' := congrArg (· ≫ eqToHom (congrArg (fun z => hoCat.mk (X := X)
      (f.app (op ⦋0⦌) z)) (u g).2.symm)) e
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at e'
    rw [ep, eq', e']
    simp
  · rw [ep, eq'] at e
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, cancel_epi] at e
    have e' := e
    simp only [← Category.assoc, cancel_mono] at e'
    simp only [Category.assoc] at e'
    rw [← cancel_mono (eqToHom (congrArg (fun z => hoCat.mk (X := X) (f.app (op ⦋0⦌) z)) a₁')),
      ← cancel_epi (eqToHom (congrArg (fun z => hoCat.mk (X := X) (f.app (op ⦋0⦌) z))
        (a₀'.symm.trans (u g).1.symm)))]
    simpa using e'

/-- **Paths from a weakly contractible space**: with the same ends they give the same morphism. -/
theorem haveSameHom_of_toUnit [SSet.KanComplex Z] (hZ : IsWeakEquivalence (toUnit Z))
    (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (p q : Δ[1] ⟶ Z)
    (h₀ : simplexPathEnd p 0 = simplexPathEnd q 0) (h₁ : simplexPathEnd p 1 = simplexPathEnd q 1) : HaveSameHom f p q := by
  obtain ⟨c, hc⟩ := (hZ Z).2 (HomotopyClass.mk (𝟙 Z))
  induction c using Quot.ind with
  | _ g =>
    have hrel : Relation.EqvGen (fun a b : Z ⟶ Z => Nonempty (SSet.Homotopy a b))
        (toUnit Z ≫ g) (𝟙 Z) := Quot.eqvGen_exact hc
    have main : ∀ a b : Z ⟶ Z, Relation.EqvGen (fun a b => Nonempty (SSet.Homotopy a b)) a b →
        (HaveSameHom f (p ≫ a) (q ≫ a) ↔ HaveSameHom f (p ≫ b) (q ≫ b)) := by
      intro a b e
      induction e with
      | rel a b e => exact pushedHom_homotopy f e.some p q h₀ h₁
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have e : p ≫ toUnit Z = q ≫ toUnit Z := toUnit_unique _ _
    have start : HaveSameHom f (p ≫ toUnit Z ≫ g) (q ≫ toUnit Z ≫ g) := by
      rw [← Category.assoc, e, Category.assoc]
      exact ⟨rfl, rfl, by simp⟩
    simpa only [Category.comp_id] using (main _ _ hrel).1 start

/-- The morphism of a path, between named objects. -/
def namedHom (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (p : Δ[1] ⟶ Z) {x y : X.Obj}
    (hx : f.app (op ⦋0⦌) (simplexPathEnd p 0) = x) (hy : f.app (op ⦋0⦌) (simplexPathEnd p 1) = y) :
    hoCat.mk x ⟶ hoCat.mk y :=
  eqToHom (congrArg hoCat.mk hx.symm) ≫ pushedHom f p ≫ eqToHom (congrArg hoCat.mk hy)

/-- The morphisms of named paths are isomorphisms. -/
instance isIso_namedHom (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (p : Δ[1] ⟶ Z) {x y : X.Obj}
    (hx : f.app (op ⦋0⦌) (simplexPathEnd p 0) = x) (hy : f.app (op ⦋0⦌) (simplexPathEnd p 1) = y) :
    IsIso (namedHom f p hx hy) := by
  unfold namedHom
  infer_instance

/-- The sides of a triangle compose, between named objects. -/
theorem namedHom_triangle (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (τ : Δ[2] ⟶ Z)
    {p q r : Δ[1] ⟶ Z} (hp : SSet.stdSimplex.δ 2 ≫ τ = p) (hq : SSet.stdSimplex.δ 0 ≫ τ = q)
    (hr : SSet.stdSimplex.δ 1 ≫ τ = r) {x y z : X.Obj} (px py qy qz rx rz) :
    namedHom f p (x := x) (y := y) px py ≫ namedHom f q (x := y) (y := z) qy qz =
      namedHom f r (x := x) (y := z) rx rz := by
  obtain ⟨a, b, c⟩ : simplexPathEnd p 1 = simplexPathEnd q 0 ∧ simplexPathEnd p 0 = simplexPathEnd r 0 ∧
      simplexPathEnd q 1 = simplexPathEnd r 1 := by
    rw [← hp, ← hq, ← hr]
    exact ⟨(pathEnd_δ _ _ _).trans (pathEnd_δ _ _ _).symm,
      (pathEnd_δ _ _ _).trans (pathEnd_δ _ _ _).symm,
      (pathEnd_δ _ _ _).trans (pathEnd_δ _ _ _).symm⟩
  subst px py qz
  rw [namedHom, namedHom, namedHom, pushedHom_triangle f τ hp hq hr a b c]
  simp

/-- Paths with the same morphism have it between any names. -/
theorem HaveSameHom.namedHom_eq {f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))} {p q : Δ[1] ⟶ Z}
    (h : HaveSameHom f p q) {x y : X.Obj} (px py qx qy) :
    namedHom f p (x := x) (y := y) px py = namedHom f q (x := x) (y := y) qx qy := by
  obtain ⟨a, b, h⟩ := h
  subst px py
  have h' := congrArg (· ≫ eqToHom (congrArg (fun z => hoCat.mk (X := X) (f.app (op ⦋0⦌) z))
    b.symm)) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
  rw [namedHom, namedHom, h']
  simp

/-- A path carried along a map. -/
theorem namedHom_comp {W : SSet.{0}} (f : Z ⟶ X.obj (op (zeroIndex (0 + 1)))) (m : W ⟶ Z)
    (p : Δ[1] ⟶ W) {x y : X.Obj} (px py qx qy) :
    namedHom f (p ≫ m) (x := x) (y := y) px py =
      namedHom (m ≫ f) p (x := x) (y := y) qx qy := by
  subst qx qy
  rw [namedHom, namedHom, ← homOfPath_eq_pushedHom f (p ≫ m) px py (Category.assoc _ _ _).symm
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp]; rfl)
    (by rw [← Category.assoc, intervalVertex_comp, SSet.const_comp]; rfl)]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

end Paths

section Triangle

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
  {φ : CoherentFamily F G (Δ[0] : SSet.{0})}

/-- The triangle of a family at a pair of arrows and a vertex. -/
abbrev chainTriangle {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a _⦋0⦌) : Δ[2] ⟶ G.obj c :=
  lift (SSet.const x) (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
    φ 2 (ComposableArrows.mk₂ f g)

/-- A side of the triangle is the family at that part of the chain, between the two maps that lead
to and from it. -/
theorem _root_.HigherCat.CoherentFamily.IsCoherent.δ_comp_chainTriangle (h : φ.IsCoherent)
    {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a _⦋0⦌) (i : Fin 3) :
    SSet.stdSimplex.δ i ≫ chainTriangle (φ := φ) f g x =
      lift (SSet.const ((F.map ((ComposableArrows.mk₂ f g).map (homOfLE (Fin.zero_le
          ((SimplexCategory.δ i).toOrderHom 0))))).app (op ⦋0⦌) x))
          (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
        φ 1 ((nerve D).map (SimplexCategory.δ i).op (ComposableArrows.mk₂ f g)) ≫
          G.map ((ComposableArrows.mk₂ f g).map
            (homOfLE (Fin.le_last ((SimplexCategory.δ i).toOrderHom (Fin.last 1))))) := by
  let σ : ComposableArrows D 2 := ComposableArrows.mk₂ f g
  let pt : ∀ {X : SSet.{0}}, X ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have e' : SSet.stdSimplex.δ i ≫ lift (SSet.const x) (lift (𝟙 _) pt) =
      lift (SSet.const x) (lift (𝟙 _) pt) ≫
        F.obj a ◁ (SSet.stdSimplex.map (SimplexCategory.δ i) ▷ Δ[0]) := by
    rw [show (SSet.stdSimplex.map (SimplexCategory.δ i) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) =
      SSet.stdSimplex.δ i from rfl]
    simp [pt]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ 2 σ) e').trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h 1 2 (SimplexCategory.δ i) σ).symm).trans
      ?_)))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (lift_whiskerRight _ _ _).trans (congrArg (lift · _) (SSet.const_comp _ _))

/-- The first side of the triangle is the edge at the first arrow, carried by the second. -/
theorem δ_two_comp_chainTriangle (h : φ.IsCoherent) {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    (x : F.obj a _⦋0⦌) :
    SSet.stdSimplex.δ 2 ≫ chainTriangle (φ := φ) f g x = φ.edgeAt f x ≫ G.map g := by
  have hc : (nerve D).map (SimplexCategory.δ (2 : Fin 3)).op (ComposableArrows.mk₂ f g) =
      ComposableArrows.mk₁ f :=
    ComposableArrows.ext₁ rfl rfl
      (Eq.trans (rfl : _ = f) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have k : φ 1 ((nerve D).map (SimplexCategory.δ (2 : Fin 3)).op (ComposableArrows.mk₂ f g)) =
      φ 1 (ComposableArrows.mk₁ f) := eq_of_heq (congr_arg_heq (φ 1) hc)
  refine (h.δ_comp_chainTriangle f g x 2).trans ?_
  rw [CoherentFamily.edgeAt]
  have hz : (F.map ((ComposableArrows.mk₂ f g).map (homOfLE (Fin.zero_le
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom 0))))).app (op ⦋0⦌) x = x :=
    congrArg (fun w => w.app (op ⦋0⦌) x) (F.map_id a)
  rw [hz]
  refine (congrArg (_ ≫ ·) (congr (congrArg (fun k u => k ≫ u) k)
    (congrArg G.map (rfl : (ComposableArrows.mk₂ f g).map (homOfLE (Fin.le_last
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (Fin.last 1)))) = g)))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The second side of the triangle is the edge at the second arrow. -/
theorem δ_zero_comp_chainTriangle (h : φ.IsCoherent) {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    (x : F.obj a _⦋0⦌) :
    SSet.stdSimplex.δ 0 ≫ chainTriangle (φ := φ) f g x = φ.edgeAt g ((F.map f).app (op ⦋0⦌) x) := by
  have hc : (nerve D).map (SimplexCategory.δ (0 : Fin 3)).op (ComposableArrows.mk₂ f g) =
      ComposableArrows.mk₁ g :=
    ComposableArrows.ext₁ rfl rfl
      (Eq.trans (rfl : _ = g) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have k : φ 1 ((nerve D).map (SimplexCategory.δ (0 : Fin 3)).op (ComposableArrows.mk₂ f g)) =
      φ 1 (ComposableArrows.mk₁ g) := eq_of_heq (congr_arg_heq (φ 1) hc)
  refine (h.δ_comp_chainTriangle f g x 0).trans ?_
  rw [CoherentFamily.edgeAt]
  exact congrArg (_ ≫ ·) ((congrArg₂ (fun k u => k ≫ u) k (G.map_id c)).trans
    (Category.comp_id _))

/-- The long side of the triangle is the edge at the composite. -/
theorem δ_one_comp_chainTriangle (h : φ.IsCoherent) {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    (x : F.obj a _⦋0⦌) :
    SSet.stdSimplex.δ 1 ≫ chainTriangle (φ := φ) f g x = φ.edgeAt (f ≫ g) x := by
  have hc : (nerve D).map (SimplexCategory.δ (1 : Fin 3)).op (ComposableArrows.mk₂ f g) =
      ComposableArrows.mk₁ (f ≫ g) :=
    ComposableArrows.ext₁ rfl rfl
      (Eq.trans (rfl : _ = (f ≫ g)) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have k : φ 1 ((nerve D).map (SimplexCategory.δ (1 : Fin 3)).op (ComposableArrows.mk₂ f g)) =
      φ 1 (ComposableArrows.mk₁ (f ≫ g)) := eq_of_heq (congr_arg_heq (φ 1) hc)
  refine (h.δ_comp_chainTriangle f g x 1).trans ?_
  rw [CoherentFamily.edgeAt]
  exact congrArg₂ (fun z u => lift (SSet.const z)
      (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫ u)
      (congrArg (fun w => w.app (op ⦋0⦌) x) (F.map_id a))
      ((congrArg₂ (fun k u => k ≫ u) k (G.map_id c)).trans (Category.comp_id _))

end Triangle

/-- The cell over a simplex whose one interval in every direction is the whole box, so that it has
no place for strands. -/
def emptyCell (l : ℕ) : Cell :=
  ⟨l, fun _ => 0, fun _ =>
    { a := fun _ _ => -3
      b := fun _ _ => 3
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => by norm_num
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl }, fun _ j j' h _ =>
    absurd h (not_lt.2 (le_of_eq (Subsingleton.elim (α := Fin 1) j' j)))⟩

/-- The cell without strands, as an object of cells and operators. -/
abbrev emptyBox (l : ℕ) : BoxCell :=
  emptyCell l

/-- No strand lies in that cell. -/
theorem notMem_tubeSpace_emptyCell {l : ℕ} (x : SpacePoint l) :
    x ∉ (emptyCell l).tubeSpace := fun h =>
  h.2.1 ⟨0, (h.1 0).1.le, (h.1 0).2.le⟩

/-- The operator that puts every interval of the cell of one point into the whole box. -/
def collapseOperator (l : ℕ) : squareBox l ⟶ emptyBox l :=
  ⟨(OrderHom.id, fun _ => OrderHom.const _ 0), fun i j s => by
    have hl : (squareCell l).len i ≤ 1 := by
      change (![1, 1, 0] : Fin 3 → ℕ) i ≤ 1
      fin_cases i <;> simp
    have hj : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (Nat.lt_succ_iff.1 j.2).trans hl
    have h0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    change -3 ≤ 4 * ((j : ℕ) : ℝ) - 3 ∧ 4 * ((j : ℕ) : ℝ) - 1 ≤ 3
    constructor <;> linarith⟩

/-- The operator that puts the cell without strands at an end of the interval. -/
def emptyVertexOperator (v : Fin 2) : emptyBox 0 ⟶ emptyBox 1 :=
  ⟨(OrderHom.const (Fin 1) v, fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- The two ways to an end of the interval in the cell without strands. -/
theorem squareVertexOperator_comp_collapseOperator (v : Fin 2) :
    squareVertexOperator v ≫ collapseOperator 1 = collapseOperator 0 ≫ emptyVertexOperator v :=
  Subtype.ext (Prod.ext (OrderHom.ext _ _ rfl) (funext fun _ => OrderHom.ext _ _ rfl))

/-- A tube into the cell without strands is empty. -/
theorem tube_U_eq_empty {J : Cell} (t : TubeMap J (emptyCell 0)) : t.U = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => notMem_tubeSpace_emptyCell _ (t.mapsTo x hx)

/-- A picture into the cell without strands is determined by its rotations. -/
theorem picture_ext_emptyCell {J : PictureCell} (f g : J ⟶ PictureCell.mk (emptyCell 0))
    (h : Picture.rot f = Picture.rot g) : f = g := by
  refine Picture.ext (TubeMap.ext (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _)) ((tube_U_eq_empty _).trans (tube_U_eq_empty _).symm)
    (funext fun x => ?_)) h (funext fun x => funext fun t => ?_)
  · rw [TubeMap.eq_zero _ x (by rw [tube_U_eq_empty]; exact id),
      TubeMap.eq_zero _ x (by rw [tube_U_eq_empty]; exact id)]
  · rw [Picture.frame_eq_zero f x (by rw [tube_U_eq_empty]; exact id) t,
      Picture.frame_eq_zero g x (by rw [tube_U_eq_empty]; exact id) t]

/-- The tube of the cell without strands over the interval to the one over the point. -/
def emptyTurnTube : TubeMap (emptyCell 1) (emptyCell 0) :=
  CellOperator.tube (J := emptyCell 1) (K := emptyCell 0)
    ⟨(OrderHom.const (Fin 2) 0, fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- The full turn of the cell without strands. -/
def emptyTurnPicture : PictureCell.mk (emptyCell 1) ⟶ PictureCell.mk (emptyCell 0) :=
  ⟨(emptyTurnTube, turnRotations, 0), by
    dsimp only [IsFraming]
    have h : ∀ x, x ∉ emptyTurnTube.U := fun x hx =>
      notMem_tubeSpace_emptyCell _ (emptyTurnTube.mapsTo x hx)
    exact ⟨fun _ _ _ => rfl, continuousOn_const, fun x hx => (h x hx).elim,
      fun x hx => (h x hx).elim, fun x hx => (h x hx).elim⟩⟩

/-- At both ends the full turn of the cell without strands is the identity. -/
theorem emptyVertex_comp_emptyTurnPicture (v : Fin 2) :
    BoxCell.toPicture.map (emptyVertexOperator v) ≫ emptyTurnPicture = 𝟙 _ := by
  refine picture_ext_emptyCell _ _ (ContinuousMap.ext fun s => ?_)
  have hs : ExtSimplex.map (OrderHom.const (Fin 1) v) s = ExtSimplex.vertex v := by
    rw [extSimplex_zero_subsingleton s (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
    rfl
  obtain ⟨hc, hn⟩ := turnAngle_vertex v
  change turnRotations (ExtSimplex.map (OrderHom.const (Fin 1) v) s) * 1 = 1
  rw [mul_one, hs]
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
  fin_cases i <;> fin_cases j <;> simp [turnRotations, axisRotation, axisMatrix, hc, hn]

/-- The full turn followed by the collapse is the collapse followed by the empty full turn. -/
theorem fullTurnPicture_comp_collapse :
    fullTurnPicture ≫ BoxCell.toPicture.map (collapseOperator 0) =
      BoxCell.toPicture.map (collapseOperator 1) ≫ emptyTurnPicture := by
  refine picture_ext_emptyCell _ _ (ContinuousMap.ext fun s => ?_)
  change (1 : Matrix.rotationGroup 3) * turnRotations s =
    turnRotations (ExtSimplex.map OrderHom.id s) * 1
  rw [one_mul, mul_one]
  exact congrArg turnRotations (ExtSimplex.map_id s).symm

namespace RotatedPictureExtension

variable (C : RotatedPictureExtension)

/-- The end `0` of an edge of the comparison. -/
theorem pathEnd_zero_edgeAt {a b : BoxCellᵒᵖ} (f : a ⟶ b)
    (x : ((BoxCell.toPicture.op ⋙ C.G).obj a) _⦋0⦌) :
    simplexPathEnd (C.comparisonFamily.edgeAt f x) 0 =
      ((BoxCell.toIndex.op ⋙ C.Y).map f).app (op ⦋0⦌) (C.comparisonFamily.pointAt a x) :=
  (congrArg SSet.yonedaEquiv (C.comparison.2.intervalVertex_zero_edgeAt f x)).trans
    (SSet.yonedaEquiv_const _)

/-- The end `1` of an edge of the comparison. -/
theorem pathEnd_one_edgeAt {a b : BoxCellᵒᵖ} (f : a ⟶ b)
    (x : ((BoxCell.toPicture.op ⋙ C.G).obj a) _⦋0⦌) :
    simplexPathEnd (C.comparisonFamily.edgeAt f x) 1 =
      C.comparisonFamily.pointAt b (((BoxCell.toPicture.op ⋙ C.G).map f).app (op ⦋0⦌) x) :=
  (congrArg SSet.yonedaEquiv (C.comparison.2.intervalVertex_one_edgeAt f x)).trans
    (SSet.yonedaEquiv_const _)

/-- The values at the cell without strands are weakly contractible. -/
theorem isWeakEquivalence_toUnit_emptyBox :
    IsWeakEquivalence (toUnit ((BoxCell.toIndex.op ⋙ C.Y).obj (op (emptyBox 0)))) := by
  refine isWeakEquivalence_toUnit_of_index_retract C.Y (fun a => Or.inr rfl)
    (C.isPresentation.2.1 1 rfl (zeroIndex 3))

/-- The value on the cell of one point of a value on the cell without strands. -/
abbrev emptyValue (g : (C.G.obj (op (PictureCell.mk (emptyCell 0)))) _⦋0⦌) :
    (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌ :=
  (C.G.map (BoxCell.toPicture.map (collapseOperator 0)).op).app (op ⦋0⦌) g

/-- **The full turn is trivial at a value without strands**: its two paths have one morphism. -/
theorem endHom_emptyValue (g : (C.G.obj (op (PictureCell.mk (emptyCell 0)))) _⦋0⦌) :
    C.endHom (C.emptyValue g) 0 = C.endHom (C.emptyValue g) 1 := by
  let y := (C.G.map emptyTurnPicture.op).app (op ⦋0⦌) g
  let F := BoxCell.toPicture.op ⋙ C.G
  let T := BoxCell.toIndex.op ⋙ C.Y
  let φ := C.comparisonFamily
  let s₀ := (collapseOperator 0).op
  let s₁ := (collapseOperator 1).op
  let x := (C.G.map fullTurnPicture.op).app (op ⦋0⦌) (C.emptyValue g)
  have hx : x = (F.map s₁).app (op ⦋0⦌) y :=
    congrArg (fun u : C.G.obj (op (PictureCell.mk (emptyCell 0))) ⟶
        C.G.obj (op (PictureCell.mk (squareCell 1))) => u.app (op ⦋0⦌) g)
      ((C.G.map_comp (BoxCell.toPicture.map (collapseOperator 0)).op fullTurnPicture.op).symm.trans
        ((congrArg (fun u : PictureCell.mk (squareCell 1) ⟶ PictureCell.mk (emptyCell 0) =>
          C.G.map u.op) fullTurnPicture_comp_collapse).trans
          (C.G.map_comp emptyTurnPicture.op (BoxCell.toPicture.map (collapseOperator 1)).op)))
  have hy : ∀ v : Fin 2, (F.map (emptyVertexOperator v).op).app (op ⦋0⦌) y = g := fun v =>
    congrArg (fun u : C.G.obj (op (PictureCell.mk (emptyCell 0))) ⟶
        C.G.obj (op (PictureCell.mk (emptyCell 0))) => u.app (op ⦋0⦌) g)
      ((C.G.map_comp emptyTurnPicture.op (BoxCell.toPicture.map (emptyVertexOperator v)).op).symm.trans
        ((congrArg (fun u : PictureCell.mk (emptyCell 0) ⟶ PictureCell.mk (emptyCell 0) =>
          C.G.map u.op) (emptyVertex_comp_emptyTurnPicture v)).trans (C.G.map_id _)))
  let K : T.obj (op (squareBox 0)) ⟶ C.truncationSpace.obj (op (zeroIndex (0 + 1))) :=
    C.squareObjects
  let p₁ : Δ[1] ⟶ T.obj (op (squareBox 0)) :=
    (φ.edgeAt s₁ y : Δ[1] ⟶ T.obj (op (squareBox 1)))
  let b : (T.obj (op (squareBox 0))) _⦋0⦌ := (T.map s₁).app (op ⦋0⦌) (φ.pointAt _ y)
  let B : C.truncationSpace.Obj := K.app (op ⦋0⦌) b
  let M : C.truncationSpace.Obj := K.app (op ⦋0⦌) ((T.map s₀).app (op ⦋0⦌) (φ.pointAt _ g))
  let A : C.truncationSpace.Obj := K.app (op ⦋0⦌) (φ.pointAt (op (squareBox 0)) (C.emptyValue g))
  have hid : ∀ (v : Fin 2) (z : (T.obj (op (squareBox 1))) _⦋0⦌),
      (T.map (squareVertexOperator v).op).app (op ⦋0⦌) z = z := fun v z =>
    congrArg (fun u : C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0))) ⟶
      C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0))) => u.app (op ⦋0⦌) z)
      (C.Y.map_id (op (BoxCell.toIndex.obj (squareBox 0))))
  have he : ∀ (v : Fin 2) (z : (T.obj (op (emptyBox 1))) _⦋0⦌),
      (T.map (emptyVertexOperator v).op).app (op ⦋0⦌) z = z := fun v z =>
    congrArg (fun u : C.Y.obj (op (BoxCell.toIndex.obj (emptyBox 0))) ⟶
      C.Y.obj (op (BoxCell.toIndex.obj (emptyBox 0))) => u.app (op ⦋0⦌) z)
      (C.Y.map_id (op (BoxCell.toIndex.obj (emptyBox 0))))
  have hc : ∀ v : Fin 2, (emptyVertexOperator v).op ≫ s₀ = s₁ ≫ (squareVertexOperator v).op :=
    fun v => (congrArg Quiver.Hom.op (squareVertexOperator_comp_collapseOperator v)).symm
  have hT : ∀ {a b c : BoxCellᵒᵖ} (f : a ⟶ b) (f' : b ⟶ c) (z : (T.obj a) _⦋0⦌),
      (T.map (f ≫ f')).app (op ⦋0⦌) z =
        (T.map f').app (op ⦋0⦌) ((T.map f).app (op ⦋0⦌) z) := fun f f' z =>
    congrArg (fun u => u.app (op ⦋0⦌) z) (T.map_comp f f')
  have hF : ∀ {a b c : BoxCellᵒᵖ} (f : a ⟶ b) (f' : b ⟶ c) (z : (F.obj a) _⦋0⦌),
      (F.map (f ≫ f')).app (op ⦋0⦌) z =
        (F.map f').app (op ⦋0⦌) ((F.map f).app (op ⦋0⦌) z) := fun f f' z =>
    congrArg (fun u => u.app (op ⦋0⦌) z) (F.map_comp f f')
  have u₀ : K.app (op ⦋0⦌) (simplexPathEnd (p₁) 0) = B :=
    congrArg (K.app (op ⦋0⦌)) (C.pathEnd_zero_edgeAt s₁ y)
  have u₁ : K.app (op ⦋0⦌) (simplexPathEnd (p₁) 1) = C.turnedPoint (C.emptyValue g) :=
    congrArg (K.app (op ⦋0⦌))
      ((C.pathEnd_one_edgeAt s₁ y).trans (congrArg (φ.pointAt _) hx.symm))
  have w₀ : ∀ v : Fin 2, (T.map s₀ ≫ K).app (op ⦋0⦌) (simplexPathEnd (φ.edgeAt (emptyVertexOperator v).op y) 0) = B := fun v =>
    congrArg (K.app (op ⦋0⦌))
      ((congrArg ((T.map s₀).app (op ⦋0⦌)) (C.pathEnd_zero_edgeAt _ y)).trans
        ((hT _ s₀ _).symm.trans ((congrArg (fun u => (T.map u).app (op ⦋0⦌) (φ.pointAt _ y))
          (hc v)).trans ((hT s₁ _ _).trans (hid v _)))))
  have w₁ : ∀ v : Fin 2, (T.map s₀ ≫ K).app (op ⦋0⦌) (simplexPathEnd (φ.edgeAt (emptyVertexOperator v).op y) 1) = M := fun v =>
    congrArg (fun z => K.app (op ⦋0⦌) ((T.map s₀).app (op ⦋0⦌) z))
      ((C.pathEnd_one_edgeAt _ y).trans (congrArg (φ.pointAt _) (hy v)))
  -- the path to an end followed by the turn, composed in two ways
  have hsum : ∀ v : Fin 2,
      namedHom K (p₁) (x := B) (y := C.turnedPoint (C.emptyValue g)) u₀ u₁ ≫
          C.endHom (C.emptyValue g) v =
        namedHom (T.map s₀ ≫ K) (φ.edgeAt (emptyVertexOperator v).op y) (x := B) (y := M) (w₀ v)
            (w₁ v) ≫
          namedHom K (φ.edgeAt s₀ g) (x := M) (y := A)
            (congrArg (K.app (op ⦋0⦌)) (C.pathEnd_zero_edgeAt s₀ g))
            (congrArg (K.app (op ⦋0⦌)) (C.pathEnd_one_edgeAt s₀ g)) := by
    intro v
    let fv := (squareVertexOperator v).op
    have e₀ : K.app (op ⦋0⦌) (simplexPathEnd (φ.edgeAt fv ((F.map s₁).app (op ⦋0⦌) y)) 0) =
        C.turnedPoint (C.emptyValue g) :=
      congrArg (K.app (op ⦋0⦌)) ((C.pathEnd_zero_edgeAt fv _).trans ((hid v _).trans
        (congrArg (φ.pointAt _) hx.symm)))
    have hxv : (F.map fv).app (op ⦋0⦌) ((F.map s₁).app (op ⦋0⦌) y) = C.emptyValue g :=
      (hF s₁ fv y).symm.trans ((congrArg (fun u => (F.map u).app (op ⦋0⦌) y) (hc v)).symm.trans
        ((hF _ s₀ y).trans (congrArg ((F.map s₀).app (op ⦋0⦌)) (hy v))))
    have e₁ : K.app (op ⦋0⦌) (simplexPathEnd (φ.edgeAt fv ((F.map s₁).app (op ⦋0⦌) y)) 1) = A :=
      congrArg (K.app (op ⦋0⦌))
        ((C.pathEnd_one_edgeAt fv _).trans (congrArg (φ.pointAt _) hxv))
    have e : C.endHom (C.emptyValue g) v =
        namedHom K (φ.edgeAt fv ((F.map s₁).app (op ⦋0⦌) y))
          (x := C.turnedPoint (C.emptyValue g)) (y := A) e₀ e₁ :=
      homOfPath_eq_pushedHom K _ e₀ e₁
        (congrArg (fun z => φ.edgeAt fv z ≫ K ≫ objectsMap C.truncationSpace) hx) _ _
    have b₀ : K.app (op ⦋0⦌) (simplexPathEnd (φ.edgeAt (s₁ ≫ fv) y) 0) = B :=
      congrArg (K.app (op ⦋0⦌))
        ((C.pathEnd_zero_edgeAt (s₁ ≫ fv) y).trans ((hT s₁ fv _).trans (hid v _)))
    have b₁ : K.app (op ⦋0⦌) (simplexPathEnd (φ.edgeAt (s₁ ≫ fv) y) 1) = A :=
      congrArg (K.app (op ⦋0⦌))
        ((C.pathEnd_one_edgeAt (s₁ ≫ fv) y).trans (congrArg (φ.pointAt _)
          ((hF s₁ fv y).trans hxv)))
    have m₀ : K.app (op ⦋0⦌) (simplexPathEnd (φ.edgeAt (emptyVertexOperator v).op y ≫ T.map s₀) 0) = B :=
      (congrArg (K.app (op ⦋0⦌)) (pathEnd_comp _ _ 0)).trans (w₀ v)
    have m₁ : K.app (op ⦋0⦌) (simplexPathEnd (φ.edgeAt (emptyVertexOperator v).op y ≫ T.map s₀) 1) = M :=
      (congrArg (K.app (op ⦋0⦌)) (pathEnd_comp _ _ 1)).trans (w₁ v)
    refine (congrArg (_ ≫ ·) e).trans ?_
    refine (namedHom_triangle K (chainTriangle (φ := φ) s₁ fv y)
      ((δ_two_comp_chainTriangle C.comparison.2 s₁ fv y).trans
        ((congrArg (fun u => φ.edgeAt s₁ y ≫ u)
          (C.Y.map_id (op (BoxCell.toIndex.obj (squareBox 0))))).trans (Category.comp_id _)))
      (δ_zero_comp_chainTriangle C.comparison.2 s₁ fv y)
      (δ_one_comp_chainTriangle C.comparison.2 s₁ fv y) u₀ u₁ e₀ e₁ b₀ b₁).trans ?_
    rw [← namedHom_comp K (T.map s₀) _ m₀ m₁ (w₀ v) (w₁ v)]
    exact (namedHom_triangle K (chainTriangle (φ := φ) (emptyVertexOperator v).op s₀ y)
      (δ_two_comp_chainTriangle C.comparison.2 _ s₀ y)
      ((δ_zero_comp_chainTriangle C.comparison.2 _ s₀ y).trans
        (congrArg (φ.edgeAt s₀) (hy v)))
      ((δ_one_comp_chainTriangle C.comparison.2 _ s₀ y).trans
        (congrArg (fun u => φ.edgeAt u y) (hc v))) m₀ m₁ _ _ b₀ b₁).symm
  have e₀ := hsum 0
  have : SSet.KanComplex (T.obj (op (emptyBox 0))) :=
    C.isPresentation.1.1.kanComplex_obj 0 (BoxCell.toIndex.obj (emptyBox 0))
  have same : HaveSameHom (T.map s₀ ≫ K) (φ.edgeAt (emptyVertexOperator 0).op y)
      (φ.edgeAt (emptyVertexOperator 1).op y) := by
    refine haveSameHom_of_toUnit C.isWeakEquivalence_toUnit_emptyBox _ _ _ ?_ ?_
    · exact ((C.pathEnd_zero_edgeAt _ y).trans (he 0 _)).trans
        ((C.pathEnd_zero_edgeAt _ y).trans (he 1 _)).symm
    · exact ((C.pathEnd_one_edgeAt _ y).trans (congrArg (φ.pointAt _) (hy 0))).trans
        ((C.pathEnd_one_edgeAt _ y).trans (congrArg (φ.pointAt _) (hy 1))).symm
  rw [same.namedHom_eq (w₀ 0) (w₁ 0) (w₀ 1) (w₁ 1), ← hsum 1] at e₀
  exact (cancel_epi _).1 e₀

/-- There is a value on the cell without strands. -/
theorem nonempty_emptyCell_value :
    Nonempty ((C.G.obj (op (PictureCell.mk (emptyCell 0)))) _⦋0⦌) := by
  let J : BoxCellᵒᵖ := op (emptyBox 0)
  have : SSet.KanComplex ((BoxCell.toPicture.op ⋙ C.G).obj J) := C.kanComplex _
  have : SSet.KanComplex ((BoxCell.toIndex.op ⋙ C.Y).obj J) :=
    C.isPresentation.1.1.kanComplex_obj 0 (BoxCell.toIndex.obj (emptyBox 0))
  obtain ⟨r, -, -⟩ := (C.isWeakEquivalence_comparison J).exists_homotopyInverse
  obtain ⟨c, -⟩ := C.isWeakEquivalence_toUnit_emptyBox.bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{0}))))
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨r.app (op ⦋0⦌) v⟩

/-- The object of a value without strands is the unit, for any structure that `C` induces. -/
theorem nonempty_iso_truncationObj_emptyValue [MonoidalCategory (BraidedTruncation C.Y)]
    [BraidedCategory (BraidedTruncation C.Y)] (B : BraidedTruncationComparisons C.Y)
    (g : (C.G.obj (op (PictureCell.mk (emptyCell 0)))) _⦋0⦌) :
    Nonempty (C.objectClass (C.emptyValue g) ≅ 𝟙_ (BraidedTruncation C.Y)) := by
  let K : C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0))) ⟶
      C.truncationSpace.obj (op (zeroIndex (0 + 1))) := C.squareObjects
  let s := (collapseOperator 0).op
  let v : (C.Y.obj (op (zeroIndex 3))) _⦋0⦌ := C.comparisonFamily.pointAt (op (emptyBox 0)) g
  let u := namedHom K (C.comparisonFamily.edgeAt s g)
    (x := K.app (op ⦋0⦌) (((BoxCell.toIndex.op ⋙ C.Y).map s).app (op ⦋0⦌) v))
    (y := K.app (op ⦋0⦌) (C.comparisonFamily.pointAt (op (squareBox 0)) (C.emptyValue g)))
    (congrArg (K.app (op ⦋0⦌)) (C.pathEnd_zero_edgeAt s g))
    (congrArg (K.app (op ⦋0⦌)) (C.pathEnd_one_edgeAt s g))
  have hsub : ∀ (k : Fin 3 → SimplexCategory) (f f' : k ⟶ zeroIndex 3), f = f' := fun k f f' =>
    funext fun i => SimplexCategory.isTerminalZero.hom_ext (f i) (f' i)
  let k₀ : Fin 3 → SimplexCategory := (consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))
  let t : hoCat ((firstDirection C.Y ⦋1⦌) _⦋0⦌) :=
    hoCat.mk ((C.Y.map (toZero k₀).op).app (op ⦋0⦌) v)
  have e : (hoCat.map ((firstDirection C.Y ⦋1⦌).σ (0 : Fin 1))).obj t =
      hoCat.mk (K.app (op ⦋0⦌) (((BoxCell.toIndex.op ⋙ C.Y).map s).app (op ⦋0⦌) v)) := by
    refine congrArg hoCat.mk ?_
    let m : BoxCell.toIndex.obj (squareBox 0) ⟶ zeroIndex 3 :=
      BoxCell.toIndex.map (collapseOperator 0)
    let w : (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) ⟶ k₀ :=
      (consFunctor 2).map (CategoryTheory.Prod.mkHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 _))
    change (C.Y.map w.op).app (op ⦋0⦌) ((C.Y.map (toZero k₀).op).app (op ⦋0⦌) v) =
      (C.Y.map (eqToHom toIndex_squareBox.symm).op).app (op ⦋0⦌) ((C.Y.map m.op).app (op ⦋0⦌) v)
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← C.Y.map_comp, ← C.Y.map_comp,
      ← op_comp, ← op_comp, hsub _ (w ≫ toZero k₀) (eqToHom toIndex_squareBox.symm ≫ m)]
  have : IsIso u := isIso_namedHom _ _ _ _
  exact ⟨(asIso u).symm ≪≫ eqToIso e.symm ≪≫ (B.unitIso.app t).symm⟩

/-- **The twist is the identity at the unit**, in every ribbon (∞,1)-category. -/
theorem FullTurnTwistComparisons.app_unit [MonoidalCategory (BraidedTruncation C.Y)]
    [BraidedCategory (BraidedTruncation C.Y)]
    {θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)} (h : C.FullTurnTwistComparisons θ) :
    θ.hom.app (𝟙_ (BraidedTruncation C.Y)) = 𝟙 (𝟙_ (BraidedTruncation C.Y)) := by
  obtain ⟨g⟩ := C.nonempty_emptyCell_value
  obtain ⟨i⟩ := C.nonempty_iso_truncationObj_emptyValue h.braided g
  have : IsIso (C.endHom (C.emptyValue g) 0) := LoopExample.isIso_homOfPath_path _ _ _
  have e : θ.hom.app (C.objectClass (C.emptyValue g)) = 𝟙 _ :=
    (cancel_epi (C.endHom (C.emptyValue g) 0)).1 ((h.twist_eq _).trans
      ((C.endHom_emptyValue g).symm.trans (Category.comp_id _).symm))
  have n := θ.hom.naturality i.hom
  rw [e] at n
  exact (cancel_epi i.hom).1 (n.trans ((Category.id_comp _).trans (Category.comp_id _).symm))

end RotatedPictureExtension

end HigherFusion

end
