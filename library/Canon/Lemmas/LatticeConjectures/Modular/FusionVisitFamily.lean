/-
The family of a visit at a fusion vertex in the labels of its points.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitBend
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitWalk
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Resolution

/-!
# The family of a visit at a fusion vertex

Seen from the tail of its edge the point at which a string `s` enters a fusion vertex across the
leg `i` has the bundle of an exit across `i` at a splitting vertex, and the point at which it
leaves across `o` that of an entry across `o`.  The unitary to the double dual carries these
bundles to those of the dual string, which undoes the walk of the visit.  In the junctions of the
points the mirrored family then has as amplitude the matrix of the visit, times the weights of
the two ends.

## Main definitions

* `LatticeConjectures.Modular.renameEntry`, `LatticeConjectures.Modular.renameExit`: from the
  bundles of the points to those of the dual string.
* `LatticeConjectures.Modular.pointEntryVec`, `LatticeConjectures.Modular.pointExitVec`: the
  junctions of the points.
* `LatticeConjectures.Modular.fusionVisitFamily`: the family.

## Main results

* `LatticeConjectures.Modular.fusionVisitFamily_amplitude`.
* `LatticeConjectures.fusionVisitFamily_visitMatrix`: the amplitude is the matrix of the visit.
-/

open CategoryTheory MonoidalCategory BraidSlide CombinatorialMapB FusionTheory
  FusionTheory.SplittingVertex
open scoped Matrix

universe u

namespace LatticeConjectures

namespace Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable (T) in
/-- From the bundle of an entering point to that of the entry of the dual string. -/
noncomputable def renameEntry (s : M) : ∀ i l : Leg,
    exitObj T s i l ⟶ entryObj T (T.dual s) i l
  | .root, .root => 𝟙 _
  | .root, .fst => 𝟙 _
  | .root, .snd => 𝟙 _
  | .fst, .root => 𝟙 _
  | .fst, .fst => doubleDual T s
  | .fst, .snd => 𝟙 _
  | .snd, .root => 𝟙 _
  | .snd, .fst => 𝟙 _
  | .snd, .snd => doubleDual T s

variable (T) in
/-- From the bundle of a leaving point to that of the exit of the dual string. -/
noncomputable def renameExit (s : M) : ∀ o l : Leg,
    entryObj T s o l ⟶ exitObj T (T.dual s) o l
  | .root, .root => doubleDual T s
  | .root, .fst => 𝟙 _
  | .root, .snd => 𝟙 _
  | .fst, .root => 𝟙 _
  | .fst, .fst => 𝟙 _
  | .fst, .snd => 𝟙 _
  | .snd, .root => 𝟙 _
  | .snd, .fst => 𝟙 _
  | .snd, .snd => 𝟙 _

/-- The junctions of an entering point: from the label outside to the bundle and the old one. -/
noncomputable def pointEntryVec {s : M} : ∀ {i : Leg} {u a b : M} (l : Leg)
    (t : FusionVertex.Tree T s (i, true) u a b),
    simpleObj T (legLabel l u a b) ⟶
      exitObj T s i l ⊗ simpleObj T (stateLeg l (FusionVertex.place T s t).1)
  | .root, _, _, _, .root, t => bentVec t.2.1
  | .root, _, _, _, .fst, _ => (λ_ _).inv
  | .root, _, _, _, .snd, _ => (λ_ _).inv
  | .fst, _, _, _, .root, _ => (λ_ _).inv
  | .fst, _, _, _, .fst, t => splitting t.2.1
  | .fst, _, _, _, .snd, _ => (λ_ _).inv
  | .snd, _, _, _, .root, _ => (λ_ _).inv
  | .snd, _, _, _, .fst, _ => (λ_ _).inv
  | .snd, _, _, _, .snd, t => splitting t.2.1

/-- The junctions of a leaving point. -/
noncomputable def pointExitVec {s : M} : ∀ {o : Leg} {u a b : M} (l : Leg)
    (t : FusionVertex.Tree T s (o, true) u a b),
    simpleObj T (stateLeg l (FusionVertex.place T s t).1) ⟶
      entryObj T s o l ⊗ simpleObj T (legLabel l u a b)
  | .root, _, _, _, .root, t => splitting t.2.1
  | .root, _, _, _, .fst, _ => (λ_ _).inv
  | .root, _, _, _, .snd, _ => (λ_ _).inv
  | .fst, _, _, _, .root, _ => (λ_ _).inv
  | .fst, _, _, _, .fst, t => bentVec t.2.1
  | .fst, _, _, _, .snd, _ => (λ_ _).inv
  | .snd, _, _, _, .root, _ => (λ_ _).inv
  | .snd, _, _, _, .fst, _ => (λ_ _).inv
  | .snd, _, _, _, .snd, t => bentVec t.2.1

/-- The junction of an entering point, renamed. -/
theorem pointEntryVec_comp_rename {s : M} : ∀ {i : Leg} {u a b : M} (l : Leg)
    (t : FusionVertex.Tree T s (i, true) u a b),
    pointEntryVec l t ≫ renameEntry T s i l ▷ _ = fusionEntryVec l t := by
  intro i u a b l t
  rcases i with _ | _ | _ <;> rcases l with _ | _ | _ <;>
    simp only [pointEntryVec, renameEntry, fusionEntryVec] <;>
    first
      | rfl
      | exact (congrArg (_ ≫ ·) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.comp_id _)

/-- The junction of a leaving point, renamed. -/
theorem pointExitVec_comp_rename {s : M} : ∀ {o : Leg} {u a b : M} (l : Leg)
    (t : FusionVertex.Tree T s (o, true) u a b),
    pointExitVec l t ≫ renameExit T s o l ▷ _ = fusionExitVec l t := by
  intro o u a b l t
  rcases o with _ | _ | _ <;> rcases l with _ | _ | _ <;>
    simp only [pointExitVec, renameExit, fusionExitVec] <;>
    first
      | rfl
      | exact (congrArg (_ ≫ ·) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.comp_id _)

/-- The family of a visit of the string `s` at a fusion vertex: the dual string undoes the walk,
between the bundles of the two points. -/
noncomputable def fusionVisitFamily (B : T.Braiding) (s : M) {i o : Leg}
    (w : Walk (o, true) (i, true)) :
    SplitFamily (entryObj T s o .root ⊗ exitObj T s i .root)
      (entryObj T s o .fst ⊗ exitObj T s i .fst) (entryObj T s o .snd ⊗ exitObj T s i .snd) :=
  (backVisitFamily B (T.dual s) w).restrict
    (renameExit T s o .root ⊗ₘ renameEntry T s i .root)
    (adjointHom (renameExit T s o .fst ⊗ₘ renameEntry T s i .fst))
    (adjointHom (renameExit T s o .snd ⊗ₘ renameEntry T s i .snd))

/-- Two junctions on the root, renamed. -/
theorem root_comp_rename {X Y Z E E' I I' : T.Obj} (x : X ⟶ E ⊗ Y) (y : Y ⟶ I ⊗ Z) (g : E ⟶ E')
    (h : I ⟶ I') :
    x ≫ E ◁ y ≫ (α_ _ _ _).inv ≫ (g ⊗ₘ h) ▷ Z =
      (x ≫ g ▷ Y) ≫ E' ◁ (y ≫ h ▷ Z) ≫ (α_ _ _ _).inv := by
  rw [Category.assoc x]
  congr 1
  rw [← whisker_exchange_assoc, tensorHom_def']
  simp [whiskerLeft_comp]

/-- Two junctions on a leg, renamed. -/
theorem leg_comp_rename {X Y Z E E' I I' : T.Obj} (x : Z ⟶ E ⊗ Y) (y : Y ⟶ I ⊗ X) (g : E ⟶ E')
    (h : I ⟶ I') :
    adjointHom (g ⊗ₘ h) ▷ X ≫ (α_ _ _ _).hom ≫ E ◁ adjointHom y ≫ adjointHom x =
      (α_ _ _ _).hom ≫ E' ◁ adjointHom (y ≫ h ▷ X) ≫ adjointHom (x ≫ g ▷ Y) := by
  simp only [adjointHom_comp, adjointHom_tensorHom, adjointHom_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  rw [whisker_exchange_assoc, tensorHom_def']
  simp

/-- **The amplitude in the junctions of the points.** It is the conjugate of the matrix of the
walk between bent junctions times the weights of the two ends. -/
theorem fusionVisitFamily_amplitude (B : T.Braiding) {s u a b : M} {i o : Leg}
    (w : Walk (o, true) (i, true)) (t : FusionVertex.Tree T s (i, true) u a b)
    (t' : FusionVertex.Tree T s (o, true) u a b) :
    star (w.phase B (T.dual s)) •
      ((pointExitVec .root t' ≫ entryObj T s o .root ◁ pointEntryVec .root t ≫
          (α_ _ _ _).inv) ≫
        (entryObj T s o .root ⊗ exitObj T s i .root) ◁
          splitting (FusionVertex.place T s t).1.2.2.2 ≫
        (fusionVisitFamily B s w).app (simpleObj T (FusionVertex.place T s t).1.1)
          (simpleObj T (FusionVertex.place T s t).1.2.1) ≫
        (((α_ _ _ _).hom ≫ entryObj T s o .fst ◁ adjointHom (pointEntryVec .fst t) ≫
            adjointHom (pointExitVec .fst t')) ⊗ₘ
          ((α_ _ _ _).hom ≫ entryObj T s o .snd ◁ adjointHom (pointEntryVec .snd t) ≫
            adjointHom (pointExitVec .snd t'))) ≫
        adjointHom (splitting (FusionVertex.place T s t').1.2.2.2)) =
      (fusionEntryWeight t *
        star ((FusionVertex.bendTree (T.cupRev s) (o, true) u a b *
          w.coeff B (T.dual s) u a b *
            (FusionVertex.bendTree (T.cupRev s) (i, true) u a b)ᴴ) t' t) *
        fusionExitWeight t') •
          𝟙 (simpleObj T (FusionVertex.place T s t').1.2.2.1) := by
  refine Eq.trans (congrArg _ ?_) (backVisitFamily_fusion_amplitude B w t t')
  simp only [fusionVisitFamily, SplitFamily.restrict, Category.assoc,
    tensorHom_comp_tensorHom_assoc]
  rw [leg_comp_rename, leg_comp_rename, pointEntryVec_comp_rename, pointEntryVec_comp_rename,
    pointExitVec_comp_rename, pointExitVec_comp_rename, whisker_exchange_assoc]
  rw [reassoc_of% root_comp_rename (pointExitVec .root t') (pointEntryVec .root t),
    pointEntryVec_comp_rename, reassoc_of% pointExitVec_comp_rename (T := T) (l := .root)]

end Modular

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding) [Fintype E] [DecidableEq E]
  [DecidableEq V] {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : PlaquetteCurves Γ P}
  {r : D}

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- **The matrix of a visit at a fusion vertex as an amplitude.** With the scalar of its turns and
its walk, the family of the visit has in the junctions of the points the conjugate of the matrix
of the visit, times the weights of the two ends. -/
theorem fusionVisitFamily_visitMatrix (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r)
    (ho : b.1 (Γ.edge r) = r) {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) {s u a c : M}
    {w : Walk (FusionVertex.leg Γ r (L.exitPoint x).1, true) (FusionVertex.leg Γ r x.1, true)}
    (hw : (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
      (L.visitSteps b x).filterMap Sum.getLeft?)
    (t : FusionVertex.Tree T s (FusionVertex.leg Γ r x.1, true) u a c)
    (t' : FusionVertex.Tree T s (FusionVertex.leg Γ r (L.exitPoint x).1, true) u a c) :
    star (turnFactor B s (L.visitSteps b x) * FusionVertex.walkScalar B s w *
        w.phase B (T.dual s)) •
      ((Modular.pointExitVec .root t' ≫ Modular.entryObj T s _ .root ◁
          Modular.pointEntryVec .root t ≫ (α_ _ _ _).inv) ≫
        (Modular.entryObj T s _ .root ⊗ Modular.exitObj T s _ .root) ◁
          splitting (FusionVertex.place T s t).1.2.2.2 ≫
        (Modular.fusionVisitFamily B s w).app (simpleObj T (FusionVertex.place T s t).1.1)
          (simpleObj T (FusionVertex.place T s t).1.2.1) ≫
        (((α_ _ _ _).hom ≫ Modular.entryObj T s _ .fst ◁
              adjointHom (Modular.pointEntryVec .fst t) ≫
            adjointHom (Modular.pointExitVec .fst t')) ⊗ₘ
          ((α_ _ _ _).hom ≫ Modular.entryObj T s _ .snd ◁
              adjointHom (Modular.pointEntryVec .snd t) ≫
            adjointHom (Modular.pointExitVec .snd t'))) ≫
        adjointHom (splitting (FusionVertex.place T s t').1.2.2.2)) =
      (Modular.fusionEntryWeight t *
        star (L.visitMatrix T B b s x (FusionVertex.place T s t') (FusionVertex.place T s t)) *
        Modular.fusionExitWeight t') •
          𝟙 (simpleObj T (FusionVertex.place T s t').1.2.2.1) := by
  rw [visitMatrix_place B hΓ hr ho hx (T.cupRev s) hw t t', star_mul', mul_smul,
    Modular.fusionVisitFamily_amplitude B w t t', smul_smul]
  congr 1
  simp only [star_mul']
  ring

end LatticeConjectures
