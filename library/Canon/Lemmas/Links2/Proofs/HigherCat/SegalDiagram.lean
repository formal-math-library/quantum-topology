/-
Segal diagrams of bisimplicial spaces and symmetric monoidal double Segal spaces.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaDiagram
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Published2.SegalGamma.MonoidalUple

/-!
# Segal diagrams over Segal's category

A diagram `A` of bisimplicial spaces over Segal's category `Γ` is a Segal diagram in the sense of
`HigherCat.GammaFibred.IsSegalDiagram` exactly when it is a symmetric monoidal double Segal space in
the official sense, `Published2.SegalGamma.IsSymmetricMonoidalUple` (`isSegalDiagram_iff`).  The
first notion asks the Segal condition of the columns at `⟨1⟩` only; at the other `⟨m⟩` it follows,
because they are products (`isSegalSpace_of_pi`).
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace Published2.Links.HigherCat

/-- A simplicial space with Kan levels that is levelwise equivalent to a finite product of copies of
a Segal space is a Segal space. -/
theorem isSegalSpace_of_pi {ι : Type} [Finite ι] {Z Y : SimplicialObject SSet.{u}} (ρ : ι → (Z ⟶ Y))
    (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) (hY : IsSegalSpace Y)
    (h : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β => (ρ β).app (op ⦋m⦌))) : IsSegalSpace Z := by
  refine ⟨hZ, fun m n => ?_⟩
  have hK := hY.1
  have w : Z.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op ≫
        Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
      Z.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op ≫
        Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    refine congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋m + n⦌ => Z.map t.op) ?_
    ext i
    simp [SimplexCategory.subinterval]
    exact (Nat.zero_add m).symm
  refine .of_isWeakEquivalence_lift w ?_
  have e := isWeakEquivalence_pi_lift_hoPullback_map (fun β => (ρ β).app (op ⦋m⦌))
    (fun β => (ρ β).app (op ⦋n⦌)) (fun β => (ρ β).app (op ⦋0⦌)) (fun β => (ρ β).naturality _)
    (fun β => (ρ β).naturality _) (h m) (h n) (h 0)
    (a := Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (b := Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
  have hc : IsWeakEquivalence (Pi.lift (fun β => (ρ β).app (op ⦋m + n⦌)) ≫
      Limits.Pi.map fun _ => hoPullback.lift (hY.2 m n).w) :=
    (h (m + n)).comp <| by
      have := kanComplex_hoPullback (Y.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
      exact isWeakEquivalence_pi_map fun _ => (hY.2 m n).isWeakEquivalence_lift
  refine IsWeakEquivalence.of_comp_right e ?_
  convert hc using 1
  refine Limits.Pi.hom_ext _ _ fun β => ?_
  rw [Category.assoc, Pi.lift_π, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc,
    hoPullback.lift_map, hoPullback.comp_lift]
  exact hoPullback.lift_congr _ ((ρ β).naturality _) ((ρ β).naturality _)

/-- A bisimplicial space as a 2-uple simplicial space. -/
def ofRows : SimplicialObject (SimplicialObject SSet.{u}) ⥤ NUpleSimplicialSpace.{u} 2 :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
    (Functor.prod' (CategoryTheory.Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op
      (CategoryTheory.Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op)

/-- The second direction of the 2-uple simplicial space of `Y` is a row of `Y`. -/
def sliceOneIso (Y : SimplicialObject (SimplicialObject SSet.{u})) (k : Fin 2 → SimplexCategory) :
    (ofRows.obj Y).slice 1 k ≅ Y.obj (op (k 0)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (Y.map (𝟙 (op (k 0)))).app a ≫ (Y.obj (op (k 0))).map f = _
    rw [Y.map_id]
    exact Category.id_comp _

/-- The first direction of the 2-uple simplicial space of `Y` is a column of `Y`. -/
def sliceZeroIso (Y : SimplicialObject (SimplicialObject SSet.{u})) (k : Fin 2 → SimplexCategory) :
    (ofRows.obj Y).slice 0 k ≅ Y ⋙ (evaluation _ _).obj (op (k 1)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (Y.map f).app (op (k 1)) ≫ (Y.obj b).map (𝟙 (op (k 1))) = _
    rw [(Y.obj b).map_id]
    exact Category.comp_id _

/-- A bisimplicial space is a double Segal space when its rows and its columns are Segal spaces. -/
theorem isNUpleSegal_ofRows_iff (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    IsNUpleSegal (ofRows.obj Y) ↔ (∀ a, IsSegalSpace (Y.obj a)) ∧
      ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b) := by
  refine ⟨fun h => ⟨fun a => (h 1 fun _ => a.unop).of_iso (sliceOneIso Y _),
    fun b => (h 0 fun _ => b.unop).of_iso (sliceZeroIso Y _)⟩, fun h i k => ?_⟩
  fin_cases i
  exacts [(h.2 _).of_iso (sliceZeroIso Y k).symm, (h.1 _).of_iso (sliceOneIso Y k).symm]

/-- **A Segal diagram of bisimplicial spaces is a symmetric monoidal double Segal space.** -/
theorem isSegalDiagram_iff (A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})) :
    GammaFibred.IsSegalDiagram A ↔ SegalGamma.IsSymmetricMonoidalUple (A ⋙ ofRows) := by
  constructor
  · intro h
    refine ⟨fun m => (isNUpleSegal_ofRows_iff _).2 ⟨h.row m, fun b => ?_⟩,
      fun m k => h.segal m (op (k.unop 0)) (op (k.unop 1))⟩
    exact isSegalSpace_of_pi (fun β : Fin m => Functor.whiskerRight
      (A.map (SegalGamma.segalMorphism m β)) ((evaluation _ _).obj b))
      (fun a => (h.row m (op ⦋a⦌)).1 b.unop.len) (h.column b) fun a => h.segal m (op ⦋a⦌) b
  · intro h
    exact ⟨fun m => ((isNUpleSegal_ofRows_iff _).1 (h.1 m)).1,
      ((isNUpleSegal_ofRows_iff _).1 (h.1 (1 : ℕ))).2,
      fun m a b => h.2 m (op ![a.unop, b.unop])⟩

end Published2.Links.HigherCat
