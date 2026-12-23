import Canon.InfinityCat.NDelta
import Canon.Lemmas.InfinityCat.Proofs.BipointedCofinal
import Canon.Lemmas.InfinityCat.Proofs.SmallFinalCofinal
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-!
# Diagrams of cuts are cofinal

Let `w` be a simplicial object of a category `K`, indexed by `Δ¹`, such that for every object
`a` there is a finite set `P` with the arrows from `a` to the value at `⦋k⦌` the maps from `P` to
the cuts of `⦋k⦌`, naturally in `k`.  Then every category of structured arrows is that of the
cuts under a bipointed finite set, so `w` is cofinal.  In this form relative tensor products
over a commutative algebra are computed by bar constructions (Lurie, *Higher algebra*, proof of
Theorem 4.5.2.1).

## Main results

* `InfinityCat.isCofinal_nerveMap_of_cutPoints`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace InfinityCat

variable {K : Type u} [Category.{0} K]

namespace BipointedFin

variable {P : Type} {n k : ℕ} (eP : P ≃ Fin n)

/-- A map of points to cuts, extended to the marked points. -/
def extendMarked (c : P → Fin (k + 2)) : (⟨n⟩ : BipointedFin) ⟶ ⟨k⟩ where
  toFun := Fin.cases 0 (Fin.lastCases (Fin.last _) fun i ↦ c (eP.symm i))
  map_zero := Fin.cases_zero
  map_last := by
    change Fin.cases 0 (Fin.lastCases (Fin.last (k + 1)) fun i ↦ c (eP.symm i)) (Fin.last n).succ =
      Fin.last (k + 1)
    rw [Fin.cases_succ, Fin.lastCases_last]

/-- A map of bipointed sets is given by its values at the unmarked points. -/
theorem extendMarked_bijective : Function.Bijective (extendMarked (k := k) eP) := by
  refine ⟨fun c c' h ↦ funext fun p ↦ ?_, fun g ↦ ⟨fun p ↦ g.toFun (eP p).castSucc.succ, ?_⟩⟩
  · have := congrFun (congrArg Hom.toFun h) (eP p).castSucc.succ
    simpa [extendMarked] using this
  · refine hom_ext (funext fun x ↦ ?_)
    induction x using Fin.cases with
    | zero => exact g.map_zero.symm
    | succ x =>
      induction x using Fin.lastCases with
      | last =>
        simp only [extendMarked, Fin.cases_succ, Fin.lastCases_last]
        exact g.map_last.symm
      | cast i => simp [extendMarked]

/-- Extending to the marked points commutes with the cuts. -/
theorem extendMarked_comp {l : ℕ} (f : ⦋l⦌ ⟶ ⦋k⦌) (c : P → Fin (k + 2)) :
    (extendMarked eP c : (⟨n⟩ : BipointedFin) ⟶ cuts.obj (op ⦋k⦌)) ≫ cuts.map f.op =
      extendMarked eP fun p ↦ SimplexCategory.II.map' f.toOrderHom (c p) := by
  refine hom_ext (funext fun x ↦ ?_)
  change SimplexCategory.II.map' f.toOrderHom ((extendMarked eP c).toFun x) = _
  induction x using Fin.cases with
  | zero => exact SimplexCategory.II.map'_zero _
  | succ x =>
    induction x using Fin.lastCases with
    | last =>
      simp only [extendMarked, Fin.cases_succ, Fin.lastCases_last]
      exact SimplexCategory.II.map'_last _
    | cast i => simp [extendMarked]

end BipointedFin

/-- **A diagram whose structured arrows are maps of finite sets to cuts is cofinal.** -/
theorem isCofinal_nerveMap_of_cutPoints [Small.{0} K] (w : (DeltaN.{u} 1)ᵒᵖ ⥤ K)
    (h : ∀ a : K, ∃ (P : Type) (_ : Finite P)
      (e : ∀ X : (DeltaN.{u} 1)ᵒᵖ, (a ⟶ w.obj X) ≃ (P → Fin ((X.unop.shape 0).len + 2))),
      ∀ {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) (g : a ⟶ w.obj X) (p : P),
        e Y (g ≫ w.map f) p = SimplexCategory.II.map' (f.unop 0).toOrderHom (e X g p)) :
    IsCofinal (nerveMap w) := by
  let F : (DeltaN.{u} 1)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
    { obj := fun X ↦ op (X.unop.shape 0), map := fun f ↦ (f.unop 0).op }
  let G : SimplexCategoryᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ :=
    { obj := fun a ↦ op (DeltaN.of fun _ ↦ a.unop)
      map := fun f ↦ (show DeltaN.of (fun _ ↦ _) ⟶ DeltaN.of (fun _ ↦ _) from
        fun _ ↦ f.unop).op }
  have hobj : ∀ X : (DeltaN.{u} 1)ᵒᵖ, G.obj (F.obj X) = X := fun X ↦
    unop_injective (ULift.ext _ _ (funext fun i ↦ by obtain rfl := Subsingleton.elim i 0; rfl))
  have hFG : F ⋙ G = 𝟭 _ := by
    refine CategoryTheory.Functor.hext hobj fun X Y f ↦ ?_
    obtain ⟨a, rfl⟩ : ∃ a, X = G.obj a := ⟨F.obj X, (hobj X).symm⟩
    obtain ⟨c, rfl⟩ : ∃ c, Y = G.obj c := ⟨F.obj Y, (hobj Y).symm⟩
    refine heq_of_eq (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    obtain rfl := Subsingleton.elim i 0
    rfl
  have key : w = F ⋙ G ⋙ w := by rw [← Functor.assoc, hFG, Functor.id_comp]
  rw [key]
  refine isCofinal_nerveMap_of_structuredArrow F G hFG rfl (G ⋙ w) fun a ↦ ?_
  obtain ⟨P, hP, e, he⟩ := h a
  obtain ⟨n, ⟨eP⟩⟩ := Finite.exists_equiv_fin P
  let Φ : StructuredArrow a (G ⋙ w) ⥤
      StructuredArrow (⟨n⟩ : BipointedFin) BipointedFin.cuts :=
    { obj := fun s ↦ StructuredArrow.mk (Y := s.right)
        (BipointedFin.extendMarked eP (e (G.obj s.right) s.hom) :
          (⟨n⟩ : BipointedFin) ⟶ BipointedFin.cuts.obj s.right)
      map := fun {s t} g ↦ StructuredArrow.homMk g.right (by
        refine (BipointedFin.extendMarked_comp eP g.right.unop _).trans ?_
        refine congrArg (BipointedFin.extendMarked eP) (funext fun p ↦ ?_)
        exact (he (G.map g.right) s.hom p).symm.trans
          (congrFun (congrArg (e _) (StructuredArrow.w g)) p)) }
  have : Φ.Faithful :=
    ⟨fun {s t} g g' hg ↦ StructuredArrow.ext _ _ ((congrArg (fun φ ↦ φ.right) hg :))⟩
  have : Φ.Full := ⟨fun {s t} g ↦ ⟨StructuredArrow.homMk g.right ((e _).injective
    ((BipointedFin.extendMarked_bijective eP).1 ((congrArg (BipointedFin.extendMarked eP)
      (funext fun p ↦ he (G.map g.right) s.hom p)).trans
        ((BipointedFin.extendMarked_comp eP g.right.unop _).symm.trans
          (StructuredArrow.w g))))), StructuredArrow.ext _ _ rfl⟩⟩
  have : Φ.EssSurj := ⟨fun t ↦ by
    obtain ⟨c, hc⟩ := (BipointedFin.extendMarked_bijective (k := t.right.unop.len) eP).2 t.hom
    let g : a ⟶ (G ⋙ w).obj t.right := (e (G.obj t.right)).symm (fun p ↦ c p)
    refine ⟨StructuredArrow.mk (Y := t.right) g, ⟨?_⟩⟩
    refine StructuredArrow.isoMk (Iso.refl _) ?_
    refine (congrArg (· ≫ BipointedFin.cuts.map (𝟙 t.right)) ?_).trans
      ((congrArg (_ ≫ ·) (BipointedFin.cuts.map_id t.right)).trans
        ((Category.comp_id _).trans rfl))
    exact (congrArg (BipointedFin.extendMarked eP) ((e (G.obj t.right)).apply_symm_apply _)).trans hc⟩
  have : Φ.IsEquivalence := {}
  exact Canon.isWeakEquivalence_terminalFrom_nerve_of_isEquivalence Φ
    (BipointedFin.isWeakEquivalence_nerve_structuredArrow_cuts _)

end InfinityCat
