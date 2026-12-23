/-
The section of compatible pairs through final families.
-/
import Canon.Lemmas.InfinityCat.Monadicity.EndofunctorPowers
import Canon.Lemmas.InfinityCat.Monadicity.EndomorphismPairs
import Canon.Lemmas.InfinityCat.Monadicity.FinalSection

/-!
# Sections of the compatible pairs

A final pair `e` and a final vertex `t` give a final family of pairs in every degree.  Composition
over an interval that is inert sends such a family to one of the same kind, so in the section of
the relative nerve through these families the edges over inclusions of intervals have invertible
components.  Their images under a map of diagrams are coCartesian when the target has
quasicategories as values.

## Main definitions and results

* `InfinityCat.Monadicity.isCoCartesianEdge_section_nerveMapNat`: images of edges of a section.
* `InfinityCat.Monadicity.constPairs`: the constant families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

variable {C D S : SSet.{u}}

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}

/-- A map of diagrams into one with quasicategories as values sends an edge of a section to a
coCartesian edge when it sends the possible components to invertible edges. -/
theorem isCoCartesianEdge_section_nerveMapNat {σ : nerve I ⟶ relativeNerve F}
    (hσ : σ ≫ Export.relativeNerve.proj F = 𝟙 _) (z : ∀ i, (F.obj i) _⦋0⦌)
    (hv : ∀ X, σ.app _ (objVertex X) = (valueIncl F X).app _ (z X)) (α : F ⟶ G)
    (hG : ∀ i, Quasicategory (G.obj i)) {X Y : I} (f : X ⟶ Y)
    (hf : ∀ e : Edge ((F.map f).app _ (z X)) (z Y), IsInvertibleEdge (e.map (α.app Y))) :
    IsCoCartesianEdge (Export.relativeNerve.proj G)
      ((σ ≫ nerveMapNat α).app _ (homEdge f)) := by
  obtain ⟨e, he⟩ := exists_component_edge hσ z hv f
  refine isCoCartesianEdge_proj hG _ ?_
  let s : RelativeNerveSimplex F ⦋1⦌ := σ.app _ (homEdge f)
  have hc : s.chain.obj (Fin.last 1) = Y :=
    congrArg (fun c : ComposableArrows I 1 => c.obj (Fin.last 1))
      (simplexAt_chain σ hσ (homEdge f))
  refine SSet.JoyalHorn.nonempty_invStruct_of_edge_eq
    (e := (e.map (α.app Y)).map (G.map (eqToHom hc.symm))) ?_
    (haveI := hG (s.chain.obj (Fin.last 1));
      IsInvertibleEdge.nonempty_invStruct ((hf e).map (G.map (eqToHom hc.symm))))
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (α.naturality (eqToHom hc.symm)) _) e.edge).symm.trans ?_
  refine (congrArg ((α.app _).app _) ((congrArg ((F.map (eqToHom hc.symm)).app _) he.symm).trans
    (map_eqToHom_lastValue s _ hc.symm))).trans ?_
  exact (congrArg ((α.app _).app _) (map_eqToHom_heq F rfl _).eq).trans
    (map_eqToHom_heq G rfl _).eq.symm

/-- An edge of families of endofunctors with invertible entries is invertible. -/
theorem isInvertibleEdge_endofunctorPower {n : ℕ} {U V : (endofunctorPower C n) _⦋0⦌}
    (e : Edge U V) (h : ∀ i, IsInvertibleEdge (e.map (endofunctorPowerEntry C i))) :
    IsInvertibleEdge e := by
  choose g g' hg hg' using h
  obtain ⟨r⟩ : Nonempty (∀ i, Edge.CompStruct (e.map (endofunctorPowerEntry C i)) (g i)
      (Edge.id _)) := ⟨fun i => (hg i).some⟩
  obtain ⟨l⟩ : Nonempty (∀ i, Edge.CompStruct (g' i) (e.map (endofunctorPowerEntry C i))
      (Edge.id _)) := ⟨fun i => (hg' i).some⟩
  refine ⟨Edge.mk (fun i => (g i).edge) (funext fun i => (g i).src_eq)
      (funext fun i => (g i).tgt_eq),
    Edge.mk (fun i => (g' i).edge) (funext fun i => (g' i).src_eq)
      (funext fun i => (g' i).tgt_eq), ⟨?_⟩, ⟨?_⟩⟩
  · exact Edge.CompStruct.mk (fun i => (r i).simplex) (funext fun i => (r i).d₂)
      (funext fun i => (r i).d₀) (funext fun i => (r i).d₁)
  · exact Edge.CompStruct.mk (fun i => (l i).simplex) (funext fun i => (l i).d₂)
      (funext fun i => (l i).d₀) (funext fun i => (l i).d₁)

section Pairs

variable {p : S ⟶ (ihom D).obj C} (e : (compatiblePairs p : SSet.{u}) _⦋0⦌) (t : S _⦋0⦌)

/-- The family of `n` copies of a pair, marked by a vertex. -/
def constPairs (n : ℕ) : (pairPower p n : SSet.{u}) _⦋0⦌ :=
  ⟨(fun _ => e.1.1, (fun _ => e.1.2, t)), fun _ => e.2⟩

/-- The constant families at a final pair and a final vertex are final. -/
theorem isStronglyFinal_constPairs (he : IsStronglyFinal e) (ht : IsStronglyFinal t) (n : ℕ) :
    IsStronglyFinal (constPairs e t n) :=
  isStronglyFinal_pairPower _ (fun _ => he) ht

/-- A vertex of the families with all pairs equal to `e` is final, if its marked entry is. -/
theorem isStronglyFinal_pairPower_of_entries (he : IsStronglyFinal e) {n : ℕ}
    (z : (pairPower p n : SSet.{u}) _⦋0⦌) (hz : ∀ i, (z.1.1 i, z.1.2.1 i) = e.1)
    (ht : IsStronglyFinal z.1.2.2) : IsStronglyFinal z :=
  isStronglyFinal_pairPower z (fun i => (Subtype.ext (hz i) :
    (pairPowerEntry p i).app _ z = e) ▸ he) ht

/-- The entries of a constant family over an inclusion of an interval are constant. -/
theorem barMap_const {M : Type*} [Monoid M] (x : M) {m n : ℕ}
    (φ : Fin (m + 1) →o Fin (n + 1)) (hφ : ∀ i, (φ i : ℕ) = (φ 0 : ℕ) + i) (i : Fin m) :
    MonoidNerve.barMap φ (fun _ : Fin n => x) i = x := by
  have h₁ := hφ i.castSucc
  have h₂ := hφ i.succ
  have h₃ := (φ i.succ).isLt
  simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  rw [MonoidNerve.barMap, h₂, ← add_assoc, ← h₁]
  exact MonoidNerve.segProd_succ (fun _ : Fin n => x) _ (by omega)

/-- An edge between families whose pairs are all a final pair has invertible endofunctors. -/
theorem isInvertibleEdge_entries (he : IsStronglyFinal e) {n : ℕ}
    {z w : (pairPower p n : SSet.{u}) _⦋0⦌} (hz : ∀ i, (z.1.1 i, z.1.2.1 i) = e.1)
    (hw : ∀ i, (w.1.1 i, w.1.2.1 i) = e.1) (ε : Edge z w) :
    IsInvertibleEdge (ε.map ((pairPower p n).ι ≫ fst _ _)) := by
  refine isInvertibleEdge_endofunctorPower _ fun i => ?_
  have hf : ∀ y : (pairPower p n : SSet.{u}) _⦋0⦌, (y.1.1 i, y.1.2.1 i) = e.1 →
      IsStronglyFinal ((pairPowerEntry p i).app _ y) := fun y hy =>
    (Subtype.ext hy : (pairPowerEntry p i).app _ y = e) ▸ he
  exact ((hf z (hz i)).isInvertibleEdge (hf w (hw i)) (ε.map (pairPowerEntry p i))).map
    ((compatiblePairs p).ι ≫ fst _ _)

/-- The image of a constant family along an inclusion of an interval that keeps the last vertex
has the given marked entry. -/
theorem constPairs_map_marked {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1))
    (hφ : φ (Fin.last m) = Fin.last n) :
    ((pairPowerMap p φ).app _ (constPairs e t n)).1.2.2 = t := by
  change (MonoidNerve.segProd (M := EndofunctorSimplex S (op ⦋0⦌)) (fun _ : Fin n => e.1.2) (φ (Fin.last m)) n).eval t = t
  rw [hφ, Fin.val_last]
  exact congrArg (EndofunctorSimplex.eval · t)
    (MonoidNerve.segProd_self (M := EndofunctorSimplex S (op ⦋0⦌)) _ n)

/-- The image of a constant final family along an inclusion of an interval that keeps the last
vertex is final. -/
theorem isStronglyFinal_map_constPairs (he : IsStronglyFinal e) (ht : IsStronglyFinal t)
    {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) (hφ : ∀ i, (φ i : ℕ) = (φ 0 : ℕ) + i)
    (hl : φ (Fin.last m) = Fin.last n) :
    IsStronglyFinal ((pairPowerMap p φ).app _ (constPairs e t n)) :=
  isStronglyFinal_pairPower_of_entries e he _
    (fun i => Prod.ext (barMap_const (M := EndofunctorSimplex C (op ⦋0⦌)) e.1.1 φ hφ i) (barMap_const (M := EndofunctorSimplex S (op ⦋0⦌)) e.1.2 φ hφ i))
    ((constPairs_map_marked e t φ hl).symm ▸ ht)

end Pairs

end InfinityCat.Monadicity
