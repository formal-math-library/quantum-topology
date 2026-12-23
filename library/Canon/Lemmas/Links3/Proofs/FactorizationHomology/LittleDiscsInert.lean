import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.RectilinearFamily

/-!
# Inert edges of little discs

A rectilinear embedding of the disc in itself can be widened to the identity.  So a morphism of
families of discs over an inert map of pointed sets is joined by a path to one all of whose
components are identities, and every edge of the `∞`-operad of little discs over an inert map is
coCartesian.

## Main results

* `Published3.Links.LittleDiscsInert.isCoCartesianEdge_edge_of_path`: coCartesian edges of an
  operadic nerve are invariant under paths of morphisms.
* `Published3.Links.LittleDiscsInert.isInertEdgeOver_iff`: the inert edges of little discs.
-/

noncomputable section

open CategoryTheory Simplicial InfinityCat InfinityCat.OperadicNerve

namespace Published3.Links.LittleDiscsInert

universe u

section General

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- Along a path of morphisms of families coCartesian edges pass from one end to the other. -/
theorem isCoCartesianEdge_edge_of_path {X Y : Fam U hC} {e h : X ⟶ Y} (γ : Path e h)
    (hh : IsCoCartesianEdge (proj U hC) (edge h)) : IsCoCartesianEdge (proj U hC) (edge e) := by
  have hq : SSet.InnerFibration (proj U hC) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  rw [← δ_one_homotopy γ]
  refine IsCoCartesianEdge.comp_triangle hq (homotopy γ) (by rwa [δ_two_homotopy]) ?_
  rw [δ_zero_homotopy, ← σ_zero_vertex]
  exact isCoCartesianEdge_σ_zero hq _

/-- An object is the disjoint union of itself. -/
theorem isDisjointUnion_id {ι : Type} [Unique ι] (S : C) :
    IsDisjointUnion U (fun _ : ι => S) S fun _ => 𝟙 S := by
  refine ⟨fun _ => ?_, fun i j h => absurd (Subsingleton.elim i j) h, ?_, fun Z => ?_,
    fun Z f _ _ => ⟨f default, fun i => ?_⟩⟩
  · rw [U.map_id]
    exact Function.injective_id
  · rw [Set.iUnion_const, U.map_id]
    exact Set.range_id
  · simp only [Category.id_comp]
    exact Function.LeftInverse.isEmbedding (f := fun g : ι → (S ⟶ Z) => g default) (fun _ => rfl)
      (continuous_apply _) (continuous_pi fun _ => continuous_id)
  · rw [Unique.eq_default i, Category.id_comp]

end General

variable {n : ℕ}

/-- A rectilinear embedding of the disc in itself on its way to the identity. -/
def widen (d : Operad.LittleDisk (EuclideanSpace ℝ (Fin n))) (t : unitInterval) :
    Operad.LittleDisk (EuclideanSpace ℝ (Fin n)) where
  radius := (1 - t) * d.radius + t
  centre := (1 - t : ℝ) • d.centre
  radius_pos := by
    have h0 := t.2.1
    have h1 := t.2.2
    have := d.radius_pos
    rcases h1.lt_or_eq with h | h
    · nlinarith
    · rw [h]; norm_num
  radius_add_norm_le := by
    have h1 : (0 : ℝ) ≤ 1 - t := by linarith [t.2.2]
    have := d.radius_add_norm_le
    rw [norm_smul, Real.norm_of_nonneg h1]
    nlinarith
  radius_eq_one h := by rw [d.radius_eq_one h]; ring

/-- A component of a morphism of families of discs, with its disc on its way to the whole disc. -/
def widenComponent {X Y : LittleDiscs n} {i : Fin X.1} (c : Fam.Component X Y i)
    (t : unitInterval) : Fam.Component X Y i :=
  Sum.map id (Sigma.map id fun _ d => widen d t) c

/-- A widened disc stays in the same disc of the target. -/
theorem elim_widenComponent {X Y : LittleDiscs n} {i : Fin X.1} (c : Fam.Component X Y i)
    (t : unitInterval) :
    Sum.elim (fun _ => none) (fun p => some p.1) (widenComponent c t) =
      Sum.elim (fun _ => none) (fun p => some p.1) c := by
  rcases c with c | p <;> rfl

/-- A morphism of families of discs over an inert map, with its discs on their way to the whole
disc. -/
def widenHom {X Y : LittleDiscs n} (F : X ⟶ Y)
    (hF : ∀ i i' j, Fam.Hom.index F i = some j → Fam.Hom.index F i' = some j → i = i')
    (t : unitInterval) : X ⟶ Y :=
  have h {i : Fin X.1} {j : Fin Y.1} {d : X.2 i ⟶ Y.2 j}
      (h : widenComponent (F.1 i) t = .inr ⟨j, d⟩) : Fam.Hom.index F i = some j :=
    (elim_widenComponent (F.1 i) t).symm.trans (congrArg _ h)
  ⟨fun i => widenComponent (F.1 i) t, fun _ _ d _ => RectilinearFamily.injective_map d,
    fun i i' j _ _ hii' hi hi' => absurd (hF i i' j (h hi) (h hi')) hii'⟩

/-- The path of morphisms that widens the discs. -/
def widenPath {X Y : LittleDiscs n} (F : X ⟶ Y)
    (hF : ∀ i i' j, Fam.Hom.index F i = some j → Fam.Hom.index F i' = some j → i = i') :
    Path F (widenHom F hF 1) where
  toFun := widenHom F hF
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    unfold widenComponent
    rcases F.1 i with c | ⟨j, d⟩
    · exact continuous_const
    · refine continuous_inr.comp (continuous_sigmaMk.comp (continuous_induced_rng.2 ?_))
      show Continuous fun t : unitInterval => ((1 - t) * d.radius + t, (1 - t : ℝ) • d.centre)
      fun_prop
  source' := by
    refine Subtype.ext (funext fun i => ?_)
    change widenComponent (F.1 i) 0 = F.1 i
    unfold widenComponent
    rcases F.1 i with c | ⟨j, d⟩
    · rfl
    · exact congrArg (fun e : X.2 i ⟶ Y.2 j => Sum.inr (⟨j, e⟩ : Σ j : Fin Y.1, (X.2 i ⟶ Y.2 j)))
        (Operad.LittleDisk.ext (by simp [widen]) (by simp [widen]))
  target' := rfl

/-- The edge of a morphism of families of discs over an inert map is coCartesian. -/
theorem isCoCartesianEdge_edge {X Y : LittleDiscs n} (F : X ⟶ Y)
    (hF : ∀ j, ∃! i, Fam.Hom.index F i = some j) :
    IsCoCartesianEdge (littleDiscsProj n) (edge F) := by
  have hF' : ∀ i i' j, Fam.Hom.index F i = some j → Fam.Hom.index F i' = some j → i = i' :=
    fun i i' j hi hi' => (hF j).unique hi hi'
  refine isCoCartesianEdge_edge_of_path (widenPath F hF') ?_
  have hi (i) : Fam.Hom.index (widenHom F hF' 1) i = Fam.Hom.index F i :=
    elim_widenComponent (F.1 i) 1
  refine isCoCartesianEdge_edge_of_isDisjointUnion _ (fun j i => 𝟙 (X.2 i)) (fun j i => ?_)
    fun j => ?_
  · obtain ⟨d, hd⟩ := Fam.Hom.exists_of_index_eq_some F ((hi i.1).symm.trans i.2)
    refine (congrArg (widenComponent · 1) hd).trans ?_
    exact congrArg (fun e : X.2 i ⟶ Y.2 j => Sum.inr (⟨j, e⟩ : Σ j : Fin Y.1, (X.2 i ⟶ Y.2 j)))
      (Operad.LittleDisk.ext (by simp [widen]; rfl) (by simp [widen]; rfl))
  · obtain ⟨i₀, h₀, h⟩ := hF j
    have : Unique {i : Fin X.1 // Fam.Hom.index (widenHom F hF' 1) i = some j} :=
      ⟨⟨⟨i₀, (hi i₀).trans h₀⟩⟩, fun i => Subtype.ext (h i.1 ((hi i.1).symm.trans i.2))⟩
    exact isDisjointUnion_id _

/-- **Inert edges of little discs.** Every edge of the `∞`-operad of little discs over an inert map
of pointed sets is coCartesian, so it is inert. -/
theorem isInertEdgeOver_iff (e : (littleDiscsOperad n) _⦋1⦌) :
    IsInertEdgeOver (littleDiscsProj n) e ↔ NFin.IsInertEdge ((littleDiscsProj n).app _ e) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq e
  exact isCoCartesianEdge_edge F ((congrArg NFin.IsInertEdge (proj_app_edge F)).mp h)

end Published3.Links.LittleDiscsInert
