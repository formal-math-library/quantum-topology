import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# The multiplications of the powers of an algebra

For a semifree algebra `R` the tuple `(R, …, R)` consists of copies of the algebra as a module over
itself.  Along a pointed map of positions and a map of algebras there is exactly one map of these
tuples, at every level of the forms, that sends the generators to the generator: the product of
the inputs over each fibre.  These maps compose.

## Main definitions and results

* `LanglandsSpectral.UnitPower.tuple R p`: the tuple.
* `LanglandsSpectral.UnitPower.levelHom σ γ`: the map, with `toFun_levelHom`.
* `LanglandsSpectral.UnitPower.levelHom_comp`: it composes.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry DerivedGeometry.Koszul InfinityCat

noncomputable section

namespace LanglandsSpectral.UnitPower

variable {k : Type u} [CommRing k] {R S T : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {p q r : ℕ} {n n' n'' : SimplexCategoryᵒᵖ}

/-- The tuple `(R, …, R)` of `p` copies of the algebra as a module over itself. -/
abbrev tuple (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) (p : ℕ) : SemifreeTuple k :=
  ⟨R, FinPtd.of p, fun _ => SemifreeModule.unit R.1.obj⟩

/-- The generator at a position of a level. -/
def gen (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) (p : ℕ) (n : SimplexCategoryᵒᵖ)
    (a : Fin p) : (((tuple R p).level n).obj a).Homog :=
  ((tuple R p).levelModule n a).gen PUnit.unit

/-- The generators are cycles. -/
theorem d_gen (a : Fin p) :
    (((tuple R p).level n).obj a).d (gen R p n a).val = 0 :=
  (SemifreeModule.d_gen ((tuple R p).levelModule n a) PUnit.unit).trans
    (Finsupp.ext fun _ => _root_.map_zero ((constIncl R.1).app n).hom.toAlgHom)

variable (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n')
  (γ : FinPtd.of.{u} p ⟶ FinPtd.of q)

/-- A multilinear map that sends the generators to the generator exists. -/
theorem exists_map (j : Fin q) :
    ∃ g : MultilinearMap σ.hom (fun a => (((tuple R p).level n).obj a)) (fibre γ j)
        (((tuple S q).level n').obj j),
      ∀ i : Gens ((tuple R p).levelModule n) (fibre γ j),
        g.toFun (genTuple i) = (gen S q n' j).val := by
  refine exists_multilinearMap (M := (tuple R p).levelModule n) σ.hom (fibre γ j)
    (((tuple S q).level n').obj j) (fun _ => (gen S q n' j).val) (fun i => ?_) fun f hf hfw i => ?_
  · have e : ∑ a : fibre γ j, ((tuple R p).levelModule n a.1).degree (i a) =
        (gen S q n' j).degree := Finset.sum_eq_zero fun a _ => rfl
    exact e.symm ▸ (gen S q n' j).mem
  · refine (d_gen j).trans (Finset.sum_eq_zero fun a ha => ?_).symm
    refine (congrArg _ ?_).trans (smul_zero _)
    have hb : (genTuple i a).boundary = ⟨(genTuple i a).degree - 1, 0, zero_mem _⟩ := by
      refine DGModule.Homog.ext rfl ?_
      show _ = (0 : ((((tuple R p).level n).obj a)).carrier)
      rw [genTuple_of_mem i ha]
      exact d_gen a
    rw [hb]
    have h := hf.map_add ha (genTuple i) (n := (genTuple i a).degree - 1) 0 0 (zero_mem _)
      (zero_mem _)
    simpa using h

/-- The product of the inputs over each fibre, after the map of algebras. -/
def levelHom : (tuple R p).level n ⟶ (tuple S q).level n' where
  algHom := σ
  indexHom := γ
  maps j := Classical.choose (exists_map σ γ j)

/-- The product sends generators to the generator. -/
theorem toFun_levelHom (j : Fin q) (i : Gens ((tuple R p).levelModule n) (fibre γ j)) :
    ((levelHom σ γ).maps j).toFun (genTuple i) = (gen S q n' j).val :=
  Classical.choose_spec (exists_map σ γ j) i

/-- A map that sends generators to the generators is the product. -/
theorem eq_levelHom {F : (tuple R p).level n ⟶ (tuple S q).level n'} (hA : F.algHom = σ)
    (hI : F.indexHom = γ)
    (h : ∀ (j : Fin q) (i : Gens ((tuple R p).levelModule n) (fibre F.indexHom j)),
      (F.maps j).toFun (genTuple i) = (gen S q n' j).val) : F = levelHom σ γ := by
  refine SemifreeTuple.hom_ext_gen (tuple R p) hA hI fun j i => (h j i).trans ?_
  subst hI
  exact (toFun_levelHom σ _ j i).symm

/-- The product along identities is the identity. -/
theorem levelHom_id : levelHom (𝟙 ((tensorForms R.1).obj n)) (𝟙 (FinPtd.of.{u} p)) =
    𝟙 ((tuple R p).level n) := by
  refine (eq_levelHom (F := 𝟙 ((tuple R p).level n)) _ _ rfl rfl fun j i => ?_).symm
  show (genTuple i j).val = _
  refine (congrArg DGModule.Homog.val (genTuple_of_mem i ?_)).trans rfl
  exact mem_fibre.2 rfl

/-- Products compose. -/
theorem levelHom_comp (τ : (tensorForms S.1).obj n' ⟶ (tensorForms T.1).obj n'')
    (δ : FinPtd.of.{u} q ⟶ FinPtd.of r) :
    levelHom σ γ ≫ levelHom τ δ = levelHom (σ ≫ τ) (γ ≫ δ) := by
  refine eq_levelHom _ _ rfl rfl fun l i => ?_
  change ((crossing _ _ _).negOnePow : ℤ) •
    ((levelHom τ δ).maps l).toFun (MultilinearMap.values (levelHom σ γ).maps (genTuple i)) = _
  have hdeg : ∀ a, (genTuple i a).degree = 0 := fun a => by
    unfold genTuple
    split <;> rfl
  have hc : ∀ (α : Fin p → Option (Fin q)) (U : Finset (Fin p)),
      crossing α U (fun a => (genTuple i a).degree) = 0 := fun α U =>
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hdeg]
  refine Eq.trans (congrArg (fun z : ℤ => (z.negOnePow : ℤ) • _) (hc _ _)) ?_
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  refine Eq.trans (((levelHom τ δ).maps l).congr' fun j hj => ?_)
    (toFun_levelHom τ δ l fun _ => PUnit.unit)
  refine Eq.trans ?_ (genTuple_of_mem (M := (tuple S q).levelModule n')
    (fun _ : fibre δ l => PUnit.unit) hj).symm
  refine DGModule.Homog.ext (show (∑ a ∈ fibre γ j, (genTuple i a).degree) = 0 from
    Finset.sum_eq_zero fun a _ => hdeg a) ?_
  show ((levelHom σ γ).maps j).toFun (genTuple i) = _
  have hsub : ∀ a ∈ fibre γ j, a ∈ fibre (γ ≫ δ : FinPtd.of.{u} p ⟶ FinPtd.of r) l := fun a ha =>
    ((isPreimage_fibre γ δ l) a).2 ⟨j, hj, mem_fibre.1 ha⟩
  refine Eq.trans (((levelHom σ γ).maps j).congr' fun a ha => ?_)
    (toFun_levelHom σ γ j fun _ => PUnit.unit)
  exact (genTuple_of_mem i (hsub a ha)).trans (genTuple_of_mem (M := (tuple R p).levelModule n)
    (fun _ : fibre γ j => PUnit.unit) ha).symm

/-- Restrictions along maps of simplices are products. -/
theorem levelMap_eq_levelHom (f : n ⟶ n') :
    (tuple R p).levelMap f = levelHom ((tensorForms R.1).map f) (𝟙 _) := by
  refine eq_levelHom _ _ rfl rfl fun j i => ?_
  have hj : j ∈ fibre ((tuple R p).levelMap f).indexHom j := mem_fibre.2 rfl
  show (tuple R p).restrict f j (genTuple i j).val = _
  rw [genTuple_of_mem i hj]
  refine Finsupp.mapRange_single (hf := _root_.map_zero _) .. |>.trans ?_
  exact congrArg (Finsupp.single PUnit.unit) (_root_.map_one ((tensorForms R.1).map f).hom.toAlgHom)

end LanglandsSpectral.UnitPower
