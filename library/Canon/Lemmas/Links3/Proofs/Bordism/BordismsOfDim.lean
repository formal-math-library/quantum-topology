import Canon.Lemmas.Links3.Proofs.Bordism.ContinuousBordisms

/-!
# Continuous families of bordisms of any dimension

The proofs describe `n`-dimensional bordisms cut in `d` directions by families over the topological
simplex, which are smooth along the manifolds and continuous in the parameter.  The source has
smooth families over the extended simplex.  Restriction to the topological simplex turns the second
into the first, for all `n` and `d`.  Over a point the two notions are the same.

## Main results

* `isBordismFamilyOfDim_iff`: over a point the continuous families of bordisms are the vertices of
  the space of bordisms.
* `bijective_toOfDim`: over a point the tuples of continuous families are the tuples of disjoint
  bordisms.
* `toOfDim_map`: restriction turns all structure maps of the `Γ`-object of bordisms into reindexing.
* `isWeakEquivalence_comparison`: restriction is a weak equivalence at every level.
-/

noncomputable section

open CategoryTheory Opposite HigherBord HigherCat.Bridge Canon.Bordism
open Published3.Links.ContinuousBordisms
open scoped Simplicial

namespace Published3.Links.BordismsOfDim

variable {n d : ℕ} {K K' : (Fin d → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}

/-- A simplex of the space of bordisms restricts to a continuous family of bordisms over the
topological simplex. -/
theorem isBordismFamilyOfDim_total (p : ((PBord n d).obj K).obj L) :
    IsBordismFamilyOfDim n (toGrid (PBord.intervals p)) (restrictStd (PBord.total p)) := by
  obtain ⟨r, σ, hI, hM⟩ := p.2
  show IsBordismFamilyOfDim n (toGrid p.1.1) (restrictStd p.1.2)
  rw [← hI, ← hM]
  exact isBordismFamilyOfDim_restrictStd σ

/-- Over a point, a set is a continuous family of `n`-dimensional bordisms cut by a grid of
intervals if and only if the two are the total space and the intervals of a **vertex of the space of
bordisms**. -/
theorem isBordismFamilyOfDim_iff (I : IntervalGrid (fun i => (K.unop i).len) 0)
    (M : Set (Point d 0)) :
    IsBordismFamilyOfDim n I M ↔ ∃ p : ((PBord n d).obj K).obj (op ⦋0⦌),
      toGrid (PBord.intervals p) = I ∧ restrictStd (PBord.total p) = M := by
  refine ⟨fun h => ?_, fun ⟨p, hI, hM⟩ => hI ▸ hM ▸ isBordismFamilyOfDim_total p⟩
  let σ : BordismFamilyOfDim n d 1 (fun i => (K.unop i).len) 0 :=
    ⟨I, fun _ => M, fun _ => h, Subsingleton.pairwise⟩
  obtain ⟨q, hq⟩ := toOfDim_bijective.2 σ
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  exact ⟨⟨(q.1.1, q.1.2 0), r, hr 0⟩, congrArg BordismFamilyOfDim.intervals hq,
    congrFun (congrArg BordismFamilyOfDim.part hq) 0⟩

/-- Over a point the tuples of continuous families are the **tuples of disjoint bordisms**: the
restriction of a vertex of the `Γ`-object of bordisms is bijective. -/
theorem bijective_toOfDim (m : HigherCat.SegalGamma) :
    Function.Bijective fun p : (((PBordGamma n d).obj m).obj K).obj (op ⦋0⦌) =>
      (StablePBordTuple.toOfDim p : BordismFamilyOfDim n d m (fun i => (K.unop i).len) 0) :=
  toOfDim_bijective

/-- Restriction turns the change of parameters, the selection of intervals and the unions along a
map of pointed sets into reindexing. -/
theorem toOfDim_structureMap {m m' : ℕ} {k k' : Fin d → ℕ} {a b : SimplexCategory} (f : a ⟶ b)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (φ : Fin (m + 1) → Fin (m' + 1))
    (p : StablePBordTuple n d m k b.len) :
    (((p.spatial f.toOrderHom).reindex g).gamma φ).toOfDim =
      p.toOfDim.reindex (fun i => finSuccEquiv _ (φ i.succ)) g f := by
  rw [StablePBordTuple.toOfDim_gamma (a := a) φ (fun i => finSuccEquiv _ (φ i.succ)) fun β j => by
      rw [← (finSuccEquiv _).symm.injective.eq_iff, Equiv.symm_apply_apply, finSuccEquiv_symm_some],
    StablePBordTuple.toOfDim_reindex (a := a), StablePBordTuple.toOfDim_spatial,
    BordismFamilyOfDim.reindex_reindex, BordismFamilyOfDim.reindex_reindex]
  simp only [Category.id_comp]
  rfl

/-- The **structure maps** of the `Γ`-object of bordisms along a map of extended simplices, a
selection of intervals and a map of pointed sets restrict to the reindexing of the continuous family
along the same three maps. -/
theorem toOfDim_map {m m' : HigherCat.SegalGamma} (φ : m ⟶ m') (g : K ⟶ K') (f : L ⟶ L')
    (p : (((PBordGamma n d).obj m).obj K).obj L) :
    StablePBordTuple.toOfDim ((((PBordGamma n d).map φ).app K').app L'
        ((((PBordGamma n d).obj m).map g).app L' ((((PBordGamma n d).obj m).obj K).map f p))) =
      (StablePBordTuple.toOfDim p).reindex (fun i => finSuccEquiv _ (φ.hom.toFun i.succ))
        (fun i => (g.unop i).toOrderHom) f.unop :=
  toOfDim_structureMap f.unop _ _ p

/-- The restriction from the **`Γ`-object of bordisms** of the source to the one of continuous
families is a weak equivalence at every level. -/
theorem isWeakEquivalence_comparison (n d : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((tupleComparison n d).app m).app K) :=
  isWeakEquivalence_tupleComparison (hasSmoothing n d) m K

end Published3.Links.BordismsOfDim
