import Canon.Bridge.Proofs.HigherBord.Natural.Tuples
import Canon.Bridge.Proofs.HigherBord.Smoothing.Tuples

/-!
# Continuous and smooth families of bordisms

The simplices of the space of bordisms are, in the source, smooth families of manifolds over the
extended simplex.  Proofs about bordisms use families over the topological simplex instead, which
are smooth along the manifolds and continuous in the parameter.  A smooth family restricts to a
continuous one, compatibly with the change of parameters, the selection of intervals and the unions
along maps of pointed sets.  Over a point the two notions are the same, and the restriction is a
weak equivalence from every space of bordisms to the one of continuous families.

## Main definitions

* `restrict`: the restriction of a tuple of disjoint bordisms to the topological simplex.
* `comparison n`: the restriction as a map of `Γ`-objects.

## Main results

* `isBordismFamily_total`, `isBordismFamily_iff`: simplices of the space of bordisms restrict to
  continuous families, and the vertices are the continuous families over a point.
* `restrict_structureMap`: the restriction turns structure maps into reindexing.
* `isWeakEquivalence_comparison`, `bijective_comparison`: the restriction is a weak equivalence at
  every level, and bijective on vertices.
-/

noncomputable section

open CategoryTheory Opposite Set HigherBord HigherCat.Bridge Canon.Bordism
open scoped ContDiff Simplicial

namespace Published3.Links.ContinuousBordisms

/-! ### Families over a point -/

/-- Over a one-point space of parameters every fibrewise submanifold is a smooth family. -/
theorem isSmoothFamilyOn_of_subsingleton {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    [Subsingleton V] {n : ℕ} {S : Set (E × V)} (hS : IsFibrewiseSubmanifold n S) :
    IsSmoothFamilyOn n S univ := by
  refine isSmoothFamilyOn_of_equations hS fun p hp => ?_
  obtain ⟨g, W, hW, hpW, hg, hgS, -⟩ := exists_localDefect hS hp
  refine ⟨E, inferInstance, inferInstance, inferInstance, g, W, hW, hpW, fun q hq => ?_,
    fun q hq hqS => (hgS q hq hqS).1, ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    exact ((hg.1 q hq).comp q contDiffAt_fst).congr_of_eventuallyEq
      (.of_forall fun x => congrArg g (Prod.ext rfl (Subsingleton.elim _ _)))
  · rw [(hgS p hpW hp).2.2]
    exact (hS.finrank_span_tangentConeAt hp).le

variable {n d m l : ℕ} {k : Fin d → ℕ}

/-- The extended simplex of dimension zero is a point. -/
theorem extSimplex_zero_eq (s t : ExtSimplex 0) : s = t :=
  ExtSimplex.ext (funext fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    simpa using s.2.trans t.2.symm)

/-- Every function on the extended simplex of dimension zero is smooth. -/
theorem isSmooth_point (g : ExtSimplex 0 → ℝ) : ExtSimplex.IsSmooth g :=
  ⟨fun _ => g (ExtSimplex.vertex 0), contDiff_const, fun s =>
    congrArg g (extSimplex_zero_eq _ s)⟩

/-- Every tuple of families over the extended simplex of dimension zero is smooth. -/
theorem isSmooth_of_point (F : ParamFamily n d m k (ExtSimplex 0)) : F.IsSmooth := by
  obtain ⟨N, hN⟩ := F.exists_forall_isParamFamilyIn
  exact F.isSmooth_of_isSmoothFamilyOn (N := N) (fun _ _ => isSmooth_point _)
    (fun _ _ => isSmooth_point _) (fun β => (hN β).eq_zero)
    (isSmoothFamilyOn_of_subsingleton
      ((F.isFibrewiseSubmanifold_total hN).preimage (ExtSimplex.chart 0).symm.continuous))

/-- Over a point restriction from the extended to the topological simplex is bijective. -/
theorem toOfDim_bijective : Function.Bijective
    (StablePBordTuple.toOfDim (n := n) (d := d) (m := m) (k := k) (l := 0)) := by
  have h : ∀ p : StablePBordTuple n d m k 0,
      ParamFamily.topologicalEquiv (p.toFamily.pull (stdIncl 0)) = p.toOfDim := fun _ => rfl
  let s : Canon.TopologicalSimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let c : C(ExtSimplex 0, Canon.TopologicalSimplex 0) := ContinuousMap.const _ s
  refine ⟨fun p q hpq => StablePBordTuple.toFamily_injective ?_, fun σ => ?_⟩
  · rw [← h, ← h] at hpq
    have := congrArg (fun F => F.pull c) (ParamFamily.topologicalEquiv.injective hpq)
    have e : ∀ F : ParamFamily n d m k (ExtSimplex 0), (F.pull (stdIncl 0)).pull c = F := by
      intro F
      have : (stdIncl 0).comp c = ContinuousMap.id _ :=
        ContinuousMap.ext fun _ => extSimplex_zero_eq _ _
      show F.pull ((stdIncl 0).comp c) = F
      rw [this]
      rfl
    rwa [e, e] at this
  · obtain ⟨p, hp⟩ := isSmooth_of_point ((ParamFamily.topologicalEquiv.symm σ).pull c)
    refine ⟨p, ?_⟩
    rw [← h, hp]
    have : c.comp (stdIncl 0) = ContinuousMap.id _ :=
      ContinuousMap.ext fun _ =>
        (inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim _ _
    show ParamFamily.topologicalEquiv ((ParamFamily.topologicalEquiv.symm σ).pull
      (c.comp (stdIncl 0))) = σ
    rw [this]
    exact ParamFamily.topologicalEquiv.apply_symm_apply σ

/-! ### The bordism spaces -/

/-- The restriction to the topological simplex of a tuple of disjoint bordisms with as many
directions as dimensions. -/
def restrict {k : Fin n → ℕ} (p : StablePBordTuple n n m k l) : BordismFamily n m k l where
  intervals := toGrid p.1.1
  part β := restrictStd (p.1.2 β)
  isBordismFamily β :=
    let h := p.toOfDim.isBordismFamily β
    ⟨h.mem_box, h.exists_chart, h.isClosed, h.proper, h.bounded, h.submersive⟩
  disjoint := p.toOfDim.disjoint

/-- Families of bordisms are determined by the families that they give when the number of
directions is forgotten to be the dimension. -/
theorem eq_of_toOfDim {k : Fin n → ℕ} {σ τ : BordismFamily n m k l}
    (h : σ.toOfDim = τ.toOfDim) : σ = τ :=
  BordismFamily.ext (congrArg BordismFamilyOfDim.intervals h) (congrArg BordismFamilyOfDim.part h)

/-- Restriction commutes with the change of parameters. -/
theorem restrict_spatial {k : Fin n → ℕ} {a b : SimplexCategory} (f : a ⟶ b)
    (p : StablePBordTuple n n m k b.len) :
    restrict (p.spatial f.toOrderHom) = (restrict p).reindex some (fun _ => OrderHom.id) f :=
  eq_of_toOfDim (p.toOfDim_spatial f :)

/-- Restriction commutes with the selection of intervals. -/
theorem restrict_reindex {k k' : Fin n → ℕ} {a : SimplexCategory}
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (p : StablePBordTuple n n m k a.len) :
    restrict (p.reindex g) = (restrict p).reindex some g (𝟙 a) :=
  eq_of_toOfDim (p.toOfDim_reindex g :)

/-- Restriction commutes with the unions along maps of pointed sets. -/
theorem restrict_gamma {m' : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (f : Fin (m + 1) → Fin (m' + 1)) (p : StablePBordTuple n n m k a.len) :
    restrict (p.gamma f) = (restrict p).reindex (fun i => finSuccEquiv _ (f i.succ))
      (fun _ => OrderHom.id) (𝟙 a) :=
  eq_of_toOfDim (p.toOfDim_gamma f (fun i => finSuccEquiv _ (f i.succ)) (fun β j => by
    rw [← (finSuccEquiv _).symm.injective.eq_iff, Equiv.symm_apply_apply, finSuccEquiv_symm_some])
    :)

/-- The **structure map** of the `Γ`-object of bordisms along a map of extended simplices, a
selection of intervals and a map of pointed sets restricts to the reindexing of the continuous
family along the same three maps. -/
theorem restrict_structureMap {m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} (f : a ⟶ b)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (φ : Fin (m + 1) → Fin (m' + 1))
    (p : StablePBordTuple n n m k b.len) :
    restrict (((p.spatial f.toOrderHom).reindex g).gamma φ) =
      (restrict p).reindex (fun i => finSuccEquiv _ (φ i.succ)) g f := by
  rw [restrict_gamma, restrict_reindex, restrict_spatial, BordismFamily.reindex_reindex,
    BordismFamily.reindex_reindex]
  simp only [Category.id_comp]
  rfl

/-- The tuple with one entry of a simplex of the space of bordisms. -/
def single {k : Fin n → ℕ} (p : StablePBordSimplex n n k l) : StablePBordTuple n n 1 k l :=
  ⟨(p.1.1, fun _ => p.1.2), let ⟨r, σ, h⟩ := p.2; ⟨r, fun _ => ⟨σ, h⟩⟩, Subsingleton.pairwise⟩

/-- A simplex of the space of bordisms restricts to a continuous family of bordisms over the
topological simplex. -/
theorem isBordismFamily_total {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : ((PBord n n).obj K).obj L) :
    IsBordismFamily (toGrid (PBord.intervals p)) (restrictStd (PBord.total p)) :=
  (restrict (single p)).isBordismFamily 0

/-- Over a point, a set is a continuous family of bordisms cut by a grid of intervals if and only if
the two are the total space and the intervals of a **vertex of the space of bordisms**. -/
theorem isBordismFamily_iff {K : (Fin n → SimplexCategory)ᵒᵖ}
    (I : IntervalGrid (fun i => (K.unop i).len) 0) (M : Set (Point n 0)) :
    IsBordismFamily I M ↔ ∃ p : ((PBord n n).obj K).obj (op ⦋0⦌),
      toGrid (PBord.intervals p) = I ∧ restrictStd (PBord.total p) = M := by
  refine ⟨fun h => ?_, fun ⟨p, hI, hM⟩ => hI ▸ hM ▸ isBordismFamily_total p⟩
  obtain ⟨q, hq⟩ := toOfDim_bijective.2 (BordismFamily.toOfDim
    ⟨I, fun _ : Fin 1 => M, fun _ => h, Subsingleton.pairwise⟩)
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  exact ⟨⟨(q.1.1, q.1.2 0), r, hr 0⟩, congrArg BordismFamilyOfDim.intervals hq,
    congrFun (congrArg BordismFamilyOfDim.part hq) 0⟩

/-- Restriction to topological simplices, as a map of `Γ`-objects. -/
def comparison (n : ℕ) : PBordGamma n n ⟶ ofGammaSpace (Canon.PBord n) where
  app m :=
    { app := fun _ =>
        { app := fun _ => ↾fun p : StablePBordTuple n n m _ _ => restrict p
          naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun p =>
            restrict_spatial f.unop p }
      naturality := fun _ _ g => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
        restrict_reindex (fun i => (g.unop i).toOrderHom) p }
  naturality _ _ f := NatTrans.ext <| funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun p => restrict_gamma f.hom.toFun p

/-- The restriction from the **`Γ`-object of bordisms** of the source to the one of continuous
families is a weak equivalence at every level. -/
theorem isWeakEquivalence_comparison (n : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((comparison n).app m).app K) := by
  let e : ((ofGammaSpace (Canon.PBord n)).obj m).obj K ⟶
      ((ofGammaSpace (Canon.PBordOfDim n n)).obj m).obj K :=
    { app := fun _ => ↾fun σ : BordismFamily n m _ _ => σ.toOfDim
      naturality := fun _ _ _ => rfl }
  have he : ∀ L, IsIso (e.app L) := fun L => (isIso_iff_bijective _).2
    ⟨fun σ τ h => eq_of_toOfDim h, fun σ => by
      obtain ⟨I, M, hM, hd⟩ := σ
      exact ⟨⟨I, M, fun β => ⟨(hM β).mem_box, (hM β).exists_chart, (hM β).isClosed, (hM β).proper,
        (hM β).bounded, (hM β).submersive⟩, hd⟩, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app e
  refine (isWeakEquivalence_iff _).1 ?_
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso e)).1 ?_
  exact isWeakEquivalence_tupleRestrict K (hasSmoothing n n m _)

/-- On vertices the restriction is bijective: over a point the tuples of continuous families are
the **tuples of disjoint bordisms** of the source. -/
theorem bijective_comparison (n : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective ((((comparison n).app m).app K).app (op ⦋0⦌)) := by
  refine ⟨fun p q h => ?_, fun σ => ?_⟩
  · exact toOfDim_bijective.1 (congrArg BordismFamily.toOfDim h)
  · obtain ⟨p, hp⟩ := toOfDim_bijective.2 (BordismFamily.toOfDim σ)
    exact ⟨p, eq_of_toOfDim hp⟩

/-- Over a point the tuples of continuous **families of bordisms** are the vertices of the official
`Γ`-object of bordisms. -/
theorem bijective_restrict (n : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective fun p : (((PBordGamma n n).obj m).obj K).obj (op ⦋0⦌) =>
      (restrict p : BordismFamily n m (fun i => (K.unop i).len) 0) :=
  bijective_comparison n m K

/-- The **structure maps** of the official `Γ`-object of bordisms restrict to the reindexing of the
continuous families. -/
theorem restrict_map {n : ℕ} {m m' : HigherCat.SegalGamma} {K K' : (Fin n → SimplexCategory)ᵒᵖ}
    {L L' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (g : K ⟶ K') (f : L ⟶ L')
    (p : (((PBordGamma n n).obj m).obj K).obj L) :
    restrict ((((PBordGamma n n).map φ).app K').app L' ((((PBordGamma n n).obj m).map g).app L'
      ((((PBordGamma n n).obj m).obj K).map f p))) =
        (restrict p).reindex (fun i => finSuccEquiv _ (φ.hom.toFun i.succ))
          (fun i => (g.unop i).toOrderHom) f.unop :=
  restrict_structureMap f.unop (fun i => (g.unop i).toOrderHom) φ.hom.toFun p

end Published3.Links.ContinuousBordisms
