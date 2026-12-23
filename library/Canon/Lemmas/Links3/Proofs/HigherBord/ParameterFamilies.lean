import Canon.Lemmas.Links3.Proofs.Bordism.ContinuousBordisms

/-!
# Families of bordisms over a space of parameters

The source's simplices of the space of bordisms are families of manifolds over an extended simplex
that are smooth in the parameter.  The proofs use families over any topological space, which are
only continuous in the parameter.  Over an extended simplex the families of the source are those of
the proofs that have smooth intervals and a smooth total space submersed onto the simplex; over a
point this condition is void, and the two notions are the same.

## Main definition

* `IsSubmersed n r A`: the family `A` has a smooth total space in `ℝ^r × ℝ^d × |Δ^l|_e`, submersed
  onto the simplex.

## Main results

* `exists_gridEquiv`: the intervals.
* `exists_total_eq_iff`, `exists_total_eq_iff_point`: single families.
* `exists_tupleEquiv`, `bijective_toFamily`: tuples of disjoint families.
* `toFamily_map`: the change of parameters.
-/

open CategoryTheory Opposite HigherBord

namespace Published3.Links.ParameterFamilies

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- The points of a family over an extended simplex in `ℝ^r × ℝ^d × |Δ^l|_e`. -/
def finitePart (r : ℕ) (A : Set (Canon.Bordism.Ambient d × ExtSimplex l)) :
    Set (HigherBord.Total r d l) :=
  {x | ((extendZero r x.1, x.2.1), x.2.2) ∈ A}

/-- The family `A` over the extended simplex lies in `ℝ^r × ℝ^d`, and its total space is a smooth
submanifold of `ℝ^r × ℝ^d × |Δ^l|_e` of dimension `n + l` which the projection to `|Δ^l|_e`
submerses. -/
def IsSubmersed (n r : ℕ) (A : Set (Canon.Bordism.Ambient d × ExtSimplex l)) : Prop :=
  (∀ p ∈ A, ∀ j, r ≤ j → p.1.1 j = 0) ∧ ∀ x ∈ finitePart r A, IsSubmersiveOnAt (n + l)
    (Total.toAmbient '' finitePart r A) (simplexProj r d l) (simplexDirection l) x.toAmbient

/-- **Intervals.**  The tuples of ordered intervals over an extended simplex of the source are the
grids of the proofs over this simplex that have smooth end points. -/
theorem exists_gridEquiv (k : Fin d → ℕ) (l : ℕ) :
    ∃ e : (∀ i, IntSimplex (k i) l) ≃ {I : ParamGrid k (ExtSimplex l) //
        ∀ i j, ExtSimplex.IsSmooth (I.lo i j) ∧ ExtSimplex.IsSmooth (I.hi i j)},
      ∀ I i j s, (e I).1.lo i j s = (I i).a j s ∧ (e I).1.hi i j s = (I i).b j s :=
  ⟨{ toFun := fun I => ⟨.ofIntSimplex I, fun i j => ⟨(I i).smooth_a j, (I i).smooth_b j⟩⟩
     invFun := fun I i =>
      { a := fun j => I.1.lo i j
        b := fun j => I.1.hi i j
        smooth_a := fun j => (I.2 i j).1
        smooth_b := fun j => (I.2 i j).2
        lt := I.1.lo_lt_hi i
        a_mono := fun _ _ h s => I.1.monotone_lo i s h
        b_mono := fun _ _ h s => I.1.monotone_hi i s h }
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- The families of a simplex of the space of bordisms have a smooth total space. -/
theorem isSubmersed_of_simplex {r : ℕ} (σ : PBordSimplex r n d k l) :
    IsSubmersed n r (paramBundle (Total.toInf '' σ.M)) := by
  refine ⟨fun p hp j => eq_zero_of_mem_paramBundle hp, ?_⟩
  have h : finitePart r (paramBundle (Total.toInf '' σ.M)) = σ.M :=
    Set.preimage_image_eq σ.M Total.toInf_injective
  rw [h]
  exact σ.submersion

/-- A tuple of families is smooth if and only if its intervals are smooth and its members have a
smooth total space in a common `ℝ^r × ℝ^d × |Δ^l|_e`. -/
theorem isSmooth_iff (F : ParamFamily n d m k (ExtSimplex l)) :
    F.IsSmooth ↔ (∀ i j, ExtSimplex.IsSmooth (F.grid.lo i j) ∧
      ExtSimplex.IsSmooth (F.grid.hi i j)) ∧ ∃ r, ∀ β, IsSubmersed n r (F.part β) := by
  refine ⟨?_, fun ⟨hI, r, hr⟩ => F.isSmooth_of_submersion (fun i j => (hI i j).1)
    (fun i j => (hI i j).2) (fun β => (hr β).1) fun β => (hr β).2⟩
  rintro ⟨p, rfl⟩
  refine ⟨fun i j => ⟨(p.1.1 i).smooth_a j, (p.1.1 i).smooth_b j⟩, ?_⟩
  obtain ⟨r, hr⟩ := p.2.1
  refine ⟨r, fun β => ?_⟩
  obtain ⟨σ, -, hM⟩ := hr β
  show IsSubmersed n r (paramBundle (p.1.2 β))
  exact hM ▸ isSubmersed_of_simplex σ

/-- **Tuples of disjoint families.**  The simplices of the source's `Γ`-object of bordisms are the
tuples of families of the proofs over the extended simplex that have smooth intervals and smooth
total spaces submersed onto the simplex. -/
theorem exists_tupleEquiv (n : ℕ) (m : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) :
    ∃ e : (((PBordGamma n d).obj m).obj K).obj L ≃
        {F : ParamFamily n d m (fun i => (K.unop i).len) (ExtSimplex L.unop.len) //
          (∀ i j, ExtSimplex.IsSmooth (F.grid.lo i j) ∧ ExtSimplex.IsSmooth (F.grid.hi i j)) ∧
            ∃ r, ∀ β, IsSubmersed n r (F.part β)},
      ∀ p, (∀ i j s, (e p).1.grid.lo i j s = (PBordGamma.intervals p i).a j s ∧
          (e p).1.grid.hi i j s = (PBordGamma.intervals p i).b j s) ∧
        ∀ β x, x ∈ (e p).1.part β ↔ (x.1.1, x.1.2, x.2) ∈ PBordGamma.total p β :=
  ⟨Equiv.ofBijective (fun p => ⟨StablePBordTuple.toFamily p, (isSmooth_iff _).1 ⟨p, rfl⟩⟩)
    ⟨fun _ _ h => StablePBordTuple.toFamily_injective (congrArg Subtype.val h), fun F =>
      let ⟨p, hp⟩ := (isSmooth_iff F.1).2 F.2
      ⟨p, Subtype.ext hp⟩⟩, fun _ => ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => Iff.rfl⟩⟩

/-- **Tuples over a point.**  Over a point the tuples of families of the proofs are the vertices of
the source's `Γ`-object of bordisms. -/
theorem bijective_toFamily (n : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Function.Bijective fun p : (((PBordGamma n d).obj m).obj K).obj (op (.mk 0)) =>
      (StablePBordTuple.toFamily p : ParamFamily n d m (fun i => (K.unop i).len) (ExtSimplex 0)) :=
  ⟨StablePBordTuple.toFamily_injective, ContinuousBordisms.isSmooth_of_point⟩

variable {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **Change of parameters.**  The simplicial structure maps of the source's `Γ`-object of bordisms
are the pullbacks of the proofs along the affine maps of extended simplices. -/
theorem toFamily_map {m : HigherCat.SegalGamma} {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (p : (((PBordGamma n d).obj m).obj K).obj L) :
    StablePBordTuple.toFamily ((((PBordGamma n d).obj m).obj K).map f p) =
      (StablePBordTuple.toFamily p).pull ⟨_, ExtSimplex.continuous_map f.unop.toOrderHom⟩ :=
  rfl

/-- If the tuple that consists of one family is smooth, then the family is the total space of a
simplex of the source's space of bordisms. -/
theorem exists_total_eq {I : ∀ i, IntSimplex (K.unop i).len L.unop.len}
    {M : Set (TotalInf d L.unop.len)} {N : ℕ}
    (h : IsParamFamilyIn n N (.ofIntSimplex I) (paramBundle M))
    (hF : ParamFamily.IsSmooth ⟨.ofIntSimplex I, fun _ : Fin 1 => paramBundle M, fun _ => ⟨N, h⟩,
      Subsingleton.pairwise⟩) :
    ∃ p : ((PBord n d).obj K).obj L, PBord.intervals p = I ∧ PBord.total p = M := by
  obtain ⟨q, hq⟩ := hF
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  refine ⟨⟨(q.1.1, q.1.2 0), r, hr 0⟩, funext fun i => IntSimplex.ext ?_ ?_,
    paramBundle_injective (congrFun (congrArg ParamFamily.part hq) 0)⟩
  · exact funext fun j => congrArg (fun F => (F.grid.lo i j : _ → ℝ)) hq
  · exact funext fun j => congrArg (fun F => (F.grid.hi i j : _ → ℝ)) hq

/-- **Single families.**  A set and intervals over an extended simplex are those of a simplex of the
source's space of bordisms if and only if they are a family of the proofs in some `ℝ^N × ℝ^d` with a
smooth total space submersed onto the simplex. -/
theorem exists_total_eq_iff (I : ∀ i, IntSimplex (K.unop i).len L.unop.len)
    (M : Set (TotalInf d L.unop.len)) :
    (∃ p : ((PBord n d).obj K).obj L, PBord.intervals p = I ∧ PBord.total p = M) ↔
      ∃ N, IsParamFamilyIn n N (.ofIntSimplex I) (paramBundle M) ∧
        IsSubmersed n N (paramBundle M) := by
  refine ⟨?_, fun ⟨N, h, hN⟩ => exists_total_eq h ((isSmooth_iff _).2
    ⟨fun i j => ⟨(I i).smooth_a j, (I i).smooth_b j⟩, N, fun _ => hN⟩)⟩
  rintro ⟨p, rfl, rfl⟩
  obtain ⟨r, σ, hI, hM⟩ := p.2
  show ∃ N, IsParamFamilyIn n N (.ofIntSimplex p.1.1) (paramBundle p.1.2) ∧
    IsSubmersed n N (paramBundle p.1.2)
  rw [← hI, ← hM]
  exact ⟨r, isParamFamilyIn_paramBundle σ, isSubmersed_of_simplex σ⟩

/-- **Single families over a point.**  A set and intervals are those of a vertex of the source's
space of bordisms if and only if they are a family of the proofs over a point. -/
theorem exists_total_eq_iff_point (I : ∀ i, IntSimplex (K.unop i).len 0) (M : Set (TotalInf d 0)) :
    (∃ p : ((PBord n d).obj K).obj (op (.mk 0)), PBord.intervals p = I ∧ PBord.total p = M) ↔
      ∃ N, IsParamFamilyIn n N (.ofIntSimplex I) (paramBundle M) := by
  refine ⟨fun h => ?_, fun ⟨N, h⟩ => exists_total_eq h (ContinuousBordisms.isSmooth_of_point _)⟩
  obtain ⟨N, h, -⟩ := (exists_total_eq_iff (L := op (.mk 0)) I M).1 h
  exact ⟨N, h⟩

end Published3.Links.ParameterFamilies
