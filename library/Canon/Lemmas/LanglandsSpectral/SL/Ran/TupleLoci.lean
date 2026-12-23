import Canon.Lemmas.AlgebraicGeometry.SeparatedEqualiserIdeal
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanIncidence
import Mathlib.CategoryTheory.Yoneda

/-!
# Tuples with a given set of entries

Over a finite set `T` of points of a separated scheme `X` in an algebra `R`, the tuples with
entries `T` form the pullback of the map taking entries.  They are covered by closed pieces: for
maps `s : ι → T` and `r : T → ι` the tuple `s` on the closed locus where every `t` agrees with
`s (r t)`; and a point meets a piece in a closed locus (Gaitsgory, *Contractibility of the space
of rational maps*, the Ran space).

## Main definitions and results

* `LanglandsSpectral.tupleLocusFibre X ι T`, with `LanglandsSpectral.isPullback_tupleLocusFibre`.
* `LanglandsSpectral.exists_pieces_tupleLocusFibre`: the pieces, their covering and their base
  changes.
* `LanglandsSpectral.exists_tupleFibre_descends`: descent of tuples with given entries.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (ι : Type u)
  {R : CommAlgCat.{u} k} (T : (finiteSubsets (algebraPoints X)).obj R)

variable [Finite ι] [Nonempty ι]

/-- The tuples over algebras under `R` whose entries are the image of `T`. -/
def tupleLocusFibre : Subfunctor (FunctorToTypes.prod (coyoneda.obj (op R))
    (marks (algebraPoints X) ι)) where
  obj B := {p | (rangeMarks X ι).app B p.2 = (coyonedaEquiv.symm T).app B p.1}
  map {B C} f p hp := by
    change (rangeMarks X ι).app C ((marks (algebraPoints X) ι).map f p.2) =
      (coyonedaEquiv.symm T).app C ((coyoneda.obj (op R)).map f p.1)
    have hp' : (rangeMarks X ι).app B p.2 = (coyonedaEquiv.symm T).app B p.1 := hp
    rw [NatTrans.naturality_apply (rangeMarks X ι) f p.2,
      NatTrans.naturality_apply (coyonedaEquiv.symm T) f p.1, hp']

/-- The tuples with entries in `T` are the pullback of the map taking entries. -/
theorem isPullback_tupleLocusFibre :
    IsPullback ((tupleLocusFibre X ι T).ι ≫ FunctorToTypes.prod.snd)
      ((tupleLocusFibre X ι T).ι ≫ FunctorToTypes.prod.fst) (rangeMarks X ι)
      (coyonedaEquiv.symm T) := by
  refine IsPullback.of_forall_isPullback_app fun B => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun p q ⟨h₁, h₂⟩ => Subtype.ext (Prod.ext h₂ h₁),
    fun x φ h => ⟨⟨(φ, x), h⟩, rfl, rfl⟩⟩
  ext p
  exact p.2

omit [Finite ι] [Nonempty ι] in
variable {X} in
/-- The quotient on which the pairs of points of a family agree. -/
theorem exists_quotient_forall_map_eq [IsSeparated X.hom] {J : Type*}
    (a b : J → (algebraPoints X).obj R) :
    ∃ (R' : CommAlgCat.{u} k) (π : R ⟶ R'), Function.Surjective π.hom ∧
      ∀ (B : CommAlgCat.{u} k) (φ : R ⟶ B), (∃ ψ, π ≫ ψ = φ) ↔
        ∀ j, (algebraPoints X).map φ (a j) = (algebraPoints X).map φ (b j) := by
  choose K hK using fun j => exists_ideal_forall_map_comp_eq_iff (a j) (b j)
  let L : Ideal R := ⨆ j, K j
  refine ⟨CommAlgCat.of k (R ⧸ L), CommAlgCat.ofHom (Ideal.Quotient.mkₐ k L),
    Ideal.Quotient.mkₐ_surjective k L, fun B φ => ⟨fun ⟨ψ, hψ⟩ j => ?_, fun h => ?_⟩⟩
  · refine (hK j B φ).2 fun r hr => ?_
    rw [RingHom.mem_ker, ← hψ]
    exact (congrArg ψ.hom (Ideal.Quotient.eq_zero_iff_mem.2 (le_iSup K j hr))).trans (map_zero _)
  · have hL : L ≤ RingHom.ker φ.hom.toRingHom := iSup_le fun j => (hK j B φ).1 (h j)
    exact ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ L φ.hom fun r hr => hL hr),
      CommAlgCat.hom_ext (Ideal.Quotient.liftₐ_comp L φ.hom fun r hr => hL hr)⟩

omit [Finite ι] [Nonempty ι] in
/-- A map of algebras with surjective underlying function is an epimorphism. -/
theorem epi_of_surjective {A B : CommAlgCat.{u} k} (π : A ⟶ B)
    (hπ : Function.Surjective π.hom) : Epi π :=
  ⟨fun u v h => CommAlgCat.hom_ext (AlgHom.ext fun b => by
    obtain ⟨a, rfl⟩ := hπ b
    exact congrArg (fun m : A ⟶ _ => m.hom a) h)⟩

/-- **The pieces of the tuples with entries in `T`**: they are closed in the points of `R`, reach
all tuples, and meet each tuple in a closed locus. -/
theorem exists_pieces_tupleLocusFibre [IsSeparated X.hom] :
    ∃ (J : Type u) (R' : J → CommAlgCat.{u} k) (π : ∀ j, R ⟶ R' j)
      (q : ∀ j, coyoneda.obj (op (R' j)) ⟶ (tupleLocusFibre X ι T).toFunctor),
      (∀ j, Function.Surjective (π j).hom) ∧
      (∀ j, q j ≫ (tupleLocusFibre X ι T).ι ≫ FunctorToTypes.prod.fst = coyoneda.map (π j).op) ∧
      (∀ (B : CommAlgCat.{u} k) (p : (tupleLocusFibre X ι T).toFunctor.obj B),
        ∃ j ψ, (q j).app B ψ = p) ∧
      ∀ j (B : CommAlgCat.{u} k) (p : (tupleLocusFibre X ι T).toFunctor.obj B),
        ∃ (B' : CommAlgCat.{u} k) (θ : B ⟶ B') (h₀ : R' j ⟶ B'),
          Function.Surjective θ.hom ∧
          IsPullback (coyoneda.map h₀.op) (coyoneda.map θ.op) (q j) (coyonedaEquiv.symm p) := by
  let P := algebraPoints X
  choose R' π hπ hπ' using fun j : (ι → T.1) × (T.1 → ι) =>
    exists_quotient_forall_map_eq (fun t : T.1 => t.1) (fun t : T.1 => (j.1 (j.2 t)).1)
  have hmem : ∀ j, ((π j, fun i => P.map (π j) (j.1 i).1) :
      (FunctorToTypes.prod (coyoneda.obj (op R)) (marks P ι)).obj (R' j)) ∈
        (tupleLocusFibre X ι T).obj (R' j) := fun j => by
    refine Subtype.ext (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, (j.1 i).2, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨j.2 ⟨t, ht⟩, ((hπ' j _ (π j)).1 ⟨𝟙 _, Category.comp_id _⟩ ⟨t, ht⟩).symm⟩
  let q : ∀ j, coyoneda.obj (op (R' j)) ⟶ (tupleLocusFibre X ι T).toFunctor :=
    fun j => coyonedaEquiv.symm ⟨_, hmem j⟩
  have hq : ∀ j (B : CommAlgCat.{u} k) (ψ : R' j ⟶ B),
      ((q j).app B ψ).1 = (π j ≫ ψ, fun i => P.map (π j ≫ ψ) (j.1 i).1) := fun j B ψ =>
    Prod.ext rfl (funext fun i => (Functor.map_comp_apply P (π j) ψ _).symm)
  refine ⟨_, R', π, q, hπ, fun j => ?_, fun B ⟨⟨φ, x⟩, hp⟩ => ?_, fun j B ⟨⟨φ, x⟩, hp⟩ => ?_⟩
  · ext B ψ
    exact congrArg Prod.fst (hq j B ψ)
  · have hs : ∀ i, ∃ t : T.1, P.map φ t.1 = x i := fun i =>
      let ⟨t, ht, e⟩ := (Set.ext_iff.1 (congrArg Subtype.val hp) (x i)).1 ⟨i, rfl⟩
      ⟨⟨t, ht⟩, e⟩
    have hr : ∀ t : T.1, ∃ i, x i = P.map φ t.1 := fun t =>
      (Set.ext_iff.1 (congrArg Subtype.val hp) (P.map φ t.1)).2 ⟨t.1, t.2, rfl⟩
    choose s hs using hs
    choose r hr using hr
    obtain ⟨ψ, rfl⟩ := (hπ' (s, r) B φ).2 fun t => (hr t).symm.trans (hs (r t)).symm
    exact ⟨(s, r), ψ, Subtype.ext ((hq _ _ ψ).trans (Prod.ext rfl (funext hs)))⟩
  · obtain ⟨B', θ, hθ, hθ'⟩ := exists_quotient_forall_map_eq (X := X)
      (Sum.elim x fun t : T.1 => P.map φ t.1)
      (Sum.elim (fun i => P.map φ (j.1 i).1) fun t : T.1 => P.map φ (j.1 (j.2 t)).1)
    have hθ₀ := (hθ' B' θ).1 ⟨𝟙 _, Category.comp_id _⟩
    obtain ⟨h₀, hh₀⟩ := (hπ' j B' (φ ≫ θ)).2 fun t =>
      (Functor.map_comp_apply P φ θ _).trans
        ((hθ₀ (Sum.inr t)).trans (Functor.map_comp_apply P φ θ _).symm)
    refine ⟨B', θ, h₀, hθ, IsPullback.of_forall_isPullback_app fun C => ?_⟩
    rw [Types.isPullback_iff]
    have := epi_of_surjective θ hθ
    have := epi_of_surjective (π j) (hπ j)
    refine ⟨?_, fun u v h => (cancel_epi θ).1 h.2, fun χ ψ h => ?_⟩
    · ext ω
      refine Subtype.ext ((hq j C _).trans (Prod.ext ?_ (funext fun i => ?_)))
      · change π j ≫ h₀ ≫ ω = φ ≫ θ ≫ ω
        rw [reassoc_of% hh₀]
      · change P.map (π j ≫ h₀ ≫ ω) (j.1 i).1 = P.map (θ ≫ ω) (x i)
        rw [reassoc_of% hh₀, Functor.map_comp_apply, Functor.map_comp_apply,
          Functor.map_comp_apply]
        exact congrArg (P.map ω) (hθ₀ (Sum.inl i)).symm
    · have h' := (hq j C χ).symm.trans (congrArg Subtype.val h)
      have hφ : π j ≫ χ = φ ≫ ψ := congrArg Prod.fst h'
      have hx : ∀ i, P.map (φ ≫ ψ) (j.1 i).1 = P.map ψ (x i) := fun i =>
        (congrArg (fun m => P.map m (j.1 i).1) hφ).symm.trans (congrFun (congrArg Prod.snd h') i)
      obtain ⟨ω, hω⟩ := (hθ' C ψ).2 fun
        | .inl i => (hx i).symm.trans (Functor.map_comp_apply P φ ψ _)
        | .inr t => (Functor.map_comp_apply P φ ψ _).symm.trans
            (((hπ' j C (φ ≫ ψ)).1 ⟨χ, hφ⟩ t).trans (Functor.map_comp_apply P φ ψ _))
      refine ⟨ω, (cancel_epi (π j)).1 ?_, hω⟩
      change π j ≫ h₀ ≫ ω = π j ≫ χ
      rw [hφ, reassoc_of% hh₀, hω]

end

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
  [LocallyOfFiniteType X.hom] (ι : Type u) [Finite ι] [Nonempty ι] {A : CommAlgCat.{u} k}

omit [IsSeparated X.hom] [Nonempty ι] in
/-- Finitely many points descend together to a subalgebra of finite type above a given one. -/
theorem exists_tuple_descends (x : ι → (algebraPoints X).obj A)
    (S₁ : ReducedPoints.FGSubalgebra A) :
    ∃ (S : ReducedPoints.FGSubalgebra A) (_ : S₁ ≤ S)
      (x₀ : ι → (algebraPoints X).obj ((ReducedPoints.diagram A).obj S)),
      ∀ i, (algebraPoints X).map ((ReducedPoints.cocone A).ι.app S) (x₀ i) = x i := by
  choose S s hs using fun i => ReducedPoints.exists_algebraPoints_descends X A (x i)
  obtain ⟨S', hS'⟩ := Finite.exists_le fun o : Option ι => o.elim S₁ S
  have hle : ∀ i, S i ≤ S' := fun i => hS' (some i)
  refine ⟨S', hS' none, fun i =>
    (algebraPoints X).map ((ReducedPoints.diagram A).map (homOfLE (hle i))) (s i),
    fun i => ?_⟩
  dsimp only
  rw [← Functor.map_comp_apply, (ReducedPoints.cocone A).w]
  exact hs i

/-- **Tuples with given entries descend** to subalgebras of finite type. -/
theorem exists_tupleFibre_descends [IsReduced A] {R : CommAlgCat.{u} k}
    (hR : Algebra.FiniteType k R) (T : (finiteSubsets (algebraPoints X)).obj R)
    (p : (tupleLocusFibre X ι T).toFunctor.obj A) :
    ∃ (S : ReducedPoints.FGSubalgebra A)
      (p₀ : (tupleLocusFibre X ι T).toFunctor.obj ((ReducedPoints.diagram A).obj S)),
      (tupleLocusFibre X ι T).toFunctor.map ((ReducedPoints.cocone A).ι.app S) p₀ = p := by
  obtain ⟨⟨φ, x⟩, hp⟩ := p
  let f : R →ₐ[k] A := CommAlgCat.Hom.hom φ
  obtain ⟨S, hS, x₀, hx₀⟩ := exists_tuple_descends X ι x
    ⟨f.range, Algebra.map_top f ▸ hR.out.map f⟩
  let φ₀ : R ⟶ (ReducedPoints.diagram A).obj S :=
    CommAlgCat.ofHom ((Subalgebra.inclusion hS).comp f.rangeRestrict)
  have hφ₀ : φ₀ ≫ (ReducedPoints.cocone A).ι.app S = φ :=
    CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  refine ⟨S, ⟨(φ₀, x₀), ?_⟩, Subtype.ext (Prod.ext hφ₀ (funext hx₀))⟩
  refine Subtype.ext (Set.image_injective.2 (ReducedPoints.injective_algebraPoints_map X A S) ?_)
  change (algebraPoints X).map _ '' Set.range x₀ = (algebraPoints X).map _ '' (_ '' T.1)
  rw [← Set.range_comp, Set.image_image]
  simp only [← Functor.map_comp_apply, hφ₀]
  exact (congrArg Set.range (funext hx₀)).trans (congrArg Subtype.val hp)

omit [IsSeparated X.hom] in
/-- A finite set of points descends to a subalgebra of finite type. -/
theorem exists_finiteSubsets_descends (T : (finiteSubsets (algebraPoints X)).obj A) :
    ∃ (S : ReducedPoints.FGSubalgebra A)
      (T₀ : (finiteSubsets (algebraPoints X)).obj ((ReducedPoints.diagram A).obj S)),
      (finiteSubsets (algebraPoints X)).map ((ReducedPoints.cocone A).ι.app S) T₀ = T := by
  have : Finite T.1 := T.2.1.to_subtype
  have : Nonempty T.1 := T.2.2.to_subtype
  obtain ⟨S, -, x₀, hx₀⟩ := exists_tuple_descends X T.1 (fun t => t.1) ⟨⊥, Subalgebra.fg_bot⟩
  refine ⟨S, ⟨Set.range x₀, Set.finite_range _, Set.range_nonempty _⟩, Subtype.ext ?_⟩
  refine (Set.range_comp _ _).symm.trans ?_
  exact (congrArg Set.range (funext hx₀)).trans Subtype.range_coe

end LanglandsSpectral

end
