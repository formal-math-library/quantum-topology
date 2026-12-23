/-
Equivariant maps from a free simplicial set to a simplicial set all of whose boundaries have
fillers: they exist and lie in one path component.
-/
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Equivariant maps out of a free simplicial set

Let a simplicial group `G` act on simplicial sets `P` and `Y`, freely on every set of simplices
of `P`, and let every map from the boundary of a simplex to `Y` extend over the simplex. Then
the projection from the orbits of `P ⊗ Y` to the orbits of `P` lifts against all boundary
inclusions, hence against all monomorphisms. A section of it is an equivariant map from `P` to
`Y`, and a lift against the inclusion of the two ends of a cylinder is an equivariant homotopy.

* `HigherCat.orbitSSet G P`: the simplicial set of orbits.
* `HigherCat.orbitFst G P Y`: the projection from the orbits of the product.
* `HigherCat.rlp_monomorphisms_orbitFst`: this projection lifts against monomorphisms.
* `HigherCat.nonempty_equivariantHom_of_free`: an equivariant map exists.
* `HigherCat.nonempty_edge_of_free`: any two equivariant maps are joined by an edge.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

section Orbits

variable (G P : SSet.{u}) [GrpObj G] [ModObj G P]

/-- Two simplices of the same dimension lie in one orbit. -/
def orbitRel (c : SimplexCategoryᵒᵖ) (p q : P.obj c) : Prop :=
  ∃ g : G.obj c, smulApp G P g p = q

/-- Lying in one orbit is an equivalence relation. -/
theorem orbitRel_equivalence (c : SimplexCategoryᵒᵖ) : Equivalence (orbitRel G P c) where
  refl p := ⟨oneApp G c, oneApp_smulApp G P p⟩
  symm := by
    rintro p q ⟨g, rfl⟩
    exact ⟨invApp G g, by rw [← mulApp_smulApp, invApp_mulApp, oneApp_smulApp]⟩
  trans := by
    rintro p q r ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨mulApp G h g, mulApp_smulApp G P h g p⟩

/-- The simplicial set of orbits of a simplicial group acting on a simplicial set. -/
def orbitSSet : SSet.{u} where
  obj c := Quot (orbitRel G P c)
  map {c d} θ := ↾Quot.map (P.map θ) (fun p _ ⟨g, hg⟩ =>
    ⟨G.map θ g, (map_smulApp G P θ g p).symm.trans (congrArg (P.map θ) hg)⟩)
  map_id c := by
    ext x
    induction x using Quot.ind with
    | _ p => exact congrArg (Quot.mk (orbitRel G P c)) (Functor.map_id_apply P c p)
  map_comp {c d e} θ τ := by
    ext x
    induction x using Quot.ind with
    | _ p => exact congrArg (Quot.mk (orbitRel G P e)) (Functor.map_comp_apply P θ τ p)

variable {G P}

/-- Two simplices have one orbit exactly when an element of the group takes one to the other. -/
theorem orbitRel_of_mk_eq {c : SimplexCategoryᵒᵖ} {p q : P.obj c}
    (h : Quot.mk (orbitRel G P c) p = Quot.mk (orbitRel G P c) q) : orbitRel G P c p q :=
  ((orbitRel_equivalence G P c).eqvGen_iff).1 (Quot.eqvGen_exact h)

end Orbits

section Product

variable (G P Y : SSet.{u}) [GrpObj G] [ModObj G P] [ModObj G Y]

/-- The orbits of the product of two simplicial sets with an action. -/
def orbitProd : SSet.{u} :=
  letI := tensorModObj G P Y
  orbitSSet G (P ⊗ Y)

/-- The orbit of a pair of simplices. -/
def orbitPair {c : SimplexCategoryᵒᵖ} (p : P.obj c) (y : Y.obj c) : (orbitProd G P Y).obj c :=
  letI := tensorModObj G P Y
  Quot.mk (orbitRel G (P ⊗ Y) c) (p, y)

/-- Simplicial operators act on the orbit of a pair entrywise. -/
theorem map_orbitPair {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (p : P.obj c) (y : Y.obj c) :
    (orbitProd G P Y).map θ (orbitPair G P Y p y) =
      orbitPair G P Y (P.map θ p) (Y.map θ y) :=
  rfl

/-- The orbit of a translated pair is the orbit of the pair. -/
theorem orbitPair_smul {c : SimplexCategoryᵒᵖ} (g : G.obj c) (p : P.obj c) (y : Y.obj c) :
    orbitPair G P Y (smulApp G P g p) (smulApp G Y g y) = orbitPair G P Y p y :=
  letI := tensorModObj G P Y
  (Quot.sound ⟨g, rfl⟩).symm

/-- The projection from the orbits of the product to the orbits of the first factor. -/
def orbitFst : orbitProd G P Y ⟶ orbitSSet G P :=
  letI := tensorModObj G P Y
  { app := fun c => ↾Quot.map (fun x : (P ⊗ Y).obj c => x.1)
      (fun _ _ ⟨g, hg⟩ => ⟨g, congrArg Prod.fst hg⟩)
    naturality := fun c d θ => by
      ext x
      induction x using Quot.ind with
      | _ x => rfl }

variable {G P Y}

/-- An orbit of pairs over the orbit of `p` has exactly one representative with first entry
`p`, for a free action on `P`. -/
theorem existsUnique_orbitPair
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
    {c : SimplexCategoryᵒᵖ} (p : P.obj c) (w : (orbitProd G P Y).obj c)
    (hw : (orbitFst G P Y).app c w = Quot.mk (orbitRel G P c) p) :
    ∃! y : Y.obj c, w = orbitPair G P Y p y := by
  let _ := tensorModObj G P Y
  obtain ⟨⟨p', y'⟩, rfl⟩ := Quot.exists_rep w
  obtain ⟨g, hg⟩ := orbitRel_of_mk_eq hw
  refine ⟨smulApp G Y g y', ?_, fun y hy => ?_⟩
  · exact ((congrArg (fun q => orbitPair G P Y q (smulApp G Y g y')) hg.symm).trans
      (orbitPair_smul G P Y g p' y')).symm
  · obtain ⟨h, hh⟩ := orbitRel_of_mk_eq hy
    have h1 : smulApp G P h p' = p := congrArg Prod.fst hh
    have h2 : smulApp G Y h y' = y := congrArg Prod.snd hh
    rw [hfree c p' (h1.trans hg.symm)] at h2
    exact h2.symm

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
  (hY : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ Y), ∃ g : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ g = f)

include hfree hY

/-- The projection from the orbits of the product lifts against the boundary inclusions. -/
theorem hasLiftingProperty_boundary_orbitFst (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (orbitFst G P Y) := by
  refine ⟨fun {f b} sq => ?_⟩
  obtain ⟨p, hp⟩ := Quot.exists_rep (SSet.yonedaEquiv b)
  have hb : ∀ (c : SimplexCategoryᵒᵖ) (s : (Δ[n] : SSet.{u}).obj c),
      b.app c s = Quot.mk (orbitRel G P c) (P.map (SSet.stdSimplex.objEquiv s).op p) := by
    intro c s
    have h1 : b = SSet.yonedaEquiv.symm (SSet.yonedaEquiv b) :=
      (Equiv.symm_apply_apply _ _).symm
    conv_lhs => rw [h1, ← hp]
    rfl
  have hex : ∀ (c : SimplexCategoryᵒᵖ) (s : (∂Δ[n] : SSet.{u}).obj c), ∃! y : Y.obj c,
      f.app c s = orbitPair G P Y (P.map (SSet.stdSimplex.objEquiv s.1).op p) y := fun c s =>
    existsUnique_orbitPair hfree _ _
      ((congrArg (fun φ => φ.app c s) sq.w).trans (hb c s.1))
  choose y hy huniq using hex
  let F : (∂Δ[n] : SSet.{u}) ⟶ Y :=
    { app := fun c => ↾fun s => y c s
      naturality := fun c d θ => by
        ext s
        refine (huniq d _ _ ?_).symm
        refine ((congrArg (fun φ => φ s) (f.naturality θ)).trans
          ((congrArg ((orbitProd G P Y).map θ) (hy c s)).trans
            (map_orbitPair G P Y θ _ _))).trans ?_
        exact congrArg (fun q => orbitPair G P Y q _)
          (Functor.map_comp_apply P _ θ p).symm }
  obtain ⟨g, hg⟩ := hY n F
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm (orbitPair G P Y p (SSet.yonedaEquiv g))
      fac_left := ?_
      fac_right := ?_ }
  · ext c s
    refine (map_orbitPair G P Y _ p (SSet.yonedaEquiv g)).trans ?_
    refine Eq.trans (congrArg (orbitPair G P Y _) ?_) (hy c s).symm
    have h2 : g.app c s.1 = y c s := congrArg (fun φ => φ.app c s) hg
    refine Eq.trans ?_ h2
    conv_rhs => rw [← (Equiv.symm_apply_apply SSet.yonedaEquiv g)]
    rfl
  · ext c s
    exact (hb c s).symm

/-- The projection from the orbits of the product lifts against all monomorphisms. -/
theorem rlp_monomorphisms_orbitFst :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (orbitFst G P Y) := by
  rw [SSet.rlp_monomorphisms]
  intro A B i hi
  obtain ⟨n⟩ := hi
  exact hasLiftingProperty_boundary_orbitFst hfree hY n

/-- A section of the projection that is given on a subcomplex extends to the whole simplicial
set. -/
theorem exists_orbitFst_extension {S : SSet.{u}} (q : S ⟶ orbitSSet G P) (A : S.Subcomplex)
    (s : (A : SSet) ⟶ orbitProd G P Y) (h : s ≫ orbitFst G P Y = A.ι ≫ q) :
    ∃ t : S ⟶ orbitProd G P Y, A.ι ≫ t = s ∧ t ≫ orbitFst G P Y = q := by
  have := rlp_monomorphisms_orbitFst hfree hY _ (MorphismProperty.monomorphisms.infer_property A.ι)
  have sq : CommSq s A.ι (orbitFst G P Y) q := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

omit hY

/-- A map over the orbits of `P` from the product of a simplex with the orbits of `P` gives a
simplex of equivariant maps, with the same values. -/
theorem exists_equivariantHom_of_section {m : ℕ}
    (t : (Δ[m] : SSet.{u}) ⊗ orbitSSet G P ⟶ orbitProd G P Y)
    (ht : t ≫ orbitFst G P Y = snd _ _) :
    ∃ a : (equivariantHom G P Y).toSSet _⦋m⦌,
      ∀ (c : SimplexCategoryᵒᵖ) (b : op ⦋m⦌ ⟶ c) (p : P.obj c),
        t.app c (SSet.stdSimplex.objEquiv.symm b.unop, Quot.mk (orbitRel G P c) p) =
          orbitPair G P Y p (a.1.app c b p) := by
  have hex : ∀ (c : SimplexCategoryᵒᵖ) (b : op ⦋m⦌ ⟶ c) (p : P.obj c), ∃! y : Y.obj c,
      t.app c (SSet.stdSimplex.objEquiv.symm b.unop, Quot.mk (orbitRel G P c) p) =
        orbitPair G P Y p y := fun c b p =>
    existsUnique_orbitPair hfree p _
      (congrArg (fun φ => φ.app c
        (SSet.stdSimplex.objEquiv.symm b.unop, Quot.mk (orbitRel G P c) p)) ht)
  choose y hy huniq using hex
  refine ⟨⟨{ app := fun c b => ↾fun p => y c b p
             naturality := fun {c d} θ b => ?_ }, ?_⟩, hy⟩
  · ext p
    refine (huniq d _ _ _ ?_).symm
    exact (congrArg (fun φ => φ (SSet.stdSimplex.objEquiv.symm b.unop,
        Quot.mk (orbitRel G P c) p)) (t.naturality θ)).trans
      ((congrArg ((orbitProd G P Y).map θ) (hy c b p)).trans (map_orbitPair G P Y θ _ _))
  · intro c b g p
    refine (huniq c b _ _ ?_).symm
    have h : Quot.mk (orbitRel G P c) p = Quot.mk (orbitRel G P c) (smulApp G P g p) :=
      Quot.sound ⟨g, rfl⟩
    exact ((congrArg (fun q => t.app c (SSet.stdSimplex.objEquiv.symm b.unop, q)) h.symm).trans
      (hy c b p)).trans (orbitPair_smul G P Y g p (y c b p)).symm

omit hfree

/-- The section of the projection given by an equivariant map. -/
def orbitSection (a : (equivariantHom G P Y).toSSet _⦋0⦌) : orbitSSet G P ⟶ orbitProd G P Y where
  app c := ↾Quot.lift (fun p => orbitPair G P Y p (a.1.app c (c.unop.const ⦋0⦌ 0).op p))
    (by
      rintro p _ ⟨g, rfl⟩
      rw [a.2 c _ g p, orbitPair_smul])
  naturality c d θ := by
    ext x
    induction x using Quot.ind with
    | _ p =>
      refine Eq.trans ?_ (map_orbitPair G P Y θ _ _).symm
      refine congrArg (orbitPair G P Y (P.map θ p)) ?_
      have hk : (d.unop.const ⦋0⦌ 0).op = (c.unop.const ⦋0⦌ 0).op ≫ θ :=
        congrArg Quiver.Hom.op (Subsingleton.elim _ _)
      rw [hk]
      exact ihom_app_map a.1 _ θ p

include hfree hY

/-- **Existence**: there is an equivariant map from a free simplicial set to one with all
boundary fillers. -/
theorem nonempty_equivariantHom_of_free : Nonempty ((equivariantHom G P Y).toSSet _⦋0⦌) := by
  have e : ∀ c, IsEmpty ((⊥ : ((Δ[0] : SSet.{u}) ⊗ orbitSSet G P).Subcomplex).toSSet.obj c) :=
    fun c => ⟨fun x => x.2⟩
  let s : ((⊥ : ((Δ[0] : SSet.{u}) ⊗ orbitSSet G P).Subcomplex) : SSet) ⟶ orbitProd G P Y :=
    { app := fun c => ↾fun x => ((e c).false x).elim
      naturality := fun c d θ => by
        ext x
        exact ((e c).false x).elim }
  obtain ⟨t, -, ht⟩ := exists_orbitFst_extension hfree hY (snd _ _) ⊥ s (by
    ext c x
    exact ((e c).false x).elim)
  obtain ⟨a, -⟩ := exists_equivariantHom_of_section hfree t ht
  exact ⟨a⟩

/-- **Uniqueness up to homotopy**: any two equivariant maps from a free simplicial set to one
with all boundary fillers are joined by an edge of equivariant maps. -/
theorem nonempty_edge_of_free (u u' : (equivariantHom G P Y).toSSet _⦋0⦌) :
    Nonempty (SSet.Edge u u') := by
  classical
  let A : ((Δ[1] : SSet.{u}) ⊗ orbitSSet G P).Subcomplex :=
    { obj := fun c => {x | (∀ i, SSet.stdSimplex.asOrderHom x.1 i = 0) ∨
        ∀ i, SSet.stdSimplex.asOrderHom x.1 i = 1}
      map := fun θ x hx => by
        rcases hx with h | h
        · exact Or.inl fun i => h (θ.unop.toOrderHom i)
        · exact Or.inr fun i => h (θ.unop.toOrderHom i) }
  let s : (A : SSet) ⟶ orbitProd G P Y :=
    { app := fun c => ↾fun x => if ∀ i, SSet.stdSimplex.asOrderHom x.1.1 i = 0
        then (orbitSection u).app c x.1.2 else (orbitSection u').app c x.1.2
      naturality := fun c d θ => by
        ext ⟨x, hx⟩
        rcases hx with h | h
        · refine (if_pos (fun i => h (θ.unop.toOrderHom i))).trans ?_
          refine Eq.trans ?_ (congrArg ((orbitProd G P Y).map θ) (if_pos h).symm)
          exact congrArg (fun φ => φ x.2) ((orbitSection u).naturality θ)
        · have h0 : ¬ ∀ i, SSet.stdSimplex.asOrderHom x.1 i = 0 := fun h' =>
            absurd ((h 0).symm.trans (h' 0)) (by decide)
          have h0' : ¬ ∀ i, SSet.stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom i) = 0 :=
            fun h' => absurd ((h _).symm.trans (h' 0)) (by decide)
          refine (if_neg h0').trans ?_
          refine Eq.trans ?_ (congrArg ((orbitProd G P Y).map θ) (if_neg h0).symm)
          exact congrArg (fun φ => φ x.2) ((orbitSection u').naturality θ) }
  have hs : ∀ (v : (equivariantHom G P Y).toSSet _⦋0⦌),
      orbitSection v ≫ orbitFst G P Y = 𝟙 _ := fun v => by
    ext c x
    induction x using Quot.ind with
    | _ p => rfl
  obtain ⟨t, hA, ht⟩ := exists_orbitFst_extension hfree hY (snd _ _) A s (by
    ext c ⟨x, hx⟩
    change (orbitFst G P Y).app c (if _ then _ else _) = x.2
    split_ifs
    · exact congrArg (fun φ => φ.app c x.2) (hs u)
    · exact congrArg (fun φ => φ.app c x.2) (hs u'))
  obtain ⟨a, ha⟩ := exists_equivariantHom_of_section hfree t ht
  have hend : ∀ (j : Fin 2) (v : (equivariantHom G P Y).toSSet _⦋0⦌),
      (∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c) (b : op ⦋1⦌ ⟶ c),
        (∀ i, b.unop.toOrderHom i = 1 - j) →
          t.app c (SSet.stdSimplex.objEquiv.symm b.unop, Quot.mk (orbitRel G P c) p) =
            (orbitSection v).app c (Quot.mk (orbitRel G P c) p)) →
      (equivariantHom G P Y).toSSet.δ j a = v := by
    intro j v hv
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    have hb : b = (c.unop.const ⦋0⦌ 0).op := congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    have h1 := hv c p ((SimplexCategory.δ j).op ≫ b) (fun i => by
      have : b.unop.toOrderHom i = 0 := Subsingleton.elim (α := Fin 1) _ _
      change (SimplexCategory.δ j).toOrderHom (b.unop.toOrderHom i) = 1 - j
      rw [this]
      fin_cases j <;> rfl)
    rw [ha] at h1
    obtain ⟨y, -, huniq⟩ := existsUnique_orbitPair hfree p
      ((orbitSection v).app c (Quot.mk (orbitRel G P c) p)) rfl
    refine (huniq _ h1.symm).trans (huniq _ ?_).symm
    rw [hb]
    rfl
  refine ⟨SSet.Edge.mk a (hend 1 u ?_) (hend 0 u' ?_)⟩
  · intro c p b hb
    have h : ∀ i, SSet.stdSimplex.asOrderHom (SSet.stdSimplex.objEquiv.{u}.symm b.unop) i = 0 :=
      fun i => hb i
    refine (congrArg (fun φ => φ.app c
      ⟨(SSet.stdSimplex.objEquiv.symm b.unop, Quot.mk (orbitRel G P c) p), Or.inl h⟩) hA).trans ?_
    exact if_pos h
  · intro c p b hb
    have h : ∀ i, SSet.stdSimplex.asOrderHom (SSet.stdSimplex.objEquiv.{u}.symm b.unop) i = 1 :=
      fun i => hb i
    refine (congrArg (fun φ => φ.app c
      ⟨(SSet.stdSimplex.objEquiv.symm b.unop, Quot.mk (orbitRel G P c) p), Or.inr h⟩) hA).trans ?_
    exact if_neg fun h' => absurd ((h 0).symm.trans (h' 0)) (by decide)

end Product

/-- The action of a simplicial group on its universal space is free on every set of simplices. -/
theorem smulApp_universalSpace_injective (G : SSet.{u}) [GrpObj G] {c : SimplexCategoryᵒᵖ}
    (p : (homotopyFixedPoints.universalSpace G).obj c) :
    Function.Injective fun g : G.obj c =>
      smulApp G (homotopyFixedPoints.universalSpace G) g p :=
  fun _ _ h => mulApp_right_cancel G (congrFun h 0)

end HigherCat
