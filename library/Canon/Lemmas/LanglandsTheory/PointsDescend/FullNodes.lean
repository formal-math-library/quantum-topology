import Canon.Lemmas.LanglandsSpectral.HK.ChainPointPush

/-!
# Chains from their nodes around all labels

Every node is the restriction of one around all labels, punctured also at the labels away from it,
and this is monotone.  So bundles at the nodes around all labels over an algebra, with their
restrictions and compatible maps from those of a chain over a larger one, are those of a chain that
maps to it.

## Main definitions

* `LanglandsTheory.PointsDescend.fullNode`: a node around all labels.
* `LanglandsTheory.PointsDescend.changeDisc`: a disc of a node over larger parameters.
* `LanglandsTheory.PointsDescend.FrameDescends`: a section of a bundle comes from the source of a
  morphism of chains.

## Main results

* `LanglandsTheory.PointsDescend.hatNode_le`, `LanglandsTheory.PointsDescend.hatNode_mono`
* `LanglandsTheory.PointsDescend.exists_chainPoint_of_fullNodes`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands LanglandsStatement
open FactorisationOperation (Near heckeInputs Precedes Label colour)

namespace LanglandsTheory.PointsDescend

variable {ρ : FactorisationOperation.{w}}

/-- A set of inputs whose modifications can have been made. -/
abbrev InputSet (ρ : FactorisationOperation.{w}) : Type :=
  {U : Set (Fin ρ.src.index.card) //
    U ⊆ heckeInputs ρ ∧ ∀ a b, Precedes ρ a b → b ∈ U → a ∈ U}

/-- A node around all labels. -/
@[reducible] def fullNode (hH : (colour ρ).isHecke = true) (U : InputSet ρ) (P : Set (Label ρ)) :
    ChainNode ρ :=
  ⟨Set.univ, P, U.1, hH, Set.subset_univ _, U.2.1, U.2.2⟩

/-- The inputs of a node. -/
@[reducible] def nodeInputs (n : ChainNode ρ) : InputSet ρ :=
  ⟨n.inputs, n.inputs_subset, n.mem_of_precedes⟩

/-- The labels punctured in the node around all labels over a node. -/
@[reducible] def hatPunctured (n : ChainNode ρ) : Set (Label ρ) :=
  n.punctured ∪ {j | ¬ Near ρ n.support j}

/-- The node around all labels over a node. -/
@[reducible] def hatNode (n : ChainNode ρ) : ChainNode ρ :=
  fullNode n.isHecke (nodeInputs n) (hatPunctured n)

/-- A node is a restriction of the node around all labels over it. -/
theorem hatNode_le (n : ChainNode ρ) : hatNode n ≤ n :=
  ⟨Set.subset_univ _, fun _ hj hn => hj.elim id fun h => absurd hn h,
    fun _ ha => absurd Iff.rfl ha⟩

/-- The node around all labels over a node is monotone. -/
theorem hatNode_mono {n n' : ChainNode ρ} (h : n ≤ n') : hatNode n ≤ hatNode n' := by
  have hnear : ∀ {j}, Near ρ n'.support j → Near ρ n.support j := fun ⟨i, hi, hj⟩ =>
    ⟨i, h.1 hi, hj⟩
  refine ⟨subset_rfl, fun j hj _ => ?_, fun a ha j hj _ => ?_⟩
  · by_cases hn : Near ρ n'.support j
    · exact Or.inl (h.2.1 j (hj.elim id fun hj => absurd (hnear hn) hj) hn)
    · exact Or.inr hn
  · by_cases hn : Near ρ n'.support j
    · exact Or.inl (h.2.2 a ha j hj hn)
    · exact Or.inr hn

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The disc of a node over larger parameters. -/
@[reducible] def changeDisc {R R' : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
    {y : Label ρ → (testScheme R' ⟶ X)} (φ : R ⟶ R') (hy : ∀ l, y l = testHom φ ≫ x l)
    (n : ChainNode ρ) : n.disc x ⟶ n.disc y where
  map := φ
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x i, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩, (hy i).symm⟩
  mem_punctured p hp := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, hy i⟩)

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A section of the bundle at a node of the target of a morphism comes from one at the lifted node
of the source. -/
def FrameDescends {C A : ChainPoint.{u, w} X G} (f : ChainPoint.Hom C A)
    (n : ChainNode A.operation)
    (s' : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc A.points)) ⟶
      (A.torsor n).tot) : Prop :=
  ∃ s : testScheme (PuncturedDiscData.functionsFunctor.obj ((n.lift f.operation).disc C.points)) ⟶
      (C.torsor (n.lift f.operation)).tot,
    s ≫ (C.torsor _).proj = 𝟙 _ ∧ s' ≫ (f.torsor n).hom =
      functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n) ≫ s

/-- The node around all labels without punctures restricts to every node with its inputs. -/
theorem fullNode_empty_le (n : ChainNode ρ) : fullNode n.isHecke (nodeInputs n) ∅ ≤ n :=
  ⟨Set.subset_univ _, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩

/-- A chain is given by its bundles, their restrictions and compatible maps from those of a chain
over larger parameters, and sections of those bundles are its sections. -/
theorem exists_chainPoint_of_bundles (A : ChainPoint.{u, w} X G) {R : CommAlgCat.{u} k}
    (φ : R ⟶ A.algebra) (x : Label A.operation → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour A.operation) x) (hy : ∀ l, A.points l = testHom φ ≫ x l)
    (t : ∀ n : ChainNode A.operation,
      SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))))
    (r : ∀ (n n' : ChainNode A.operation) (h : n ≤ n'),
      SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (t n') (t n))
    (hrefl : ∀ n, (r n n le_rfl).hom = 𝟙 _)
    (htrans : ∀ (n n' n'' : ChainNode A.operation) (h : n ≤ n') (h' : n' ≤ n''),
      (r n' n'' h').hom ≫ (r n n' h).hom = (r n n'' (h.trans h')).hom)
    (e : ∀ n, SchemeTorsor.MapOver (functionsTestHom X (changeDisc φ hy n)) (A.torsor n) (t n))
    (hnat : ∀ (n n' : ChainNode A.operation) (h : n ≤ n'),
      (A.restrict h).hom ≫ (e n).hom = (e n').hom ≫ (r n n' h).hom) :
    ∃ (C : ChainPoint.{u, w} X G) (f : ChainPoint.Hom C A) (hop : C.operation = A.operation)
      (hal : C.algebra = R), f.operation = eqToHom hop ∧ f.map = eqToHom hal ≫ φ ∧
      ∀ n s' s, s ≫ (t n).proj = 𝟙 _ →
        s' ≫ (e n).hom = functionsTestHom X (changeDisc φ hy n) ≫ s → FrameDescends f n s' := by
  let C : ChainPoint.{u, w} X G :=
    LanglandsSpectral.ChainPoint.ofRestrictions x hx t r hrefl htrans
  have hp : ∀ i, A.points i =
      testHom φ ≫ C.points (FactorisationOperation.labelMap (𝟙 A.operation) i) := fun i =>
    (hy i).trans (congrArg (fun j => testHom φ ≫ x j) (FactorisationOperation.labelMap_id i).symm)
  let f : ChainPoint.Hom C A :=
    { operation := 𝟙 A.operation
      map := φ
      points_eq := hp
      torsor := fun n =>
        (e n).compOver (r (n.lift (𝟙 A.operation)) n (ChainNode.lift_id n).le)
          (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx (ChainNode.lift_id n).le)
            (changeDisc φ hy n) _ (Category.id_comp _))
      naturality := fun {n n'} h => by
        show (A.restrict h).hom ≫ (e n).hom ≫ (r _ n _).hom =
          ((e n').hom ≫ (r _ n' _).hom) ≫ (r _ _ _).hom
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hnat n n' h))).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            ((htrans _ n n' (ChainNode.lift_id n).le h).trans
              (htrans _ _ n' (ChainNode.lift_monotone _ h) (ChainNode.lift_id n').le).symm)).trans
            (Category.assoc _ _ _).symm)) }
  refine ⟨C, f, rfl, rfl, rfl, (Category.id_comp φ).symm, fun n s' s hs hss => ?_⟩
  let l : n ≤ n.lift (𝟙 A.operation) := (ChainNode.lift_id n).ge
  let l' : n.lift (𝟙 A.operation) ≤ n := (ChainNode.lift_id n).le
  refine ⟨functionsTestHom X (ChainNode.discHom hx l) ≫ s ≫ (r _ n l').hom, ?_, ?_⟩
  · show (functionsTestHom X (ChainNode.discHom hx l) ≫ s ≫ (r _ n l').hom) ≫ (t _).proj = 𝟙 _
    refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (s ≫ ·) (r _ n l').isPullback.w).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hs).trans (Category.id_comp _))))))).trans ?_)
    refine (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx l') (ChainNode.discHom hx l)
      (𝟙 _) (Category.id_comp _)).trans ?_
    rw [functionsTestHom, CategoryTheory.Functor.map_id]
    exact PuncturedDiscData.testHom_id _
  · show s' ≫ (e n).hom ≫ (r _ n l').hom = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hss).trans
      ((Category.assoc _ _ _).trans ?_))
    refine Eq.trans (congrArg (· ≫ s ≫ (r _ n l').hom) ?_) (Category.assoc _ _ _)
    exact (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx l)
      (ChainPoint.liftDiscHom (A := C) (B := A) (𝟙 A.operation) φ hp n)
      (changeDisc φ hy n) (Category.id_comp _)).symm

/-- A chain is given by bundles at its nodes over those at the nodes around all labels. -/
theorem exists_chainPoint_of_covers (A : ChainPoint.{u, w} X G)
    (hH : (colour A.operation).isHecke = true) {R : CommAlgCat.{u} k} (φ : R ⟶ A.algebra)
    (x : Label A.operation → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour A.operation) x) (hy : ∀ l, A.points l = testHom φ ≫ x l)
    (t : ∀ (U : InputSet A.operation) (P : Set (Label A.operation)),
      SchemeTorsor G
        (testScheme (PuncturedDiscData.functionsFunctor.obj ((fullNode hH U P).disc x))))
    (r : ∀ (U U' : InputSet A.operation) (P P' : Set (Label A.operation))
      (h : fullNode hH U P ≤ fullNode hH U' P'),
      SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (t U' P') (t U P))
    (hrefl : ∀ U P, (r U U P P le_rfl).hom = 𝟙 _)
    (htrans : ∀ U U' U'' P P' P'' (h : fullNode hH U P ≤ fullNode hH U' P')
      (h' : fullNode hH U' P' ≤ fullNode hH U'' P''),
      (r U' U'' P' P'' h').hom ≫ (r U U' P P' h).hom = (r U U'' P P'' (h.trans h')).hom)
    (e : ∀ U P, SchemeTorsor.MapOver (functionsTestHom X (changeDisc φ hy (fullNode hH U P)))
      (A.torsor (fullNode hH U P)) (t U P))
    (hnat : ∀ U U' P P' (h : fullNode hH U P ≤ fullNode hH U' P'),
      (A.restrict h).hom ≫ (e U P).hom = (e U' P').hom ≫ (r U U' P P' h).hom)
    (T : ∀ n : ChainNode A.operation,
      SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))))
    (π : ∀ n : ChainNode A.operation,
      SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx (hatNode_le n))) (T n)
        (t (nodeInputs n) (hatPunctured n))) :
    ∃ (C : ChainPoint.{u, w} X G) (f : ChainPoint.Hom C A) (hop : C.operation = A.operation)
      (hal : C.algebra = R), f.operation = eqToHom hop ∧ f.map = eqToHom hal ≫ φ ∧
      ∀ n s' s, s' ≫ (A.torsor n).proj = 𝟙 _ → s ≫ (t (nodeInputs n) ∅).proj = 𝟙 _ →
        s' ≫ (A.restrict (fullNode_empty_le n)).hom ≫ (e (nodeInputs n) ∅).hom =
          functionsTestHom X
            (changeDisc φ hy _ ≫ ChainNode.discHom A.disjoint (fullNode_empty_le n)) ≫ s →
        FrameDescends f n s' := by
  have hρex : ∀ (n n' : ChainNode A.operation) (h : n ≤ n'),
      ∃ m : SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (T n') (T n),
        m.hom ≫ (π n).hom = (π n').hom ≫ (r _ _ _ _ (hatNode_mono h)).hom := fun n n' h =>
    ⟨(π n).lift ((π n').comp (r _ _ _ _ (hatNode_mono h)))
      (functionsTestHom X (ChainNode.discHom hx h))
      ((ChainPoint.functionsTestHom_comp (ChainNode.discHom hx (hatNode_le n))
          (ChainNode.discHom hx h) (ChainNode.discHom hx ((hatNode_le n).trans h))
          (Category.id_comp _)).trans
        (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx (hatNode_mono h))
          (ChainNode.discHom hx (hatNode_le n')) _ (Category.id_comp _)).symm),
      SchemeTorsor.MapOver.lift_hom_fst (π n) _ _ _⟩
  choose ρT hρ using hρex
  have hAex : ∀ n : ChainNode A.operation,
      ∃ m : SchemeTorsor.MapOver (functionsTestHom X (changeDisc φ hy n)) (A.torsor n) (T n),
        m.hom ≫ (π n).hom =
          (A.restrict (hatNode_le n)).hom ≫ (e (nodeInputs n) (hatPunctured n)).hom := fun n =>
    ⟨(π n).lift ((A.restrict (hatNode_le n)).comp (e (nodeInputs n) (hatPunctured n)))
      (functionsTestHom X (changeDisc φ hy n))
      ((ChainPoint.functionsTestHom_comp (ChainNode.discHom hx (hatNode_le n)) (changeDisc φ hy n)
          (ChainNode.discHom hx (hatNode_le n) ≫ changeDisc φ hy n) rfl).trans
        (ChainPoint.functionsTestHom_comp (changeDisc φ hy (hatNode n))
          (ChainNode.discHom A.disjoint (hatNode_le n)) _
          ((Category.comp_id φ).trans (Category.id_comp φ).symm)).symm),
      SchemeTorsor.MapOver.lift_hom_fst (π n) _ _ _⟩
  choose toA hA using hAex
  have hrefl' : ∀ n, (ρT n n le_rfl).hom = 𝟙 _ := fun n => by
    refine (π n).isPullback.hom_ext ?_ ((ρT n n le_rfl).isPullback.w.trans ?_)
    · rw [hρ, hrefl, Category.comp_id, Category.id_comp]
    · have he : functionsTestHom X (ChainNode.discHom hx (le_refl n)) = 𝟙 _ := by
        rw [show ChainNode.discHom hx (le_refl n) = 𝟙 _ from PuncturedDiscData.Hom.ext rfl]
        show testHom _ = _
        rw [CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]
      rw [he, Category.comp_id, Category.id_comp]
  have htrans' : ∀ n n' n'' (h : n ≤ n') (h' : n' ≤ n''),
      (ρT n' n'' h').hom ≫ (ρT n n' h).hom = (ρT n n'' (h.trans h')).hom := fun n n' n'' h h' => by
    refine (π n).isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hρ, ← Category.assoc, hρ, Category.assoc, htrans, hρ]
    · refine Eq.trans ?_ (ρT n n'' (h.trans h')).isPullback.w.symm
      rw [Category.assoc, (ρT n n' h).isPullback.w, ← Category.assoc,
        (ρT n' n'' h').isPullback.w, Category.assoc]
      exact congrArg (_ ≫ ·) (ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _))
  have hnat' : ∀ n n' (h : n ≤ n'),
      (A.restrict h).hom ≫ (toA n).hom = (toA n').hom ≫ (ρT n n' h).hom := fun n n' h => by
    refine (π n).isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hA, hρ, ← Category.assoc, ← Category.assoc, hA,
        A.restrict_trans, Category.assoc, ← hnat, ← Category.assoc, A.restrict_trans]
    · rw [Category.assoc, Category.assoc, (toA n).isPullback.w, (ρT n n' h).isPullback.w,
        ← Category.assoc, ← Category.assoc, (A.restrict h).isPullback.w,
        (toA n').isPullback.w, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·)
        ((ChainPoint.functionsTestHom_comp (changeDisc φ hy n)
            (ChainNode.discHom A.disjoint h) (changeDisc φ hy n ≫ ChainNode.discHom A.disjoint h)
            rfl).trans
          (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx h) (changeDisc φ hy n')
            _ ((Category.id_comp φ).trans (Category.comp_id φ).symm)).symm)
  obtain ⟨C, f, hop, hal, h₁, h₂, hf⟩ :=
    exists_chainPoint_of_bundles A φ x hx hy T ρT hrefl' htrans' toA hnat'
  refine ⟨C, f, hop, hal, h₁, h₂, fun n s' s hs' hs hss => ?_⟩
  let h₀ : fullNode hH (nodeInputs n) ∅ ≤ hatNode n := fullNode_empty_le (hatNode n)
  let u := r (nodeInputs n) (nodeInputs n) ∅ (hatPunctured n) h₀
  let sh := u.isPullback.lift (functionsTestHom X (ChainNode.discHom hx h₀) ≫ s) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hsh : sh ≫ (t _ _).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  let sn := (π n).isPullback.lift (functionsTestHom X (ChainNode.discHom hx (hatNode_le n)) ≫ sh)
    (𝟙 _) (by rw [Category.assoc, hsh, Category.comp_id, Category.id_comp])
  have hsn : sn ≫ (T n).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  refine hf n s' sn hsn ((π n).isPullback.hom_ext (u.isPullback.hom_ext ?_ ?_) ?_)
  · simp only [Category.assoc]
    rw [← Category.assoc (toA n).hom, hA, Category.assoc, ← hnat,
      ← Category.assoc (A.restrict (hatNode_le n)).hom, A.restrict_trans, hss,
      ← Category.assoc sn, IsPullback.lift_fst, Category.assoc, IsPullback.lift_fst,
      ← Category.assoc (functionsTestHom X (ChainNode.discHom hx (hatNode_le n))),
      ← Category.assoc]
    refine congrArg (· ≫ s) ?_
    rw [ChainPoint.functionsTestHom_comp (ChainNode.discHom hx h₀)
      (ChainNode.discHom hx (hatNode_le n)) (ChainNode.discHom hx (h₀.trans (hatNode_le n)))
      (Category.id_comp _)]
    exact (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx _) (changeDisc φ hy n) _
      ((Category.id_comp φ).trans (Category.comp_id φ).symm)).symm
  · simp only [Category.assoc]
    rw [← Category.assoc (toA n).hom, hA, Category.assoc, (e _ _).isPullback.w,
      ← Category.assoc (A.restrict _).hom, (A.restrict _).isPullback.w, ← Category.assoc sn,
      IsPullback.lift_fst]
    simp only [Category.assoc]
    rw [← Category.assoc s', hs', hsh, Category.id_comp, Category.comp_id]
    exact (ChainPoint.functionsTestHom_comp (changeDisc φ hy _)
        (ChainNode.discHom A.disjoint (hatNode_le n)) (changeDisc φ hy _ ≫ _) rfl).trans
      (ChainPoint.functionsTestHom_comp (ChainNode.discHom hx (hatNode_le n)) (changeDisc φ hy n) _
        ((Category.id_comp φ).trans (Category.comp_id φ).symm)).symm
  · rw [Category.assoc, Category.assoc, (toA n).isPullback.w, hsn, ← Category.assoc, hs',
      Category.id_comp, Category.comp_id]


/-- **A chain is given by its bundles at the nodes around all labels.** -/
theorem exists_chainPoint_of_fullNodes (A : ChainPoint.{u, w} X G)
    (hH : (colour A.operation).isHecke = true) {R : CommAlgCat.{u} k} (φ : R ⟶ A.algebra)
    (x : Label A.operation → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour A.operation) x) (hy : ∀ l, A.points l = testHom φ ≫ x l)
    (t : ∀ (U : InputSet A.operation) (P : Set (Label A.operation)),
      SchemeTorsor G
        (testScheme (PuncturedDiscData.functionsFunctor.obj ((fullNode hH U P).disc x))))
    (r : ∀ (U U' : InputSet A.operation) (P P' : Set (Label A.operation))
      (h : fullNode hH U P ≤ fullNode hH U' P'),
      SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (t U' P') (t U P))
    (hrefl : ∀ U P, (r U U P P le_rfl).hom = 𝟙 _)
    (htrans : ∀ U U' U'' P P' P'' (h : fullNode hH U P ≤ fullNode hH U' P')
      (h' : fullNode hH U' P' ≤ fullNode hH U'' P''),
      (r U' U'' P' P'' h').hom ≫ (r U U' P P' h).hom = (r U U'' P P'' (h.trans h')).hom)
    (e : ∀ U P, SchemeTorsor.MapOver (functionsTestHom X (changeDisc φ hy (fullNode hH U P)))
      (A.torsor (fullNode hH U P)) (t U P))
    (hnat : ∀ U U' P P' (h : fullNode hH U P ≤ fullNode hH U' P'),
      (A.restrict h).hom ≫ (e U P).hom = (e U' P').hom ≫ (r U U' P P' h).hom) :
    ∃ (C : ChainPoint.{u, w} X G) (f : ChainPoint.Hom C A) (hop : C.operation = A.operation)
      (hal : C.algebra = R), f.operation = eqToHom hop ∧ f.map = eqToHom hal ≫ φ ∧
      ∀ n s' s, s' ≫ (A.torsor n).proj = 𝟙 _ → s ≫ (t (nodeInputs n) ∅).proj = 𝟙 _ →
        s' ≫ (A.restrict (fullNode_empty_le n)).hom ≫ (e (nodeInputs n) ∅).hom =
          functionsTestHom X
            (changeDisc φ hy _ ≫ ChainNode.discHom A.disjoint (fullNode_empty_le n)) ≫ s →
        FrameDescends f n s' :=
  exists_chainPoint_of_covers A hH φ x hx hy t r hrefl htrans e hnat _
    fun n => SchemeTorsor.MapOver.ofPullback (t (nodeInputs n) (hatPunctured n)) _

end LanglandsTheory.PointsDescend
