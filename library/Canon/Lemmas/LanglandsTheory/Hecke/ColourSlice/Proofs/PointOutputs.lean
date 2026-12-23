import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Forget
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice

/-!
# Slices of transports to the part at an output without nodes

At an output that is no Hecke colour a chain is its tuple of points alone.  So under a chain `v`
over the part at the output, the chains over the whole have an initial one, with the points of `v`,
and the slice of the transport there is finite over the points of the algebra.

## Main results

* `LanglandsTheory.Hecke.exists_initial_slice_of_not_isHecke`
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_not_isHecke`
* `LanglandsTheory.Hecke.exists_descended_slice_of_not_isHecke`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry InfinityCat
open FactorisationOperation (Label colour labelMap)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Morphisms to a chain without nodes are determined by their operation and algebra map. -/
theorem chainHom_ext_of_not_isHecke {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (hB : ¬ (colour B.operation).isHecke = true) {φ ψ : A ⟶ B}
    (ho : ChainPoint.Hom.operation φ = ChainPoint.Hom.operation ψ)
    (hm : ChainPoint.Hom.map φ = ChainPoint.Hom.map ψ) : φ = ψ :=
  ChainPoint.Hom.ext' ho hm fun n => absurd n.isHecke hB

/-- Maps of points give morphisms to a chain without nodes. -/
theorem exists_chainHom_of_not_isHecke {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (hB : ¬ (colour B.operation).isHecke = true) (o : A.operation ⟶ B.operation)
    (m : A.algebra ⟶ B.algebra) (hp : ∀ i, B.points i = testHom m ≫ A.points (labelMap o i)) :
    ∃ φ : A ⟶ B, ChainPoint.Hom.operation φ = o ∧ ChainPoint.Hom.map φ = m :=
  ⟨⟨o, m, hp, fun n => absurd n.isHecke hB, fun {n _} _ => absurd n.isHecke hB⟩, rfl, rfl⟩

/-- The labels of a map into one of an equality. -/
theorem forall_of_labelMap_eqToHom {σ τ : FactorisationOperation.{u + 1}} (e : σ = τ)
    {P : Label σ → Prop} (h : ∀ i : Label τ, P (labelMap (eqToHom e) i)) (j : Label σ) : P j := by
  subst e
  simpa [FactorisationOperation.labelMap_id] using h j

variable
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)

omit [IsProper X.hom] in
/-- Maps of test schemes of maps of algebras compose before a point. -/
theorem testHom_comp_point {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C)
    (e : f ≫ g = h) (q : testScheme A ⟶ X) : testHom g ≫ testHom f ≫ q = testHom h ≫ q := by
  subst e
  rw [PuncturedDiscData.testHom_comp, Category.assoc]

/-- Without nodes every tuple of points with disjoint clusters is that of a chain. -/
theorem exists_chainFibre_of_not_isHecke {ρ : FactorisationOperation.{u + 1}}
    (hρ : ¬ (colour ρ).isHecke = true) {R : CommAlgCat.{u} k}
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x) :
    ∃ Z : ChainPoint.{u, u + 1} X (hopfGroup k H),
      Z.operation = ρ ∧ ∃ e : Z.algebra = R, ∀ (h : ρ = Z.operation) (i : Label Z.operation),
        Z.points i = testHom (eqToHom e.symm) ≫ x (labelMap (eqToHom h) i) := by
  obtain ⟨t⟩ : Nonempty (∀ n : ChainNode ρ, SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))) :=
    ⟨fun n => absurd n.isHecke hρ⟩
  obtain ⟨r⟩ : Nonempty (∀ (n n' : ChainNode ρ) (h : n ≤ n'),
      SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (t n') (t n)) :=
    ⟨fun n => absurd n.isHecke hρ⟩
  refine ⟨⟨ρ, R, x, hx, t, fun h => r _ _ h, fun n => absurd n.isHecke hρ,
    fun {n _ _} _ _ => absurd n.isHecke hρ⟩, rfl, rfl, fun h i => ?_⟩
  change x i = testHom (eqToHom rfl) ≫ x (labelMap (eqToHom rfl) i)
  rw [eqToHom_refl, eqToHom_refl, FactorisationOperation.labelMap_id,
    PuncturedDiscData.testHom_id, Category.id_comp]

/-- The labels of the map from an operation to the part at its output, up to equalities. -/
theorem labelMap_conj_toOutputPart {ρ τ' τ : FactorisationOperation.{u + 1}} (h : τ' = ρ)
    (e : outputPart ρ = τ) (i : Label τ) :
    (labelMap (eqToHom h.symm) (labelMap (eqToHom h ≫ toOutputPart ρ ≫ eqToHom e) i) : Label ρ) =
      (labelMap (eqToHom e) i : Label (outputPart ρ)) := by
  subst h e
  simp [FactorisationOperation.labelMap_id, labelMap_toOutputPart]

/-- The points of an image at the part at the output are those of the source. -/
theorem points_transportObj_toOutputPart {ρ : FactorisationOperation.{u + 1}}
    (a : ChainFibre k H X ρ)
    (i : Label (transportObj (chainBase k H X) hC (toOutputPart ρ) a).1.operation) :
    (transportObj (chainBase k H X) hC (toOutputPart ρ) a).1.points i =
      testHom (eqToHom (transportObj_snd (chainBase k H X) hC (toOutputPart ρ) a)) ≫
        a.1.points (labelMap (eqToHom a.2 ≫ toOutputPart ρ ≫
          eqToHom (transportObj (chainBase k H X) hC (toOutputPart ρ) a).2.symm) i) := by
  have h := (transportHom (chainBase k H X) hC (toOutputPart ρ) a).points_eq i
  have he := map_transportHom (chainBase k H X) hC (toOutputPart ρ) a
  rw [show ChainPoint.Hom.map (transportHom (chainBase k H X) hC (toOutputPart ρ) a) = _ from
      congrArg Prod.snd he,
    show ChainPoint.Hom.operation (transportHom (chainBase k H X) hC (toOutputPart ρ) a) = _ from
      congrArg Prod.fst he] at h
  exact h

/-- **Morphisms to a chain without nodes over the same operation are the maps of algebras that
take the points to the points.** -/
theorem exists_fibreHom_of_not_isHecke {σ : FactorisationOperation.{u + 1}}
    (hσ : ¬ (colour σ).isHecke = true) (a b : ChainFibre k H X σ)
    (m : a.1.algebra ⟶ b.1.algebra)
    (hp : ∀ i, b.1.points i = testHom m ≫
      a.1.points (labelMap (eqToHom (a.2.trans b.2.symm)) i)) :
    ∃ φ : a ⟶ b, ChainPoint.Hom.map φ.1 = m := by
  obtain ⟨φ, ho, hm⟩ := exists_chainHom_of_not_isHecke (fun h => hσ (b.2 ▸ h))
    (eqToHom (a.2.trans b.2.symm)) m hp
  exact ⟨⟨φ, IsHomLift.of_fac' _ _ _ a.2 b.2 (ho.trans ((eqToHom_trans a.2 b.2.symm).symm.trans
    (congrArg (eqToHom a.2 ≫ ·) (Category.id_comp (eqToHom b.2.symm)).symm)))⟩, hm⟩

/-- Morphisms over one operation to a chain without nodes are determined by their algebra maps. -/
theorem fibreHom_ext_of_not_isHecke {σ : FactorisationOperation.{u + 1}}
    (hσ : ¬ (colour σ).isHecke = true) {a b : ChainFibre k H X σ} {φ ψ : a ⟶ b}
    (h : ChainPoint.Hom.map φ.1 = ChainPoint.Hom.map ψ.1) : φ = ψ :=
  Subtype.ext (chainHom_ext_of_not_isHecke (fun h => hσ (b.2 ▸ h))
    ((chainFibre_hom_operation φ).trans (chainFibre_hom_operation ψ).symm) h)

/-- The map of algebras of a transported morphism. -/
theorem map_transportMap {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ)
    {a b : ChainFibre k H X ρ} (φ : a ⟶ b) :
    ChainPoint.Hom.map ((operationTransport (chainBase k H X) hC hC' f).map φ).1 =
      eqToHom (transportObj_snd (chainBase k H X) hC f a).symm ≫
        ChainPoint.Hom.map φ.1 ≫ eqToHom (transportObj_snd (chainBase k H X) hC f b) :=
  congrArg Prod.snd (existsUnique_transportMap (chainBase k H X) hC hC' f φ).choose_spec.1.1

/-- The points of a chain over the part at the output, read through an image. -/
theorem points_transportObj_conj {ρ : FactorisationOperation.{u + 1}} (a : ChainFibre k H X ρ)
    (v : ChainFibre k H X (outputPart ρ))
    (i : Label (transportObj (chainBase k H X) hC (toOutputPart ρ) a).1.operation) :
    v.1.points (labelMap (eqToHom
        (v.2.trans (transportObj (chainBase k H X) hC (toOutputPart ρ) a).2.symm)) i) =
      v.1.points (labelMap (eqToHom v.2) (labelMap (ρ := ρ) (eqToHom a.2.symm) (labelMap (eqToHom a.2 ≫
        toOutputPart ρ ≫ eqToHom (transportObj (chainBase k H X) hC (toOutputPart ρ) a).2.symm)
          i))) :=
  congrArg v.1.points
    ((congrArg (fun o => labelMap o i) (eqToHom_trans v.2
        (transportObj (chainBase k H X) hC (toOutputPart ρ) a).2.symm)).symm.trans
      ((FactorisationOperation.labelMap_comp _ i).trans
        (congrArg (labelMap (eqToHom v.2)) (labelMap_conj_toOutputPart a.2
          (transportObj (chainBase k H X) hC (toOutputPart ρ) a).2.symm i).symm)))

/-- **Without nodes the slice has an initial point**, with an isomorphic algebra. -/
theorem exists_initial_slice_of_not_isHecke {ρ : FactorisationOperation.{u + 1}}
    (hρ : ¬ (colour ρ).isHecke = true) (v : ChainFibre k H X (outputPart ρ)) :
    ∃ z : (sliceTotal (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)) v).obj,
      IsIso (ChainPoint.Hom.map z.2.1) ∧
        ∀ y : (sliceTotal (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)) v).obj,
          Nonempty (z ⟶ y) ∧ Subsingleton (z ⟶ y) := by
  let x : Label ρ → (testScheme v.1.algebra ⟶ X) := fun i =>
    v.1.points (labelMap (eqToHom v.2) i)
  have hx : IsClusterDisjoint X (colour ρ) x := by
    have key : ∀ {τ : FactorisationOperation.{u + 1}} (h : τ = outputPart ρ)
        (y : Label τ → (testScheme v.1.algebra ⟶ X)), IsClusterDisjoint X (colour τ) y →
        IsClusterDisjoint X (colour ρ) fun i => y (labelMap (eqToHom h) i) := by
      rintro τ rfl y hy i j hij
      rw [eqToHom_refl]
      dsimp only
      rw [FactorisationOperation.labelMap_id, FactorisationOperation.labelMap_id]
      exact hy i j hij
    exact key v.2 v.1.points v.1.disjoint
  obtain ⟨Z₀, hZ, eR, hpZ⟩ := exists_chainFibre_of_not_isHecke (H := H) hρ x hx
  let Z : ChainFibre k H X ρ := ⟨Z₀, hZ⟩
  let eZ := transportObj_snd (chainBase k H X) hC (toOutputPart ρ) Z
  have hn : ¬ (colour (outputPart ρ)).isHecke = true := hρ
  obtain ⟨g, hg⟩ := exists_fibreHom_of_not_isHecke hn v
    (transportObj (chainBase k H X) hC (toOutputPart ρ) Z) (eqToHom (eR.symm.trans eZ)) fun i => by
      refine (points_transportObj_toOutputPart hC Z i).trans
        ((congrArg (_ ≫ ·) (hpZ hZ.symm _)).trans ?_)
      refine (testHom_comp_point _ _ _ (eqToHom_trans eR.symm eZ) _).trans ?_
      exact congrArg (_ ≫ ·) (points_transportObj_conj hC Z v i).symm
  have hiso : IsIso (ChainPoint.Hom.map g.1) := by
    rw [hg]
    infer_instance
  refine ⟨⟨Z, g⟩, hiso, fun y => ?_⟩
  obtain ⟨a, γ⟩ := y
  change v ⟶ transportObj (chainBase k H X) hC (toOutputPart ρ) a at γ
  let e := transportObj_snd (chainBase k H X) hC (toOutputPart ρ) a
  let μ : v.1.algebra ⟶ a.1.algebra := ChainPoint.Hom.map γ.1 ≫ eqToHom e.symm
  have hxa : ∀ j, a.1.points j = testHom μ ≫ x (labelMap (eqToHom a.2.symm) j) := by
    have key : ∀ {τ τ' : FactorisationOperation.{u + 1}} (h : τ = ρ) (P Q : Label τ →
        (testScheme a.1.algebra ⟶ X)) (e' : outputPart ρ = τ'),
        (∀ i, P (labelMap (eqToHom h ≫ toOutputPart ρ ≫ eqToHom e') i) =
          Q (labelMap (eqToHom h ≫ toOutputPart ρ ≫ eqToHom e') i)) → ∀ j, P j = Q j := by
      rintro τ τ' rfl P Q e' hPQ j
      refine forall_of_labelMap_eqToHom e' (P := fun i => P i = Q i) (fun i => ?_) j
      have := hPQ i
      rwa [eqToHom_refl, Category.id_comp, FactorisationOperation.labelMap_comp,
        labelMap_toOutputPart] at this
    refine key a.2 _ _ (transportObj (chainBase k H X) hC (toOutputPart ρ) a).2.symm fun i => ?_
    have h₁ := (points_transportObj_toOutputPart hC a i).symm.trans ((γ.1.points_eq i).trans
      ((congrArg (fun o => _ ≫ v.1.points (labelMap o i)) (chainFibre_hom_operation γ)).trans
        (congrArg (_ ≫ ·) (points_transportObj_conj hC a v i))))
    refine Eq.trans ?_ (testHom_comp_point (ChainPoint.Hom.map γ.1) (eqToHom e.symm) μ rfl _)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) h₁)
    refine Eq.trans ?_ (testHom_comp_point (eqToHom e) (eqToHom e.symm) (𝟙 _)
      ((eqToHom_trans e e.symm).trans (eqToHom_refl _ _)) _).symm
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
  obtain ⟨χ, hχ⟩ := exists_fibreHom_of_not_isHecke hρ Z a (eqToHom eR ≫ μ) fun j => by
    refine (hxa j).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (hpZ hZ.symm _)).symm)
    refine Eq.trans ?_ (testHom_comp_point (eqToHom eR.symm) _ μ (by simp) _).symm
    refine congrArg (fun l => _ ≫ x l) ?_
    refine (congrArg (fun o => labelMap o j) ?_).trans (FactorisationOperation.labelMap_comp _ j)
    exact (eqToHom_trans hZ.symm (hZ.trans a.2.symm)).symm
  refine ⟨⟨CategoryOfElements.homMk _ _ χ (fibreHom_ext_of_not_isHecke hn ?_)⟩,
    ⟨fun φ ψ => CategoryOfElements.ext _ _ _ (fibreHom_ext_of_not_isHecke hρ ?_)⟩⟩
  · refine (congrArg₂ (· ≫ ·) hg ((map_transportMap hC hC' (toOutputPart ρ) χ).trans
      (congrArg (fun m => _ ≫ m ≫ _) hχ))).trans ?_
    simp [μ]
  · have h : ∀ m : Z ⟶ a,
        g ≫ (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)).map m = γ →
        eqToHom (eR.symm.trans eZ) ≫ eqToHom eZ.symm ≫ ChainPoint.Hom.map m.1 ≫ eqToHom e =
          ChainPoint.Hom.map γ.1 := fun m hm =>
      (congrArg₂ (· ≫ ·) hg (map_transportMap hC hC' (toOutputPart ρ) m)).symm.trans
        (congrArg (fun n => ChainPoint.Hom.map n.1) hm)
    have := (h φ.1 φ.2).trans (h ψ.1 ψ.2).symm
    exact (cancel_mono _).1 ((cancel_epi _).1 ((cancel_epi _).1 this))

/-- **Without nodes the slices of the transport to the part at the output are universally left
adjointable.** -/
theorem isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_not_isHecke [CharZero k]
    {ρ : FactorisationOperation.{u + 1}} (hρ : ¬ (colour ρ).isHecke = true)
    (v : ChainFibre k H X (outputPart ρ)) (hv : Algebra.FiniteType k v.1.algebra)
    (hv' : IsReduced v.1.algebra) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (sliceMap (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)) v)) := by
  obtain ⟨z, hz, huniq⟩ := exists_initial_slice_of_not_isHecke hC hC' hρ v
  refine isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_finite
    (V := operationFibre (chainBase k H X) hC hC' (outputPart ρ)) _ v hv hv' z
    (fun y _ => huniq y) ?_
  exact RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (C := CommAlgCat.{u} k) (ChainPoint.Hom.map z.2.1)).2

/-- Their points descend to reduced algebras of finite type. -/
theorem exists_descended_slice_of_not_isHecke
    {ρ : FactorisationOperation.{u + 1}} (hρ : ¬ (colour ρ).isHecke = true)
    (v : ChainFibre k H X (outputPart ρ)) (hv : Algebra.FiniteType k v.1.algebra)
    (hv' : IsReduced v.1.algebra)
    (x : (sliceTotal (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)) v).obj) :
    ∃ y : (sliceTotal (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)) v).obj,
      Nonempty (y ⟶ x) ∧ Algebra.FiniteType k y.1.1.algebra ∧ IsReduced y.1.1.algebra := by
  obtain ⟨z, hz, huniq⟩ := exists_initial_slice_of_not_isHecke hC hC' hρ v
  have e : z.1.1.algebra ≅ v.1.algebra := eqToIso
    (transportObj_snd (chainBase k H X) hC (toOutputPart ρ) z.1) ≪≫
      (asIso (ChainPoint.Hom.map z.2.1)).symm
  exact ⟨z, (huniq x).1, hv.equiv (CommAlgCat.algEquivOfIso e).symm,
    isReduced_of_injective (CommAlgCat.algEquivOfIso e) (CommAlgCat.algEquivOfIso e).injective⟩

end LanglandsTheory.Hecke

end
