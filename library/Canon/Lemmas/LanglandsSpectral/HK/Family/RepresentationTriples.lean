import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.LanglandsSpectral.HK.Family.TupleArrows

/-!
# Triples of a tuple, an arrow and an incidence

A triple over a relabelled tuple is obtained from one over the tuple by keeping the arrow of
algebras and the point and forgetting the change of operation. Over one tuple this forgets the
change of operation of every triple, and is joined to the identity by a homotopy over constant
algebras.

## Main results

* `LanglandsSpectral.exists_transfer`: the relabelled triples.
* `LanglandsSpectral.exists_transfer_homotopy`: the homotopy to the identity.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K C M : SSet.{u + 1}}

/-- A morphism of tuples that relabels and does not change the algebra. -/
structure IsTupleRelabelling {a b : (operationTupleFunctor X).Elements} (φ : a ⟶ b) : Prop where
  /-- The operation relabels. -/
  relabelling : IsRelabelling φ.1.1
  /-- The algebra stays. -/
  algebra : ∃ e, φ.1.2 = eqToHom e

/-- An identification of tuples relabels. -/
theorem IsTupleRelabelling.of_eqToHom {a b : (operationTupleFunctor X).Elements} (h : a = b) :
    IsTupleRelabelling (eqToHom h) := by
  subst h
  exact ⟨IsRelabelling.of_eqToHom rfl, rfl, rfl⟩

/-- Relabellings of tuples compose. -/
theorem IsTupleRelabelling.comp {a b c : (operationTupleFunctor X).Elements} {φ : a ⟶ b}
    {ψ : b ⟶ c} (h : IsTupleRelabelling φ) (h' : IsTupleRelabelling ψ) :
    IsTupleRelabelling (φ ≫ ψ) := by
  refine ⟨h.relabelling.comp h'.relabelling, ?_⟩
  obtain ⟨e, he⟩ := h.algebra
  obtain ⟨e', he'⟩ := h'.algebra
  exact ⟨e.trans e', (congrArg₂ (· ≫ ·) he he').trans (eqToHom_trans e e')⟩

/-- The triples over a map to the tuples, with an incidence at the end of the arrow. -/
abbrev Triples (q : K ⟶ (operationTuples X).left) : SSet.{u + 1} :=
  arrowTriples q (operationIncidence X).hom

/-- The homotopy of algebras of the arrows of the triples. -/
abbrev tripleAlgebras (q : K ⟶ (operationTuples X).left) :
    Triples q ⊗ Δ[1] ⟶ animatedAlgebras k :=
  toHomotopy (tripleArrow q (operationIncidence X).hom) ≫ (operationTuples X).hom ≫ snd _ _

/-- A vertex of the incidences is a pair with a point in the graphs of its tuple. -/
theorem exists_incidence_app (ν : M ⟶ (operationIncidence X).left) (m : M _⦋0⦌) :
    ∃ e : (operationPairFunctor X).Elements, operationIncidenceProperty X e ∧
      (NatTrans.mapElements (operationPairTuple X)).obj e =
        nerveEquiv (((ν ≫ (operationIncidence X).hom) ≫ tupleChains X).app _ m) ∧
      (pairPointFunctor X).obj e = nerveEquiv ((ν ≫ incidencePoints X).app _ m) := by
  let c := nerveEquiv ((ν ≫ pullback.snd (reducedChains (k := k))
    (nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)))).app _ m)
  refine ⟨c.1, c.2, ?_, rfl⟩
  rw [Category.assoc, ← incidencePairs_tuple]
  rfl

/-- Maps into triples with the same point, arrow and point of the curve are equal. -/
theorem triples_hom_ext {q : K ⟶ (operationTuples X).left} {a b : M ⟶ Triples q}
    (h₁ : a ≫ triplePoint q _ = b ≫ triplePoint q _)
    (h₂ : a ≫ tripleArrow q _ = b ≫ tripleArrow q _)
    (h₃ : a ≫ tripleEnd q _ ≫ incidencePoints X = b ≫ tripleEnd q _ ≫ incidencePoints X) :
    a = b := by
  refine triples_ext h₁ h₂ (incidence_hom_ext ?_ ((Category.assoc _ _ _).trans
    (h₃.trans (Category.assoc _ _ _).symm)))
  rw [Category.assoc, Category.assoc, ← tripleArrow_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ target _) h₂).trans
    (Category.assoc _ _ _))

/-- Maps into triples from a point, an arrow out of it and a point of the curve that is incident
to the end of the arrow. -/
theorem exists_triples (q : K ⟶ (operationTuples X).left) (x : M ⟶ K)
    (r : M ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (operationTuples X).left)
    (h₁ : x ≫ q = r ≫ source _)
    (z : M ⟶ nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
    (hz : z ≫ nerveMap (CategoryOfElements.π _) =
      (r ≫ target _) ≫ tupleChains X ≫ tupleAlgebras X)
    (h : ∀ m : M _⦋0⦌, ∃ e : (operationPairFunctor X).Elements, operationIncidenceProperty X e ∧
      (NatTrans.mapElements (operationPairTuple X)).obj e =
        nerveEquiv (((r ≫ target _) ≫ tupleChains X).app _ m) ∧
      (pairPointFunctor X).obj e = nerveEquiv (z.app _ m)) :
    ∃ P : M ⟶ Triples q, P ≫ triplePoint q _ = x ∧ P ≫ tripleArrow q _ = r ∧
      P ≫ tripleEnd q _ ≫ incidencePoints X = z := by
  obtain ⟨ν, hν, hνz⟩ := exists_incidence_lift (r ≫ target _) z hz h
  refine ⟨triplesLift q _ x r ν h₁ hν.symm, triplesLift_point _ _ _ _ _ _ _,
    triplesLift_arrow _ _ _ _ _ _ _, ?_⟩
  exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans hνz

variable (X) in
/-- The algebras of the points of incidences are those of their tuples. -/
theorem incidencePoints_π :
    incidencePoints X ≫ nerveMap (CategoryOfElements.π _) =
      (operationIncidence X).hom ≫ tupleChains X ≫ tupleAlgebras X := by
  rw [← Category.assoc (operationIncidence X).hom, ← incidencePairs_tuple, Category.assoc]
  rfl

/-- The end of a triple lies over the end of its arrow. -/
theorem tripleEnd_hom (q : K ⟶ (operationTuples X).left) :
    tripleEnd q (operationIncidence X).hom ≫ (operationIncidence X).hom =
      ι₁ ≫ toHomotopy (tripleArrow q (operationIncidence X).hom) :=
  (tripleArrow_comp q (operationIncidence X).hom).symm.trans (comp_target _)

/-- The start of the arrow of a triple is its point. -/
theorem tripleArrow_start (q : K ⟶ (operationTuples X).left) :
    ι₀ ≫ toHomotopy (tripleArrow q (operationIncidence X).hom) =
      triplePoint q (operationIncidence X).hom ≫ q :=
  (comp_source _).symm.trans (triplePoint_comp q (operationIncidence X).hom).symm

/-- **The relabelled triples**: the arrow keeps its algebras and its operation becomes that of
the new point. -/
theorem exists_transfer (qK : K ⟶ (operationTuples X).left) (qC : C ⟶ (operationTuples X).left)
    (c : K ⟶ C)
    (halg : c ≫ qC ≫ (operationTuples X).hom ≫ snd _ _ =
      qK ≫ (operationTuples X).hom ≫ snd _ _)
    (hrel : ∀ v : K _⦋0⦌, ∃ φ : nerveEquiv ((qK ≫ tupleChains X).app _ v) ⟶
      nerveEquiv (((c ≫ qC) ≫ tupleChains X).app _ v), IsTupleRelabelling φ) :
    ∃ G : Triples qK ⟶ Triples qC, G ≫ triplePoint qC _ = triplePoint qK _ ≫ c ∧
      toHomotopy (G ≫ tripleArrow qC _) ≫ (operationTuples X).hom =
        lift (fst _ _ ≫ (triplePoint qK _ ≫ c ≫ qC) ≫ (operationTuples X).hom ≫ fst _ _)
          (tripleAlgebras qK) ∧
      G ≫ tripleEnd qC _ ≫ incidencePoints X = tripleEnd qK _ ≫ incidencePoints X := by
  let g := lift (fst (Triples qK) Δ[1] ≫ (triplePoint qK _ ≫ c ≫ qC) ≫
    (operationTuples X).hom ≫ fst _ _) (tripleAlgebras qK)
  obtain ⟨r, hrs, hrg⟩ := exists_tupleArrow (triplePoint qK _ ≫ c ≫ qC) g (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc ι₀, lift_fst, ι₀_fst_assoc]
    · rw [Category.assoc, Category.assoc ι₀, lift_snd, Category.assoc, Category.assoc,
        reassoc_of% (tripleArrow_start qK)]
      simp only [Category.assoc, halg])
  have halg₁ : toHomotopy r ≫ (operationTuples X).hom ≫ snd _ _ = tripleAlgebras qK := by
    rw [← Category.assoc, hrg, lift_snd]
  have hop : toHomotopy r ≫ (operationTuples X).hom ≫ fst _ _ =
      fst _ _ ≫ (triplePoint qK _ ≫ c ≫ qC) ≫ (operationTuples X).hom ≫ fst _ _ := by
    rw [← Category.assoc, hrg, lift_fst]
  obtain ⟨P, hP₁, hP₂, hP₃⟩ := exists_triples qC (triplePoint qK _ ≫ c) r
    (by rw [Category.assoc, hrs]) (tripleEnd qK _ ≫ incidencePoints X) (by
      rw [Category.assoc, incidencePoints_π, ← Category.assoc, tripleEnd_hom, comp_target,
        tupleChains_algebras, Category.assoc, Category.assoc, reassoc_of% halg₁]) (fun m => by
    obtain ⟨e, he, heb, hez⟩ := exists_incidence_app (tripleEnd qK _) m
    let β := toHomotopy (tripleArrow qK (operationIncidence X).hom)
    let β' := toHomotopy r
    obtain ⟨φ, hφ⟩ := hrel ((triplePoint qK _).app _ m)
    have hs : nerveEquiv ((β ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m)) =
        nerveEquiv ((qK ≫ tupleChains X).app _ ((triplePoint qK _).app _ m)) :=
      congrArg (fun f : Triples qK ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m))
        (tripleArrow_start qK)
    have hs' : nerveEquiv (((c ≫ qC) ≫ tupleChains X).app _ ((triplePoint qK _).app _ m)) =
        nerveEquiv ((β' ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 _).app _ m)) :=
      congrArg (fun f : Triples qK ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m))
        ((hrs.symm.trans (comp_source _)) : triplePoint qK _ ≫ c ≫ qC = ι₀ ≫ toHomotopy r)
    have hψ : IsTupleRelabelling (eqToHom hs ≫ φ ≫ eqToHom hs') :=
      (IsTupleRelabelling.of_eqToHom hs).comp (hφ.comp (IsTupleRelabelling.of_eqToHom hs'))
    obtain ⟨eo, heo⟩ := tupleMorphism_fst_of_const hop m
    obtain ⟨e₀, e₁, he₁⟩ := tupleMorphism_snd (β := β) (β' := β') halg₁.symm m
    obtain ⟨e₂, he₂⟩ := hψ.algebra
    obtain ⟨e', he', heb', hez'⟩ := IsRelabelling.exists_incidence
      (tupleMorphism (vertexEdge m) β)
      ((eqToHom hs ≫ φ ≫ eqToHom hs') ≫ tupleMorphism (vertexEdge m) β')
      (hψ.relabelling.comp (heo ▸ IsRelabelling.of_eqToHom eo)) e₁
      (he₁.trans (congrArg (· ≫ _) he₂.symm)) e he
      (heb.trans (congrArg (fun f : Triples qK ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m))
        (tripleEnd_hom qK)))
    refine ⟨e', he', heb'.trans ?_, hez'.trans hez⟩
    exact (congrArg (fun f : Triples qK ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ m))
      (comp_target r)).symm)
  exact ⟨P, hP₁, by rw [hP₂]; exact hrg, hP₃⟩

/-- **Forgetting the change of operation is homotopic to the identity** over constant algebras. -/
theorem exists_transfer_homotopy (q : C ⟶ (operationTuples X).left) (R : Triples q ⟶ Triples q)
    (hR₁ : R ≫ triplePoint q _ = triplePoint q _)
    (hR₂ : toHomotopy (R ≫ tripleArrow q _) ≫ (operationTuples X).hom =
      lift (fst _ _ ≫ (triplePoint q _ ≫ q) ≫ (operationTuples X).hom ≫ fst _ _)
        (tripleAlgebras q))
    (hR₃ : R ≫ tripleEnd q _ ≫ incidencePoints X = tripleEnd q _ ≫ incidencePoints X) :
    ∃ Φ : Triples q ⊗ Δ[1] ⟶ Triples q, ι₀ ≫ Φ = R ∧ ι₁ ≫ Φ = 𝟙 _ ∧
      Φ ≫ tripleEnd q _ ≫ (operationIncidence X).hom ≫ (operationTuples X).hom ≫ snd _ _ =
        fst _ _ ≫ tripleEnd q _ ≫ (operationIncidence X).hom ≫ (operationTuples X).hom ≫
          snd _ _ := by
  let β := toHomotopy (tripleArrow q (operationIncidence X).hom)
  let g : (Triples q ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k :=
    lift ((α_ _ _ _).hom ≫ (Triples q ◁ minMap) ≫ β ≫ (operationTuples X).hom ≫ fst _ _)
      ((fst (Triples q) Δ[1] ▷ Δ[1]) ≫ tripleAlgebras q)
  have e₀ : ι₀ ≫ (α_ (Triples q) Δ[1] Δ[1]).hom ≫ (Triples q ◁ minMap) = fst _ _ ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · have : (ι₀ : Triples q ⊗ Δ[1] ⟶ _) ≫ (α_ (Triples q) Δ[1] Δ[1]).hom ≫ snd _ _ =
          lift (snd _ _) (const (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      simp only [Category.assoc, whiskerLeft_snd]
      rw [reassoc_of% this, lift_minMap_zero]
      simp
  have ea : (ι₀ : Triples q ⟶ _) ▷ Δ[1] ≫ (α_ _ _ _).hom ≫ (Triples q ◁ minMap) =
      fst _ _ ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · have : (ι₀ : Triples q ⟶ _) ▷ Δ[1] ≫ (α_ (Triples q) Δ[1] Δ[1]).hom ≫ snd _ _ =
          lift (const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      simp only [Category.assoc, whiskerLeft_snd]
      rw [reassoc_of% this, lift_zero_minMap]
      simp
  have eb : (ι₁ : Triples q ⟶ _) ▷ Δ[1] ≫ (α_ _ _ _).hom ≫ (Triples q ◁ minMap) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · have : (ι₁ : Triples q ⟶ _) ▷ Δ[1] ≫ (α_ (Triples q) Δ[1] Δ[1]).hom ≫ snd _ _ =
          lift (const (stdSimplex.obj₀Equiv.symm 1)) (snd _ _) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      simp only [Category.assoc, whiskerLeft_snd]
      rw [reassoc_of% this, lift_one_minMap]
      simp
  obtain ⟨r, hrs, hrg⟩ := exists_tupleArrow (fst _ _ ≫ triplePoint q _ ≫ q) g (by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [g, Category.assoc, lift_fst]
      rw [reassoc_of% e₀, reassoc_of% (tripleArrow_start q)]
    · simp only [g, Category.assoc, lift_snd]
      rw [ι₀_comp_assoc, reassoc_of% (tripleArrow_start q)])
  have hr₀ : ι₀ ≫ r = R ≫ tripleArrow q _ := by
    refine tupleArrow_ext ?_ ?_
    · simp only [Category.assoc, hrs, ι₀_fst_assoc, ← triplePoint_comp q (operationIncidence X).hom]
      rw [reassoc_of% hR₁]
    · rw [hR₂, toHomotopy_comp, Category.assoc, hrg]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [g, Category.assoc, lift_fst]
        rw [reassoc_of% ea, reassoc_of% (tripleArrow_start q)]
      · simp only [g, Category.assoc, lift_snd]
        rw [← comp_whiskerRight_assoc, ι₀_fst, id_whiskerRight, Category.id_comp]
  have hr₁ : ι₁ ≫ r = tripleArrow q _ := by
    refine tupleArrow_ext ?_ ?_
    · simp only [Category.assoc, hrs, ι₁_fst_assoc]
      exact triplePoint_comp q (operationIncidence X).hom
    · rw [toHomotopy_comp, Category.assoc, hrg]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [g, Category.assoc, lift_fst]
        rw [reassoc_of% eb]
      · simp only [g, Category.assoc, lift_snd]
        rw [← comp_whiskerRight_assoc, ι₁_fst, id_whiskerRight, Category.id_comp]
  have ht : (r ≫ target _) ≫ (operationTuples X).hom ≫ snd _ _ =
      fst _ _ ≫ tripleEnd q _ ≫ (operationIncidence X).hom ≫ (operationTuples X).hom ≫
        snd _ _ := by
    rw [comp_target, Category.assoc, ← Category.assoc (toHomotopy r), hrg, lift_snd,
      ι₁_comp_assoc, reassoc_of% (tripleEnd_hom q)]
  let z := fst (Triples q) Δ[1] ≫ tripleEnd q _ ≫ incidencePoints X
  obtain ⟨Φ, hΦ₁, hΦ₂, hΦ₃⟩ := exists_triples q (fst _ _ ≫ triplePoint q _) r
    (by rw [hrs, Category.assoc]) z (by
      change (fst _ _ ≫ tripleEnd q _ ≫ incidencePoints X) ≫ _ = _
      rw [Category.assoc, Category.assoc, incidencePoints_π, tupleChains_algebras]
      have ht' := congrArg (· ≫ animatedAlgebras.reducedPiZero k) ht
      simp only [Category.assoc] at ht'
      exact ht'.symm.trans (Category.assoc _ _ _).symm) (fun v => by
    obtain hv | hv := prod_stdSimplex_one_vertex v
    · obtain ⟨e, he, heb, hez⟩ := exists_incidence_app (R ≫ tripleEnd q _) v.1
      refine ⟨e, he, heb.trans ?_, hez.trans ?_⟩ <;> rw [hv]
      · exact congrArg (fun f : Triples q ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ v.1))
          (show (R ≫ tripleEnd q _) ≫ (operationIncidence X).hom = ι₀ ≫ r ≫ target _ by
            rw [Category.assoc, ← tripleArrow_comp, reassoc_of% hr₀]
            exact congrArg (R ≫ ·) (Category.assoc _ _ _))
      · exact congrArg (fun f : Triples q ⟶ _ => nerveEquiv (f.app _ v.1))
          (show (R ≫ tripleEnd q _) ≫ incidencePoints X = ι₀ ≫ z by
            rw [Category.assoc, hR₃, ι₀_fst_assoc])
    · obtain ⟨e, he, heb, hez⟩ := exists_incidence_app (tripleEnd q _) v.1
      refine ⟨e, he, heb.trans ?_, hez.trans ?_⟩ <;> rw [hv]
      · exact congrArg (fun f : Triples q ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ v.1))
          (show tripleEnd q _ ≫ (operationIncidence X).hom = ι₁ ≫ r ≫ target _ by
            rw [← tripleArrow_comp, reassoc_of% hr₁]
            exact Category.assoc _ _ _)
      · exact congrArg (fun f : Triples q ⟶ _ => nerveEquiv (f.app _ v.1))
          (show tripleEnd q _ ≫ incidencePoints X = ι₁ ≫ z by rw [ι₁_fst_assoc]))
  refine ⟨Φ, triples_hom_ext ?_ ?_ ?_, triples_hom_ext ?_ ?_ ?_, ?_⟩
  · rw [Category.assoc, hΦ₁, ι₀_fst_assoc, hR₁]
  · rw [Category.assoc, hΦ₂, hr₀]
  · rw [Category.assoc, hΦ₃, ι₀_fst_assoc, hR₃]
  · rw [Category.assoc, hΦ₁, ι₁_fst_assoc, Category.id_comp]
  · rw [Category.assoc, hΦ₂, hr₁, Category.id_comp]
  · rw [Category.assoc, hΦ₃, ι₁_fst_assoc, Category.id_comp]
  · rw [← Category.assoc (tripleEnd q _), ← tripleArrow_comp, Category.assoc (tripleArrow q _)]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hΦ₂).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (ht.trans ?_)
    rw [← Category.assoc (tripleEnd q _), ← tripleArrow_comp, Category.assoc (tripleArrow q _)]

end LanglandsSpectral
