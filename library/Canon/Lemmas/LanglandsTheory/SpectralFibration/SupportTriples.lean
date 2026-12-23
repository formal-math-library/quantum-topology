import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.LanglandsTheory.SpectralFibration.TupleArrows

/-!
# Triples of a tuple, an arrow and a point that counts

A triple over a relabelled tuple of a Hecke operation is obtained from one over the tuple by keeping
the arrow of algebras and the point and forgetting the change of operation. Over one tuple this
forgets the change of operation of every triple, and is joined to the identity by a homotopy over
constant algebras.

## Main results

* `LanglandsTheory.SpectralFibration.exists_transfer`: the relabelled triples.
* `LanglandsTheory.SpectralFibration.exists_transfer_homotopy`: the homotopy to the identity.
-/

universe u

open LanglandsSpectral
open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction

noncomputable section

namespace LanglandsTheory.SpectralFibration

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K C M : SSet.{u + 1}}

/-- A morphism of tuples that relabels and does not change the algebra. -/
structure IsTupleRelabelling {a b : (heckeTupleFunctor X).Elements} (φ : a ⟶ b) : Prop where
  /-- The operation relabels. -/
  relabelling : IsRelabelling φ.1.1
  /-- The algebra stays. -/
  algebra : ∃ e, φ.1.2 = eqToHom e

/-- An identification of tuples relabels. -/
theorem IsTupleRelabelling.of_eqToHom {a b : (heckeTupleFunctor X).Elements} (h : a = b) :
    IsTupleRelabelling (eqToHom h) := by
  subst h
  exact ⟨IsRelabelling.of_eqToHom rfl, rfl, rfl⟩

/-- Relabellings of tuples compose. -/
theorem IsTupleRelabelling.comp {a b c : (heckeTupleFunctor X).Elements} {φ : a ⟶ b}
    {ψ : b ⟶ c} (h : IsTupleRelabelling φ) (h' : IsTupleRelabelling ψ) :
    IsTupleRelabelling (φ ≫ ψ) := by
  refine ⟨h.relabelling.comp h'.relabelling, ?_⟩
  obtain ⟨e, he⟩ := h.algebra
  obtain ⟨e', he'⟩ := h'.algebra
  exact ⟨e.trans e', (congrArg₂ (· ≫ ·) he he').trans (eqToHom_trans e e')⟩

/-- The triples over a map to the tuples, with a support at the end of the arrow. -/
abbrev Triples (q : K ⟶ (heckeTuples X).left) : SSet.{u + 1} :=
  arrowTriples q (heckeSupport X).hom

/-- The homotopy of algebras of the arrows of the triples. -/
abbrev tripleAlgebras (q : K ⟶ (heckeTuples X).left) :
    Triples q ⊗ Δ[1] ⟶ animatedAlgebras k :=
  toHomotopy (tripleArrow q (heckeSupport X).hom) ≫ (heckeTuples X).hom ≫ snd _ _

/-- A vertex of the supports is a pair with a point that counts at its tuple. -/
theorem exists_support_app (ν : M ⟶ (heckeSupport X).left) (m : M _⦋0⦌) :
    ∃ e : (heckePairFunctor X).Elements, heckeSupportProperty X e ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e =
        nerveEquiv (((ν ≫ (heckeSupport X).hom) ≫ tupleChains X).app _ m) ∧
      (pairPointFunctor X).obj e = nerveEquiv ((ν ≫ supportPoints X).app _ m) := by
  let c := nerveEquiv ((ν ≫ pullback.snd (reducedHeckeChains (k := k))
    (nerveMap ((heckeSupportProperty X).ι ⋙
      CategoryOfElements.π (heckePairFunctor X)))).app _ m)
  refine ⟨c.1, c.2, ?_, rfl⟩
  rw [Category.assoc, ← supportPairs_tuple]
  rfl

/-- Maps into triples with the same point, arrow and point of the curve are equal. -/
theorem triples_hom_ext {q : K ⟶ (heckeTuples X).left} {a b : M ⟶ Triples q}
    (h₁ : a ≫ triplePoint q _ = b ≫ triplePoint q _)
    (h₂ : a ≫ tripleArrow q _ = b ≫ tripleArrow q _)
    (h₃ : a ≫ tripleEnd q _ ≫ supportPoints X = b ≫ tripleEnd q _ ≫ supportPoints X) :
    a = b := by
  refine triples_ext h₁ h₂ (support_hom_ext ?_ ((Category.assoc _ _ _).trans
    (h₃.trans (Category.assoc _ _ _).symm)))
  rw [Category.assoc, Category.assoc, ← tripleArrow_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ target _) h₂).trans
    (Category.assoc _ _ _))

/-- Maps into triples from a point, an arrow out of it and a point of the curve that is incident
to the end of the arrow. -/
theorem exists_triples (q : K ⟶ (heckeTuples X).left) (x : M ⟶ K)
    (r : M ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (heckeTuples X).left)
    (h₁ : x ≫ q = r ≫ source _)
    (z : M ⟶ nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
    (hz : z ≫ nerveMap (CategoryOfElements.π _) =
      (r ≫ target _) ≫ tupleChains X ≫ tupleAlgebras X)
    (h : ∀ m : M _⦋0⦌, ∃ e : (heckePairFunctor X).Elements, heckeSupportProperty X e ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e =
        nerveEquiv (((r ≫ target _) ≫ tupleChains X).app _ m) ∧
      (pairPointFunctor X).obj e = nerveEquiv (z.app _ m)) :
    ∃ P : M ⟶ Triples q, P ≫ triplePoint q _ = x ∧ P ≫ tripleArrow q _ = r ∧
      P ≫ tripleEnd q _ ≫ supportPoints X = z := by
  obtain ⟨ν, hν, hνz⟩ := exists_support_lift (r ≫ target _) z hz h
  refine ⟨triplesLift q _ x r ν h₁ hν.symm, triplesLift_point _ _ _ _ _ _ _,
    triplesLift_arrow _ _ _ _ _ _ _, ?_⟩
  exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans hνz

variable (X) in
/-- The algebras of the points of supports are those of their tuples. -/
theorem supportPoints_π :
    supportPoints X ≫ nerveMap (CategoryOfElements.π _) =
      (heckeSupport X).hom ≫ tupleChains X ≫ tupleAlgebras X := by
  rw [← Category.assoc (heckeSupport X).hom, ← supportPairs_tuple, Category.assoc]
  rfl

/-- The end of a triple lies over the end of its arrow. -/
theorem tripleEnd_hom (q : K ⟶ (heckeTuples X).left) :
    tripleEnd q (heckeSupport X).hom ≫ (heckeSupport X).hom =
      ι₁ ≫ toHomotopy (tripleArrow q (heckeSupport X).hom) :=
  (tripleArrow_comp q (heckeSupport X).hom).symm.trans (comp_target _)

/-- The start of the arrow of a triple is its point. -/
theorem tripleArrow_start (q : K ⟶ (heckeTuples X).left) :
    ι₀ ≫ toHomotopy (tripleArrow q (heckeSupport X).hom) =
      triplePoint q (heckeSupport X).hom ≫ q :=
  (comp_source _).symm.trans (triplePoint_comp q (heckeSupport X).hom).symm

/-- **The relabelled triples**: the arrow keeps its algebras and its operation becomes that of
the new point. -/
theorem exists_transfer (qK : K ⟶ (heckeTuples X).left) (qC : C ⟶ (heckeTuples X).left)
    (c : K ⟶ C)
    (halg : c ≫ qC ≫ (heckeTuples X).hom ≫ snd _ _ =
      qK ≫ (heckeTuples X).hom ≫ snd _ _)
    (hrel : ∀ v : K _⦋0⦌, ∃ φ : nerveEquiv ((qK ≫ tupleChains X).app _ v) ⟶
      nerveEquiv (((c ≫ qC) ≫ tupleChains X).app _ v), IsTupleRelabelling φ) :
    ∃ G : Triples qK ⟶ Triples qC, G ≫ triplePoint qC _ = triplePoint qK _ ≫ c ∧
      toHomotopy (G ≫ tripleArrow qC _) ≫ (heckeTuples X).hom =
        lift (fst _ _ ≫ (triplePoint qK _ ≫ c ≫ qC) ≫ (heckeTuples X).hom ≫ fst _ _)
          (tripleAlgebras qK) ∧
      G ≫ tripleEnd qC _ ≫ supportPoints X = tripleEnd qK _ ≫ supportPoints X := by
  let g := lift (fst (Triples qK) Δ[1] ≫ (triplePoint qK _ ≫ c ≫ qC) ≫
    (heckeTuples X).hom ≫ fst _ _) (tripleAlgebras qK)
  obtain ⟨r, hrs, hrg⟩ := exists_tupleArrow (triplePoint qK _ ≫ c ≫ qC) g (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc ι₀, lift_fst, ι₀_fst_assoc]
    · rw [Category.assoc, Category.assoc ι₀, lift_snd, Category.assoc, Category.assoc,
        reassoc_of% (tripleArrow_start qK)]
      simp only [Category.assoc, halg])
  have halg₁ : toHomotopy r ≫ (heckeTuples X).hom ≫ snd _ _ = tripleAlgebras qK := by
    rw [← Category.assoc, hrg, lift_snd]
  have hop : toHomotopy r ≫ (heckeTuples X).hom ≫ fst _ _ =
      fst _ _ ≫ (triplePoint qK _ ≫ c ≫ qC) ≫ (heckeTuples X).hom ≫ fst _ _ := by
    rw [← Category.assoc, hrg, lift_fst]
  obtain ⟨P, hP₁, hP₂, hP₃⟩ := exists_triples qC (triplePoint qK _ ≫ c) r
    (by rw [Category.assoc, hrs]) (tripleEnd qK _ ≫ supportPoints X) (by
      rw [Category.assoc, supportPoints_π, ← Category.assoc, tripleEnd_hom, comp_target,
        tupleChains_algebras, Category.assoc, Category.assoc, reassoc_of% halg₁]) (fun m => by
    obtain ⟨e, he, heb, hez⟩ := exists_support_app (tripleEnd qK _) m
    let β := toHomotopy (tripleArrow qK (heckeSupport X).hom)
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
    obtain ⟨e', he', heb', hez'⟩ := IsRelabelling.exists_support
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
theorem exists_transfer_homotopy (q : C ⟶ (heckeTuples X).left) (R : Triples q ⟶ Triples q)
    (hR₁ : R ≫ triplePoint q _ = triplePoint q _)
    (hR₂ : toHomotopy (R ≫ tripleArrow q _) ≫ (heckeTuples X).hom =
      lift (fst _ _ ≫ (triplePoint q _ ≫ q) ≫ (heckeTuples X).hom ≫ fst _ _)
        (tripleAlgebras q))
    (hR₃ : R ≫ tripleEnd q _ ≫ supportPoints X = tripleEnd q _ ≫ supportPoints X) :
    ∃ Φ : Triples q ⊗ Δ[1] ⟶ Triples q, ι₀ ≫ Φ = R ∧ ι₁ ≫ Φ = 𝟙 _ ∧
      Φ ≫ tripleEnd q _ ≫ (heckeSupport X).hom ≫ (heckeTuples X).hom ≫ snd _ _ =
        fst _ _ ≫ tripleEnd q _ ≫ (heckeSupport X).hom ≫ (heckeTuples X).hom ≫
          snd _ _ ∧
      Φ ≫ triplePoint q _ = fst _ _ ≫ triplePoint q _ ∧
      toHomotopy (Φ ≫ tripleArrow q _) ≫ (heckeTuples X).hom ≫ fst _ _ =
        (α_ _ _ _).hom ≫ (Triples q ◁ minMap) ≫
          toHomotopy (tripleArrow q (heckeSupport X).hom) ≫ (heckeTuples X).hom ≫ fst _ _ := by
  let β := toHomotopy (tripleArrow q (heckeSupport X).hom)
  let g : (Triples q ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve HeckeOperation.{u} ⊗ animatedAlgebras k :=
    lift ((α_ _ _ _).hom ≫ (Triples q ◁ minMap) ≫ β ≫ (heckeTuples X).hom ≫ fst _ _)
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
    · simp only [Category.assoc, hrs, ι₀_fst_assoc, ← triplePoint_comp q (heckeSupport X).hom]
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
      exact triplePoint_comp q (heckeSupport X).hom
    · rw [toHomotopy_comp, Category.assoc, hrg]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [g, Category.assoc, lift_fst]
        rw [reassoc_of% eb]
      · simp only [g, Category.assoc, lift_snd]
        rw [← comp_whiskerRight_assoc, ι₁_fst, id_whiskerRight, Category.id_comp]
  have ht : (r ≫ target _) ≫ (heckeTuples X).hom ≫ snd _ _ =
      fst _ _ ≫ tripleEnd q _ ≫ (heckeSupport X).hom ≫ (heckeTuples X).hom ≫
        snd _ _ := by
    rw [comp_target, Category.assoc, ← Category.assoc (toHomotopy r), hrg, lift_snd,
      ι₁_comp_assoc, reassoc_of% (tripleEnd_hom q)]
  let z := fst (Triples q) Δ[1] ≫ tripleEnd q _ ≫ supportPoints X
  obtain ⟨Φ, hΦ₁, hΦ₂, hΦ₃⟩ := exists_triples q (fst _ _ ≫ triplePoint q _) r
    (by rw [hrs, Category.assoc]) z (by
      change (fst _ _ ≫ tripleEnd q _ ≫ supportPoints X) ≫ _ = _
      rw [Category.assoc, Category.assoc, supportPoints_π, tupleChains_algebras]
      have ht' := congrArg (· ≫ animatedAlgebras.reducedPiZero k) ht
      simp only [Category.assoc] at ht'
      exact ht'.symm.trans (Category.assoc _ _ _).symm) (fun v => by
    obtain hv | hv := prod_stdSimplex_one_vertex v
    · obtain ⟨e, he, heb, hez⟩ := exists_support_app (R ≫ tripleEnd q _) v.1
      refine ⟨e, he, heb.trans ?_, hez.trans ?_⟩ <;> rw [hv]
      · exact congrArg (fun f : Triples q ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ v.1))
          (show (R ≫ tripleEnd q _) ≫ (heckeSupport X).hom = ι₀ ≫ r ≫ target _ by
            rw [Category.assoc, ← tripleArrow_comp, reassoc_of% hr₀]
            exact congrArg (R ≫ ·) (Category.assoc _ _ _))
      · exact congrArg (fun f : Triples q ⟶ _ => nerveEquiv (f.app _ v.1))
          (show (R ≫ tripleEnd q _) ≫ supportPoints X = ι₀ ≫ z by
            rw [Category.assoc, hR₃, ι₀_fst_assoc])
    · obtain ⟨e, he, heb, hez⟩ := exists_support_app (tripleEnd q _) v.1
      refine ⟨e, he, heb.trans ?_, hez.trans ?_⟩ <;> rw [hv]
      · exact congrArg (fun f : Triples q ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ v.1))
          (show tripleEnd q _ ≫ (heckeSupport X).hom = ι₁ ≫ r ≫ target _ by
            rw [← tripleArrow_comp, reassoc_of% hr₁]
            exact Category.assoc _ _ _)
      · exact congrArg (fun f : Triples q ⟶ _ => nerveEquiv (f.app _ v.1))
          (show tripleEnd q _ ≫ supportPoints X = ι₁ ≫ z by rw [ι₁_fst_assoc]))
  refine ⟨Φ, triples_hom_ext ?_ ?_ ?_, triples_hom_ext ?_ ?_ ?_, ?_, hΦ₁, ?_⟩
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
  · rw [hΦ₂, ← Category.assoc, hrg, lift_fst]

end LanglandsTheory.SpectralFibration
