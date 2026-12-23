import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.MappingSimplexCylinder
import Canon.Lemmas.InfinityCat.MappingSimplexExtension
import Canon.Lemmas.InfinityCat.StablyExtendableRestriction
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Descent of families along a natural map of diagrams

Let `ι : G' ⟶ G` be a map of diagrams over a cocone such that restriction of coCartesian sections
along every `ι c` is an equivalence. Then families over the pairs of `G` and of `G'` correspond:
every family over the pairs of `G'` is naturally equivalent to the restriction of one over those
of `G`, and families with naturally equivalent restrictions are naturally equivalent. The map
need not be a monomorphism: it factors through its mapping cylinders.

## Main results

* `InfinityCat.diagramMappingSimplex.exists_family_descent`: existence.
* `InfinityCat.diagramMappingSimplex.areNaturallyEquivalentOver_of_restrict`: uniqueness.
* `InfinityCat.diagramMappingSimplex.isInvertibleTransformation_of_restrict`: transformations of
  families are invertible if their restrictions are.
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

noncomputable section

namespace InfinityCat

/-- Two names of one family of coCartesian sections give equivalent restrictions. -/
theorem isEquivalence_restrict_congr {M S Z A B : SSet.{w}} {q : M ⟶ S} [Quasicategory Z]
    [InnerFibration q] {g g' : B ⊗ Z ⟶ S} (h : g = g') {a a' : A ⟶ B} (ha : a = a')
    (he : IsEquivalence (coCartesianSectionsRestrict q g a)) :
    IsEquivalence (coCartesianSectionsRestrict q g' a') := by
  subst h ha
  exact he

/-- The value of a restricted coCartesian section is the value at the image. -/
theorem coCartesianSectionsRestrict_eval {M S Z A B : SSet.{w}} (q : M ⟶ S) (g : B ⊗ Z ⟶ S)
    (a : A ⟶ B) (z : A _⦋0⦌) :
    coCartesianSectionsRestrict q g a ≫ coCartesianSectionsEval q (a ▷ Z ≫ g) z =
      coCartesianSectionsEval q g (a.app _ z) := by
  have h : coCartesianSectionsRestrict q g a ≫ (coCartesianSections q (a ▷ Z ≫ g)).ι ≫ fst _ _ =
      ((coCartesianSections q g).ι ≫ fst _ _) ≫ (MonoidalClosed.pre a).app M := by
    rw [coCartesianSectionsRestrict, Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc,
      whiskerRight_fst]
  rw [coCartesianSectionsEval, coCartesianSectionsEval, comp_lift_assoc, comp_const,
    Category.comp_id, ← const_comp, ← lift_whiskerRight_assoc, ← MonoidalClosed.uncurry_pre_app,
    ← h, MonoidalClosed.uncurry_natural_left (coCartesianSectionsRestrict q g a),
    lift_whiskerLeft_assoc, Category.id_comp]

namespace diagramMappingSimplex

variable {C : Type u} [Category.{v} C] {G G' : C ⥤ SSet.{max u v}} (ι : G' ⟶ G)
  {K D Z S M : SSet.{max u v}} {b : K ⟶ nerve Cᵒᵖ} {q : M ⟶ S} {ν : K ⟶ Z}
  {α : G ⟶ (CategoryTheory.Functor.const C).obj D} {χ : D ⊗ Z ⟶ S}

/-- The value at the object of a vertex of `K`, among the pairs over that vertex. -/
def vertexInclusion (b : K ⟶ nerve Cᵒᵖ) (G : C ⥤ SSet.{max u v}) (k : K _⦋0⦌) :
    G.obj ((b.app (op ⦋0⦌) k : ComposableArrows Cᵒᵖ 0).obj (Fin.last 0)).unop ⟶ pairs b G :=
  lift (𝟙 _) (SSet.const (stdSimplex.objEquiv.symm (𝟙 _))) ≫ cell b G k

theorem vertexInclusion_pairsBase (k : K _⦋0⦌) :
    vertexInclusion b G k ≫ pairsBase ν α χ =
      lift (α.app ((b.app (op ⦋0⦌) k : ComposableArrows Cᵒᵖ 0).obj (Fin.last 0)).unop)
        (SSet.const (ν.app _ k)) ≫ χ := by
  have h : SSet.yonedaEquiv.symm k = (SSet.const k : (Δ[0] : SSet.{max u v}) ⟶ K) :=
    SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact (Functor.map_id_apply K (op ⦋0⦌) k).symm.trans
        (congrArg (fun θ => K.map θ.op k) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)))
  rw [vertexInclusion, Category.assoc, cell_pairsBase, h, const_comp, lift_whiskerLeft_assoc,
    comp_const, lift_whiskerRight_assoc, Category.id_comp]

variable [Quasicategory S]

/-- A family over the pairs of the cylinders inverts the cylinder coordinate. -/
theorem isInvertibleEdge_cylinderPairs (hq : IsCoCartesianFibration q)
    (Φ : (pairs b (cylinder ι) : SSet.{max u v}) ⟶ M)
    (hΦ : IsFamily ν (cylinderRetraction ι ≫ α) χ q (𝟙 _) Φ)
    (p : (pairs b G' : SSet.{max u v}) _⦋0⦌) :
    M.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const p) (𝟙 Δ[1]) ≫ cylinderPairs ι ≫ Φ)) := by
  have := hq.1
  have : Quasicategory M := quasicategory_of_innerFibration q
  let x := SSet.yonedaEquiv
    (lift (SSet.const p) (𝟙 (Δ[1] : SSet.{max u v})) ≫ cylinderPairs (b := b) ι)
  have hcc : IsCoCartesianEdge q (Φ.app _ x) := hΦ.edge x ⟨p.1.1,
    congrArg (fun z => z.1.1) (const_app_one (A := Δ[1]) p (stdSimplex.objEquiv.symm (𝟙 _)))⟩
  have hbase : q.app _ (Φ.app _ x) = S.σ 0 ((pairsBase ν (ι ≫ α) χ).app _ p) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ.comp _) x).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderPairs_pairsBase
      (ν := ν) (α := α) (χ := χ) ι) _) _).trans ?_
    exact component_fst_comp (pairsBase ν (ι ≫ α) χ) p
  obtain ⟨I⟩ := hcc.invStruct_of_degenerate hbase
  exact ⟨I.ofEq rfl⟩

variable [Quasicategory Z]

/-- Restriction to the free end of a cylinder is a trivial fibration. -/
theorem rlp_restrict_range_cylinderTop (hq : IsCoCartesianFibration q) {c : C}
    (h : IsEquivalence (coCartesianSectionsRestrict q (α.app c ▷ Z ≫ χ) (ι.app c))) :
    (MorphismProperty.monomorphisms SSet.{max u v}).rlp
      (coCartesianSectionsRestrict q ((cylinderRetraction ι ≫ α).app c ▷ Z ≫ χ)
        (Subcomplex.range ((cylinderTop ι).app c)).ι) := by
  have := hq.1
  have : Quasicategory M := quasicategory_of_innerFibration q
  let s := (cylinderBottom ι).app c
  let r := (cylinderRetraction ι).app c
  let j := (cylinderTop ι).app c
  let g := α.app c ▷ Z ≫ χ
  have hs : leftAnodyne s :=
    MorphismProperty.of_isPushout (P := SSet.leftFibrations.{max u v}.llp)
      (IsPushout.of_hasPushout (ι.app c) (ι₀ : G'.obj c ⟶ G'.obj c ⊗ Δ[1])) (leftAnodyne_ι₀ _)
  have hsr : s ≫ r = 𝟙 _ := pushout.inl_desc _ _ _
  have hjr : j ≫ r = ι.app c := congrArg (fun μ => μ.app c) (cylinderTop_retraction ι)
  have hs' := isEquivalence_coCartesianSectionsRestrict_of_leftAnodyne hq (r ▷ Z ≫ g) s hs
  -- the retraction, as a section of the bottom
  have hr : IsEquivalence (coCartesianSectionsRestrict q g r) := by
    have h₁ := isEquivalence_coCartesianSectionsRestrict_of_inverse (q := q) g (s ≫ r) (𝟙 _)
      (by rw [hsr, Category.comp_id]) (by rw [hsr, Category.comp_id])
    have h₂ := h₁.comp (isEquivalence_homOfLE_of_eq
      (g' := s ▷ Z ≫ r ▷ Z ≫ g) (by rw [comp_whiskerRight, Category.assoc])
      (le_of_eq (by rw [comp_whiskerRight, Category.assoc])))
    rw [← coCartesianSectionsRestrict_comp] at h₂
    exact IsEquivalence.of_comp_right hs' h₂
  have hj : IsEquivalence (coCartesianSectionsRestrict q (r ▷ Z ≫ g) j) := by
    refine IsEquivalence.of_comp_left hr ?_
    rw [coCartesianSectionsRestrict_comp]
    exact (isEquivalence_restrict_congr rfl hjr.symm h).comp (isEquivalence_homOfLE_of_eq
      (by rw [comp_whiskerRight, Category.assoc]) _)
  refine rlp_coCartesianSectionsRestrict hq fun z => ?_
  refine isStablyExtendable_of_isEquivalence_restrict hq j _ (isEquivalence_restrict_congr ?_ rfl
    hj) z
  rw [NatTrans.comp_app, comp_whiskerRight, Category.assoc]

/-- **Families descend along a natural map**: existence. -/
theorem exists_family_descent (hq : IsCoCartesianFibration q)
    (h : ∀ c, IsEquivalence (coCartesianSectionsRestrict q (α.app c ▷ Z ≫ χ) (ι.app c)))
    (Φ' : (pairs b G' : SSet.{max u v}) ⟶ M) (hΦ' : IsFamily ν (ι ≫ α) χ q (𝟙 _) Φ') :
    ∃ Φ : (pairs b G : SSet.{max u v}) ⟶ M, IsFamily ν α χ q (𝟙 _) Φ ∧
      AreNaturallyEquivalentOver q (pairsMap ι ≫ Φ) Φ' := by
  have := hq.1
  have : Quasicategory M := quasicategory_of_innerFibration q
  let top := cylinderTop ι
  let ρ := cylinderRetraction ι
  have : Mono (pairsMap (b := b) top) := mono_pairsMap top
  let e := Subcomplex.toRange (pairsMap (b := b) top)
  have he : e ≫ (Subcomplex.range (pairsMap top)).ι = pairsMap top := Subcomplex.toRange_ι _
  have hle : part (b := b) top (⊥ : K.Subcomplex) ≤ Subcomplex.range (pairsMap top) :=
    sup_le (fun _ _ hp => hp.elim) le_rfl
  let f : (part (b := b) top (⊥ : K.Subcomplex) : SSet.{max u v}) ⟶ M :=
    Subcomplex.homOfLE hle ≫ inv e ≫ Φ'
  have hf : IsFamily ν (ρ ≫ α) χ q (part (b := b) top ⊥).ι f := by
    have e₂ : inv e ≫ pairsMap top = (Subcomplex.range (pairsMap (b := b) top)).ι :=
      (IsIso.inv_comp_eq e).2 he.symm
    refine ⟨?_, fun x hx => hΦ'.edge _ ?_⟩
    · rw [Category.assoc, Category.assoc, hΦ'.comp, Category.id_comp,
        show pairsBase ν (ι ≫ α) χ = pairsMap (b := b) top ≫ pairsBase ν (ρ ≫ α) χ by
          rw [pairsMap_pairsBase, ← Category.assoc, cylinderTop_retraction],
        reassoc_of% e₂, Subcomplex.homOfLE_ι_assoc]
    · obtain ⟨s, hs⟩ := hx
      refine ⟨s, ?_⟩
      exact (congrArg (fun p => p.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ _)
        ((Subcomplex.homOfLE hle).app _ x))).trans hs
  obtain ⟨Φ'', hΦ'', hrest⟩ := exists_family_extension (α := ρ ≫ α) (ι := top)
    (fun c => rlp_restrict_range_cylinderTop ι hq (h c)) ⊥ f hf
  refine ⟨pairsMap (cylinderBottom ι) ≫ Φ'', ?_, areNaturallyEquivalentOver_of_transformation
    (cylinderPairs ι ≫ Φ'') ?_ ?_ ?_ fun p => ?_⟩
  · refine ⟨?_, fun x hx => hΦ''.edge _ hx⟩
    rw [Category.assoc, hΦ''.comp, Category.id_comp, Category.id_comp, pairsMap_pairsBase,
      ← Category.assoc, cylinderBottom_retraction, Category.id_comp]
  · rw [reassoc_of% ι₀_cylinderPairs ι]
  · rw [reassoc_of% ι₁_cylinderPairs ι]
    have hj : pairsMap (b := b) top = (e ≫ Subcomplex.homOfLE
        (le_sup_right : Subcomplex.range (pairsMap top) ≤ part top (⊥ : K.Subcomplex))) ≫
          (part top ⊥).ι := by
      rw [Category.assoc, Subcomplex.homOfLE_ι, he]
    rw [hj, Category.assoc, hrest, Category.assoc]
    exact IsIso.hom_inv_id_assoc e Φ'
  · rw [Category.assoc, hΦ''.comp, Category.id_comp, cylinderPairs_pairsBase,
      Category.assoc, Category.assoc, hΦ''.comp, Category.id_comp, pairsMap_pairsBase,
      pairsMap_pairsBase, ← Category.assoc (cylinderBottom ι), cylinderBottom_retraction,
      Category.id_comp]
  · exact (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_cylinderPairs ι hq Φ'' hΦ'' p)

/-- A transformation of families is invertible if its restriction along a map of diagrams is and
restriction of coCartesian sections along that map is an equivalence. -/
theorem isInvertibleTransformation_of_restrict (hq : IsCoCartesianFibration q)
    (h : ∀ c, IsEquivalence (coCartesianSectionsRestrict q (α.app c ▷ Z ≫ χ) (ι.app c)))
    (T : (pairs b G : SSet.{max u v}) ⊗ Δ[1] ⟶ M) (Tq : T ≫ q = fst _ _ ≫ pairsBase ν α χ)
    (hedge : ∀ (e : (pairs b G : SSet.{max u v}) _⦋1⦌) (t : (Δ[1] : SSet.{max u v}) _⦋0⦌),
      (∃ s, e.1.1 = K.σ 0 s) → IsCoCartesianEdge q (T.app _ (e, (Δ[1] : SSet.{max u v}).σ 0 t)))
    (hι : IsInvertibleTransformation (pairsMap ι ▷ Δ[1] ≫ T)) :
    IsInvertibleTransformation T := by
  have := hq.1
  have : Quasicategory M := quasicategory_of_innerFibration q
  intro p
  let k := p.1.1
  let c₀ := ((b.app (op ⦋0⦌) k : ComposableArrows Cᵒᵖ 0).obj (Fin.last 0)).unop
  let g := α.app c₀ ▷ Z ≫ χ
  let incl := vertexInclusion b G k
  obtain ⟨hsec, hsec₁, hsec₂⟩ := exists_hom_coCartesianSections (q := q) (g := g)
    (incl ▷ Δ[1] ≫ T) (SSet.const (ν.app _ k))
    (by
      rw [Category.assoc, Tq, whiskerRight_fst_assoc, vertexInclusion_pairsBase,
        ← Category.assoc, ← Category.assoc]
      congr 1)
    (fun e t => hedge _ t ⟨_, (congrArg (fun a => ((cell b G k).app _ (e, a)).1.1)
      (const_app_one (A := G.obj c₀) _ e)).trans (cell_app_fst_degenerate k e _)⟩)
  -- the values of the edge of sections are the components
  have hval : ∀ y : (G.obj c₀) _⦋0⦌, (coCartesianSectionsEval q g y).app _
      (SSet.yonedaEquiv hsec) =
        SSet.yonedaEquiv (lift (SSet.const (incl.app _ y)) (𝟙 Δ[1]) ≫ T) := fun y => by
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [coCartesianSectionsEval, comp_lift_assoc, comp_const, Category.comp_id,
      ← const_comp, ← lift_whiskerRight_assoc, ← hsec₁,
      MonoidalClosed.uncurry_natural_left hsec ((coCartesianSections q g).ι ≫ fst _ _),
      lift_whiskerLeft_assoc, Category.id_comp]
  obtain ⟨y, hy⟩ : ∃ y, incl.app (op ⦋0⦌) y = p := by
    obtain ⟨y, hy⟩ := exists_cell_app_eq (b := b) (G := G) k (stdSimplex.objEquiv.symm (𝟙 _))
      (by rw [Equiv.apply_symm_apply]; rfl) p
      (by rw [Equiv.apply_symm_apply]; exact (Functor.map_id_apply K (op ⦋0⦌) k).symm)
    refine ⟨y, (congrArg (fun a => (cell b G k).app _ (y, a)) ?_).trans hy⟩
    exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have := quasicategory_coCartesianSections_of_innerFibration q g
  have := quasicategory_coCartesianSections_of_innerFibration q (ι.app c₀ ▷ Z ≫ g)
  have hdeg : ((coCartesianSections q g).ι ≫ snd _ _).app _ (SSet.yonedaEquiv hsec) =
      Z.σ 0 (ν.app _ k) := by
    rw [← SSet.yonedaEquiv_comp, hsec₂]
    exact const_app_one (A := Δ[1]) _ (stdSimplex.objEquiv.symm (𝟙 _))
  have hE : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv hsec)) := by
    refine (h c₀).isInvertibleEdge_of_map _ ((isInvertibleEdge_iff_edge _).2 ?_)
    refine isInvertibleEdge_coCartesianFamilies_of_forall
      ((Edge.mk' (SSet.yonedaEquiv hsec)).map (coCartesianSectionsRestrict q g (ι.app c₀)))
      (z := ν.app _ k) ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (coCartesianSectionsRestrict_proj q g (ι.app c₀)) _) _).trans hdeg) fun z => ?_
    have hz := (isInvertibleEdge_iff_edge _).1
      (hι ((vertexInclusion b G' k).app _ z))
    rw [lift_whiskerRight_assoc, const_comp,
      show (pairsMap ι).app _ ((vertexInclusion b G' k).app _ z) =
          incl.app _ ((ι.app c₀).app _ z) from (cell_app_pairsMap (b := b) ι k z _).symm,
      ← hval] at hz
    refine cast (congrArg M.IsInvertibleEdge ?_) hz
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (coCartesianSectionsRestrict_eval q g (ι.app c₀) z) _) _).symm
  rw [← hy]
  exact (isInvertibleEdge_iff_edge _).2 (hval y ▸
    LocalizationExistence.isInvertibleEdge_app (coCartesianSectionsEval q g y)
      ((isInvertibleEdge_iff_edge _).1 hE))

/-- **Families descend along a natural map**: uniqueness. -/
theorem areNaturallyEquivalentOver_of_restrict (hq : IsCoCartesianFibration q)
    (h : ∀ c, IsEquivalence (coCartesianSectionsRestrict q (α.app c ▷ Z ≫ χ) (ι.app c)))
    (Φ₁ Φ₂ : (pairs b G : SSet.{max u v}) ⟶ M) (h₁ : IsFamily ν α χ q (𝟙 _) Φ₁)
    (h₂ : IsFamily ν α χ q (𝟙 _) Φ₂)
    (he : AreNaturallyEquivalentOver q (pairsMap ι ≫ Φ₁) (pairsMap ι ≫ Φ₂)) :
    AreNaturallyEquivalentOver q Φ₁ Φ₂ := by
  have := hq.1
  have : Quasicategory M := quasicategory_of_innerFibration q
  obtain ⟨H, H₀, H₁, Hq, Hinv⟩ := he.exists_invertibleTransformation
  let top := cylinderTop ι
  let ρ := cylinderRetraction ι
  let b₁ : K ⊗ Δ[1] ⟶ nerve Cᵒᵖ := fst K Δ[1] ≫ b
  let ν₁ : K ⊗ Δ[1] ⟶ Z := fst K Δ[1] ≫ ν
  let π := pairsMap (b := b₁) ρ ≫ (pairsProd b G).hom ≫ fst _ _
  have hπ : π ≫ pairsBase ν α χ = pairsBase (b := b₁) ν₁ (ρ ≫ α) χ := rfl
  have : Mono (pairsMap (b := b₁) top) := mono_pairsMap top
  let e := Subcomplex.toRange (pairsMap (b := b₁) top)
  have e₂ : inv e ≫ pairsMap top = (Subcomplex.range (pairsMap (b := b₁) top)).ι :=
    (IsIso.inv_comp_eq e).2 (Subcomplex.toRange_ι _).symm
  let L₀ : (K ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₀ : K ⟶ K ⊗ Δ[1])
  let L₁ : (K ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₁ : K ⟶ K ⊗ Δ[1])
  let P : (K ⊗ Δ[1]).Subcomplex → (pairs b₁ (cylinder ι) : SSet.{max u v}).Subcomplex :=
    fun L => L.preimage ((pairs b₁ (cylinder ι)).ι ≫ fst _ _)
  -- on the ends the two families, on the free end the transformation
  obtain ⟨g, hg₀, hg₁⟩ := exists_desc_sup (P L₀) (P L₁) ((P L₀).ι ≫ π ≫ Φ₁) ((P L₁).ι ≫ π ≫ Φ₂)
    (fun d x h₀ h₁ => by
      obtain ⟨k, hk⟩ := h₀
      obtain ⟨k', hk'⟩ := h₁
      exact absurd (congrArg (fun w : (K ⊗ Δ[1] : SSet.{max u v}).obj d =>
          SSet.stdSimplex.asOrderHom w.2 0) (hk.trans hk'.symm)) (zero_ne_one (α := Fin 2)))
  let fR := inv e ≫ (pairsProd b G').hom ≫ H
  have hend : ∀ {d : SimplexCategoryᵒᵖ} (y : (pairs b₁ G' : SSet.{max u v}).obj d),
      (y.1.1 ∈ L₀.obj d →
        ((pairsProd b G').hom ≫ H).app d y = (π ≫ Φ₁).app d ((pairsMap top).app d y)) ∧
      (y.1.1 ∈ L₁.obj d →
        ((pairsProd b G').hom ≫ H).app d y = (π ≫ Φ₂).app d ((pairsMap top).app d y)) := by
    rintro d ⟨⟨⟨k, a⟩, x⟩, hp⟩
    have hT : ∀ (Φ : (pairs b G : SSet.{max u v}) ⟶ M),
        (π ≫ Φ).app d ((pairsMap top).app d ⟨((k, a), x), hp⟩) =
          (pairsMap ι ≫ Φ).app d ⟨(k, x), hp⟩ := fun Φ => by
      refine congrArg (fun z => Φ.app d z)
        (Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_))))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun μ => μ.app (x.1.obj (Fin.last _)).unop) (cylinderTop_retraction ι)) d) x.2
    constructor <;> rintro ⟨k', hk'⟩ <;>
      obtain rfl : k' = k := (congrArg Prod.fst hk' :)
    · obtain rfl := (congrArg Prod.snd hk' :)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app H₀ d) ⟨(k', x), hp⟩).trans (hT Φ₁).symm
    · obtain rfl := (congrArg Prod.snd hk' :)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app H₁ d) ⟨(k', x), hp⟩).trans (hT Φ₂).symm
  obtain ⟨f, hfP, hfR⟩ := exists_desc_sup (P L₀ ⊔ P L₁) (Subcomplex.range (pairsMap top)) g fR
    (fun d x hP hR => by
      obtain ⟨y, rfl⟩ := hR
      have hy : fR.app d ⟨_, ⟨y, rfl⟩⟩ = ((pairsProd b G').hom ≫ H).app d y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id_assoc e
          ((pairsProd b G').hom ≫ H)) d) y
      rw [hy]
      rcases hP with h | h
      · exact (hg₀ d _ h).trans ((hend y).1 h).symm
      · exact (hg₁ d _ h).trans ((hend y).2 h).symm)
  have hle : part (b := b₁) top (L₀ ⊔ L₁) ≤ (P L₀ ⊔ P L₁) ⊔ Subcomplex.range (pairsMap top) :=
    fun _ _ hp => hp
  have hf : IsFamily ν₁ (ρ ≫ α) χ q (part (b := b₁) top (L₀ ⊔ L₁)).ι
      (Subcomplex.homOfLE hle ≫ f) := by
    refine ⟨?_, ?_⟩
    · ext d ⟨x, (h | h) | h⟩
      · refine (congrArg (q.app d) ((hfP d x (Or.inl h)).trans (hg₀ d x h))).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁.comp d) (π.app d x)
      · refine (congrArg (q.app d) ((hfP d x (Or.inr h)).trans (hg₁ d x h))).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂.comp d) (π.app d x)
      · refine (congrArg (q.app d) (hfR d x h)).trans ?_
        obtain ⟨y, rfl⟩ := h
        have hy : fR.app d ⟨_, ⟨y, rfl⟩⟩ = ((pairsProd b G').hom ≫ H).app d y :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id_assoc e
            ((pairsProd b G').hom ≫ H)) d) y
        rw [hy]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app Hq d) _).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁.comp d) _).trans ?_
        refine congrArg (fun w => χ.app d w) (Prod.ext ?_ rfl)
        exact (congrArg ((α.app _).app d) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (congrArg (fun μ => μ.app (y.1.2.1.obj (Fin.last _)).unop) (cylinderTop_retraction ι)) d)
            y.1.2.2)).symm
    · rintro ⟨x, (h | h) | h⟩ ⟨s, hs⟩
      · refine (congrArg (IsCoCartesianEdge q) ((hfP _ x (Or.inl h)).trans (hg₀ _ x h))).mpr ?_
        exact h₁.edge (π.app _ x) ⟨s.1, (congrArg Prod.fst hs :)⟩
      · refine (congrArg (IsCoCartesianEdge q) ((hfP _ x (Or.inr h)).trans (hg₁ _ x h))).mpr ?_
        exact h₂.edge (π.app _ x) ⟨s.1, (congrArg Prod.fst hs :)⟩
      · refine (congrArg (IsCoCartesianEdge q) (hfR _ x h)).mpr ?_
        obtain ⟨⟨⟨⟨k, a⟩, y⟩, hy⟩, rfl⟩ := h
        obtain rfl : k = K.σ 0 s.1 := (congrArg Prod.fst hs :)
        obtain rfl : a = (Δ[1] : SSet.{max u v}).σ 0 s.2 := (congrArg Prod.snd hs :)
        refine (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (IsIso.hom_inv_id_assoc e ((pairsProd b G').hom ≫ H)) _)
            ⟨((K.σ 0 s.1, (Δ[1] : SSet.{max u v}).σ 0 s.2), y), hy⟩)).mpr ?_
        obtain ⟨v, t⟩ := s
        obtain ⟨i, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
        fin_cases i
        · exact (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom
            (NatTrans.congr_app H₀ _) ⟨(K.σ 0 v, y), hy⟩)).mpr
              (h₁.edge ((pairsMap ι).app _ ⟨(K.σ 0 v, y), hy⟩) ⟨v, rfl⟩)
        · exact (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom
            (NatTrans.congr_app H₁ _) ⟨(K.σ 0 v, y), hy⟩)).mpr
              (h₂.edge ((pairsMap ι).app _ ⟨(K.σ 0 v, y), hy⟩) ⟨v, rfl⟩)
  obtain ⟨Ψ, hΨ, hΨr⟩ := exists_family_extension (α := ρ ≫ α) (ι := top)
    (fun c => rlp_restrict_range_cylinderTop ι hq (h c)) (L₀ ⊔ L₁) _ hf
  let T : (pairs b G : SSet.{max u v}) ⊗ Δ[1] ⟶ M :=
    (pairsProd b G).inv ≫ pairsMap (cylinderBottom ι) ≫ Ψ
  have hbot : ∀ (Φ : (pairs b G : SSet.{max u v}) ⟶ M) {d : SimplexCategoryᵒᵖ}
      (p : (pairs b₁ G : SSet.{max u v}).obj d),
      (π ≫ Φ).app d ((pairsMap (cylinderBottom ι)).app d p) =
        ((pairsProd b G).hom ≫ fst _ _ ≫ Φ).app d p := fun Φ d p => by
    refine congrArg (fun z => Φ.app d z) (Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_))))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun μ => μ.app (p.1.2.1.obj (Fin.last _)).unop) (cylinderBottom_retraction ι)) d)
        p.1.2.2
  have T₀ : ι₀ ≫ T = Φ₁ := by
    ext d p
    let y := (pairsProd b G).inv.app d ((ι₀ : (pairs b G : SSet.{max u v}) ⟶ _).app d p)
    have hm : ((pairsMap (cylinderBottom ι)).app d y) ∈ (P L₀).obj d := ⟨p.1.1, rfl⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΨr d) ⟨_, Or.inl (Or.inl hm)⟩).trans ?_
    exact ((hfP d _ (Or.inl hm)).trans (hg₀ d _ hm)).trans (hbot Φ₁ y)
  have T₁ : ι₁ ≫ T = Φ₂ := by
    ext d p
    let y := (pairsProd b G).inv.app d ((ι₁ : (pairs b G : SSet.{max u v}) ⟶ _).app d p)
    have hm : ((pairsMap (cylinderBottom ι)).app d y) ∈ (P L₁).obj d := ⟨p.1.1, rfl⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΨr d) ⟨_, Or.inl (Or.inr hm)⟩).trans ?_
    exact ((hfP d _ (Or.inr hm)).trans (hg₁ d _ hm)).trans (hbot Φ₂ y)
  have Tq : T ≫ q = fst _ _ ≫ Φ₁ ≫ q := by
    rw [h₁.comp, Category.id_comp, Category.assoc, Category.assoc, hΨ.comp, Category.id_comp]
    rw [show pairsMap (cylinderBottom ι) ≫ pairsBase (b := b₁) ν₁ (ρ ≫ α) χ =
      pairsBase ν₁ α χ by
        rw [pairsMap_pairsBase, ← Category.assoc, cylinderBottom_retraction, Category.id_comp]]
    rfl
  refine areNaturallyEquivalentOver_of_transformation T T₀ T₁ Tq
    (isInvertibleTransformation_of_restrict ι hq h T (by rw [Tq, h₁.comp, Category.id_comp])
      (fun x t hx => ?_) ?_)
  · obtain ⟨s, hs⟩ := hx
    exact hΨ.edge ((pairsMap (cylinderBottom ι)).app _ ((pairsProd b G).inv.app _
      (x, (Δ[1] : SSet.{max u v}).σ 0 t))) ⟨(s, t), Prod.ext hs rfl⟩
  · intro p'
    -- the square of the cylinder coordinate and the transformation
    let sq : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M :=
      lift (lift (SSet.const p') (snd _ _) ≫ (pairsProd b G').inv) (fst _ _) ≫
        cylinderPairs ι ≫ Ψ
    have hside : ∀ i : Fin 2, M.IsInvertibleEdge
        ((LocalizationExistence.sqEdge zero_le_one (le_refl i)).map sq).edge := fun i => by
      refine cast (congrArg M.IsInvertibleEdge ?_) (isInvertibleEdge_cylinderPairs ι hq Ψ hΨ
        ((pairsProd b G').inv.app _ (p', stdSimplex.obj₀Equiv.symm i)))
      refine congrArg (fun z => (cylinderPairs ι ≫ Ψ).app (op ⦋1⦌) z) (Prod.ext ?_ ?_)
      · refine Eq.trans (const_app_one (A := Δ[1]) (K := (pairs b₁ G' : SSet.{max u v})) _
          (stdSimplex.objEquiv.symm (𝟙 _))) ?_
        refine (σ_naturality_apply (pairsProd b G').inv 0 _).symm.trans ?_
        refine congrArg (fun z => (pairsProd b G').inv.app (op ⦋1⦌) z) (Prod.ext ?_ ?_)
        · exact (const_app_one (A := (Δ[1] ⊗ Δ[1] : SSet.{max u v})) p'
            (LocalizationExistence.sqEdge zero_le_one (le_refl i)).edge).symm
        · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
      · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
    refine (isInvertibleEdge_iff_edge _).2 (cast (congrArg M.IsInvertibleEdge ?_)
      (LocalizationExistence.isInvertibleEdge_newSide sq (hside 0)
        (cast (congrArg M.IsInvertibleEdge ?_) ((isInvertibleEdge_iff_edge _).1 (Hinv p')))
        (hside 1)))
    · -- at the bottom the transformation restricted along the map
      let y := (pairsProd b G').inv.app (op ⦋1⦌) ((SSet.const p' :
        (Δ[1] : SSet.{max u v}) ⟶ _).app _ (stdSimplex.objEquiv.symm (𝟙 _)),
          stdSimplex.objEquiv.symm (𝟙 _))
      refine Eq.trans (b := (ι₀ ≫ cylinderPairs ι ≫ Ψ).app (op ⦋1⦌) y) ?_ ?_
      · refine congrArg (fun z => (cylinderPairs ι ≫ Ψ).app (op ⦋1⦌) z) (Prod.ext ?_ ?_)
        · refine congrArg (fun z => (pairsProd b G').inv.app (op ⦋1⦌) z) (Prod.ext ?_ ?_)
          · exact (const_app_one (A := (Δ[1] ⊗ Δ[1] : SSet.{max u v})) p'
              (LocalizationExistence.sqEdge (le_refl 0) zero_le_one).edge).trans
              (const_app_one (A := Δ[1]) p' (stdSimplex.objEquiv.symm (𝟙 _))).symm
          · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
        · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
      · rw [reassoc_of% ι₀_cylinderPairs ι]
        rfl
    · -- at the top the given transformation
      let y := (pairsProd b G').inv.app (op ⦋1⦌) ((SSet.const p' :
        (Δ[1] : SSet.{max u v}) ⟶ _).app _ (stdSimplex.objEquiv.symm (𝟙 _)),
          stdSimplex.objEquiv.symm (𝟙 _))
      refine Eq.trans (b := (ι₁ ≫ cylinderPairs ι ≫ Ψ).app (op ⦋1⦌) y) ?_ ?_
      · rw [reassoc_of% ι₁_cylinderPairs ι]
        have hy : (pairsMap top).app (op ⦋1⦌) y ∈
            (Subcomplex.range (pairsMap (b := b₁) top)).obj _ := ⟨y, rfl⟩
        refine Eq.symm ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΨr (op ⦋1⦌))
          ⟨_, Or.inr hy⟩).trans ((hfR _ _ hy).trans ?_)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id_assoc e
          ((pairsProd b G').hom ≫ H)) _) y
      · refine congrArg (fun z => (cylinderPairs ι ≫ Ψ).app (op ⦋1⦌) z) (Prod.ext ?_ ?_)
        · refine congrArg (fun z => (pairsProd b G').inv.app (op ⦋1⦌) z) (Prod.ext ?_ ?_)
          · exact (const_app_one (A := Δ[1]) p' (stdSimplex.objEquiv.symm (𝟙 _))).trans
              (const_app_one (A := (Δ[1] ⊗ Δ[1] : SSet.{max u v})) p'
                (LocalizationExistence.sqEdge (le_refl 1) zero_le_one).edge).symm
          · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
        · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

end diagramMappingSimplex

end InfinityCat

end
