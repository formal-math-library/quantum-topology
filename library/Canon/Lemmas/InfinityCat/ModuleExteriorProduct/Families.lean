import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Ends

/-!
# The families of an exterior product

For symmetric monoidal functors `hB : B ⟶ T` and `hC : C ⟶ T` that agree on `V` the families
`(v, hB b, hC c)` with a coCartesian edge that forgets `hB b` are trivially fibred over the pairs
`(b, c)`.  An exterior product has coCartesian edges from all of them to its values, so it is
determined up to natural equivalence (Lurie, *Higher algebra*, Definition 4.5.1.3).

## Main definitions and results

* `InfinityCat.exteriorFamilies`: the families, with `InfinityCat.exteriorFamilies.rlp_snd`.
* `InfinityCat.IsExternalTensorProduct.exists_edges`: the edges of an exterior product.
* `InfinityCat.IsExternalTensorProduct.exists_transformation_ends`: its values are the ends of all
  choices of merges, compatibly with the edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {V B C T : SSet.{u}} (qB : B ⟶ NFin.{u}) (qC : C ⟶ NFin.{u}) (qT : T ⟶ NFin.{u})
  (fB : V ⟶ B) (fC : V ⟶ C) {fT : V ⟶ T} (hB : B ⟶ T) (hC : C ⟶ T)

/-- What an edge of `T`, as a module over itself, is compared with: its image in `T`, its map of
marked sets and the edge that its end is given by. -/
noncomputable def selfModule.edgeData :
    (coCartesianArrows (selfModule.toBase qT) : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj T ⊗
        ((ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) ⊗ (ihom (Δ[1] : SSet.{u})).obj T) :=
  lift ((coCartesianArrows _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT))
    (lift ((coCartesianArrows _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase qT))
      ((coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 1 ≫ selfModule.arrow qT))

/-- The edge of a family `(v, hB b, hC c)` that forgets `hB b`, as an edge of `T` as a module
over itself: its image forgets the marked entry of `b` and its end is the object `c`. -/
noncomputable def functorPairs.sides : functorPairs qB qC fB fC ⟶
    (ihom (Δ[1] : SSet.{u})).obj T ⊗
      ((ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit) ⊗ (ihom (Δ[1] : SSet.{u})).obj T) :=
  lift (fstEdge qB qC fB fC hB)
    (lift (set qB qC fB fC ≫ NMarked.forgetPromotedArrow)
      (bilinearDomain.sndVar _ _ _ _ ≫ functorModule.arrow qC fC hC))

/-- A pair of objects with a family `(v, hB b, hC c)` of `T` and the coCartesian edge that
forgets `hB b`. -/
noncomputable abbrev exteriorFamilies : SSet.{u} :=
  pullback (selfModule.edgeData qT) (functorPairs.sides qB qC fB fC hB hC)

variable {qB qC qT fB fC hB hC}

namespace exteriorFamilies

open functorPairs

/-- The edge of a family that forgets the image of the first variable. -/
noncomputable abbrev edge : exteriorFamilies qB qC qT fB fC hB hC ⟶
    (ihom (Δ[1] : SSet.{u})).obj (selfModule qT) :=
  pullback.fst _ _ ≫ (coCartesianArrows _).ι

/-- The images and the end of the edge of a family. -/
theorem edge_sides (hhC : IsSymMonFunctor qC qT hC) (eC : fC ≫ hC = fT) :
    (edge : exteriorFamilies qB qC qT fB fC hB hC ⟶ _) ≫
        (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT) =
          pullback.snd _ _ ≫ fstEdge qB qC fB fC hB ∧
      (edge : exteriorFamilies qB qC qT fB fC hB hC ⟶ _) ≫
        (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase qT) =
          pullback.snd _ _ ≫ set qB qC fB fC ≫ NMarked.forgetPromotedArrow ∧
      (edge : exteriorFamilies qB qC qT fB fC hB hC ⟶ _) ≫ arrowEnd (selfModule qT) 1 =
        pullback.snd _ _ ≫ second hhC eC := by
  have hc := pullback.condition (f := selfModule.edgeData qT)
    (g := functorPairs.sides qB qC fB fC hB hC)
  have h₁ := congrArg (· ≫ fst _ _) hc
  have h₂ := congrArg (· ≫ snd _ _ ≫ fst _ _) hc
  have h₃ := congrArg (· ≫ snd _ _ ≫ snd _ _) hc
  simp only [selfModule.edgeData, functorPairs.sides, Category.assoc, lift_fst, lift_snd,
    lift_snd_assoc] at h₁ h₂ h₃
  refine ⟨(Category.assoc _ _ _).trans h₁, (Category.assoc _ _ _).trans h₂, ?_⟩
  refine pullback.hom_ext ((cancel_mono (coCartesianArrows qT).ι).1 ?_) ?_
  · simp only [Category.assoc]
    exact h₃.trans (congrArg (_ ≫ ·) (second_arrow hhC eC).symm)
  · simp only [Category.assoc]
    change _ ≫ _ ≫ _ ≫ selfModule.toBase qT =
      pullback.snd _ _ ≫ second hhC eC ≫ selfModule.toBase qT
    rw [second_toBase, ← map_arrowEnd]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans
      ((congrArg (· ≫ arrowEnd _ 1) h₂).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) NMarked.forgetPromotedArrow_end)))))

/-- **The families are a contractible choice over the pairs.** -/
theorem rlp_snd (hT : IsSymmetricMonoidal qT) (hhB : IsSymMonFunctor qB qT hB)
    (hhC : IsSymMonFunctor qC qT hC) (eB : fB ≫ hB = fT) (eC : fC ≫ hC = fT) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (selfModule.edgeData qT) (functorPairs.sides qB qC fB fC hB hC)) := by
  intro A K i hi
  have : Mono i := hi
  refine ⟨fun {a v} sq => ?_⟩
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨hr, hs, hm⟩ := edge_sides (qB := qB) (fB := fB) (hB := hB) hhC eC
  let a' : A ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule qT) :=
    a ≫ (edge : exteriorFamilies qB qC qT fB fC hB hC ⟶ _)
  have ha : ∀ {Z : SSet.{u}} (φ : functorPairs qB qC fB fC ⟶ Z),
      a ≫ pullback.snd _ _ ≫ φ = i ≫ v ≫ φ := fun φ =>
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) sq.w)).trans (Category.assoc _ _ _)
  obtain ⟨σ, hiσ, hσs, hσr, hσm, hσc⟩ :=
    (FurtherNotions.isCommutativeModule_selfModule hT).exists_arrows (g := NMarked.forgetPromotedArrow)
      NMarked.forgetPromotedArrow_ne_marked i (v ≫ set qB qC fB fC) (v ≫ fstEdge qB qC fB fC hB)
      (v ≫ second hhC eC) a' (by rw [Category.assoc, fstEdge_comp hhB, Category.assoc])
      (fun x => functorModule.isCoCartesianEdge_arrow hhB _)
      (by rw [Category.assoc, second_toBase, Category.assoc, NMarked.forgetPromotedArrow_end])
      (by rw [Category.assoc, second_toAlgebra, Category.assoc, fstEdge_end eB])
      ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hs).trans ((ha _).trans
        (congrArg (i ≫ ·) (Category.assoc _ _ _).symm))))
      ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hr).trans (ha _)))
      ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hm).trans (ha _)))
      fun x => (vertex_mem_fullSubcomplex_iff _).1
        ((pullback.fst (selfModule.edgeData qT) (functorPairs.sides qB qC fB fC hB hC)).app _
          (a.app _ x)).2
  let σ' : K ⟶ (coCartesianArrows (selfModule.toBase qT) : SSet.{u}) :=
    Subcomplex.lift σ (range_le_fullSubcomplex σ hσc)
  have hσ' : σ' ≫ (coCartesianArrows _).ι = σ := Subcomplex.lift_ι _ _
  refine ⟨⟨⟨pullback.lift σ' v ?_, ?_, pullback.lift_snd _ _ _⟩⟩⟩
  · simp only [selfModule.edgeData, functorPairs.sides, comp_lift]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [lift_fst]
      rw [reassoc_of% hσ', hσr]
    · simp only [lift_fst, lift_snd]
      rw [reassoc_of% hσ', hσs, Category.assoc]
    · simp only [lift_snd]
      rw [reassoc_of% hσ', reassoc_of% hσm, second_arrow]
  · refine pullback.hom_ext ((cancel_mono (coCartesianArrows _).ι).1 ?_) ?_
    · simp only [Category.assoc, pullback.lift_fst_assoc, hσ', hiσ, a']
    · rw [Category.assoc, pullback.lift_snd, sq.w]

end exteriorFamilies

/-- **An exterior product has coCartesian edges from all families to its values.** -/
theorem IsExternalTensorProduct.exists_edges {P : functorPairs qB qC fB fC ⟶ functorModule qT fT}
    (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P) :
    ∃ ε : exteriorFamilies qB qC qT fB fC hB hC ⟶
        (coCartesianArrows (selfModule.toBase qT) : SSet.{u}),
      ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 0 =
          pullback.fst _ _ ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 0 ∧
      ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 1 =
          pullback.snd _ _ ≫ P ≫ pullback.fst _ _ ∧
      ε ≫ (coCartesianArrows _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase qT) =
          pullback.snd _ _ ≫ bilinearDomain.toBase _ _ _ _ ≫ NMarked.mergePromotedArrow ∧
      ε ≫ (coCartesianArrows _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT) =
          pullback.fst _ _ ≫ (coCartesianArrows _).ι ≫
            (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT) := by
  obtain ⟨hr, hs, hm⟩ := exteriorFamilies.edge_sides (qB := qB) (fB := fB) (hB := hB)
    hP.2.1.2.2.2.1 hP.2.1.2.2.2.2.2
  obtain ⟨ε, hε, hε₀, hε₁, hεs, hεr⟩ := hP.hasCoCartesianEdges (pullback.snd _ _)
    (S := (exteriorFamilies.edge : exteriorFamilies qB qC qT fB fC hB hC ⟶ _) ≫ arrowEnd _ 0)
    (N := (exteriorFamilies.edge : exteriorFamilies qB qC qT fB fC hB hC ⟶ _) ≫ arrowEnd _ 1)
    ⟨exteriorFamilies.edge, fun x => (vertex_mem_fullSubcomplex_iff _).1
      ((pullback.fst (selfModule.edgeData qT) (functorPairs.sides qB qC fB fC hB hC)).app _ x).2,
      rfl, rfl, hs, hr⟩
    (by
      rw [hm, Category.assoc, functorPairs.second_arrow])
  have hι : Subcomplex.lift ε (range_le_fullSubcomplex ε hε) ≫ (coCartesianArrows _).ι = ε :=
    Subcomplex.lift_ι _ _
  have h {Z : SSet.{u}} (φ : (ihom (Δ[1] : SSet.{u})).obj (selfModule qT) ⟶ Z) :
      Subcomplex.lift ε (range_le_fullSubcomplex ε hε) ≫ (coCartesianArrows _).ι ≫ φ = ε ≫ φ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) hι)
  exact ⟨Subcomplex.lift ε (range_le_fullSubcomplex ε hε),
    (h _).trans (hε₀.trans (Category.assoc _ _ _)), (h _).trans hε₁, (h _).trans hεs,
    (h _).trans ((hεr.trans hr.symm).trans (Category.assoc _ _ _))⟩

/-- **The values of an exterior product are the ends of every choice of merges.**  For the edges
`ε` of the exterior product there is a natural equivalence of the ends of the merges `ζ` with the
values that takes the merges to the edges `ε` of the families of the edges `y`. -/
theorem IsExternalTensorProduct.exists_transformation_ends [Quasicategory (selfModule qT)]
    (hT : IsSymmetricMonoidal qT) {D : SSet.{u}}
    {P : functorPairs qB qC fB fC ⟶ functorModule qT fT}
    {ε : exteriorFamilies qB qC qT fB fC hB hC ⟶
      (coCartesianArrows (selfModule.toBase qT) : SSet.{u})}
    (hε₀ : ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 0 =
      pullback.fst _ _ ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 0)
    (hε₁ : ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule qT) 1 =
      pullback.snd _ _ ≫ P ≫ pullback.fst _ _)
    (hεs : ε ≫ (coCartesianArrows _).ι ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase qT) =
      pullback.snd _ _ ≫ bilinearDomain.toBase _ _ _ _ ≫ NMarked.mergePromotedArrow)
    (hεr : ε ≫ (coCartesianArrows _).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT) =
      pullback.fst _ _ ≫ (coCartesianArrows _).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT))
    (m : D ⟶ functorPairs qB qC fB fC) {y : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule qT)}
    (hyc : ∀ x, IsCoCartesianEdge (selfModule.toBase qT) (ihomEdge (y.app _ x)))
    (hys : y ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase qT) =
      m ≫ functorPairs.set qB qC fB fC ≫ NMarked.forgetPromotedArrow)
    (hyr : y ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra qT) =
      m ≫ functorPairs.fstEdge qB qC fB fC hB)
    (hym : y ≫ arrowEnd _ 1 ≫ selfModule.arrow qT =
      m ≫ bilinearDomain.sndVar _ _ _ _ ≫ functorModule.arrow qC fC hC)
    {ζ : D ⊗ Δ[1] ⟶ selfModule qT}
    (hζs : ζ ≫ selfModule.toBase qT =
      arrowHomotopy (m ≫ functorPairs.set qB qC fB fC ≫ NMarked.mergePromotedArrow))
    (hζr : ζ ≫ selfModule.toAlgebra qT = arrowHomotopy (m ≫ functorPairs.fstEdge qB qC fB fC hB))
    (hζ₀ : ι₀ ≫ ζ = y ≫ arrowEnd _ 0)
    (hζc : ∀ k : D _⦋0⦌, IsCoCartesianEdge (selfModule.toBase qT)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ζ))) :
    ∃ (fam : D ⟶ exteriorFamilies qB qC qT fB fC hB hC) (θ : D ⊗ Δ[1] ⟶ selfModule qT)
      (hθ₀ : ι₀ ≫ θ = ι₁ ≫ ζ) (hθ₁ : ι₁ ≫ θ = m ≫ P ≫ pullback.fst _ _)
      (hz₀ : ι₀ ≫ arrowHomotopy (fam ≫ ε ≫ (coCartesianArrows _).ι) = ι₀ ≫ ζ)
      (hz₁ : ι₁ ≫ arrowHomotopy (fam ≫ ε ≫ (coCartesianArrows _).ι) =
        m ≫ P ≫ pullback.fst _ _),
      fam ≫ pullback.snd _ _ = m ∧ fam ≫ pullback.fst _ _ ≫ (coCartesianArrows _).ι = y ∧
      θ ≫ (FurtherNotions.isCommutativeModule_selfModule hT).toAlgebraOver =
        fst _ _ ≫ ι₁ ≫ ζ ≫ (FurtherNotions.isCommutativeModule_selfModule hT).toAlgebraOver ∧
      IsInvertibleTransformation θ ∧
      ∀ k : D _⦋0⦌, HomotopyCategory.homMk (MapEdge.component ζ rfl rfl k).toTruncated ≫
          HomotopyCategory.homMk (MapEdge.component θ hθ₀ hθ₁ k).toTruncated =
        HomotopyCategory.homMk (MapEdge.component _ hz₀ hz₁ k).toTruncated := by
  have hTm := FurtherNotions.isCommutativeModule_selfModule hT
  let l : D ⟶ (coCartesianArrows (selfModule.toBase qT) : SSet.{u}) :=
    Subcomplex.lift y (range_le_fullSubcomplex y hyc)
  have hl : l ≫ (coCartesianArrows _).ι = y := Subcomplex.lift_ι _ _
  let fam : D ⟶ exteriorFamilies qB qC qT fB fC hB hC := pullback.lift l m (by
    simp only [selfModule.edgeData, functorPairs.sides, comp_lift]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [lift_fst]
      rw [reassoc_of% hl, hyr]
    · simp only [lift_fst, lift_snd]
      rw [reassoc_of% hl, hys]
    · simp only [lift_snd]
      rw [reassoc_of% hl, hym])
  have hfl : fam ≫ pullback.fst _ _ = l := pullback.lift_fst _ _ _
  have hfm : fam ≫ pullback.snd _ _ = m := pullback.lift_snd _ _ _
  let z : D ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule qT) :=
    fam ≫ ε ≫ (coCartesianArrows _).ι
  have hz₁ : ι₁ ≫ arrowHomotopy z = m ≫ P ≫ pullback.fst _ _ := by
    rw [ι₁_arrowHomotopy]
    simp only [z, Category.assoc, hε₁, reassoc_of% hfm]
  have hz₀ : ι₀ ≫ arrowHomotopy z = ι₀ ≫ ζ := by
    rw [hζ₀, ι₀_arrowHomotopy]
    simp only [z, Category.assoc, hε₀, reassoc_of% hfl, reassoc_of% hl]
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθi, hθc⟩ := hTm.exists_transformation_ends (H := ζ)
    (H' := arrowHomotopy z) hζc
    (fun k => by
      rw [yonedaEquiv_arrowHomotopy]
      exact (vertex_mem_fullSubcomplex_iff _).1 (ε.app _ (fam.app _ k)).2)
    (by rw [hζs, arrowHomotopy_comp]; simp only [z, Category.assoc, hεs, reassoc_of% hfm])
    (by
      rw [hζr, arrowHomotopy_comp]
      simp only [z, Category.assoc, hεr, reassoc_of% hfl, reassoc_of% hl, hyr])
    (θ := fst _ _ ≫ ι₀ ≫ ζ) (ι₀_fst_assoc _ _) ((ι₁_fst_assoc _ _).trans hz₀.symm)
    (by simp only [Category.assoc])
    fun k => isInvertibleEdge_of_edge_eq (f := Edge.id _) (component_fst_comp _ k).symm
      (isInvertibleEdge_id _)
  refine ⟨fam, θ, hθ₀, hθ₁.trans hz₁, hz₀, hz₁, hfm, by rw [reassoc_of% hfl, hl], hθ, hθi,
    fun k => ?_⟩
  refine Eq.trans ?_ ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
  exact homMk_comp_eq_of_edge_eq (hθc k) rfl rfl (component_fst_comp _ k).symm rfl

end InfinityCat
