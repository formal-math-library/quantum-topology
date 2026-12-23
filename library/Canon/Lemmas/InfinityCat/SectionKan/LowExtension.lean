import Canon.Lemmas.InfinityCat.KanExtension.OutsideExtension
import Canon.Lemmas.InfinityCat.SectionKan.LowCones
import Canon.Lemmas.InfinityCat.SectionKan.LowStart

/-!
# Sections on the low part extend to the pointed stage

Let `p` be a coCartesian fibration over the nerve of `B` and `o`, `z` a pointed pair such that
every other object has cells with jointly invertible associated functors.  A section on the
pointed stage with coCartesian images of the arrows in `I` is a right Kan extension of its
restriction to the low part, and every section on the low part extends to one, if these arrows
are detected by those to `o`.  So these extensions are initial over restriction (compare Lurie,
*Higher algebra*, Section 3.1.3, and *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.SectionKan.isInitialOver_restrictToLow`
* `InfinityCat.SectionKan.IsPointedPair.exists_isInitialOver_restrictToLow`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.SectionKan

open KanExtension

variable {B : Type u} [Category.{0} B] {W I : MorphismProperty B} [W.IsMultiplicative]
  {X : SSet.{u}} {p : X ⟶ nerve B} {o z : B}

variable (W I p o) in
/-- The sections on the pointed stage with coCartesian images of `I` at time `1`. -/
abbrev pointedSections :
    ((ihom (nerve (Pointed W o))).obj X).Subcomplex :=
  stageSections (O := fun b : Sub W ↦ (subIncl W).obj b = o) (W := identities (Sub W)) p
    (subIncl W) Set.univ (cartesianCondition p (nerveMap (subIncl W)) I)

variable (W I p o z) in
/-- Restriction from the pointed stage to its low part. -/
abbrev restrictToLow : (pointedSections W I p o : SSet.{u}) ⟶
    (fullSections p (nerveMap (lowProj W o z)) Set.univ : SSet.{u}) :=
  restrict (nerveMap (isLow W o z).ι) rfl fun _ _ _ ↦ trivial

variable (W o z) in
/-- The chains in the low objects, as chains of the low part. -/
def lowChains : (chainsIn (IsLowOp W o z) : SSet.{u}) ⟶ nerve (Low W o z) where
  app _ := ↾fun x ↦ ObjectProperty.lift (isLow W o z) x.1 x.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

variable (p W I o z) in
/-- The data of cells with the Segal condition at every object other than `o` and `z`. -/
abbrev HasSegalCells : Prop :=
  ∀ b : B, b ≠ o → b ≠ z → ∃ (ι : Type) (_ : Finite ι) (ρ : ι → (b ⟶ o))
    (G : ι → ((fibre p (nerveEquiv.symm b) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm o))),
      IsCellFamily W o z b ρ ∧ (∀ i, I (ρ i)) ∧
        (∀ i, IsAssociatedFunctor p (nerve.edgeMk (ρ i)) (G i)) ∧ IsEquivalence (Pi.lift G)

/-- The leg of a section at an object under `b` is its edge at the arrow under it. -/
theorem app_outsideCone_edge (t : nerve (Pointed W o) ⟶ X) (b : (Pointed W o)ᵒᵖ)
    (e : Below (IsLowOp W o z) b) :
    opObjEquiv ((nerveMap (outsideCone (IsLowOp W o z) b) ≫ dual (𝟭 _) t).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1)))) =
        t.app (op ⦋1⦌) (ComposableArrows.mk₁ e.hom.unop) := by
  refine congrArg (t.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg Quiver.Hom.unop
    (show (outsideCone (IsLowOp W o z) b).map (Join.edge e (0 : Fin 1)) = e.hom from
      Category.comp_id _)

variable (hP : IsPointedPair W o z) (hp : IsCoCartesianFibration p)
  (hfin : ∀ x : X _⦋0⦌, p.app _ x = nerveEquiv.symm z → IsFinalOver p x)
  (hcell : HasSegalCells W I p o z)

include hP hp hfin hcell in
/-- A section on the pointed stage with coCartesian images of `I` at time `1` is a right Kan
extension of its restriction to the low part. -/
theorem isColimitOver_outsideCone_low (t : nerve (Pointed W o) ⟶ X)
    (ht : t ≫ p = nerveMap (pointedProj W o))
    (htop : homVertexEquiv _ X (nerveMap (Stage.top _ _) ≫ t) ∈
      cartesianCondition p (nerveMap (subIncl W)) I)
    (b : (Pointed W o)ᵒᵖ) (hb : ¬ IsLowOp W o z b) :
    NerveCone.IsColimitOver (opFunctor.map p)
      (nerveMap (outsideCone (IsLowOp W o z) b) ≫ dual (𝟭 _) t) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = op ((Stage.top _ _).obj c) :=
    ⟨b.unop.obj, congrArg op (Stage.ext rfl (time_eq_one hb))⟩
  obtain ⟨ι, _, ρ, G, hρ, hρI, hG, hE⟩ := hcell ((subIncl W).obj c)
    (fun h ↦ hb (Or.inl h)) fun h ↦ hb (Or.inr h)
  refine IsCellFamily.isColimitOver_low (b := op ((Stage.top _ _).obj c)) hP hρ hb hp hfin hG hE _
    ?_ fun e he ↦ ?_
  · rw [Category.assoc, dual_comp_opFunctor_map, ht]
  · obtain ⟨i, rfl⟩ := exists_eq_cellUnder (b := op ((Stage.top _ _).obj c)) hρ hb he
    rw [app_outsideCone_edge]
    let f : c ⟶ toSub W o := (cellUnder (b := op ((Stage.top _ _).obj c)) hρ i).hom.unop.1
    have h : IsCoCartesianEdge p (((homVertexEquiv _ X).symm (homVertexEquiv _ X
        (nerveMap (Stage.top _ _) ≫ t))).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
      htop _ (hρI i)
    rw [Equiv.symm_apply_apply] at h
    refine (congrArg (IsCoCartesianEdge p) (congrArg (t.app (op ⦋1⦌)) ?_)).mp h
    exact ComposableArrows.ext₁ rfl rfl
      ((pointedHom_ext rfl).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

include hP hp hfin hcell in
/-- **Sections on the pointed stage are initial over restriction to the low part.** -/
theorem isInitialOver_restrictToLow (m : (pointedSections W I p o : SSet.{u}) _⦋0⦌) :
    IsInitialOver (restrictToLow W I p o z) m := by
  have := hp.1
  intro n σ τ hστ hm
  let M := pointedSections W I p o
  let v := nerveMap (pointedProj W o)
  let P : nerve (Pointed W o) ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X := MonoidalClosed.uncurry (σ ≫ M.ι)
  let T : nerve (Low W o z) ⊗ Δ[n + 1] ⟶ X :=
    MonoidalClosed.uncurry (τ ≫ (fullSections p _ Set.univ).ι)
  have hsq : nerveMap (isLow W o z).ι ▷ _ ≫ P = nerve (Low W o z) ◁ ∂Δ[n + 1].ι ≫ T := by
    have h := congrArg (fun φ ↦ MonoidalClosed.uncurry
      (φ ≫ (fullSections p (nerveMap (lowProj W o z)) Set.univ).ι)) hστ
    simp only [Category.assoc] at h
    rw [show restrictToLow W I p o z ≫ _ = _ from restrict_ι _ _ _, ← Category.assoc σ, uncurry_pre,
      MonoidalClosed.uncurry_natural_left (f := ∂Δ[n + 1].ι)] at h
    exact h
  have hPp : P ≫ p = fst _ _ ≫ v := by
    have h := uncurry_sections_comp (π := p) (u := v)
      (σ ≫ Subcomplex.homOfLE (inf_le_left : M ≤ sections p _))
    rwa [Category.assoc, Subcomplex.homOfLE_ι] at h
  have hTp : T ≫ p = fst _ _ ≫ nerveMap (lowProj W o z) := by
    have h := uncurry_sections_comp (π := p) (u := nerveMap (lowProj W o z))
      (τ ≫ Subcomplex.homOfLE (inf_le_left : fullSections p _ Set.univ ≤ sections p _))
    rwa [Category.assoc, Subcomplex.homOfLE_ι] at h
  obtain ⟨H, hHP, hHT, hHp⟩ := exists_boundary_family_extension (q := p) (k := n + 1)
    (Y := IsLowOp W o z) n.succ_ne_zero P hPp (lowChains W o z ▷ _ ≫ T)
    (by rw [Category.assoc, hTp, whiskerRight_fst_assoc]; rfl)
    (by
      ext d ⟨y, s⟩
      exact congrArg (fun φ ↦ φ.app d ((lowChains W o z).app d y, s)) hsq)
    fun a b hb ↦ by
      refine isColimitOver_outsideCone_low hP hp hfin hcell _ ?_ ?_ b hb
      · rw [Category.assoc, hPp, lift_fst_assoc, Category.id_comp]
      · rw [← homVertexEquiv_symm_app]
        have h := ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ a).2.2).2
        refine (congrArg (· ∈ cartesianCondition p (nerveMap (subIncl W)) I) ?_).mp h
        exact (homVertexEquiv _ X).symm.injective ((homVertexEquiv_symm_pre_app _ _).trans
          (Equiv.symm_apply_apply _ _).symm)
  obtain ⟨g, hg⟩ := exists_hom_sections H hHp
  have hgσ : ∂Δ[n + 1].ι ≫ g ≫ (sections p _).ι = σ ≫ M.ι := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, hg, hHP]
  have hle : Subcomplex.range (g ≫ (sections p _).ι) ≤ M := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun y ↦ ?_)
    · rintro d _ ⟨x, rfl⟩
      exact (g.app d x).2
    · have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        exact Set.mem_univ _
      rw [show (g ≫ (sections p _).ι).app _ y = (σ.app _ ⟨y, hy⟩).1 from
        congrArg (fun φ ↦ φ.app _ ⟨y, hy⟩) hgσ]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2.2
  refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
  · rw [← cancel_mono M.ι, Category.assoc, Subcomplex.lift_ι, hgσ]
  · refine (cancel_mono (fullSections p (nerveMap (lowProj W o z)) Set.univ).ι).1 ?_
    rw [Category.assoc, show restrictToLow W I p o z ≫ _ = _ from restrict_ι _ _ _,
      ← Category.assoc, Subcomplex.lift_ι]
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_pre, hg]
    ext d ⟨x, s⟩
    exact congrArg (fun φ ↦ φ.app d
      ((⟨(nerveMap (isLow W o z).ι).app d x, fun i ↦
        ((x : ComposableArrows (Low W o z) _).obj i).property⟩ :
        (chainsIn (IsLowOp W o z) : SSet.{u}).obj d), s)) hHT

include hp in
/-- A section on the pointed stage with the condition at time `1` is a vertex of these sections. -/
theorem exists_pointedSections_vertex (t : nerve (Pointed W o) ⟶ X)
    (htp : t ≫ p = nerveMap (pointedProj W o))
    (htop : homVertexEquiv _ X (nerveMap (Stage.top _ _) ≫ t) ∈
      cartesianCondition p (nerveMap (subIncl W)) I) :
    ∃ m : (pointedSections W I p o : SSet.{u}) _⦋0⦌, (homVertexEquiv _ X).symm m.1 = t := by
  have := hp.1
  obtain ⟨g, hg⟩ := exists_hom_sections (T := Δ[0]) (fst _ _ ≫ t)
    (by rw [Category.assoc, htp])
  let y := g.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hy : (homVertexEquiv _ X).symm y.1 = t := by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (g ≫ (sections p (nerveMap (pointedProj W o))).ι) _).trans ?_
    rw [hg, lift_fst_assoc, Category.id_comp]
  have hyP : y.1 ∈ stageCondition (O := fun b : Sub W ↦ (subIncl W).obj b = o)
      (W := identities (Sub W)) Set.univ (cartesianCondition p (nerveMap (subIncl W)) I) := by
    refine ⟨trivial, ?_⟩
    rw [show ((MonoidalClosed.pre (nerveMap (Stage.top _ _))).app X).app _ y.1 =
      homVertexEquiv _ X (nerveMap (Stage.top _ _) ≫ t) from (homVertexEquiv _ X).symm.injective
        (by rw [homVertexEquiv_symm_pre_app, hy, Equiv.symm_apply_apply])]
    exact htop
  exact ⟨⟨y.1, y.2, (vertex_mem_fullSubcomplex_iff _).2 hyP⟩, hy⟩

variable (hnull : ∀ (b : B) (g : b ⟶ z) (h : z ⟶ o), ¬ I (g ≫ h))
  (hdetect : ∀ t : nerve (Sub W) ⟶ X, t ≫ p = nerveMap (subIncl W) →
    (∀ (b : Sub W) (f : b ⟶ toSub W o), I ((subIncl W).map f) →
      IsCoCartesianEdge p (t.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) →
    homVertexEquiv _ X t ∈ cartesianCondition p (nerveMap (subIncl W)) I)

include hP hp hfin hnull hdetect in
/-- A section on the pointed stage sends `I` at time `1` to coCartesian edges if it does so at
the arrows to `o` out of the objects outside the low part. -/
theorem mem_cartesianCondition_top (t : nerve (Pointed W o) ⟶ X)
    (htp : t ≫ p = nerveMap (pointedProj W o))
    (hout : ∀ (c : Sub W) (f : c ⟶ toSub W o), ¬ isLow W o z ((Stage.top _ _).obj c) →
      I ((subIncl W).map f) → IsCoCartesianEdge p
        ((nerveMap (Stage.top _ _) ≫ t).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    homVertexEquiv _ X (nerveMap (Stage.top _ _) ≫ t) ∈
      cartesianCondition p (nerveMap (subIncl W)) I := by
  let s := nerveMap (isLow W o z).ι ≫ t
  have hsp : s ≫ p = nerveMap (lowProj W o z) := by rw [Category.assoc, htp]; rfl
  refine hdetect _ (by rw [Category.assoc, htp]; rfl) fun c f hf ↦ ?_
  have hfW : W ((subIncl W).map f) := f.hom.2.2 (toSub W o).property
  by_cases hlow : isLow W o z ((Stage.top _ _).obj c)
  swap
  · exact hout c f hlow hf
  let e : ComposableArrows (Low W o z) 1 := ComposableArrows.mk₁
    (ObjectProperty.homMk ((Stage.top (fun b : Sub W ↦ (subIncl W).obj b = o)
        (identities (Sub W))).map f) : (⟨_, hlow⟩ : Low W o z) ⟶ ⟨_, Or.inl rfl⟩)
  refine (congrArg (IsCoCartesianEdge p) ?_).mp (isCoCartesianEdge_app_low hp
    (fun a ha x hx ↦ hfin x (hx.trans (ComposableArrows.ext₀ ha))) hsp e (Or.inr ?_))
  · exact (congrArg (t.app (op ⦋1⦌))
      (show (nerveMap (isLow W o z).ι).app (op ⦋1⦌) e =
          (nerveMap (Stage.top _ _)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) from
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  · rcases hlow with hc | hc
    · obtain rfl : c = toSub W o := sub_ext W hc
      obtain rfl : f = 𝟙 _ := by
        refine ObjectProperty.hom_ext _ (Stage.hom_ext ?_)
        rcases hP.id_or_null _ hfW with h | ⟨g, h, -, -, hgh⟩
        · exact h
        · exact absurd (hgh ▸ hf) (hnull _ g h)
      exact ⟨_, congrArg ComposableArrows.mk₁ (ObjectProperty.hom_ext _ ((Stage.top _ _).map_id _))⟩
    · obtain rfl : c = toSub W z := sub_ext W hc
      exact absurd ((Category.id_comp ((subIncl W).map f)).symm ▸ hf) (hnull z (𝟙 z) _)

include hP hp hfin hcell hnull hdetect in
/-- **Sections on the low part extend to sections on the pointed stage that are initial over
restriction.** -/
theorem IsPointedPair.exists_isInitialOver_restrictToLow
    (a : (fullSections p (nerveMap (lowProj W o z)) Set.univ : SSet.{u}) _⦋0⦌) :
    ∃ m, (restrictToLow W I p o z).app (op ⦋0⦌) m = a ∧
      IsInitialOver (restrictToLow W I p o z) m := by
  have := hp.1
  let s := (homVertexEquiv _ X).symm a.1
  have hsp : s ≫ p = nerveMap (lowProj W o z) :=
    sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ a)
  have hgp : (lowChains W o z ≫ s) ≫ p =
      (chainsIn (IsLowOp W o z)).ι ≫ nerveMap (pointedProj W o) := by
    rw [Category.assoc, hsp]; rfl
  choose ι hι ρ K hρ hρI hK hE using hcell
  have hcones : ∀ (b : (Pointed W o)ᵒᵖ) (hb : ¬ IsLowOp W o z b),
      ∃ F : nerve (Join (Below (IsLowOp W o z) b) (Fin 1)) ⟶ X.op,
        nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = belowGiven b (lowChains W o z ≫ s) ∧
          F ≫ opFunctor.map p = lowBase W o z b ∧
            NerveCone.IsColimitOver (opFunctor.map p) F ∧
              ∀ e, IsCellUnder z (ρ _ (fun h ↦ hb (Or.inl h)) fun h ↦ hb (Or.inr h)) e →
                IsCoCartesianEdge p (opObjEquiv
                  (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1))))) := fun b hb ↦
    have := hι _ (fun h ↦ hb (Or.inl h)) fun h ↦ hb (Or.inr h)
    (hρ _ _ _).exists_lowCone hP hb hp hfin (hK _ _ _) (hE _ _ _) _
      (belowGiven_comp b hgp)
  choose F hFD hFp hF hleg using hcones
  obtain ⟨t, htg, htp, htF⟩ := exists_chainsIn_extension (lowChains W o z ≫ s) _ hgp F hFp hF hFD
  have htlow : nerveMap (isLow W o z).ι ≫ t = s := by
    ext d x
    exact congrArg (fun φ ↦ φ.app d ⟨(nerveMap (isLow W o z).ι).app d x,
      fun i ↦ ((x : ComposableArrows (Low W o z) _).obj i).property⟩) htg
  have htop : homVertexEquiv _ X (nerveMap (Stage.top _ _) ≫ t) ∈
      cartesianCondition p (nerveMap (subIncl W)) I := by
    refine mem_cartesianCondition_top hP hp hfin hnull hdetect t htp fun c f hlow hf ↦ ?_
    have hfW : W ((subIncl W).map f) := f.hom.2.2 (toSub W o).property
    let b : (Pointed W o)ᵒᵖ := op ((Stage.top _ _).obj c)
    have h₁ : (subIncl W).obj c ≠ o := fun h ↦ hlow (Or.inl h)
    have h₂ : (subIncl W).obj c ≠ z := fun h ↦ hlow (Or.inr h)
    rcases (hρ _ h₁ h₂).cell_or_null _ hfW with ⟨i, hi⟩ | ⟨g, h, -, -, hgh⟩
    · let e : Below (IsLowOp W o z) b := cellUnder (b := b) (hρ _ h₁ h₂) i
      have h := hleg b hlow e ⟨i, rfl⟩
      rw [← htF b hlow, app_outsideCone_edge] at h
      refine (congrArg (IsCoCartesianEdge p) (congrArg (t.app (op ⦋1⦌)) ?_)).mp h
      refine ComposableArrows.ext₁ rfl rfl
        (Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm)
      exact pointedHom_ext hi.symm
    · exact absurd (hgh ▸ hf) (hnull _ g h)
  obtain ⟨m, hm⟩ := exists_pointedSections_vertex hp t htp htop
  refine ⟨m, Subtype.ext ?_,
    isInitialOver_restrictToLow hP hp hfin
      (fun b h₁ h₂ ↦ ⟨_, hι b h₁ h₂, _, _, hρ b h₁ h₂, hρI b h₁ h₂, hK b h₁ h₂, hE b h₁ h₂⟩) _⟩
  have hres : restrictToLow W I p o z ≫ (fullSections p _ Set.univ).ι =
      (pointedSections W I p o).ι ≫ (MonoidalClosed.pre (nerveMap (isLow W o z).ι)).app X :=
    restrict_ι _ _ _
  refine (congrArg (fun φ : (pointedSections W I p o : SSet.{u}) ⟶ _ ↦ φ.app (op ⦋0⦌) m)
    hres).trans ?_
  refine (homVertexEquiv _ X).symm.injective ?_
  exact (homVertexEquiv_symm_pre_app (nerveMap (isLow W o z).ι) m.1).trans
    ((congrArg (nerveMap (isLow W o z).ι ≫ ·) hm).trans htlow)

end InfinityCat.SectionKan
