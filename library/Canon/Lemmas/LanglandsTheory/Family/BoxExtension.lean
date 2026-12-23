import Canon.Lemmas.LanglandsTheory.Family.BoxData
import Canon.Lemmas.LanglandsTheory.Family.SquareCompletion

/-!
# Prism sections on one output from initiality of its crossing

Over an edge of operators, the crossing of an output of a section is an arrow from the sections on
the space of the operation at level zero to pullbacks of sections on the points at level one.  When
it is strongly initial among those arrows over its map of positions, prism sections extend over the
points of that output, since the crossings along the interval are squares completed against it.

## Main definitions and results

* `LanglandsTheory.IsBoxInitial`: the hypothesis.
* `LanglandsTheory.exists_boxMaps`: the completed squares.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace LanglandsTheory

/-- The family of a composite into the sections. -/
theorem family_comp_app {B E K L L' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} (φ : L' ⟶ L)
    (k : L ⟶ sectionsOn p a) {d : SimplexCategoryᵒᵖ} (x : (K ⊗ L').obj d) :
    (K ◁ (φ ≫ k) ≫ familiesMap p (a ▷ NFin.{w})).app d x =
      (K ◁ k ≫ familiesMap p (a ▷ NFin.{w})).app d (x.1, φ.app d x.2) := by
  have key : ∀ g : K ⊗ L ⟶ E, (K ◁ φ ≫ g).app d x = g.app d (x.1, φ.app d x.2) := fun _ => rfl
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact key (K ◁ k ≫ familiesMap p (a ▷ NFin.{w}))

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {σ : ComposableArrows O 1} {p : E ⟶ B ⊗ NFin.{w}}
  {c : Fin (π.obj (σ.obj 1)).card}

variable (β p) in
/-- The crossing of an output is strongly initial among the arrows over its map of positions. -/
def IsBoxInitial (s : partPoints ω σ ⟶ E) (c : Fin (π.obj (σ.obj 1)).card) : Prop :=
  ∃ (x : (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌)
    (y : (sectionsOn p (outputBase ω β c)) _⦋0⦌)
    (θ : Edge x ((sectionsPullback p (toOutput ω c) (toOutput_base ω β c)).app _ y)),
    familyAt y = (outputPoints ω c).ι ≫ s ∧
      pointedSetAt p (outputBase ω β c) y = positionsVertex (raisedPart c) ∧
      edgeFamily θ.edge = sourcePoints ω c ≫ s ∧
      (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ θ.edge =
        SSet.yonedaEquiv (partsPositions (partEdge (crossHom c))) ∧
      IsStronglyInitial (SquareCompletion.arrowVertex
        (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})) θ)

variable (ω c) in
/-- The points over the parts of an output, times the interval. -/
abbrev boxParts : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).Subcomplex :=
  prismOver ω σ (sourceOf c) ⊔ prismOver ω σ (outputOf c)

variable (ω c) in
/-- Where the sections are given. -/
abbrev boxRim {T : SSet.{w}} (T' : T.Subcomplex) :=
  rim ((prismEnds ω σ ⊔ lowPrism ω σ) ⊓ boxParts ω c) (boxParts ω c) T'

variable {L T : SSet.{w}} {T' : T.Subcomplex}

/-- Points from the space are given at given parameters, at the ends and at level zero. -/
theorem range_sourceAt_le {time level : L ⟶ Δ[1]} {param : L ⟶ T}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (y : L.obj d), param.app d y ∈ T'.obj d ∨
      time.app d y ∈ (Λ[1, 0] : (Δ[1] : SSet.{w}).Subcomplex).obj d ∨
      time.app d y ∈ (Λ[1, 1] : (Δ[1] : SSet.{w}).Subcomplex).obj d ∨
      ∀ i, stdSimplex.asOrderHom (level.app d y) i = 0) :
    Subcomplex.range (sourceAt ω c time level param) ≤ boxRim ω c T' := by
  rintro d _ ⟨x, rfl⟩
  have hR := sourcePoints_mem ω c ((partSpace ω (startPart c) ◁ level).app d x)
  refine mem_rim.2 ⟨Or.inl hR, (h d x.2).imp id fun h => ⟨?_, Or.inl hR⟩⟩
  rcases h with h | h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inr h)
  · refine Or.inr fun i => ?_
    refine (congrArg SubOperation.level
      (partAt_sourcePoints ω c ((partSpace ω (startPart c) ◁ level).app d x) i)).le.trans ?_
    exact (congrArg SubOperation.level (if_pos (h i))).le

/-- Points at level one are given at given parameters and at the ends. -/
theorem range_outputAt_le {time : L ⟶ Δ[1]} {param : L ⟶ T}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (y : L.obj d), param.app d y ∈ T'.obj d ∨
      time.app d y ∈ (Λ[1, 0] : (Δ[1] : SSet.{w}).Subcomplex).obj d ∨
      time.app d y ∈ (Λ[1, 1] : (Δ[1] : SSet.{w}).Subcomplex).obj d) :
    Subcomplex.range (outputAt ω c time param) ≤ boxRim ω c T' := by
  rintro d _ ⟨x, rfl⟩
  refine mem_rim.2 ⟨Or.inr x.1.2, (h d x.2).imp id fun h => ⟨?_, Or.inr x.1.2⟩⟩
  rcases h with h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inr h)

variable {s : partPoints ω σ ⟶ E} {f : (boxRim ω c T' : SSet.{w}) ⟶ E}

/-- The values at time zero are prescribed. -/
theorem app_eq_of_time_zero
    (hfd : IsFixedOn (Subcomplex.homOfLE (inf_le_left :
      prismBase ω σ ⊓ boxParts ω c ≤ prismBase ω σ) ≫ (prismBase ω σ).ι ≫ fst _ _ ≫ s) f)
    {d : SimplexCategoryᵒᵖ} (z : (boxRim ω c T' : SSet.{w}).obj d)
    (hz : z.1.1.2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{w}).Subcomplex).obj d) :
    f.app d z = s.app d z.1.1.1 :=
  hfd d z ⟨Or.inl hz, (mem_rim.1 z.2).1⟩

/-- The values at time zero, as source data. -/
theorem isSourceData_fixed
    (hfd : IsFixedOn (Subcomplex.homOfLE (inf_le_left :
      prismBase ω σ ⊓ boxParts ω c ≤ prismBase ω σ) ≫ (prismBase ω σ).ι ≫ fst _ _ ≫ s) f)
    {x x' : (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌} (θ : Edge x x')
    (hθ : edgeFamily θ.edge = sourcePoints ω c ≫ s)
    (hθp : (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})).app _ θ.edge =
      SSet.yonedaEquiv (partsPositions (partEdge (crossHom c))))
    (level : L ⟶ Δ[1]) (param : L ⟶ T) :
    IsSourceData f (level ≫ SSet.yonedaEquiv.symm θ.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) level param := by
  refine ⟨?_, fun d z => ?_⟩
  · rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hθp, Equiv.symm_apply_apply]
  · refine ⟨range_sourceAt_le (fun _ _ => Or.inr (Or.inl ((mem_horn_one_iff _ 0).2 fun _ => rfl))) _
      ⟨z, rfl⟩, ?_⟩
    refine (family_comp_app level _ z).trans (Eq.trans ?_
      (app_eq_of_time_zero hfd ⟨_, _⟩ ((mem_horn_one_iff _ 0).2 fun _ => rfl)).symm)
    have key : ∀ Ψ : partSpace ω (startPart c) ⊗ (Δ[1] : SSet.{w}) ⟶ E,
        Ψ = sourcePoints ω c ≫ s → Ψ.app d (z.1, level.app d z.2) =
          s.app d ((sourcePoints ω c).app d (z.1, level.app d z.2)) := by
      rintro _ rfl; rfl
    exact key _ hθ

variable [Quasicategory B]

/-- **The completed squares of an output.** -/
theorem exists_boxMaps (hp : InnerFibration p) (hbox : IsBoxInitial β p s c)
    (hf : IsMarkedSection p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ) f)
    (hfd : IsFixedOn (Subcomplex.homOfLE (inf_le_left :
      prismBase ω σ ⊓ boxParts ω c ≤ prismBase ω σ) ≫ (prismBase ω σ).ι ≫ fst _ _ ≫ s) f) :
    ∃ (b : T ⊗ Δ[1] ⟶ sectionsOn p (outputBase ω β c))
      (Q : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ sectionsOn p (partSpace.base ω β (startPart c))),
      ι₁ ≫ Q = b ≫ sectionsPullback p (toOutput ω c) (toOutput_base ω β c) ∧
      b ≫ coCartesianSectionsProj p _ = SSet.const (positionsVertex (raisedPart c)) ∧
      Q ≫ coCartesianSectionsProj p _ = snd _ _ ≫ partsPositions (partEdge (crossHom c)) ∧
      IsSourceData f (ι₀ ≫ Q) (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (fst _ _) ∧
      IsSourceData f (ι₀ ▷ Δ[1] ≫ Q)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _) (fst _ _) ∧
      IsSourceData f (ι₁ ▷ Δ[1] ≫ Q)
        (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (snd _ _) (fst _ _) ∧
      IsSourceData f (T'.ι ▷ Δ[1] ▷ Δ[1] ≫ Q)
        (fst _ _ ≫ snd _ _) (snd _ _) (fst _ _ ≫ fst _ _ ≫ T'.ι) ∧
      IsOutputData f (ι₀ ≫ b) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ∧
      IsOutputData f (ι₁ ≫ b) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T) ∧
      IsOutputData f (T'.ι ▷ Δ[1] ≫ b) (snd _ _) (fst _ _ ≫ T'.ι) := by
  obtain ⟨x, y, θ, hy, hyp, hθ, hθp, hinit⟩ := hbox
  have := quasicategory_tensor_NFin B
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : InnerFibration (coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})) :=
    innerFibration_familiesProj hp
  let R := sectionsPullback p (toOutput ω c) (toOutput_base ω β c)
  let π' := coCartesianSectionsProj p (partSpace.base ω β (startPart c) ▷ NFin.{w})
  let t : Fin 2 → (Δ[1] : SSet.{w}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (i : Fin 2) {X : SSet.{w}} (y : X.obj d),
      (SSet.const (t i) : X ⟶ Δ[1]).app d y ∈ (Λ[1, i] : (Δ[1] : SSet.{w}).Subcomplex).obj d :=
    fun d i _ y => (mem_horn_one_iff _ i).2 fun _ => rfl
  obtain ⟨a, ha⟩ := exists_isSourceData (c := c) hf (L := T ⊗ Δ[1]) (snd _ _) (SSet.const (t 0))
    (fst _ _) (range_sourceAt_le fun d _ => Or.inr (Or.inr (Or.inr fun _ => rfl)))
  obtain ⟨G, hG⟩ := exists_isSourceData (c := c) hf (L := T ⊗ Δ[1]) (SSet.const (t 1)) (snd _ _)
    (fst _ _) (range_sourceAt_le fun d z => Or.inr (Or.inr (Or.inl (hend d 1 z))))
  obtain ⟨F, hF⟩ := exists_isOutputData (c := c) hf (L := T) (SSet.const (t 1)) (𝟙 T)
    (range_outputAt_le fun d z => Or.inr (Or.inr (hend d 1 z)))
  obtain ⟨b₀, hb₀⟩ := exists_isOutputData (c := c) hf (L := (T' : SSet.{w}) ⊗ Δ[1]) (snd _ _)
    (fst _ _ ≫ T'.ι) (range_outputAt_le fun _ z => Or.inl z.1.2)
  obtain ⟨Q₀, hQ₀⟩ := exists_isSourceData (c := c) hf (L := ((T' : SSet.{w}) ⊗ Δ[1]) ⊗ Δ[1])
    (fst _ _ ≫ snd _ _) (snd _ _) (fst _ _ ≫ fst _ _ ≫ T'.ι)
    (range_sourceAt_le fun _ z => Or.inl z.1.1.2)
  have hfix := fun {L : SSet.{w}} (level : L ⟶ Δ[1]) (param : L ⟶ T) =>
    isSourceData_fixed hfd θ hθ hθp level param
  have hconstx : ∀ {L : SSet.{w}} (param : L ⟶ T),
      IsSourceData f (SSet.const x : L ⟶ _) (SSet.const (t 0)) (SSet.const (t 0)) param :=
    fun {L} param => by
      have h := hfix (SSet.const (t 0)) param
      rwa [SSet.const_comp, yonedaEquiv_symm_app_zero, θ.src_eq] at h
  have hconsty : ∀ {L : SSet.{w}} (param : L ⟶ T),
      IsOutputData f (SSet.const y : L ⟶ _) (SSet.const (t 0)) param := fun {L} param => by
    refine ⟨(SSet.const_comp _ _).trans (congrArg SSet.const hyp), fun d z => ?_⟩
    have hm := range_outputAt_le (c := c) (T' := T') (time := SSet.const (t 0)) (param := param)
      (fun d z => Or.inr (Or.inl (hend d 0 z))) _ ⟨z, rfl⟩
    refine ⟨hm, Eq.trans ?_ (app_eq_of_time_zero hfd ⟨_, hm⟩ (hend d 0 z.2)).symm⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hy d) z.1
  have hsrc : π'.app _ x = (partsPositions (partEdge (crossHom c))).app _ (t 0) := by
    rw [← θ.src_eq, SSet.δ_naturality_apply, hθp, ← yonedaEquiv_symm_app_zero,
      Equiv.symm_apply_apply]
  have hbase : SquareCompletion.baseEdge π' θ = partsPositions (partEdge (crossHom c)) := by
    rw [SquareCompletion.baseEdge, hθp, Equiv.symm_apply_apply]
  obtain ⟨b, Q, hb0, hb1, hQ0, hQ1, hQθ, hQG, hQp, hbT, hQT⟩ :=
    SquareCompletion.exists_square (π := π') (R := R) (θ := θ) T' hinit
      (a := a) (G := G) (F := F) (b₀ := b₀) (Q₀ := Q₀)
      ((ha.comp ι₀).eq (hconstx (𝟙 T)) (by simp [t])
        (by simp [SSet.comp_const]) (by simp))
      (ha.proj.trans ((SSet.const_comp _ _).trans (congrArg SSet.const hsrc.symm)))
      ((hG.comp ι₀).eq (ha.comp ι₁) (by simp [t, SSet.comp_const]) (by simp [t, SSet.comp_const])
        (by simp))
      ((hG.comp ι₁).eq hF.restrict (by simp [SSet.comp_const]) (by simp)
        (by simp))
      (by rw [hbase]; exact hG.proj)
      ((hb₀.comp ι₀).eq (hconsty T'.ι) (by simp [t]) (by simp))
      ((hb₀.comp ι₁).eq (hF.comp T'.ι) (by simp [t, SSet.comp_const]) (by simp))
      ((hQ₀.comp ι₀).eq (ha.comp (T'.ι ▷ Δ[1])) (by simp) (by simp [t, SSet.comp_const]) (by simp))
      ((hQ₀.comp ι₁).eq hb₀.restrict (by simp) (by simp) (by simp))
      ((hQ₀.comp (ι₀ ▷ Δ[1])).eq (hfix (snd _ _) (fst _ _ ≫ T'.ι)) (by simp [SSet.comp_const])
        (by simp) (by simp))
      ((hQ₀.comp (ι₁ ▷ Δ[1])).eq (hG.comp (T'.ι ▷ Δ[1])) (by simp [t, SSet.comp_const]) (by simp)
        (by simp))
      (by rw [hbase, hQ₀.proj])
  rw [hbase] at hQp
  refine ⟨b, Q, hQ1, ?_, hQp, hQ0 ▸ ha, hQθ ▸ hfix _ _, hQG ▸ hG, hQT ▸ hQ₀,
    hb0 ▸ hconsty _, hb1 ▸ hF, hbT ▸ hb₀⟩
  rw [← sectionsPullback_proj p (toOutput ω c) (toOutput_base ω β c), ← Category.assoc, ← hQ1,
    Category.assoc, hQp, ← Category.assoc, ι₁_snd, SSet.const_comp]
  refine congrArg SSet.const ?_
  refine congrArg ((nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _) ?_
  exact (yonedaEquiv_symm_app_one _).trans (nerve.edgeMk (crossHom c)).tgt_eq

end LanglandsTheory

end
