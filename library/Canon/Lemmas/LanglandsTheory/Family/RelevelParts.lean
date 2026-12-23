import Canon.Lemmas.LanglandsTheory.Family.LowPrism

/-!
# Prism sections on the parts with the output at the second level

Over an edge of operators, a part with the output at the second level has a part at level one over
it.  Along this move, prism sections that are given on the parts from the first level and on those
at level one extend to all simplices of parts with the output at the second level.

## Main definitions and results

* `LanglandsTheory.relevelMap`: the move to level one.
* `LanglandsTheory.extendsFixing_relevel`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace LanglandsTheory

/-- Values on a simplicial subset, carried back along a homotopy that keeps it and ends in it,
with invertible components at the last vertices of the other simplices. -/
theorem exists_carriedBack {E S Z P : SSet.{w}} {p : E ⟶ S} [InnerFibration p] [Quasicategory S]
    (A : P.Subcomplex) (hA : ∀ u : P _⦋0⦌, u ∈ A.obj (op ⦋0⦌)) (Hm : Δ[1] ⊗ P ⟶ Z)
    {R : Z.Subcomplex} {f : (R : SSet.{w}) ⟶ E} (v : Z ⟶ S) (hf : f ≫ p = R.ι ≫ v)
    (hHA : ∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{w}).obj Δ) (z : P.obj Δ),
      z ∈ A.obj Δ → Hm.app Δ (t, z) ∈ R.obj Δ)
    (hH₁ : ∀ (Δ : SimplexCategoryᵒᵖ) (z : P.obj Δ),
      Hm.app Δ ((atTime 1 P).app Δ z) ∈ R.obj Δ)
    (hinv : ∀ (n : ℕ) (b : P _⦋n + 1⦌), b ∉ A.obj _ →
      ∀ hz, E.IsInvertibleEdge (f.app _ ⟨Hm.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        P.σ 0 (P.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b)), hz⟩)) :
    ∃ l : Δ[1] ⊗ P ⟶ E, l ≫ p = Hm ≫ v ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{w}).obj Δ) (z : P.obj Δ) (h : z ∈ A.obj Δ),
        l.app Δ (t, z) = f.app Δ ⟨Hm.app Δ (t, z), hHA Δ t z h⟩ := by
  let g : Δ[1] ⊗ (A : SSet.{w}) ⟶ E := Subcomplex.lift (Δ[1] ◁ A.ι ≫ Hm) (by
    rintro Δ _ ⟨x, rfl⟩
    exact hHA Δ x.1 x.2.1 x.2.2) ≫ f
  let b₁ : P ⟶ E := Subcomplex.lift (atTime 1 P ≫ Hm) (by
    rintro Δ _ ⟨x, rfl⟩
    exact hH₁ Δ x) ≫ f
  obtain ⟨l, hlA, -, hlv⟩ := exists_lift_homotopy_one (p := p) A hA g b₁ (Hm ≫ v) rfl
    (by rw [Category.assoc, hf]; rfl) (by rw [Category.assoc, hf]; rfl) (fun n b _ hb => by
      obtain ⟨I⟩ := hinv n b hb (hHA _ _ _ (A.map _ (hA _)))
      refine ⟨I.ofEq ?_⟩
      exact ((SSet.yonedaEquiv_comp _ g).trans (congrArg (fun z => g.app _ z)
        (yonedaEquiv_lift_id_const (⟨P.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌
          (Fin.last _)).op b, hA _⟩ : (A : SSet.{w}) _⦋0⦌)))).symm)
  exact ⟨l, hlv, fun Δ t z h => ConcreteCategory.congr_hom (NatTrans.congr_app hlA Δ)
    ((t, ⟨z, h⟩) : (Δ[1] ⊗ (A : SSet.{w})).obj Δ)⟩

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {σ : ComposableArrows O 1}

/-- The parts with the output at the second level. -/
abbrev crossParts (σ : ComposableArrows O 1) : Set (SubOperation π σ) :=
  {x | x.last = 1}

/-- Those of them from the first level. -/
abbrev sourceParts (σ : ComposableArrows O 1) : Set (SubOperation π σ) :=
  {x | x.first = 0 ∧ x.last = 1}

/-- The parts at level one. -/
abbrev levelOneParts (σ : ComposableArrows O 1) : Set (SubOperation π σ) :=
  {x | x.level = 1}

/-- The move of the parts with the output at the second level to level one. -/
def relevelMap (x : crossParts (π := π) σ) : SubOperation π σ :=
  ⟨x.1.first, 1, x.1.last, Fin.le_last _, x.2.ge, x.1.root⟩

/-- It is a move. -/
theorem isMove_relevelMap : IsMove (relevelMap (π := π) (σ := σ)) where
  unit x := ⟨⟨le_rfl, Fin.le_last x.1.level, le_rfl, positionMap_map_self le_rfl _⟩⟩
  monotone _ _ f := ⟨⟨f.first_le, le_rfl, f.last_le, f.map_root⟩⟩

/-- It fixes the parts at level one. -/
theorem relevelMap_eq {x : crossParts (π := π) σ} (hx : x.1.level = 1) : relevelMap x = x.1 := by
  obtain ⟨⟨f, l, la, hf, hl, r⟩, hla⟩ := x
  obtain rfl : l = 1 := hx
  rfl

variable {B E W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B)

/-- The points over a set of parts, times an interval. -/
abbrev prismOver (σ : ComposableArrows O 1) (K : Set (SubOperation π σ)) :
    (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).Subcomplex :=
  ((partsIn σ K).preimage (pullback.fst _ ω)).preimage (fst _ _)

/-- The data for the parts with the output at the second level. -/
abbrev relevelBase (σ : ComposableArrows O 1) :
    (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).Subcomplex :=
  ((prismEnds ω σ ⊔ lowPrism ω σ) ⊔ prismOver ω σ (sourceParts σ)) ⊔
    prismOver ω σ (levelOneParts σ)

variable (T : SSet.{w})

/-- The points over these parts, times the interval and parameters. -/
abbrev crossPoints (σ : ComposableArrows O 1) :
    (partPoints ω σ ⊗ ((Δ[1] : SSet.{w}) ⊗ T)).Subcomplex :=
  pointsOverParts (toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)) (crossParts σ)

/-- The inclusion in the prism with parameters. -/
abbrev toPrism (σ : ComposableArrows O 1) :
    partPoints ω σ ⊗ ((Δ[1] : SSet.{w}) ⊗ T) ⟶ (partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)

variable {T} (T' : T.Subcomplex)

/-- Where the sections are given. -/
abbrev crossData (σ : ComposableArrows O 1) : (crossPoints ω β T σ : SSet.{w}).Subcomplex :=
  (rim (relevelBase ω σ ⊓ prismOver ω σ (crossParts σ)) (prismOver ω σ (crossParts σ)) T').preimage
    ((crossPoints ω β T σ).ι ≫ toPrism ω T σ)

variable {ω β T'}

/-- A simplex over these parts with a simplex outside the given ones has its last part at level
one. -/
theorem level_last_eq_one {Δ : SimplexCategoryᵒᵖ} {x : (partPoints ω σ).obj Δ}
    (hx : ∀ i, partAt ω σ x i ∈ crossParts σ)
    (h : ¬ ∀ i, partAt ω σ x i ∈ sourceParts σ) :
    (partAt ω σ x (Fin.last _)).level = 1 := by
  refine (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left fun h₀ => h fun i => ⟨?_, hx i⟩
  have hh := ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app Δ x).map
    (homOfLE (Fin.le_last i))
  exact le_antisymm (hh.first_le.trans ((partAt ω σ x _).first_le.trans h₀.le)) (Fin.zero_le _)

/-- The move of the cross points keeps the given region and ends in it. -/
theorem relevel_mem_crossData
    {H : (crossPoints ω β T σ : SSet.{w}) ⊗ Δ[1] ⟶ partPoints ω σ ⊗ ((Δ[1] : SSet.{w}) ⊗ T)}
    (hH : IsMoveLift (toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)) isMove_relevelMap H)
    {Δ : SimplexCategoryᵒᵖ} (z : ((crossPoints ω β T σ : SSet.{w}) ⊗ Δ[1]).obj Δ)
    (hz : z.1 ∈ (crossData ω β T' σ).obj Δ ∨ ∀ i, stdSimplex.asOrderHom z.2 i = 1) :
    (toPrism ω T σ).app Δ (H.app Δ z) ∈
      (rim (relevelBase ω σ ⊓ prismOver ω σ (crossParts σ))
        (prismOver ω σ (crossParts σ)) T').obj Δ := by
  have hcross : H.app Δ z ∈ (crossPoints ω β T σ).obj Δ :=
    hH.mem_pointsOverParts z (fun y hy => hy) z.1.2
  refine mem_rim.2 ⟨hcross, ?_⟩
  rcases hz with hz | hz
  · have hq : ((toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)).app Δ (H.app Δ z)).2 =
        ((toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)).app Δ z.1.1).2 := hH.snd_app z
    have hsnd : (H.app Δ z).2 = z.1.1.2 :=
      congrArg (fun y : (B ⊗ ((Δ[1] : SSet.{w}) ⊗ T)).obj Δ => y.2) hq
    rcases (mem_rim.1 hz).2 with h | ⟨h, -⟩
    · exact Or.inl ((congrArg (fun u => u.2 ∈ T'.obj Δ) hsnd).mpr h)
    refine Or.inr ⟨?_, hcross⟩
    rcases h with (((((h | h) | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ((congrArg (fun u => u.1 ∈ (Λ[1, 0] : (Δ[1] : SSet.{w}).Subcomplex).obj Δ) hsnd).mpr h)))))
    · have h₁ : ∀ i, (partAt ω σ z.1.1.1 i).last ∈ ({0} : Finset (Fin 2)) := fun i =>
        h (mem_levels.2 ⟨i, Or.inr (Or.inr rfl)⟩)
      exact absurd ((Finset.mem_singleton.1 (h₁ 0)).symm.trans (z.1.2 0)) (by decide)
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        ((congrArg (fun u => u.1 ∈ (Λ[1, 1] : (Δ[1] : SSet.{w}).Subcomplex).obj Δ) hsnd).mpr h))))
    · refine Or.inl (Or.inr (hH.mem_pointsOverParts (L := sourceParts σ) z
        (fun y hy => ⟨hy.1, hy.2⟩) fun i => ⟨le_antisymm
          ((partAt ω σ z.1.1.1 i).first_le.trans (h i)) (Fin.zero_le _), z.1.2 i⟩))
    · exact Or.inl (Or.inr (hH.mem_pointsOverParts (L := sourceParts σ) z
        (fun y hy => ⟨hy.1, hy.2⟩) h))
    · exact Or.inr (hH.mem_pointsOverParts (L := levelOneParts σ) z (fun _ _ => rfl) h)
  · refine Or.inr ⟨Or.inr fun i => ?_, hcross⟩
    refine (congrArg (· ∈ levelOneParts σ) (hH.obj_app z i)).mpr ?_
    rw [hz i, moveObj_one]
    rfl

variable [Quasicategory B]

omit [Quasicategory B] in
/-- The marked edges over these parts lie where the sections are given. -/
theorem mem_relevelBase_of_mem_prismEdges {x : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})) _⦋1⦌}
    (hx : x ∈ (prismOver ω σ (crossParts σ)).obj _) (hM : x ∈ prismEdges ω σ) :
    x ∈ (relevelBase ω σ).obj _ := by
  have hL : (partAt ω σ x.1 0).level = (partAt ω σ x.1 1).level := by
    rcases hM with ⟨hL, -⟩ | ⟨y, hy, -⟩
    · exact hL
    · rw [hy]
      exact (congrArg SubOperation.level (partAt_map ω σ (SimplexCategory.σ 0).op y 0)).trans
        (congrArg SubOperation.level (partAt_map ω σ (SimplexCategory.σ 0).op y 1)).symm
  rcases Fin.exists_fin_two.1 ⟨(partAt ω σ x.1 0).level, rfl⟩ with h | h
  · refine Or.inl (Or.inr fun i => ⟨le_antisymm ?_ (Fin.zero_le _), hx i⟩)
    exact (partAt ω σ x.1 i).first_le.trans
      (le_of_eq (by fin_cases i; exacts [h, hL.symm.trans h]))
  · refine Or.inr fun i => ?_
    fin_cases i
    exacts [h, hL.symm.trans h]

omit [Quasicategory B] in
/-- So do the vertices. -/
theorem vertex_mem_crossData (u : (crossPoints ω β T σ : SSet.{w}) _⦋0⦌) :
    u ∈ (crossData ω β T' σ).obj (op ⦋0⦌) := by
  refine mem_rim.2 ⟨u.2, Or.inr ⟨?_, u.2⟩⟩
  rcases Fin.exists_fin_two.1 ⟨(partAt ω σ u.1.1 0).level, rfl⟩ with h | h
  · refine Or.inl (Or.inr fun i => ⟨le_antisymm ?_ (Fin.zero_le _), u.2 i⟩)
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact (partAt ω σ u.1.1 0).first_le.trans h.le
  · exact Or.inr fun i => (congrArg (fun j => (partAt ω σ u.1.1 j).level)
      (Subsingleton.elim (α := Fin 1) i 0)).trans h

variable (hW : leftFibrations (lift ω β)) {p : E ⟶ B ⊗ NFin.{w}}
  (hp : IsCoCartesianFibration p)

include hW hp

omit hW in
/-- The component of a marked section along the move at a part at level one is invertible. -/
theorem isInvertibleEdge_relevel
    {H : (crossPoints ω β T σ : SSet.{w}) ⊗ Δ[1] ⟶ partPoints ω σ ⊗ ((Δ[1] : SSet.{w}) ⊗ T)}
    (hH : IsMoveLift (toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)) isMove_relevelMap H)
    {R : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).Subcomplex} {f : (R : SSet.{w}) ⟶ E}
    (hf : IsMarkedSection p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ) f)
    (u : (crossPoints ω β T σ : SSet.{w}) _⦋0⦌) (hu : (partAt ω σ u.1.1 0).level = 1)
    (hz : (toPrism ω T σ).app _ (H.app _ ((crossPoints ω β T σ : SSet.{w}).σ 0 u,
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) ∈ R.obj _) :
    E.IsInvertibleEdge (f.app _ ⟨_, hz⟩) := by
  have := quasicategory_tensor_NFin B
  have := hp.1
  let P : SSet.{w} := (crossPoints ω β T σ : SSet.{w})
  let q₀ := toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)
  let z : (P ⊗ Δ[1]) _⦋1⦌ := (P.σ 0 u, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hlev : ∀ i, ((q₀.app _ z.1.1).1.obj i).level = 1 := fun i =>
    (congrArg SubOperation.level (partAt_map ω σ (SimplexCategory.σ 0).op u.1.1 i)).trans
      ((congrArg (fun j => (partAt ω σ u.1.1 j).level) (Subsingleton.elim (α := Fin 1) _ _)).trans
        hu)
  have hq : q₀.app _ (H.app _ z) = q₀.app _ z.1.1 := by
    refine Prod.ext (chain_ext fun i => (hH.obj_app z i).trans ?_) (hH.snd_app z)
    rw [moveObj]
    split_ifs
    · rfl
    · exact relevelMap_eq (hlev i)
  have hbase : (partPoints.base ω β σ).app _ (H.app _ z).1 =
      (B ⊗ NFin.{w}).σ 0 ((partPoints.base ω β σ).app _ u.1.1) :=
    (congrArg (fun y : (nerve (SubOperation π σ) ⊗ (B ⊗ ((Δ[1] : SSet.{w}) ⊗ T))) _⦋1⦌ =>
      ((y.2.1, (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _ y.1) :
        (B ⊗ NFin.{w}) _⦋1⦌)) hq).trans (σ_naturality_apply (partPoints.base ω β σ) 0 u.1.1)
  have hco : IsCoCartesianEdge p (f.app _ ⟨_, hz⟩) := by
    refine hf.edge ⟨_, hz⟩ (Or.inl ⟨?_, u.1.2.1, ?_⟩) ⟨u.1.2.2, ?_⟩
    · change ((q₀.app _ (H.app _ z)).1.obj 0).level = ((q₀.app _ (H.app _ z)).1.obj 1).level
      rw [hq]
      exact (hlev 0).trans (hlev 1).symm
    · exact congrArg (fun y => y.2.2.1) hq
    · exact congrArg (fun y => y.2.2.2) hq
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hp.1 (Edge.mk' _) hco ?_
  refine (congrArg (fun b => (B ⊗ NFin.{w}).IsInvertibleEdge b)
    ((hf.app_eq ⟨_, hz⟩).trans hbase)).mpr ?_
  exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- **Prism sections extend to the parts with the output at the second level** from those from the
first level and those at level one. -/
theorem extendsFixing_relevel (s : partPoints ω σ ⟶ E) :
    ExtendsFixing p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ)
      ((prismBase ω σ).ι ≫ fst _ _ ≫ s) (relevelBase ω σ)
      (relevelBase ω σ ⊔ prismOver ω σ (crossParts σ)) := by
  refine extendsFixing_sup_inf (fun Δ x hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))) ?_
  refine ⟨fun Δ x hx => ⟨Or.inl (Or.inl (Or.inl (Or.inl hx.1))), hx.2⟩, inf_le_right,
    fun T T' f hf _ => ?_⟩
  have := quasicategory_tensor_NFin B
  have := hp.1
  let q₀ := toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)
  let P : SSet.{w} := (crossPoints ω β T σ : SSet.{w})
  obtain ⟨H, hH⟩ := exists_lift_move q₀ (leftFibrations_toPartsBase ω β σ _ hW)
    (isMove_relevelMap (π := π) (σ := σ))
  let Hm : Δ[1] ⊗ P ⟶ (partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T :=
    lift (snd _ _) (fst _ _) ≫ H ≫ toPrism ω T σ
  let A : P.Subcomplex := crossData ω β T' σ
  obtain ⟨l, hlv, hlA⟩ := exists_carriedBack A vertex_mem_crossData Hm
    (fst _ _ ≫ fst _ _ ≫ partPoints.base ω β σ) hf.comp
    (fun Δ t z hz => relevel_mem_crossData hH (z, t) (Or.inl hz))
    (fun Δ z => relevel_mem_crossData hH _ (Or.inr fun _ => rfl))
    (fun n b hb hz => isInvertibleEdge_relevel hp hH hf
      (P.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b)
      ((congrArg SubOperation.level (partAt_map ω σ
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b.1.1 0)).trans
        (level_last_eq_one b.2 fun h => hb (mem_rim.2 ⟨b.2, Or.inr ⟨Or.inl (Or.inr h), b.2⟩⟩))) hz)
  let toP : (over T (prismOver ω σ (crossParts σ)) : SSet.{w}) ⟶ P :=
    Subcomplex.lift ((over T (prismOver ω σ (crossParts σ))).ι ≫
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _))) (by
        rintro Δ _ ⟨x, rfl⟩
        exact x.2)
  have hzero : ∀ (Δ : SimplexCategoryᵒᵖ) (z : P.obj Δ),
      H.app Δ (z, (SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ Δ[1]).app Δ z) = z.1 :=
    fun Δ z => hH.app_zero _ fun _ => rfl
  have hagree : ∀ (Δ : SimplexCategoryᵒᵖ) (x : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).obj Δ)
      (hx : x ∈ (rim (relevelBase ω σ ⊓ prismOver ω σ (crossParts σ))
        (prismOver ω σ (crossParts σ)) T').obj Δ),
      (toP ≫ atTime 0 P ≫ l).app Δ ⟨x, hx.1⟩ = f.app Δ ⟨x, hx⟩ := fun Δ x hx => by
    refine (hlA Δ _ (toP.app Δ ⟨x, hx.1⟩) hx).trans ?_
    exact congrArg (f.app Δ) (Subtype.ext (congrArg ((toPrism ω T σ).app Δ) (hzero Δ _)))
  refine ⟨toP ≫ atTime 0 P ≫ l, ⟨?_, fun e hM he => ?_⟩, hagree⟩
  · rw [Category.assoc, Category.assoc, hlv]
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun y => (fst _ _ ≫ fst _ _ ≫ partPoints.base ω β σ).app Δ
      ((toPrism ω T σ).app Δ y)) (hzero Δ (toP.app Δ x))
  · have hx : e.1 ∈ (rim (relevelBase ω σ ⊓ prismOver ω σ (crossParts σ))
        (prismOver ω σ (crossParts σ)) T').obj _ :=
      mem_rim.2 ⟨e.2, Or.inr ⟨mem_relevelBase_of_mem_prismEdges e.2 hM, e.2⟩⟩
    exact (congrArg (IsCoCartesianEdge p) (hagree _ _ hx)).mpr (hf.edge ⟨_, hx⟩ hM he)

end LanglandsTheory

end
