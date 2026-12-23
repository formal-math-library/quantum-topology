import Canon.Lemmas.LanglandsTheory.Family.BoxExtension

/-!
# Prism sections extend over the parts of one output

The completed squares of an output give a prism section on the points over its parts, which has
the given values at the ends, at level zero and at given parameters.

## Main results

* `LanglandsTheory.extendsFixing_box`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {σ : ComposableArrows O 1} {p : E ⟶ B ⊗ NFin.{w}}
  {c : Fin (π.obj (σ.obj 1)).card} {T L : SSet.{w}} {T' : T.Subcomplex}

variable (ω c T) in
/-- The points over the parts from the first level, as points of the operation, parameters, times
and levels. -/
def sourceCoords :
    (over T (prismOver ω σ (sourceOf c)) : SSet.{w}) ⟶
      partSpace ω (startPart c) ⊗ ((T ⊗ Δ[1]) ⊗ Δ[1]) :=
  let w : (over T (prismOver ω σ (sourceOf c)) : SSet.{w}) ⟶
      (((partsIn σ (sourceOf c)).preimage (pullback.fst _ ω) :
        (partPoints ω σ).Subcomplex) : SSet.{w}) :=
    Subcomplex.lift (Subfunctor.ι _ ≫ fst _ _ ≫ fst _ _)
      (by rintro d _ ⟨x, rfl⟩; exact x.2)
  lift (w ≫ toSource ω c ≫ fst _ _)
    (lift (Subfunctor.ι _ ≫ lift (snd _ _) (fst _ _ ≫ snd _ _)) (w ≫ toSource ω c ≫ snd _ _))

variable (ω c T) in
/-- The points over the parts at level one, as such points, parameters and times. -/
def outputCoords :
    (over T (prismOver ω σ (outputOf c)) : SSet.{w}) ⟶
      (outputPoints ω c : SSet.{w}) ⊗ (T ⊗ Δ[1]) :=
  lift (Subcomplex.lift (Subfunctor.ι _ ≫ fst _ _ ≫ fst _ _)
      (by rintro d _ ⟨x, rfl⟩; exact x.2))
    (Subfunctor.ι _ ≫ lift (snd _ _) (fst _ _ ≫ snd _ _))

/-- Source data give the values of a map they are restricted from. -/
theorem IsSourceData.value {R : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).Subcomplex}
    {f : (R : SSet.{w}) ⟶ E} {L' : SSet.{w}} {φ : L ⟶ L'}
    {Q : L' ⟶ sectionsOn p (partSpace.base ω β (startPart c))} {time level : L ⟶ Δ[1]}
    {param : L ⟶ T} (h : IsSourceData f (φ ≫ Q) time level param) {d : SimplexCategoryᵒᵖ}
    (v : (partSpace ω (startPart c)).obj d) (y : L.obj d) {Y : L'.obj d} (hY : φ.app d y = Y)
    {x : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).obj d} (hx : x ∈ R.obj d)
    (he : (sourceAt ω c time level param).app d (v, y) = x) :
    (partSpace ω (startPart c) ◁ Q ≫ familiesMap p _).app d (v, Y) = f.app d ⟨x, hx⟩ := by
  obtain ⟨_, e⟩ := h.family d (v, y)
  subst hY he
  exact (family_comp_app φ Q _).symm.trans e

/-- Output data give the values of a map they are restricted from. -/
theorem IsOutputData.value {R : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).Subcomplex}
    {f : (R : SSet.{w}) ⟶ E} {L' : SSet.{w}} {φ : L ⟶ L'}
    {b : L' ⟶ sectionsOn p (outputBase ω β c)} {time : L ⟶ Δ[1]}
    {param : L ⟶ T} (h : IsOutputData f (φ ≫ b) time param) {d : SimplexCategoryᵒᵖ}
    (v : (outputPoints ω c : SSet.{w}).obj d) (y : L.obj d) {Y : L'.obj d} (hY : φ.app d y = Y)
    {x : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).obj d} (hx : x ∈ R.obj d)
    (he : (outputAt ω c time param).app d (v, y) = x) :
    ((outputPoints ω c : SSet.{w}) ◁ b ≫ familiesMap p _).app d (v, Y) = f.app d ⟨x, hx⟩ := by
  obtain ⟨_, e⟩ := h.family d (v, y)
  subst hY he
  exact (family_comp_app φ b _).symm.trans e

/-- A simplex of the interval at an end. -/
theorem eq_const_of_mem_horn {X : SSet.{w}} {d : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{w}).obj d}
    {i : Fin 2} (h : t ∈ (Λ[1, i] : (Δ[1] : SSet.{w}).Subcomplex).obj d) (y : X.obj d) :
    t = (SSet.const (stdSimplex.obj₀Equiv.symm i) : X ⟶ Δ[1]).app d y :=
  SSet.stdSimplex.ext _ _ fun k => (mem_horn_one_iff t i).1 h k

/-- A point over parts with the output at the second level has a level that is not zero. -/
theorem notMem_part_zero {d : SimplexCategoryᵒᵖ} {z : (partPoints ω σ).obj d}
    (h : ∀ i, (partAt ω σ z i).last = 1) : z ∉ ((partLevels ω σ).part {0}).obj d := fun hz =>
  absurd (Finset.mem_singleton.1 (hz (mem_levels.2 ⟨0, Or.inr (Or.inr rfl)⟩)))
    (fun e => absurd ((h 0).symm.trans e) (by decide))

/-- A given point is at given parameters, at an end, or over parts of level zero. -/
theorem cases_of_mem_boxRim {d : SimplexCategoryᵒᵖ}
    {x : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).obj d}
    (hlast : ∀ i, (partAt ω σ x.1.1 i).last = 1) (hx : x ∈ (boxRim ω c T').obj d) :
    x.2 ∈ T'.obj d ∨ x.1.2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{w}).Subcomplex).obj d ∨
      x.1.2 ∈ (Λ[1, 1] : (Δ[1] : SSet.{w}).Subcomplex).obj d ∨
      ∀ i, (partAt ω σ x.1.1 i).level ≤ 0 := by
  rcases (mem_rim.1 hx).2 with h | ⟨((h | h) | h) | h, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h (notMem_part_zero hlast)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- A marked edge with a moving time is given. -/
theorem mem_boxRim_of_marked {x : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T) _⦋1⦌}
    (hx : x.1 ∈ (boxParts ω c).obj _) {y : (partPoints ω σ) _⦋0⦌}
    (h : x.1.1 = (partPoints ω σ).σ 0 y) (hy : (partAt ω σ y 0).level = 0) :
    x ∈ (boxRim ω c T').obj _ :=
  mem_rim.2 ⟨hx, Or.inr ⟨Or.inr fun i => ((congrArg SubOperation.level
    ((congrArg (partAt ω σ · i) h).trans (partAt_map ω σ (SimplexCategory.σ 0).op y i))).trans
      ((congrArg (fun j => (partAt ω σ y j).level) (Subsingleton.elim (α := Fin 1) _ _)).trans
        hy)).le, hx⟩⟩

variable {f : (boxRim ω c T' : SSet.{w}) ⟶ E}
  (hf : IsMarkedSection p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ) f)
  {Q : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ sectionsOn p (partSpace.base ω β (startPart c))}
  {b : T ⊗ Δ[1] ⟶ sectionsOn p (outputBase ω β c)}

include hf

/-- The section from completed squares on the parts from the first level. -/
theorem isMarkedSection_source
    (hQp : Q ≫ coCartesianSectionsProj p _ = snd _ _ ≫ partsPositions (partEdge (crossHom c)))
    (h₀ : IsSourceData f (ι₀ ≫ Q) (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (fst _ _))
    (ht₀ : IsSourceData f (ι₀ ▷ Δ[1] ≫ Q)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd _ _) (fst _ _))
    (ht₁ : IsSourceData f (ι₁ ▷ Δ[1] ≫ Q)
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (snd _ _) (fst _ _))
    (hT : IsSourceData f (T'.ι ▷ Δ[1] ▷ Δ[1] ≫ Q)
      (fst _ _ ≫ snd _ _) (snd _ _) (fst _ _ ≫ fst _ _ ≫ T'.ι)) :
    IsMarkedSection p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ)
        (sourceCoords ω c T ≫ partSpace ω (startPart c) ◁ Q ≫ familiesMap p _) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (x : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).obj d)
        (hx : x ∈ (over T (prismOver ω σ (sourceOf c))).obj d) (hr : x ∈ (boxRim ω c T').obj d),
        (sourceCoords ω c T ≫ partSpace ω (startPart c) ◁ Q ≫ familiesMap p _).app d ⟨x, hx⟩ =
          f.app d ⟨x, hr⟩ := by
  have hsec : ∀ (d : SimplexCategoryᵒᵖ) (z : (partPoints ω σ).obj d) (hz),
      (sourcePoints ω c).app d ((toSource ω c).app d ⟨z, hz⟩) = z := fun d z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (toSource_sourcePoints ω c) d) ⟨z, hz⟩
  have hval : ∀ (d : SimplexCategoryᵒᵖ) (x : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).obj d)
      (hx : x ∈ (over T (prismOver ω σ (sourceOf c))).obj d) (hr : x ∈ (boxRim ω c T').obj d),
      (sourceCoords ω c T ≫ partSpace ω (startPart c) ◁ Q ≫ familiesMap p _).app d ⟨x, hx⟩ =
        f.app d ⟨x, hr⟩ := by
    rintro d ⟨⟨z, t⟩, τ⟩ hx hr
    let v := ((toSource ω c).app d ⟨z, hx⟩).1
    let l := ((toSource ω c).app d ⟨z, hx⟩).2
    have hlast : ∀ i, (partAt ω σ z i).last = 1 := fun i => by
      rcases hx i with e | e <;> exact congrArg SubOperation.last e
    rcases cases_of_mem_boxRim hlast hr with h | h | h | h
    · exact hT.value v ((⟨τ, h⟩, t), l) rfl hr (Prod.ext (Prod.ext (hsec d z hx) rfl) rfl)
    · exact ht₀.value (Y := ((τ, t), l)) v (τ, l)
        (Prod.ext (Prod.ext rfl (eq_const_of_mem_horn h τ).symm) rfl) hr
        (Prod.ext (Prod.ext (hsec d z hx) (eq_const_of_mem_horn h τ).symm) rfl)
    · exact ht₁.value (Y := ((τ, t), l)) v (τ, l)
        (Prod.ext (Prod.ext rfl (eq_const_of_mem_horn h τ).symm) rfl) hr
        (Prod.ext (Prod.ext (hsec d z hx) (eq_const_of_mem_horn h τ).symm) rfl)
    · have hl : l ∈ (Λ[1, 0] : (Δ[1] : SSet.{w}).Subcomplex).obj d :=
        (mem_horn_one_iff _ 0).2 fun i => le_antisymm (h i) (Fin.zero_le _)
      exact h₀.value (Y := ((τ, t), l)) v (τ, t) (Prod.ext rfl (eq_const_of_mem_horn hl τ).symm) hr
        (Prod.ext (Prod.ext ((congrArg (fun l' => (sourcePoints ω c).app d (v, l'))
          (eq_const_of_mem_horn hl τ).symm).trans (hsec d z hx)) rfl) rfl)
  refine ⟨⟨?_, fun e hM he => ?_⟩, hval⟩
  · rw [Category.assoc, Category.assoc, familiesMap_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hQp, MonoidalCategory.whiskerLeft_comp_assoc,
      ← partsPoints_base (β := β) _ _ (crossHom_toOperation ω c) _ (Category.assoc _ _ _)]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg ((partPoints.base ω β σ).app d) (hsec d x.1.1.1 x.2)
  · rcases hM with ⟨hL, t, ht⟩ | ⟨y, hy, hy₀⟩
    · obtain ⟨τ, hτ⟩ := he
      have hl : ((toSource ω c).app _ ⟨e.1.1.1, e.2⟩).2 = (Δ[1] : SSet.{w}).σ 0
          (stdSimplex.obj₀Equiv.symm (partAt ω σ e.1.1.1 0).level) :=
        SSet.stdSimplex.ext _ _ fun i => by
          obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
          · rfl
          · exact hL.symm
      let Y : ((T ⊗ Δ[1]) ⊗ Δ[1] : SSet.{w}) _⦋0⦌ :=
        ((τ, t), stdSimplex.obj₀Equiv.symm (partAt ω σ e.1.1.1 0).level)
      have hY : ((sourceCoords ω c T).app _ e).2 = ((T ⊗ Δ[1]) ⊗ Δ[1] : SSet.{w}).σ 0 Y :=
        Prod.ext (Prod.ext hτ ht) hl
      have key : ∀ (v : (partSpace ω (startPart c)) _⦋1⦌), IsCoCartesianEdge p
          ((familiesMap p _).app _
            ((v, Q.app _ (((T ⊗ Δ[1]) ⊗ Δ[1] : SSet.{w}).σ 0 Y)))) := fun v => by
        rw [σ_naturality_apply Q 0 Y]
        exact isCoCartesianEdge_familiesMap v _
      exact (congrArg (fun y => IsCoCartesianEdge p ((familiesMap p _).app _
        ((((sourceCoords ω c T).app _ e).1, Q.app _ y)))) hY).mpr (key _)
    · have hr := mem_boxRim_of_marked (T' := T') (Or.inl e.2) hy hy₀
      exact (congrArg (IsCoCartesianEdge p) (hval _ _ e.2 hr)).mpr
        (hf.edge ⟨e.1, hr⟩ (Or.inr ⟨y, hy, hy₀⟩) he)

/-- The section from completed squares on the parts at level one. -/
theorem isMarkedSection_output
    (hbp : b ≫ coCartesianSectionsProj p _ = SSet.const (positionsVertex (raisedPart c)))
    (ht₀ : IsOutputData f (ι₀ ≫ b) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T))
    (ht₁ : IsOutputData f (ι₁ ≫ b) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T))
    (hT : IsOutputData f (T'.ι ▷ Δ[1] ≫ b) (snd _ _) (fst _ _ ≫ T'.ι)) :
    IsMarkedSection p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ)
        (outputCoords ω c T ≫ (outputPoints ω c : SSet.{w}) ◁ b ≫ familiesMap p _) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (x : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).obj d)
        (hx : x ∈ (over T (prismOver ω σ (outputOf c))).obj d) (hr : x ∈ (boxRim ω c T').obj d),
        (outputCoords ω c T ≫ (outputPoints ω c : SSet.{w}) ◁ b ≫ familiesMap p _).app d ⟨x, hx⟩ =
          f.app d ⟨x, hr⟩ := by
  have hval : ∀ (d : SimplexCategoryᵒᵖ) (x : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).obj d)
      (hx : x ∈ (over T (prismOver ω σ (outputOf c))).obj d) (hr : x ∈ (boxRim ω c T').obj d),
      (outputCoords ω c T ≫ (outputPoints ω c : SSet.{w}) ◁ b ≫ familiesMap p _).app d ⟨x, hx⟩ =
        f.app d ⟨x, hr⟩ := by
    rintro d ⟨⟨z, t⟩, τ⟩ hx hr
    have h1 : ∀ i, (partAt ω σ z i).level = 1 ∧ (partAt ω σ z i).last = 1 := fun i => by
      rcases hx i with e | e <;>
        exact ⟨congrArg SubOperation.level e, congrArg SubOperation.last e⟩
    rcases cases_of_mem_boxRim (fun i => (h1 i).2) hr with h | h | h | h
    · exact hT.value ⟨z, hx⟩ (⟨τ, h⟩, t) rfl hr rfl
    · exact ht₀.value (Y := (τ, t)) ⟨z, hx⟩ τ (Prod.ext rfl (eq_const_of_mem_horn h τ).symm) hr
        (Prod.ext (Prod.ext rfl (eq_const_of_mem_horn h τ).symm) rfl)
    · exact ht₁.value (Y := (τ, t)) ⟨z, hx⟩ τ (Prod.ext rfl (eq_const_of_mem_horn h τ).symm) hr
        (Prod.ext (Prod.ext rfl (eq_const_of_mem_horn h τ).symm) rfl)
    · exact absurd ((h1 0).1.symm.trans_le (h 0)) (by decide)
  refine ⟨⟨?_, fun e hM he => ?_⟩, hval⟩
  · rw [Category.assoc, Category.assoc, familiesMap_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hbp]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (outputPoints_base ω β c) d)
      ⟨x.1.1.1, x.2⟩).symm
  · rcases hM with ⟨-, t, ht⟩ | ⟨y, hy, hy₀⟩
    · obtain ⟨τ, hτ⟩ := he
      have hY : ((outputCoords ω c T).app _ e).2 = (T ⊗ Δ[1] : SSet.{w}).σ 0 (τ, t) :=
        Prod.ext hτ ht
      have key : ∀ (v : (outputPoints ω c : SSet.{w}) _⦋1⦌), IsCoCartesianEdge p
          ((familiesMap p _).app _ ((v, b.app _ ((T ⊗ Δ[1] : SSet.{w}).σ 0 (τ, t))))) := fun v =>
        (congrArg (fun y => IsCoCartesianEdge p ((familiesMap p _).app _ (v, y)))
          (σ_naturality_apply b 0 (τ, t))).mpr (isCoCartesianEdge_familiesMap v _)
      exact (congrArg (fun y => IsCoCartesianEdge p ((familiesMap p _).app _
        ((((outputCoords ω c T).app _ e).1, b.app _ y)))) hY).mpr (key _)
    · have hr := mem_boxRim_of_marked (T' := T') (Or.inr e.2) hy hy₀
      exact (congrArg (IsCoCartesianEdge p) (hval _ _ e.2 hr)).mpr
        (hf.edge ⟨e.1, hr⟩ (Or.inr ⟨y, hy, hy₀⟩) he)

omit hf

variable [Quasicategory B]

/-- **Prism sections extend over the parts of an output** whose crossing is initial. -/
theorem extendsFixing_box (hp : InnerFibration p) {s : partPoints ω σ ⟶ E}
    (hbox : IsBoxInitial β p s c) :
    ExtendsFixing p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ)
      (Subcomplex.homOfLE (inf_le_left : prismBase ω σ ⊓ boxParts ω c ≤ prismBase ω σ) ≫
        (prismBase ω σ).ι ≫ fst _ _ ≫ s)
      ((prismEnds ω σ ⊔ lowPrism ω σ) ⊓ boxParts ω c) (boxParts ω c) := by
  refine ⟨fun d x hx => ⟨Or.inl (Or.inl hx.1), hx.2⟩, inf_le_right, fun T T' f hf hfd => ?_⟩
  obtain ⟨b, Q, hQ₁, hbp, hQp, h₀, ht₀, ht₁, hT, hb₀, hb₁, hbT⟩ :=
    exists_boxMaps hp hbox hf hfd
  obtain ⟨hS, hSf⟩ := isMarkedSection_source hf hQp h₀ ht₀ ht₁ hT
  obtain ⟨hO, hOf⟩ := isMarkedSection_output hf hbp hb₀ hb₁ hbT
  obtain ⟨k, hk, hkS, hkO⟩ := hS.exists_glue hO fun d x hx hx' => by
    obtain ⟨hl, hv⟩ := eq_toOutput_of_mem ω c hx hx'
    let v := ((toSource ω c).app d ⟨x.1.1, hx⟩).1
    have key : ∀ g : T ⊗ Δ[1] ⟶ sectionsOn p (partSpace.base ω β (startPart c)),
        g = b ≫ sectionsPullback p (toOutput ω c) (toOutput_base ω β c) →
          (partSpace ω (startPart c) ◁ g ≫ familiesMap p _).app d (v, (x.2, x.1.2)) =
            ((outputPoints ω c : SSet.{w}) ◁ b ≫ familiesMap p _).app d
              ((toOutput ω c).app d v, (x.2, x.1.2)) := by
      rintro _ rfl
      exact family_sectionsPullback_app (toOutput ω c) (toOutput_base ω β c) b _
    have h := (family_comp_app ι₁ Q (v, (x.2, x.1.2))).symm.trans (key _ hQ₁)
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (fun y => (partSpace ω (startPart c) ◁ Q ≫ familiesMap p _).app d
        (v, ((x.2, x.1.2), y))) hl
    · exact congrArg (fun y => ((outputPoints ω c : SSet.{w}) ◁ b ≫ familiesMap p _).app d
        (y, (x.2, x.1.2))) (Subtype.ext hv : (toOutput ω c).app d v = ⟨x.1.1, hx'⟩)
  have hle : over T (boxParts ω c) ≤
      over T (prismOver ω σ (sourceOf c)) ⊔ over T (prismOver ω σ (outputOf c)) :=
    fun d x hx => hx
  refine ⟨_, hk.of_le hle, fun d x hx => ?_⟩
  rcases hx.1 with h | h
  · exact (hkS d x h).trans (hSf d x h hx)
  · exact (hkO d x h).trans (hOf d x h hx)

end LanglandsTheory

end
