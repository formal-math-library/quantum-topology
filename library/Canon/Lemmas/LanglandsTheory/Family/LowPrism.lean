import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.InitialEdge
import Canon.Lemmas.LanglandsSpectral.HK.Family.LowLevelExtension

/-!
# Prism sections on the parts of the first level

Over an edge of operators, sections on the points over the parts times an interval that are given
at the two times and on the parts with all levels zero extend to all parts of level zero, with the
interval going to coCartesian edges there.

## Main results

* `LanglandsTheory.extendsFixing_sup_inf`: extension over a union from the part of the data there.
* `LanglandsTheory.extendsFixing_lowPrism`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace LanglandsTheory

/-- A pair stays extendable after a union with a part, when the sections with the prescribed
values on that part extend over it from its common part with the smaller member. -/
theorem extendsFixing_sup_inf {X S C : SSet.{w}} {p : X ⟶ S} {v : C ⟶ S} {M : Set (C _⦋1⦌)}
    {P₀ P R : C.Subcomplex} {d : (P₀ : SSet.{w}) ⟶ X} (hP₀ : P₀ ≤ P)
    (h : ExtendsFixing p v M (Subcomplex.homOfLE (inf_le_left : P₀ ⊓ R ≤ P₀) ≫ d) (P ⊓ R) R) :
    ExtendsFixing p v M d P (P ⊔ R) := by
  refine ⟨hP₀, le_sup_left, fun T T' f hf hfd => ?_⟩
  have hR : rim (P ⊓ R) R T' ≤ rim P (P ⊔ R) T' := fun Δ x hx =>
    mem_rim.2 ⟨Or.inr hx.1, (mem_rim.1 hx).2.imp id fun h => h.1⟩
  obtain ⟨F, hF, hFf⟩ := h.extend T T' _ (hf.of_le hR) fun Δ x h₀ =>
    hfd Δ ⟨x.1, hR _ x.2⟩ h₀.1
  obtain ⟨k, hk, hkF, hkf⟩ := hF.exists_glue hf fun Δ x hx hx' => hFf Δ x
    (mem_rim.2 ⟨hx, (mem_rim.1 hx').2.imp id fun h => ⟨h, hx⟩⟩)
  have hle : over T (P ⊔ R) ≤ over T R ⊔ rim P (P ⊔ R) T' := by
    intro Δ x hx
    rcases hx with hP | hR
    · exact Or.inr (mem_rim.2 ⟨Or.inl hP, Or.inr hP⟩)
    · exact Or.inl hR
  exact ⟨_, hk.of_le hle, fun Δ x hx => hkf Δ x hx⟩

/-- The faces of the values on a simplicial subset are the values at the faces. -/
theorem δ_app_subcomplex {Z X : SSet.{w}} {R : Z.Subcomplex} (f : (R : SSet.{w}) ⟶ X) {n : ℕ}
    {z : Z _⦋n + 1⦌} (hz : z ∈ R.obj _) (i : Fin (n + 2)) :
    X.δ i (f.app _ ⟨z, hz⟩) = f.app _ ⟨Z.δ i z, R.map _ hz⟩ :=
  (δ_naturality_apply f i (⟨z, hz⟩ : (R : SSet.{w}) _⦋n + 1⦌)).symm

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {σ : ComposableArrows O 1} {p : E ⟶ B ⊗ NFin.{w}}

/-- The points over the parts of level zero, times an interval. -/
abbrev lowPrism (σ : ComposableArrows O 1) : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).Subcomplex :=
  ((partsIn σ (lowParts 0)).preimage (pullback.fst _ ω)).preimage (fst _ _)

/-- The smaller member: the prescribed part and the end of the interval. -/
abbrev prismEnds (σ : ComposableArrows O 1) : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).Subcomplex :=
  prismBase ω σ ⊔ Λ[1, 1].preimage (snd _ _)

variable {ω β}

/-- An edge whose time is constant is at an end or marked; otherwise its time is the interval. -/
theorem edge_time_cases (t : (Δ[1] : SSet.{w}) _⦋1⦌) :
    (∃ i, t = (Δ[1] : SSet.{w}).σ 0 i) ∨
      (stdSimplex.asOrderHom t 0 = 0 ∧ stdSimplex.asOrderHom t 1 = 1) := by
  have h := (stdSimplex.asOrderHom t).monotone (Fin.zero_le (1 : Fin 2))
  rcases eq_or_lt_of_le h with e | e
  · refine Or.inl ⟨stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom t 0),
      SSet.stdSimplex.ext _ _ fun i => ?_⟩
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · rfl
    · exact e.symm
  · exact Or.inr ((by decide : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1) _ _ e)

variable {T : SSet.{w}} {T' : T.Subcomplex}

variable (ω β) in
/-- The points over the parts of level zero, times the interval and parameters. -/
abbrev lowPrismPoints (σ : ComposableArrows O 1) (T : SSet.{w}) :
    (partPoints ω σ ⊗ ((Δ[1] : SSet.{w}) ⊗ T)).Subcomplex :=
  pointsOverParts (toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)) (lowParts 0)

variable (ω β) in
/-- They lie over the parts, the base and the parameters. -/
abbrev lowBase (σ : ComposableArrows O 1) (T : SSet.{w}) :
    (lowPrismPoints ω β σ T : SSet.{w}) ⟶
      nerve (SubOperation π σ) ⊗ (B ⊗ ((Δ[1] : SSet.{w}) ⊗ T)) :=
  (lowPrismPoints ω β σ T).ι ≫ toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)

variable (ω β) in
/-- Where the values are given: the parts with all levels zero, the two times and the given
parameters. -/
abbrev lowData (σ : ComposableArrows O 1) (T' : T.Subcomplex) :
    (lowPrismPoints ω β σ T : SSet.{w}).Subcomplex :=
  splitRegion (lowBase ω β σ T) (LowerSet.Iic {0}) ∅
    (((Λ[1, 0] ⊔ Λ[1, 1] : (Δ[1] : SSet.{w}).Subcomplex).preimage (fst _ _) ⊔
      T'.preimage (snd _ _)).preimage (snd B _))

variable (ω β) in
/-- A point with given values has all levels zero, or an end as time, or given parameters. -/
theorem cases_of_mem_lowData {Δ : SimplexCategoryᵒᵖ}
    {x : (lowPrismPoints ω β σ T : SSet.{w}).obj Δ} (hx : x ∈ (lowData ω β σ T').obj Δ) :
    x.1.1 ∈ (((partLevels ω σ).part {0})).obj Δ ∨
      x.1.2.1 ∈ (Λ[1, 0] ⊔ Λ[1, 1] : (Δ[1] : SSet.{w}).Subcomplex).obj Δ ∨
      x.1.2.2 ∈ T'.obj Δ := by
  rcases hx with (h | h) | h
  · exact Or.inl h
  · exact (h 0).elim
  · exact Or.inr h

variable (ω β) in
/-- The smaller member over the parameters. -/
abbrev lowRim (σ : ComposableArrows O 1) (T' : T.Subcomplex) :=
  rim (prismEnds ω σ) (prismEnds ω σ ⊔ lowPrism ω σ) T'

variable (ω β) in
/-- The given values as values on the smaller member. -/
def toLowRim (σ : ComposableArrows O 1) (T' : T.Subcomplex) :
    (lowData ω β σ T' : SSet.{w}) ⟶ (lowRim ω σ T' : SSet.{w}) :=
  Subcomplex.lift ((lowData ω β σ T').ι ≫ (lowPrismPoints ω β σ T).ι ≫
      lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)) (by
    rintro Δ _ ⟨x, rfl⟩
    refine mem_rim.2 ⟨Or.inr x.1.2, ?_⟩
    rcases cases_of_mem_lowData ω β x.2 with h | (h | h) | h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr h)
    · exact Or.inl h)

/-- Along the interval at given parameters, a marked section is coCartesian between parts of level
zero: it is so along the triangle whose first edge stays at a part. -/
theorem isCoCartesianEdge_interval [Quasicategory B] (hp : IsCoCartesianFibration p)
    {f : (lowRim ω σ T' : SSet.{w}) ⟶ E}
    (hf : IsMarkedSection p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ) f)
    (x : (partPoints ω σ) _⦋1⦌) (hlow : ∀ i, (partAt ω σ x i).level ≤ 0)
    (hL : x ∈ levelEdges ω σ) (t : (Δ[1] : SSet.{w}) _⦋1⦌) (τ : T _⦋0⦌)
    (h : T.σ 0 τ ∈ T'.obj _) (hz : ((x, t), T.σ 0 τ) ∈ (lowRim ω σ T').obj _) :
    IsCoCartesianEdge p (f.app _ ⟨((x, t), T.σ 0 τ), hz⟩) := by
  have := quasicategory_tensor_NFin B
  let z : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T) _⦋2⦌ :=
    (((partPoints ω σ).σ 0 x, (Δ[1] : SSet.{w}).σ 1 t), T.σ 1 (T.σ 0 τ))
  have hz₂ : z ∈ (lowRim ω σ T').obj _ := mem_rim.2 ⟨Or.inr
    (((partsIn σ (lowParts 0)).preimage (pullback.fst _ ω)).map _ hlow), Or.inl (T'.map _ h)⟩
  have hδ := δ_app_subcomplex f hz₂
  refine cast (congrArg (IsCoCartesianEdge p) ((hδ 1).trans ?_))
    (IsCoCartesianEdge.long_of_triangle hp.1 (f.app _ ⟨z, hz₂⟩) ?_ ?_)
  · refine congrArg (f.app _) (Subtype.ext (Prod.ext (Prod.ext ?_ ?_) ?_))
    · exact δ_comp_σ_succ_apply (0 : Fin 2) x
    · exact δ_comp_σ_self_apply (1 : Fin 2) t
    · exact δ_comp_σ_self_apply (1 : Fin 2) _
  · refine (congrArg (IsCoCartesianEdge p) (hδ 2)).mpr (hf.edge _ (Or.inr
      ⟨(partPoints ω σ).δ 1 x, ?_, le_antisymm ?_ (Fin.zero_le _)⟩) ⟨τ, ?_⟩)
    · exact δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) x
    · exact (congrArg SubOperation.level
        (partAt_map ω σ (SimplexCategory.δ 1).op x 0)).le.trans (hlow _)
    · exact δ_comp_σ_succ_apply (1 : Fin 2) _
  · refine (congrArg (IsCoCartesianEdge p) (hδ 0)).mpr (hf.edge _ (Or.inl
      ⟨?_, (Δ[1] : SSet.{w}).δ 0 t, ?_⟩) ⟨τ, ?_⟩)
    · exact (congrArg (· ∈ levelEdges ω σ) (δ_comp_σ_self_apply (0 : Fin 2) x)).mpr hL
    · exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl t
    · exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
        (congrArg (T.σ 0) (δ_comp_σ_self_apply (0 : Fin 1) τ))

/-- Where the values are prescribed, they are coCartesian between parts of one level. -/
theorem isCoCartesianEdge_of_isFixedOn {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s)
    {R : ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) ⊗ T).Subcomplex} {f : (R : SSet.{w}) ⟶ E}
    (hfd : IsFixedOn ((prismBase ω σ).ι ≫ fst _ _ ≫ s) f) (z : (R : SSet.{w}) _⦋1⦌)
    (h₀ : z.1.1 ∈ (prismBase ω σ).obj _) (hL : z.1.1.1 ∈ levelEdges ω σ) :
    IsCoCartesianEdge p (f.app _ z) :=
  (congrArg (IsCoCartesianEdge p) (hfd _ z h₀)).mpr (hs.2 _ hL)

/-- The given values are coCartesian between parts of level zero at fixed parameters. -/
theorem isPartsSection_lowData [Quasicategory B] (hp : IsCoCartesianFibration p)
    {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    {f : (lowRim ω σ T' : SSet.{w}) ⟶ E}
    (hf : IsMarkedSection p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ) f)
    (hfd : IsFixedOn ((prismBase ω σ).ι ≫ fst _ _ ≫ s) f) :
    IsPartsSection (lowBase ω β σ T) (fst B _) p {e | ∃ t, e.2.2 = T.σ 0 t}
      (toLowRim ω β σ T' ≫ f) := by
  refine ⟨NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
    (hf.app_eq ((toLowRim ω β σ T').app Δ x)).trans rfl), ?_⟩
  intro e he
  have hlev : e.1.1.1 ∈ levelEdges ω σ := he.1
  obtain ⟨τ, hτ⟩ : ∃ τ, e.1.1.2.2 = T.σ 0 τ := he.2
  rcases edge_time_cases e.1.1.2.1 with ⟨i, hi⟩ | ⟨ht₀, ht₁⟩
  · exact hf.edge _ (Or.inl ⟨hlev, i, hi⟩) ⟨τ, hτ⟩
  rcases cases_of_mem_lowData ω β e.2 with h | (h | h) | h
  · exact isCoCartesianEdge_of_isFixedOn hs hfd ((toLowRim ω β σ T').app _ e) (Or.inr h) hlev
  · exact absurd (((mem_horn_one_iff _ 0).1 h 1).symm.trans ht₁) (by decide)
  · exact absurd (((mem_horn_one_iff _ 1).1 h 0).symm.trans ht₀) (by decide)
  · have he : ((toLowRim ω β σ T').app _ e).1 = ((e.1.1.1, e.1.1.2.1), T.σ 0 τ) :=
      Prod.ext rfl hτ
    have hz := he ▸ ((toLowRim ω β σ T').app _ e).2
    exact (congrArg (fun w => IsCoCartesianEdge p (f.app _ w)) (Subtype.ext he)).mpr
      (isCoCartesianEdge_interval hp hf e.1.1.1 e.1.2 hlev e.1.1.2.1 τ (hτ ▸ h) hz)

variable [Quasicategory B] (hW : leftFibrations (lift ω β)) (hp : IsCoCartesianFibration p)
  (hpart : HasPartitionExtensions p)

include hW hp hpart

/-- **Prism sections extend to the parts of the first level.** -/
theorem extendsFixing_lowPrism {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s) :
    ExtendsFixing p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ)
      ((prismBase ω σ).ι ≫ fst _ _ ≫ s) (prismEnds ω σ) (prismEnds ω σ ⊔ lowPrism ω σ) := by
  refine ⟨le_sup_left, le_sup_left, fun T T' f hf hfd => ?_⟩
  have h𝒮 : IsSplitBelow (0 : Fin 2) (LowerSet.Iic ({0} : Finset (Fin 2))) :=
    ⟨(by decide : Finset.Iic (0 : Fin 2) ⊆ {0}),
      fun S hS => Finset.insert_subset (Finset.mem_singleton_self 0) hS⟩
  let q₀ := toPartsBase ω β σ ((Δ[1] : SSet.{w}) ⊗ T)
  let q := lowBase ω β σ T
  let A := lowPrismPoints ω β σ T
  let incl : ∀ b : Fin (π.obj (σ.obj 0)).card,
      (pointsOverParts q (throughPosition b) : SSet.{w}) ⟶
        (pointsOverParts q₀ (throughPosition b) : SSet.{w}) := fun b =>
    Subcomplex.lift ((pointsOverParts q (throughPosition b)).ι ≫ A.ι) (by
      rintro Δ _ ⟨x, rfl⟩
      exact x.2)
  choose H₀ hH₀ using fun b : Fin (π.obj (σ.obj 0)).card => exists_lift_move q₀
    (leftFibrations_toPartsBase ω β σ _ hW) (isMove_throughMap (b := b))
  let H : ∀ b, (pointsOverParts q (throughPosition b) : SSet.{w}) ⊗ Δ[1] ⟶ (A : SSet.{w}) :=
    fun b => Subcomplex.lift (incl b ▷ Δ[1] ≫ H₀ b) (by
      rintro Δ _ ⟨x, rfl⟩
      exact (hH₀ b).mem_pointsOverParts ((incl b ▷ Δ[1]).app Δ x)
        (fun y _ => (throughMap_level y).le.trans y.2.1) fun i => (x.1.2 i).1)
  have hH : ∀ b, IsMoveLift q isMove_throughMap (H b) := fun b =>
    ⟨NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hH₀ b).start Δ) ((incl b).app Δ x))),
    NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
      (hH₀ b).over_app ((incl b ▷ Δ[1]).app Δ x))⟩
  obtain ⟨F₁, hF₁, hF₁f⟩ :=
    (isPartsSection_lowData hp hs hf hfd).exists_lowExtension H hH hp hpart h𝒮
      (fun _ _ _ h => h.elim)
    (fun t => (⟨t.2.2, rfl⟩ :
      ∃ τ, ((B ⊗ ((Δ[1] : SSet.{w}) ⊗ T)).σ 0 t).2.2 = T.σ 0 τ))
  let toA : (over T (lowPrism ω σ) : SSet.{w}) ⟶ (pointsOverParts q (lowParts 0) : SSet.{w}) :=
    Subcomplex.lift (Subcomplex.lift ((over T (lowPrism ω σ)).ι ≫
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _))) (B := A) (by
      rintro Δ _ ⟨x, rfl⟩
      exact x.2)) (by
      rintro Δ _ ⟨x, rfl⟩
      exact x.2)
  have hF : IsMarkedSection p (fst _ _ ≫ partPoints.base ω β σ) (prismEdges ω σ) (toA ≫ F₁) := by
    refine ⟨NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hF₁.comp Δ) (toA.app Δ x)), ?_⟩
    rintro e hM ⟨τ, hτ⟩
    refine hF₁.edge (toA.app _ e) ⟨?_, τ, hτ⟩
    rcases hM with ⟨hL, -⟩ | ⟨y, hy, -⟩
    · exact hL
    · exact (congrArg (· ∈ levelEdges ω σ) hy).mpr
        ((congrArg SubOperation.level (partAt_map ω σ (SimplexCategory.σ 0).op y 0)).trans
          (congrArg SubOperation.level (partAt_map ω σ (SimplexCategory.σ 0).op y 1)).symm)
  obtain ⟨k, hk, hkF, hkf⟩ := hF.exists_glue hf fun Δ x hx hx' => by
    refine (hF₁f Δ ⟨(x.1.1, (x.1.2, x.2)), hx⟩ hx ?_).trans rfl
    rcases (mem_rim.1 hx').2 with h | ((h | h) | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inr h))
  have hle : over T (prismEnds ω σ ⊔ lowPrism ω σ) ≤
      over T (lowPrism ω σ) ⊔ rim (prismEnds ω σ) (prismEnds ω σ ⊔ lowPrism ω σ) T' := by
    rintro Δ x (h | h)
    · exact Or.inr (mem_rim.2 ⟨Or.inl h, Or.inr h⟩)
    · exact Or.inl h
  exact ⟨_, hk.of_le hle, fun Δ x hx => hkf Δ x hx⟩

end LanglandsTheory

end
