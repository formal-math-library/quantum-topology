import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.InfinityCat.BiCocontinuousFunctors
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CocontinuousYoneda
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.InfinityCat.Stable.SuspensionSource
import Canon.Lemmas.InfinityCat.TensorPointed

/-!
# Suspension of a tensor product with a category on which suspension is an equivalence

A family of suspension squares with identical upper left corner has a lower right corner, the
suspension, that preserves small colimits, as colimits commute with colimits.  If `P : C × S ⟶ T`
is universal among maps preserving small colimits in each variable, it carries suspension squares
of `S` to those of `T`; so when suspension of `S` is an equivalence so is that of `T`, the inverse
being the map that `Ω` in the second variable induces.

With pointedness this gives that presentable stable infinity-categories are closed under tensor
products, replacing the formula of Lurie, *Higher algebra*, Example 4.8.1.23.

## Main results

* `InfinityCat.preservesSmallColimits_suspensionCorner`
* `InfinityCat.exists_suspensionDiagrams_of_tensor`: suspension squares transported along `P`.
* `InfinityCat.isEquivalence_suspensionCorner_of_tensor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C S T : SSet.{u}}

/-- The value of a corner of the span of a square. -/
theorem ι₀_spanCollapse_app_mem (l : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    (ι₀ ≫ spanCollapse).app _ l = unitSquareVertex 0 0 ∨
      (ι₀ ≫ spanCollapse).app _ l = unitSquareVertex 1 0 ∨
      (ι₀ ≫ spanCollapse).app _ l = unitSquareVertex 0 1 := by
  have key : ∀ (f : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) (g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1]),
      f ▷ Δ[1] ≫ spanCollapse = g → ∀ a : (Δ[1] : SSet.{u}) _⦋0⦌, (ι₀ ≫ spanCollapse).app _ (f.app _ a) =
        (ι₀ ≫ g).app _ a := fun f g h a => by
    rw [← h, ι₀_comp_assoc]
    rfl
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, l.1 = stdSimplex.obj₀Equiv.symm v :=
    ⟨stdSimplex.obj₀Equiv l.1, (Equiv.symm_apply_apply _ _).symm⟩
  fin_cases v
  · left
    have hl : l = horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 0) :=
      Subtype.ext (hv.trans (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    rw [hl, key _ _ ι₀₁_spanCollapse]
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  · right; left
    have hl : l = horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1) :=
      Subtype.ext (hv.trans (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    rw [hl, key _ _ ι₀₁_spanCollapse]
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  · right; right
    have hl : l = horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1) :=
      Subtype.ext (hv.trans (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    rw [hl, key _ _ ι₀₂_spanCollapse]
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)

/-- A family of squares read at a parameter is the square there. -/
theorem lift_const_comp_uncurry_eq (Z : T ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj S)
    (t : T _⦋0⦌) : lift (𝟙 _) (SSet.const t) ≫ MonoidalClosed.uncurry Z =
      homOfVertex (Z.app _ t) :=
  (homOfVertex_app_eq Z t).symm

/-- A vertex of the suspension diagrams is a pushout square with zero objects at the two
intermediate corners. -/
theorem suspensionDiagram_spec (x : (suspensionDiagrams T : SSet.{u}) _⦋0⦌) :
    IsCoexactTriangle T x.1 ∧ IsZeroVertex T (squareCorner T x.1 1 0) :=
  (vertex_mem_fullSubcomplex_iff (X := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj T)
    (P := {F | IsCoexactTriangle T F ∧ IsZeroVertex T (squareCorner T F 1 0)}) _).1 x.2

variable [Quasicategory T]

/-- **The suspension of a family of suspension squares with identical source corner preserves
small colimits.** -/
theorem preservesSmallColimits_suspensionCorner
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    (s : T ⟶ (suspensionDiagrams T : SSet.{u}))
    (hs : AreNaturallyEquivalent (𝟙 T)
      (s ≫ (suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 0 0))) :
    SSet.PreservesSmallColimits.{w}
      (s ≫ (suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1)) := by
  let Z := MonoidalClosed.uncurry (s ≫ (suspensionDiagrams T).ι)
  have hev : ∀ q, s ≫ (suspensionDiagrams T).ι ≫ evalAt T q =
      lift (SSet.const q) (𝟙 T) ≫ Z := fun q => by rw [← Category.assoc, comp_evalAt]
  let H : ((Λ[2, 0] : SSet.{u}) ⊗ T) ⊗ Δ[1] ⟶ T :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ spanCollapse) (fst _ _ ≫ snd _ _) ≫ Z
  have hι₁ : (ι₁ : (Λ[2, 0] : SSet.{u}) ⟶ _) ≫ spanCollapse =
      SSet.const (unitSquareVertex 1 1) := by
    have h := ι₁_spanCollapse_comp (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]))
    rw [Category.comp_id] at h
    exact h
  have H₁ : ι₁ ≫ H = snd _ _ ≫ lift (SSet.const (unitSquareVertex 1 1)) (𝟙 T) ≫ Z := by
    have e : ι₁ ≫ lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ spanCollapse) (fst _ _ ≫ snd _ _) =
        lift (fst (Λ[2, 0] : SSet.{u}) T ≫ ι₁ ≫ spanCollapse) (snd _ _) := by
      ext d x <;> rfl
    rw [show H = _ ≫ Z from rfl, ← Category.assoc, e, hι₁, comp_const, ← Category.assoc (snd _ _),
      comp_lift, comp_const, Category.comp_id]
  obtain ⟨z, hz⟩ : ∃ z, IsHomInitial T z := by
    let O : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
    have : ∀ n, IsEmpty (O.obj n) := fun n => ⟨fun x => x.2⟩
    obtain ⟨z, hz⟩ := hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty.1
      (hT O fun n => inferInstance)
    exact ⟨z, hz.isHomInitial⟩
  have hzero : ∀ q, q = unitSquareVertex 1 0 ∨ q = unitSquareVertex 0 1 →
      SSet.PreservesSmallColimits.{w} (lift (SSet.const q) (𝟙 T) ≫ Z) := fun q hq => by
    refine preservesSmallColimits_of_forall_isHomInitial hT hz fun t => ?_
    have e : ∀ i j, q = unitSquareVertex i j → (lift (SSet.const q) (𝟙 T) ≫ Z).app _ t =
        squareCorner T ((s.app _ t).1) i j := fun i j h => by
      subst h
      rw [squareCorner, ← hev, ← Category.assoc]
      exact (homOfVertex_app_app (s ≫ (suspensionDiagrams T).ι) t _).symm
    obtain ⟨h₀₁, h₁₀⟩ := suspensionDiagram_spec (s.app _ t)
    rcases hq with hq | hq
    · rw [e _ _ hq]
      exact h₁₀.1
    · rw [e _ _ hq]
      exact h₀₁.1.1
  have hrows : ∀ l, SSet.PreservesSmallColimits.{w} (lift (SSet.const l) (𝟙 T) ≫ ι₀ ≫ H) :=
    fun l => by
    have e : lift (SSet.const l) (𝟙 T) ≫ ι₀ ≫ H =
        lift (SSet.const ((ι₀ ≫ spanCollapse).app _ l)) (𝟙 T) ≫ Z := by
      have e' : lift (SSet.const l) (𝟙 T) ≫ ι₀ ≫
          lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ spanCollapse) (fst _ _ ≫ snd _ _) =
            lift (SSet.const ((ι₀ ≫ spanCollapse).app _ l)) (𝟙 T) := by
        rw [← const_comp]
        ext d x <;> rfl
      rw [show H = _ ≫ Z from rfl, ← e', Category.assoc, Category.assoc]
    rw [e]
    rcases ι₀_spanCollapse_app_mem l with h | h
    · rw [h, ← hev]
      exact preservesSmallColimits_of_areNaturallyEquivalent hT
        (PresentableObj.preservesSmallColimits_id T) hs
    · exact hzero _ h
  rw [hev, preservesSmallColimits_iff]
  intro K hK c d₀ hc
  refine isColimitCocone_comp_of_colimitFamily H₁ (fun d => ?_) hc.1
    (fun l => (preservesSmallColimits_iff _).1 (hrows l) K hK c d₀ hc) (hT K hK _)
  have e : lift (𝟙 (Λ[2, 0] : SSet.{u})) (SSet.const d) ▷ Δ[1] ≫ H =
      spanCollapse ≫ homOfVertex (s.app _ d).1 := by
    rw [show H = _ ≫ Z from rfl]
    refine Eq.trans ?_ (congrArg (spanCollapse ≫ ·)
      (lift_const_comp_uncurry_eq (s ≫ (suspensionDiagrams T).ι) d))
    ext n x
    rfl
  have e' : (lift (SSet.const (unitSquareVertex 1 1)) (𝟙 T) ≫ Z).app _ d =
      (homOfVertex (s.app _ d).1).app _ (unitSquareVertex 1 1) := by
    rw [← hev, ← Category.assoc]
    exact (homOfVertex_app_app (s ≫ (suspensionDiagrams T).ι) d _).symm
  rw [e, e']
  exact (isPushoutSquare_iff_isColimitCocone _).1 (suspensionDiagram_spec (s.app _ d)).1.2


omit [Quasicategory T] in
/-- Naturally equivalent maps stay naturally equivalent after a product with an object on the
left. -/
theorem whiskerLeft_areNaturallyEquivalent {f g : S ⟶ T} (h : AreNaturallyEquivalent f g)
    (C : SSet.{u}) : AreNaturallyEquivalent (C ◁ f) (C ◁ g) := by
  have e : ∀ φ : S ⟶ T, C ◁ φ = lift (snd C S) (fst C S) ≫ φ ▷ C ≫ lift (snd T C) (fst T C) :=
    fun φ => by ext : 1 <;> simp
  rw [e f, e g]
  exact ((h.whiskerRight C).comp_right _).comp_left _

/-- **Suspension squares of `S` go to suspension squares of `T`** along a tensor product
`P : C × S ⟶ T`, corner by corner. -/
theorem exists_suspensionDiagrams_of_tensor [Quasicategory S] {P : C ⊗ S ⟶ T}
    (hP : PreservesColimitsInEachVariable.{w} P) (hS : ∃ z, IsZeroVertex S z)
    {R : (cocontinuousFunctors.{w} T T : SSet.{u}) ⟶ biCocontinuousFunctors.{w} C S T}
    (hR : R ≫ (biCocontinuousFunctors.{w} C S T).ι =
      (cocontinuousFunctors.{w} T T).ι ≫ (MonoidalClosed.pre P).app T)
    (he : IsEquivalence R) :
    ∃ Z : C ⊗ (suspensionDiagrams S : SSet.{u}) ⟶ (suspensionDiagrams T : SSet.{u}),
      ∀ q, Z ≫ (suspensionDiagrams T).ι ≫ evalAt T q =
        (C ◁ ((suspensionDiagrams S).ι ≫ evalAt S q)) ≫ P := by
  obtain ⟨z₀, hz₀⟩ := hS
  let X : SSet.{u} := (suspensionDiagrams S : SSet.{u})
  let A : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (C ⊗ X) ⟶ T :=
    lift (snd _ _ ≫ fst _ _)
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ MonoidalClosed.uncurry (suspensionDiagrams S).ι) ≫ P
  have hsq : ∀ k : (C ⊗ X) _⦋0⦌, homOfVertex ((MonoidalClosed.curry A).app _ k) =
      homOfVertex k.2.1 ≫ lift (SSet.const k.1) (𝟙 S) ≫ P := fun k => by
    have e : homOfVertex k.2.1 =
        lift (𝟙 _) (SSet.const k.2) ≫ MonoidalClosed.uncurry (suspensionDiagrams S).ι :=
      homOfVertex_app_eq (suspensionDiagrams S).ι k.2
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry, e]
    simp only [A, ← Category.assoc]
    congr 1
  have hzero : ∀ (k : (C ⊗ X) _⦋0⦌) (i j : Fin 2), IsZeroVertex S (squareCorner S k.2.1 i j) →
      IsZeroVertex T (squareCorner T ((MonoidalClosed.curry A).app _ k) i j) := fun k i j h => by
    rw [squareCorner, hsq, NatTrans.comp_app_apply]
    have hi := isHomInitial_app_of_preservesSmallColimits (hP.2 k.1) h.1
    exact ⟨hi, isHomTerminal_of_biCocontinuousRestriction hP hR he hz₀ hi⟩
  have hrange : Subcomplex.range (MonoidalClosed.curry A) ≤ suspensionDiagrams T :=
    range_le_fullSubcomplex (P := {F | IsCoexactTriangle T F ∧
        IsZeroVertex T (squareCorner T F 1 0)}) (MonoidalClosed.curry A) fun k => by
      obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := suspensionDiagram_spec k.2
      refine ⟨⟨hzero k 0 1 h₀₁, ?_⟩, hzero k 1 0 h₁₀⟩
      rw [hsq, isPushoutSquare_iff_isColimitCocone, NatTrans.comp_app_apply]
      have h := (preservesSmallColimits_iff _).1 (hP.2 k.1) (Λ[2, 0] : SSet.{u})
        (fun n => inferInstance) _ _ ((isPushoutSquare_iff_isColimitCocone _).1 hpo)
      simp only [Category.assoc] at h ⊢
      exact h
  refine ⟨Subcomplex.lift _ hrange, fun q => ?_⟩
  rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry, comp_evalAt]
  simp only [A, ← Category.assoc]
  congr 1

/-- **Suspension is an equivalence on a tensor product with a category on which it is one.** -/
theorem isEquivalence_suspensionCorner_of_tensor [Quasicategory S] {P : C ⊗ S ⟶ T}
    (hP : PreservesColimitsInEachVariable.{w} P)
    (hS : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K S)
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    (hS₀ : ∃ z, IsZeroVertex S z)
    (hS₁ : IsEquivalence ((suspensionDiagrams S).ι ≫ evalAt S (unitSquareVertex 1 1)))
    {R : (cocontinuousFunctors.{w} T T : SSet.{u}) ⟶ biCocontinuousFunctors.{w} C S T}
    (hR : R ≫ (biCocontinuousFunctors.{w} C S T).ι =
      (cocontinuousFunctors.{w} T T).ι ≫ (MonoidalClosed.pre P).app T)
    (he : IsEquivalence R) :
    IsEquivalence ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1)) := by
  obtain ⟨Z, hZ⟩ := exists_suspensionDiagrams_of_tensor hP hS₀ hR he
  obtain ⟨z₀, hz₀⟩ := id hS₀
  obtain ⟨z, hz⟩ : ∃ z, IsHomInitial T z := by
    let O : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
    have : ∀ n, IsEmpty (O.obj n) := fun n => ⟨fun x => x.2⟩
    obtain ⟨z, hz⟩ := hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty.1
      (hT O fun n => inferInstance)
    exact ⟨z, hz.isHomInitial⟩
  have hT₀ : ∃ z, IsZeroVertex T z :=
    ⟨z, hz, isHomTerminal_of_biCocontinuousRestriction hP hR he hz₀ hz⟩
  have hsmall : ∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n) := fun n => inferInstance
  have eT := isEquivalence_suspensionFirstCorner hT₀ (hT _ hsmall)
  have eS := isEquivalence_suspensionFirstCorner hS₀ (hS _ hsmall)
  have := eT.1
  have := eS.1
  obtain ⟨-, -, sT, hT', hT''⟩ := id eT
  obtain ⟨-, -, sS, hS', hS''⟩ := id eS
  let F := sT ≫ (suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1)
  let G := sS ≫ (suspensionDiagrams S).ι ≫ evalAt S (unitSquareVertex 1 1)
  have hF : SSet.PreservesSmallColimits.{w} F :=
    preservesSmallColimits_suspensionCorner hT sT hT''.symm
  have hG : SSet.PreservesSmallColimits.{w} G :=
    preservesSmallColimits_suspensionCorner hS sS hS''.symm
  have key : AreNaturallyEquivalent (P ≫ F) ((C ◁ G) ≫ P) := by
    have h₁ := (((hT'.comp_left ((C ◁ sS) ≫ Z)).comp_right
      ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1))))
    simp only [Category.assoc, Category.comp_id] at h₁
    rw [hZ, reassoc_of% hZ (unitSquareVertex 0 0)] at h₁
    have h₂ := (whiskerLeft_areNaturallyEquivalent hS'' C).comp_right (P ≫ F)
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_id,
      Category.assoc, Category.id_comp] at h₁ h₂ ⊢
    exact (h₁.trans h₂).symm
  have hGe : IsEquivalence G :=
    IsEquivalence.comp ⟨inferInstance, eS.1, _, hS''.symm, hS'.symm⟩ hS₁
  obtain ⟨-, -, G', hG₁, hG₂⟩ := hGe
  have hG' : SSet.PreservesSmallColimits.{w} G' := preservesSmallColimits_of_inverse hS hG hG₁ hG₂
  obtain ⟨F', hF', key'⟩ := CocontinuousRestriction.exists_factor hR he (G := (C ◁ G') ≫ P) (by
    refine (vertex_mem_fullSubcomplex_iff (X := (ihom (C ⊗ S)).obj T)
      (P := {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (C ⊗ S) T).symm x)}) _).2 ?_
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    refine ⟨fun y => ?_, fun x => ?_⟩
    · have e : lift (𝟙 C) (SSet.const y) ≫ (C ◁ G') ≫ P =
          lift (𝟙 C) (SSet.const (G'.app _ y)) ≫ P := by
        rw [lift_whiskerLeft_assoc, const_comp]
      rw [e]
      exact hP.1 _
    · have e : lift (SSet.const x) (𝟙 S) ≫ (C ◁ G') ≫ P =
          G' ≫ lift (SSet.const x) (𝟙 S) ≫ P := by
        rw [lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, comp_const,
          Category.comp_id]
      rw [e]
      exact PresentableObj.preservesSmallColimits_comp hG' (hP.2 x))
  have inj : ∀ {φ : T ⟶ T}, SSet.PreservesSmallColimits.{w} φ →
      AreNaturallyEquivalent (P ≫ φ) P → AreNaturallyEquivalent φ (𝟙 T) := fun {φ} hφ h =>
    CocontinuousRestriction.areNaturallyEquivalent hR he hφ
      (PresentableObj.preservesSmallColimits_id T) (by rwa [Category.comp_id])
  have hFe : IsEquivalence F := by
    refine ⟨inferInstance, inferInstance, F',
      (inj (PresentableObj.preservesSmallColimits_comp hF hF') ?_).symm,
      inj (PresentableObj.preservesSmallColimits_comp hF' hF) ?_⟩
    · have h₁ := key.comp_right F'
      have h₂ := key'.comp_left (C ◁ G)
      have h₃ := (whiskerLeft_areNaturallyEquivalent hG₁.symm C).comp_right P
      simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_id,
        Category.assoc, Category.id_comp] at h₁ h₂ h₃ ⊢
      exact (h₁.trans h₂).trans h₃
    · have h₁ := key'.comp_right F
      have h₂ := key.comp_left (C ◁ G')
      have h₃ := (whiskerLeft_areNaturallyEquivalent hG₂ C).comp_right P
      simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_id,
        Category.assoc, Category.id_comp] at h₁ h₂ h₃ ⊢
      exact (h₁.trans h₂).trans h₃
  refine (IsEquivalence.comp eT hFe).of_areNaturallyEquivalent ?_
  have h := hT'.symm.comp_right ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1))
  simpa only [F, Category.assoc, Category.id_comp] using h

end InfinityCat
