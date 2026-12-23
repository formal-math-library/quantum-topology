import Canon.Lemmas.InfinityCat.DualWords.RightTriangle

/-!
# The triangle identity for the second word

The second triangle identity of a duality datum is the first one for the pair in the other order,
with the symmetry applied to the evaluation and the coevaluation.  Reading the pairs in it in the
opposite order gives the triangle identity of the actions for the word of `b`.

## Main results

* `InfinityCat.DualWords.DualData.exists_leftTriangle`: the triangle and its identity.
* `InfinityCat.DualWords.exists_adjunctions`: dual objects act by adjoint functors.
-/

universe u v w w'

open CategoryTheory Simplicial Opposite
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction (ordinal vertexHom IsLastVertex)

namespace InfinityCat.DualWords

variable {𝒜 : Type w} [Category.{v} 𝒜] {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ}
  {E : Type w'} [Category.{v} E] {P : E ⥤ FinPtd.{u}} {Φ : 𝒜 ⥤ E}
  (hΦ : IsPullbackFunctor Φ q (DeltaN.cut.{u} 1) P) (hP : Operators.IsOperatorCategory P)

/-- A lift over a map and one over another compose to a lift over a map equal to the composite. -/
theorem isHomLift_comp_of_eq {R S S' : FinPtd.{u}} {f : R ⟶ S} {g : S ⟶ S'} {k : R ⟶ S'}
    {x y z : E} {φ : x ⟶ y} {ψ : y ⟶ z} (h : P.IsHomLift f φ) (h' : P.IsHomLift g ψ)
    (e : f ≫ g = k) : P.IsHomLift k (φ ≫ ψ) := by
  subst e
  infer_instance

/-- A lift over a map gives one over its composite with an identification of the source. -/
theorem isHomLift_eqToHom_assoc {R R' S S' : FinPtd.{u}} {x y : E} (e : R = R') {f : R' ⟶ S}
    {g : S ⟶ S'} {φ : x ⟶ y} (h : P.IsHomLift (f ≫ g) φ) :
    P.IsHomLift ((eqToHom e ≫ f) ≫ g) φ := by
  rwa [Category.assoc, IsHomLift.lift_eqToHom_comp_iff]

/-- The map that exchanges two points. -/
abbrev swapTwo : FinPtd.of.{u} 2 ⟶ FinPtd.of 2 := ofFun ![some (1 : Fin 2), some 0]

namespace DualData

variable {a b : 𝒜} (D : DualData P Φ q a b)

include hP in
/-- A composite `b ⟶ b ⊗ a ⊗ b ⟶ b` that is the identity, written with the symmetries of the
pairs, gives the triangle identity for the word of `b`. -/
theorem exists_leftTriangle (s : Φ.obj D.ab ⟶ Φ.obj D.ba) (s' : Φ.obj D.ba ⟶ Φ.obj D.ab)
    (hs : s ≫ D.κ 0 = D.π 1 ∧ s ≫ D.κ 1 = D.π 0) (hs' : s' ≫ D.π 0 = D.κ 1 ∧ s' ≫ D.π 1 = D.κ 0)
    (hz : IsZigzag P D.h D.κ D.π (s' ≫ D.c) D.η (s ≫ D.ε)) :
    ∃ tB : (D.pair hΦ).LeftTriangle, ∀ {𝒳 : Type w'} [Category.{v} 𝒳] {r : 𝒳 ⥤ 𝒜}
      (hr : IsTensored q r (ordinal 0) IsLastVertex) (m : (r ⋙ q).Fiber (ordinal 0)),
      haveI := isIso_valueMap hr tB.μB tB.cocartesian_μB m
      haveI := isIso_valueMap hr tB.υB tB.cocartesian_υB m
      valueMap hr tB.κB (𝟙 m) ≫ inv (valueMap hr tB.μB (𝟙 m)) ≫ valueMap hr tB.νB (𝟙 m) ≫
        inv (valueMap hr tB.υB (𝟙 m)) = 𝟙 _ := by
  obtain ⟨w, tx, xu, ω, τ, σ, e, e', a', b', o, ι, j, r₀, k₀, ⟨hω, hτ, hσ⟩, ⟨he, he₀, he₁⟩,
    ⟨he', he'₀, he'₁⟩, ⟨ha', ha'₀, ha'₁⟩, ⟨hb', hb'₀, hb'₁⟩, ho, ⟨hι, hι₀, hι₁⟩,
    ⟨hj, hj₀, hj₁⟩, ⟨hr₀, hιr⟩, ⟨hk₀, hk, hjk⟩⟩ := hz
  have hω₀ := (hω 0).toIsHomLift
  have hτ₀ := (hτ 0).toIsHomLift
  have hσ₀ := (hσ 0).toIsHomLift
  have ew := IsHomLift.domain_eq P (FinPtd.rho.{u} 3 0) (ω 0)
  have etx := IsHomLift.domain_eq P (FinPtd.rho.{u} 2 0) (τ 0)
  have exu := IsHomLift.domain_eq P (FinPtd.rho.{u} 2 0) (σ 0)
  have hc := D.cocartesian_c
  have hh := D.cocartesian_h
  have lc : P.IsHomLift (FinPtd.fold.{u} 2) D.c := hc.toIsHomLift
  have lh : P.IsHomLift (FinPtd.fold.{u} 0) D.h := hh.toIsHomLift
  have lη := D.lift_η
  have lε := D.lift_ε
  have ez : P.obj (Φ.obj D.z) = FinPtd.of 0 := IsHomLift.codomain_eq P toBase.{u} o
  have et : P.obj (Φ.obj D.t) = FinPtd.of 1 := IsHomLift.codomain_eq P (FinPtd.fold.{u} 2) D.c
  have eu : P.obj (Φ.obj D.u) = FinPtd.of 1 := IsHomLift.codomain_eq P (FinPtd.fold.{u} 0) D.h
  have eb : P.obj (Φ.obj b) = FinPtd.of 1 := IsHomLift.domain_eq P toBase.{u} o
  have eab : P.obj (Φ.obj D.ab) = FinPtd.of 2 :=
    IsHomLift.domain_eq P (FinPtd.fold.{u} 2) D.c
  have eba : P.obj (Φ.obj D.ba) = FinPtd.of 2 :=
    IsHomLift.domain_eq P (FinPtd.fold.{u} 2) D.ε
  -- the pairs in the order of words
  obtain ⟨bt, ρ, ebt, hρ⟩ := hP.exists_tuple ![Φ.obj b, Φ.obj D.t] fun i => match i with
    | 0 => eb
    | 1 => et
  obtain ⟨ub, ζ, eub, hζ⟩ := hP.exists_tuple ![Φ.obj D.u, Φ.obj b] fun i => match i with
    | 0 => eu
    | 1 => eb
  obtain ⟨bt, hbt, rfl⟩ := hΦ.exists_obj (ordinal 2) bt ebt
  obtain ⟨ub, hub, rfl⟩ := hΦ.exists_obj (ordinal 2) ub eub
  obtain ⟨w, hw, rfl⟩ := hΦ.exists_obj (ordinal 3) w ew
  have uω : ∀ i, Operators.IsUniversalArrow P (ω i) := hω.isUniversalArrow
  have lω : ∀ i, P.IsHomLift (FinPtd.rho.{u} 3 i) (ω i) := fun i => (hω i).toIsHomLift
  have uid : Operators.IsUniversalArrow P (𝟙 (Φ.obj b)) := Operators.isUniversalArrow_of_isIso _
  have uo := Operators.isUniversalArrow_of_isStronglyCocartesian
    (cocartesian_toBase hP ez o ho)
  have uc := Operators.isUniversalArrow_of_isStronglyCocartesian hc
  have uh := Operators.isUniversalArrow_of_isStronglyCocartesian hh
  have ce : P.IsStronglyCocartesian (ofFun.{u} ![some (0 : Fin 2), some 1, none]) e :=
    cocartesian_of_components hP D.tuple_κ _ e he fun i => match i with
      | 0 => he₀ ▸ uω 0
      | 1 => he₁ ▸ uω 1
  have ce' : P.IsStronglyCocartesian (ofFun.{u} ![none, some (0 : Fin 2), some 1]) e' :=
    cocartesian_of_components hP D.tuple_π _ e' he' fun i => match i with
      | 0 => he'₀ ▸ uω 1
      | 1 => he'₁ ▸ uω 2
  have ue' := Operators.isUniversalArrow_of_isStronglyCocartesian ce'
  have lid : P.IsHomLift (𝟙 (FinPtd.of.{u} 1)) (𝟙 (Φ.obj b)) := IsHomLift.id eb
  -- the four maps
  obtain ⟨μ, hμ, hμ₀, hμ₁⟩ := exists_pairMap hP hρ
    (eqToHom ew ≫ ofFun.{u} ![some (0 : Fin 2), some 1, some 1]) (ω 0) (e' ≫ D.c)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show ofFun.{u} ![some (0 : Fin 2), some 1, some 1] ≫ FinPtd.rho.{u} 2 0 =
        FinPtd.rho.{u} 3 0 from funext fun (i : Fin 3) => by fin_cases i <;> rfl]
      exact lω 0)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      exact isHomLift_comp_of_eq he' lc (funext fun (i : Fin 3) => by fin_cases i <;> rfl))
  obtain ⟨ν, hν, hν₀, hν₁⟩ := exists_pairMap hP hζ
    (eqToHom ew ≫ ofFun.{u} ![some (0 : Fin 2), some 0, some 1]) (e ≫ D.ε) (ω 2)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      exact isHomLift_comp_of_eq he lε (funext fun (i : Fin 3) => by fin_cases i <;> rfl))
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show ofFun.{u} ![some (0 : Fin 2), some 0, some 1] ≫ FinPtd.rho.{u} 2 1 =
        FinPtd.rho.{u} 3 2 from funext fun (i : Fin 3) => by fin_cases i <;> rfl]
      exact lω 2)
  obtain ⟨κ, hκ, hκ₀, hκ₁⟩ := exists_pairMap hP hρ
    (eqToHom eb ≫ ofFun.{u} ![some (0 : Fin 2)]) (𝟙 _) (o ≫ D.η)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show ofFun.{u} ![some (0 : Fin 2)] ≫ FinPtd.rho.{u} 2 0 = 𝟙 (FinPtd.of.{u} 1) from
        funext fun (i : Fin 1) => by fin_cases i; rfl]
      exact lid)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      exact isHomLift_comp_of_eq ho lη (funext fun (i : Fin 1) => by fin_cases i; rfl))
  obtain ⟨υ, hυ, hυ₀, hυ₁⟩ := exists_pairMap hP hζ
    (eqToHom eb ≫ ofFun.{u} ![some (1 : Fin 2)]) (o ≫ D.h) (𝟙 _)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      exact isHomLift_comp_of_eq ho lh (funext fun (i : Fin 1) => by fin_cases i; rfl))
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show ofFun.{u} ![some (1 : Fin 2)] ≫ FinPtd.rho.{u} 2 1 = 𝟙 (FinPtd.of.{u} 1) from
        funext fun (i : Fin 1) => by fin_cases i; rfl]
      exact lid)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hμ hν hκ hυ
  -- the exchanges
  obtain ⟨x₁, hx₁, hx₁₀, hx₁₁⟩ := exists_pairMap hP hτ (eqToHom ebt ≫ swapTwo) (ρ 1) (ρ 0)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show swapTwo.{u} ≫ FinPtd.rho.{u} 2 0 = FinPtd.rho.{u} 2 1 from
        funext fun (i : Fin 2) => by fin_cases i <;> rfl]
      exact (hρ 1).toIsHomLift)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show swapTwo.{u} ≫ FinPtd.rho.{u} 2 1 = FinPtd.rho.{u} 2 0 from
        funext fun (i : Fin 2) => by fin_cases i <;> rfl]
      exact (hρ 0).toIsHomLift)
  obtain ⟨x₂, hx₂, hx₂₀, hx₂₁⟩ := exists_pairMap hP hσ (eqToHom eub ≫ swapTwo) (ζ 1) (ζ 0)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show swapTwo.{u} ≫ FinPtd.rho.{u} 2 0 = FinPtd.rho.{u} 2 1 from
        funext fun (i : Fin 2) => by fin_cases i <;> rfl]
      exact (hζ 1).toIsHomLift)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show swapTwo.{u} ≫ FinPtd.rho.{u} 2 1 = FinPtd.rho.{u} 2 0 from
        funext fun (i : Fin 2) => by fin_cases i <;> rfl]
      exact (hζ 0).toIsHomLift)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hx₁ hx₂
  obtain ⟨p, -, hp₀, hp₁, hp₂⟩ := exists_tripleMap hP hω
    (eqToHom ew ≫ ofFun.{u} ![some (2 : Fin 3), some 1, some 0]) (ω 2) (ω 1) (ω 0)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show ofFun.{u} ![some (2 : Fin 3), some 1, some 0] ≫ FinPtd.rho.{u} 3 0 =
        FinPtd.rho.{u} 3 2 from funext fun (i : Fin 3) => by fin_cases i <;> rfl]
      exact lω 2)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show ofFun.{u} ![some (2 : Fin 3), some 1, some 0] ≫ FinPtd.rho.{u} 3 1 =
        FinPtd.rho.{u} 3 1 from funext fun (i : Fin 3) => by fin_cases i <;> rfl]
      exact lω 1)
    (by
      refine isHomLift_eqToHom_assoc _ ?_
      rw [show ofFun.{u} ![some (2 : Fin 3), some 1, some 0] ≫ FinPtd.rho.{u} 3 2 =
        FinPtd.rho.{u} 3 0 from funext fun (i : Fin 3) => by fin_cases i <;> rfl]
      exact lω 0)
  -- the equations
  have pe : p ≫ e ≫ s' = e' := D.tuple_π.hom_ext hP eab fun i => match i with
    | 0 => by erw [Category.assoc, Category.assoc, hs'.1, he₁, hp₁, he'₀]
    | 1 => by erw [Category.assoc, Category.assoc, hs'.2, he₀, hp₀, he'₁]
  have pe' : p ≫ e' ≫ s = e := D.tuple_κ.hom_ext hP eba fun i => match i with
    | 0 => by erw [Category.assoc, Category.assoc, hs.1, he'₁, hp₂, he₀]
    | 1 => by erw [Category.assoc, Category.assoc, hs.2, he'₀, hp₁, he₁]
  have eμ : μ ≫ x₁ = p ≫ a' := hτ.hom_ext hP etx fun i => match i with
    | 0 => by erw [Category.assoc, Category.assoc, hx₁₀, ha'₀, hμ₁, ← pe]
              simp only [Category.assoc]; rfl
    | 1 => by erw [Category.assoc, Category.assoc, hx₁₁, ha'₁, hμ₀, hp₂]
  have eν : ν ≫ x₂ = p ≫ b' := hσ.hom_ext hP exu fun i => match i with
    | 0 => by erw [Category.assoc, Category.assoc, hx₂₀, hb'₀, hν₁, hp₀]
    | 1 => by erw [Category.assoc, Category.assoc, hx₂₁, hb'₁, hν₀, ← pe']
              simp only [Category.assoc]; rfl
  have eκ : κ ≫ x₁ = j := hτ.hom_ext hP etx fun i => match i with
    | 0 => by erw [Category.assoc, hx₁₀, hκ₁, hj₀]
    | 1 => by erw [Category.assoc, hx₁₁, hκ₀, hj₁]
  have eυ : υ ≫ x₂ = ι := hσ.hom_ext hP exu fun i => match i with
    | 0 => by erw [Category.assoc, hx₂₀, hυ₁, hι₀]
    | 1 => by erw [Category.assoc, hx₂₁, hυ₀, hι₁]
  have hk' : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (1 : Fin 3))))
      (x₁ ≫ k₀) := by
    rw [cut_merge_two]
    exact isHomLift_comp_of_eq hx₁ hk₀ (funext fun (i : Fin 2) => by fin_cases i <;> rfl)
  have hr' : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (1 : Fin 3))))
      (x₂ ≫ r₀) := by
    rw [cut_merge_two]
    exact isHomLift_comp_of_eq hx₂ hr₀ (funext fun (i : Fin 2) => by fin_cases i <;> rfl)
  have cμ : P.IsStronglyCocartesian (ofFun.{u} ![some (0 : Fin 2), some 1, some 1]) μ :=
    cocartesian_of_components hP hρ _ μ hμ fun i => match i with
      | 0 => hμ₀ ▸ uω 0
      | 1 => hμ₁ ▸ ue'.comp uc
  have cυ : P.IsStronglyCocartesian (ofFun.{u} ![some (1 : Fin 2)]) υ :=
    cocartesian_of_components hP hζ _ υ hυ fun i => match i with
      | 0 => hυ₀ ▸ uo.comp uh
      | 1 => hυ₁ ▸ uid
  have cid : P.IsStronglyCocartesian
      ((DeltaN.cut.{u} 1).map (ordHom (𝟙 (⦋1⦌ : SimplexCategory)))) (𝟙 (Φ.obj b)) :=
    uid.isStronglyCocartesian (by
      rw [← Φ.map_id]
      exact hΦ.isHomLift_map _ _ (IsHomLift.id D.obj_b))
  have co : ∀ i, P.IsStronglyCocartesian
      ((DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (i : Fin 2)))) o := fun i => by
    rw [cut_vertex i]; exact cocartesian_toBase hP ez o ho
  rw [← cut_front] at ce
  rw [← cut_back] at ce'
  rw [← cut_merge_back] at cμ
  rw [← cut_empty_before] at cυ
  rw [← cut_empty_after] at hκ
  rw [← cut_merge_front] at hν
  let tB : (D.pair hΦ).LeftTriangle :=
    { BAB := word w hw
      c₁ := wordCut hw D.obj_b D.obj_ab (SimplexCategory.mkOfSucc 0) (SimplexCategory.δ 0)
        (lift hΦ hw D.obj_b _ (ω 0) (cocartesian_tuple_three hω 0).toIsHomLift)
        (lift hΦ hw D.obj_ab _ e' ce'.toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_three hω 0))
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ ce')
        (by decide) (by decide) (by decide)
      c₂ := wordCut hw D.obj_ba D.obj_b (SimplexCategory.δ 3) (SimplexCategory.mkOfSucc 2)
        (lift hΦ hw D.obj_ba _ e ce.toIsHomLift)
        (lift hΦ hw D.obj_b _ (ω 2) (cocartesian_tuple_three hω 2).toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ ce)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_three hω 2))
        (by decide) (by decide) (by decide)
      assoc₁ := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp hΦ hw D.obj_ba D.obj_b _ _ _ ?_ he₀
        decide
      assoc₂ := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ hw D.obj_ba D.obj_ab D.obj_a _ _ _ _ ?_ (he₁.trans he'₀.symm)
        decide
      assoc₃ := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine (lift_comp hΦ hw D.obj_ab D.obj_b _ _ _ ?_ he'₁).symm
        decide
      cBE := wordCut D.obj_b D.obj_b D.obj_z (𝟙 _) (SimplexCategory.δ 0)
        (lift hΦ D.obj_b D.obj_b _ _ cid.toIsHomLift)
        (lift hΦ D.obj_b D.obj_z _ o (co 0).toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ cid)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (co 0)) (by decide) (by decide) (by decide)
      cBE_left := lift_id hΦ D.obj_b cid.toIsHomLift
      cEB := wordCut D.obj_b D.obj_z D.obj_b (SimplexCategory.δ 1) (𝟙 _)
        (lift hΦ D.obj_b D.obj_z _ o (co 1).toIsHomLift)
        (lift hΦ D.obj_b D.obj_b _ _ cid.toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (co 1))
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ cid) (by decide) (by decide) (by decide)
      cEB_right := lift_id hΦ D.obj_b cid.toIsHomLift
      BU := word bt hbt
      cBU := wordCut hbt D.obj_b D.obj_t (SimplexCategory.mkOfSucc 0) (SimplexCategory.mkOfSucc 1)
        (lift hΦ hbt D.obj_b _ (ρ 0) (cocartesian_tuple_two hρ 0).toIsHomLift)
        (lift hΦ hbt D.obj_t _ (ρ 1) (cocartesian_tuple_two hρ 1).toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two hρ 0))
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two hρ 1))
        (by decide) (by decide) (by decide)
      κB := liftHom hΦ D.obj_b hbt (SimplexCategory.σ 1) κ hκ (by decide) (by decide)
      κB_left := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine ((Category.comp_id _).trans (lift_id hΦ D.obj_b cid.toIsHomLift)).trans
          (lift_comp_eq_id hΦ D.obj_b hbt _ _ ?_ hκ₀).symm
        decide
      κB_right := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ D.obj_b D.obj_z hbt D.obj_t _ _ _ _ ?_ hκ₁.symm
        decide
      μB := liftHom hΦ hw hbt (SimplexCategory.δ 2) μ cμ.toIsHomLift (by decide) (by decide)
      μB_left := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine (Category.comp_id _).trans (lift_comp hΦ hw hbt D.obj_b _ _ _ ?_ hμ₀).symm
        decide
      μB_right := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ hw D.obj_ab hbt D.obj_t _ _ _ _ ?_ hμ₁.symm
        decide
      VB := word ub hub
      cVB := wordCut hub D.obj_u D.obj_b (SimplexCategory.mkOfSucc 0) (SimplexCategory.mkOfSucc 1)
        (lift hΦ hub D.obj_u _ (ζ 0) (cocartesian_tuple_two hζ 0).toIsHomLift)
        (lift hΦ hub D.obj_b _ (ζ 1) (cocartesian_tuple_two hζ 1).toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two hζ 0))
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two hζ 1))
        (by decide) (by decide) (by decide)
      νB := liftHom hΦ hw hub (SimplexCategory.δ 1) ν hν (by decide) (by decide)
      νB_left := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ hw D.obj_ba hub D.obj_u _ _ _ _ ?_ hν₀.symm
        decide
      νB_right := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine (Category.comp_id _).trans (lift_comp hΦ hw hub D.obj_b _ _ _ ?_ hν₁).symm
        decide
      υB := liftHom hΦ D.obj_b hub (SimplexCategory.σ 0) υ cυ.toIsHomLift (by decide) (by decide)
      υB_left := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ D.obj_b D.obj_z hub D.obj_u _ _ _ _ ?_ hυ₀.symm
        decide
      υB_right := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine ((Category.comp_id _).trans (lift_id hΦ D.obj_b cid.toIsHomLift)).trans
          (lift_comp_eq_id hΦ D.obj_b hub _ _ ?_ hυ₁).symm
        decide
      cocartesian_μB :=
        haveI := isStronglyCocartesian_lift hΦ hw hbt _ μ cμ.toIsHomLift cμ
        isStronglyCocartesian_map_self (ordHom (SimplexCategory.δ (2 : Fin 4)))
          (lift hΦ hw hbt _ μ cμ.toIsHomLift)
      cocartesian_υB :=
        haveI := isStronglyCocartesian_lift hΦ D.obj_b hub _ υ cυ.toIsHomLift cυ
        isStronglyCocartesian_map_self (ordHom (SimplexCategory.σ (0 : Fin 2)))
          (lift hΦ D.obj_b hub _ υ cυ.toIsHomLift) }
  refine ⟨tB, fun {𝒳} _ {r} hr m => ?_⟩
  have := isIso_valueMap hr tB.μB tB.cocartesian_μB m
  have := isIso_valueMap hr tB.υB tB.cocartesian_υB m
  exact valueMap_triangle hr
    (k := liftHom hΦ hbt D.obj_b (SimplexCategory.δ 1) (x₁ ≫ k₀) hk' (by decide) (by decide))
    (l := liftHom hΦ hub D.obj_b (SimplexCategory.δ 1) (x₂ ≫ r₀) hr' (by decide) (by decide))
    (WordHom.ext (lift_comp_eq_id hΦ D.obj_b hbt hκ hk' (by decide)
      (by rw [reassoc_of% eκ, hjk])))
    (WordHom.ext (lift_comp_eq_id hΦ D.obj_b hub cυ.toIsHomLift hr' (by decide)
      (by rw [reassoc_of% eυ, hιr])))
    (WordHom.ext (lift_comp_eq hΦ hw hbt hub D.obj_b cμ.toIsHomLift hk' hν hr' (by decide)
      (by rw [reassoc_of% eμ, reassoc_of% eν, hk]))) m

end DualData

include hΦ hP in
/-- Dual objects over `[1]` act by adjoint functors, with the unit of a dual pair of words. -/
theorem exists_adjunctions {a b : 𝒜} (ha : q.obj a = ordinal 1) (hb : q.obj b = ordinal 1)
    (hab : IsDualPair P (Φ.obj a) (Φ.obj b)) :
    ∃ D : DualPair q (ordinal 0) IsLastVertex (word a ha) (word b hb),
      ∀ {𝒳 : Type w'} [Category.{v} 𝒳] {r : 𝒳 ⥤ 𝒜}
        (hr : IsTensored q r (ordinal 0) IsLastVertex),
        ∃ adj : act hr (word b hb) ⊣ act hr (word a ha), adj.unit = D.unit hr := by
  obtain ⟨D, s, s', hs, hs', hz₁, hz₂⟩ := exists_dualData hΦ ha hb hab
  obtain ⟨tA, hA⟩ := D.exists_rightTriangle hΦ hP hz₁
  obtain ⟨tB, hB⟩ := D.exists_leftTriangle hΦ hP s s' hs hs' hz₂
  exact ⟨D.pair hΦ, fun hr => ⟨(D.pair hΦ).adjunction hr tA tB (hA hr) (hB hr), rfl⟩⟩

end InfinityCat.DualWords
