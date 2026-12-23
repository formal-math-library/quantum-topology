import Canon.Lemmas.InfinityCat.DualWords.Pair

/-!
# The triangle identity for the first word

The composite `a ⟶ a ⊗ b ⊗ a ⟶ a` of a duality datum, read in words, gives the triangle identity
of the actions of the words of `a` and `b`.

## Main results

* `InfinityCat.DualWords.DualData.exists_rightTriangle`: the triangle and its identity.
-/

universe u v w w'

open CategoryTheory Simplicial Opposite
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction (ordinal vertexHom IsLastVertex)

namespace InfinityCat.DualWords

variable {𝒜 : Type w} [Category.{v} 𝒜] {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ}
  {E : Type w'} [Category.{v} E] {P : E ⥤ FinPtd.{u}} {Φ : 𝒜 ⥤ E}
  (hΦ : IsPullbackFunctor Φ q (DeltaN.cut.{u} 1) P) (hP : Operators.IsOperatorCategory P)

include hP in
/-- An arrow to an object over `{*}` is coCartesian. -/
theorem cocartesian_toBase {x z : E} (hz : P.obj z = FinPtd.of 0) (o : x ⟶ z)
    (ho : P.IsHomLift toBase.{u} o) : P.IsStronglyCocartesian toBase.{u} o := by
  have hempty : IsOperatorTuple P (n := 0) (x := fun i => i.elim0) (a := z) (fun i => i.elim0) :=
    fun i => i.elim0
  exact (IsOperatorTuple.isUniversalArrow_of_components hempty hP hz o
    fun i => i.elim0).isStronglyCocartesian ho

include hP in
/-- An arrow into a tuple over a pointed map is coCartesian if its components are universal. -/
theorem cocartesian_of_components {n : ℕ} {p : E} {x : Fin n → E} {π : ∀ i, p ⟶ x i}
    (hπ : IsOperatorTuple P π) {b : E} {R : FinPtd.{u}} (φ : R ⟶ FinPtd.of n) (f : b ⟶ p)
    (hf : P.IsHomLift φ f) (h : ∀ i, Operators.IsUniversalArrow P (f ≫ π i)) :
    P.IsStronglyCocartesian φ f :=
  (hπ.isUniversalArrow_of_components hP (IsHomLift.codomain_eq P φ f) f h).isStronglyCocartesian hf

namespace DualData

variable {a b : 𝒜} (D : DualData P Φ q a b)

include hP in
/-- A composite `a ⟶ a ⊗ b ⊗ a ⟶ a` that is the identity gives the triangle identity for the
word of `a`. -/
theorem exists_rightTriangle (hz : IsZigzag P D.h D.π D.κ D.c D.η D.ε) :
    ∃ tA : (D.pair hΦ).RightTriangle, ∀ {𝒳 : Type w'} [Category.{v} 𝒳] {r : 𝒳 ⥤ 𝒜}
      (hr : IsTensored q r (ordinal 0) IsLastVertex) (m : (r ⋙ q).Fiber (ordinal 0)),
      haveI := isIso_valueMap hr tA.μA tA.cocartesian_μA m
      haveI := isIso_valueMap hr tA.υA tA.cocartesian_υA m
      valueMap hr tA.κA (𝟙 m) ≫ inv (valueMap hr tA.μA (𝟙 m)) ≫ valueMap hr tA.νA (𝟙 m) ≫
        inv (valueMap hr tA.υA (𝟙 m)) = 𝟙 _ := by
  obtain ⟨w, tx, xu, ω, τ, σ, e, e', a', b', o, ι, j, r₀, k₀, ⟨hω, hτ, hσ⟩, ⟨he, he₀, he₁⟩,
    ⟨he', he'₀, he'₁⟩, ⟨ha', ha'₀, ha'₁⟩, ⟨hb', hb'₀, hb'₁⟩, ho, ⟨hι, hι₀, hι₁⟩,
    ⟨hj, hj₀, hj₁⟩, ⟨hr₀, hιr⟩, ⟨hk₀, hk, hjk⟩⟩ := hz
  have hω₀ := (hω 0).toIsHomLift
  have hτ₀ := (hτ 0).toIsHomLift
  have hσ₀ := (hσ 0).toIsHomLift
  have ew := IsHomLift.domain_eq P (FinPtd.rho.{u} 3 0) (ω 0)
  have etx := IsHomLift.domain_eq P (FinPtd.rho.{u} 2 0) (τ 0)
  have exu := IsHomLift.domain_eq P (FinPtd.rho.{u} 2 0) (σ 0)
  have ez : P.obj (Φ.obj D.z) = FinPtd.of 0 := IsHomLift.codomain_eq P toBase.{u} o
  obtain ⟨w, hw, rfl⟩ := hΦ.exists_obj (ordinal 3) w ew
  obtain ⟨tx, htx, rfl⟩ := hΦ.exists_obj (ordinal 2) tx etx
  obtain ⟨xu, hxu, rfl⟩ := hΦ.exists_obj (ordinal 2) xu exu
  have hh := D.cocartesian_h
  have hc := D.cocartesian_c
  -- universal components
  have uω : ∀ i, Operators.IsUniversalArrow P (ω i) := hω.isUniversalArrow
  have uid : Operators.IsUniversalArrow P (𝟙 (Φ.obj a)) := Operators.isUniversalArrow_of_isIso _
  have uo := Operators.isUniversalArrow_of_isStronglyCocartesian
    (cocartesian_toBase hP ez o ho)
  have ce : P.IsStronglyCocartesian (ofFun.{u} ![some (0 : Fin 2), some 1, none]) e :=
    cocartesian_of_components hP D.tuple_π _ e he fun i => match i with
      | 0 => he₀ ▸ uω 0
      | 1 => he₁ ▸ uω 1
  have ce' : P.IsStronglyCocartesian (ofFun.{u} ![none, some (0 : Fin 2), some 1]) e' :=
    cocartesian_of_components hP D.tuple_κ _ e' he' fun i => match i with
      | 0 => he'₀ ▸ uω 1
      | 1 => he'₁ ▸ uω 2
  have ca' : P.IsStronglyCocartesian (ofFun.{u} ![some (0 : Fin 2), some 0, some 1]) a' :=
    cocartesian_of_components hP hτ _ a' ha' fun i => match i with
      | 0 => ha'₀ ▸ (Operators.isUniversalArrow_of_isStronglyCocartesian ce).comp
          (Operators.isUniversalArrow_of_isStronglyCocartesian hc)
      | 1 => ha'₁ ▸ uω 2
  have cι : P.IsStronglyCocartesian (ofFun.{u} ![some (0 : Fin 2)]) ι :=
    cocartesian_of_components hP hσ _ ι hι fun i => match i with
      | 0 => hι₀ ▸ uid
      | 1 => hι₁ ▸ uo.comp (Operators.isUniversalArrow_of_isStronglyCocartesian hh)
  have cid : P.IsStronglyCocartesian
      ((DeltaN.cut.{u} 1).map (ordHom (𝟙 (⦋1⦌ : SimplexCategory)))) (𝟙 (Φ.obj a)) :=
    uid.isStronglyCocartesian (by
      rw [← Φ.map_id]
      exact hΦ.isHomLift_map _ _ (IsHomLift.id D.obj_a))
  have co : ∀ i, P.IsStronglyCocartesian
      ((DeltaN.cut.{u} 1).map (ordHom (SimplexCategory.δ (i : Fin 2)))) o := fun i => by
    rw [cut_vertex i]; exact cocartesian_toBase hP ez o ho
  rw [← cut_front] at ce
  rw [← cut_back] at ce'
  rw [← cut_merge_front] at ca'
  rw [← cut_empty_after] at cι
  rw [← cut_empty_before] at hj
  rw [← cut_merge_back] at hb'
  rw [← cut_merge_two] at hr₀ hk₀
  let tA : (D.pair hΦ).RightTriangle :=
    { ABA := word w hw
      c₁ := wordCut hw D.obj_ab D.obj_a (SimplexCategory.δ 3) (SimplexCategory.mkOfSucc 2)
        (lift hΦ hw D.obj_ab _ e ce.toIsHomLift)
        (lift hΦ hw D.obj_a _ (ω 2) (cocartesian_tuple_three hω 2).toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ ce)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_three hω 2))
        (by decide) (by decide) (by decide)
      c₂ := wordCut hw D.obj_a D.obj_ba (SimplexCategory.mkOfSucc 0) (SimplexCategory.δ 0)
        (lift hΦ hw D.obj_a _ (ω 0) (cocartesian_tuple_three hω 0).toIsHomLift)
        (lift hΦ hw D.obj_ba _ e' ce'.toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_three hω 0))
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ ce')
        (by decide) (by decide) (by decide)
      assoc₁ := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp hΦ hw D.obj_ab D.obj_a _ _ _ ?_ he₀
        decide
      assoc₂ := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ hw D.obj_ab D.obj_ba D.obj_b _ _ _ _ ?_ (he₁.trans he'₀.symm)
        decide
      assoc₃ := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine (lift_comp hΦ hw D.obj_ba D.obj_a _ _ _ ?_ he'₁).symm
        decide
      cEA := wordCut D.obj_a D.obj_z D.obj_a (SimplexCategory.δ 1) (𝟙 _)
        (lift hΦ D.obj_a D.obj_z _ o (co 1).toIsHomLift)
        (lift hΦ D.obj_a D.obj_a _ _ cid.toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (co 1))
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ cid) (by decide) (by decide) (by decide)
      cEA_right := lift_id hΦ D.obj_a cid.toIsHomLift
      cAE := wordCut D.obj_a D.obj_a D.obj_z (𝟙 _) (SimplexCategory.δ 0)
        (lift hΦ D.obj_a D.obj_a _ _ cid.toIsHomLift)
        (lift hΦ D.obj_a D.obj_z _ o (co 0).toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ cid)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (co 0)) (by decide) (by decide) (by decide)
      cAE_left := lift_id hΦ D.obj_a cid.toIsHomLift
      UA := word tx htx
      cUA := wordCut htx D.obj_t D.obj_a (SimplexCategory.mkOfSucc 0) (SimplexCategory.mkOfSucc 1)
        (lift hΦ htx D.obj_t _ (τ 0) (cocartesian_tuple_two hτ 0).toIsHomLift)
        (lift hΦ htx D.obj_a _ (τ 1) (cocartesian_tuple_two hτ 1).toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two hτ 0))
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two hτ 1))
        (by decide) (by decide) (by decide)
      κA := liftHom hΦ D.obj_a htx (SimplexCategory.σ 0) j hj (by decide) (by decide)
      κA_left := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ D.obj_a D.obj_z htx D.obj_t _ _ _ _ ?_ hj₀.symm
        decide
      κA_right := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine ((Category.comp_id _).trans (lift_id hΦ D.obj_a cid.toIsHomLift)).trans
          (lift_comp_eq_id hΦ D.obj_a htx _ _ ?_ hj₁).symm
        decide
      μA := liftHom hΦ hw htx (SimplexCategory.δ 1) a' ca'.toIsHomLift
        (by decide) (by decide)
      μA_left := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ hw D.obj_ab htx D.obj_t _ _ _ _ ?_ ha'₀.symm
        decide
      μA_right := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine (Category.comp_id _).trans (lift_comp hΦ hw htx D.obj_a _ _ _ ?_ ha'₁).symm
        decide
      AV := word xu hxu
      cAV := wordCut hxu D.obj_a D.obj_u (SimplexCategory.mkOfSucc 0) (SimplexCategory.mkOfSucc 1)
        (lift hΦ hxu D.obj_a _ (σ 0) (cocartesian_tuple_two hσ 0).toIsHomLift)
        (lift hΦ hxu D.obj_u _ (σ 1) (cocartesian_tuple_two hσ 1).toIsHomLift)
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two hσ 0))
        (isStronglyCocartesian_lift hΦ _ _ _ _ _ (cocartesian_tuple_two hσ 1))
        (by decide) (by decide) (by decide)
      νA := liftHom hΦ hw hxu (SimplexCategory.δ 2) b' hb' (by decide) (by decide)
      νA_left := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine (Category.comp_id _).trans (lift_comp hΦ hw hxu D.obj_a _ _ _ ?_ hb'₀).symm
        decide
      νA_right := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ hw D.obj_ba hxu D.obj_u _ _ _ _ ?_ hb'₁.symm
        decide
      υA := liftHom hΦ D.obj_a hxu (SimplexCategory.σ 1) ι cι.toIsHomLift
        (by decide) (by decide)
      υA_left := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine ((Category.comp_id _).trans (lift_id hΦ D.obj_a cid.toIsHomLift)).trans
          (lift_comp_eq_id hΦ D.obj_a hxu _ _ ?_ hι₀).symm
        decide
      υA_right := by
        dsimp only [DualData.pair, DualData.cutAB, DualData.cutBA, wordCut, liftHom, wordHom]
        refine lift_comp_eq hΦ D.obj_a D.obj_z hxu D.obj_u _ _ _ _ ?_ hι₁.symm
        decide
      cocartesian_μA :=
        haveI := isStronglyCocartesian_lift hΦ hw htx _ a' ca'.toIsHomLift ca'
        isStronglyCocartesian_map_self (ordHom (SimplexCategory.δ (1 : Fin 4)))
          (lift hΦ hw htx _ a' ca'.toIsHomLift)
      cocartesian_υA :=
        haveI := isStronglyCocartesian_lift hΦ D.obj_a hxu _ ι cι.toIsHomLift cι
        isStronglyCocartesian_map_self (ordHom (SimplexCategory.σ (1 : Fin 2)))
          (lift hΦ D.obj_a hxu _ ι cι.toIsHomLift) }
  refine ⟨tA, fun {𝒳} _ {r} hr m => ?_⟩
  have := isIso_valueMap hr tA.μA tA.cocartesian_μA m
  have := isIso_valueMap hr tA.υA tA.cocartesian_υA m
  exact valueMap_triangle hr
    (k := liftHom hΦ htx D.obj_a (SimplexCategory.δ 1) k₀ hk₀
      (by decide) (by decide))
    (l := liftHom hΦ hxu D.obj_a (SimplexCategory.δ 1) r₀ hr₀
      (by decide) (by decide))
    (WordHom.ext (lift_comp_eq_id hΦ D.obj_a htx hj hk₀ (by decide) hjk))
    (WordHom.ext (lift_comp_eq_id hΦ D.obj_a hxu cι.toIsHomLift hr₀ (by decide) hιr))
    (WordHom.ext (lift_comp_eq hΦ hw htx hxu D.obj_a ca'.toIsHomLift hk₀ hb' hr₀
      (by decide) hk)) m

end DualData

end InfinityCat.DualWords
