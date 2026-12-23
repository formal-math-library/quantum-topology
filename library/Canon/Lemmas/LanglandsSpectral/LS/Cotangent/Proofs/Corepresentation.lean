import Canon.Lemmas.InfinityCat.Proofs.LocalisedCorepresentation
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComplexComparison
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FormalResolution
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.ComplexArrows
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.LoopsModelComplexes
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.TripleFamily

/-!
# Corepresentation of a linear deformation functor

A linear deformation functor with the modules `L₋`, `L₀`, `L₁` has a loops model that receives a
map from the arrows out of the complex of these three modules without differential, which is a
weak equivalence over the normalised chains of every simplicial module.

## Main results

* `LanglandsSpectral.exists_map_complexArrows`: maps out of the arrows from a point.
* `LanglandsSpectral.IsLinearDeformationFunctor.exists_corepresentation`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {X : Over (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})}

/-- **A component of a left fibration local over complexes extends to a map out of the arrows.** -/
theorem exists_map_complexArrows (hK : IsField (K : Type u)) (hX : IsLocalOverComplexes X)
    {L : ChainComplex (ModuleCat.{u} K) ℤ} (z : (objectFibre (complexArrows L) L) _⦋0⦌)
    (hz : (pullback.fst _ _ : _ ⟶ underVertex (complexVertex L)).app _
        ((pullback.fst _ _ : _ ⟶ (complexArrows L).left).app _ z) =
      underVertex.idVertex (complexVertex L))
    (u : (componentsFunctor hX.leftFibration).obj L) :
    ∃ g : complexArrows L ⟶ X,
      (componentsMap (leftFibrations_complexArrows L) hX.leftFibration g).app L (π₀.mk z) = u := by
  obtain ⟨y, rfl⟩ := π₀.mk_surjective u
  let c := objectVertex L
  let y' : X.left _⦋0⦌ := (pullback.fst _ _ : _ ⟶ X.left).app _ y
  have key : ∀ (a : (dgNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1}) _⦋0⦌)
      (_ : (toComplexes K).app _ c = a)
      (w : (pullback (underVertex.forget a) (toComplexes K) : SSet.{u + 1}) _⦋0⦌),
      (pullback.fst _ _ : _ ⟶ underVertex a).app _ w = underVertex.idVertex a →
      (pullback.snd (underVertex.forget a) (toComplexes K)).app _ w = c →
      ∃ g : pullback (underVertex.forget a) (toComplexes K) ⟶ X.left,
        g ≫ X.hom = pullback.snd _ _ ∧ ∃ e : X.left _⦋1⦌, X.left.δ 1 e = y' ∧
          X.left.δ 0 e = g.app _ w ∧
          X.hom.app _ e = (nerve (ChainComplex (ModuleCat.{u} K) ℤ)).σ 0 c := by
    rintro a rfl w hw₁ hw₂
    refine exists_map_of_isLocalizationAt (isLocalizationAt_toComplexes hK)
      (surjective_toComplexes K) hX.leftFibration (fun σ hσ F hF => ?_) c y' (hom_app_fst y) w hw₁
      hw₂
    obtain ⟨E, E', f, rfl⟩ := ComposableArrows.mk₁_surjective σ
    exact isEquivalence_of_isAssociatedFunctor hX.leftFibration
      (Edge.mk' (nerve.edgeMk f).edge) (hX.inverts f hσ) hF
  obtain ⟨g, hg, e, h₁, h₀, he⟩ := key _ (toComplexes_app_objectVertex L)
    ((pullback.fst _ _ : _ ⟶ (complexArrows L).left).app _ z) hz (hom_app_fst z)
  let g' : complexArrows L ⟶ X := Over.homMk g hg
  refine ⟨g', (componentsMap_app_mk _ _ g' L z).trans ?_⟩
  have ht : Transports (edgeClass (Edge.id c)) y ((overFibreMap g' c).app _ z) :=
    Transports.of_edge _ (Edge.mk e h₁ (h₀.trans (fst_app_overFibreMap g' z).symm)) he
  exact ((transports_id_iff hX.leftFibration).1
    ((SSet.Truncated.HomotopyCategory.homMk_id _ : edgeClass (Edge.id c) = 𝟙 _) ▸ ht)).symm

/-- A map out of the arrows is bijective on components where the images of one component are. -/
theorem bijective_mapπ₀_of_generator (hX : leftFibrations X.hom)
    {L : ChainComplex (ModuleCat.{u} K) ℤ} (g : complexArrows L ⟶ X)
    {T : ModuleCat.{u} K ⥤ ChainComplex (ModuleCat.{u} K) ℤ} {M : ModuleCat.{u} K}
    (p : L ⟶ T.obj M) (hfac : ∀ A (χ : L ⟶ T.obj A), ∃ f : M ⟶ A, χ = p ≫ T.map f)
    (z : (componentsFunctor (leftFibrations_complexArrows L)).obj L)
    (hz : ∀ E c, ∃ χ : L ⟶ E, (componentsFunctor (leftFibrations_complexArrows L)).map χ z = c)
    (hgen : ∀ V, Function.Bijective fun f : M ⟶ V => (componentsFunctor hX).map (T.map f)
      ((componentsFunctor hX).map p
        ((componentsMap (leftFibrations_complexArrows L) hX g).app L z)))
    (A : ModuleCat.{u} K) :
    Function.Bijective (mapπ₀ (overFibreMap g (objectVertex (T.obj A)))) := by
  let ν := componentsMap (leftFibrations_complexArrows L) hX g
  have key : ∀ f : M ⟶ A, ν.app (T.obj A)
      ((componentsFunctor (leftFibrations_complexArrows L)).map (p ≫ T.map f) z) =
        (componentsFunctor hX).map (T.map f)
          ((componentsFunctor hX).map p (ν.app L z)) := fun f => by
    rw [NatTrans.naturality_apply, Functor.map_comp_apply]
  refine ⟨fun c c' h => ?_, fun y => ?_⟩
  · obtain ⟨χ, rfl⟩ := hz _ c
    obtain ⟨χ', rfl⟩ := hz _ c'
    obtain ⟨f, rfl⟩ := hfac A χ
    obtain ⟨f', rfl⟩ := hfac A χ'
    rw [(hgen A).1 ((key f).symm.trans (h.trans (key f')))]
  · obtain ⟨f, rfl⟩ := (hgen A).2 y
    exact ⟨(componentsFunctor (leftFibrations_complexArrows L)).map (p ≫ T.map f) z, key f⟩

/-- A complex of vector spaces without differential consists of projective modules. -/
theorem projective_zeroDiffComplex (hK : IsField (K : Type u)) (V : ℤ → ModuleCat.{u} K) (i : ℤ) :
    Projective ((zeroDiffComplex V).X i) := by
  let := hK.toField
  exact (IsProjective.iff_projective (R := K) (zeroDiffComplex V |>.X i)).1 inferInstance

variable (Lm L₀ L₁ : ModuleCat.{u} K)

/-- The triple vanishes below degree minus one. -/
theorem isZero_tripleFamily_of_lt (i : ℤ) (hi : i < -1) :
    IsZero ((zeroDiffComplex (tripleFamily Lm L₀ L₁)).X i) := by
  match i, hi with
  | Int.negSucc 0, hi => exact absurd hi (by decide)
  | Int.negSucc (n + 1), _ =>
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1})
  | Int.ofNat n, hi => exact absurd hi (by simp)

/-- Maps from the triple to a module in degree minus one come from its term there. -/
theorem exists_eq_tripleToNegOne_comp {A : ModuleCat.{u} K}
    (χ : zeroDiffComplex (tripleFamily Lm L₀ L₁) ⟶ negOneComplexes.obj A) :
    ∃ f : Lm ⟶ A, χ = formalMap (tripleToNegOne Lm L₀ L₁) ≫ negOneComplexes.map f := by
  refine ⟨χ.f (Int.negSucc 0), HomologicalComplex.hom_ext _ _ fun n => ?_⟩
  match n with
  | Int.negSucc 0 => exact (Category.id_comp _).symm
  | Int.ofNat _ =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  | Int.negSucc (_ + 1) =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)

/-- Maps from the triple to a module in degree zero come from its term there. -/
theorem exists_eq_tripleToZero_comp {A : ModuleCat.{u} K}
    (χ : zeroDiffComplex (tripleFamily Lm L₀ L₁) ⟶ zeroComplexes.obj A) :
    ∃ f : L₀ ⟶ A, χ = (formalMap (tripleToTail Lm L₀ L₁) ≫
      formalMap (connectiveMap (headMap (pairSequence L₀ L₁)))) ≫ zeroComplexes.map f := by
  refine ⟨χ.f (Int.ofNat 0), HomologicalComplex.hom_ext _ _ fun n => ?_⟩
  match n with
  | Int.ofNat 0 => exact (((Category.assoc _ _ _).trans (Category.id_comp _)).trans
      (Category.id_comp _)).symm
  | Int.ofNat (_ + 1) =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  | Int.negSucc _ =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)

/-- Maps from the triple to a module in degree one come from its term there. -/
theorem exists_eq_tripleToOne_comp {A : ModuleCat.{u} K}
    (χ : zeroDiffComplex (tripleFamily Lm L₀ L₁) ⟶ oneComplexes.obj A) :
    ∃ f : L₁ ⟶ A, χ = (formalMap (tripleToTail Lm L₀ L₁) ≫
      formalMap (connectiveMap (restMap (pairSequence L₀ L₁))) ≫
      formalMap (connectiveMap (prependMap (headMap fun i => pairSequence L₀ L₁ (i + 1))))) ≫
        oneComplexes.map f := by
  refine ⟨χ.f (Int.ofNat 1), HomologicalComplex.hom_ext _ _ fun n => ?_⟩
  match n with
  | Int.ofNat 1 => exact (((Category.assoc _ _ _).trans (Category.id_comp _)).trans
      (((Category.assoc _ _ _).trans (Category.id_comp _)).trans (Category.id_comp _))).symm
  | Int.ofNat 0 =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  | Int.ofNat (_ + 2) =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  | Int.negSucc _ =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)

/-- There are no maps but zero from the triple to a complex above degree one. -/
theorem eq_zero_of_high (V : ℕ → ModuleCat.{u} K)
    (χ : zeroDiffComplex (tripleFamily Lm L₀ L₁) ⟶
      zeroDiffComplex (connectiveFamily (prependFamily (prependFamily V)))) : χ = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  match n with
  | Int.ofNat 0 =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  | Int.ofNat 1 =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  | Int.ofNat (_ + 2) =>
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1})).eq_of_src _ _
  | Int.negSucc _ =>
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)

/-- In any two degrees one above the other the triple or a module in degree minus one vanishes. -/
theorem isZero_or_isZero_negOne (A : ModuleCat.{u} K) (i j : ℤ) (hij : i < j) :
    IsZero ((zeroDiffComplex (tripleFamily Lm L₀ L₁)).X i) ∨
      IsZero ((negOneComplexes.obj A).X j) := by
  rcases lt_or_ge i (-1) with hi | hi
  · exact Or.inl (isZero_tripleFamily_of_lt Lm L₀ L₁ i hi)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = Int.ofNat n := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    exact Or.inr (ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1}))

/-- **A component over each of the three modules gives one over the triple.** -/
theorem IsLocalOverComplexes.exists_component_triple (hX : IsLocalOverComplexes X)
    (um : (componentsFunctor hX.leftFibration).obj (negOneComplexes.obj Lm))
    (u₀ : (componentsFunctor hX.leftFibration).obj (zeroComplexes.obj L₀))
    (u₁ : (componentsFunctor hX.leftFibration).obj (oneComplexes.obj L₁)) :
    ∃ u : (componentsFunctor hX.leftFibration).obj (zeroDiffComplex (tripleFamily Lm L₀ L₁)),
      (componentsFunctor hX.leftFibration).map (formalMap (tripleToNegOne Lm L₀ L₁)) u = um ∧
      (componentsFunctor hX.leftFibration).map (formalMap (tripleToTail Lm L₀ L₁) ≫
        formalMap (connectiveMap (headMap (pairSequence L₀ L₁)))) u = u₀ ∧
      (componentsFunctor hX.leftFibration).map (formalMap (tripleToTail Lm L₀ L₁) ≫
        formalMap (connectiveMap (restMap (pairSequence L₀ L₁))) ≫
        formalMap (connectiveMap (prependMap (headMap fun i => pairSequence L₀ L₁ (i + 1))))) u =
          u₁ := by
  let C := componentsFunctor hX.leftFibration
  let V := pairSequence L₀ L₁
  let V' := fun i => V (i + 1)
  let w := C.map (0 : negOneComplexes.obj Lm ⟶
    zeroDiffComplex (connectiveFamily (prependFamily (prependFamily fun i => V' (i + 1))))) um
  obtain ⟨b, hb⟩ := (hX.bijective_map_splitSquare (connectiveMap (prependMap (headMap V')))
    (connectiveMap (prependMap (restMap V'))) (bijective_connectiveMap _ _
      (bijective_prependMap _ _ (bijective_headMap_restMap V')))).2 (u₁, w)
  obtain ⟨a, ha⟩ := (hX.bijective_map_splitSquare (connectiveMap (headMap V))
    (connectiveMap (restMap V)) (bijective_connectiveMap _ _ (bijective_headMap_restMap V))).2
      (u₀, b)
  obtain ⟨u, hu⟩ := (hX.bijective_map_splitSquare (tripleToNegOne Lm L₀ L₁)
    (tripleToTail Lm L₀ L₁) (bijective_tripleToNegOne_tripleToTail Lm L₀ L₁)).2 (um, a)
  have e₁ : C.map (formalMap (tripleToNegOne Lm L₀ L₁)) u = um := congrArg Prod.fst hu
  have e₂ : C.map (formalMap (tripleToTail Lm L₀ L₁)) u = a := congrArg Prod.snd hu
  have e₃ : C.map (formalMap (connectiveMap (headMap V))) a = u₀ := congrArg Prod.fst ha
  have e₄ : C.map (formalMap (connectiveMap (restMap V))) a = b := congrArg Prod.snd ha
  have e₅ : C.map (formalMap (connectiveMap (prependMap (headMap V')))) b = u₁ :=
    congrArg Prod.fst hb
  refine ⟨u, e₁, ?_, ?_⟩
  · rw [Functor.map_comp_apply]
    exact (congrArg (C.map _) e₂).trans e₃
  · rw [Functor.map_comp_apply, Functor.map_comp_apply]
    exact (congrArg (C.map _) ((congrArg (C.map _) e₂).trans e₄)).trans e₅

variable {Lm L₀ L₁}
  {D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
  (h : IsLinearDeformationFunctor D Lm L₀ L₁)

include h

/-- The arrows out of the triple map to the loops model bijectively on components over a module
in each of the three degrees. -/
theorem IsLinearDeformationFunctor.exists_map_bijective_components (hK : IsField (K : Type u))
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    ∃ g : complexArrows (zeroDiffComplex (tripleFamily Lm L₀ L₁)) ⟶ loopsModel s,
      ∀ A : ModuleCat.{u} K,
        Function.Bijective (mapπ₀ (overFibreMap g (objectVertex (negOneComplexes.obj A)))) ∧
        Function.Bijective (mapπ₀ (overFibreMap g (objectVertex (zeroComplexes.obj A)))) ∧
        Function.Bijective (mapπ₀ (overFibreMap g (objectVertex (oneComplexes.obj A)))) := by
  have hX := h.isLocalOverModules.isLocalOverComplexes_loopsModel s
  obtain ⟨um, hum⟩ := h.exists_generator_negOne s
  obtain ⟨u₀, hu₀⟩ := h.exists_generator_zero s
  obtain ⟨u₁, hu₁⟩ := h.exists_generator_one s
  obtain ⟨u, hm, h₀, h₁⟩ := hX.exists_component_triple Lm L₀ L₁ um u₀ u₁
  obtain ⟨z₀, hz₀⟩ := exists_identityPoint (zeroDiffComplex (tripleFamily Lm L₀ L₁))
  obtain ⟨g, hg⟩ := exists_map_complexArrows hK hX z₀ hz₀ u
  let C := componentsFunctor hX.leftFibration
  have gen := exists_map_identityPoint_eq _ z₀ hz₀
  refine ⟨g, fun A => ⟨?_, ?_, ?_⟩⟩
  · exact bijective_mapπ₀_of_generator hX.leftFibration g (T := negOneComplexes) _
      (fun A => exists_eq_tripleToNegOne_comp Lm L₀ L₁) (π₀.mk z₀) gen (fun B =>
        (congrArg (fun w => Function.Bijective fun f => C.map (negOneComplexes.map f) w)
          ((congrArg (C.map _) hg).trans hm)).mpr (hum B)) A
  · exact bijective_mapπ₀_of_generator hX.leftFibration g (T := zeroComplexes) _
      (fun A => exists_eq_tripleToZero_comp Lm L₀ L₁) (π₀.mk z₀) gen (fun B =>
        (congrArg (fun w => Function.Bijective fun f => C.map (zeroComplexes.map f) w)
          ((congrArg (C.map _) hg).trans h₀)).mpr (hu₀ B)) A
  · exact bijective_mapπ₀_of_generator hX.leftFibration g (T := oneComplexes) _
      (fun A => exists_eq_tripleToOne_comp Lm L₀ L₁) (π₀.mk z₀) gen (fun B =>
        (congrArg (fun w => Function.Bijective fun f => C.map (oneComplexes.map f) w)
          ((congrArg (C.map _) hg).trans h₁)).mpr (hu₁ B)) A

/-- **The loops model is corepresented by the complex of the three modules.** -/
theorem IsLinearDeformationFunctor.exists_corepresentation (hK : IsField (K : Type u))
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    ∃ g : complexArrows (zeroDiffComplex (tripleFamily Lm L₀ L₁)) ⟶ loopsModel s,
      ∀ M, HigherCat.IsWeakEquivalence
        (overFibreMap g (objectVertex ((normalisedChains K).obj M))) := by
  let L := zeroDiffComplex (tripleFamily Lm L₀ L₁)
  have hX := h.isLocalOverModules.isLocalOverComplexes_loopsModel s
  have hW : IsLocalOverComplexes (complexArrows L) := isLocalOverComplexes_complexArrows hK
    (projective_zeroDiffComplex hK _) (isZero_tripleFamily_of_lt Lm L₀ L₁)
  let W := componentsFunctor (leftFibrations_complexArrows L)
  obtain ⟨g, hg⟩ := h.exists_map_bijective_components hK s
  obtain ⟨z₀, hz₀⟩ := exists_identityPoint L
  refine ⟨g, fun M => ?_⟩
  have gen := exists_map_identityPoint_eq L z₀ hz₀
  have bhigh : ∀ U : ℕ → ModuleCat.{u} K, Function.Bijective (mapπ₀ (overFibreMap g
      (objectVertex (zeroDiffComplex (connectiveFamily (prependFamily (prependFamily U))))))) :=
    fun U => by
    have := h.subsingleton_loopsModel_high s U
    refine ⟨fun c c' _ => ?_, fun y => ⟨W.map 0 (π₀.mk z₀), Subsingleton.elim _ _⟩⟩
    obtain ⟨χ, rfl⟩ := gen _ c
    obtain ⟨χ', rfl⟩ := gen _ c'
    rw [eq_zero_of_high Lm L₀ L₁ U χ, eq_zero_of_high Lm L₀ L₁ U χ']
  have hconn : ∀ U : ℕ → ModuleCat.{u} K, Function.Bijective
      (mapπ₀ (overFibreMap g (objectVertex (zeroDiffComplex (connectiveFamily U))))) := fun U => by
    let U' := fun i => U (i + 1)
    refine hW.bijective_mapπ₀_of_split hX g (connectiveMap (headMap U)) (connectiveMap (restMap U))
      (bijective_connectiveMap _ _ (bijective_headMap_restMap U)) (hg (U 0)).2.1 ?_
    exact hW.bijective_mapπ₀_of_split hX g (connectiveMap (prependMap (headMap U')))
      (connectiveMap (prependMap (restMap U')))
      (bijective_connectiveMap _ _ (bijective_prependMap _ _ (bijective_headMap_restMap U')))
      (hg (U' 0)).2.2 (bhigh fun i => U' (i + 1))
  have hneg : ∀ A : ModuleCat.{u} K, HigherCat.IsWeakEquivalence
      (overFibreMap g (objectVertex (zeroDiffComplex (negOneFamily A)))) := fun A => by
    have := kanComplex_fibre_of_leftFibration hW.leftFibration
      (objectVertex (zeroDiffComplex (negOneFamily A)))
    have := kanComplex_fibre_of_leftFibration hX.leftFibration
      (objectVertex (zeroDiffComplex (negOneFamily A)))
    refine HigherCat.isWeakEquivalence_of_bijective_mapπ₀_of_loops _ (hg A).1 fun x => ?_
    exact HigherCat.IsWeakEquivalence.of_comp_right
      (h.isWeakEquivalence_toUnit_loops_negOne s A _)
      ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
        (isWeakEquivalence_toUnit_loops_complexArrows (isZero_or_isZero_negOne Lm L₀ L₁ A) x))
  obtain ⟨U, f, hf⟩ := exists_quasiIso_connectiveFamily hK ((normalisedChains K).obj M) fun n =>
    HomologicalComplex.isZero_extend_X _ natDegrees (Int.negSucc n) fun j hj =>
      nomatch (hj : Int.ofNat j = Int.negSucc n)
  exact hW.isWeakEquivalence_overFibreMap_of_quasiIso hX g hneg hconn
    (h.subsingleton_loopsModel_high s) f hf

end LanglandsSpectral

end
