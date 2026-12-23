import Canon.Lemmas.LanglandsTheory.Hecke.UniversalMerge
import Canon.Lemmas.LanglandsTheory.Hecke.ValueSquare

/-!
# Universal values from the parts under each position

Let a map of parts lie in squares, one for each position under the output of its target, whose
other sides go to parts under that position and keep the level.  If the values below are universal
and the changes of spaces of the squares satisfy base change of tensor products, the value on the
map is universal over the merge of the positions.  This is the step which makes universal values
of two composable operators compose.

## Main results

* `LanglandsTheory.Hecke.isUniversalValue_of_squares`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

/-- A lift of a map of pointed sets stays one after casting its codomain. -/
theorem isHomLift_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D} {R S S' : D}
    {φ : R ⟶ S} {a b : C} {f : a ⟶ b} (hf : P.IsHomLift φ f) (e : S = S') :
    P.IsHomLift (φ ≫ eqToHom e) f := by
  subst e
  simpa using hf

/-- Universality over the identity does not depend on the name of the codomain. -/
theorem isUniversalOver_comp_eqToHom {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
    {P : C ⥤ D} {Q : C' ⥤ D} {R : C' ⥤ C} {a b b' : D} {φ : a ⟶ b} {x : C} {y : C'}
    {θ : x ⟶ R.obj y} (e : b = b') (h : IsUniversalOver P Q R φ (𝟙 b) θ) :
    IsUniversalOver P Q R (φ ≫ eqToHom e) (𝟙 b') θ := by
  subst e
  simpa using h

/-- A functor over the base carries lifts to lifts. -/
theorem isHomLift_map {C C' D : Type*} [Category* C] [Category* C'] [Category* D] {P : C ⥤ D}
    {Q : C' ⥤ D} {R : C' ⥤ C} (hR : R ⋙ P = Q) {a b : D} {φ : a ⟶ b} {y y' : C'} {f : y ⟶ y'}
    (hf : Q.IsHomLift φ f) : P.IsHomLift φ (R.map f) := by
  subst hR
  subst_hom_lift (R ⋙ P) φ f
  exact IsHomLift.map P _

/-- Two arrows over one map out of a tuple agree if they do after the universal arrow to it. -/
theorem eq_of_factors {C C' : Type*} [Category* C] [Category* C'] {P : C ⥤ FinPtd.{w}}
    {R S T : FinPtd.{w}} {φ : R ⟶ S} {ρ : S ⟶ T} (L : C' ⥤ C) {x a d : C} {u : x ⟶ a}
    (hu : IsUniversalArrow P u) (hφ : P.IsHomLift φ u) {v A v' : C'} {f : v ⟶ A} {η : A ⟶ v'}
    {cp : v ⟶ v'} {cl : x ⟶ L.obj v} {pr : a ⟶ L.obj A} {τ : L.obj v' ⟶ d} {b : C} {θ : a ⟶ b}
    {cr : b ⟶ d} {θ₀ : x ⟶ b} (hl : P.IsHomLift ρ (θ ≫ cr))
    (hr : P.IsHomLift ρ (pr ≫ L.map η ≫ τ)) (hθ : u ≫ θ = θ₀) (hη : f ≫ η = cp)
    (hc : u ≫ pr = cl ≫ L.map f) (hsq : (cl ≫ L.map cp) ≫ τ = θ₀ ≫ cr) :
    θ ≫ cr = pr ≫ L.map η ≫ τ := by
  have := hu.isStronglyCocartesian hφ
  refine Functor.IsStronglyCocartesian.ext P φ u ρ ?_
  rw [← Category.assoc, hθ, ← hsq, ← hη, L.map_comp, ← Category.assoc, ← Category.assoc, hc]
  simp

/-- A component of an isomorphism of composite functors that lies over an identity lifts one. -/
theorem isHomLift_id_of_app {A C D T S : Type*} [Category* A] [Category* C] [Category* D]
    [Category* T] [Category* S] {F : A ⥤ C} {G : C ⥤ T} {F' : A ⥤ D} {G' : D ⥤ T} (P : T ⥤ S)
    (τ : F ⋙ G ≅ F' ⋙ G') (Z : A) (c : G.obj (F.obj Z) ⟶ G'.obj (F'.obj Z))
    (hc : c = τ.hom.app Z) (h : ∃ e, P.map (τ.hom.app Z) = eqToHom e) {r : S}
    (ha : P.obj (G.obj (F.obj Z)) = r) (hb : P.obj (G'.obj (F'.obj Z)) = r) :
    P.IsHomLift (𝟙 r) c := by
  obtain ⟨e, he⟩ := h
  subst hc
  refine IsHomLift.of_fac' _ _ _ ha hb (he.trans ?_)
  simp

section Changes

variable {B E K M : SSet.{w}} [Quasicategory B] [Quasicategory (B ⊗ NFin.{w})]
  {p : E ⟶ B ⊗ NFin.{w}} {k : K ⟶ B} {m : M ⟶ B} {n : ℕ} {hq : IsCoCartesianFamily p}
  {F : ChangeFamily k m n}

omit [Quasicategory B] in
/-- The isomorphism of a change lies over the identity of one point at objects over one point. -/
theorem ChangeFamily.isHomLift_iso (i : Fin n) (Z : Colour (sectionsIndex p (F.tgtBase i))) :
    (sectionsIndex p k).IsHomLift (𝟙 (FinPtd.of.{w} 1)) (F.compare hq.1 i Z.1) := by
  have := isEquivalence_sectionsFunctor_fst hq.1 k
  obtain ⟨e, he⟩ := map_factorsIso (sectionsFunctor p (fst K Δ[1]) rfl)
    (sectionsFunctor p (F.path i) (F.path_over i)) (sectionsFunctor_fst_ends p _)
    (F.path_comp_left p i) (F.path_comp_right p i) (sectionsIndex p k)
    ((sectionsFunctor_index p _ _).trans (sectionsFunctor_index p _ _).symm) _
    (F.iso_def hq.1 i) Z.1
  have h₁ : (sectionsIndex p k).obj ((sectionsFunctor p (F.left i) (F.left_over i)).obj
      ((sectionsFunctor p (F.push i) (F.push_over i)).obj Z.1)) = FinPtd.of.{w} 1 :=
    (Functor.congr_obj (sectionsFunctor_index p (F.left i) (F.left_over i)) _).trans
      ((Functor.congr_obj (sectionsFunctor_index p (F.push i) (F.push_over i)) Z.1).trans Z.2)
  have h₂ : (sectionsIndex p k).obj ((sectionsFunctor p F.base F.base_over).obj
      ((sectionsFunctor p (F.right i) (F.right_over i)).obj Z.1)) = FinPtd.of.{w} 1 :=
    (Functor.congr_obj (sectionsFunctor_index p F.base F.base_over) _).trans
      ((Functor.congr_obj (sectionsFunctor_index p (F.right i) (F.right_over i)) Z.1).trans Z.2)
  exact isHomLift_id_of_app (sectionsIndex p k) (F.iso hq.1 i) Z.1 (F.compare hq.1 i Z.1) rfl
    ⟨e, he⟩ h₁ h₂

/-- **Arrows from the changes of each index.** -/
theorem ChangeFamily.IsTensorBaseChange.isUniversalOver
    (hK : F.IsTensorBaseChange hq) {X₀ : FinPtd.{w}} {φ : X₀ ⟶ FinPtd.of.{w} n}
    {vx : SectionsHo p k} {vy : SectionsHo p m}
    (hx : (sectionsIndex p k).obj vx = X₀) (hy : (sectionsIndex p m).obj vy = FinPtd.of n)
    (θ₀ : vx ⟶ (sectionsFunctor p F.base F.base_over).obj vy)
    (hθ₀ : (sectionsIndex p k).IsHomLift φ θ₀) {Xl : Fin n → FinPtd.{w}}
    {vl : ∀ i, SectionsHo p (F.srcBase i)} {vr : ∀ i, SectionsHo p (F.tgtBase i)}
    (hl : ∀ i, (sectionsIndex p (F.srcBase i)).obj (vl i) = Xl i)
    (hr : ∀ i, (sectionsIndex p (F.tgtBase i)).obj (vr i) = FinPtd.of 1)
    {ψl : ∀ i, X₀ ⟶ Xl i} {χ : ∀ i, Xl i ⟶ FinPtd.of.{w} 1}
    (hφ : ∀ i, φ ≫ FinPtd.rho.{w} n i = ψl i ≫ χ i)
    (cl : ∀ i, vx ⟶ (sectionsFunctor p (F.left i) (F.left_over i)).obj (vl i))
    (hcl : ∀ i, (sectionsIndex p k).IsHomLift (ψl i) (cl i))
    (hclu : ∀ i, IsUniversalArrow (sectionsIndex p k) (cl i))
    (cp : ∀ i, vl i ⟶ (sectionsFunctor p (F.push i) (F.push_over i)).obj (vr i))
    (hcp : ∀ i, (sectionsIndex p (F.srcBase i)).IsHomLift (χ i) (cp i))
    (hcpu : ∀ i, IsUniversalOver (sectionsIndex p (F.srcBase i)) (sectionsIndex p (F.tgtBase i))
      (sectionsFunctor p (F.push i) (F.push_over i)) (χ i) (𝟙 _) (cp i))
    (cr : ∀ i, vy ⟶ (sectionsFunctor p (F.right i) (F.right_over i)).obj (vr i))
    (hcr : IsOperatorTuple (sectionsIndex p m) cr)
    (hsq : ∀ i, (cl i ≫ (sectionsFunctor p (F.left i) (F.left_over i)).map (cp i)) ≫
        F.compare hq.1 i (vr i) =
      θ₀ ≫ (sectionsFunctor p F.base F.base_over).map (cr i)) :
    IsUniversalOver (sectionsIndex p k) (sectionsIndex p m)
      (sectionsFunctor p F.base F.base_over) φ (FinPtd.fold n) θ₀ := by
  have hP := isOperatorCategory_sectionsIndex hq k
  -- the colour under each index and its universal arrow
  have hm := fun i => (isOperatorCategory_sectionsIndex hq (F.srcBase i)).exists_lift (vl i)
    (eqToHom (hl i) ≫ χ i)
  choose A₀ f hf using hm
  let A : ∀ i, Colour (sectionsIndex p (F.srcBase i)) := fun i =>
    ⟨A₀ i, have := (hf i).toIsHomLift
      IsHomLift.codomain_eq (sectionsIndex p (F.srcBase i)) (eqToHom (hl i) ≫ χ i) (f i)⟩
  have hfφ : ∀ i, (sectionsIndex p (F.srcBase i)).IsHomLift (χ i) (f i) := fun i => by
    have := (hf i).toIsHomLift
    refine IsHomLift.of_fac' _ _ _ (hl i) (A i).2 ?_
    rw [IsHomLift.fac' (sectionsIndex p (F.srcBase i)) (eqToHom (hl i) ≫ χ i) (f i)]
    simp
  have hfu : ∀ i, IsUniversalArrow (sectionsIndex p (F.srcBase i)) (f i) := fun i =>
    isUniversalArrow_of_isStronglyCocartesian (hf i)
  let Z : ∀ i, Colour (sectionsIndex p (F.tgtBase i)) := fun i => ⟨vr i, hr i⟩
  have hη : ∀ i, ∃ η : A₀ i ⟶ (sectionsFunctor p (F.push i) (F.push_over i)).obj (vr i),
      (sectionsIndex p (F.srcBase i)).IsHomLift (𝟙 (FinPtd.of.{w} 1)) η ∧
        f i ≫ η = cp i := fun i => by
    have := (hfu i).isStronglyCocartesian (hfφ i)
    have := hcp i
    exact (Functor.IsStronglyCocartesian.universal_property _ (χ i) (f i) (𝟙 _) (χ i)
      (Category.comp_id _).symm (cp i)).exists
  choose η hη hfη using hη
  have huniv : ∀ i, (colourFunctor (isOperatorCategory_sectionsIndex hq _)
      (isOperatorCategory_sectionsIndex hq _)
      (sectionsOperatorMap hq (F.push i) (F.push_over i))).IsUniversalArrowTo
        (M := A i) (N := Z i) ⟨η i, hη i⟩ := fun i => by
    refine isUniversalArrowTo_of_isUniversalOver (isOperatorCategory_sectionsIndex hq _)
      (isOperatorCategory_sectionsIndex hq _)
      (sectionsOperatorMap hq (F.push i) (F.push_over i))
      (X := A i) (Y := Z i) (hfu i) (hfφ i) ⟨η i, hη i⟩ ?_
    change IsUniversalOver _ _ _ _ _ (f i ≫ η i)
    rw [hfη i]
    exact hcpu i
  -- the tuple of the colours and the universal arrow to it
  obtain ⟨a, pr, ha, hpr⟩ := hP.exists_tuple
    (fun i => (sectionsFunctor p (F.left i) (F.left_over i)).obj (A i).1)
    fun i => ((sectionsOperatorMap hq (F.left i) (F.left_over i)).colour (A i)).2
  let c : ∀ i, vx ⟶ (sectionsFunctor p (F.left i) (F.left_over i)).obj (A i).1 := fun i =>
    cl i ≫ (sectionsFunctor p (F.left i) (F.left_over i)).map (f i)
  have hc : ∀ i, (sectionsIndex p k).IsHomLift (φ ≫ FinPtd.rho.{w} n i) (c i) := fun i => by
    have := hcl i
    have h₂ := isHomLift_map (sectionsFunctor_index p (F.left i) (F.left_over i)) (hfφ i)
    rw [hφ i]
    infer_instance
  obtain ⟨u, ⟨hu, hcu⟩, -⟩ := hP.existsUnique_components pr ha hpr vx (eqToHom hx ≫ φ) c
    fun i => by
      have := hc i
      refine IsHomLift.of_fac' _ _ _ rfl (hpr.obj_member i) ?_
      rw [IsHomLift.fac' (sectionsIndex p k) (φ ≫ FinPtd.rho.{w} n i) (c i)]
      simp
  have huφ : (sectionsIndex p k).IsHomLift φ u := by
    refine IsHomLift.of_fac' _ _ _ hx ha ?_
    rw [IsHomLift.fac' (sectionsIndex p k) (eqToHom hx ≫ φ) u]
    simp
  have huu : IsUniversalArrow (sectionsIndex p k) u :=
    hpr.isUniversalArrow_of_components hP ha u fun i => by
      rw [hcu i]
      exact (hclu i).comp
        ((sectionsOperatorMap hq (F.left i) (F.left_over i)).preservesUniversal _ (hfu i))
  -- the arrow between the tuples
  obtain ⟨θ, ⟨hθ, hθu⟩, -⟩ := by
    have := huu.isStronglyCocartesian huφ
    exact Functor.IsStronglyCocartesian.universal_property (sectionsIndex p k) φ u
      (𝟙 _) φ (Category.comp_id _).symm θ₀
  have key := hK A Z (fun i => ⟨η i, hη i⟩) huniv a pr vy cr ha hpr hy hcr θ hθ fun i => by
    have h₀ := hθ
    have h₁ := (hpr i).toIsHomLift
    have hiso := F.isHomLift_iso (hq := hq) i (Z i)
    have h₂ : (sectionsIndex p k).IsHomLift (𝟙 (FinPtd.of.{w} 1))
        ((sectionsFunctor p (F.left i) (F.left_over i)).map (η i)) :=
      isHomLift_map (sectionsFunctor_index p (F.left i) (F.left_over i)) (hη i)
    have hR := isHomLift_map (sectionsFunctor_index p F.base F.base_over) (hcr i).toIsHomLift
    have hl : (sectionsIndex p k).IsHomLift (FinPtd.rho.{w} n i)
        (θ ≫ (sectionsFunctor p F.base F.base_over).map (cr i)) := by
      rw [← Category.id_comp (FinPtd.rho.{w} n i)]
      infer_instance
    have hr : (sectionsIndex p k).IsHomLift (FinPtd.rho.{w} n i)
        (pr i ≫ (sectionsFunctor p (F.left i) (F.left_over i)).map (η i) ≫
          F.compare hq.1 i (Z i).1) := by
      rw [← Category.comp_id (FinPtd.rho.{w} n i), ← Category.comp_id (𝟙 (FinPtd.of.{w} 1))]
      infer_instance
    exact eq_of_factors (sectionsFunctor p (F.left i) (F.left_over i)) huu huφ hl hr hθu (hfη i)
      (hcu i) (hsq i)
  have h := isUniversalOver_comp_of_isUniversalArrow (sectionsFunctor_index p F.base F.base_over)
    huu huφ hθ key
  rw [hθu, Category.comp_id] at h
  exact h

end Changes

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {l : ℕ} {σ : ComposableArrows O l}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s) {x y : SubOperation π σ}

/-- The value at a part lies over its positions. -/
theorem index_valueObj (hW : leftFibrations (lift ω β)) (x : SubOperation π σ) :
    (PartSections.index ω β p x).obj (valueObj hs x) = (SubOperation.toFinPtd σ).obj x :=
  have h := (exists_partTransport hW (𝟙 x)).some
  have := h.isHomLift_valueHom hs
  IsHomLift.domain_eq (PartSections.index ω β p x) ((SubOperation.toFinPtd σ).map (𝟙 x))
    (h.valueHom hs)

/-- **Universal values from the parts under each position.** -/
theorem isUniversalValue_of_squares [Quasicategory B] [Quasicategory (B ⊗ NFin.{w})]
    (hq : IsCoCartesianFamily p) (hW : leftFibrations (lift ω β)) {f : x ⟶ y}
    {T : PartTransport ω β f} (S : Fin y.leaves.card → PartSquare T)
    (hleft : ∀ i, x.level = (S i).left.level) (hright : ∀ i, y.level = (S i).right.level)
    (hone : ∀ i, (SubOperation.toFinPtd σ).obj (S i).right = FinPtd.of.{w} 1)
    (hrho : ∀ i, (SubOperation.toFinPtd σ).map (S i).toRight ≫ eqToHom (hone i) =
      FinPtd.rho.{w} y.leaves.card i)
    (hval : ∀ i, IsUniversalValue hs (S i).push (𝟙 _))
    (hK : (partsChange T S).IsTensorBaseChange hq) :
    IsUniversalValue hs f (FinPtd.fold y.leaves.card) := by
  refine ⟨T, hK.isUniversalOver (φ := (SubOperation.toFinPtd σ).map f) (index_valueObj hs hW x)
    (index_valueObj hs hW y) (T.valueHom hs) (T.isHomLift_valueHom hs)
    (vl := fun i => valueObj hs (S i).left) (vr := fun i => valueObj hs (S i).right)
    (fun i => index_valueObj hs hW (S i).left)
    (fun i => (index_valueObj hs hW (S i).right).trans (hone i))
    (ψl := fun i => (SubOperation.toFinPtd σ).map (S i).toLeft)
    (χ := fun i => (SubOperation.toFinPtd σ).map (S i).push ≫ eqToHom (hone i))
    (fun i => ?_) (fun i => (S i).leftTransport.valueHom hs)
    (fun i => (S i).leftTransport.isHomLift_valueHom hs)
    (fun i => (S i).leftTransport.isUniversalArrow_valueHom_of_level_eq hq hs (hleft i))
    (fun i => (S i).pushTransport.valueHom hs)
    (fun i => isHomLift_comp_eqToHom ((S i).pushTransport.isHomLift_valueHom hs) (hone i))
    (fun i => isUniversalOver_comp_eqToHom (hone i)
      ((hval i).forall_transport hs hq.1 hW (S i).pushTransport))
    (fun i => (S i).rightTransport.valueHom hs) (fun i => ?_)
    fun i => valueHom_square S hq.1 hs i⟩
  · rw [← hrho i]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ eqToHom (hone i)) ((Functor.map_comp _ _ _).symm.trans
        ((congrArg _ (S i).comm.symm).trans (Functor.map_comp _ _ _))))).trans
      (Category.assoc _ _ _)
  · refine ((S i).rightTransport.isUniversalArrow_valueHom_of_level_eq hq hs
      (hright i)).isStronglyCocartesian ?_
    rw [← hrho i]
    exact isHomLift_comp_eqToHom ((S i).rightTransport.isHomLift_valueHom hs) (hone i)

end LanglandsTheory.Hecke
