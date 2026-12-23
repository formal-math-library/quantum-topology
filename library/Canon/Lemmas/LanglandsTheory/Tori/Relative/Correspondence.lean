import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Correspondences that are equivalences

A correspondence between `C` and `D` is a pair of functors `q : C ⥤ P` and `p : D ⥤ P`, the
latter with a right adjoint `p'`; its functor is `q ⋙ p'`.  An arrow `θ : p Z ⟶ q N` is universal
to `q` exactly when its transpose is universal to `q ⋙ p'`, and couniversal to `p` when the
transpose is invertible.  So the functor is an equivalence when universal arrows exist and agree
with the couniversal ones, and this agreement is local for jointly conservative restrictions that
keep both kinds of arrows.  It is also an equivalence when it is a left adjoint and arrows of both
kinds at once exist at detecting objects.

## Main results

* `LanglandsTheory.isEquivalence_of_universal_iff`: the criterion.
* `LanglandsTheory.universal_iff_isIso_of_restrictions`: the agreement is local.
* `LanglandsTheory.isEquivalence_of_detecting_arrows`: the criterion on detecting objects.
-/

universe w

open CategoryTheory

namespace LanglandsTheory

variable {C D P : Type*} [Category* C] [Category* D] [Category* P] {q : C ⥤ P} {p : D ⥤ P}
  {p' : P ⥤ D} (adj : p ⊣ p')

/-- An arrow is universal exactly when its transpose is universal to the functor of the
correspondence. -/
theorem isUniversalArrowTo_homEquiv_iff {Z : D} {N : C} (θ : p.obj Z ⟶ q.obj N) :
    (q ⋙ p').IsUniversalArrowTo (adj.homEquiv _ _ θ) ↔ q.IsUniversalArrowTo θ := by
  refine forall_congr' fun W => ?_
  have h : (fun φ : N ⟶ W => adj.homEquiv _ _ θ ≫ (q ⋙ p').map φ) =
      (adj.homEquiv Z (q.obj W)) ∘ fun φ => θ ≫ q.map φ :=
    funext fun φ => (adj.homEquiv_naturality_right θ (q.map φ)).symm
  rw [h, Equiv.comp_bijective]

/-- The transpose of an arrow out of a value of a left adjoint is invertible exactly when the
arrow is couniversal. -/
theorem isIso_homEquiv_iff_bijective {Z : D} {X : P} (θ : p.obj Z ⟶ X) :
    IsIso (adj.homEquiv _ _ θ) ↔
      ∀ N, Function.Bijective fun φ : N ⟶ Z => p.map φ ≫ θ := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun N => ?_
  have h : (fun φ : N ⟶ Z => φ ≫ adj.homEquiv _ _ θ) =
      (adj.homEquiv N X) ∘ fun φ => p.map φ ≫ θ :=
    funext fun φ => (adj.homEquiv_naturality_left φ θ).symm
  rw [h, Equiv.comp_bijective]

include adj in
/-- An arrow bijective on maps out of all values of a left adjoint is invertible when the right
adjoint reflects isomorphisms. -/
theorem isIso_of_bijective_comp [p'.ReflectsIsomorphisms] {X Y : P} (f : X ⟶ Y)
    (h : ∀ Z, Function.Bijective fun g : p.obj Z ⟶ X => g ≫ f) : IsIso f := by
  have : IsIso (p'.map f) := (isIso_iff_yoneda_map_bijective _).2 fun Z => by
    have he : (fun g : Z ⟶ p'.obj X => g ≫ p'.map f) =
        adj.homEquiv Z Y ∘ (fun g => g ≫ f) ∘ (adj.homEquiv Z X).symm := by
      funext g
      simp [adj.homEquiv_naturality_right]
    rw [he]
    exact (adj.homEquiv Z Y).bijective.comp ((h Z).comp (adj.homEquiv Z X).symm.bijective)
  exact isIso_of_reflects_iso f p'

/-- Bijectivity on maps out of an object passes to isomorphic objects. -/
theorem bijective_comp_of_iso {A : Type*} [Category* A] {G G' X Y : A} (e : G' ≅ G) (f : X ⟶ Y)
    (h : Function.Bijective fun g : G' ⟶ X => g ≫ f) :
    Function.Bijective fun g : G ⟶ X => g ≫ f := by
  have he : (fun g : G ⟶ X => g ≫ f) = e.homFromEquiv ∘ (fun g => g ≫ f) ∘ e.homFromEquiv.symm := by
    funext g
    simp [Iso.homFromEquiv_apply, Iso.homFromEquiv_symm_apply]
  rw [he]
  exact e.homFromEquiv.bijective.comp (h.comp e.homFromEquiv.symm.bijective)

/-- An isomorphism onto a value of a fully faithful functor is a universal arrow. -/
theorem isUniversalArrowTo_of_isIso {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) [F.Full]
    [F.Faithful] {M : B} {N : A} (e : M ⟶ F.obj N) [IsIso e] : F.IsUniversalArrowTo e := by
  intro W
  exact (asIso e).homFromEquiv.symm.bijective.comp ⟨F.map_injective, F.map_surjective⟩

/-- For a correspondence with an equivalence as its functor universal and couniversal arrows
agree. -/
theorem universal_iff_isIso_of_isEquivalence [(q ⋙ p').IsEquivalence] {Z : D} {N : C}
    (θ : p.obj Z ⟶ q.obj N) : q.IsUniversalArrowTo θ ↔ IsIso (adj.homEquiv _ _ θ) := by
  let E := (q ⋙ p').asEquivalence.symm.toAdjunction
  rw [← isUniversalArrowTo_homEquiv_iff adj θ]
  refine ⟨fun h => ?_, fun _ => ?_⟩
  · have hx : IsIso ((E.homEquiv _ _).symm (adj.homEquiv _ _ θ)) :=
      (E.isUniversalArrowTo_iff _).1 h
    have hu : IsIso (E.unit.app Z) := by dsimp [E]; infer_instance
    rw [← (E.homEquiv _ _).apply_symm_apply (adj.homEquiv _ _ θ), E.homEquiv_unit]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hu (Functor.map_isIso _ _)
  · exact isUniversalArrowTo_of_isIso _ _

include adj in
/-- For a correspondence with an equivalence as its functor universal arrows exist. -/
theorem exists_universal_of_isEquivalence [(q ⋙ p').IsEquivalence] (Z : D) :
    ∃ (N : C) (θ : p.obj Z ⟶ q.obj N), q.IsUniversalArrowTo θ :=
  ⟨_, _, (universal_iff_isIso_of_isEquivalence adj
    ((adj.homEquiv Z _).symm ((q ⋙ p').objObjPreimageIso Z).inv)).2
      (by rw [Equiv.apply_symm_apply]; infer_instance)⟩

/-- **The functor of a correspondence is an equivalence** when every object has a universal arrow
and these are the arrows with invertible transpose. -/
theorem isEquivalence_of_universal_iff
    (hex : ∀ Z : D, ∃ (N : C) (θ : p.obj Z ⟶ q.obj N), q.IsUniversalArrowTo θ)
    (hiff : ∀ (Z : D) (N : C) (θ : p.obj Z ⟶ q.obj N),
      q.IsUniversalArrowTo θ ↔ IsIso (adj.homEquiv _ _ θ)) :
    (q ⋙ p').IsEquivalence := by
  have hmap : ∀ N W : C, Function.Bijective fun φ : N ⟶ W => (q ⋙ p').map φ := fun N W => by
    have h : IsIso (adj.homEquiv _ _ (adj.counit.app (q.obj N))) := by
      rw [adj.homEquiv_unit, adj.right_triangle_components]
      infer_instance
    have := (isUniversalArrowTo_homEquiv_iff adj _).2 ((hiff _ _ _).2 h) W
    simpa [adj.homEquiv_unit] using this
  have : (q ⋙ p').Full := ⟨fun {_ _} => (hmap _ _).2⟩
  have : (q ⋙ p').Faithful := ⟨fun {_ _} => @(hmap _ _).1⟩
  have : (q ⋙ p').EssSurj := ⟨fun Z => by
    obtain ⟨N, θ, hθ⟩ := hex Z
    have := (hiff _ _ _).1 hθ
    exact ⟨N, ⟨(asIso (adj.homEquiv _ _ θ)).symm⟩⟩⟩
  exact { }

section Restrictions

variable {ι : Type w} {C' D' P' : ι → Type*} [∀ j, Category* (C' j)] [∀ j, Category* (D' j)]
  [∀ j, Category* (P' j)] {qj : ∀ j, C' j ⥤ P' j} {pj : ∀ j, D' j ⥤ P' j}
  {pj' : ∀ j, P' j ⥤ D' j} (adjj : ∀ j, pj j ⊣ pj' j) {σ : ∀ j, C ⥤ C' j} {τ : ∀ j, D ⥤ D' j}
  {ρ : ∀ j, P ⥤ P' j} (a : ∀ j, p ⋙ ρ j ≅ τ j ⋙ pj j) (b : ∀ j, q ⋙ ρ j ≅ σ j ⋙ qj j)

/-- **The agreement of universal and couniversal arrows is local.** -/
theorem universal_iff_isIso_of_restrictions
    (hex : ∀ Z : D, ∃ (N : C) (θ : p.obj Z ⟶ q.obj N), q.IsUniversalArrowTo θ)
    (hq : ∀ (Z : D) (N : C) (θ : p.obj Z ⟶ q.obj N), q.IsUniversalArrowTo θ → ∀ j,
      (qj j).IsUniversalArrowTo ((a j).inv.app Z ≫ (ρ j).map θ ≫ (b j).hom.app N))
    (hp : ∀ (Z : D) (N : C) (θ : p.obj Z ⟶ q.obj N), IsIso (adj.homEquiv _ _ θ) → ∀ j,
      IsIso ((adjj j).homEquiv _ _ ((a j).inv.app Z ≫ (ρ j).map θ ≫ (b j).hom.app N)))
    (hloc : ∀ j (Z : D' j) (N : C' j) (θ : (pj j).obj Z ⟶ (qj j).obj N),
      (qj j).IsUniversalArrowTo θ ↔ IsIso ((adjj j).homEquiv _ _ θ))
    (hσ : ∀ {X Y : C} (f : X ⟶ Y), (∀ j, IsIso ((σ j).map f)) → IsIso f)
    (hτ : ∀ {X Y : D} (f : X ⟶ Y), (∀ j, IsIso ((τ j).map f)) → IsIso f)
    (Z : D) (N : C) (θ : p.obj Z ⟶ q.obj N) :
    q.IsUniversalArrowTo θ ↔ IsIso (adj.homEquiv _ _ θ) := by
  refine ⟨fun hθ => ?_, fun hθ => ?_⟩
  · let φ := adj.homEquiv _ _ θ
    refine hτ φ fun j => ?_
    have h₁ := (hloc j _ _ _).1 (hq _ _ θ hθ j)
    have h₂ := hp _ _ (adj.counit.app (q.obj N)) (by
      rw [adj.homEquiv_unit, adj.right_triangle_components]; infer_instance) j
    have he : (a j).inv.app Z ≫ (ρ j).map θ ≫ (b j).hom.app N =
        (pj j).map ((τ j).map φ) ≫ (a j).inv.app _ ≫ (ρ j).map (adj.counit.app (q.obj N)) ≫
          (b j).hom.app N := by
      have hθφ : θ = p.map φ ≫ adj.counit.app (q.obj N) := by simp [φ, adj.homEquiv_unit]
      have hn := (a j).inv.naturality φ
      dsimp at hn
      rw [hθφ, (ρ j).map_comp, reassoc_of% hn]
      simp
    rw [he, (adjj j).homEquiv_naturality_left] at h₁
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((τ j).map φ) _ h₂ h₁
  · obtain ⟨N', θ', hθ'⟩ := hex Z
    obtain ⟨ψ, hψ : θ' ≫ q.map ψ = θ⟩ := (hθ' N).2 θ
    have : IsIso ψ := hσ ψ fun j => by
      have h₁ := hq _ _ θ' hθ' j
      have h₂ := (hloc j _ _ _).2 (hp _ _ θ hθ j)
      have he : (a j).inv.app Z ≫ (ρ j).map θ ≫ (b j).hom.app N =
          ((a j).inv.app Z ≫ (ρ j).map θ' ≫ (b j).hom.app N') ≫ (qj j).map ((σ j).map ψ) := by
        have hn := (b j).hom.naturality ψ
        dsimp at hn
        rw [← hψ, (ρ j).map_comp]
        simp [hn]
      obtain ⟨χ, hχ⟩ := (h₂ _).2 ((a j).inv.app Z ≫ (ρ j).map θ' ≫ (b j).hom.app N')
      dsimp only at hχ
      dsimp at he hχ
      refine ⟨⟨χ, (h₁ _).1 ?_, (h₂ _).1 ?_⟩⟩
      all_goals simp only [Functor.map_comp]
      · rw [← Category.assoc, ← he, hχ]
        exact ((congrArg (_ ≫ ·) ((qj j).map_id _)).trans (Category.comp_id _)).symm
      · rw [← Category.assoc, hχ, ← he]
        exact ((congrArg (_ ≫ ·) ((qj j).map_id _)).trans (Category.comp_id _)).symm
    rw [← hψ]
    exact (Functor.IsUniversalArrowTo.postcomp_iff ψ θ').2 hθ'

end Restrictions

/-- After a square, a couniversal arrow followed by an isomorphism has invertible transpose. -/
theorem isIso_homEquiv_of_bijective_push {D₂ P₂ : Type*} [Category* D₂] [Category* P₂]
    {p₂ : D₂ ⥤ P₂} {p₂' : P₂ ⥤ D₂} (adj₂ : p₂ ⊣ p₂') {τ : D ⥤ D₂} {ρ : P ⥤ P₂}
    (h : p ⋙ ρ = τ ⋙ p₂) {Z : D} {X : P} {X' : P₂} (θ : p.obj Z ⟶ X)
    (hθ : ∀ N, Function.Bijective fun φ : N ⟶ τ.obj Z =>
      p₂.map φ ≫ eqToHom (CategoryTheory.Functor.congr_obj h.symm Z) ≫ ρ.map θ)
    (i : ρ.obj X ⟶ X') [IsIso i] :
    IsIso (adj₂.homEquiv _ _ ((eqToIso h).inv.app Z ≫ ρ.map θ ≫ i)) := by
  refine (isIso_homEquiv_iff_bijective adj₂ _).2 fun N => ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (((asIso i).homToEquiv).bijective.comp (hθ N))
  simp [Iso.homToEquiv_apply, eqToHom_app]

/-- A left adjoint functor of a correspondence is an equivalence as soon as detecting objects
carry arrows that are universal and have invertible transpose. -/
theorem isEquivalence_of_detecting_arrows [(q ⋙ p').IsLeftAdjoint] {ι : Type w} {G : ι → C}
    {H : ι → D} (θ : ∀ i, p.obj (H i) ⟶ q.obj (G i)) (hθ : ∀ i, q.IsUniversalArrowTo (θ i))
    (hθ' : ∀ i, IsIso (adj.homEquiv _ _ (θ i)))
    (hG : ∀ {X Y : C} (f : X ⟶ Y),
      (∀ i, Function.Bijective fun g : G i ⟶ X => g ≫ f) → IsIso f)
    (hH : ∀ {X Y : D} (f : X ⟶ Y),
      (∀ i, Function.Bijective fun g : H i ⟶ X => g ≫ f) → IsIso f) :
    (q ⋙ p').IsEquivalence := by
  let r := (q ⋙ p').rightAdjoint
  let E : (q ⋙ p') ⊣ r := Adjunction.ofIsLeftAdjoint _
  let e : ∀ i, H i ≅ (q ⋙ p').obj (G i) := fun i =>
    haveI := hθ' i
    asIso (adj.homEquiv _ _ (θ i))
  have he : ∀ i X, Function.Bijective fun g : G i ⟶ X => (e i).hom ≫ (q ⋙ p').map g :=
    fun i X => (isUniversalArrowTo_homEquiv_iff adj (θ i)).2 (hθ i) X
  have : ∀ X, IsIso (E.unit.app X) := fun X => hG _ fun i => by
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_)) (?_ : Function.Bijective
      (E.homEquiv _ _ ∘ (e i).homFromEquiv ∘ fun g : G i ⟶ X => (e i).hom ≫ (q ⋙ p').map g))
    · simp only [Function.comp_apply, Iso.homFromEquiv_apply, Iso.inv_hom_id_assoc,
        E.homEquiv_unit]
      exact (E.unit.naturality g).symm
    exact (E.homEquiv _ _).bijective.comp ((Equiv.bijective _).comp (he i X))
  have : IsIso E.unit := NatIso.isIso_of_isIso_app _
  have : r.ReflectsIsomorphisms := ⟨fun {Y Y'} f _ => hH f fun i => by
    let v : ∀ Z, (H i ⟶ Z) ≃ (G i ⟶ r.obj Z) := fun Z =>
      (e i).homFromEquiv.trans (E.homEquiv _ _)
    have h : (fun g : H i ⟶ Y => g ≫ f) = (v Y').symm ∘ (fun g => g ≫ r.map f) ∘ v Y := by
      funext g
      apply (v Y').injective
      simp [v, Iso.homFromEquiv_apply, E.homEquiv_naturality_right]
    rw [h]
    exact (v Y').symm.bijective.comp
      (((isIso_iff_yoneda_map_bijective (r.map f)).1 inferInstance _).comp (v Y).bijective)⟩
  have : ∀ Y, IsIso (E.counit.app Y) := fun Y => by
    have : IsIso (r.map (E.counit.app Y)) :=
      IsIso.of_isIso_fac_left (E.right_triangle_components Y)
    exact isIso_of_reflects_iso _ r
  have : IsIso E.counit := NatIso.isIso_of_isIso_app _
  exact E.toEquivalence.isEquivalence_functor

/-- The square composed of an equal square and of one after it. -/
abbrev squareIso {P₁ C₂ P₂ Q₂ : Type*} [Category* P₁] [Category* C₂] [Category* P₂] [Category* Q₂]
    {M : P ⥤ P₁} {q₂ : C₂ ⥤ P₂} {M₂ : P₂ ⥤ Q₂} {σ : C ⥤ C₂} {ρ : P ⥤ P₂} {ρ₁ : P₁ ⥤ Q₂}
    (h : q ⋙ ρ = σ ⋙ q₂) (c : M ⋙ ρ₁ ≅ ρ ⋙ M₂) : (q ⋙ M) ⋙ ρ₁ ≅ σ ⋙ (q₂ ⋙ M₂) :=
  NatIso.ofComponents
    (fun N => c.app (q.obj N) ≪≫ M₂.mapIso ((eqToIso h).app N))
    (fun {N N'} f => by
      have hc := c.hom.naturality (q.map f)
      have hh := congrArg (fun φ => M₂.map φ) ((eqToIso h).hom.naturality f)
      dsimp at hc hh
      simp only [Functor.map_comp] at hh
      dsimp
      rw [reassoc_of% hc, hh, Category.assoc])

/-- Squares with equivalences after both sides keep universal arrows to the composites when the
first square keeps them. -/
theorem isUniversalArrowTo_push_comp_equivalence {P₁ C₂ P₂ Q₂ : Type*} [Category* P₁]
    [Category* C₂] [Category* P₂] [Category* Q₂] {M : P ⥤ P₁} [M.IsEquivalence] {q₂ : C₂ ⥤ P₂}
    {M₂ : P₂ ⥤ Q₂} [M₂.IsEquivalence] {σ : C ⥤ C₂} {ρ : P ⥤ P₂} {ρ₁ : P₁ ⥤ Q₂}
    (h : q ⋙ ρ = σ ⋙ q₂) (c : M ⋙ ρ₁ ≅ ρ ⋙ M₂)
    (hq : ∀ (X : P) (N : C) (η : X ⟶ q.obj N), q.IsUniversalArrowTo η →
      q₂.IsUniversalArrowTo (ρ.map η ≫ eqToHom (CategoryTheory.Functor.congr_obj h N)))
    {Y : P₁} {N : C} (θ : Y ⟶ M.obj (q.obj N)) (hθ : (q ⋙ M).IsUniversalArrowTo θ) :
    (q₂ ⋙ M₂).IsUniversalArrowTo
      (ρ₁.map θ ≫ (squareIso h c).hom.app N) := by
  change (q₂ ⋙ M₂).IsUniversalArrowTo
    (ρ₁.map θ ≫ c.hom.app (q.obj N) ≫ M₂.map ((eqToIso h).hom.app N))
  let i : M.obj (M.objPreimage Y) ≅ Y := M.objObjPreimageIso Y
  obtain ⟨η, hη⟩ := M.map_surjective (i.hom ≫ θ)
  have hi : M.IsUniversalArrowTo i.inv := isUniversalArrowTo_of_isIso _ _
  have hθη : θ = i.inv ≫ M.map η := by rw [hη, Iso.inv_hom_id_assoc]
  have hη' : q.IsUniversalArrowTo η :=
    (Functor.IsUniversalArrowTo.comp_iff hi η).1 (hθη ▸ hθ)
  have hσ : M₂.IsUniversalArrowTo (ρ₁.map i.inv ≫ c.hom.app (M.objPreimage Y)) :=
    isUniversalArrowTo_of_isIso _ _
  rw [hθη, Functor.IsUniversalArrowTo.comp_square (eqToIso h) c hσ, eqToIso.hom, eqToHom_app]
  exact hq _ _ η hη'

end LanglandsTheory
