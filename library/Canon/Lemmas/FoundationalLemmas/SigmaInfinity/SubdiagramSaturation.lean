import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SubdiagramObjects

/-!
# Small subobjects that keep the properties of a diagram of spaces

In every diagram of spaces of a small shape a small set of seeds lies in subobjects of bounded
size, one in each Kan complex, that form a subdiagram and in which contractible values stay
contractible, and maps of the diagram that are homotopy equivalences, Kan fibrations or two
sides of a fibre product stay such.

The subobjects are closed under the transport between equal values, contractions, homotopy
inverses with their homotopies, chosen horn fillers relative to the fibrations and chosen points
of the fibre products.

## Main results

* `exists_bounded_subobjects`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat CoherentNerve CoherentNerve.Subdiagram HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

variable {K : SSet.{u + 1}}

/-- Morphisms with equal sources and targets are equal up to these equalities. -/
theorem exists_eqToHom_of_sigma_eq {C : Type*} [Category C] {X Y X' Y' : C} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (h : (⟨X, Y, f⟩ : Σ P Q : C, P ⟶ Q) = ⟨X', Y', f'⟩) :
    ∃ (hX : X = X') (hY : Y' = Y), f = eqToHom hX ≫ f' ≫ eqToHom hY := by
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₁)
  exact ⟨rfl, rfl, by simpa using eq_of_heq h₂⟩

variable (K) in
/-- A small set of Kan complexes bounds subobjects that contain given seeds and keep the
properties of the maps of a diagram. -/
theorem exists_bounded_subobjects (hK : ∀ n, Small.{u} (K.obj n)) (I : Type u) :
    ∃ V : Set Kan.{u}, Small.{u} V ∧ ∀ (q : K ⟶ SimplicialNerve Kan.{u}) (s : I → Element q),
      ∃ (A : Kan.{u} → Kan.{u}) (ι : ∀ X, A X ⟶ X),
        (∀ X e, Function.Injective ((ι X).hom.app e)) ∧ (∀ a, A (objAt q a) ∈ V) ∧
        (objectFamily A ι q).IsClosed ∧ (∀ i, s i ∈ (objectFamily A ι q).image) ∧
        (∀ a, (∃ x : (objAt q a).obj _⦋0⦌, Nonempty (SSet.Homotopy (SSet.const x) (𝟙 _))) →
          ∃ x : (A (objAt q a)).obj _⦋0⦌, Nonempty (SSet.Homotopy (SSet.const x) (𝟙 _))) ∧
        (∀ {X Y : Kan.{u}} (f : X ⟶ Y), Occurs q f → ∃ f' : A X ⟶ A Y, f' ≫ ι Y = ι X ≫ f) ∧
        (∀ {X Y : Kan.{u}} (f : X ⟶ Y) (f' : A X ⟶ A Y), Occurs q f → f' ≫ ι Y = ι X ≫ f →
          (IsHomotopyEquivalence f.hom → IsHomotopyEquivalence f'.hom) ∧
            (Fibration f.hom → Fibration f'.hom)) ∧
        ∀ {X P Q R : Kan.{u}} {ip : X ⟶ P} {iq : X ⟶ Q} {p : P ⟶ R} {r : Q ⟶ R}
          {ip' : A X ⟶ A P} {iq' : A X ⟶ A Q} {p' : A P ⟶ A R} {r' : A Q ⟶ A R},
          Occurs q ip → Occurs q iq → IsPullback ip.hom iq.hom p.hom r.hom →
          ip' ≫ ι P = ι X ≫ ip → iq' ≫ ι Q = ι X ≫ iq → p' ≫ ι R = ι P ≫ p →
          r' ≫ ι R = ι Q ≫ r → IsPullback ip'.hom iq'.hom p'.hom r'.hom := by
  have hfin : ∀ α : Type, Small.{u} α := fun α => ⟨⟨ULift.{u} α, ⟨Equiv.ulift.symm⟩⟩⟩
  have : ∀ n, Small.{u} (K.obj n) := hK
  have : Small.{u} (K _⦋0⦌) := hK _
  have : Small.{u} (K _⦋1⦌) := hK _
  have := hfin SimplexCategoryᵒᵖ
  let S₀ : Type u := ULift.{u} SimplexCategoryᵒᵖ
  let Sx : Type u := Σ e : S₀, (Δ[1] : SSet.{u}).obj e.down
  -- transport, points, contractions; inverses and homotopies; fibre products and horn fillers
  let B : Type (u + 1) := ((K _⦋0⦌ × K _⦋0⦌ × S₀) ⊕ K _⦋0⦌ ⊕ (K _⦋0⦌ × Sx)) ⊕
    ((K _⦋1⦌ × S₀) ⊕ (K _⦋1⦌ × Sx × Bool)) ⊕
      ((K _⦋1⦌ × K _⦋1⦌ × S₀) ⊕ (K _⦋1⦌ × Σ n : ℕ, Fin (n + 2)))
  let arB : B → Type u := fun b => match b with
    | .inl (.inr (.inl _)) => PEmpty
    | .inr (.inr (.inl _)) => ULift.{u} Bool
    | .inr (.inr (.inr h)) => ULift.{u} (Option {c : Fin (h.2.1 + 2) // c ≠ h.2.2})
    | .inl (.inl _) => PUnit
    | .inl (.inr (.inr _)) => PUnit
    | .inr (.inl _) => PUnit
  obtain ⟨V, hV, key⟩ := exists_bounded K hK I (Shrink.{u} B)
    fun o => arB ((equivShrink B).symm o)
  refine ⟨V, hV, fun q s => ?_⟩
  classical
  let el : ∀ (a : K _⦋0⦌) (e : SimplexCategoryᵒᵖ), (objAt q a).obj.obj e → Element q :=
    fun a e z => ⟨a, e, z⟩
  have el_inj : ∀ (a : K _⦋0⦌) (e : SimplexCategoryᵒᵖ) (z z' : (objAt q a).obj.obj e),
      el a e z = el a e z' → z = z' := fun a e z z' h =>
    eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
  let v₀ : K _⦋1⦌ → K _⦋0⦌ := fun σ => vert (n := op ⦋1⦌) σ (⟨0⟩ : ULift.{u} (Fin 2))
  let v₁ : K _⦋1⦌ → K _⦋0⦌ := fun σ => vert (n := op ⦋1⦌) σ (⟨1⟩ : ULift.{u} (Fin 2))
  let unOp (a b : K _⦋0⦌) (e : SimplexCategoryᵒᵖ)
      (k : (objAt q a).obj.obj e → (objAt q b).obj.obj e) (y : PUnit.{u + 1} → Element q) :
      Option (Element q) :=
    if h : ∃ z, y PUnit.unit = el a e z then some (el b e (k h.choose)) else none
  let opB : ∀ b : B, (arB b → Element q) → Option (Element q) := fun b => match b with
    | .inl (.inl (a, a', e)) => if h : objAt q a = objAt q a'
        then unOp a a' e.down fun z => (eqToHom h).hom.app e.down z
        else fun _ => none
    | .inl (.inr (.inl a)) => fun _ =>
        if h : ∃ x : (objAt q a).obj _⦋0⦌, Nonempty (SSet.Homotopy (SSet.const x) (𝟙 _))
        then some (el a (op ⦋0⦌) h.choose) else none
    | .inl (.inr (.inr (a, st))) =>
        if h : ∃ x : (objAt q a).obj _⦋0⦌, Nonempty (SSet.Homotopy (SSet.const x) (𝟙 _))
        then unOp a a st.1.down fun z => h.choose_spec.some.h.app _ (z, st.2)
        else fun _ => none
    | .inr (.inl (.inl (σ, e))) =>
        if h : IsHomotopyEquivalence (edgeHom q σ).hom
        then unOp (v₁ σ) (v₀ σ) e.down fun z => h.choose.app e.down z
        else fun _ => none
    | .inr (.inl (.inr (σ, st, t))) =>
        if h : IsHomotopyEquivalence (edgeHom q σ).hom
        then if t then unOp (v₁ σ) (v₁ σ) st.1.down fun z => h.choose_spec.2.some.h.app _ (z, st.2)
          else unOp (v₀ σ) (v₀ σ) st.1.down fun z => h.choose_spec.1.some.h.app _ (z, st.2)
        else fun _ => none
    | .inr (.inr (.inl (σ, τ, e))) => fun y =>
        if h : ∃ x : (objAt q (v₀ σ)).obj.obj e.down, ∃ hv : objAt q (v₀ σ) = objAt q (v₀ τ),
            y ⟨false⟩ = el (v₁ σ) e.down ((edgeHom q σ).hom.app e.down x) ∧
            y ⟨true⟩ = el (v₁ τ) e.down
              ((edgeHom q τ).hom.app e.down ((eqToHom hv).hom.app e.down x))
        then some (el (v₀ σ) e.down h.choose) else none
    | .inr (.inr (.inr (σ, nk))) => fun y =>
        if h : ∃ x : (objAt q (v₀ σ)).obj _⦋nk.1 + 1⦌,
            y ⟨none⟩ = el (v₁ σ) _ ((edgeHom q σ).hom.app _ x) ∧
            ∀ c, y ⟨some c⟩ = el (v₀ σ) _ ((objAt q (v₀ σ)).obj.map (SimplexCategory.δ c.1).op x)
        then some (el (v₀ σ) _ h.choose) else none
  obtain ⟨F, hF, hFV, hinj, hseed, hop⟩ := key q s fun o => opB ((equivShrink B).symm o)
  have hB : ∀ (b : B) (y : arB b → Element q), (∀ r, y r ∈ F.image) → ∀ z, opB b y = some z →
      z ∈ F.image := by
    intro b
    obtain ⟨o, rfl⟩ := (equivShrink B).symm.surjective b
    exact hop o
  have hun : ∀ (a b : K _⦋0⦌) (e : SimplexCategoryᵒᵖ)
      (k : (objAt q a).obj.obj e → (objAt q b).obj.obj e) (z : (objAt q a).obj.obj e),
      unOp a b e k (fun _ => el a e z) = some (el b e (k z)) := by
    intro a b e k z
    have h : ∃ z', el a e z = el a e z' := ⟨z, rfl⟩
    refine (dif_pos h).trans ?_
    rw [el_inj a e _ _ h.choose_spec.symm]
  have htransfer : ∀ (a b : K _⦋0⦌) (h : objAt q a = objAt q b) (e : SimplexCategoryᵒᵖ)
      (z : (objAt q a).obj.obj e), el a e z ∈ F.image →
      el b e ((eqToHom h).hom.app e z) ∈ F.image := fun a b h e z hz =>
    hB (.inl (.inl (a, b, ⟨e⟩))) (fun _ => el a e z) (fun _ => hz) _
      ((congrFun (dif_pos h) _).trans (hun a b e _ z))
  let A : Kan.{u} → Kan.{u} := fun X => if h : ∃ a, objAt q a = X then F.obj h.choose else X
  let ι : ∀ X, A X ⟶ X := fun X =>
    if h : ∃ a, objAt q a = X then eqToHom (dif_pos h) ≫ F.hom h.choose ≫ eqToHom h.choose_spec
    else eqToHom (dif_neg h)
  have hrange : ∀ (a : K _⦋0⦌) (e : SimplexCategoryᵒᵖ) (z : (objAt q a).obj.obj e),
      z ∈ Set.range ((ι (objAt q a)).hom.app e) ↔ el a e z ∈ F.image := by
    intro a e z
    have h : ∃ b, objAt q b = objAt q a := ⟨a, rfl⟩
    have key : ∀ {P P' Q Q' : Kan.{u}} (eP : P' = P) (g : P ⟶ Q) (eQ : Q = Q') (w : Q'.obj.obj e),
        w ∈ Set.range ((eqToHom eP ≫ g ≫ eqToHom eQ).hom.app e) ↔
          (eqToHom eQ.symm).hom.app e w ∈ Set.range (g.hom.app e) := by
      intro P P' Q Q' eP g eQ w
      subst eP eQ
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    have cast_cast : ∀ {P Q : Kan.{u}} (e' : P = Q) (e'' : Q = P) (w : P.obj.obj e),
        (eqToHom e'').hom.app e ((eqToHom e').hom.app e w) = w := by
      intro P Q e' e'' w
      subst e'
      rfl
    rw [show ι (objAt q a) = eqToHom (dif_pos h) ≫ F.hom h.choose ≫ eqToHom h.choose_spec from
      dif_pos h, key]
    refine ⟨fun hz => ?_, fun hz => htransfer a h.choose h.choose_spec.symm e z hz⟩
    have := htransfer h.choose a h.choose_spec e _ (show el h.choose e _ ∈ F.image from hz)
    rwa [cast_cast] at this
  have hι : ∀ X e, Function.Injective ((ι X).hom.app e) := by
    intro X e
    by_cases h : ∃ a, objAt q a = X
    · have key : ∀ {P P' Q Q' : Kan.{u}} (eP : P' = P) (g : P ⟶ Q) (eQ : Q = Q'),
          Function.Injective (g.hom.app e) →
          Function.Injective ((eqToHom eP ≫ g ≫ eqToHom eQ).hom.app e) := by
        intro P P' Q Q' eP g eQ hg
        subst eP eQ
        simpa using hg
      rw [show ι X = eqToHom (dif_pos h) ≫ F.hom h.choose ≫ eqToHom h.choose_spec from dif_pos h]
      exact key _ _ _ (hinj _ e)
    · have key : ∀ {P P' : Kan.{u}} (eP : P' = P), Function.Injective ((eqToHom eP).hom.app e) := by
        intro P P' eP
        subst eP
        exact fun _ _ => id
      rw [show ι X = eqToHom (dif_neg h) from dif_neg h]
      exact key _
  have himage : ∀ x : Element q, x ∈ (objectFamily A ι q).image ↔ x ∈ F.image :=
    fun ⟨a, e, z⟩ => hrange a e z
  have hG : (objectFamily A ι q).IsClosed := by
    refine isClosed_of_mapsTo (fun a => hι _) fun n σ i j d w e f z => ?_
    obtain ⟨z', hz'⟩ := (hrange (vert σ i) e _).1 ⟨z, rfl⟩
    obtain ⟨w', hw'⟩ : el (vert σ j) e
        ((arrowValue q σ i j w).app e f ((F.hom (vert σ i)).hom.app e z')) ∈ F.image := by
      obtain ⟨y, hy⟩ := hF.exists_lift n σ i j d w
      exact ⟨_, congrArg (fun t : (sHom (F.obj (vert σ i)) (objAt q (vert σ j))).obj d =>
        t.app e f z') hy⟩
    refine (hrange (vert σ j) e _).2 ⟨w', hw'.trans ?_⟩
    exact congrArg ((arrowValue q σ i j w).app e f) hz'
  have hedge : ∀ σ : K _⦋1⦌, ∃ f : A (objAt q (v₀ σ)) ⟶ A (objAt q (v₁ σ)),
      f ≫ ι _ = ι _ ≫ edgeHom q σ := fun σ => by
    obtain ⟨f, -, hf⟩ := edgeMap_diagramMap hG σ
    exact ⟨f, ObjectProperty.hom_ext _ hf⟩
  refine ⟨A, ι, hι, fun a => ?_, hG, fun i => (himage _).2 (hseed i), fun a h => ?_, ?_, ?_, ?_⟩
  · have h : ∃ b, objAt q b = objAt q a := ⟨a, rfl⟩
    rw [show A (objAt q a) = F.obj h.choose from dif_pos h]
    exact hFV _
  · refine exists_contraction_of_restrict (ι (objAt q a)).hom (hι _) h.choose ((hrange _ _ _).2 ?_)
      h.choose_spec.some fun e z t => (hrange _ _ _).2 ?_
    · exact hB (.inl (.inr (.inl a))) PEmpty.elim (fun r => r.elim) _ (dif_pos h)
    · exact hB (.inl (.inr (.inr (a, ⟨⟨e⟩, t⟩)))) (fun _ => el a e _)
        (fun _ => (hrange _ _ _).1 ⟨z, rfl⟩) _ ((congrFun (dif_pos h) _).trans
          (hun a a e (fun z => h.choose_spec.some.h.app e (z, t)) _))
  · rintro X Y f ⟨σ, hσ⟩
    obtain ⟨rfl, rfl, hf⟩ := exists_eqToHom_of_sigma_eq hσ
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
    exact hf ▸ hedge σ
  · rintro X Y f f' ⟨σ, hσ⟩ hf'
    obtain ⟨rfl, rfl, hf⟩ := exists_eqToHom_of_sigma_eq hσ
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
    subst hf
    have hcomm := congrArg InducedCategory.Hom.hom hf'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine isHomotopyEquivalence_of_restrict (ι _).hom (ι _).hom (hι _) (hι _) hcomm h.choose
        h.choose_spec.1.some h.choose_spec.2.some (fun e z => (hrange _ _ _).2 ?_)
        (fun e z t => (hrange _ _ _).2 ?_) fun e z t => (hrange _ _ _).2 ?_
      · exact hB (.inr (.inl (.inl (σ, ⟨e⟩)))) (fun _ => el (v₁ σ) e _)
          (fun _ => (hrange _ _ _).1 ⟨z, rfl⟩) _ ((congrFun (dif_pos h) _).trans (hun _ _ _ _ _))
      · exact hB (.inr (.inl (.inr (σ, ⟨⟨e⟩, t⟩, false)))) (fun _ => el (v₀ σ) e _)
          (fun _ => (hrange _ _ _).1 ⟨z, rfl⟩) _ ((congrFun (dif_pos h) _).trans
            ((congrFun (if_neg Bool.false_ne_true) _).trans
              (hun _ _ e (fun z => h.choose_spec.1.some.h.app e (z, t)) _)))
      · exact hB (.inr (.inl (.inr (σ, ⟨⟨e⟩, t⟩, true)))) (fun _ => el (v₁ σ) e _)
          (fun _ => (hrange _ _ _).1 ⟨z, rfl⟩) _ ((congrFun (dif_pos h) _).trans
            ((congrFun (if_pos rfl) _).trans
              (hun _ _ e (fun z => h.choose_spec.2.some.h.app e (z, t)) _)))
    · refine fibration_of_restrict (ι _).hom (ι _).hom (hι _) (hι _) hcomm fun n k x hx hfx => ?_
      let y : ULift.{u} (Option {c : Fin (n + 2) // c ≠ k}) → Element q := fun r =>
        match r.down with
        | none => el (v₁ σ) _ ((edgeHom q σ).hom.app _ x)
        | some c => el (v₀ σ) _ ((objAt q (v₀ σ)).obj.map (SimplexCategory.δ c.1).op x)
      have hy : ∃ x' : (objAt q (v₀ σ)).obj _⦋n + 1⦌,
          y ⟨none⟩ = el (v₁ σ) _ ((edgeHom q σ).hom.app _ x') ∧
          ∀ c, y ⟨some c⟩ =
            el (v₀ σ) _ ((objAt q (v₀ σ)).obj.map (SimplexCategory.δ c.1).op x') :=
        ⟨x, rfl, fun _ => rfl⟩
      obtain ⟨z, hz⟩ := (hrange _ _ _).2 (hB (.inr (.inr (.inr (σ, ⟨n, k⟩)))) y (by
        rintro ⟨_ | c⟩
        · exact (hrange _ _ _).1 hfx
        · exact (hrange _ _ _).1 (hx c.1 c.2)) _ (dif_pos hy))
      refine ⟨z, fun c hc => ?_, ?_⟩
      · rw [hz]
        exact (el_inj _ _ _ _ (hy.choose_spec.2 ⟨c, hc⟩)).symm
      · rw [hz]
        exact (el_inj _ _ _ _ hy.choose_spec.1).symm
  · rintro X P Q R ip iq p r ip' iq' p' r' ⟨σ, hσ⟩ ⟨τ, hτ⟩ h hip hiq hp hr
    obtain ⟨rfl, rfl, hip₀⟩ := exists_eqToHom_of_sigma_eq hσ
    obtain ⟨hv, rfl, hiq₀⟩ := exists_eqToHom_of_sigma_eq hτ
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hip₀ hiq₀
    subst hip₀ hiq₀
    refine isPullback_of_restrict h (ι _).hom (hι _) (hι _) (hι _) (hι _)
      (congrArg InducedCategory.Hom.hom hip) (congrArg InducedCategory.Hom.hom hiq)
      (congrArg InducedCategory.Hom.hom hp) (congrArg InducedCategory.Hom.hom hr)
      fun e x hxP hxQ => ?_
    let y : ULift.{u} Bool → Element q := fun b => match b.down with
      | false => el (v₁ σ) e ((edgeHom q σ).hom.app e x)
      | true => el (v₁ τ) e ((edgeHom q τ).hom.app e ((eqToHom hv).hom.app e x))
    have hy : ∃ x' : (objAt q (v₀ σ)).obj.obj e, ∃ hv : objAt q (v₀ σ) = objAt q (v₀ τ),
        y ⟨false⟩ = el (v₁ σ) e ((edgeHom q σ).hom.app e x') ∧
        y ⟨true⟩ = el (v₁ τ) e ((edgeHom q τ).hom.app e ((eqToHom hv).hom.app e x')) :=
      ⟨x, hv, rfl, rfl⟩
    have hmem : el (v₀ σ) e hy.choose ∈ F.image :=
      hB (.inr (.inr (.inl (σ, τ, ⟨e⟩)))) y (by
        rintro ⟨_ | _⟩
        · exact (hrange _ _ _).1 hxP
        · exact (hrange _ _ _).1 hxQ) _ (dif_pos hy)
    obtain ⟨hv', h₁, h₂⟩ := hy.choose_spec
    have hx : hy.choose = x := Limits.Types.ext_of_isPullback
      (h.map ((evaluation _ (Type u)).obj e)) (el_inj _ _ _ _ h₁).symm (el_inj _ _ _ _ h₂).symm
    exact (hrange _ _ _).2 (hx ▸ hmem)

end FoundationalLemmas.SigmaInfinity

end
