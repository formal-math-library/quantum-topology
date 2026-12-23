/-
The corner pairs and the exchanges of pairs, in points of a curve.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingWalk
import Canon.Lemmas.LatticeConjectures.Modular.VisitCorner
import Canon.Lemmas.LatticeConjectures.Modular.VisitKink
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# Corners in points

For points with their labels, the pair that makes a change of sheet at a corner is the cup of the
new end and the fold of the corner point, times the twist of the new sheet for an end against the
direction of the curve. A cup whose first point passes its second is the cup in the other order
times the conjugate twist if it passes over and the twist if under.

## Main results

* `LatticeConjectures.Modular.endCap`, `cup_endCap_zigzag`: the cap of an end.
* `LatticeConjectures.Modular.cupAt_comp_braiding`, `cupAt_comp_braiding_inv`,
  `cupAt_comp_crossing`.
* `LatticeConjectures.Modular.pointCorner_topBottom`, `pointCorner_bottomTop`.
* `LatticeConjectures.Modular.map_rightUnitor_inv_rimCap`.
-/

open CategoryTheory MonoidalCategory FusionTheory FusionTheory.SplittingVertex Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ τ : α → α}

/-- The object of a point with known label and direction. -/
noncomputable def pointEq {p q : M × Bool} (h : p = q) : pointObj T p ≅ pointObj T q :=
  eqToIso (congrArg (pointObj T) h)

variable (T) in
/-- The cap that straightens the cup of an end with the label and direction `p`. -/
noncomputable def endCap : ∀ p : M × Bool, pointObj T (opposite p) ⊗ pointObj T p ⟶ 𝟙_ T.Obj
  | (s, true) => labelEvaluation s
  | (s, false) => adjointHom (labelCoevaluation s)

/-- The cup of an end and its cap straighten. -/
theorem cup_endCap_zigzag : ∀ p : M × Bool,
    cup p ▷ pointObj T p ≫ (α_ _ _ _).hom ≫ pointObj T p ◁ endCap T p =
      (λ_ (pointObj T p)).hom ≫ (ρ_ (pointObj T p)).inv
  | (s, true) => label_evaluation_coevaluation s
  | (s, false) => by
    have h := congrArg adjointHom (label_coevaluation_evaluation (T := T) s)
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_rightUnitor, adjointHom_leftUnitor_inv,
      show adjointHom (α_ (simpleObj T (T.dual s)) (simpleObj T s) (simpleObj T (T.dual s))).inv =
        (α_ _ _ _).hom from
        (isUnitaryIso_associator _ _ _).symm,
      Category.assoc] at h
    exact h

variable (B : T.Braiding)

/-- The cap of an end with the crossing before it is the adjoint of its cup times the twist. -/
theorem braiding_inv_comp_endCap : ∀ p : M × Bool,
    letI := B.braidedCategory
    (β_ (pointObj T (opposite p)) (pointObj T p)).inv ≫ endCap T p =
      T.topologicalSpin B p.1 • adjointHom (cup p)
  | (s, true) => braiding_inv_comp_labelEvaluation B s
  | (s, false) => by
    let _ : BraidedCategory T.Obj := B.braidedCategory
    have h := congrArg adjointHom (labelCoevaluation_comp_braiding B s)
    rw [adjointHom_comp, adjointHom_braiding_hom B, adjointHom_smul, star_star,
      adjointHom_adjointHom] at h
    exact h.trans (congrArg (T.topologicalSpin B s • ·) (adjointHom_adjointHom _).symm)

variable (hτ : ∀ a, pt (τ a) = opposite (pt a))

/-- The cup of an end with a given label and direction. -/
theorem cupAt_eq_cup {a : α} {p : M × Bool} (ha : pt a = p) (ha' : pt (τ a) = opposite p) :
    cupAt hτ a ≫ ((pointEq (T := T) ha).hom ⊗ₘ (pointEq ha').hom) = cup p := by
  have key : ∀ (q q' : M × Bool) (h : opposite q = q') (hq : q = p) (hq' : q' = opposite p),
      (cup q ≫ pointObj T q ◁ eqToHom (congrArg (pointObj T) h)) ≫
        ((pointEq (T := T) hq).hom ⊗ₘ (pointEq hq').hom) = cup p := by
    rintro _ _ h rfl rfl
    simp [pointEq]
  exact key _ _ (hτ a).symm ha ha'

/-- A cup whose first point passes over the second, at points. -/
theorem cupAt_comp_braiding {z : α} {s : M} (hz : (pt z).1 = s) (hzz : τ (τ z) = z) :
    letI := B.braidedCategory
    cupAt hτ z ≫ (β_ (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      star (T.topologicalSpin B s) • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) hzz)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ (p q p' : M × Bool) (e₁ : opposite p = q) (e₂ : opposite q = p') (e₃ : p' = p),
      (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) e₁)) ≫
          (β_ (pointObj T p) (pointObj T q)).hom =
        star (T.topologicalSpin B p.1) • ((cup q ≫
          pointObj T q ◁ eqToHom (congrArg (pointObj T) e₂)) ≫
            pointObj T q ◁ eqToHom (congrArg (pointObj T) e₃)) := by
    rintro ⟨s, _ | _⟩ _ _ e₁ e₂ e₃ <;> subst e₁ e₂ <;>
      simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    · have h := congrArg (fun f => f ≫ (β_ (simpleObj T (T.dual s)) (simpleObj T s)).hom)
        (labelCoevaluation_comp_braiding_inv B s)
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp] at h
      refine ((one_smul ℂ _).symm.trans ?_)
      rw [← B.star_topologicalSpin_mul s, mul_smul]
      exact congrArg (star (T.topologicalSpin B s) • ·) h.symm
    · exact labelCoevaluation_comp_braiding B s
  exact hz ▸ key _ _ _ (hτ z).symm (hτ (τ z)).symm (congrArg pt hzz)

/-- A cup whose first point passes under the second, at points. -/
theorem cupAt_comp_braiding_inv {z : α} {s : M} (hz : (pt z).1 = s) (hzz : τ (τ z) = z) :
    letI := B.braidedCategory
    cupAt hτ z ≫ (β_ (pointObj T (pt (τ z))) (pointObj T (pt z))).inv =
      T.topologicalSpin B s • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) hzz)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ (p q p' : M × Bool) (e₁ : opposite p = q) (e₂ : opposite q = p') (e₃ : p' = p),
      (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) e₁)) ≫
          (β_ (pointObj T q) (pointObj T p)).inv =
        T.topologicalSpin B p.1 • ((cup q ≫
          pointObj T q ◁ eqToHom (congrArg (pointObj T) e₂)) ≫
            pointObj T q ◁ eqToHom (congrArg (pointObj T) e₃)) := by
    rintro ⟨s, _ | _⟩ _ _ e₁ e₂ e₃ <;> subst e₁ e₂ <;>
      simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    · have h := congrArg (fun f => f ≫ (β_ (simpleObj T s) (simpleObj T (T.dual s))).inv)
        (labelCoevaluation_comp_braiding B s)
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Linear.smul_comp] at h
      refine ((one_smul ℂ _).symm.trans ?_)
      rw [← B.star_topologicalSpin_mul s, mul_comm, mul_smul]
      exact congrArg (T.topologicalSpin B s • ·) h.symm
    · exact labelCoevaluation_comp_braiding_inv B s
  exact hz ▸ key _ _ _ (hτ z).symm (hτ (τ z)).symm (congrArg pt hzz)

/-- A cup whose first point passes the second in the sense `t`, at points. -/
theorem cupAt_comp_crossing {z : α} {s : M} (hz : (pt z).1 = s) (hzz : τ (τ z) = z) (t : Bool) :
    letI := B.braidedCategory
    cupAt hτ z ≫ (BraidSlide.crossing t (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      turnPhase B (!t) s • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) hzz)) := by
  cases t
  · exact cupAt_comp_braiding_inv B hτ hz hzz
  · exact cupAt_comp_braiding B hτ hz hzz

omit hτ in
/-- The twists of turns round the root in the two sheets cancel. -/
theorem turnPhase_mul_not (o : Bool) (s : M) : turnPhase B o s * turnPhase B (!o) s = 1 := by
  cases o <;> simp only [turnPhase, Bool.not_false, Bool.not_true, cond_true, cond_false]
  · exact B.star_topologicalSpin_mul s
  · rw [mul_comm]
    exact B.star_topologicalSpin_mul s

/-- An end with a given label and direction in the top sheet. -/
noncomputable def topEnd {z : α} {p : M × Bool} (hz : pt z = p) :
    (tensor T.Obj).obj (𝟙_ T.Obj, pointObj T (pt z)) ≅ pointObj T p :=
  λ_ _ ≪≫ pointEq hz

/-- An end with a given label and direction in the bottom sheet. -/
noncomputable def bottomEnd {z : α} {p : M × Bool} (hz : pt z = p) :
    (tensor T.Obj).obj (pointObj T (pt z), 𝟙_ T.Obj) ≅ pointObj T p :=
  ρ_ _ ≪≫ pointEq hz

variable (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- At a corner an end goes from the top sheet to the bottom one: the pair is the cup of the new
end, the cap the fold of the corner point, times the twist of the bottom sheet if the end runs
against the curve. -/
theorem pointCorner_topBottom {p : M × Bool} {a z z' : α} (ha : pt a = opposite p) (hz : σ a = z)
    (hz' : τ z' = a) (ez : pt z = p) (ez' : pt z' = p) (x : T.Obj) :
    letI := B.braidedCategory
    (bif p.2 then (1 : ℂ) else turnPhase B false p.1) • ((topEnd ez).inv ▷ x ≫
        (tensor T.Obj).map (X := ((𝟙_ T.Obj, pointObj T (pt z)) : T.Obj × T.Obj))
          (Y := (pointObj T (pt z'), 𝟙_ T.Obj) ⊗ (pointObj T (pt a), pointObj T (pt (σ a))))
          (cupAt hτ z' ≫ _ ◁ eqToHom (congrArg (fun b => pointObj T (pt b)) hz'),
            eqToHom (congrArg (fun b => pointObj T (pt b)) hz.symm) ≫ (λ_ _).inv) ▷ x ≫
        split _ _ x ≫
        (tensor T.Obj).obj (pointObj T (pt z'), 𝟙_ T.Obj) ◁
          capBehind (k := (pointObj T (pt a), pointObj T (pt (σ a)))) (foldCap hσ B a) x ≫
          (bottomEnd ez').hom ▷ x) =
      (BraidSlide.crossing true (pointObj T p) x).hom ≫
        (BraidSlide.crossing false (pointObj T p) x).inv := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst hz hz'
  have hη := cupAt_eq_cup (T := T) hτ ez' ha
  have hf : (bif p.2 then (1 : ℂ) else turnPhase B false p.1) • foldCap hσ B (τ z') =
      capAt (T := T) hσ (τ z') := by
    obtain ⟨s, _ | _⟩ := p <;> simp only [turnPhase, RCLike.star_def, cond_false, foldCap, ha,
      Bool.not_false, cond_true, smul_smul, Bool.not_true, one_smul]
    rw [← Complex.star_def, B.star_topologicalSpin_mul, one_smul]
  have hev : ((pointEq (T := T) ha).inv ⊗ₘ (pointEq ez).inv) ≫ capAt hσ (τ z') = endCap T p := by
    have key : ∀ (q q' : M × Bool) (h : opposite q = q') (hq : q = opposite p) (hq' : q' = p),
        ((pointEq (T := T) hq).inv ⊗ₘ (pointEq hq').inv) ≫
          adjointHom (cup q ≫ pointObj T q ◁ eqToHom (congrArg (pointObj T) h)) = endCap T p := by
      obtain ⟨s, _ | _⟩ := p <;> rintro _ _ h rfl rfl
      all_goals simp only [pointEq, eqToIso_refl, Iso.refl_inv, tensorHom_id, id_whiskerRight,
        eqToHom_refl, whiskerLeft_id, Category.comp_id, Category.id_comp, endCap]
      all_goals first
        | rfl
        | exact adjointHom_adjointHom _
    exact key _ _ (hσ (τ z')).symm ha ez
  have key : ∀ (Zt N A : T.Obj) (e₁ : Zt ≅ pointObj T p) (e₂ : N ≅ pointObj T p)
      (e₃ : A ≅ pointObj T (opposite p)) (η' : 𝟙_ T.Obj ⟶ N ⊗ A) (ev' : A ⊗ Zt ⟶ 𝟙_ T.Obj),
      η' ≫ (e₂.hom ⊗ₘ e₃.hom) = cup p →
      (e₃.inv ⊗ₘ e₁.inv) ≫ ev' = endCap T p →
      (λ_ Zt ≪≫ e₁).inv ▷ x ≫
          (tensor T.Obj).map (X := ((𝟙_ T.Obj, Zt) : T.Obj × T.Obj))
            (Y := (N, 𝟙_ T.Obj) ⊗ (A, Zt)) (η', (λ_ Zt).inv) ▷ x ≫
          split _ _ x ≫
          (tensor T.Obj).obj (N, 𝟙_ T.Obj) ◁ capBehind (k := (A, Zt)) ev' x ≫
            (ρ_ N ≪≫ e₂).hom ▷ x =
        (BraidSlide.crossing true (pointObj T p) x).hom ≫
          (BraidSlide.crossing false (pointObj T p) x).inv := by
    intro Zt N A e₁ e₂ e₃ η' ev' h₁ h₂
    have hc := corner_topBottom (cup p) (endCap T p) (cup_endCap_zigzag p) x
    rw [← hc, ← h₁, ← h₂]
    let gq : ((𝟙_ T.Obj, pointObj T p) : T.Obj × T.Obj) ⟶ (𝟙_ T.Obj, Zt) := (𝟙 _, e₁.inv)
    let gn : ((N, 𝟙_ T.Obj) : T.Obj × T.Obj) ⟶ (pointObj T p, 𝟙_ T.Obj) := (e₂.hom, 𝟙 _)
    let gk : ((A, Zt) : T.Obj × T.Obj) ⟶ (pointObj T (opposite p), pointObj T p) :=
      (e₃.hom, e₁.hom)
    let gk' : ((pointObj T (opposite p), pointObj T p) : T.Obj × T.Obj) ⟶ (A, Zt) :=
      (e₃.inv, e₁.inv)
    have hι : ((η' ≫ (e₂.hom ⊗ₘ e₃.hom), (λ_ (pointObj T p)).inv) :
        ((𝟙_ T.Obj, pointObj T p) : T.Obj × T.Obj) ⟶
          (pointObj T p, 𝟙_ T.Obj) ⊗ (pointObj T (opposite p), pointObj T p)) =
        gq ≫ ((η', (λ_ Zt).inv) : ((𝟙_ T.Obj, Zt) : T.Obj × T.Obj) ⟶
          (N, 𝟙_ T.Obj) ⊗ (A, Zt)) ≫ (gn ⊗ₘ gk) :=
      Prod.ext (by simp [gq, gn, gk]) (by simp [gq, gn, gk])
    have hκ : ((e₃.inv ⊗ₘ e₁.inv) ≫ ev' : _ ⟶ 𝟙_ T.Obj) = (tensor T.Obj).map gk' ≫ ev' := rfl
    have hgk : gk ≫ gk' = 𝟙 _ := Prod.ext (by simp [gk, gk']) (by simp [gk, gk'])
    have hcap : (tensor T.Obj).map gk ▷ x ≫
        capBehind (k := (pointObj T (opposite p), pointObj T p))
          ((tensor T.Obj).map gk' ≫ ev') x = capBehind (k := (A, Zt)) ev' x := by
      rw [capBehind, capBehind, half_naturality_left_assoc, ← whiskerLeft_comp_assoc x,
        ← Functor.map_comp_assoc, hgk, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hι, hκ, Functor.map_comp, Functor.map_comp, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
    rw [split_map_assoc, tensorHom_def']
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hcap]
    simp [gq, gn]
  have h := key _ _ _ (pointEq ez) (pointEq ez') (pointEq ha) _ _ hη hev
  rw [← hf] at h
  simpa [topEnd, bottomEnd, capBehind, Linear.smul_comp, Linear.comp_smul] using h

/-- At a corner an end goes from the bottom sheet to the top one: the pair is the cup of the new
end, the cap the fold of the corner point, times the twist of the top sheet if the end runs
against the curve. -/
theorem pointCorner_bottomTop {p : M × Bool} {a z' : α} (ha : pt a = p) (hz' : τ z' = σ a)
    (ea : pt (σ a) = opposite p) (ez' : pt z' = p) (x : T.Obj) :
    letI := B.braidedCategory
    (bif p.2 then (1 : ℂ) else turnPhase B true p.1) • ((bottomEnd ha).inv ▷ x ≫
        (tensor T.Obj).map (X := ((pointObj T (pt a), 𝟙_ T.Obj) : T.Obj × T.Obj))
          (Y := (𝟙_ T.Obj, pointObj T (pt z')) ⊗ (pointObj T (pt a), pointObj T (pt (σ a))))
          ((λ_ _).inv, cupAt hτ z' ≫ _ ◁ eqToHom (congrArg (fun b => pointObj T (pt b)) hz'))
          ▷ x ≫
        split _ _ x ≫
        (tensor T.Obj).obj (𝟙_ T.Obj, pointObj T (pt z')) ◁
          capBehind (k := (pointObj T (pt a), pointObj T (pt (σ a)))) (foldCap hσ B a) x ≫
          (topEnd ez').hom ▷ x) =
      (BraidSlide.crossing false (pointObj T p) x).hom ≫
        (BraidSlide.crossing true (pointObj T p) x).inv := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hη : (cupAt hτ z' ≫ pointObj T (pt z') ◁
      eqToHom (congrArg (fun b => pointObj T (pt b)) hz')) ≫
        ((pointEq ez').hom ⊗ₘ (pointEq ea).hom) = cup p := by
    have key : ∀ (y : α) (h : τ z' = y) (ey : pt y = opposite p),
        (cupAt hτ z' ≫ pointObj T (pt z') ◁
          eqToHom (congrArg (fun b => pointObj T (pt b)) h)) ≫
            ((pointEq ez').hom ⊗ₘ (pointEq ey).hom) = cup p := by
      rintro _ rfl ey
      simpa using cupAt_eq_cup (T := T) hτ ez' ey
    exact key _ hz' ea
  have hev : ((pointEq (T := T) ha).inv ⊗ₘ (pointEq ea).inv) ≫
      ((bif p.2 then (1 : ℂ) else turnPhase B true p.1) • foldCap hσ B a) =
      (β_ (pointObj T (opposite p)) (pointObj T p)).inv ≫ endCap T p := by
    rw [braiding_inv_comp_endCap]
    have key : ∀ (q q' : M × Bool) (h : opposite q = q') (hq : q = p) (hq' : q' = opposite p),
        ((pointEq (T := T) hq).inv ⊗ₘ (pointEq hq').inv) ≫
          ((bif p.2 then (1 : ℂ) else turnPhase B true p.1) •
            (bif q.2 then T.topologicalSpin B q.1 else 1) •
              adjointHom (cup q ≫ pointObj T q ◁ eqToHom (congrArg (pointObj T) h))) =
          T.topologicalSpin B p.1 • adjointHom (cup p) := by
      rintro ⟨t, _ | _⟩ _ h rfl rfl <;> simp [pointEq, turnPhase]
    exact key _ _ (hσ a).symm ha ea
  have key : ∀ (A At N : T.Obj) (e₁ : A ≅ pointObj T p) (e₂ : N ≅ pointObj T p)
      (e₃ : At ≅ pointObj T (opposite p)) (η' : 𝟙_ T.Obj ⟶ N ⊗ At) (ev' : A ⊗ At ⟶ 𝟙_ T.Obj),
      η' ≫ (e₂.hom ⊗ₘ e₃.hom) = cup p →
      (e₁.inv ⊗ₘ e₃.inv) ≫ ev' =
        (β_ (pointObj T (opposite p)) (pointObj T p)).inv ≫ endCap T p →
      (ρ_ A ≪≫ e₁).inv ▷ x ≫
          (tensor T.Obj).map (X := ((A, 𝟙_ T.Obj) : T.Obj × T.Obj))
            (Y := (𝟙_ T.Obj, N) ⊗ (A, At)) ((λ_ A).inv, η') ▷ x ≫
          split _ _ x ≫
          (tensor T.Obj).obj (𝟙_ T.Obj, N) ◁ capBehind (k := (A, At)) ev' x ≫
            (λ_ N ≪≫ e₂).hom ▷ x =
        (BraidSlide.crossing false (pointObj T p) x).hom ≫
          (BraidSlide.crossing true (pointObj T p) x).inv := by
    intro A At N e₁ e₂ e₃ η' ev' h₁ h₂
    have hc := corner_bottomTop (cup p) (endCap T p) (cup_endCap_zigzag p) x
    rw [← hc, ← h₁, ← h₂]
    let gq : ((pointObj T p, 𝟙_ T.Obj) : T.Obj × T.Obj) ⟶ (A, 𝟙_ T.Obj) := (e₁.inv, 𝟙 _)
    let gn : ((𝟙_ T.Obj, N) : T.Obj × T.Obj) ⟶ (𝟙_ T.Obj, pointObj T p) := (𝟙 _, e₂.hom)
    let gk : ((A, At) : T.Obj × T.Obj) ⟶ (pointObj T p, pointObj T (opposite p)) :=
      (e₁.hom, e₃.hom)
    let gk' : ((pointObj T p, pointObj T (opposite p)) : T.Obj × T.Obj) ⟶ (A, At) :=
      (e₁.inv, e₃.inv)
    have hι : (((λ_ (pointObj T p)).inv, η' ≫ (e₂.hom ⊗ₘ e₃.hom)) :
        ((pointObj T p, 𝟙_ T.Obj) : T.Obj × T.Obj) ⟶
          (𝟙_ T.Obj, pointObj T p) ⊗ (pointObj T p, pointObj T (opposite p))) =
        gq ≫ (((λ_ A).inv, η') : ((A, 𝟙_ T.Obj) : T.Obj × T.Obj) ⟶
          (𝟙_ T.Obj, N) ⊗ (A, At)) ≫ (gn ⊗ₘ gk) :=
      Prod.ext (by simp [gq, gn, gk]) (by simp [gq, gn, gk])
    have hκ : ((e₁.inv ⊗ₘ e₃.inv) ≫ ev' : _ ⟶ 𝟙_ T.Obj) = (tensor T.Obj).map gk' ≫ ev' := rfl
    have hgk : gk ≫ gk' = 𝟙 _ := Prod.ext (by simp [gk, gk']) (by simp [gk, gk'])
    have hcap : (tensor T.Obj).map gk ▷ x ≫
        capBehind (k := (pointObj T p, pointObj T (opposite p)))
          ((tensor T.Obj).map gk' ≫ ev') x = capBehind (k := (A, At)) ev' x := by
      rw [capBehind, capBehind, half_naturality_left_assoc, ← whiskerLeft_comp_assoc x,
        ← Functor.map_comp_assoc, hgk, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hι, hκ, Functor.map_comp, Functor.map_comp, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
    rw [split_map_assoc, tensorHom_def']
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hcap]
    simp [gq, gn]
  have h := key _ _ _ (pointEq ha) (pointEq ez') (pointEq ea) _ _ hη hev
  simpa [topEnd, bottomEnd, capBehind, Linear.smul_comp, Linear.comp_smul] using h

/-- The fold of one point is its fold. -/
theorem map_rightUnitor_inv_rimCap (a : α) :
    letI := B.braidedCategory
    (tensor T.Obj).map (X := (pointObj T (pt a), pointObj T (pt (σ a))))
        (Y := (pointsObj T pt [a], pointsObj T pt ([a].map σ)))
        ((ρ_ _).inv, (ρ_ _).inv) ≫ rimCap hσ B [a] = foldCap hσ B a := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have key : ∀ (P Q : T.Obj) (κ : P ⊗ Q ⟶ 𝟙_ T.Obj),
      ((ρ_ P).inv ⊗ₘ (ρ_ Q).inv) ≫ tensorδ P Q (𝟙_ T.Obj) (𝟙_ T.Obj) ≫
        (κ ⊗ₘ (λ_ (𝟙_ T.Obj)).hom) ≫ (λ_ _).hom = κ := fun P Q κ => by
    simp only [tensorδ, tensorHom_def, braiding_inv_tensorUnit_right]
    monoidal
  refine Eq.trans ?_ (key _ _ (foldCap hσ B a))
  rfl

end LatticeConjectures.Modular
