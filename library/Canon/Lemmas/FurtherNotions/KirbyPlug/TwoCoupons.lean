/-
The value of a ribbon diagram as a function of the colours of two coupons.
-/
import Canon.Lemmas.DefectTQFT.CouponChange.Value

/-!
# Two coupons of a ribbon diagram

The value of a ribbon diagram depends on the colours of two of its coupons only through their tensor
product.

## Main results

* `FurtherNotions.KirbyPlug.presentedVal_eq_of_tensorHom_eq`: two diagrams that differ in the colours of
  two coupons have the same value if the tensor products of these colours agree.
-/

open CategoryTheory MonoidalCategory Set Autonomous Relation RibbonGraphB TangleB.RibbonCat
open DefectTQFT.RT

universe v u

noncomputable section

namespace FurtherNotions.KirbyPlug

variable {V : Type u} [Category.{v} V]

/-- A morphism between the objects of another arrow. -/
theorem exists_mk_eq {X Y X' Y' : V} {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : Arrow.mk f' = Arrow.mk f)
    (g : X ⟶ Y) : ∃ g' : X' ⟶ Y', Arrow.mk g' = Arrow.mk g := by
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  exact ⟨g, rfl⟩

variable [MonoidalCategory V]

section Algebra

variable [BraidedCategory V]

/-- Morphisms whiskered between fixed morphisms, tensored, depend only on the tensor product. -/
theorem tensorHom_whisker_congr {P W S S₁ T₁ T Q P' W' S' S₁' T₁' T' Q' : V}
    {L : P ⟶ W ⊗ S₁} {M : S₁ ⟶ S} {N : T ⟶ T₁} {R : W ⊗ T₁ ⟶ Q}
    {L' : P' ⟶ W' ⊗ S₁'} {M' : S₁' ⟶ S'} {N' : T' ⟶ T₁'} {R' : W' ⊗ T₁' ⟶ Q'}
    {f g : S ⟶ T} {f' g' : S' ⟶ T'} (h : f ⊗ₘ f' = g ⊗ₘ g') :
    (L ≫ W ◁ (M ≫ f ≫ N) ≫ R) ⊗ₘ (L' ≫ W' ◁ (M' ≫ f' ≫ N') ≫ R') =
      (L ≫ W ◁ (M ≫ g ≫ N) ≫ R) ⊗ₘ (L' ≫ W' ◁ (M' ≫ g' ≫ N') ≫ R') := by
  have e : ∀ (x : S ⟶ T) (y : S' ⟶ T'), (W ◁ x) ⊗ₘ (W' ◁ y) =
      tensorμ W S W' S' ≫ (W ⊗ W') ◁ (x ⊗ₘ y) ≫ tensorδ W T W' T' := fun x y => by
    have := tensorμ_natural (𝟙 W) x (𝟙 W') y
    rw [id_tensorHom, id_tensorHom, id_tensorHom_id, id_tensorHom] at this
    rw [← Category.assoc, ← this, Category.assoc, tensorμ_tensorδ, Category.comp_id]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← tensorHom_comp_tensorHom, e, h]

end Algebra

/-- Two morphisms from the unit side by side may be put in one after the other, in either order. -/
theorem unit_comp_tensorHom {X Y Z : V} (f : 𝟙_ V ⟶ X) (g : 𝟙_ V ⟶ Y) (r : X ⊗ Y ⟶ Z) :
    (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ r = f ≫ (ρ_ X).inv ≫ X ◁ g ≫ r ∧
      (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ r = g ≫ (λ_ Y).inv ≫ f ▷ Y ≫ r := by
  constructor
  · simp [MonoidalCategory.tensorHom_def, unitors_inv_equal]
  · simp [tensorHom_def']

variable [RightRigidCategory V] {A B : Boundary V} {D : Diagram A B}

/-- The product of the plugs, as a function of one of them, is the composition with a morphism. -/
theorem exists_plugs_eq_comp (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    {c : Fin D.graph.coupons} : ∀ {σ : List (Fin D.graph.coupons)}, σ.Nodup → c ∈ σ →
      ∃ m : listObj signedObj (D.footWord c) ⟶ listObj signedObj (D.footWords σ),
        ∀ q, (∀ d ∈ σ, d ≠ c → q d = p d) → D.plugs q σ = q c ≫ m
  | [], _, h => absurd h List.not_mem_nil
  | d :: σ, hσ, hc => by
    obtain ⟨hd, hσ⟩ := List.nodup_cons.1 hσ
    by_cases hdc : d = c
    · subst hdc
      refine ⟨(ρ_ _).inv ≫ _ ◁ D.plugs p σ ≫
        (appIso signedObj (D.footWord d) (D.footWords σ)).inv, fun q hq => ?_⟩
      rw [← plugs_congr D fun c' hc' => hq c' (List.mem_cons_of_mem _ hc') fun e => hd (e ▸ hc')]
      exact (unit_comp_tensorHom _ _ _).1
    · obtain ⟨m, hm⟩ := exists_plugs_eq_comp p hσ ((List.mem_cons.1 hc).resolve_left (Ne.symm hdc))
      refine ⟨m ≫ (λ_ _).inv ≫ p d ▷ _ ≫
        (appIso signedObj (D.footWord d) (D.footWords σ)).inv, fun q hq => ?_⟩
      rw [← Category.assoc, ← hm q fun c' hc' => hq c' (List.mem_cons_of_mem _ hc'),
        ← hq d List.mem_cons_self hdc]
      exact (unit_comp_tensorHom _ _ _).2

variable [BraidedCategory V]

/-- The product of the plugs depends on two of them only through their tensor product. -/
theorem plugs_eq_of_tensorHom_eq {p q : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)}
    {c c' : Fin D.graph.coupons} (hne : c ≠ c') (hpq : ∀ d, d ≠ c → d ≠ c' → p d = q d)
    (h : p c ⊗ₘ p c' = q c ⊗ₘ q c') : ∀ {σ : List (Fin D.graph.coupons)}, σ.Nodup → c ∈ σ → c' ∈ σ →
      D.plugs p σ = D.plugs q σ
  | [], _, h, _ => absurd h List.not_mem_nil
  | d :: σ, hσ, hc, hc' => by
    have key : ∀ {a b : Fin D.graph.coupons}, a ≠ b → (∀ d, d ≠ a → d ≠ b → p d = q d) →
        p a ⊗ₘ p b = q a ⊗ₘ q b → (a :: σ).Nodup → b ∈ σ →
          D.plugs p (a :: σ) = D.plugs q (a :: σ) := fun {a b} hab hpq h hσ hb => by
      obtain ⟨ha, hσ⟩ := List.nodup_cons.1 hσ
      obtain ⟨m, hm⟩ := exists_plugs_eq_comp p hσ hb
      have h₁ := hm p fun _ _ _ => rfl
      have h₂ := hm q fun d hd hdb => (hpq d (fun e => ha (e ▸ hd)) hdb).symm
      have e : ∀ {f : 𝟙_ V ⟶ listObj signedObj (D.footWord a)}
          {g : 𝟙_ V ⟶ listObj signedObj (D.footWord b)},
          f ⊗ₘ (g ≫ m) = (f ⊗ₘ g) ≫ _ ◁ m := fun {f g} => by simp [MonoidalCategory.tensorHom_def]
      show _ ≫ (p a ⊗ₘ D.plugs p σ) ≫ _ = _ ≫ (q a ⊗ₘ D.plugs q σ) ≫ _
      rw [h₁, h₂, e, e, h]
    by_cases hdc : d = c
    · subst hdc
      exact key hne hpq h hσ ((List.mem_cons.1 hc').resolve_left (Ne.symm hne))
    by_cases hdc' : d = c'
    · subst hdc'
      refine key (Ne.symm hne) (fun x h₁ h₂ => hpq x h₂ h₁) ?_ hσ
        ((List.mem_cons.1 hc).resolve_left hne)
      rw [← cancel_epi (β_ (𝟙_ V) (𝟙_ V)).hom, ← BraidedCategory.braiding_naturality,
        ← BraidedCategory.braiding_naturality, h]
    · show _ ≫ (p d ⊗ₘ D.plugs p σ) ≫ _ = _ ≫ (q d ⊗ₘ D.plugs q σ) ≫ _
      rw [hpq d hdc hdc', plugs_eq_of_tensorHom_eq hne hpq h (List.nodup_cons.1 hσ).2
        ((List.mem_cons.1 hc).resolve_left (Ne.symm hdc))
        ((List.mem_cons.1 hc').resolve_left (Ne.symm hdc'))]

variable [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)
  (hA : A.IsCentred) (hB : B.IsCentred)

variable (D) in
/-- The value of a diagram without annuli depends on the colours of two of its coupons only through
their tensor product. -/
theorem val_withCoupon_congr (hD : ∀ r, D.graph.annular r = false) {c c' : Fin D.graph.coupons}
    (hne : c ≠ c') {p q : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true}
    {p' q' : D.graph.baseColour D.colouring.ribbon c' false ⟶
      D.graph.baseColour D.colouring.ribbon c' true} (h : p ⊗ₘ p' = q ⊗ₘ q') :
    (withCoupon (withCoupon D c p) c' p').val hθ hA hB =
      (withCoupon (withCoupon D c q) c' q').val hθ hA hB := by
  obtain ⟨X⟩ : Nonempty D.Cutting := D.nonempty_cutting
  let E := fun (x : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true)
      (x' : D.graph.baseColour D.colouring.ribbon c' false ⟶
        D.graph.baseColour D.colouring.ribbon c' true) => withCoupon (withCoupon D c x) c' x'
  have e := fun x x' => Diagram.val_eq_cutting_val hθ (D := E x x') hD hA hB
    (cuttingWithCoupon (D := withCoupon D c x) c' x' (cuttingWithCoupon c x X))
  let P : _ → _ → ∀ d, 𝟙_ V ⟶ listObj signedObj (D.footWord d) := fun x x' d => (E x x').plug θ d
  let F : ∀ d, (D.graph.baseColour D.colouring.ribbon d false ⟶
      D.graph.baseColour D.colouring.ribbon d true) → (𝟙_ V ⟶ listObj signedObj (D.footWord d)) :=
    fun d x => (wordPairing θ (D.baseWord d false)).coevaluation' ≫
      listObj signedObj (D.baseWord d false).reverse ◁
        (((tensorListIso signedObj (flipWord (D.baseWord d false))).inv ≫
          eqToHom (congrArg tensorList (D.map_signedObj_flipWord_baseWord d))) ≫ x ≫
            eqToHom (congrArg tensorList (D.map_signedObj_baseWord_true d).symm) ≫
              (tensorListIso signedObj (D.baseWord d true)).hom) ≫
        (appIso signedObj (D.baseWord d false).reverse (D.baseWord d true)).inv
  have hP : ∀ x x' d, P x x' d = F d ((E x x').colouring.coupon d) := fun x x' d => by
    simp only [P, F, Diagram.plug, Diagram.couponHom, Category.assoc]
    rfl
  have hc : ∀ x x', (E x x').colouring.coupon c = x := fun x x' =>
    (coupon_withCoupon_ne (withCoupon D c x) c' x' hne).trans (coupon_withCoupon_self D c x)
  have hc' : ∀ x x', (E x x').colouring.coupon c' = x' := fun x x' =>
    coupon_withCoupon_self (withCoupon D c x) c' x'
  have key : D.plugs (P p p') X.order = D.plugs (P q q') X.order := by
    refine plugs_eq_of_tensorHom_eq hne (fun d h₁ h₂ => ?_) ?_ X.order_nodup (X.isFootOrder.1 c)
      (X.isFootOrder.1 c')
    · have hd : ∀ x x', (E x x').colouring.coupon d = D.colouring.coupon d := fun x x' =>
        (coupon_withCoupon_ne (withCoupon D c x) c' x' h₂).trans (coupon_withCoupon_ne D c x h₁)
      rw [hP, hP, hd, hd]
    · rw [hP, hP, hP, hP, hc, hc, hc', hc']
      exact tensorHom_whisker_congr h
  rw [e, e, Diagram.Cutting.val_eq, Diagram.Cutting.val_eq]
  unfold Diagram.plugInsert
  simp only [Category.assoc]
  have hs := fun x x' => (plugs_withCoupon (withCoupon D c x) (c := c') x' (P x x')
    X.order).trans (plugs_withCoupon D x (P x x') X.order)
  have hz := hs p p'
  rw [key, ← hs q q'] at hz
  exact congrArg (fun T => A.evalObjIso.hom ≫ (ρ_ _).inv ≫ T) (insert_congr hz _ _)

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] in
/-- Erasing marks commutes with a change of the colours of two coupons. -/
theorem exists_erases_withCoupon {W : Diagram A B} (hD : ReflTransGen (Diagram.ErasesIn univ) W D)
    {c c' : Fin D.graph.coupons} (hne : c ≠ c') :
    ∃ d d' : Fin W.graph.coupons, d ≠ d' ∧
      Arrow.mk (W.colouring.coupon d) = Arrow.mk (D.colouring.coupon c) ∧
      Arrow.mk (W.colouring.coupon d') = Arrow.mk (D.colouring.coupon c') ∧
      ∀ p p' q q', Arrow.mk q = Arrow.mk p → Arrow.mk q' = Arrow.mk p' →
        ReflTransGen (Diagram.ErasesIn univ) (withCoupon (withCoupon W d q) d' q')
          (withCoupon (withCoupon D c p) c' p') := by
  induction hD with
  | refl =>
    refine ⟨c, c', hne, rfl, rfl, fun p p' q q' h h' => ?_⟩
    rw [(Arrow.mk_inj _ _).1 h, (Arrow.mk_inj _ _).1 h']
  | @tail Y Z _ hYZ ih =>
    obtain ⟨m, x₀, x₁, hm, -⟩ := hYZ
    obtain ⟨e, he, hpl, harr⟩ := exists_coupon_of_isErasure hm c
    obtain ⟨e', he', hpl', harr'⟩ := exists_coupon_of_isErasure hm c'
    have hee : e ≠ e' := by
      rintro rfl
      exact hne (eq_of_range_plaque_eq Z (congrArg range (hpl.symm.trans hpl')))
    obtain ⟨d, d', hd, h, h', H⟩ := ih hee
    refine ⟨d, d', hd, h.trans harr, h'.trans harr', fun p p' q q' hq hq' => ?_⟩
    obtain ⟨r, hr⟩ := exists_mk_eq harr p
    obtain ⟨r', hr'⟩ := exists_mk_eq harr' p'
    exact (H r r' q q' (hq.trans hr.symm) (hq'.trans hr'.symm)).tail ⟨m, x₀, x₁,
      isErasure_withCoupon (isErasure_withCoupon hm he hpl hr) he' hpl' hr', subset_univ _⟩

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] [RightRigidCategory V] in
/-- Equal tensor products stay equal when the objects are replaced by equal ones. -/
theorem exists_tensorHom_eq {X Y X' Y' X₁ Y₁ X₁' Y₁' : V} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : X₁ ⟶ Y₁} {g' : X₁' ⟶ Y₁'} (e : Arrow.mk g = Arrow.mk f) (e' : Arrow.mk g' = Arrow.mk f')
    {p q : X ⟶ Y} {p' q' : X' ⟶ Y'} (h : p ⊗ₘ p' = q ⊗ₘ q') :
    ∃ (r s : X₁ ⟶ Y₁) (r' s' : X₁' ⟶ Y₁'), r ⊗ₘ r' = s ⊗ₘ s' ∧ Arrow.mk r = Arrow.mk p ∧
      Arrow.mk s = Arrow.mk q ∧ Arrow.mk r' = Arrow.mk p' ∧ Arrow.mk s' = Arrow.mk q' := by
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 e
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 e'
  exact ⟨p, q, p', q', h, rfl, rfl, rfl, rfl⟩

variable (D) in
/-- The value of a diagram depends on the colours of two of its coupons only through their tensor
product. -/
theorem presentedVal_withCoupon_congr {c c' : Fin D.graph.coupons}
    (hne : c ≠ c') {p q : D.graph.baseColour D.colouring.ribbon c false ⟶
      D.graph.baseColour D.colouring.ribbon c true}
    {p' q' : D.graph.baseColour D.colouring.ribbon c' false ⟶
      D.graph.baseColour D.colouring.ribbon c' true} (h : p ⊗ₘ p' = q ⊗ₘ q') :
    (withCoupon (withCoupon D c p) c' p').presentedVal hθ hA hB =
      (withCoupon (withCoupon D c q) c' q').presentedVal hθ hA hB := by
  obtain ⟨W, hW, hch⟩ := D.exists_presents
  obtain ⟨d, d', hd, e, e', H⟩ := exists_erases_withCoupon hch hne
  obtain ⟨r, s, r', s', hrs, hr, hs, hr', hs'⟩ := exists_tensorHom_eq e e' h
  exact (Diagram.presentedVal_eq_of_presents (W := withCoupon (withCoupon W d r) d' r') hθ hA hB
    ⟨hW, H p p' r r' hr hr'⟩).trans <| (val_withCoupon_congr W hθ hA hB hW hd hrs).trans
      (Diagram.presentedVal_eq_of_presents (W := withCoupon (withCoupon W d s) d' s') hθ hA hB
        ⟨hW, H q q' s s' hs hs'⟩).symm

/-- **Two coupons.** Two diagrams that differ in the colours of two coupons have the same value if
the tensor products of these colours agree. -/
theorem presentedVal_eq_of_tensorHom_eq {D' : Diagram A B} (h₁ : D.figure.1 = D'.figure.1)
    {w w' : unitSquare → ℝ × ℝ × ℝ} (hw : w ≠ w') {X Y X' Y' : V} {p q : X ⟶ Y} {p' q' : X' ⟶ Y'}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow V)}
    (hD : D.figure.2 = insert (w, Arrow.mk p) (insert (w', Arrow.mk p') K))
    (hD' : D'.figure.2 = insert (w, Arrow.mk q) (insert (w', Arrow.mk q') K))
    (h : p ⊗ₘ p' = q ⊗ₘ q') : D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  have hinj : ∀ (E : Diagram A B), ∀ x ∈ E.figure.2, ∀ y ∈ E.figure.2, range x.1 = range y.1 →
      x = y := by
    rintro E _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ e
    obtain rfl := eq_of_range_plaque_eq E e
    rfl
  obtain ⟨c, hc⟩ : (w, Arrow.mk p) ∈ D.figure.2 := hD ▸ mem_insert _ _
  obtain ⟨c', hc'⟩ : (w', Arrow.mk p') ∈ D.figure.2 :=
    hD ▸ mem_insert_of_mem _ (mem_insert _ _)
  obtain ⟨rfl, e⟩ := Prod.mk.inj hc
  obtain ⟨rfl, e'⟩ := Prod.mk.inj hc'
  have hne : c ≠ c' := fun h => hw (h ▸ rfl)
  obtain ⟨r, s, r', s', hrs, hr, hs, hr', hs'⟩ := exists_tensorHom_eq e e' h
  have key : ∀ (E : Diagram A B) (a b : Arrow V), D.figure.1 = E.figure.1 → E.figure.2 =
      insert (unitSquare.domRestrict (D.plaque c), a)
        (insert (unitSquare.domRestrict (D.plaque c'), b) K) → ∀ r r', Arrow.mk r = a →
          Arrow.mk r' = b → (withCoupon (withCoupon D c r) c' r').figure = E.figure := by
    intro E a b h₁ hE r r' hr hr'
    have hK : ∀ d y, (unitSquare.domRestrict (D.plaque d), y) ∈ E.figure.2 →
        recolourSquare (range (unitSquare.domRestrict (D.plaque d))) y '' K = K := by
      refine fun d y hy => (image_congr fun x hx => ?_).trans (image_id K)
      by_cases hx' : range x.1 = range (unitSquare.domRestrict (D.plaque d))
      · obtain rfl := hinj E x (hE ▸ mem_insert_of_mem _ (mem_insert_of_mem _ hx)) _ hy hx'
        exact if_pos hx'
      · exact if_neg hx'
    have hr₁ : range (unitSquare.domRestrict (D.plaque c)) ≠
        range (unitSquare.domRestrict (D.plaque c')) := fun h => hne (eq_of_range_plaque_eq D h)
    refine Prod.ext h₁ ((figure_snd_withCoupon (withCoupon D c r) c' r').trans ?_)
    change recolourSquare (range (unitSquare.domRestrict (D.plaque c'))) _ '' _ = _
    rw [figure_snd_withCoupon, hr, hr', hD, hE, image_insert_eq, image_insert_eq, image_insert_eq,
      image_insert_eq, hK c a (hE ▸ mem_insert _ _),
      hK c' b (hE ▸ mem_insert_of_mem _ (mem_insert _ _))]
    simp only [recolourSquare, hr₁, hr₁.symm, ↓reduceIte]
  exact (Diagram.presentedVal_eq_of_figure_eq hθ hA hB (key D _ _ rfl hD r r' hr hr').symm).trans <|
    (presentedVal_withCoupon_congr D hθ hA hB hne hrs).trans
      (Diagram.presentedVal_eq_of_figure_eq hθ hA hB (key D' _ _ h₁ hD' s s' hs hs'))

end FurtherNotions.KirbyPlug

end
