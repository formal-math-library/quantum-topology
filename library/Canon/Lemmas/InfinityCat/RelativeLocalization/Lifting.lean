import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Lifting properties of restrictions to inverting maps

A map with the lifting property against boundary inclusions, over the maps that invert a class of
edges, has it against every monomorphism.  The property is kept by retracts, by pushouts, by
products with a simplicial set, and a monomorphism has it if its composite with a map that has it
does and every vertex is in its image.

## Main results

* `InfinityCat.LocalizationExistence.LiftsInverting.exists_extension`: lifting against subcomplexes.
* `InfinityCat.LocalizationExistence.LiftsInverting.of_retract`, `.of_isPushout`, `.whiskerRight`.
* `InfinityCat.LocalizationExistence.LiftsInverting.cancel_left`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

namespace InfinityCat.LocalizationExistence

variable {X Y Z K E : SSet.{u}} {S : X _⦋1⦌ → Prop} {i : X ⟶ Y}

/-- The map of a vertex of a curried map is the slice of the map at that vertex. -/
theorem homOfVertex_curry_app (V : X ⊗ K ⟶ E) (k : K _⦋0⦌) :
    homOfVertex ((curry V).app _ k) = lift (𝟙 X) (SSet.const k) ≫ V := by
  conv_rhs => rw [← uncurry_curry V]
  rw [homOfVertex, uncurry_eq, uncurry_eq, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc,
    const_comp, SSet.yonedaEquiv_symm_zero, comp_const]

/-- **The lifting property extends to all monomorphisms.** -/
theorem LiftsInverting.exists_extension (hi : LiftsInverting S i) [Quasicategory E]
    (B : K.Subcomplex) (U : Y ⊗ (B : SSet.{u}) ⟶ E) (V : X ⊗ K ⟶ E)
    (h : (i ▷ (B : SSet.{u})) ≫ U = (X ◁ B.ι) ≫ V)
    (hV : ∀ k, InvertsEdges S (lift (𝟙 X) (SSet.const k) ≫ V)) :
    ∃ W : Y ⊗ K ⟶ E, (Y ◁ B.ι) ≫ W = U ∧ (i ▷ K) ≫ W = V := by
  let T := ((ihom X).obj E).fullSubcomplex fun G => InvertsEdges S (homOfVertex G)
  let P := (pre i).app E
  let T' : ((ihom Y).obj E).Subcomplex := T.preimage P
  let r : (T' : SSet.{u}) ⟶ (T : SSet.{u}) := Subcomplex.lift (T'.ι ≫ P) (by
    rintro m _ ⟨x, rfl⟩
    exact x.2)
  have hr : modelCategoryQuillen.I.rlp r := by
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {u v} sq => ?_⟩
    obtain ⟨w, hw₁, hw₂⟩ := hi E n (u ≫ T'.ι) (v ≫ T.ι) (by
      simpa only [Category.assoc, show r ≫ T.ι = T'.ι ≫ P from rfl] using sq.w =≫ T.ι) fun k => by
        exact (vertex_mem_fullSubcomplex_iff_pred _ _).1 (v.app _ k).2
    have hmem : Subcomplex.range w ≤ T' := by
      rintro m _ ⟨x, rfl⟩
      have : (w ≫ P).app m x ∈ T.obj m := by
        rw [hw₂]
        exact (v.app m x).2
      exact this
    exact ⟨⟨⟨Subcomplex.lift w hmem, by rw [← cancel_mono T'.ι, Category.assoc,
      Subcomplex.lift_ι, hw₁], by rw [← cancel_mono T.ι, Category.assoc,
        show r ≫ T.ι = T'.ι ≫ P from rfl, ← Category.assoc, Subcomplex.lift_ι, hw₂]⟩⟩⟩
  rw [← rlp_monomorphisms] at hr
  have hv : Subcomplex.range (curry V) ≤ T := by
    rintro m _ ⟨x, rfl⟩
    refine (mem_fullSubcomplex_iff_vertices _ _).2 fun f => ?_
    rw [← NatTrans.naturality_apply, homOfVertex_curry_app]
    exact hV _
  have hw : curry U ≫ P = B.ι ≫ curry V := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry, h]
  have hu : Subcomplex.range (curry U) ≤ T' := by
    rintro m _ ⟨x, rfl⟩
    have : (curry U ≫ P).app m x ∈ T.obj m := by
      rw [hw]
      exact hv _ ⟨_, rfl⟩
    exact this
  have sq : CommSq (Subcomplex.lift (curry U) hu) B.ι r (Subcomplex.lift (curry V) hv) :=
    ⟨by rw [← cancel_mono T.ι, Category.assoc, show r ≫ T.ι = T'.ι ≫ P from rfl,
      ← Category.assoc, Subcomplex.lift_ι, hw, Category.assoc, Subcomplex.lift_ι]⟩
  have := hr B.ι (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨uncurry (sq.lift ≫ T'.ι), ?_, ?_⟩
  · rw [← uncurry_natural_left, ← Category.assoc, sq.fac_left, Subcomplex.lift_ι, uncurry_curry]
  · rw [← uncurry_pre_app, Category.assoc, show T'.ι ≫ P = r ≫ T.ι from rfl, ← Category.assoc,
      sq.fac_right, Subcomplex.lift_ι, uncurry_curry]

/-- The lifting property may be proved with uncurried maps. -/
theorem liftsInverting_of_uncurried
    (h : ∀ (E : SSet.{u}) [Quasicategory E] (n : ℕ) (U : Y ⊗ (∂Δ[n] : SSet.{u}) ⟶ E)
      (V : X ⊗ Δ[n] ⟶ E), (i ▷ _) ≫ U = (X ◁ ∂Δ[n].ι) ≫ V →
      (∀ k, InvertsEdges S (lift (𝟙 X) (SSet.const k) ≫ V)) →
      ∃ W : Y ⊗ Δ[n] ⟶ E, (Y ◁ ∂Δ[n].ι) ≫ W = U ∧ (i ▷ _) ≫ W = V) :
    LiftsInverting S i := by
  intro E _ n u v huv hv
  obtain ⟨W, hW₁, hW₂⟩ := h E n (uncurry u) (uncurry v)
    (by rw [← uncurry_pre_app, huv, uncurry_natural_left]) fun k => by
      rw [← homOfVertex_curry_app, curry_uncurry]
      exact hv k
  refine ⟨curry W, ?_, ?_⟩
  · rw [← curry_natural_left, hW₁, curry_uncurry]
  · rw [curry_pre_app, hW₂, curry_uncurry]

/-- The slice of a restricted map. -/
theorem lift_const_whiskerRight {A : SSet.{u}} (f : A ⟶ X) (k : K _⦋0⦌) (V : X ⊗ K ⟶ E) :
    lift (𝟙 A) (SSet.const k) ≫ (f ▷ K) ≫ V = f ≫ lift (𝟙 X) (SSet.const k) ≫ V := by
  rw [lift_whiskerRight_assoc, ← Category.assoc f, comp_lift, comp_const, Category.id_comp,
    Category.comp_id]

/-- The naturality of a map out of a product, at a pair. -/
theorem naturality_pair (V : X ⊗ K ⟶ E) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (x : X.obj m)
    (y : K.obj m) : V.app m' (X.map θ x, K.map θ y) = E.map θ (V.app m (x, y)) :=
  NatTrans.naturality_apply V θ ((x, y) : (X ⊗ K : SSet.{u}).obj m)

/-- The lifting property passes to retracts. -/
theorem LiftsInverting.of_retract {X' Y' : SSet.{u}} {i' : X' ⟶ Y'} (hi : LiftsInverting S i)
    (R : RetractArrow i' i) {S' : X' _⦋1⦌ → Prop}
    (hS : ∀ (E : SSet.{u}) [Quasicategory E] (G : X' ⟶ E),
      InvertsEdges S' G → InvertsEdges S (R.r.left ≫ G)) :
    LiftsInverting S' i' := by
  refine liftsInverting_of_uncurried fun E _ n U V hUV hV => ?_
  let a : X' ⟶ X := R.i.left
  let b : X ⟶ X' := R.r.left
  let c : Y' ⟶ Y := R.i.right
  let d : Y ⟶ Y' := R.r.right
  have hab : a ≫ b = 𝟙 X' := R.retract_left
  have hcd : c ≫ d = 𝟙 Y' := R.retract_right
  have hr : i ≫ d = b ≫ i' := R.r.w.symm
  have hl : i' ≫ c = a ≫ i := R.i.w.symm
  obtain ⟨W, hW₁, hW₂⟩ := hi.exists_extension ∂Δ[n] ((d ▷ _) ≫ U) ((b ▷ _) ≫ V) (by
      rw [← comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, hUV, whisker_exchange_assoc])
    fun k => by
      rw [lift_const_whiskerRight]
      exact hS E _ (hV k)
  refine ⟨(c ▷ _) ≫ W, ?_, ?_⟩
  · rw [whisker_exchange_assoc, hW₁, ← comp_whiskerRight_assoc, hcd, id_whiskerRight,
      Category.id_comp]
  · rw [← comp_whiskerRight_assoc, hl, comp_whiskerRight_assoc, hW₂, ← comp_whiskerRight_assoc,
      hab, id_whiskerRight, Category.id_comp]

/-- The lifting property passes along isomorphisms of maps, with the image class. -/
theorem LiftsInverting.of_isIso {X' Y' : SSet.{u}} {i' : X' ⟶ Y'} (hi : LiftsInverting S i)
    (e : X ⟶ X') (e' : Y ⟶ Y') [IsIso e] [IsIso e'] (w : i ≫ e' = e ≫ i') :
    LiftsInverting (fun a => ∃ c, S c ∧ e.app _ c = a) i' :=
  hi.of_retract
    (R :=
      { i := Arrow.homMk (inv e) (inv e')
          (show inv e ≫ i = i' ≫ inv e' by
            rw [IsIso.eq_comp_inv, Category.assoc, w, IsIso.inv_hom_id_assoc])
        r := Arrow.homMk e e' w.symm
        retract := Arrow.hom_ext _ _ (IsIso.inv_hom_id e) (IsIso.inv_hom_id e') })
    fun _ _ _ hG c hc => hG _ ⟨c, hc, rfl⟩

/-- The lifting property is kept by pushouts. -/
theorem LiftsInverting.of_isPushout {X' Y' : SSet.{u}} {g : X ⟶ X'} {i' : X' ⟶ Y'}
    {g' : Y ⟶ Y'} (sq : IsPushout g i i' g') (hi : LiftsInverting S i) {S' : X' _⦋1⦌ → Prop}
    (hS : ∀ (E : SSet.{u}) [Quasicategory E] (G : X' ⟶ E),
      InvertsEdges S' G → InvertsEdges S (g ≫ G)) :
    LiftsInverting S' i' := by
  refine liftsInverting_of_uncurried fun E _ n U V hUV hV => ?_
  obtain ⟨W, hW₁, hW₂⟩ := hi.exists_extension ∂Δ[n] ((g' ▷ _) ≫ U) ((g ▷ _) ≫ V) (by
      rw [← comp_whiskerRight_assoc, ← sq.w, comp_whiskerRight_assoc, hUV,
        whisker_exchange_assoc]) fun k => by
      rw [lift_const_whiskerRight]
      exact hS E _ (hV k)
  let T := sq.desc (curry ((β_ _ _).hom ≫ V)) (curry ((β_ _ _).hom ≫ W)) (by
    rw [← curry_natural_left, ← curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, hW₂])
  have h₁ : (i' ▷ _) ≫ (β_ Y' Δ[n]).hom ≫ uncurry T = V := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, sq.inl_desc,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  have h₂ : (g' ▷ _) ≫ (β_ Y' Δ[n]).hom ≫ uncurry T = W := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, sq.inr_desc,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  refine ⟨(β_ Y' Δ[n]).hom ≫ uncurry T, ?_, h₁⟩
  refine (cancel_epi (β_ Y' (∂Δ[n] : SSet.{u})).inv).1 (curry_injective ?_)
  refine sq.hom_ext ?_ ?_
  · rw [← curry_natural_left, ← curry_natural_left,
      BraidedCategory.braiding_inv_naturality_right_assoc,
      BraidedCategory.braiding_inv_naturality_right_assoc, hUV, ← whisker_exchange_assoc, h₁]
  · rw [← curry_natural_left, ← curry_natural_left,
      BraidedCategory.braiding_inv_naturality_right_assoc,
      BraidedCategory.braiding_inv_naturality_right_assoc, ← whisker_exchange_assoc, h₂, hW₁]

/-- The lifting property is kept by products with a simplicial set. -/
theorem LiftsInverting.whiskerRight (hi : LiftsInverting S i) (P : SSet.{u}) :
    LiftsInverting (fun e => ∃ e' p, S e' ∧ e = (lift (𝟙 X) (SSet.const p)).app _ e')
      (i ▷ P) := by
  refine liftsInverting_of_uncurried fun E _ n U V hUV hV => ?_
  let B : (P ⊗ Δ[n] : SSet.{u}).Subcomplex := Subcomplex.preimage ∂Δ[n] (snd P Δ[n])
  let q : (B : SSet.{u}) ⟶ (∂Δ[n] : SSet.{u}) :=
    Subcomplex.lift (B.ι ≫ snd P Δ[n]) (by rintro m _ ⟨x, rfl⟩; exact x.2)
  let j : P ⊗ (∂Δ[n] : SSet.{u}) ⟶ (B : SSet.{u}) :=
    Subcomplex.lift (P ◁ ∂Δ[n].ι) (by rintro m _ ⟨x, rfl⟩; exact x.2.2)
  obtain ⟨W, hW₁, hW₂⟩ := hi.exists_extension B
    (lift (fst _ _) (snd _ _ ≫ B.ι ≫ fst _ _) |> fun a => lift a (snd _ _ ≫ q) ≫ U)
    ((α_ X P Δ[n]).inv ≫ V) (by
      ext m ⟨x, y⟩
      exact (congrArg (fun φ => φ.app m ((x, y.1.1), q.app m y)) hUV)) fun k e he => by
      have := hV k.2 ((lift (𝟙 X) (SSet.const k.1)).app _ e) ⟨e, k.1, he, rfl⟩
      exact this
  refine ⟨(α_ Y P Δ[n]).hom ≫ W, ?_, ?_⟩
  · ext m ⟨⟨y, p⟩, d⟩
    exact congrArg (fun φ => φ.app m (y, j.app m (p, d))) hW₁
  · ext m ⟨⟨x, p⟩, d⟩
    exact congrArg (fun φ => φ.app m (x, (p, d))) hW₂

/-- **Cancellation**: if `f` and `f ≫ h` have the lifting property, so does the monomorphism `h`
when every vertex is in its image and `f` is surjective on vertices. -/
theorem LiftsInverting.cancel_left {W : SSet.{u}} {f : X ⟶ Z} {h : Z ⟶ W} [Mono h]
    {T : Z _⦋1⦌ → Prop} (hf : LiftsInverting S f) (hfh : LiftsInverting S (f ≫ h))
    (hS : ∀ (E : SSet.{u}) [Quasicategory E] (G : Z ⟶ E),
      InvertsEdges T G → InvertsEdges S (f ≫ G))
    (hfv : Function.Surjective (f.app (op ⦋0⦌))) (hhv : Function.Surjective (h.app (op ⦋0⦌))) :
    LiftsInverting T h := by
  refine liftsInverting_of_uncurried fun E _ n U V hUV hV => ?_
  have hcond : ∀ k, InvertsEdges S (lift (𝟙 X) (SSet.const k) ≫ (f ▷ Δ[n]) ≫ V) := fun k => by
    rw [lift_const_whiskerRight]
    exact hS E _ (hV k)
  obtain ⟨G, hG₁, hG₂⟩ := hfh.exists_extension ∂Δ[n] U ((f ▷ _) ≫ V)
    (by rw [comp_whiskerRight_assoc, hUV, whisker_exchange_assoc]) hcond
  -- the homotopy from `V` to the restriction of `G`, constant on the source and on the boundary
  let K₁ : (Δ[n] ⊗ Δ[1] : SSet.{u}).Subcomplex := Subcomplex.preimage ∂Δ[1] (snd _ _)
  let K₂ : (Δ[n] ⊗ Δ[1] : SSet.{u}).Subcomplex := Subcomplex.preimage ∂Δ[n] (fst _ _)
  let V' : Z ⊗ Δ[n] ⟶ E := (h ▷ _) ≫ G
  have hends : ∀ (m : SimplexCategoryᵒᵖ) (z : Z.obj m) (d : (∂Δ[n] : SSet.{u}).obj m),
      V.app m (z, d.1) = V'.app m (z, d.1) := fun m z d =>
    (congrArg (fun φ => φ.app m (z, d)) hUV).symm.trans
      (congrArg (fun φ => φ.app m (h.app m z, d)) hG₁).symm
  classical
  let T₁ : Z ⊗ (K₁ : SSet.{u}) ⟶ E :=
    { app := fun m => ↾fun x =>
        if stdSimplex.asOrderHom x.2.1.2 0 = 0 then V.app m (x.1, x.2.1.1)
          else V'.app m (x.1, x.2.1.1)
      naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun x => by
        obtain ⟨z, ⟨⟨d, t⟩, ht⟩⟩ := x
        obtain ⟨c, hc⟩ := SSet.HomSpaceKan.exists_boundary_eq ⟨t, ht⟩
        change (if stdSimplex.asOrderHom t (θ.unop.toOrderHom 0) = 0 then _ else _) =
          E.map θ (if stdSimplex.asOrderHom t 0 = 0 then _ else _)
        rw [hc, hc]
        split_ifs
        exacts [naturality_pair V θ z d, naturality_pair V' θ z d] }
  obtain ⟨U', hU'₁, hU'₂⟩ := exists_glue
    (Subcomplex.preimage K₁ (snd Z (Δ[n] ⊗ Δ[1])))
    (Subcomplex.preimage K₂ (snd Z (Δ[n] ⊗ Δ[1])))
    (Subcomplex.preimage (K₁ ⊔ K₂) (snd Z (Δ[n] ⊗ Δ[1]))) (fun m x hx => hx)
    ({ app := fun m => ↾fun x => T₁.app m (x.1.1, ⟨x.1.2, x.2⟩)
       naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun x =>
        naturality_pair T₁ θ x.1.1 ⟨x.1.2, x.2⟩ })
    (Subcomplex.ι _ ≫ (Z ◁ fst _ _) ≫ V) fun m x hA hB => by
      change (if _ then _ else _) = _
      split_ifs
      exacts [rfl, (hends m x.1 ⟨x.2.1, hB⟩).symm]
  let U₁ : Z ⊗ ((K₁ ⊔ K₂ : (Δ[n] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E :=
    Subcomplex.lift (Z ◁ Subcomplex.ι _) (by rintro m _ ⟨x, rfl⟩; exact x.2.2) ≫ U'
  have hfV : ∀ (m : SimplexCategoryᵒᵖ) (x : X.obj m) (d : (Δ[n] : SSet.{u}).obj m),
      V'.app m (f.app m x, d) = V.app m (f.app m x, d) :=
    fun m x d => congrArg (fun φ => φ.app m (x, d)) hG₂
  obtain ⟨H, hH₁, hH₂⟩ := hf.exists_extension (K₁ ⊔ K₂) U₁ ((X ◁ fst _ _) ≫ (f ▷ _) ≫ V) (by
      ext m ⟨x, ⟨⟨d, t⟩, ht⟩⟩
      rcases ht with ht | ht
      · refine (hU'₁ m _ (Or.inl ht) ht).trans ?_
        change (if _ then _ else _) = _
        split_ifs
        exacts [rfl, hfV m x d]
      · exact hU'₂ m _ (Or.inr ht) ht) fun k => hcond k.1
  -- the homotopy extension
  let A : (W ⊗ Δ[n] : SSet.{u}).Subcomplex := Subcomplex.unionProd (Subcomplex.range h) ∂Δ[n]
  let φ : Z ⟶ (Subcomplex.range h : SSet.{u}) := Subcomplex.toRange h
  have : IsIso φ := by
    have : Mono φ := mono_of_mono_fac (Subcomplex.toRange_ι h)
    exact isIso_of_mono_of_epi φ
  have hinv : ∀ (m : SimplexCategoryᵒᵖ) (y : (Subcomplex.range h : SSet.{u}).obj m),
      h.app m ((inv φ).app m y) = y.1 := fun m y => congrArg (fun ψ => ψ.app m y)
    ((IsIso.inv_comp_eq φ).2 (Subcomplex.toRange_ι h).symm :
      inv φ ≫ h = (Subcomplex.range h).ι)
  obtain ⟨G₁, hG₁a, hG₁b⟩ := exists_glue
    (Subcomplex.preimage (Subcomplex.range h) (snd Δ[1] (W ⊗ Δ[n]) ≫ fst W Δ[n]))
    (Subcomplex.preimage ∂Δ[n] (snd Δ[1] (W ⊗ Δ[n]) ≫ snd W Δ[n]))
    (Subcomplex.preimage A (snd Δ[1] (W ⊗ Δ[n]))) (fun m x hx => by
      rcases hx with hx | hx
      exacts [Or.inr hx.2, Or.inl hx.1])
    (lift (Subcomplex.lift (Subcomplex.ι _ ≫ snd _ _ ≫ fst _ _)
        (by rintro m _ ⟨x, rfl⟩; exact x.2) ≫ inv φ)
      (lift (Subcomplex.ι _ ≫ snd _ _ ≫ snd _ _) (Subcomplex.ι _ ≫ fst _ _)) ≫ H)
    (lift (Subcomplex.ι _ ≫ snd _ _ ≫ fst _ _)
      (Subcomplex.lift (Subcomplex.ι _ ≫ snd _ _ ≫ snd _ _)
        (by rintro m _ ⟨x, rfl⟩; exact x.2)) ≫ U) fun m x hA hB => by
      let z : Z.obj m := (inv φ).app m ⟨x.2.1, hA⟩
      have hz : h.app m z = x.2.1 := hinv m ⟨x.2.1, hA⟩
      change H.app m (z, (x.2.2, x.1)) = U.app m (x.2.1, ⟨x.2.2, hB⟩)
      refine ((congrArg (fun ψ => ψ.app m (z, ⟨(x.2.2, x.1), Or.inr hB⟩)) hH₁).trans
        (hU'₂ m _ (Or.inr hB) hB)).trans ?_
      rw [← hz]
      exact (congrArg (fun ψ => ψ.app m (z, ⟨x.2.2, hB⟩)) hUV).symm
  obtain ⟨g, hg₁, hg₂⟩ := exists_glue
    (Subcomplex.preimage A (snd Δ[1] (W ⊗ Δ[n])))
    (Subcomplex.preimage Λ[1, 1] (fst Δ[1] (W ⊗ Δ[n])))
    (Subcomplex.unionProd Λ[1, 1] A) (fun m x hx => by
      rcases hx with hx | hx
      exacts [Or.inl hx.2, Or.inr hx.1])
    G₁ (Subcomplex.ι _ ≫ snd _ _ ≫ G) fun m x hA hB => by
      have ht : ∀ l, stdSimplex.asOrderHom x.1 l = 1 := fun l => by
        have e := congrArg Subtype.val (horn_one_one_eq ⟨x.1, hB⟩)
        rw [show x.1 = _ from e]
        rfl
      rcases hA with hA | hA
      · refine (hG₁b m _ (Or.inl hA) hA.2).trans ?_
        exact (congrArg (fun ψ => ψ.app m (x.2.1, ⟨x.2.2, hA.2⟩)) hG₁).symm
      · refine (hG₁a m _ (Or.inr hA) hA.1).trans ?_
        let z : Z.obj m := (inv φ).app m ⟨x.2.1, hA.1⟩
        have hz : h.app m z = x.2.1 := hinv m ⟨x.2.1, hA.1⟩
        change H.app m (z, (x.2.2, x.1)) = G.app m (x.2.1, x.2.2)
        have hb : x.1 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := fun hs => by
          obtain ⟨l, hl⟩ := hs 0
          exact absurd ((ht l).symm.trans hl) (by decide)
        refine ((congrArg (fun ψ => ψ.app m (z, ⟨(x.2.2, x.1), Or.inl hb⟩)) hH₁).trans
          (hU'₁ m _ (Or.inl hb) hb)).trans ?_
        change (if _ then _ else _) = _
        refine (if_neg fun h0 => absurd ((ht 0).symm.trans h0) (by decide)).trans ?_
        rw [← hz]
        rfl
  have hvert : ∀ w : (W ⊗ Δ[n] : SSet.{u}) _⦋0⦌, w ∈ A.obj (op ⦋0⦌) := fun w => by
    obtain ⟨z, hz⟩ := hhv w.1
    exact Or.inr ⟨⟨z, hz⟩, Set.mem_univ _⟩
  obtain ⟨Φ, hΦ⟩ := SSet.EdgeExtension.exists_extension hvert g fun d b _ _ x hx₀ hx₁ hx₂ => by
    let w : (W ⊗ Δ[n] : SSet.{u}) _⦋0⦌ :=
      (W ⊗ Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op b
    obtain ⟨z, hz⟩ := hhv w.1
    obtain ⟨x₀, hx₀'⟩ := hfv z
    let c := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    have hw : x.1.2 = (W ⊗ Δ[n] : SSet.{u}).map c w := by
      rw [hx₂, ← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun θ => (W ⊗ Δ[n] : SSet.{u}).map (Quiver.Hom.op θ) b) (by ext; rfl)
    have hr : x.1.2.1 ∈ (Subcomplex.range h).obj _ :=
      ⟨Z.map c z, (NatTrans.naturality_apply h c z).trans
        ((congrArg (W.map c) hz).trans (congrArg Prod.fst hw).symm)⟩
    have e : g.app _ x = E.map c (V.app _ (f.app _ x₀, w.2)) := by
      refine ((hg₁ _ x.1 x.2 (Or.inr ⟨hr, Set.mem_univ _⟩)).trans (hG₁a _ _ _ hr)).trans ?_
      have hzc : (inv φ).app _ ⟨x.1.2.1, hr⟩ = f.app _ (X.map c x₀) := by
        refine (injective_of_mono (h.app _)) ((hinv _ ⟨x.1.2.1, hr⟩).trans ?_)
        rw [NatTrans.naturality_apply, hx₀', NatTrans.naturality_apply, hz]
        exact congrArg Prod.fst hw
      change H.app _ ((inv φ).app _ ⟨x.1.2.1, hr⟩, (x.1.2.2, x.1.1)) = _
      rw [hzc]
      refine (congrArg (fun ψ => ψ.app _ (X.map c x₀, (x.1.2.2, x.1.1))) hH₂).trans ?_
      change V.app _ (f.app _ (X.map c x₀), x.1.2.2) = _
      rw [NatTrans.naturality_apply f, show x.1.2.2 = (Δ[n] : SSet.{u}).map c w.2 from
        congrArg Prod.snd hw]
      exact naturality_pair V c (f.app _ x₀) w.2
    rw [e]
    refine ⟨(Edge.InvStruct.invStructId (V.app _ (f.app _ x₀, w.2))).ofEq ?_⟩
    rw [Edge.id_edge, SimplicialObject.σ,
      Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
    rfl
  have hval := fun m (x : (Subcomplex.unionProd Λ[1, 1] A : SSet.{u}).obj m) =>
    congrArg (fun ψ => ψ.app m x) hΦ
  let zero : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨lift (SSet.const zero) (𝟙 _) ≫ Φ, ?_, ?_⟩
  · ext m ⟨w, d⟩
    let t : (Δ[1] : SSet.{u}).obj m := (SSet.const zero : W ⊗ Δ[n] ⟶ Δ[1]).app m (w, d.1)
    exact (hval m ⟨(t, (w, d.1)), Or.inl ⟨Set.mem_univ _, Or.inl ⟨Set.mem_univ _, d.2⟩⟩⟩).trans
      ((hg₁ m (t, (w, d.1)) _ (Or.inl ⟨Set.mem_univ _, d.2⟩)).trans (hG₁b m _ _ d.2))
  · ext m ⟨z, d⟩
    let t : (Δ[1] : SSet.{u}).obj m :=
      (SSet.const zero : W ⊗ Δ[n] ⟶ Δ[1]).app m (h.app m z, d)
    have hr : h.app m z ∈ (Subcomplex.range h).obj m := ⟨z, rfl⟩
    refine (hval m ⟨(t, (h.app m z, d)),
      Or.inl ⟨Set.mem_univ _, Or.inr ⟨hr, Set.mem_univ _⟩⟩⟩).trans
      (((hg₁ m (t, (h.app m z, d)) _ (Or.inr ⟨hr, Set.mem_univ _⟩)).trans
        (hG₁a m _ _ hr)).trans ?_)
    have hzc : (inv φ).app m ⟨h.app m z, hr⟩ = z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) m) z
    change H.app m ((inv φ).app m ⟨h.app m z, hr⟩, (d, t)) = _
    rw [hzc]
    have ht : ∀ l, stdSimplex.asOrderHom t l = 0 := fun l => rfl
    have hb : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m := fun hs => by
      obtain ⟨l, hl⟩ := hs 1
      exact absurd ((ht l).symm.trans hl) (by decide)
    refine ((congrArg (fun ψ => ψ.app m (z, ⟨(d, t), Or.inl hb⟩)) hH₁).trans
      (hU'₁ m _ (Or.inl hb) hb)).trans ?_
    exact if_pos (t := V.app m (z, d)) (e := V'.app m (z, d)) (ht 0)

end InfinityCat.LocalizationExistence
