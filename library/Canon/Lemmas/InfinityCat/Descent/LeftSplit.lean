import Canon.Lemmas.InfinityCat.Descent.LeftInvertible
import Canon.Lemmas.InfinityCat.Descent.LeftPush
import Canon.Lemmas.InfinityCat.Descent.PairingExtension

/-!
# Descent along left adjoints

Let `ev : A ⊗ I ⟶ X` be a family of coCartesian sections of a coCartesian fibration over
`ι : I ⟶ S` and `d` a further section.  Let `β` be a transformation on `I` from the identity to
`add ≫ γ`, where `γ : K ⟶ I`, and let `A'` be the coCartesian sections over `K`.  Suppose that
the arrows `d i ⟶ ev(a, i)` have initial vertices in each fibre over `I`, that these stay initial
when pushed along `β`, and that `A` has colimits of the diagrams on the reversal of `I` whose
images in `A'` extend along `add`, preserved there.  Then the initial arrows make up a diagram
that extends so, its colimit is an initial object under `d`, and the arrow of this object is
invertible at the values of `γ` (Lurie, *Higher algebra*, Corollary 4.7.5.3).

## Main results

* `InfinityCat.exists_isInitialPairing_invertible`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SSet.Intervals

namespace InfinityCat

variable {A A' I K X S : SSet.{u}}

open vertArrows in
/-- **Descent along left adjoints**: an initial object under a section, with invertible arrow. -/
theorem exists_isInitialPairing_invertible [Quasicategory A'] [Quasicategory X]
    {p : X ⟶ S} [InnerFibration p] {ι : I ⟶ S} [Mono ι]
    {ev : A ⊗ I ⟶ X} (hev : ev ≫ p = snd A I ≫ ι)
    {d : I ⟶ X} (hd : d ≫ p = ι) (hdc : ∀ f : I _⦋1⦌, IsCoCartesianEdge p (d.app _ f))
    {β : Δ[1] ⊗ I ⟶ I} {add : I ⟶ K} [Mono add] {γ : K ⟶ I} [Mono (γ ≫ ι)]
    (hβ₀ : endIncl 0 I ≫ β = 𝟙 I) (hβ₁ : endIncl 1 I ≫ β = add ≫ γ)
    {ev' : A' ⊗ K ⟶ X} (hev' : ev' ≫ p = snd A' K ≫ γ ≫ ι)
    {res : A ⟶ A'} (hres : res ▷ K ≫ ev' = A ◁ γ ≫ ev)
    (hinitial : ∀ i : I _⦋0⦌, ∃ z, (π₁ p d ev ≫ snd A I).app _ z = i ∧
      IsFibrewiseInitialOver (π₁ p d ev ≫ snd A I) (𝟙 I) z)
    (hpush : ∀ (a : Δ[0] ⟶ A) (t : Δ[0] ⟶ I) (z : Δ[0] ⟶ vertArrows p d ev)
      (l : Δ[1] ⊗ Δ[0] ⟶ vertArrows p d ev),
      z ≫ π₁ p d ev = lift a t →
      IsFibrewiseInitialOver (π₁ p d ev ≫ snd A I) (𝟙 I)
        (z.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      l ≫ π₁ p d ev = pushBase β a t → endIncl 0 _ ≫ l = z →
      ∀ z' : Δ[0] ⟶ vertArrows p (γ ≫ d) ev',
        z' ≫ π₁ p (γ ≫ d) ev' = lift (a ≫ res) (t ≫ add) →
        arrow z' = arrow (endIncl 1 _ ≫ l) →
          IsFibrewiseInitialOver (π₁ p (γ ≫ d) ev' ≫ snd A' K) (𝟙 K)
            (z'.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hK : ∀ k : K _⦋0⦌, (∃ i, add.app _ i = k) ∨ ∃ z,
      (π₁ p (γ ≫ d) ev' ≫ snd A' K).app _ z = k ∧
        IsFibrewiseInitialOver (π₁ p (γ ≫ d) ev' ≫ snd A' K) (𝟙 K) z)
    (hcolim : ∀ U : (reindexing SimplexCategory.rev).obj I ⟶ A,
      (∃ W : (reindexing SimplexCategory.rev).obj K ⟶ A',
        (reindexing SimplexCategory.rev).map add ≫ W = U ≫ res) →
      ∃ (h : (reindexing SimplexCategory.rev).obj I ⊗ Δ[1] ⟶ A) (e : A _⦋0⦌), ι₀ ≫ h = U ∧
        IsColimitCocone h e ∧ IsColimitCocone (h ≫ res) (res.app _ e))
    (a' : A' _⦋0⦌) (ha' : lift (SSet.const a') (𝟙 K) ≫ ev' = γ ≫ d)
    (hedge : ∀ (x y : A' _⦋0⦌) (H : Δ[1] ⊗ K ⟶ X),
      endIncl 0 K ≫ H = lift (SSet.const x) (𝟙 K) ≫ ev' →
      endIncl 1 K ≫ H = lift (SSet.const y) (𝟙 K) ≫ ev' →
      H ≫ p = snd _ _ ≫ γ ≫ ι →
        ∃ φ : Δ[1] ⟶ A', φ.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
          φ.app _ (stdSimplex.obj₀Equiv.symm 1) = y ∧ φ ▷ K ≫ ev' = H)
    (hcons : ∀ ⦃x y : A' _⦋0⦌⦄ (f : SSet.Edge x y),
      (∀ i : I _⦋0⦌, X.IsInvertibleEdge (ev'.app _ (f.edge, K.σ 0 (add.app _ i)))) →
        A'.IsInvertibleEdge f.edge) :
    ∃ (e : A _⦋0⦌) (s₀ : I ⟶ vertArrows p d ev), IsInitialPairing (π₁ p d ev) e s₀ ∧
      ∀ k : K _⦋0⦌, X.IsInvertibleEdge (cylinderEdge (arrow s₀) (γ.app _ k)) := by
  have hd' : (γ ≫ d) ≫ p = γ ≫ ι := by rw [Category.assoc, hd]
  have hdc' : ∀ f : K _⦋1⦌, IsCoCartesianEdge p ((γ ≫ d).app _ f) := fun f => hdc _
  let ev₁ : A' ⊗ I ⟶ X := A' ◁ add ≫ ev'
  let d₁ : I ⟶ X := add ≫ γ ≫ d
  have hev₁ : ev₁ ≫ p = snd A' I ≫ add ≫ γ ≫ ι := by
    rw [Category.assoc, hev', whiskerLeft_snd_assoc]
  have hd₁ : d₁ ≫ p = add ≫ γ ≫ ι := by rw [Category.assoc, Category.assoc, hd]
  have hid : 𝟙 A' ▷ I ≫ ev₁ = A' ◁ add ≫ ev' := by rw [id_whiskerRight, Category.id_comp]
  have hq := leftFibrations_π₁ hev hd hdc
  have hq' := leftFibrations_π₁ hev' hd' hdc'
  have hq₁ := leftFibrations_π₁ hev₁ hd₁ fun f => hdc _
  -- the functor of the initial arrows and its image
  choose η hη hηi using hinitial
  obtain ⟨U, f, hf, hfη⟩ := exists_representingPair hq η hη hηi
  have hfi : ∀ i, IsFibrewiseInitialOver (π₁ p d ev ≫ snd A I) (𝟙 I)
      (f.app _ (pointInterval i)) := fun i => hfη i ▸ hηi i
  obtain ⟨l, hlq, hl₀⟩ := exists_push' hq hβ₀ f (leftEnds I ≫ U) (edgewiseSubdivision.toSelf I) hf
  obtain ⟨f', -, hf'q, hf'a⟩ := exists_transfer hev hd hres (endIncl 1 _ ≫ l) (leftEnds I ≫ U)
    (edgewiseSubdivision.toSelf I ≫ add)
    (by rw [Category.assoc, hlq, endIncl_one_pushBase hβ₁, Category.assoc])
  -- pushed vertices are initial
  have hpushed : ∀ {T : SSet.{u}} (m : T ⟶ vertArrows p d ev) (a : T ⟶ A) (t : T ⟶ I)
      (l : Δ[1] ⊗ T ⟶ vertArrows p d ev) (m' : T ⟶ vertArrows p (γ ≫ d) ev'),
      m ≫ π₁ p d ev = lift a t → l ≫ π₁ p d ev = pushBase β a t → endIncl 0 T ≫ l = m →
      m' ≫ π₁ p (γ ≫ d) ev' = lift (a ≫ res) (t ≫ add) → arrow m' = arrow (endIncl 1 T ≫ l) →
      ∀ x : T _⦋0⦌, IsFibrewiseInitialOver (π₁ p d ev ≫ snd A I) (𝟙 I) (m.app _ x) →
        IsFibrewiseInitialOver (π₁ p (γ ≫ d) ev' ≫ snd A' K) (𝟙 K) (m'.app _ x) := by
    intro T m a t l m' hm hl hl₀ hm' hm'a x hx
    let c : (Δ[0] : SSet.{u}) ⟶ T := SSet.const x
    have h := hpush (c ≫ a) (c ≫ t) (c ≫ m) ((Δ[1] : SSet.{u}) ◁ c ≫ l)
      (by rw [Category.assoc, hm, comp_lift])
      (by rw [NatTrans.comp_app_apply, const_app_vertex]; exact hx)
      (by rw [Category.assoc, hl, comp_lift, whiskerLeft_snd_assoc, ← whiskerLeft_comp_assoc])
      (by rw [← endIncl_naturality_assoc, hl₀])
      (c ≫ m') (by rw [Category.assoc, hm', comp_lift]; simp only [Category.assoc])
      (by rw [arrow_comp, hm'a, ← arrow_comp, endIncl_naturality_assoc])
    rwa [NatTrans.comp_app_apply, const_app_vertex] at h
  obtain ⟨W, hW⟩ := exists_representingPair_extending hq' add (U ≫ res) f'
    (by rw [hf'q, Category.assoc])
    (fun i => hpushed f _ _ l f' hf hlq hl₀ hf'q hf'a _ (hfi i)) hK
  obtain ⟨h, e, h₀, hcol, hcol'⟩ := hcolim U ⟨W, hW⟩
  obtain ⟨s₀, H₀, hs₀, hH₀q, hH₀₀, hH₀₁⟩ :=
    exists_isInitialPairing hq h e hcol f (by rw [hf, h₀]) hfi
  obtain ⟨hs₀q, -⟩ := id hs₀
  -- the image of the colimit cocone
  let sdI := edgewiseSubdivision.obj I
  let a : Δ[1] ⊗ sdI ⟶ A := lift (snd _ _ ≫ leftEnds I) (fst _ _) ≫ h
  let t : Δ[1] ⊗ sdI ⟶ I := snd _ _ ≫ edgewiseSubdivision.toSelf I
  obtain ⟨he, -⟩ := id hcol
  have ha₁ : endIncl 1 sdI ≫ a = SSet.const e := by
    have e₁ : endIncl 1 sdI ≫ lift (snd _ _ ≫ leftEnds I) (fst _ _) = leftEnds I ≫ ι₁ :=
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    rw [reassoc_of% e₁, he, comp_const]
  have ha₀ : endIncl 0 sdI ≫ a = leftEnds I ≫ ι₀ ≫ h := by
    have e₁ : endIncl 0 sdI ≫ lift (snd _ _ ≫ leftEnds I) (fst _ _) = leftEnds I ≫ ι₀ :=
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    rw [reassoc_of% e₁]
  have : Mono (endIncl 1 sdI) :=
    mono_of_mono_fac (lift_snd _ _ : endIncl 1 sdI ≫ snd _ _ = 𝟙 sdI)
  let c : Δ[1] ⊗ sdI ⟶ vertArrows p d ev :=
    (Δ[1] : SSet.{u}) ◁ edgewiseSubdivision.toSelf I ≫ β ≫ s₀
  obtain ⟨l₁, hl₁q, hl₁₀, hl₁c⟩ := exists_push hq hβ₀ H₀ a t hH₀q (endIncl 1 sdI) c
    (by
      rw [Category.assoc, Category.assoc, hs₀q, comp_lift, comp_lift, comp_lift,
        whiskerLeft_snd_assoc, ha₁, comp_const, comp_const, comp_const, Category.comp_id,
        ← whiskerLeft_comp_assoc]
      simp only [t, lift_snd_assoc, Category.id_comp])
    (by rw [← endIncl_naturality_assoc, reassoc_of% hβ₀, hH₀₁])
  obtain ⟨H', -, hH'q, hH'a⟩ := exists_transfer hev hd hres (endIncl 1 _ ≫ l₁) a (t ≫ add)
    (by rw [Category.assoc, hl₁q, endIncl_one_pushBase hβ₁]; simp only [t, Category.assoc])
  obtain ⟨H₁, -, hH₁q, hH₁a⟩ := exists_transfer (ev' := ev₁) hev' hd' hid H' (a ≫ res) t hH'q
  rw [Category.comp_id] at hH₁q
  replace hH₁a := hH₁a.trans hH'a
  -- the canonical push of the pairing
  obtain ⟨s', -, hs'q, hs'a⟩ := exists_transfer hev hd hres ((add ≫ γ) ≫ s₀) (SSet.const e) add
    (by rw [Category.assoc, hs₀q, comp_lift, comp_const, Category.comp_id])
  obtain ⟨s₁, hs₁₀, hs₁q, hs₁a⟩ := exists_transfer (ev' := ev₁) hev' hd' hid s'
    (SSet.const e ≫ res) (𝟙 I) (by rw [hs'q, Category.id_comp])
  rw [Category.comp_id, const_comp] at hs₁q
  replace hs₁a := hs₁a.trans hs'a
  let f₁ := endIncl 0 sdI ≫ H₁
  have hf₁q : f₁ ≫ π₁ p d₁ ev₁ =
      lift (leftEnds I ≫ ι₀ ≫ h ≫ res) (edgewiseSubdivision.toSelf I) := by
    rw [Category.assoc, hH₁q, comp_lift, reassoc_of% ha₀, lift_snd_assoc, Category.id_comp]
  have hf₁i : ∀ i, IsFibrewiseInitialOver (π₁ p d₁ ev₁ ≫ snd A' I) (𝟙 I)
      (f₁.app _ (pointInterval i)) := by
    intro i
    let x : (Δ[1] ⊗ sdI : SSet.{u}) _⦋0⦌ := (endIncl 0 sdI).app _ (pointInterval i)
    have hx := hpushed H₀ a t l₁ H' hH₀q hl₁q hl₁₀ hH'q hH'a x (by
      refine Eq.mp (congrArg (IsFibrewiseInitialOver (π₁ p d ev ≫ snd A I) (𝟙 I)) ?_) (hfi i)
      rw [← hH₀₀]
      rfl)
    have h := isFibrewiseInitialOver_restrict hev' hd' add (SSet.const x ≫ H₁)
      (SSet.const x ≫ H') (SSet.const x ≫ a ≫ res) (SSet.const x ≫ t)
      (by rw [Category.assoc, hH₁q, comp_lift])
      (by rw [Category.assoc, hH'q, comp_lift]; simp only [Category.assoc])
      (by rw [arrow_comp, arrow_comp, hH'a, hH₁a])
      (by rw [NatTrans.comp_app_apply, const_app_vertex]; exact hx)
    rw [NatTrans.comp_app_apply, const_app_vertex] at h
    exact h
  have hs₁ : IsInitialPairing (π₁ p d₁ ev₁) (res.app _ e) s₁ := by
    refine isInitialPairing_of_cocone hq₁ (h ≫ res) (res.app _ e) hcol' f₁ hf₁q hf₁i hs₁q
      (H₀ := H₁) ?_ rfl ?_
    · rw [hH₁q]
      simp only [a, t, Category.assoc]
      rfl
    · refine vertArrows.hom_ext ?_ ?_ ?_
      · rw [π₀_eq_comp_snd hev₁ hd₁, π₀_eq_comp_snd hev₁ hd₁, Category.assoc, Category.assoc,
          reassoc_of% hH₁q, reassoc_of% hs₁q]
        simp only [t, lift_snd, Category.comp_id]
        exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)
      · rw [Category.assoc, hH₁q, comp_lift, reassoc_of% ha₁, Category.assoc, hs₁q, comp_lift,
          const_comp, comp_const, Category.comp_id]
        exact congrArg (lift _) ((lift_snd_assoc _ _ _).trans (Category.id_comp _))
      · rw [arrow_comp, hH₁a, arrow_comp _ s₁, hs₁a, ← arrow_comp, ← arrow_comp,
          endIncl_naturality_assoc, hl₁c, ← endIncl_naturality_assoc, reassoc_of% hβ₁,
          Category.assoc]
  -- the edge of the pairing
  have hs₀₀ : s₀ ≫ π₀ p d ev = 𝟙 I := by
    rw [π₀_eq_comp_snd hev hd, reassoc_of% hs₀q, lift_snd]
  obtain ⟨φ, hφ₀, hφ₁, hφ⟩ := hedge a' (res.app _ e) ((Δ[1] : SSet.{u}) ◁ γ ≫ arrow s₀)
    (by rw [← endIncl_naturality_assoc, endIncl_zero_arrow, reassoc_of% hs₀₀, ha'])
    (by
      rw [← endIncl_naturality_assoc, endIncl_one_arrow, reassoc_of% hs₀q, comp_lift_assoc,
        comp_const, Category.comp_id,
        show lift (SSet.const (res.app _ e)) (𝟙 K) = lift (SSet.const e) (𝟙 K) ≫ res ▷ K by
          rw [lift_whiskerRight, const_comp],
        Category.assoc, hres, lift_whiskerLeft_assoc, Category.id_comp])
    (by
      rw [Category.assoc, arrow_comp_proj, reassoc_of% hs₀₀, hd, whiskerLeft_snd_assoc])
  have hinv : A'.IsInvertibleEdge (SSet.yonedaEquiv φ) := by
    refine hs₁.isInvertibleEdge_of_represented hev₁ hs₁₀ φ a' hφ₀ hφ₁ ?_ ?_ fun x y f hf => ?_
    · rw [lift_whiskerLeft_assoc, Category.id_comp,
        show lift (SSet.const a' : I ⟶ A') add = add ≫ lift (SSet.const a') (𝟙 K) by
          rw [comp_lift, comp_const, Category.comp_id],
        Category.assoc, ha']
    · rw [← Category.assoc, ← whisker_exchange, Category.assoc, hφ, hs₁a, arrow_comp,
        whiskerLeft_comp_assoc]
    · refine hcons f fun i => ?_
      refine (congrArg (fun z => X.IsInvertibleEdge (ev'.app _ (f.edge, z))) ?_).mp (hf i)
      exact σ_naturality_apply add 0 i
  refine ⟨e, s₀, hs₀, fun k => ?_⟩
  obtain ⟨hinv⟩ := hinv
  have hk : X.IsInvertibleEdge ((lift (𝟙 A') (SSet.const k) ≫ ev').app _ (SSet.yonedaEquiv φ)) :=
    ⟨(hinv.map (lift (𝟙 A') (SSet.const k) ≫ ev')).ofEq rfl⟩
  refine (congrArg X.IsInvertibleEdge ?_).mp hk
  rw [← cylinderEdge_whiskerLeft, ← hφ, cylinderEdge, ← SSet.yonedaEquiv_comp,
    ← Category.assoc φ, comp_lift, comp_const, Category.comp_id, ← Category.assoc (lift _ _),
    lift_whiskerRight, Category.id_comp]

end InfinityCat
