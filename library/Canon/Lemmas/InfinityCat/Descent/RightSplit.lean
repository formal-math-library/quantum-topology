import Canon.Lemmas.InfinityCat.Descent.RightInvertible
import Canon.Lemmas.InfinityCat.Descent.RightPush

/-!
# Descent along right adjoints

Let `ev : A ⊗ I ⟶ X` be a family of coCartesian sections of a coCartesian fibration over
`ι : I ⟶ S` and `d` a further section.  Let `β` be a transformation on `I` from the identity to
`add ≫ γ`, where `γ : K ⟶ I`, and let `A'` be the coCartesian sections over `K`.  Suppose that
the arrows `ev(a, i) ⟶ d i` have final vertices, that these stay final when pushed along `β`,
and that `A` has limits of the diagrams on `I` whose images in `A'` extend along `add`, preserved
there.  Then the final arrows assemble to a diagram that extends so, its limit is a terminal
object over `d`, and the arrow of this object is invertible at the values of `γ` (Lurie, *Higher
algebra*, Corollary 4.7.5.3, in the form of right adjoints).

## Main results

* `InfinityCat.exists_isTerminalPairing_invertible`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A A' I K X S : SSet.{u}}

/-- **Descent along right adjoints**: a terminal object over a section, with invertible arrow. -/
theorem exists_isTerminalPairing_invertible [Quasicategory A'] [Quasicategory X] [Quasicategory S]
    {p : X ⟶ S} [InnerFibration p] (hp : IsCoCartesianFibration p) {ι : I ⟶ S} [Mono ι]
    {ev : A ⊗ I ⟶ X} (hev : ev ≫ p = snd A I ≫ ι)
    (hevc : ∀ (a : A _⦋0⦌) (f : I _⦋1⦌), IsCoCartesianEdge p (ev.app _ (A.σ 0 a, f)))
    {d : I ⟶ X} (hd : d ≫ p = ι) (hdc : ∀ f : I _⦋1⦌, IsCoCartesianEdge p (d.app _ f))
    {β : Δ[1] ⊗ I ⟶ I} {add : I ⟶ K} [Mono add] {γ : K ⟶ I} [Mono (γ ≫ ι)]
    (hβ₀ : endIncl 0 I ≫ β = 𝟙 I) (hβ₁ : endIncl 1 I ≫ β = add ≫ γ)
    {ev' : A' ⊗ K ⟶ X} (hev' : ev' ≫ p = snd A' K ≫ γ ≫ ι)
    {res : A ⟶ A'} (hres : res ▷ K ≫ ev' = A ◁ γ ≫ ev)
    (hfinal : ∀ i : I _⦋0⦌, ∃ z, (vertArrows.π₁ p ev d).app _ z = i ∧
      IsFinalOver (vertArrows.π₁ p ev d) z)
    (hpush : ∀ (a : Δ[0] ⟶ A) (t : Δ[0] ⟶ I) (z : Δ[0] ⟶ vertArrows p ev d)
      (L : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X),
      z ≫ vertArrows.π₀ p ev d = lift a t → z ≫ vertArrows.π₁ p ev d = t →
      IsFinalOver (vertArrows.π₁ p ev d) (z.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      IsPushSquare p ι ev d β a t (vertArrows.arrow z) L →
      ∀ z' : Δ[0] ⟶ vertArrows p ev' (γ ≫ d),
        z' ≫ vertArrows.π₀ p ev' (γ ≫ d) = lift (a ≫ res) (t ≫ add) →
        z' ≫ vertArrows.π₁ p ev' (γ ≫ d) = t ≫ add →
        vertArrows.arrow z' = endIncl 1 _ ≫ L →
          IsFinalOver (vertArrows.π₁ p ev' (γ ≫ d)) (z'.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hK : ∀ k : K _⦋0⦌, (∃ i, add.app _ i = k) ∨ ∃ z,
      (vertArrows.π₁ p ev' (γ ≫ d)).app _ z = k ∧
        IsFinalOver (vertArrows.π₁ p ev' (γ ≫ d)) z)
    (hlim : ∀ V : I ⟶ A, (∃ W : K ⟶ A', add ≫ W = V ≫ res) →
      ∃ (h : I ⊗ Δ[1] ⟶ A) (e : A _⦋0⦌), ι₀ ≫ h = SSet.const e ∧ ι₁ ≫ h = V ∧
        IsFinalCone h e ∧ IsFinalCone (h ≫ res) (res.app _ e))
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
    ∃ (e : A _⦋0⦌) (F : Δ[1] ⊗ I ⟶ X), IsTerminalPairing p ι ev d e F ∧
      ∀ k : K _⦋0⦌, X.IsInvertibleEdge (cylinderEdge F (γ.app _ k)) := by
  -- the section through final arrows and its image
  choose m hm hmf using hfinal
  obtain ⟨v, hvm, hv⟩ := IsFinalOver.exists_extension_vertices m (𝟙 I) hm fun _ _ _ => hmf _
  have hvf : ∀ i, IsFinalOver (vertArrows.π₁ p ev d) (v.app _ i) := fun i => hvm i ▸ hmf i
  let V : I ⟶ A := v ≫ vertArrows.π₀ p ev d ≫ fst A I
  have hv₀ : v ≫ vertArrows.π₀ p ev d = lift V (𝟙 I) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, vertArrows.π₀_comp_snd hev hd, hv]
  obtain ⟨L, hL⟩ := exists_isPushSquare' hp hev hd hβ₀ hevc hdc V (𝟙 I) (vertArrows.arrow v)
    (by rw [vertArrows.endIncl_zero_arrow, reassoc_of% hv₀])
    (by rw [vertArrows.endIncl_one_arrow, reassoc_of% hv, Category.id_comp])
    (by rw [vertArrows.arrow_comp_q hd, reassoc_of% hv, Category.id_comp])
  obtain ⟨v', hv'₀, hv'₁, hv'a⟩ := hL.exists_pushed hev hres hβ₁
  have hv'f : ∀ i, IsFinalOver (vertArrows.π₁ p ev' (γ ≫ d)) (v'.app _ i) := fun i => by
    let c : (Δ[0] : SSet.{u}) ⟶ I := SSet.const i
    have h := hpush (c ≫ V) (c ≫ 𝟙 I) (c ≫ v) _
      (by rw [Category.assoc, hv₀, comp_lift]) (by rw [Category.assoc, hv])
      (by rw [NatTrans.comp_app_apply, const_app_vertex]; exact hvf i)
      (by rw [vertArrows.arrow_comp]; exact hL.comp c) (c ≫ v')
      (by rw [Category.assoc, hv'₀, comp_lift]; simp only [V, Category.assoc])
      (by rw [Category.assoc, hv'₁, Category.assoc])
      (by rw [vertArrows.arrow_comp, hv'a, endIncl_naturality_assoc])
    rwa [NatTrans.comp_app_apply, const_app_vertex] at h
  obtain ⟨U, hU, -⟩ := IsFinalOver.exists_extension_of_mono add v' (𝟙 K)
    (by rw [hv'₁, Category.id_comp, Category.comp_id]) hv'f hK
  obtain ⟨h, e, h₀, h₁, hlim₀, hlim₁⟩ := hlim V
    ⟨U ≫ vertArrows.π₀ p ev' (γ ≫ d) ≫ fst A' K, by
      rw [reassoc_of% hU, reassoc_of% hv'₀, lift_fst]⟩
  -- the terminal pairing
  obtain ⟨g₀, hg₀₁, hg₀A, hg₀v, hterm⟩ := exists_isTerminalPairing hev hd v hv hvf h e h₀ h₁ hlim₀
  let F : Δ[1] ⊗ I ⟶ X := vertArrows.arrow (endIncl 0 I ≫ g₀)
  obtain ⟨⟨hF₀, hF₁, hFp⟩, -⟩ := id hterm
  -- its image
  let a : Δ[1] ⊗ I ⟶ A := g₀ ≫ vertArrows.π₀ p ev d ≫ fst A I
  have ha : endIncl 0 I ≫ a = SSet.const e := by
    change endIncl 0 I ≫ g₀ ≫ _ = _
    rw [hg₀A, ← h₀]
    rfl
  have hg₀₀ : g₀ ≫ vertArrows.π₀ p ev d = lift a (snd _ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, vertArrows.π₀_comp_snd hev hd, hg₀₁]
  have : Mono (endIncl 0 I) :=
    mono_of_mono_fac (lift_snd _ _ : endIncl 0 I ≫ snd _ _ = 𝟙 I)
  let c : Δ[1] ⊗ (Δ[1] ⊗ I) ⟶ X := squareSwap I ≫ (Δ[1] : SSet.{u}) ◁ β ≫ F
  have hc : IsPushSquare p ι ev d β (endIncl 0 I ≫ a) (endIncl 0 I ≫ snd _ _)
      ((Δ[1] : SSet.{u}) ◁ endIncl 0 I ≫ vertArrows.arrow g₀) c := by
    rw [ha, lift_snd, ← vertArrows.arrow_comp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, endIncl_squareSwap, ← whiskerLeft_comp_assoc, hβ₀, whiskerLeft_id,
        Category.id_comp]
    · rw [← Category.assoc, whiskerLeft_endIncl_squareSwap, ← endIncl_naturality_assoc, hF₀,
        pushSource, whiskerLeft_id, Category.id_comp, comp_lift_assoc, comp_const, Category.comp_id,
        comp_const]
    · rw [← Category.assoc, whiskerLeft_endIncl_squareSwap, ← endIncl_naturality_assoc, hF₁,
        pushTarget, whiskerLeft_id, Category.id_comp]
    · rw [Category.assoc, Category.assoc, hFp, whiskerLeft_snd_assoc, whiskerLeft_id,
        Category.id_comp, ← Category.assoc]
      refine congrArg (· ≫ β ≫ ι) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  obtain ⟨L₁, hL₁, hL₁c⟩ := exists_isPushSquare hp hev hd hβ₀ hevc hdc a (snd _ _)
    (vertArrows.arrow g₀) (by rw [vertArrows.endIncl_zero_arrow, reassoc_of% hg₀₀])
    (by rw [vertArrows.endIncl_one_arrow, reassoc_of% hg₀₁])
    (by rw [vertArrows.arrow_comp_q hd, reassoc_of% hg₀₁]) (endIncl 0 I) c hc
  obtain ⟨g₁, hg₁₀, hg₁₁, hg₁a⟩ := hL₁.exists_pushed hev hres hβ₁
  let ev₁ : A' ⊗ I ⟶ X := A' ◁ add ≫ ev'
  let d₁ : I ⟶ X := add ≫ γ ≫ d
  have hev₁ : ev₁ ≫ p = snd A' I ≫ add ≫ γ ≫ ι := by
    rw [Category.assoc, hev', whiskerLeft_snd_assoc]
  have hd₁ : d₁ ≫ p = add ≫ γ ≫ ι := by rw [Category.assoc, Category.assoc, hd]
  have hd' : (γ ≫ d) ≫ p = γ ≫ ι := by rw [Category.assoc, hd]
  obtain ⟨g', hg'₀, hg'₁, hg'a⟩ := vertArrows.exists_lift (q := p) (f₀ := ev₁) (f₁ := d₁)
    (lift (a ≫ res) (snd _ _)) (snd _ _) (vertArrows.arrow g₁)
    (by rw [vertArrows.endIncl_zero_arrow, reassoc_of% hg₁₀, lift_whiskerLeft_assoc])
    (by rw [vertArrows.endIncl_one_arrow, reassoc_of% hg₁₁])
    (by rw [vertArrows.arrow_comp_proj, reassoc_of% hg₁₀, hev₁, hev', lift_snd_assoc,
      lift_snd_assoc, Category.assoc])
  have hterm' : IsTerminalPairing p (add ≫ γ ≫ ι) ev₁ d₁ (res.app _ e)
      (vertArrows.arrow (endIncl 0 I ≫ g')) := by
    obtain ⟨r, hr₀, hr₁, hra⟩ := vertArrows.exists_reindex (p := p) ev' (γ ≫ d) add
    have hgr : g' ≫ r = g₁ := by
      refine vertArrows.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hr₀, reassoc_of% hg'₀, hg₁₀, lift_whiskerLeft]
      · rw [Category.assoc, hr₁, reassoc_of% hg'₁, hg₁₁]
      · rw [vertArrows.arrow_comp, hra, ← vertArrows.arrow_comp, Category.comp_id, hg'a]
    refine isTerminalPairing_of_final hev₁ hd₁ (endIncl 1 I ≫ g') ?_ (fun i => ?_) (h ≫ res)
      (res.app _ e) ?_ ?_ hlim₁ g' hg'₁ ?_ rfl
    · rw [Category.assoc, hg'₁, lift_snd]
    · refine vertArrows.isFinalOver_of_reindex hev' hd' add r hr₀ hr₁ hra ?_
      let c : (Δ[0] : SSet.{u}) ⟶ I := SSet.const i
      let c₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ I := c ≫ endIncl 1 I
      have hc₁ : c₁ ≫ g₀ = c ≫ v := by rw [Category.assoc, hg₀v]
      have h := hpush (c₁ ≫ a) (c₁ ≫ snd _ _) (c₁ ≫ g₀) _
        (by rw [Category.assoc, hg₀₀, comp_lift]) (by rw [Category.assoc, hg₀₁])
        (by rw [hc₁, NatTrans.comp_app_apply, const_app_vertex]; exact hvf i)
        (by rw [vertArrows.arrow_comp]; exact hL₁.comp c₁) (c₁ ≫ g₁)
        (by rw [Category.assoc, hg₁₀, comp_lift, Category.assoc c₁ a, Category.assoc c₁ (snd _ _)])
        (by rw [Category.assoc, hg₁₁, Category.assoc c₁ (snd _ _)])
        (by rw [vertArrows.arrow_comp, hg₁a, endIncl_naturality_assoc])
      rw [← hgr] at h
      simp only [c₁, NatTrans.comp_app_apply, c, const_app_vertex] at h
      simpa only [NatTrans.comp_app_apply] using h
    · rw [← Category.assoc, h₀, const_comp]
    · rw [← Category.assoc, h₁, Category.assoc, ← reassoc_of% hg₀v]
      simp only [Category.assoc, reassoc_of% hg'₀, lift_fst]
      rfl
    · rw [← Category.assoc g', hg'₀, lift_fst, ← Category.assoc (lift _ _), ← hg₀A]
  -- the edge of the pairing
  obtain ⟨φ, hφ₀, hφ₁, hφ⟩ := hedge (res.app _ e) a' ((Δ[1] : SSet.{u}) ◁ γ ≫ F)
    (by
      rw [← endIncl_naturality_assoc, hF₀, comp_lift_assoc, comp_const, Category.comp_id,
        show lift (SSet.const (res.app _ e)) (𝟙 K) = lift (SSet.const e) (𝟙 K) ≫ res ▷ K by
          rw [lift_whiskerRight, const_comp],
        Category.assoc, hres, lift_whiskerLeft_assoc, Category.id_comp])
    (by rw [← endIncl_naturality_assoc, hF₁, ha'])
    (by rw [Category.assoc, hFp, whiskerLeft_snd_assoc])
  have hφF : φ ▷ I ≫ ev₁ = vertArrows.arrow (endIncl 0 I ≫ g') := by
    rw [vertArrows.arrow_comp, hg'a, hg₁a, endIncl_naturality_assoc, hL₁c, ← Category.assoc,
      ← whisker_exchange, Category.assoc, hφ, ← Category.assoc (endIncl 1 _), endIncl_squareSwap,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, hβ₁]
  have hinv : A'.IsInvertibleEdge (SSet.yonedaEquiv φ) := by
    refine hterm'.isInvertibleEdge_of_represented hev₁ φ a' hφ₀ hφ₁ ?_ hφF fun x y f hf => ?_
    · rw [lift_whiskerLeft_assoc, Category.id_comp,
        show lift (SSet.const a' : I ⟶ A') add = add ≫ lift (SSet.const a') (𝟙 K) by
          rw [comp_lift, comp_const, Category.comp_id],
        Category.assoc, ha']
    · refine hcons f fun i => ?_
      refine (congrArg (fun z => X.IsInvertibleEdge (ev'.app _ (f.edge, z))) ?_).mp (hf i)
      exact σ_naturality_apply add 0 i
  refine ⟨e, F, hterm, fun k => ?_⟩
  obtain ⟨hinv⟩ := hinv
  have hk : X.IsInvertibleEdge ((lift (𝟙 A') (SSet.const k) ≫ ev').app _ (SSet.yonedaEquiv φ)) :=
    ⟨(hinv.map (lift (𝟙 A') (SSet.const k) ≫ ev')).ofEq rfl⟩
  refine (congrArg X.IsInvertibleEdge ?_).mp hk
  rw [← cylinderEdge_whiskerLeft, ← hφ, cylinderEdge, ← SSet.yonedaEquiv_comp,
    ← Category.assoc φ, comp_lift, comp_const, Category.comp_id, ← Category.assoc (lift _ _),
    lift_whiskerRight, Category.id_comp]

end InfinityCat
