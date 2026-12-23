import Canon.Lemmas.InfinityCat.LocalObjects.SmallCategory

/-!
# The local object of an object

The colimit `y` of the small filtered category `J` of local equivalences out of `x` receives a
local equivalence from `x`, as `J` is contracted to `x`, and it is local: an extension problem at
`y` is, up to homotopy, one at a vertex of `J`, where an edge of `J` solves it (Lurie, *Higher
topos theory*, Proposition 5.5.4.15).  That diagrams of compact objects over `y` factor through
`J` enters as a hypothesis.

## Main results

* `InfinityCat.isOrth_of_extensions`: orthogonality of an edge is extension from prism rims.
* `InfinityCat.isOrth_of_solved`: where problems are solved along the edges, the vertex is local.
* `InfinityCat.exists_localEquiv_to_local`: the local equivalence to a local object.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {R C : SSet.{u}} {π : R ⟶ C}

/-- An edge is orthogonal at its source as soon as lifts on the rims of the prisms over it extend
to the prisms. -/
theorem isOrth_of_extensions (e : Δ[1] ⟶ C)
    (h : ∀ (n : ℕ) (g : (prismRim n : SSet.{u}) ⟶ R), g ≫ π = (prismRim n).ι ≫ snd _ _ ≫ e →
      ∃ g' : Δ[n] ⊗ Δ[1] ⟶ R, (prismRim n).ι ≫ g' = g ∧ g' ≫ π = snd _ _ ≫ e) :
    IsOrth π e (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  intro N M g₁ g₂ h₁ h₂ hc
  let I : SSet.{u} := Δ[1]
  let P : SSet.{u} := Δ[0]
  let v₀ : P ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let r₀ : (ihom I).obj R ⟶ (ihom P).obj R := (MonoidalClosed.pre v₀).app R
  let rπ : (ihom I).obj R ⟶ (ihom I).obj C := (ihom I).map π
  let s₀ : N ⟶ (ihom P).obj R := curry ((β_ P N).hom ≫ g₁)
  let sπ : N ⟶ (ihom I).obj C := curry (fst I N ≫ e)
  let E := pullback (CartesianMonoidalCategory.lift r₀ rπ) (CartesianMonoidalCategory.lift s₀ sπ)
  let q : E ⟶ N := pullback.snd _ _
  -- a family over `v` is a lift of `e` with the given beginning
  have hmk : ∀ {Z : SSet.{u}} (v : Z ⟶ N) (G : I ⊗ Z ⟶ R),
      v₀ ▷ Z ≫ G = P ◁ v ≫ (β_ P N).hom ≫ g₁ → G ≫ π = I ◁ v ≫ fst I N ≫ e →
      ∃ f : Z ⟶ E, f ≫ q = v ∧ uncurry (f ≫ pullback.fst _ _) = G := by
    intro Z v G e₀ eπ
    refine ⟨pullback.lift (curry G) v ?_, pullback.lift_snd _ _ _,
      by rw [pullback.lift_fst, uncurry_curry]⟩
    simp only [comp_lift, r₀, rπ, s₀, sπ, curry_pre_app, ← curry_natural_left,
      ← curry_natural_right, e₀, eπ]
  have hget : ∀ {Z : SSet.{u}} (f : Z ⟶ E),
      v₀ ▷ Z ≫ uncurry (f ≫ pullback.fst _ _) = P ◁ (f ≫ q) ≫ (β_ P N).hom ≫ g₁ ∧
      uncurry (f ≫ pullback.fst _ _) ≫ π = I ◁ (f ≫ q) ≫ fst I N ≫ e := by
    intro Z f
    have c := f ≫= pullback.condition (f := CartesianMonoidalCategory.lift r₀ rπ)
    simp only [← Category.assoc, comp_lift] at c
    have c₀ := congrArg (· ≫ fst _ _) c
    have cπ := congrArg (· ≫ snd _ _) c
    simp only [Category.assoc, lift_fst, lift_snd] at c₀ cπ
    constructor
    · rw [← uncurry_pre_app, Category.assoc]
      refine (congrArg uncurry c₀).trans ?_
      rw [← Category.assoc, uncurry_natural_left, uncurry_curry]
    · rw [← uncurry_natural_right, Category.assoc]
      refine (congrArg uncurry cπ).trans ?_
      rw [← Category.assoc, uncurry_natural_left, uncurry_curry]
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {a σ} sq => ?_⟩
    obtain ⟨a₀, aπ⟩ := hget a
    rw [sq.w] at a₀ aπ
    let G := uncurry (a ≫ pullback.fst _ _)
    obtain ⟨g, hg₁, hg₂⟩ := exists_desc_unionProd_of_eq (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)
      (fst _ _ ≫ CartesianMonoidalCategory.lift σ (stdSimplex.isTerminalObj₀.from _) ≫ g₁)
      ((β_ _ _).hom ≫ G) (by
        ext d ⟨b, t⟩
        refine Eq.trans (congrArg (fun φ : P ⊗ (∂Δ[n] : SSet.{u}) ⟶ R =>
          φ.app d ((stdSimplex.isTerminalObj₀.from _).app d b, b)) a₀).symm ?_
        refine congrArg (fun z => G.app d (z, b)) ?_
        exact (congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => φ.app d t) horn_one_zero_ι).symm)
    obtain ⟨g', hg', hg'π⟩ := h n g ((Subcomplex.unionProd.isPushout _ _).hom_ext
      (by
        rw [reassoc_of% hg₁, h₁, Subcomplex.unionProd.ι₁_ι_assoc]
        ext d ⟨b, t⟩
        refine congrArg (e.app d) ?_
        exact (congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => φ.app d t) horn_one_zero_ι).symm)
      (by
        rw [reassoc_of% hg₂, Subcomplex.unionProd.ι₂_ι_assoc, aπ]
        rfl))
    obtain ⟨l, hl, hlG⟩ := hmk σ ((β_ I Δ[n]).hom ≫ g')
      (by
        ext d ⟨o, b⟩
        refine (congrArg (fun φ : (prismRim n : SSet.{u}) ⟶ R =>
          φ.app d ((Subcomplex.unionProd.ι₁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) Λ[1, 0]).app d
            (b, (SSet.const hornZeroVertex : P ⟶ _).app d o))) hg').trans ?_
        refine (congrArg (fun φ : Δ[n] ⊗ (Λ[1, 0] : SSet.{u}) ⟶ R =>
          φ.app d (b, (SSet.const hornZeroVertex : P ⟶ _).app d o)) hg₁).trans ?_
        refine congrArg (fun o' => g₁.app d (σ.app d b, o')) ?_
        exact congrArg (fun φ : Δ[n] ⊗ P ⟶ P => φ.app d (b, o))
          (stdSimplex.isTerminalObj₀.hom_ext (fst _ _ ≫ stdSimplex.isTerminalObj₀.from _) (snd _ _)))
      (by rw [Category.assoc, hg'π]; rfl)
    refine ⟨⟨⟨l, pullback.hom_ext ?_ ?_, hl⟩⟩⟩
    · refine uncurry_injective ?_
      rw [Category.assoc, uncurry_natural_left, hlG]
      ext d ⟨t, b⟩
      refine (congrArg (fun φ : (prismRim n : SSet.{u}) ⟶ R =>
        φ.app d ((Subcomplex.unionProd.ι₂ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) Λ[1, 0]).app d
          (b, t))) hg').trans ?_
      exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ R => φ.app d (b, t)) hg₂
    · rw [Category.assoc]
      exact (congrArg (_ ≫ ·) hl).trans sq.w.symm
  -- a section extending the given family
  obtain ⟨a, haq, haG⟩ := hmk M.ι ((β_ I (M : SSet.{u})).hom ≫ g₂)
    (by
      ext d ⟨o, m⟩
      exact (congrArg (fun φ : (M : SSet.{u}) ⊗ P ⟶ R => φ.app d (m, o)) hc).symm)
    (by rw [Category.assoc, h₂]; rfl)
  have := hq M.ι inferInstance
  have sq : CommSq a M.ι q (𝟙 N) := ⟨haq.trans (Category.comp_id _).symm⟩
  obtain ⟨a₀, aπ⟩ := hget sq.lift
  rw [sq.fac_right] at a₀ aπ
  refine ⟨(β_ N I).hom ≫ uncurry (sq.lift ≫ pullback.fst _ _), ?_, ?_, ?_⟩
  · ext d ⟨m, o⟩
    exact congrArg (fun φ : P ⊗ N ⟶ R => φ.app d (o, m)) a₀
  · have e := congrArg (fun φ : (M : SSet.{u}) ⟶ E => uncurry (φ ≫ pullback.fst _ _)) sq.fac_left
    simp only [Category.assoc, uncurry_natural_left, haG] at e
    ext d ⟨m, t⟩
    exact congrArg (fun φ : I ⊗ (M : SSet.{u}) ⟶ R => φ.app d (t, m)) e
  · rw [Category.assoc, aπ]
    rfl

/-- If the diagrams on prism rims over `s` in the slice over `y` factor through the family `l` on
`J`, and all extension problems at the vertices of `J` are solved along its edges, then `s` is
orthogonal to the slice over `y`. -/
theorem isOrth_of_solved [Quasicategory C] {J : SSet.{u}} {y : C _⦋0⦌}
    (l : J ⟶ altSliceOver (SSet.yonedaEquiv.symm y)) (s : C _⦋1⦌)
    (hfac : ∀ (n : ℕ) (g : (prismRim n : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm y)),
      g ≫ altSliceOver.forget _ = (prismRim n).ι ≫ snd _ _ ≫ SSet.yonedaEquiv.symm s →
        ∃ (k : J _⦋0⦌) (G : (prismRim n : SSet.{u}) ⊗ Δ[1] ⟶
          altSliceOver (SSet.yonedaEquiv.symm y)),
          ι₀ ≫ G = g ∧ ι₁ ≫ G = SSet.const (l.app _ k))
    (hsolve : ∀ (k : J _⦋0⦌) (n : ℕ) (c : Problem s n ((l ≫ altSliceOver.forget _).app _ k)),
      ∃ ε : Δ[1] ⟶ J, ε.app _ (stdSimplex.obj₀Equiv.symm 0) = k ∧
        SolvesProblem (prismRim n) (snd _ _ ≫ SSet.yonedaEquiv.symm s) c.1 c.2.1
          (ε ≫ l ≫ altSliceOver.forget _)) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm y : Δ[0] ⟶ C)) (SSet.yonedaEquiv.symm s)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  refine isOrth_of_extensions _ fun n g hg => ?_
  obtain ⟨k, G, hG₀, hG₁⟩ := hfac n g hg
  let c : (prismRim n : SSet.{u}) ⊗ Δ[1] ⟶ C := G ≫ altSliceOver.forget _
  have hc₁ : ι₁ ≫ c = SSet.const ((l ≫ altSliceOver.forget _).app _ k) := by
    simp only [c]
    rw [← Category.assoc, hG₁, const_comp]
    rfl
  have hc₀ : ι₀ ≫ c = (prismRim n).ι ≫ snd _ _ ≫ SSet.yonedaEquiv.symm s := by
    simp only [c]
    rw [← Category.assoc, hG₀, hg]
  obtain ⟨ε, hε, hsol⟩ := hsolve k n ⟨c, hc₁, hc₀⟩
  let Gc : cone (prismRim n : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm y) :=
    pushout.desc G (SSet.const (l.app _ k)) (by rw [hG₁, comp_const])
  obtain ⟨g', hg', hg'p⟩ := hsol y (ε ≫ l) Gc (Category.assoc _ _ _)
    (pushout.hom_ext
      (by
        rw [pushout.inl_desc_assoc, coneDesc, pushout.inl_desc])
      (by
        rw [pushout.inr_desc_assoc, coneDesc, pushout.inr_desc, const_comp]
        rfl))
    (by
      rw [← Category.assoc (SSet.const _) ε l, const_comp, hε, const_comp]
      exact pushout.inr_desc _ _ _)
  refine ⟨g', ?_, hg'p⟩
  rw [hg', coneBase, Category.assoc, pushout.inl_desc, hG₀]

/-- **The local object.**  If diagrams of the sources and targets of `S` over the colimit of a
small `κ`-filtered diagram factor through a leg, every object has a local equivalence to an
object to whose slice all of `S` is orthogonal. -/
theorem exists_localEquiv_to_local [Quasicategory C] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hC : ∀ U : SSet.{u}, (∀ d, Small.{w} (U.obj d)) → HasColimitsOfShape U C)
    (hfill : HasSmallFillers.{w} C) (S : Set (C _⦋1⦌)) [Small.{w} S]
    (hfac : ∀ (J : SSet.{u}), (∀ d, Small.{w} (J.obj d)) → SSet.IsCardinalFiltered.{w} κ J →
      ∀ (h : J ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌), IsColimitCocone h y →
      ∀ l : J ⟶ altSliceOver (SSet.yonedaEquiv.symm y), l ▷ Δ[1] ≫ altSliceOver.cocone y = h →
      ∀ s ∈ S, ∀ (n : ℕ) (g : (prismRim n : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm y)),
      g ≫ altSliceOver.forget _ = (prismRim n).ι ≫ snd _ _ ≫ SSet.yonedaEquiv.symm s →
        ∃ (k : J _⦋0⦌) (G : (prismRim n : SSet.{u}) ⊗ Δ[1] ⟶
          altSliceOver (SSet.yonedaEquiv.symm y)),
          ι₀ ≫ G = g ∧ ι₁ ≫ G = SSet.const (l.app _ k))
    (x : C _⦋0⦌) :
    ∃ (y : C _⦋0⦌) (e : Δ[1] ⟶ C), e.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
      e.app _ (stdSimplex.obj₀Equiv.symm 1) = y ∧ IsLocalEquiv.{w} S e ∧
      ∀ s ∈ S, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm y : Δ[0] ⟶ C))
        (SSet.yonedaEquiv.symm s) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  obtain ⟨φ, hφ₀, hφ₁, hφid, hφe⟩ := altSliceUnder.exists_contraction x
  obtain ⟨J, hJs, hJf, hJloc, hid, hJφ, hsolve⟩ :=
    exists_filtered_localEquiv hκ hC hfill S x φ hφ₀ hφ₁
  let D : (J : SSet.{u}) ⟶ C := J.ι ≫ altSlice.forget _
  let k₀ : (J : SSet.{u}) _⦋0⦌ := ⟨altSliceUnder.id x, hid⟩
  obtain ⟨h, y, hh₀, hh⟩ := hC _ hJs D
  obtain ⟨l, hl, hlD⟩ := exists_lift_of_cocone D h hh₀ hh.1
  refine ⟨y, coneEdge k₀ ≫ coneDesc h y hh.1, ?_, ?_, fun R π hπ => ?_, fun s hs => ?_⟩
  · have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ coneEdge k₀ ≫
        coneDesc h y hh.1 = SSet.const (D.app _ k₀) := by
      rw [reassoc_of% (const_zero_coneEdge k₀), coneBase_coneDesc, hh₀, const_comp]
    refine (congrArg (fun φ : Δ[0] ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h₀).trans ?_
    rw [const_app_vertex]
    refine (altSliceUnder.forget_app _).trans ?_
    exact (congrArg (fun ψ : Δ[1] ⟶ C => ψ.app _ (stdSimplex.obj₀Equiv.symm 1))
      (altSliceUnder.edge_id x)).trans (const_app_vertex x _)
  · have h₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ coneEdge k₀ ≫
        coneDesc h y hh.1 = SSet.const y := by
      rw [reassoc_of% (const_one_coneEdge k₀)]
      exact pushout.inr_desc _ _ _
    exact (congrArg (fun φ : Δ[0] ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h₁).trans
      (const_app_vertex y _)
  · refine IsOrth.leg hπ.lifts k₀ _ ?_ (hπ.base _ hJs h y hh)
    rw [coneBase_coneDesc, hh₀]
    let φJ : (J : SSet.{u}) ⊗ Δ[1] ⟶ (J : SSet.{u}) := Subcomplex.lift _ hJφ
    refine hπ.lifts.isOrth_const_of_contraction D k₀ φJ ?_ ?_ ?_ fun k => ?_
    · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, hφ₀, comp_const,
        const_comp]
      rfl
    · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc, hφ₁,
        Category.comp_id, Category.id_comp]
    · rw [← cancel_mono J.ι, Category.assoc, Subcomplex.lift_ι, lift_whiskerRight_assoc,
        const_comp]
      exact hφid
    · rw [Subcomplex.lift_ι_assoc, Category.assoc, lift_whiskerRight_assoc, const_comp]
      rw [show lift (SSet.const (J.ι.app _ k)) (𝟙 Δ[1]) ≫ φ ≫ altSlice.forget _ =
        altSliceUnder.edge (J.ι.app _ k) from hφe _]
      exact hJloc _ k.2 π hπ
  · refine isOrth_of_solved l s (hfac _ hJs hJf h y hh l hl s hs) fun k n c => ?_
    have hD : (l ≫ altSliceOver.forget _).app _ k = D.app _ k :=
      congrArg (fun ψ : (J : SSet.{u}) ⟶ C => ψ.app _ k) hlD
    obtain ⟨ε, hε, hsol⟩ := hsolve k s hs n ⟨c.1, c.2.1.trans (congrArg SSet.const hD), c.2.2⟩
    refine ⟨ε, hε, fun z l' G hl' hG hpt => hsol z l' G (hl'.trans ?_) (hG.trans ?_) hpt⟩
    · exact congrArg (ε ≫ ·) hlD
    · exact pushout.hom_ext (by simp only [coneDesc, pushout.inl_desc])
        (by simp only [coneDesc, pushout.inr_desc, hD]; rfl)

end InfinityCat
