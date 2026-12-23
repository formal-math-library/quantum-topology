import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses

/-!
# Composition with the element of a map of lifts

Let coCartesian sections restrict along a square `h' ≫ f = g ≫ h`.  Suppose that morphisms `a ⟶ C`
are morphisms out of the restriction of `a` along `h` and that these are the lifts along `h` to
some `P`, and likewise morphisms `b ⟶ f^* C` are the lifts along `h'` to some `Z`.  If a prism on
`P'` exhibits a morphism `u : b ⟶ f^* a` as the element of a map `P' ⟶ Z`, composing `u` with the
pullback of a morphism is the map of lifts that this map gives, so it is bijective as soon as
that is.  With `f` a projection and `u` the restriction to constant paths this reduces a
universal arrow of algebras to a bijection of lifts.

## Main results

* `LanglandsSpectral.exists_edge_of_cylinder`, `LanglandsSpectral.exists_prism_of_comp_eq`: edges
  and composites of sections from maps.
* `LanglandsSpectral.bijective_comp_map_of_lifts`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.sectionsAt
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

noncomputable section

namespace LanglandsSpectral

variable {E B K K' T T' P P' Z X : SSet.{u}} {p : E ⟶ B} {t : X _⦋0⦌}
  {G : K ⊗ X ⟶ B} {G' : K' ⊗ X ⟶ B} {GT : T ⊗ X ⟶ B} {GT' : T' ⊗ X ⟶ B}

/-- A transformation over the base between two sections is the cylinder of an edge. -/
theorem exists_edge_of_cylinder {a b : (sectionsAt p G t : SSet.{u}) _⦋0⦌} (H : K ⊗ Δ[1] ⟶ E)
    (hH : H ≫ p = fst _ _ ≫ base G t) (h₀ : ι₀ ≫ H = value p G t a)
    (h₁ : ι₁ ≫ H = value p G t b) : ∃ e : Edge a b, cylinder e = H := by
  obtain ⟨m, hm, hm'⟩ := sectionArrows.exists_lift (q := p) (a := value p G t a)
    (b := value p G t b) (𝟙 K) ((β_ Δ[1] K).hom ≫ H)
    (by rw [← Category.assoc, sectionsAt.endIncl_braiding, Category.id_comp]; exact h₀)
    (by rw [← Category.assoc, sectionsAt.endIncl_braiding, Category.id_comp]; exact h₁)
    (by rw [Category.assoc, hH, braiding_hom_fst_assoc, Category.id_comp, value_comp])
  obtain ⟨e, he⟩ := sectionsAt.exists_edge m hm
  exact ⟨e, (cancel_epi (β_ Δ[1] K).hom).1 (he.2.symm.trans hm')⟩

/-- A composite in the homotopy category of sections has a prism. -/
theorem exists_prism_of_comp_eq [Quasicategory (sectionsAt p G t : SSet.{u})]
    {x₁ x₂ x₃ : (sectionsAt p G t : SSet.{u}) _⦋0⦌} (e₁₂ : Edge x₁ x₂) (e₂₃ : Edge x₂ x₃)
    (e₁₃ : Edge x₁ x₃) (h : HomotopyCategory.homMk e₁₂.toTruncated ≫
      HomotopyCategory.homMk e₂₃.toTruncated = HomotopyCategory.homMk e₁₃.toTruncated) :
    ∃ l : K ⊗ Δ[2] ⟶ E, l ≫ p = fst _ _ ≫ base G t ∧
      K ◁ stdSimplex.δ 2 ≫ l = cylinder e₁₂ ∧ K ◁ stdSimplex.δ 0 ≫ l = cylinder e₂₃ ∧
      K ◁ stdSimplex.δ 1 ≫ l = cylinder e₁₃ := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e₁₂ e₂₃ e₁₃).2 h
  have hface : ∀ (i : Fin 3) (d : (sectionsAt p G t : SSet.{u}) _⦋1⦌),
      (sectionsAt p G t : SSet.{u}).δ i s.simplex = d →
      K ◁ stdSimplex.δ i ≫ K ◁ SSet.yonedaEquiv.symm s.simplex ≫ family p G t =
        K ◁ SSet.yonedaEquiv.symm d ≫ family p G t := fun i d hd => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, SSet.δ_comp_yonedaEquiv_symm, hd]
  exact ⟨K ◁ SSet.yonedaEquiv.symm s.simplex ≫ family p G t,
    by rw [Category.assoc, family_comp, whiskerLeft_fst_assoc],
    hface 2 _ s.d₂, hface 0 _ s.d₀, hface 1 _ s.d₁⟩

variable {h : T ⟶ K} {h' : T' ⟶ K'} {f : K' ⟶ K} {g : T' ⟶ T} {q : P ⟶ K} {r : Z ⟶ K'}
  {q' : P' ⟶ K'} {gP : P' ⟶ P} {c' : P' ⟶ Z}
  [Quasicategory (sectionsAt p G t : SSet.{u})] [Quasicategory (sectionsAt p GT t : SSet.{u})]
  {Fh : (sectionsAt p G t : SSet.{u}) ⟶ (sectionsAt p GT t : SSet.{u})}
  {Fh' : (sectionsAt p G' t : SSet.{u}) ⟶ (sectionsAt p GT' t : SSet.{u})}
  {Ff : (sectionsAt p G t : SSet.{u}) ⟶ (sectionsAt p G' t : SSet.{u})}

/-- **Composition with the element of a map of lifts is the map of lifts**, so it is bijective as
soon as that is. -/
theorem bijective_comp_map_of_lifts (w : h' ≫ f = g ≫ h)
    (hFh : T ◁ Fh ≫ family p GT t = h ▷ _ ≫ family p G t)
    (hFh' : T' ◁ Fh' ≫ family p GT' t = h' ▷ _ ≫ family p G' t)
    (hFf : K' ◁ Ff ≫ family p G' t = f ▷ _ ≫ family p G t)
    {a C : (sectionsAt p G t : SSet.{u}) _⦋0⦌} {b : (sectionsAt p G' t : SSet.{u}) _⦋0⦌}
    {N : (sectionsAt p GT t : SSet.{u}) _⦋0⦌} {N' : (sectionsAt p GT' t : SSet.{u}) _⦋0⦌}
    (εC : Edge (Fh.app _ C) N) (εC' : Edge (Fh'.app _ (Ff.app _ C)) N')
    (hεC' : cylinder εC' = g ▷ Δ[1] ≫ cylinder εC)
    (hA : Function.Bijective fun φ : HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt p G t : SSet.{u})) a ⟶ HomotopyCategory.mk C =>
      (mapHomotopyCategory ((truncation 2).map Fh)).map φ ≫
        HomotopyCategory.homMk εC.toTruncated)
    (hB : Function.Bijective fun φ : HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt p G' t : SSet.{u})) b ⟶
          HomotopyCategory.mk (Ff.app _ C) =>
      (mapHomotopyCategory ((truncation 2).map Fh')).map φ ≫
        HomotopyCategory.homMk εC'.toTruncated)
    (εA : P ⊗ Δ[1] ⟶ E) (εB : Z ⊗ Δ[1] ⟶ E)
    {ΨA : π₀ (mapOver h q) → (HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt p GT t : SSet.{u})) (Fh.app _ a) ⟶
          HomotopyCategory.mk N)}
    (hΨA : Function.Bijective ΨA)
    (hΨA' : ∀ l, ∃ d : Edge (Fh.app _ a) N, cylinder d = mapOverVertex l ▷ Δ[1] ≫ εA ∧
      ΨA (π₀.mk l) = HomotopyCategory.homMk d.toTruncated)
    {ΨB : π₀ (mapOver h' r) → (HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt p GT' t : SSet.{u})) (Fh'.app _ b) ⟶
          HomotopyCategory.mk N')}
    (hΨB : Function.Bijective ΨB)
    (hΨB' : ∀ l, ∃ d : Edge (Fh'.app _ b) N', cylinder d = mapOverVertex l ▷ Δ[1] ≫ εB ∧
      ΨB (π₀.mk l) = HomotopyCategory.homMk d.toTruncated)
    (σ : mapOver h q ⟶ mapOver h' r) (hσ : Function.Bijective (SSet.mapπ₀ σ))
    (hσ' : ∀ l, ∃ l' : T' ⟶ P', l' ≫ q' = h' ∧ l' ≫ gP = g ≫ mapOverVertex l ∧
      mapOverVertex (σ.app _ l) = l' ≫ c')
    (u : Edge b (Ff.app _ a)) (Q : P' ⊗ Δ[2] ⟶ E) (hQ : Q ≫ p = fst _ _ ≫ q' ≫ base G' t)
    (hQ₂ : P' ◁ stdSimplex.δ 2 ≫ Q = q' ▷ Δ[1] ≫ cylinder u)
    (hQ₀ : P' ◁ stdSimplex.δ 0 ≫ Q = gP ▷ Δ[1] ≫ εA)
    (hQ₁ : P' ◁ stdSimplex.δ 1 ≫ Q = c' ▷ Δ[1] ≫ εB) :
    Function.Bijective fun φ : HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt p G t : SSet.{u})) a ⟶ HomotopyCategory.mk C =>
      HomotopyCategory.homMk u.toTruncated ≫ (mapHomotopyCategory
        ((truncation 2).map Ff)).map φ := by
  have hval : ∀ x, value p GT' t (Fh'.app _ (Ff.app _ x)) = g ≫ value p GT t (Fh.app _ x) :=
    fun x => by rw [value_app hFh', value_app hFf, value_app hFh, reassoc_of% w]
  have hbase : base GT' t = g ≫ base GT t := by
    rw [← value_comp (Fh'.app _ (Ff.app _ C)), hval, Category.assoc, value_comp]
  have hbase' : base GT' t = h' ≫ base G' t := by
    rw [← value_comp (Fh'.app _ b), value_app hFh', Category.assoc, value_comp]
  have hN : value p GT' t N' = g ≫ value p GT t N := by
    rw [← ι₁_cylinder εC', hεC', ι₁_comp_assoc, ι₁_cylinder]
  let Φ := fun φ : HomotopyCategory.mk
      (V := (truncation 2).obj (sectionsAt p G t : SSet.{u})) a ⟶ HomotopyCategory.mk C =>
    HomotopyCategory.homMk u.toTruncated ≫ (mapHomotopyCategory ((truncation 2).map Ff)).map φ
  let eA := Equiv.ofBijective _ hA
  let eΨ := Equiv.ofBijective _ hΨA
  suffices key : ∀ φ, (mapHomotopyCategory ((truncation 2).map Fh')).map (Φ φ) ≫
      HomotopyCategory.homMk εC'.toTruncated =
        ΨB (SSet.mapπ₀ σ ((eA.trans eΨ.symm) φ)) by
    refine (hB.of_comp_iff' Φ).1 ?_
    have hc := hΨB.comp (hσ.comp (eA.trans eΨ.symm).bijective)
    refine ⟨fun φ ψ h => hc.1 ?_, fun η => (hc.2 η).imp fun φ hφ => (key φ).trans hφ⟩
    exact (key φ).symm.trans (h.trans (key ψ))
  intro φ
  obtain ⟨l, hl⟩ := π₀.mk_surjective (eΨ.symm (eA φ))
  obtain ⟨d, hd, hd'⟩ := hΨA' l
  obtain ⟨dB, hdB, hdB'⟩ := hΨB' (σ.app _ l)
  obtain ⟨l', hl'q, hl'g, hl'c⟩ := hσ' l
  obtain ⟨x, rfl⟩ := TwoCells.exists_homMk_eq φ
  have hAd : HomotopyCategory.homMk (x.map Fh).toTruncated ≫
      HomotopyCategory.homMk εC.toTruncated = HomotopyCategory.homMk d.toTruncated := by
    rw [← hd', hl]
    refine Eq.trans ?_ (eΨ.apply_symm_apply _).symm
    exact (congrArg (· ≫ _) (mapHomotopyCategory_homMk _ _)).symm
  obtain ⟨R, hR, hR₂, hR₀, hR₁⟩ := exists_prism_of_comp_eq _ _ _ hAd
  obtain ⟨e, he⟩ := exists_edge_of_cylinder (p := p) (G := GT') (t := t)
    (a := Fh'.app _ (Ff.app _ a)) (b := N') (g ▷ Δ[1] ≫ cylinder d)
    (by rw [Category.assoc, cylinder_comp, whiskerRight_fst_assoc, hbase])
    (by rw [ι₀_comp_assoc, ι₀_cylinder, hval])
    (by rw [ι₁_comp_assoc, ι₁_cylinder, hN])
  have h₁ : HomotopyCategory.homMk ((x.map Ff).map Fh').toTruncated ≫
      HomotopyCategory.homMk εC'.toTruncated = HomotopyCategory.homMk e.toTruncated :=
    homMk_comp_of_prism _ _ _ (g ▷ Δ[2] ≫ R)
      (by rw [Category.assoc, hR, whiskerRight_fst_assoc, hbase])
      (by
        rw [whisker_exchange_assoc, hR₂, cylinder_map hFh, cylinder_map hFh', cylinder_map hFf,
          ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, w])
      (by rw [whisker_exchange_assoc, hR₀, hεC'])
      (by rw [whisker_exchange_assoc, hR₁, he])
  have h₂ : HomotopyCategory.homMk (u.map Fh').toTruncated ≫
      HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk dB.toTruncated :=
    homMk_comp_of_prism _ _ _ (l' ▷ Δ[2] ≫ Q)
      (by rw [Category.assoc, hQ, whiskerRight_fst_assoc, reassoc_of% hl'q, hbase'])
      (by
        rw [whisker_exchange_assoc, hQ₂, cylinder_map hFh', ← comp_whiskerRight_assoc, hl'q])
      (by
        rw [whisker_exchange_assoc, hQ₀, he, hd, ← comp_whiskerRight_assoc,
          ← comp_whiskerRight_assoc, hl'g])
      (by rw [whisker_exchange_assoc, hQ₁, hdB, ← comp_whiskerRight_assoc, hl'c])
  have hσl : SSet.mapπ₀ σ ((eA.trans eΨ.symm) (HomotopyCategory.homMk x.toTruncated)) =
      π₀.mk (σ.app _ l) := by
    exact (congrArg (SSet.mapπ₀ σ) hl.symm).trans (SSet.mapπ₀_mk _ _)
  rw [hσl, hdB', ← h₂, ← h₁, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine ((mapHomotopyCategory ((truncation 2).map Fh')).map_comp _ _).trans ?_
  refine congr (congrArg _ (mapHomotopyCategory_homMk _ _)) ?_
  exact (congrArg _ (mapHomotopyCategory_homMk _ _)).trans (mapHomotopyCategory_homMk _ _)

end LanglandsSpectral

end
