import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.TransportPair
import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongTransports
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowModels
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Arrows to restriction that are universal at every stable square

Let `K` and `T` have strongly initial vertices and let an edge `β` of `K` join the one to the image
of the other.  Sections over `T` are then their values at the vertex, and sections over `K` those
over `β`.  So if every section at the end of `β` has a universal arrow to the end of sections over
`β`, every section over `T` has an arrow to restriction of a section over `K` that is universal
at the right side of every stable square over `K` with `β` on the left and top through `T`.

## Main results

* `InfinityCat.MarkedPair.exists_edge_universalAlong_squares`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {X Y X' Y' X₀ Y₀ C : SSet.{u}}

/-- Universality along composites is universality along the second maps at the images. -/
theorem isUniversalAlong_comp_iff {R : X ⟶ Y} {R' : X' ⟶ Y'} (A : X ⟶ X') (B : Y ⟶ Y')
    {a : X' ⟶ X₀} {c : Y' ⟶ Y₀} {G : X₀ ⟶ Y₀} {w : Y _⦋0⦌} {x : X _⦋0⦌}
    {e : Edge w (R.app _ x)} {e' : Edge (B.app _ w) (R'.app _ (A.app _ x))}
    (he' : e'.edge = B.app _ e.edge) :
    IsUniversalAlong (A ≫ a) (B ≫ c) G e ↔ IsUniversalAlong a c G e' :=
  ⟨fun ⟨f, hf, hu⟩ => ⟨f, hf.trans (congrArg (c.app _) he'.symm), hu⟩,
    fun ⟨f, hf, hu⟩ => ⟨f, hf.trans (congrArg (c.app _) he'), hu⟩⟩

/-- Edges with one class have one class after renaming their ends. -/
theorem homMk_ofEq_congr {x y x' y' : C _⦋0⦌} {a b : Edge x y} (hx : x = x') (hy : y = y')
    (h : HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated) :
    HomotopyCategory.homMk (a.ofEq hx hy).toTruncated =
      HomotopyCategory.homMk (b.ofEq hx hy).toTruncated := by
  subst hx hy
  exact h

namespace MarkedPair

variable {E S K T : SSet.{u}} {q : E ⟶ S} {v : K ⟶ S} {z : T ⟶ K} {β : (Δ[1] : SSet.{u}) ⟶ K}

/-- The base of the top of a square over `K` through `T`. -/
theorem top_base {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K} {τ : (Δ[1] : SSet.{u}) ⟶ T}
    (hτ : endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z) :
    τ ≫ z ≫ v = endIncl 1 (Δ[1] : SSet.{u}) ≫ σ ≫ v := by
  rw [← Category.assoc, ← hτ, Category.assoc]

/-- The end of the top is the end of the right side. -/
theorem topEnd_base {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K} {τ : (Δ[1] : SSet.{u}) ⟶ T}
    (hτ : endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z) :
    (edgeEnd ≫ τ) ≫ z ≫ v = edgeEnd ≫ (ι₁ ≫ σ) ≫ v := by
  rw [Category.assoc, top_base hτ, reassoc_of% edgeEnd_endIncl_one, Category.assoc]

/-- Universality along restrictions depends only on the maps. -/
theorem isUniversalAlong_congr {W : (sectionsOver q (z ≫ v)) _⦋0⦌} {d : (sectionsOver q v) _⦋0⦌}
    {e : Edge W ((restriction q z (rfl : z ≫ v = _)).app _ d)} {r r' : (Δ[1] : SSet.{u}) ⟶ K}
    {p p' : (Δ[0] : SSet.{u}) ⟶ T} (hr : r = r') (hp : p = p') {u₁ u₂ : (Δ[1] : SSet.{u}) ⟶ S}
    (h₁ : r ≫ v = u₁) (g₁ : p ≫ z ≫ v = edgeEnd ≫ u₁) (h₂ : r' ≫ v = u₂)
    (g₂ : p' ≫ z ≫ v = edgeEnd ≫ u₂) :
    IsUniversalAlong (restriction q r h₁) (restriction q p g₁) (restriction q edgeEnd rfl) e ↔
      IsUniversalAlong (restriction q r' h₂) (restriction q p' g₂) (restriction q edgeEnd rfl) e := by
  subst hr hp h₁ h₂
  rfl

/-- The value of a section at a vertex under the start of `γ` is coCartesian over it. -/
theorem mem_valuesIn_of_start {P : K _⦋0⦌ → Set (E _⦋0⦌)}
    (hP : ∀ (h : K _⦋1⦌) (e : E _⦋1⦌), IsCoCartesianEdge q e → q.app _ e = v.app _ h →
      E.δ 1 e ∈ P (K.δ 1 h) → E.δ 0 e ∈ P (K.δ 0 h))
    {x : K _⦋0⦌} (hx : ∀ y, Nonempty (Edge x y)) {d : (sectionsOver q v) _⦋0⦌}
    (hd : (InfinityCat.sectionsAt.value q _ _ d).app _ x ∈ P x) : d ∈ valuesIn q P (𝟙 K) v :=
  fun y => by
  obtain ⟨g⟩ := hx y
  let s := InfinityCat.sectionsAt.value q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) d
  have hsq : q.app _ (s.app _ g.edge) = v.app _ g.edge :=
    congrArg (fun φ : K ⟶ S => φ.app (op ⦋1⦌) g.edge)
      ((InfinityCat.sectionsAt.value_comp d).trans (baseAt_fst v))
  have h := hP g.edge (s.app _ g.edge) (InfinityCat.sectionsAt.isCoCartesianEdge_value d g.edge)
    hsq (by rw [← δ_naturality_apply, g.src_eq]; exact hd)
  rwa [← δ_naturality_apply, g.tgt_eq] at h

variable [Quasicategory S]

/-- **Arrows to restriction universal at all stable squares.** -/
theorem exists_edge_universalAlong_squares [Quasicategory K] (hq : IsCoCartesianFibration q)
    {P : K _⦋0⦌ → Set (E _⦋0⦌)}
    (hP : ∀ (h : K _⦋1⦌) (e : E _⦋1⦌), IsCoCartesianEdge q e → q.app _ e = v.app _ h →
      E.δ 1 e ∈ P (K.δ 1 h) → E.δ 0 e ∈ P (K.δ 0 h))
    {x : K _⦋0⦌} (hx : IsStronglyInitial x) {t : T _⦋0⦌} (ht : IsStronglyInitial t)
    (hβ₀ : edgeStart ≫ β = SSet.const x) (hβ₁ : edgeEnd ≫ β = SSet.const t ≫ z)
    (hex : ∀ m : (sectionsOver q (edgeEnd ≫ β ≫ v)) _⦋0⦌,
      ∃ a : (sectionsOver q (β ≫ v)) _⦋0⦌,
        (∀ b : (sectionsOver q (β ≫ v)) _⦋0⦌, Nonempty (hoObj b ≅ hoObj a) →
          (InfinityCat.sectionsAt.value q _ _ b).app _ (stdSimplex.obj₀Equiv.symm 0) ∈ P x) ∧
        ∃ e : Edge m ((restriction q edgeEnd (rfl : edgeEnd ≫ β ≫ v = _)).app _ a),
          IsUniversalArrow (restriction q edgeEnd (rfl : edgeEnd ≫ β ≫ v = _)) e)
    (W : (sectionsOver q (z ≫ v)) _⦋0⦌) :
    ∃ d ∈ valuesIn q P (𝟙 K) v, ∃ e : Edge W ((restriction q z (rfl : z ≫ v = _)).app _ d),
      ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) (τ : (Δ[1] : SSet.{u}) ⟶ T)
        (hτ : endIncl 1 (Δ[1] : SSet.{u}) ≫ σ = τ ≫ z),
        ι₀ ≫ σ = β → edgeStart ≫ τ = SSet.const t → IsStableSquare q (σ ≫ v) →
        IsUniversalAlong (restriction q (ι₁ ≫ σ) (rfl : (ι₁ ≫ σ) ≫ v = _))
          (restriction q (edgeEnd ≫ τ) (topEnd_base hτ))
          (restriction q edgeEnd (rfl : edgeEnd ≫ (ι₁ ≫ σ) ≫ v = _)) e := by
  have := fun {C : SSet.{u}} (w : C ⟶ S) => quasicategory_sectionsOver hq.1 w
  have hct : SSet.const t ≫ z ≫ v = edgeEnd ≫ β ≫ v := by
    rw [← Category.assoc, ← hβ₁, Category.assoc]
  let a := restriction q β (rfl : β ≫ v = _)
  let c := restriction q (SSet.const t : Δ[0] ⟶ T) hct
  let G := restriction q edgeEnd (rfl : edgeEnd ≫ β ≫ v = _)
  have hsq : restriction q z (rfl : z ≫ v = _) ≫ c = a ≫ G :=
    (restriction_comp _ _).trans ((restriction_congr _ _ hβ₁.symm).trans (restriction_comp _ _).symm)
  have hde : ∀ {C : SSet.{u}} (p : C _⦋0⦌), IsStronglyInitial p → ∀ w : C ⟶ S,
      Descends q w (SSet.const p : Δ[0] ⟶ C) := fun {C} p hp w => by
    have := mono_of_point (SSet.const p : (Δ[0] : SSet.{u}) ⟶ C)
    refine descends_of_leftAnodyne hq ?_ w
    rw [← SSet.yonedaEquiv_symm_zero]
    exact hp.leftAnodyne
  have ha : IsEquivalence a := by
    have := mono_of_point (edgeStart : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    exact Descends.of_comp_right
      (descends_of_leftAnodyne hq leftAnodyne_edgeStart (β ≫ v))
      (hβ₀ ▸ hde x hx v)
  have hc : IsEquivalence c := (descends_iff_isEquivalence _).1 (hde t ht (z ≫ v))
  -- the universal arrow at the edge
  obtain ⟨a₀, ha₀, e₀, he₀⟩ := hex (c.app _ W)
  obtain ⟨-, -, inv, -, H, h₀, h₁, hH⟩ := id ha
  let d := inv.app _ a₀
  let g₀ : Edge (a.app _ d) a₀ := MapEdge.component H h₀ h₁ a₀
  have hg₀ : IsInvertibleEdge g₀ := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH a₀)
  obtain ⟨I⟩ := hg₀.nonempty_invStruct
  have : IsIso (HomotopyCategory.homMk I.inv.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
      ⟨g₀, g₀, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩)
  have hd : d ∈ valuesIn q P (𝟙 K) v := by
    refine mem_valuesIn_of_start hP (x := x) (fun y => ?_) ?_
    · obtain ⟨f, hf₀, hf₁⟩ := exists_edge_of_isStronglyInitial hx (SSet.const y : Δ[0] ⟶ K)
      exact ⟨(edgeOfHom f).ofEq (app_eq_of_const_comp hf₀) (app_eq_of_const_comp hf₁)⟩
    · have := (SSet.isInvertibleEdge_iff_isIso_homMk g₀).1 ((isInvertibleEdge_iff_edge _).1 hg₀)
      have h := ha₀ (a.app _ d) ⟨@asIso _ _ _ _ (HomotopyCategory.homMk g₀.toTruncated) this⟩
      rw [value_restriction, NatTrans.comp_app_apply] at h
      rwa [show β.app _ (stdSimplex.obj₀Equiv.symm 0) = x from (app_eq_of_const_comp hβ₀)] at h
  obtain ⟨e₁, he₁⟩ := TwoCells.exists_homMk_eq (E := sectionsOver q (edgeEnd ≫ β ≫ v))
    (HomotopyCategory.homMk e₀.toTruncated ≫ HomotopyCategory.homMk (I.inv.map G).toTruncated)
  have hu₁ : IsUniversalArrow G e₁ := he₀.of_homMk_eq I.inv he₁.symm
  have htgt : (G.app _ (a.app _ d)) = c.app _ ((restriction q z (rfl : z ≫ v = _)).app _ d) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋0⦌)) d).symm
  let Hc := Truncated.mapHomotopyCategory ((truncation 2).map c)
  have : Hc.IsEquivalence := isEquivalence_hoFunctor_map hc
  obtain ⟨e', he'⟩ := Hc.map_surjective
    (X := HomotopyCategory.mk (V := (truncation 2).obj (sectionsOver q (z ≫ v))) W)
    (Y := HomotopyCategory.mk ((restriction q z (rfl : z ≫ v = _)).app _ d))
    (HomotopyCategory.homMk (e₁.ofEq rfl htgt).toTruncated)
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq e'
  have he : IsUniversalAlong a c G e :=
    ⟨(e.map c).ofEq rfl htgt.symm, rfl, hu₁.congr_homMk
      (homMk_ofEq_congr (a := e₁.ofEq rfl htgt) (b := e.map c) rfl htgt.symm he'.symm)⟩
  refine ⟨d, hd, e, fun σ τ hτ hσ hτ₀ hst => ?_⟩
  subst hσ
  -- restrict to the square
  let A := restriction q σ (rfl : σ ≫ v = _)
  let B := restriction q τ (top_base (v := v) hτ)
  have hsq' : restriction q z (rfl : z ≫ v = _) ≫ B =
      A ≫ restriction q (endIncl 1 (Δ[1] : SSet.{u})) rfl :=
    (restriction_comp _ _).trans ((restriction_congr _ _ hτ.symm).trans (restriction_comp _ _).symm)
  let f : Edge (B.app _ W) ((restriction q (endIncl 1 (Δ[1] : SSet.{u})) rfl).app _ (A.app _ d)) :=
    (e.map B).ofEq rfl (ConcreteCategory.congr_hom (NatTrans.congr_app hsq' (op ⦋0⦌)) d)
  have hr := hst f <| (isUniversalAlong_comp_iff A B (e := e) (e' := f) rfl).1 (by
    rw [restriction_comp, restriction_comp]
    exact (isUniversalAlong_congr rfl hτ₀.symm rfl hct _ _).1 he)
  have hr' := (isUniversalAlong_comp_iff A B (e := e) (e' := f) rfl).2 hr
  rw [restriction_comp, restriction_comp] at hr'
  exact (isUniversalAlong_congr rfl rfl _ _ rfl (topEnd_base hτ)).1 hr'

end MarkedPair

end InfinityCat
