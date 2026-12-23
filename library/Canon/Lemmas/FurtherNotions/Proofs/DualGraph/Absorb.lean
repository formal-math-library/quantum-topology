/-
Automorphisms on the ribbons of a graph in a bordism move to the coupons.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.CouponColours
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Gauge

/-!
# Automorphisms on the ribbons move to the coupons

A graph in a bordism with an expression on every ribbon whose value is an automorphism of its colour
has, in every Reshetikhin–Turaev theory, the map of the graph in which these automorphisms are
composed with the coupons at chosen ends of the ribbons.

## Main definitions

* `FurtherNotions.DualGraph.absorbed`: the colours with the automorphisms that they carry at a coupon.

## Main results

* `FurtherNotions.DualGraph.map_eq_recolour`: the automorphisms move to the coupons.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter DGGPR
open DefectTQFT FieldTheoryResults.Orbifold.Gauge
open FurtherTheory.Orbifold (ShowsIn exists_showsIn map_eq_of_showsIn threeFigure_id)

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- The colour of the half of a ribbon with the base `b`, with the automorphism that it carries if
the automorphism `w r` of the colour of every ribbon `r` moves to the end `e r`. -/
def carried (Γ : RibbonGraphB) {X : Fin Γ.ribbons → C} (w : ∀ r, X r ≅ X r)
    (e : Fin Γ.ribbons → Bool) (b : Fin Γ.ribbons × Bool) : IsoGraph (𝟭 C) :=
  ⟨X b.1, X b.1,
    if b.2 = e b.1 then if e b.1 = Γ.dir b.1 then (w b.1).symm else w b.1 else Iso.refl _⟩

open Classical in
/-- The colour of the ribbon `r` with the automorphism that it carries at the coupon `c`, if the
automorphism `w r` of the colour of every ribbon `r` moves to the end `e r`. -/
def absorbed (Γ : RibbonGraphB) {X : Fin Γ.ribbons → C} (w : ∀ r, X r ≅ X r)
    (e : Fin Γ.ribbons → Bool) (c : Fin Γ.coupons) (r : Fin Γ.ribbons) : IsoGraph (𝟭 C) :=
  ⟨X r, X r, if ∃ top, (r, e r) ∈ Γ.legs c top then
    if e r = Γ.dir r then (w r).symm else w r else Iso.refl _⟩

variable {G H : CobordismGraph (S := S) (S' := S') W} {ψ ψ' : ℝ × ℝ × ℝ → W.carrier}
  {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier}
  {m : Fin G.diagram.graph.ribbons → ℝ}
  {w : ∀ r, G.diagram.colouring.ribbon r ≅ G.diagram.colouring.ribbon r}
  {e : Fin G.diagram.graph.ribbons → Bool} {κ : W.carrier → IsoGraph (𝟭 C)}

/-- The ribbons between the coupons carry automorphisms, which are trivial at free ends. -/
theorem exists_carried_eq (hψ : IsClosedChart G ψ)
    (hG : ∀ r, G.diagram.graph.annular r = false) (hm : IsMiddle G ψ β m)
    (hψ' : IsClosedChart H ψ') (hH : H.figure = withCoupons G β fun r => (w r).hom)
    (he : ∀ r, ¬ G.diagram.graph.IsFree (r, e r))
    (hκ : ∀ b, ∀ x ∈ half G ψ m b, κ x = carried G.diagram.graph w e b)
    (ρ : Fin H.diagram.graph.ribbons) :
    ∃ φ : H.diagram.colouring.ribbon ρ ≅ H.diagram.colouring.ribbon ρ,
      (∀ s ∈ Icc (0 : ℝ) 1, H.diagram.strand ρ s ∈ openCube →
        κ (ψ' (H.diagram.strand ρ s)) =
          ⟨H.diagram.colouring.ribbon ρ, H.diagram.colouring.ribbon ρ, φ⟩) ∧
      ∀ ε, H.diagram.graph.IsFree (ρ, ε) → φ = Iso.refl _ := by
  obtain ⟨b, hb, hc, hfree⟩ := exists_half_of_ribbon hψ hG hm hψ' hH ρ
  generalize H.diagram.colouring.ribbon ρ = X at hc ⊢
  subst hc
  refine ⟨_, fun s hs hcube => hκ b _ (hb s hs hcube), fun ε hε => if_neg fun h => ?_⟩
  exact he b.1 (h ▸ hfree ε hε)

end Colours

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

omit [Preadditive C] in
/-- The morphisms of the coupons lift to colours with automorphisms. -/
theorem exists_lift (θ : 𝟭 C ≅ 𝟭 C) {Γ : RibbonGraphB} (K : Γ.Colouring C)
    (col : Fin Γ.ribbons → IsoGraph (𝟭 C)) (hcol : ∀ r, (col r).left = K.ribbon r) :
    ∃ χ : Γ.Colouring (IsoGraph (𝟭 C)), χ.ribbon = col ∧
      ∀ c, Arrow.mk (IsoGraph.fst.map (χ.coupon c)) = Arrow.mk (K.coupon c) := by
  have h : ∀ c top, IsoGraph.fst.obj (Γ.baseColour col c top) = Γ.baseColour K.ribbon c top :=
    fun c top => ((leftStrict θ).obj_baseColour Γ col c top).trans
      (congrArg (Γ.baseColour · c top) (funext hcol))
  refine ⟨⟨col, fun c => IsoGraph.fst.preimage
    (eqToHom (h c false) ≫ K.coupon c ≫ eqToHom (h c true).symm)⟩, rfl, fun c => ?_⟩
  exact (congrArg Arrow.mk (Functor.map_preimage _ _)).trans (Assembly.arrow_mk_eqToHom _ _ _)

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {G H : CobordismGraph (S := S) (S' := S') W} {ψ ψ' : ℝ × ℝ × ℝ → W.carrier}
  {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier}
  {m : Fin G.diagram.graph.ribbons → ℝ}
  {w : ∀ r, G.diagram.colouring.ribbon r ≅ G.diagram.colouring.ribbon r}
  {e : Fin G.diagram.graph.ribbons → Bool} {κ : W.carrier → IsoGraph (𝟭 C)}

omit [Preadditive C] in
/-- At a coupon of the old graph the automorphisms of the ribbons that end there are composed with
its morphism. -/
theorem snd_map_eq_of_coupon (θ : 𝟭 C ≅ 𝟭 C) (hψ : IsClosedChart G ψ) (hβ : HasCubes G β)
    (hm : IsMiddle G ψ β m) (hψ' : IsClosedChart H ψ')
    (hH : H.figure = withCoupons G β fun r => (w r).hom)
    (hends : ∀ r c top top', ¬ ((r, true) ∈ G.diagram.graph.legs c top ∧
      (r, false) ∈ G.diagram.graph.legs c top'))
    (hκ : ∀ b, ∀ x ∈ half G ψ m b, κ x = carried G.diagram.graph w e b)
    {χ : H.diagram.graph.Colouring (IsoGraph (𝟭 C))}
    (hχ : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, H.diagram.strand ρ s ∈ openCube →
      κ (ψ' (H.diagram.strand ρ s)) = χ.ribbon ρ)
    {c : Fin H.diagram.graph.coupons} {c' : Fin G.diagram.graph.coupons}
    (hsame : IsSameCoupon (ψ' ∘ unitSquare.domRestrict (H.diagram.plaque c))
      (ψ ∘ unitSquare.domRestrict (G.diagram.plaque c')))
    (hfst : Arrow.mk (IsoGraph.fst.map (χ.coupon c)) = Arrow.mk (G.diagram.colouring.coupon c'))
    {g : G.diagram.graph.baseColour G.diagram.colouring.ribbon c' false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c' true}
    (hg : ∀ f : G.diagram.graph.baseColour (absorbed G.diagram.graph w e c') c' false ⟶
        G.diagram.graph.baseColour (absorbed G.diagram.graph w e c') c' true,
      Arrow.mk (IsoGraph.fst.map f) = Arrow.mk (G.diagram.colouring.coupon c') →
        Arrow.mk (IsoGraph.snd.map f) = Arrow.mk g) :
    Arrow.mk (IsoGraph.snd.map (χ.coupon c)) = Arrow.mk g := by
  obtain ⟨χ', hχ', -⟩ :=
    exists_lift θ G.diagram.colouring (absorbed G.diagram.graph w e c') fun _ => rfl
  have h := baseColour_eq_of_coupon hψ hβ hm hψ' hH hκ χ hχ hsame χ' fun top b hb => by
    rw [hχ']
    have hiff : b.2 = e b.1 ↔ ∃ top, (b.1, e b.1) ∈ G.diagram.graph.legs c' top := by
      refine ⟨fun h => ⟨top, h ▸ hb⟩, fun ⟨top', h'⟩ => by_contra fun hne => ?_⟩
      obtain ⟨r, ε⟩ := b
      cases ε <;> cases h : e r <;> simp only [h] at hne h'
      exacts [hne trivial, hends r c' top' top ⟨h', hb⟩, hends r c' top top' ⟨hb, h'⟩, hne trivial]
    simp only [carried, absorbed, hiff]
  rw [hχ'] at h
  have hf : Arrow.mk (eqToHom (h false) ≫ χ.coupon c ≫ eqToHom (h true).symm) =
      Arrow.mk (χ.coupon c) := Assembly.arrow_mk_eqToHom _ _ _
  refine (congrArg IsoGraph.snd.mapArrow.obj hf.symm).trans (hg _ ?_)
  exact (congrArg IsoGraph.fst.mapArrow.obj hf).trans hfst

omit [Preadditive C] [BraidedCategory C] in
/-- At a new coupon the automorphisms of the two halves of the ribbon cancel its morphism. -/
theorem snd_map_eq_of_cube (hψ : IsClosedChart G ψ)
    (hG : ∀ r, G.diagram.graph.annular r = false) (hβ : HasCubes G β)
    (hm : IsMiddle G ψ β m) (hψ' : IsClosedChart H ψ')
    (hH : H.figure = withCoupons G β fun r => (w r).hom)
    (hκ : ∀ b, ∀ x ∈ half G ψ m b, κ x = carried G.diagram.graph w e b)
    {χ : H.diagram.graph.Colouring (IsoGraph (𝟭 C))}
    (hχ : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, H.diagram.strand ρ s ∈ openCube →
      κ (ψ' (H.diagram.strand ρ s)) = χ.ribbon ρ)
    {c : Fin H.diagram.graph.coupons} {r : Fin G.diagram.graph.ribbons}
    (hsame : IsSameCoupon (ψ' ∘ unitSquare.domRestrict (H.diagram.plaque c))
      (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square))
    (hfst : Arrow.mk (IsoGraph.fst.map (χ.coupon c)) = Arrow.mk (w r).hom) :
    Arrow.mk (IsoGraph.snd.map (χ.coupon c)) = Arrow.mk (𝟙 (G.diagram.colouring.ribbon r)) := by
  let g : carried G.diagram.graph w e (r, !G.diagram.graph.dir r) ⟶
      carried G.diagram.graph w e (r, G.diagram.graph.dir r) := (w r).hom
  obtain ⟨h, h'⟩ := baseColour_eq_of_cube hψ hG hβ hm hψ' hH hκ χ hχ hsame g
  have hc : Arrow.mk (χ.coupon c) = Arrow.mk g := RT.Recolour.arrow_eq_of_mapArrow h h' hfst
  refine (congrArg IsoGraph.snd.mapArrow.obj hc).trans (congrArg Arrow.mk ?_)
  show (carried G.diagram.graph w e (r, !G.diagram.graph.dir r)).iso.inv ≫ (w r).hom ≫
    (carried G.diagram.graph w e (r, G.diagram.graph.dir r)).iso.hom = 𝟙 _
  unfold carried
  by_cases h : e r = G.diagram.graph.dir r
  · simp [h]
  · simp [Bool.eq_not_of_ne h]

/-- The graph `G` with the morphisms `g` at its coupons. -/
abbrev withMorphisms (G : CobordismGraph (S := S) (S' := S') W)
    (g : ∀ c, G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true) :
    CobordismGraph (S := S) (S' := S') W :=
  ((⟨W, G, 0⟩ : DecoratedCobordism S S').recolour ⟨G.diagram.colouring.ribbon, g⟩
    fun _ _ => rfl).graph

omit [Preadditive C] [BraidedCategory C] in
/-- The graph with other morphisms at the coupons has the same continued embedding. -/
theorem IsClosedChart.withMorphisms (hψ : IsClosedChart G ψ)
    (g : ∀ c, G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true) :
    IsClosedChart (withMorphisms G g) ψ :=
  ⟨hψ.eqOn, hψ.continuousOn, hψ.injOn, hψ.bottom_eq, hψ.top_eq⟩

omit [Preadditive C] [BraidedCategory C] in
/-- The graph with other morphisms at the coupons has the same points. -/
theorem figure_fst_withMorphisms
    (g : ∀ c, G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true) :
    (withMorphisms G g).figure.1 = G.figure.1 :=
  Set.ext fun z => ((withMorphisms G g).mem_figure_fst_iff z).trans (G.mem_figure_fst_iff z).symm

omit [Preadditive C] [BraidedCategory C] in
/-- The graph with other morphisms at the coupons has the same cubes. -/
theorem HasCubes.withMorphisms (hβ : HasCubes G β) (hψ : IsClosedChart G ψ)
    (g : ∀ c, G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true) :
    HasCubes (withMorphisms G g) β := by
  refine ⟨hβ.isOrientedCube, hβ.disjoint, hβ.exists_mem, fun r => Prod.ext ?_ ?_⟩
  · refine Eq.trans ?_ (congrArg Prod.fst (hβ.part_eq r))
    simp only [ManifoldFigure.part, figure_fst_withMorphisms]
  · refine Eq.trans (Set.eq_empty_of_forall_notMem fun w hw => ?_)
      (Set.eq_empty_of_forall_notMem fun w hw => ?_).symm
    · obtain ⟨hw, _, ⟨q, rfl⟩, hq⟩ := hw
      obtain ⟨c, -, hs⟩ := ((hψ.withMorphisms g).mem_figure_snd_iff w).1 hw
      exact hβ.notMem ((hψ.mem_figure_snd_iff (w.1, _)).2 ⟨c, rfl, hs⟩) q r hq
    · obtain ⟨_, h, -⟩ := hw
      exact h.elim

omit [Preadditive C] [BraidedCategory C] in
/-- The figure of the graph with coupons on the ribbons and other morphisms at all coupons. -/
theorem figure_withMorphisms_eq (hψ : IsClosedChart G ψ) (hψ' : IsClosedChart H ψ')
    {f f' : ∀ r, G.diagram.colouring.ribbon r ⟶ G.diagram.colouring.ribbon r}
    (hH : H.figure = withCoupons G β f)
    {g : ∀ c, G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true}
    {g' : ∀ c, H.diagram.graph.baseColour H.diagram.colouring.ribbon c false ⟶
      H.diagram.graph.baseColour H.diagram.colouring.ribbon c true}
    (hg : ∀ c c', IsSameCoupon (ψ' ∘ unitSquare.domRestrict (H.diagram.plaque c))
      (ψ ∘ unitSquare.domRestrict (G.diagram.plaque c')) →
        Arrow.mk (H.diagram.colouring.coupon c) = Arrow.mk (G.diagram.colouring.coupon c') →
          Arrow.mk (g' c) = Arrow.mk (g c'))
    (hf : ∀ c r, IsSameCoupon (ψ' ∘ unitSquare.domRestrict (H.diagram.plaque c))
      (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square) →
        Arrow.mk (H.diagram.colouring.coupon c) = Arrow.mk (f r) →
          Arrow.mk (g' c) = Arrow.mk (f' r)) :
    (withMorphisms H g').figure = withCoupons (withMorphisms G g) β f' := by
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · rw [figure_fst_withMorphisms, hH]
    simp only [withCoupons, figure_fst_withMorphisms]
    rfl
  · have hiff := (hψ'.withMorphisms g').mem_figure_snd_iff w
    constructor
    · intro hw
      obtain ⟨c, h1, h2⟩ := hiff.1 hw
      have hc : (ψ' ∘ unitSquare.domRestrict (H.diagram.plaque c),
          Arrow.mk (H.diagram.colouring.coupon c)) ∈ H.figure.2 :=
        (hψ'.mem_figure_snd_iff _).2 ⟨c, rfl, IsSameCoupon.refl _⟩
      rw [hH] at hc
      rcases hc with hc | ⟨r, h3, h4⟩
      · obtain ⟨c', h3, h4⟩ := (hψ.mem_figure_snd_iff _).1 hc
        exact Or.inl (((hψ.withMorphisms g).mem_figure_snd_iff w).2
          ⟨c', h1.trans (hg c c' h4.symm h3), h4.trans h2⟩)
      · exact Or.inr ⟨r, h1.trans (hf c r h4.symm h3), h4.trans h2⟩
    · rintro (hw | ⟨r, h1, h2⟩)
      · obtain ⟨c', h1, h2⟩ := ((hψ.withMorphisms g).mem_figure_snd_iff w).1 hw
        have hc : (ψ ∘ unitSquare.domRestrict (G.diagram.plaque c'),
            Arrow.mk (G.diagram.colouring.coupon c')) ∈ H.figure.2 :=
          hH ▸ Or.inl ((hψ.mem_figure_snd_iff _).2 ⟨c', rfl, IsSameCoupon.refl _⟩)
        obtain ⟨c, h3, h4⟩ := (hψ'.mem_figure_snd_iff _).1 hc
        exact hiff.2 ⟨c, h1.trans (hg c c' h4 h3.symm).symm, h4.trans h2⟩
      · have hc : (β r ∘ slab ∘ unitSquare.domRestrict RibbonDiagramB.square,
            Arrow.mk (f r)) ∈ H.figure.2 := hH ▸ Or.inr ⟨r, rfl, IsSameCoupon.refl _⟩
        obtain ⟨c, h3, h4⟩ := (hψ'.mem_figure_snd_iff _).1 hc
        exact hiff.2 ⟨c, h1.trans (hf c r h4 h3.symm).symm, h4.trans h2⟩

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- **The automorphisms on the ribbons move to the coupons.** A graph in which an expression stands
on every ribbon, whose value is the automorphism `w r` of its colour, has the same map as the graph
whose coupons have absorbed these automorphisms at the ends `e r`. -/
theorem map_eq_recolour (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ d) (hG : ∀ r, G.diagram.graph.annular r = false)
    (hends : ∀ r c top top', ¬ ((r, true) ∈ G.diagram.graph.legs c top ∧
      (r, false) ∈ G.diagram.graph.legs c top'))
    (hβ : HasCubes G β) {X : Fin G.diagram.graph.ribbons → C}
    (hX : G.diagram.colouring.ribbon = X) (w : ∀ r, X r ≅ X r)
    (e : Fin G.diagram.graph.ribbons → Bool) (he : ∀ r, ¬ G.diagram.graph.IsFree (r, e r))
    (g : ∀ c, G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true)
    (hg : ∀ c (f : G.diagram.graph.baseColour (absorbed G.diagram.graph w e c) c false ⟶
        G.diagram.graph.baseColour (absorbed G.diagram.graph w e c) c true),
      Arrow.mk (IsoGraph.fst.map f) = Arrow.mk (G.diagram.colouring.coupon c) →
        Arrow.mk (IsoGraph.snd.map f) = Arrow.mk (g c))
    {E : ∀ r, RibbonDiagramB C (FreeMonoidalCategory.of (X r, true))
      (FreeMonoidalCategory.of (X r, true))}
    (hE : ∀ r, RibbonDiagramB.eval θ (E r) = (w r).hom) (hH : ShowsIn G β E H) (n : ℤ) :
    Z.map (⟨W, H, n⟩ : DecoratedCobordism S S') =
      Z.map ((⟨W, G, n⟩ : DecoratedCobordism S S').recolour ⟨G.diagram.colouring.ribbon, g⟩
        fun _ _ => rfl) := by
  subst hX
  have hmap : ∀ {G G' : CobordismGraph (S := S) (S' := S') W}, G.figure = G'.figure →
      Z.map (⟨W, G, n⟩ : DecoratedCobordism S S') = Z.map (⟨W, G', n⟩ : DecoratedCobordism S S') :=
    fun h => FieldTheoryResults.Orbifold.Local.map_eq_of_figure_map Z _ _ (Diffeomorph.refl _ _ _)
      (CGP.isBordismEquiv_refl W) ((BordismFigure.map_id_eq _).trans h) n
  obtain ⟨H₁, hH₁, -⟩ := exists_showsIn G hβ.isOrientedCube hβ.disjoint hβ.part_eq
    fun r => RibbonDiagramB.coupon _ _ (w r).hom
  have hfig := figure_eq_withCoupons hβ hH₁
  refine (map_eq_of_showsIn Z hθ hd hβ.isOrientedCube hβ.disjoint hβ.part_eq hE hH hH₁ n).trans ?_
  rcases isEmpty_or_nonempty W.carrier with hW | hW
  · have : IsEmpty (unitSquare → W.carrier) :=
      ⟨fun q => hW.false (q ⟨0, ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩)⟩
    exact hmap (Subsingleton.elim _ _)
  obtain ⟨ψ, hψ⟩ := exists_closedChart G
  obtain ⟨ψ', hψ'⟩ := exists_closedChart H₁
  obtain ⟨m, hm⟩ := exists_isMiddle hψ hG hβ
  classical
  let κ : W.carrier → IsoGraph (𝟭 C) := fun x =>
    if h : ∃ b, x ∈ half G ψ m b then carried G.diagram.graph w e h.choose
    else ⟨𝟙_ C, 𝟙_ C, Iso.refl _⟩
  have hκ : ∀ b, ∀ x ∈ half G ψ m b, κ x = carried G.diagram.graph w e b := fun b x hx => by
    have h : ∃ b, x ∈ half G ψ m b := ⟨b, hx⟩
    exact (dif_pos h).trans (congrArg (carried G.diagram.graph w e)
      (eq_of_mem_half hψ hG h.choose_spec (half_subset_closedHalf m b hx)))
  choose φ hφ hfree using exists_carried_eq hψ hG hm hψ' hfig he hκ
  obtain ⟨⟨col, χ⟩, hcol, hχ⟩ := exists_lift θ H₁.diagram.colouring
    (fun ρ => ⟨H₁.diagram.colouring.ribbon ρ, H₁.diagram.colouring.ribbon ρ, φ ρ⟩) fun _ => rfl
  subst hcol
  have hsnd : ∀ c top, IsoGraph.snd.obj (H₁.diagram.graph.baseColour
      (fun ρ => (⟨_, _, φ ρ⟩ : IsoGraph (𝟭 C))) c top) =
        H₁.diagram.graph.baseColour H₁.diagram.colouring.ribbon c top :=
    fun c top => (rightStrict θ).obj_baseColour H₁.diagram.graph _ c top
  let g' : ∀ c, H₁.diagram.graph.baseColour H₁.diagram.colouring.ribbon c false ⟶
      H₁.diagram.graph.baseColour H₁.diagram.colouring.ribbon c true := fun c =>
    eqToHom (hsnd c false).symm ≫ IsoGraph.snd.map (χ c) ≫ eqToHom (hsnd c true)
  have hg' : ∀ c, Arrow.mk (g' c) = Arrow.mk (IsoGraph.snd.map (χ c)) :=
    fun c => Assembly.arrow_mk_eqToHom _ _ _
  refine (map_recolour_eq hθ hd Z ⟨W, H₁, n⟩ φ (fun b hb => hfree b.1 b.2 hb) g'
    fun c f hf => ?_).symm.trans ?_
  · have h : IsoGraph.fst.map f = IsoGraph.fst.map (χ c) :=
      Arrow.mk_injective _ _ (hf.trans (hχ c).symm)
    rw [IsoGraph.fst.map_injective h]
    exact (hg' c).symm
  have hβ' := hβ.withMorphisms hψ g
  obtain ⟨H₂, hH₂, -⟩ := exists_showsIn (withMorphisms G g) hβ'.isOrientedCube hβ'.disjoint
    hβ'.part_eq fun r => RibbonDiagramB.coupon _ _ (𝟙 (G.diagram.colouring.ribbon r))
  refine (hmap ((figure_withMorphisms_eq (f' := fun _ => 𝟙 _) hψ hψ' hfig (g := g)
    (fun c c' hs hc => (hg' c).trans (snd_map_eq_of_coupon θ hψ hβ hm hψ' hfig hends hκ
      (χ := ⟨_, χ⟩) hφ hs ((hχ c).trans hc) (hg c')))
    fun c r hs hc => (hg' c).trans (snd_map_eq_of_cube hψ hG hβ hm hψ' hfig hκ
      (χ := ⟨_, χ⟩) hφ hs ((hχ c).trans hc))).trans
        (figure_eq_withCoupons hβ' hH₂).symm)).trans ?_
  refine map_eq_of_showsIn Z hθ hd hβ'.isOrientedCube hβ'.disjoint hβ'.part_eq
    (E' := fun r => RibbonDiagramB.id _) ?_ hH₂
    ⟨fun r => (hβ'.part_eq r).trans (congrArg _ threeFigure_id.symm), rfl⟩ n
  exact fun _ => rfl

end FurtherNotions.DualGraph

end
