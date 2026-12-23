/-
Colourings of the surfaces of cobordisms of linked balls.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.NestedBalls
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.FurtherNotions.LinkedBalls.Cylinders
import Mathlib.CategoryTheory.Types.Basic

/-!
# Colourings of surfaces

The pieces of a surface between two linked balls tell which components of the two links belong
together.  With two colours this is a functor on the category of linked balls: it sends a ball to
the sets of colourings of its link, and a cobordism to the extension of colourings over its
surface.

## Main definitions and results

* `FurtherNotions.LinkedBalls.Extends f a b`: two colourings of the links extend over the surface.
* `FurtherNotions.LinkedBalls.colours`: the functor.
* `FurtherNotions.LinkedBalls.extends_of_homMk_eq`: cobordisms of one class join the same components.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Set Function Metric Manifold FoamCat

noncomputable section

namespace FurtherNotions.LinkedBalls

variable {X Y Z : BallLink}

/-- The links have their points on the surface. -/
theorem links_subset_carrier (f : BallCobordism X Y) :
    Y.link.carrier ∪ f.embedding '' X.link.carrier ⊆ f.surface.carrier := by
  obtain ⟨T, _, _, _, _, _, _, ι, -, -, -, hc, hb, -⟩ := f.surface.exists_parametrization'
  rw [← f.boundary_eq', hb, hc]
  exact image_subset_range _ _

/-- The surface of a cobordism is compact. -/
theorem isCompact_carrier (f : BallCobordism X Y) : IsCompact f.surface.carrier := by
  obtain ⟨T, _, _, _, _, _, _, ι, hι, -, -, hc, -⟩ := f.surface.exists_parametrization'
  rw [hc]
  exact isCompact_range hι.continuous

/-- A collared surface meets the sphere of the collar in the curves only. -/
theorem exists_eq_of_isCollaredAlong {A bd : Set Y.space} {n : ℕ} {γ : Fin n → ℝ → Y.space} {s : ℝ}
    {S : OrientedSurface (𝓡∂ 4) Y.space} (h : IsCollaredAlong A bd γ s S) {x : Y.space}
    (hx : x ∈ bd) (hS : x ∈ S.carrier) : ∃ i t, γ i t = x := by
  obtain ⟨ε, c, h0, -, hinj, -, h1, -, -, h4, -⟩ := h
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := h1.ge hx
  obtain rfl : t = 0 := ht
  have hp : (p, (0 : ℝ)) ∈ univ ×ˢ Ico 0 ε := ⟨mem_univ _, le_rfl, h0⟩
  obtain ⟨q, ⟨hq, i, s, hs⟩, he⟩ := h4.le ⟨hS, mem_image_of_mem c hp⟩
  rw [hinj hq hp he] at hs
  exact ⟨i, s, hs.symm⟩

/-- Straightening keeps the outer surface out of the middle ball: it reaches that ball in the
middle link alone. -/
theorem mem_link_of_eq (g : BallCobordism Y Z) {V : Set Z.space}
    {χ : ℝ → Z.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.space}
    (hχ : IsIsotopyFixing (V ∪ g.embedding '' (𝓡∂ 4).boundary Y.space) χ) {x : Z.space}
    (hx : x ∈ g.surface.carrier) {y : Y.space} (hy : g.embedding y = χ 1 x) :
    ∃ i t, Y.link i t = y := by
  obtain ⟨P, Q, -, -, hPQ⟩ := FloerLinks.Ball.exists_nested_diffeomorph g
  have hn := FloerLinks.Ball.nested_norms hPQ
  by_cases hyb : y ∈ (𝓡∂ 4).boundary Y.space
  · have hb := mem_image_of_mem g.embedding hyb
    have hgx : g.embedding y = x := (χ 1).injective ((hχ.2.2 1 _ (Or.inr hb)).trans hy)
    obtain ⟨i, t, e⟩ := exists_eq_of_isCollaredAlong g.collar_inner' hb (hgx ▸ hx)
    exact ⟨i, t, g.injective_embedding' e⟩
  · -- no point can pass the middle sphere
    exfalso
    rw [← mem_compl_iff, ModelWithCorners.compl_boundary] at hyb
    let r : ℝ → ℝ := fun t => ‖UnitBall.val (P.symm (χ t x))‖
    have hr : Continuous r := (UnitBall.contMDiff_val.continuous.comp (P.symm.continuous.comp
      (hχ.1.continuous.comp (continuous_id.prodMk continuous_const)))).norm
    have h0 : 1 / 2 ≤ r 0 := by
      simpa [r, hχ.2.1 x] using (hn x).1.1 (g.surface_subset' hx)
    have h1 : r 1 ≤ 1 / 2 := le_of_not_ge fun hge => (hn (χ 1 x)).1.2 hge ⟨y, hyb, hy⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hr.continuousOn ⟨h1, h0⟩
    have hm := (hn (χ t x)).2.1.2 ht
    have hx' : χ t x = x := (χ t).injective (hχ.2.2 t _ (Or.inr hm))
    rw [hx'] at hm
    obtain ⟨b, hb, e⟩ := hm
    have hyb' : b = y := g.injective_embedding' (e.trans
      ((hχ.2.2 1 x (Or.inr ⟨b, hb, e⟩)).symm.trans hy.symm))
    exact ((𝓡∂ 4).compl_interior (M := Y.space)).ge (hyb' ▸ hb) hyb

/-- The colours `a` and `b` of the components of the two links extend to a colouring of the surface
of the cobordism `f` in which every connected piece has one colour. -/
def Extends (f : BallCobordism X Y) (a : Fin X.numComponents → Bool)
    (b : Fin Y.numComponents → Bool) : Prop :=
  ∃ κ : Y.space → Bool, ContinuousOn κ f.surface.carrier ∧
    (∀ i t, κ (f.embedding (X.link i t)) = a i) ∧ ∀ i t, κ (Y.link i t) = b i

/-- A homeomorphism of the outer ball that carries one cobordism to another carries colourings. -/
theorem Extends.map {f g : BallCobordism X Y} (T : Y.space ≃ₜ Y.space)
    (he : ∀ x ∈ (𝓡∂ 4).boundary X.space, T (f.embedding x) = g.embedding x)
    (hl : ∀ i t, T (Y.link i t) = Y.link i t)
    (hc : T '' f.surface.carrier = g.surface.carrier) {a : Fin X.numComponents → Bool}
    {b : Fin Y.numComponents → Bool} (h : Extends f a b) : Extends g a b := by
  obtain ⟨κ, h1, h2, h3⟩ := h
  refine ⟨κ ∘ T.symm, h1.comp T.symm.continuous.continuousOn fun y hy => ?_, fun i t => ?_,
    fun i t => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hc.ge hy
    rwa [T.symm_apply_apply]
  · rw [comp_apply, ← he _ (X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)),
      T.symm_apply_apply, h2]
  · rw [comp_apply, ← hl i t, T.symm_apply_apply, h3]

/-- Then both have the same colourings. -/
theorem extends_iff {f g : BallCobordism X Y} (T : Y.space ≃ₜ Y.space)
    (he : ∀ x ∈ (𝓡∂ 4).boundary X.space, T (f.embedding x) = g.embedding x)
    (hl : ∀ i t, T (Y.link i t) = Y.link i t)
    (hc : T '' f.surface.carrier = g.surface.carrier) {a : Fin X.numComponents → Bool}
    {b : Fin Y.numComponents → Bool} : Extends f a b ↔ Extends g a b :=
  ⟨Extends.map T he hl hc, Extends.map T.symm (fun x hx => by rw [← he x hx, T.symm_apply_apply])
    (fun i t => T.symm_apply_eq.2 (hl i t).symm) (by rw [← hc, ← T.preimage_symm]; simp)⟩

/-- A set covered by two disjoint closed sets is coloured by them. -/
theorem exists_colouring {S : Set Y.space} {C : Bool → Set Y.space} (hC : ∀ k, IsClosed (C k))
    (hS : S ⊆ C true ∪ C false) (hd : Disjoint (C true) (C false)) :
    ∃ κ : Y.space → Bool, ContinuousOn κ S ∧ ∀ k, ∀ z ∈ C k, κ z = k := by
  classical
  have h : ∀ z ∈ C false, decide (z ∈ C true) = false := fun z hz =>
    decide_eq_false fun h => disjoint_left.1 hd h hz
  exact ⟨fun z => decide (z ∈ C true), (ContinuousOn.union_of_isClosed
    (continuousOn_const.congr fun z hz => decide_eq_true hz) (continuousOn_const.congr h)
    (hC _) (hC _)).mono hS, Bool.forall_bool.2 ⟨h, fun z hz => decide_eq_true hz⟩⟩

/-- Over a cylinder a colouring extends to itself only. -/
theorem IsCylinder.extends_iff {c : BallCobordism X X} (h : IsCylinder c)
    {a b : Fin X.numComponents → Bool} : Extends c a b ↔ a = b := by
  obtain ⟨Θ, hs, hinj, -, hD, hb, h0, hS, -⟩ := h
  set D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := univ ×ˢ Icc 0 1
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hl : ∀ i t, ∃ p, Θ (p, 1) = X.link i t := fun i t =>
    hb.2.2.1.ge (X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))
  constructor
  · rintro ⟨κ, h1, h2, h3⟩
    funext i
    obtain ⟨p, hp⟩ := hl i 0
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, Θ (p, t) ∈ c.surface.carrier := fun t ht =>
      (hS p t ht).2 (hp ▸ mem_iUnion.2 ⟨i, 0, rfl⟩)
    have hc : ContinuousOn (fun t => κ (Θ (p, t))) (Icc 0 1) :=
      h1.comp (hs.continuousOn.comp (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩) hmem
    have e := isPreconnected_Icc.constant hc hzero hone
    rw [h0, hp, h2, h3] at e
    exact e
  · rintro rfl
    -- the part of the surface over the components of one colour
    let C : Bool → Set X.space := fun k =>
      Θ '' (((fun p => Θ (p, 1)) ⁻¹' ⋃ i ∈ {i | a i = k}, range (X.link i)) ×ˢ Icc 0 1)
    have hCc : ∀ k, IsClosed (C k) := fun k => by
      refine (IsCompact.image_of_continuousOn (IsClosed.isCompact ?_ |>.prod isCompact_Icc)
        (hs.continuousOn.mono (prod_mono_left (subset_univ _)))).isClosed
      exact ((Set.toFinite _).isClosed_biUnion fun i _ =>
        (X.link.isCompact_range_component i).isClosed).preimage hb.1.continuous
    have hmem : ∀ {p t}, t ∈ Icc (0 : ℝ) 1 → ∀ {i s}, Θ (p, 1) = X.link i s → ∀ k,
        Θ (p, t) ∈ C k ↔ a i = k := fun {p t} ht {i s} hi k => by
      constructor
      · rintro ⟨⟨p', t'⟩, ⟨h1, h2⟩, e⟩
        obtain rfl : p' = p := congrArg Prod.fst (hinj ⟨mem_univ _, h2⟩ ⟨mem_univ _, ht⟩ e)
        obtain ⟨j, hj, s', hs'⟩ := mem_iUnion₂.1 h1
        rw [← (X.link.injective (hs'.trans hi)).1]
        exact hj
      · exact fun h => ⟨(p, t), ⟨mem_iUnion₂.2 ⟨i, h, s, hi.symm⟩, ht⟩, rfl⟩
    obtain ⟨κ, hκ, hκC⟩ := exists_colouring (S := c.surface.carrier) hCc (fun z hz => by
      obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hD.ge (c.surface_subset' hz)
      obtain ⟨i, s, hi⟩ := mem_iUnion.1 ((hS p t ht).1 hz)
      cases h : a i
      · exact Or.inr ((hmem ht hi.symm _).2 h)
      · exact Or.inl ((hmem ht hi.symm _).2 h)) (disjoint_left.2 fun z hz hz' => by
      obtain ⟨⟨p, t⟩, ⟨h1, ht⟩, rfl⟩ := hz
      obtain ⟨i, hi', s, hi⟩ := mem_iUnion₂.1 h1
      exact Bool.false_ne_true (((hmem ht hi.symm _).1 hz').symm.trans hi'))
    refine ⟨κ, hκ, fun i t => ?_, fun i t => ?_⟩ <;> obtain ⟨p, hp⟩ := hl i t
    · rw [← hp, ← h0]
      exact hκC _ _ ((hmem hzero hp _).2 rfl)
    · rw [← hp]
      exact hκC _ _ ((hmem hone hp _).2 rfl)

/-- The colourings over a composite are those over the two pieces that agree in the middle. -/
theorem extends_iff_of_isComposite {f : BallCobordism X Y} {g : BallCobordism Y Z}
    {h : BallCobordism X Z} (hc : h.IsComposite f g) {a : Fin X.numComponents → Bool}
    {c : Fin Z.numComponents → Bool} : Extends h a c ↔ ∃ b, Extends f a b ∧ Extends g b c := by
  obtain ⟨U, V, φ, χ, -, hfU, hφ, -, hbV, hχ, he, hS, -⟩ := hc
  have hgl : ∀ i t, Y.link i t ∈ (𝓡∂ 4).boundary Y.space := fun i t =>
    Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hφl : ∀ i t, φ 1 (Y.link i t) = Y.link i t := fun i t => hφ.2.2 1 _ (Or.inr (hgl i t))
  have hφf : ∀ x, φ 1 (f.embedding x) = f.embedding x := fun x =>
    hφ.2.2 1 _ (Or.inl (hfU (mem_range_self x)))
  have hχl : ∀ i t, χ 1 (Z.link i t) = Z.link i t := fun i t =>
    hχ.2.2 1 _ (Or.inl (hbV (Z.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))))
  have hχg : ∀ i t, χ 1 (g.embedding (Y.link i t)) = g.embedding (Y.link i t) := fun i t =>
    hχ.2.2 1 _ (Or.inr (mem_image_of_mem _ (hgl i t)))
  have hm : Continuous fun y => g.embedding (φ 1 y) :=
    g.contMDiff_embedding'.continuous.comp (φ 1).continuous
  constructor
  · rintro ⟨κ, h1, h2, h3⟩
    have hfS : MapsTo (fun y => g.embedding (φ 1 y)) f.surface.carrier h.surface.carrier :=
      fun y hy => hS ▸ Or.inr (mem_image_of_mem _ hy)
    have hlf : ∀ i t, Y.link i t ∈ f.surface.carrier := fun i t =>
      links_subset_carrier f (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
    have hb : ∀ i t, κ (g.embedding (Y.link i t)) = κ (g.embedding (Y.link i 0)) := fun i t =>
      isPreconnected_univ.constant (f := fun t => κ (g.embedding (Y.link i t)))
        (h1.comp (g.contMDiff_embedding'.continuous.comp
          (Y.link.contMDiff i).continuous).continuousOn fun s _ => mem_of_eq_of_mem
            (congrArg g.embedding (hφl i s).symm) (hfS (hlf i s))) (mem_univ t) (mem_univ 0)
    refine ⟨fun i => κ (g.embedding (Y.link i 0)), ⟨fun y => κ (g.embedding (φ 1 y)),
      h1.comp hm.continuousOn hfS, fun i t => ?_, fun i t => ?_⟩, fun z => κ (χ 1 z),
      h1.comp (χ 1).continuous.continuousOn fun z hz => hS ▸ Or.inl (mem_image_of_mem _ hz),
      fun i t => ?_, fun i t => ?_⟩
    · exact (congrArg κ ((congrArg g.embedding (hφf _)).trans (he _).symm)).trans (h2 i t)
    · exact (congrArg κ (congrArg g.embedding (hφl i t))).trans (hb i t)
    · exact (congrArg κ (hχg i t)).trans (hb i t)
    · exact (congrArg κ (hχl i t)).trans (h3 i t)
  · rintro ⟨b, ⟨κ, h1, h2, h3⟩, κ', h1', h2', h3'⟩
    let C : Bool → Set Z.space := fun k =>
      (fun y => g.embedding (φ 1 y)) '' (f.surface.carrier ∩ κ ⁻¹' {k}) ∪
        χ 1 '' (g.surface.carrier ∩ κ' ⁻¹' {k})
    have hK : ∀ k, IsCompact (f.surface.carrier ∩ κ ⁻¹' {k}) := fun k =>
      (isCompact_carrier f).of_isClosed_subset (h1.preimage_isClosed_of_isClosed
        (isCompact_carrier f).isClosed (isClosed_discrete _)) inter_subset_left
    have hK' : ∀ k, IsCompact (g.surface.carrier ∩ κ' ⁻¹' {k}) := fun k =>
      (isCompact_carrier g).of_isClosed_subset (h1'.preimage_isClosed_of_isClosed
        (isCompact_carrier g).isClosed (isClosed_discrete _)) inter_subset_left
    have hC : ∀ k, IsClosed (C k) := fun k =>
      (((hK k).image hm).union ((hK' k).image (χ 1).continuous)).isClosed
    -- the pieces meet in the middle link, where the colours agree
    have hmid : ∀ y ∈ f.surface.carrier, ∀ x ∈ g.surface.carrier, g.embedding (φ 1 y) = χ 1 x →
        κ y = κ' x := fun y _ x hx e => by
      obtain ⟨i, t, hi⟩ := mem_link_of_eq g hχ hx e
      have hy : y = Y.link i t := (φ 1).injective (hi.symm.trans (hφl i t).symm)
      have hx : x = g.embedding (Y.link i t) := (χ 1).injective
        (e.symm.trans ((congrArg g.embedding hi.symm).trans (hχg i t).symm))
      rw [hy, hx, h3, h2']
    have hcov : h.surface.carrier ⊆ C true ∪ C false := fun z hz => by
      rcases hS.le hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · cases e : κ' x
        · exact Or.inr (Or.inr ⟨x, ⟨hx, e⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨x, ⟨hx, e⟩, rfl⟩)
      · cases e : κ y
        · exact Or.inr (Or.inl ⟨y, ⟨hy, e⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨y, ⟨hy, e⟩, rfl⟩)
    have hd : Disjoint (C true) (C false) := disjoint_left.2 fun z hz hz' => by
      have key : ∀ {k k' : Bool}, k = true → k' = false → k ≠ k' := fun e e' => by
        rw [e, e']
        exact Bool.noConfusion
      rcases hz with ⟨y, ⟨hy, hk⟩, rfl⟩ | ⟨x, ⟨hx, hk⟩, rfl⟩ <;>
        rcases hz' with ⟨y', ⟨hy', hk'⟩, e⟩ | ⟨x', ⟨hx', hk'⟩, e⟩
      · exact key hk hk' (congrArg κ ((φ 1).injective (g.injective_embedding' e)).symm)
      · exact key hk hk' (hmid y hy x' hx' e.symm)
      · exact key hk hk' (hmid y' hy' x hx e).symm
      · exact key hk hk' (congrArg κ' ((χ 1).injective e).symm)
    obtain ⟨κh, hκ, hκC⟩ := exists_colouring hC hcov hd
    refine ⟨κh, hκ, fun i t => ?_, fun i t => ?_⟩
    · refine hκC _ _ (Or.inl ⟨f.embedding (X.link i t), ⟨links_subset_carrier f (Or.inr
        (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))), h2 i t⟩, ?_⟩)
      exact (congrArg g.embedding (hφf _)).trans (he _).symm
    · exact hκC _ _ (Or.inr ⟨Z.link i t, ⟨links_subset_carrier g (Or.inl
        (mem_iUnion.2 ⟨i, t, rfl⟩)), h3' i t⟩, hχl i t⟩)

/-- Equivalent cobordisms have the same colourings. -/
theorem extends_iff_of_equivalent {f g : BallCobordism X Y} {rel : Bool} (h : f.Equivalent g rel)
    {a : Fin X.numComponents → Bool} {b : Fin Y.numComponents → Bool} :
    Extends f a b ↔ Extends g a b :=
  let ⟨ψ, hψ, _, he, hc, _⟩ := h
  extends_iff (ψ 1).toHomeomorph he
    (fun i t => hψ.2.2 1 _ (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))) hc

/-- The functor of colourings: a linked ball has the sets of colourings of its link, and a cobordism
takes such a set to the colourings of the outer link to which its members extend. -/
def colours : BallCat ⥤ Type :=
  CategoryTheory.Quotient.lift (BallRel (ball := id) fun f => f) (Paths.lift
    { obj := fun X : BallLink => Set (Fin X.numComponents → Bool)
      map := fun f => ↾fun A => {b | ∃ a ∈ A, Extends f a b} }) fun X Y p q r => by
    cases r
    case isotopic h =>
      ext A
      exact Set.ext fun b => exists_congr fun a => and_congr_right fun _ =>
        extends_iff_of_equivalent h
    case composite h =>
      ext A
      refine Set.ext fun c => ⟨?_, ?_⟩
      · rintro ⟨b, ⟨a, ha, hab⟩, hbc⟩
        exact ⟨a, ha, (extends_iff_of_isComposite h).2 ⟨b, hab, hbc⟩⟩
      · rintro ⟨a, ha, hac⟩
        obtain ⟨b, hab, hbc⟩ := (extends_iff_of_isComposite h).1 hac
        exact ⟨b, ⟨a, ha, hab⟩, hbc⟩
    case cylinder h =>
      ext A
      refine Set.ext fun b => ⟨?_, fun hb => ⟨b, hb, h.extends_iff.2 rfl⟩⟩
      rintro ⟨a, ha, hab⟩
      exact h.extends_iff.1 hab ▸ ha

/-- **Cobordisms of one class join the same components.** -/
theorem extends_of_homMk_eq {f g : BallCobordism X Y} (h : BallCat.homMk f = BallCat.homMk g)
    {a : Fin X.numComponents → Bool} {b : Fin Y.numComponents → Bool} (hf : Extends f a b) :
    Extends g a b := by
  have e := ConcreteCategory.congr_hom (congrArg colours.map h)
    ({a} : Set (Fin X.numComponents → Bool))
  obtain ⟨a', ha', hg⟩ := (Set.ext_iff.1 e b).1 ⟨a, rfl, hf⟩
  exact (show a' = a from ha') ▸ hg

end FurtherNotions.LinkedBalls

end
