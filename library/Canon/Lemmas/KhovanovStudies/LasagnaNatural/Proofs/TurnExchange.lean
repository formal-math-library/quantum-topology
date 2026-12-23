/-
Movie maps of half turns of unions exchange the factors of split products.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.Product.Turn
import Canon.Lemmas.FloerLinks.MovieDegree.Movie
import Canon.Lemmas.KhovanovStudies.LasagnaNatural.Proofs.Slide

/-!
# Half turns and split products

The track of a half turn of two links on the two sides of a plane is a redrawing with the diagrams
in the other order followed by a turn of both diagrams, so its movie map exchanges the factors with
the Koszul sign.  As the tracks of turns have left inverses, a cobordism left of a plane beside a
still link acts on the left factor if the turned one acts on the right.

## Main results

* `KhovanovStudies.LasagnaNatural.movieMap_splitMul_turn`: **half turns exchange the factors.**
* `KhovanovStudies.LasagnaNatural.movieMap_splitMul_still_right`: **moving left of a still link.**
-/

open Set GlFoam FoamCat Knot FloerLinks Lasagna.GlTwo
open FurtherProofs.LasagnaAlgebra (translatedLink turnedDrawn turnIsotopy turnTrack spaceOf
  turnedSpace exists_swap turnLink_append exists_tail_lt exists_tail_gt isTurnTrack_of_turnIsotopy
  isotopicB_of_isTurnTrack carrier_turnLink contDiff_turnLink turnLink_zero verticalTurn_eq_turn
  isImage_turnLink isImage_join_swap)
open FurtherProofs.SplitProduct (IsBeside IsStillUnion Commutes linkOf splitMul exists_isBeside
  movieMap_splitMul_redraw_swap movieMap_splitMul_traced)
open scoped Manifold ContDiff Real

noncomputable section

namespace KhovanovStudies.LasagnaNatural

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] (hone : Ball.HasOneMovieMap N k)

include hone in
/-- The map of the track of a half turn is injective. -/
theorem injective_of_isTurnTrack {A B : DrawnLink} {P : LinkCobordism A.link B.link}
    {θ : ℝ → ℝ} (hP : IsTurnTrack (L := spaceOf A) (M := spaceOf B) π θ P)
    {p : KhR N k A.diagram →ₗ[k] KhR N k B.diagram} (hp : IsMovieMap N k A B P p) :
    Function.Injective p := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, hcar⟩ := hP
  let f : A.link.Isotopy (turnLink π A.link) :=
    { toFun := fun t => turnLink (θ t) A.link
      contMDiff' := fun i => Link.contMDiff_prod_iff_contDiff.2 (contDiff_turnLink hθ A.link i)
      start' := ⟨ε, hε, fun t ht => by simp only [h0 t ht, turnLink_zero]⟩
      finish' := ⟨ε, hε, fun t ht => by
        simp only [h1 t ht, h1 1 (lt_of_lt_of_eq (sub_lt_self 1 hε) rfl)]⟩
      isReparametrization' := by
        simp only [h1 1 (sub_lt_self 1 hε)]; exact Link.IsReparametrization.refl _ }
  have hf : P.IsTrackOf f := ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => by
    rw [hcar, ← carrier_turnLink]⟩
  obtain ⟨q, hq⟩ := (hone B A P.reverse).exists
  have e : q.comp p = LinearMap.id := (hone A A _).unique
    (.comp hp hq (Ball.isotopicB_stack_reverse hf)) (isMovieMap_cylinder k A)
  exact Function.LeftInverse.injective (g := q) fun x => DFunLike.congr_fun e x

variable {X Y : DrawnLink}

include hone in
/-- **A half turn of a union exchanges the factors**, with the Koszul sign. -/
theorem movieMap_splitMul_turn {v w : ℝ × ℝ} {hd : ∀ i j s t, X.link i s ≠ Y.link j t}
    {hd' : ∀ i j s t, turnLink π Y.link i s ≠ turnLink π X.link j t}
    {a : SameLink.Drawing (X.link.append Y.link hd)}
    {b : SameLink.Drawing ((turnLink π Y.link).append (turnLink π X.link) hd')}
    (ha : IsBeside X Y a.toDrawnLink)
    (hb : IsBeside (turnedDrawn (translatedLink Y v)) (turnedDrawn (translatedLink X w))
      b.toDrawnLink)
    (hsep : IsSeparated (spaceOf X) (spaceOf Y)) {θ θX θY : ℝ → ℝ}
    {P : LinkCobordism a.toDrawnLink.link b.toDrawnLink.link}
    {RX : LinkCobordism X.link (turnedDrawn (translatedLink X w)).link}
    {RY : LinkCobordism Y.link (turnedDrawn (translatedLink Y v)).link}
    (hP : IsTurnTrack (L := spaceOf a.toDrawnLink) (M := spaceOf b.toDrawnLink) π θ P)
    (hX : IsTurnTrack (L := spaceOf X) (M := spaceOf (turnedDrawn (translatedLink X w))) π θX RX)
    (hY : IsTurnTrack (L := spaceOf Y) (M := spaceOf (turnedDrawn (translatedLink Y v))) π θY RY)
    {f g h} (hf : IsMovieMap N k X (turnedDrawn (translatedLink X w)) RX f)
    (hg : IsMovieMap N k Y (turnedDrawn (translatedLink Y v)) RY g)
    (hh : IsMovieMap N k a.toDrawnLink b.toDrawnLink P h)
    {p q : ℤ × ℤ} {x : KhR N k X.diagram} {y : KhR N k Y.diagram}
    (hx : x ∈ KhR.part N k X.diagram p) (hy : y ∈ KhR.part N k Y.diagram q) :
    h (splitMul N k ha.sideBySide x y) =
      (((p.1 * q.1).negOnePow : ℤˣ) : ℤ) • splitMul N k hb.sideBySide (g y) (f x) := by
  obtain ⟨c, hl, hr⟩ := id hsep
  have hdYX : ∀ i j s t, Y.link i s ≠ X.link j t := fun i j s t e => hd j i t s e.symm
  obtain ⟨m, hm⟩ := exists_isBeside (X := translatedLink Y v) (Y := translatedLink X w)
    ⟨c, .inr ⟨hl, hr⟩⟩ hdYX hb.sideBySide.1 hb.sideBySide.2.1
  obtain ⟨W, hWc, hW⟩ := exists_swap (spaceOf X) (spaceOf Y) hd hdYX
  let W' : LinkCobordism a.toDrawnLink.link m.toDrawnLink.link := W
  let T₀ := (turnIsotopy m.toDrawnLink.link).track (K' := b.toDrawnLink.link) (Equiv.refl _)
    fun i s => congrArg (fun (L : Link (𝓡 3) R3 (Y.numComponents + X.numComponents)) => L i s)
      (turnLink_append π (spaceOf Y) (spaceOf X) hdYX hd')
  have hT₀ : IsTurnTrack (L := spaceOf m.toDrawnLink) (M := spaceOf b.toDrawnLink) π
      (fun t => π * ramp t) T₀ :=
    isTurnTrack_of_turnIsotopy (L := spaceOf m.toDrawnLink) fun _ _ => Iff.rfl
  obtain ⟨w₀, hw₀⟩ := (hone a.toDrawnLink m.toDrawnLink W').exists
  obtain ⟨t₀, ht₀⟩ := (hone m.toDrawnLink b.toDrawnLink T₀).exists
  obtain ⟨f₀, hf₀⟩ := (hone X (translatedLink X w) (LinkCobordism.cylinder X.link)).exists
  obtain ⟨g₀, hg₀⟩ := (hone Y (translatedLink Y v) (LinkCobordism.cylinder Y.link)).exists
  obtain ⟨f₁, hf₁⟩ :=
    (hone (translatedLink X w) _ (turnTrack (translatedLink X w))).exists
  obtain ⟨g₁, hg₁⟩ :=
    (hone (translatedLink Y v) _ (turnTrack (translatedLink Y v))).exists
  obtain rfl : f = f₁.comp f₀ := (hone _ _ RX).unique hf (.comp hf₀ hf₁
    (isotopicB_of_isTurnTrack hX ((isProductOver_cylinder (spaceOf X)).isTurnTrack_stack
      (isTurnTrack_of_turnIsotopy (L := spaceOf (translatedLink X w)) fun _ _ => Iff.rfl))))
  obtain rfl : g = g₁.comp g₀ := (hone _ _ RY).unique hg (.comp hg₀ hg₁
    (isotopicB_of_isTurnTrack hY ((isProductOver_cylinder (spaceOf Y)).isTurnTrack_stack
      (isTurnTrack_of_turnIsotopy (L := spaceOf (translatedLink Y v)) fun _ _ => Iff.rfl))))
  obtain rfl : h = t₀.comp w₀ := (hone _ _ P).unique hh (.comp hw₀ ht₀
    (isotopicB_of_isTurnTrack hP (IsProductOver.isTurnTrack_stack
      (X := spaceOf a.toDrawnLink) (Y := spaceOf m.toDrawnLink) (C := W') hWc hT₀)))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    movieMap_splitMul_redraw_swap hone ha hm (LinkCobordism.SameFrames.refl _)
      (LinkCobordism.SameFrames.refl _) hW hf₀ hg₀ hw₀ hx hy, map_zsmul]
  congr 1
  refine movieMap_splitMul_traced hone hm hb
    (Φ := fun t => turnLink (π * ramp t) Y.link) (Ψ := fun t => turnLink (π * ramp t) X.link)
    ⟨fun i => contDiff_turnLink (contDiff_const.mul contDiff_ramp) _ i, fun _ _ _ => Iff.rfl⟩
    ⟨fun i => contDiff_turnLink (contDiff_const.mul contDiff_ramp) _ i, fun _ _ _ => Iff.rfl⟩
    ?_ ?_ (fun t _ => (draws_turn Y.draws _).2.1) (fun t _ => (draws_turn X.draws _).2.1)
    (fun t _ => ?_) ?_ hg₁ hf₁ ht₀ _ _
  · show Draws (translatedLink Y v).diagram (turnLink (π * ramp 0) Y.link) _
    rw [ramp_zero, mul_zero, turnLink_zero]
    exact (translatedLink Y v).draws
  · show Draws (translatedLink X w).diagram (turnLink (π * ramp 0) X.link) _
    rw [ramp_zero, mul_zero, turnLink_zero]
    exact (translatedLink X w).draws
  · show Disjoint (planeProj '' (turnLink (π * ramp t) Y.link).carrier)
      (planeProj '' (turnLink (π * ramp t) X.link).carrier)
    rw [carrier_turnLink, carrier_turnLink, disjoint_left]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨z, hz, rfl⟩, e⟩
    simp only [← verticalTurn_eq_turn, planeProj_verticalTurn] at e
    exact absurd (congrArg Prod.fst ((planeTurn _).injective e))
      (ne_of_lt ((hl z hz).trans (hr u hu)))
  · ext ⟨z, t⟩
    show z ∈ (turnLink (π * ramp t) (Y.link.append X.link hdYX)).carrier ↔
      z ∈ (turnLink (π * ramp t) Y.link).carrier ∨ z ∈ (turnLink (π * ramp t) X.link).carrier
    rw [carrier_turnLink, Link.carrier_append, image_union, carrier_turnLink, carrier_turnLink]
    exact Iff.rfl

/-- The square of a half turn without the cylinders at its ends. -/
theorem isotopicB_square {A B A' B' : SpaceLink} {R : LinkCobordism A.2 A'.2}
    {S' : LinkCobordism A'.2 B'.2} {S : LinkCobordism A.2 B.2} {R' : LinkCobordism B.2 B'.2}
    (h : (R.stack (S'.stack (LinkCobordism.cylinder B'.2))).IsotopicB
      ((LinkCobordism.cylinder A.2).stack (S.stack R'))) :
    (R.stack S').IsotopicB (S.stack R') :=
  (LinkCobordism.IsotopicB.stack_right _ (LinkCobordism.isotopic_stack_cylinder _)).comp
    (h.comp (LinkCobordism.isotopic_cylinder_stack _).symm)

variable {X' : DrawnLink}

set_option maxHeartbeats 800000 in
include hone in
/-- **A cobordism left of a plane acts on the left factor beside a still link**, when cobordisms
act on the right one beside far still links. -/
theorem movieMap_splitMul_still_right
    (hcomm : ∀ {A B : DrawnLink} (R : LinkCobordism A.link B.link), Commutes N k A B R) {c : ℝ}
    (hY : ∀ z ∈ Y.link.carrier, c < z 0) {S : LinkCobordism X.link X'.link}
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) {hd : ∀ i j s t, X.link i s ≠ Y.link j t}
    {hd' : ∀ i j s t, X'.link i s ≠ Y.link j t} {a : SameLink.Drawing (X.link.append Y.link hd)}
    {a' : SameLink.Drawing (X'.link.append Y.link hd')} (ha : IsBeside X Y a.toDrawnLink)
    (ha' : IsBeside X' Y a'.toDrawnLink)
    {T : LinkCobordism a.toDrawnLink.link a'.toDrawnLink.link}
    (hT : IsUnionOf (L := linkOf X) (L' := linkOf X') (K := linkOf Y) (K' := linkOf Y)
      (U := linkOf a.toDrawnLink) (U' := linkOf a'.toDrawnLink) T S
      (LinkCobordism.cylinder Y.link))
    {f : KhR N k X.diagram →ₗ[k] KhR N k X'.diagram}
    {g : KhR N k a.toDrawnLink.diagram →ₗ[k] KhR N k a'.toDrawnLink.diagram} (hf : IsMovieMap N k X X' S f)
    (hg : IsMovieMap N k a.toDrawnLink a'.toDrawnLink T g) (x : KhR N k X.diagram)
    (y : KhR N k Y.diagram) :
    g (splitMul N k ha.sideBySide x y) = splitMul N k ha'.sideBySide (f x) y := by
  obtain ⟨hX, hX'⟩ := ends_subset (L := linkOf X) (L' := linkOf X') (P := fun z => z 0 < c) hS
  have hturn : ∀ z : R3, turn π z 0 = -z 0 := fun z => by simp [turn]
  have hl : ∀ z ∈ (turnLink π Y.link).carrier, z 0 < -c := fun z hz => by
    rw [carrier_turnLink] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rw [hturn]
    exact neg_lt_neg (hY u hu)
  have hr : ∀ {A : DrawnLink}, (∀ z ∈ A.link.carrier, z 0 < c) →
      ∀ z ∈ (turnLink π A.link).carrier, -c < z 0 := fun {A} hA z hz => by
    rw [carrier_turnLink] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rw [hturn]
    exact neg_lt_neg (hA u hu)
  have hXY : IsSeparated (spaceOf X) (spaceOf Y) := ⟨c, hX, hY⟩
  have hXY' : IsSeparated (spaceOf X') (spaceOf Y) := ⟨c, hX', hY⟩
  have hYX : IsSeparated (turnedSpace Y) (turnedSpace X) := ⟨-c, hl, hr hX⟩
  have hYX' : IsSeparated (turnedSpace Y) (turnedSpace X') := ⟨-c, hl, hr hX'⟩
  obtain ⟨v, hv⟩ := exists_tail_lt Y
  obtain ⟨w, hw⟩ := exists_tail_gt X
  obtain ⟨w', hw'⟩ := exists_tail_gt X'
  set tY := turnedDrawn (translatedLink Y v)
  set tX := turnedDrawn (translatedLink X w)
  set tX' := turnedDrawn (translatedLink X' w')
  obtain ⟨b, hb⟩ := exists_isBeside (X := tY) (Y := tX) ⟨-c, .inl ⟨hl, hr hX⟩⟩ hYX.disjoint hv hw
  obtain ⟨b', hb'⟩ := exists_isBeside (X := tY) (Y := tX') ⟨-c, .inl ⟨hl, hr hX'⟩⟩ hYX'.disjoint
    hv hw'
  obtain ⟨S₁, R, R', cS, hR, hR', hSq⟩ := exists_halfTurned (L := linkOf X) (M := linkOf X')
    (L' := linkOf tX) (M' := linkOf tX') S (isImage_turnLink X.link) (isImage_turnLink X'.link)
  obtain ⟨T₁, P, P', cT, hP, hP', hTq⟩ := exists_halfTurned (L := linkOf a.toDrawnLink)
    (M := linkOf a'.toDrawnLink) (L' := linkOf b.toDrawnLink) (M' := linkOf b'.toDrawnLink) T
    (isImage_join_swap hXY hYX (isImage_turnLink X.link) (isImage_turnLink Y.link))
    (isImage_join_swap hXY' hYX' (isImage_turnLink X'.link) (isImage_turnLink Y.link))
  have hU₁ := (cT.isUnionOf cS (isCarried_cylinder (L := linkOf Y) (L' := linkOf tY)
    (isImage_turnLink Y.link)) hT
    (disjoint_left.2 fun p hp hp' => lt_asymm (hS p hp) (hY p.1 hp'))).symm
  have hS₁ : ∀ p ∈ S₁.carrier, -c < p.1 0 := fun p hp => by
    obtain ⟨u, hu, rfl⟩ := (Set.ext_iff.1 cS.carrier p).1 hp
    show -c < halfTurn.toFun 1 u.1 0
    rw [halfTurn_apply, mul_one, hturn]
    exact neg_lt_neg (hS u hu)
  obtain ⟨RY, -, hRY⟩ := exists_halfTurn_track (X := linkOf Y) (Y := linkOf tY)
    (isImage_turnLink Y.link)
  obtain ⟨f₁, hf₁⟩ := (hone tX tX' S₁).exists
  obtain ⟨rX, hrX⟩ := (hone X tX R).exists
  obtain ⟨rX', hrX'⟩ := (hone X' tX' R').exists
  obtain ⟨rY, hrY⟩ := (hone Y tY RY).exists
  obtain ⟨g₁, hg₁⟩ := (hone b.toDrawnLink b'.toDrawnLink T₁).exists
  obtain ⟨rZ, hrZ⟩ := (hone a.toDrawnLink b.toDrawnLink P).exists
  obtain ⟨rZ', hrZ'⟩ := (hone a'.toDrawnLink b'.toDrawnLink P').exists
  have eS : rX'.comp f = f₁.comp rX := (hone X tX' (R.stack S₁)).unique
    (.comp hf hrX' (isotopicB_square (A := linkOf X) (B := linkOf X') (A' := linkOf tX)
      (B' := linkOf tX') hSq))
    (.comp hrX hf₁ (LinkCobordism.SameFrames.refl _).isotopicB)
  have eT : rZ'.comp g = g₁.comp rZ := (hone a.toDrawnLink b'.toDrawnLink (P.stack T₁)).unique
    (.comp hg hrZ' (isotopicB_square (A := linkOf a.toDrawnLink) (B := linkOf a'.toDrawnLink)
      (A' := linkOf b.toDrawnLink) (B' := linkOf b'.toDrawnLink) hTq))
    (.comp hrZ hg₁ (LinkCobordism.SameFrames.refl _).isotopicB)
  induction x using KhR.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' e e' => simp only [map_add, LinearMap.add_apply, e, e']
  | of i j u =>
    induction y using KhR.induction_on with
    | zero => simp only [map_zero]
    | add y y' e e' => simp only [map_add, e, e']
    | of i' j' u' =>
      set x := KhR.of N k X.diagram i j u
      set y := KhR.of N k Y.diagram i' j' u'
      have hx : x ∈ KhR.part N k X.diagram (i, j) := ⟨u, rfl⟩
      have hy : y ∈ KhR.part N k Y.diagram (i', j') := ⟨u', rfl⟩
      have hfx := Ball.hasMovieDegree N k X X' S f hf (i, j) x hx
      refine injective_of_isTurnTrack hone hP' hrZ' ?_
      rw [← LinearMap.comp_apply rZ', eT, LinearMap.comp_apply,
        movieMap_splitMul_turn hone ha hb hXY hP hR hRY hrX hrY hrZ hx hy,
        movieMap_splitMul_turn hone ha' hb' hXY' hP' hR' hRY hrX' hrY hrZ' hfx hy, map_zsmul,
        movieMap_splitMul_still hone (X := tY) (A := tX) (A' := tX') hl hS₁ (hcomm S₁) hb hb'
          hU₁ hf₁ hg₁, ← LinearMap.comp_apply rX', eS, LinearMap.comp_apply, Prod.fst_add,
        add_zero]

end KhovanovStudies.LasagnaNatural

end
