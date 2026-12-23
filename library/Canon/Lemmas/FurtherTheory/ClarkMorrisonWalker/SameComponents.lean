/-
Spherical surfaces with the same components and colours differ by a power of `i`.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientationChange
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Spherical
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TightNonzero

/-!
# Surfaces with the same components

Two spherical surfaces between smoothings with potentials differ by a power of `i`, over the
Gaussian integers at `ω = i`, if they divide the circles of their ends alike and take the same
colours there.  Cancelling the marks in pairs reduces this to circles without marks.  Closed by
discs with dots, a spherical surface is spheres, and its twisted sum is the weight of one colouring
times a factor for each sphere that depends on the dots on it only.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.twistSum_eq_mul_prod`: the twisted sum of a coloured
  closed surface.
* `ClarkMorrisonWalker.DisCob.exists_pow_smul_of_isSpherical`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum Twist

namespace DisorientedSurface

section closed

variable (Z : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
  {K : Type} [CommRing K] {μ I : Kˣ}

/-- A colouring with the colours of some components reversed. -/
def reverseOn (A : Finset Z.Component) (col : Z.Colouring) : Z.Colouring :=
  ⟨fun r => if Z.compOf r ∈ A then !col.1 r else col.1 r, fun z => by
    simp only [Z.compOf_side z true, Z.compOf_side z false]
    split_ifs
    · exact congrArg (!·) (col.2 z)
    · exact col.2 z⟩

/-- What reversing a component multiplies the weights by. -/
def reverseUnit (I : Kˣ) (k : Z.Component) : Kˣ :=
  I ^ fiberSum Z.euler Z.compOf k * (-1) ^ Z.dotsOn k

/-- Reversing components multiplies the weight by a factor for each. -/
theorem colourUnit_reverseOn (hI : I * I = -1) (A : Finset Z.Component) (col : Z.Colouring) :
    Z.colourUnit μ I (Z.reverseOn A col).1 =
      Z.colourUnit μ I col.1 * ∏ k ∈ A, Z.reverseUnit I k := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    rfl
  | insert k A hk ih =>
    have e : Z.reverseOn (insert k A) col = Z.reverseAt k (Z.reverseOn A col) := by
      refine Subtype.ext (funext fun r => ?_)
      show (if Z.compOf r ∈ insert k A then _ else _) = if Z.compOf r = k then
        !(if Z.compOf r ∈ A then _ else _) else if Z.compOf r ∈ A then _ else _
      by_cases h : Z.compOf r = k
      · rw [h]
        simp [hk]
      · simp [h]
    rw [e, Finset.prod_insert hk, mul_comm (Z.reverseUnit I k), ← mul_assoc, ← ih]
    exact Z.weight_reverseAt hI k _

/-- **The twisted sum of a coloured closed surface** is the weight of one colouring times a factor
for each component. -/
theorem twistSum_eq_mul_prod (hI : I * I = -1) [Fintype Z.Component] (col : Z.Colouring) :
    Z.twistSum μ I = (Z.colourUnit μ I col.1 : K) * ∏ k, (1 + (Z.reverseUnit I k : K)) := by
  let F : Finset Z.Component → Z.Colouring := fun A => Z.reverseOn A col
  have hF : Function.Bijective F := by
    constructor
    · intro A A' h
      ext k
      obtain ⟨r, rfl⟩ := Quot.exists_rep k
      have h' : (if Z.compOf r ∈ A then !col.1 r else col.1 r) =
        if Z.compOf r ∈ A' then !col.1 r else col.1 r := congrFun (congrArg Subtype.val h) r
      by_cases h₁ : Z.compOf r ∈ A <;> by_cases h₂ : Z.compOf r ∈ A' <;> simp_all
    · intro col'
      let f : Z.Component → Bool := Quot.lift (fun r => col.1 r ^^ col'.1 r) (by
        rintro _ _ ⟨z, rfl, rfl⟩
        simp only [col.2 z, col'.2 z]
        cases col.1 (Z.regionOf (inr (inr (z, true)))) <;> simp)
      refine ⟨Finset.univ.filter fun k => f k = true, Subtype.ext (funext fun r => ?_)⟩
      show (if Z.compOf r ∈ Finset.univ.filter (fun k => f k = true) then _ else _) = _
      have e : f (Z.compOf r) = (col.1 r ^^ col'.1 r) := rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
      cases col.1 r <;> cases col'.1 r <;> simp
  rw [twistSum, ← finsum_eq_of_bijective F hF fun A => rfl, finsum_eq_sum_of_fintype,
    Finset.prod_one_add, Finset.mul_sum, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine (congrArg Units.val (Z.colourUnit_reverseOn (μ := μ) hI A col)).trans ?_
  simp

end closed

section closing

open DottedDiscs

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink] (Y : DisorientedSurface S T) (d : S.Circle → ℕ) (e : T.Circle → ℕ)

/-- Without marks the Euler characteristics of the regions add up to that of the surface. -/
theorem eulerChar_eq_finsum {A B : DisorientedSmoothing} [IsEmpty A.Sink] [IsEmpty B.Source]
    (Z : DisorientedSurface A B) : Z.eulerChar = ∑ᶠ r, Z.euler r := by
  rw [eulerChar, natCard_entry, Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  simp

/-- A surface between circles closed by discs with dots. -/
abbrev closeUp : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty :=
  ((cups d).comp Y).comp (caps e)

/-- Closing by discs keeps the components. -/
def closeUpComponent : (Y.closeUp d e).Component ≃ Y.Component where
  toFun := Quot.lift (Quot.lift (Sum.elim
      (Quot.lift (Sum.elim (fun c => Y.compOf (Y.regionOf (inl c))) Y.compOf) (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, -⟩)
        exacts [rfl, isEmptyElim m]))
      fun c => Y.compOf (Y.regionOf (inr (inl c)))) (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, -⟩)
        exacts [rfl, isEmptyElim m])) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      induction z using Quot.ind with | _ z => ?_
      rcases z with z | z
      · induction z using Quot.ind with | _ z => ?_
        rcases z with z | z
        exacts [z.elim, Quot.sound ⟨z, rfl, rfl⟩]
      · exact z.elim)
  invFun := Quot.lift (fun r => (Y.closeUp d e).compOf (Quot.mk _ (inl (Quot.mk _ (inr r))))) (by
    rintro _ _ ⟨z, rfl, rfl⟩
    exact Quot.sound ⟨Quot.mk _ (inl (Quot.mk _ (inr z))), rfl, rfl⟩)
  left_inv := Quot.ind (Quot.ind (by
    rintro (x | c)
    · induction x using Quot.ind with | _ x => ?_
      rcases x with c | r
      · exact congrArg (fun x => (Y.closeUp d e).compOf (Quot.mk _ (inl x)))
          (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
      · rfl
    · exact congrArg (Y.closeUp d e).compOf (Quot.sound (.inl ⟨c, rfl, rfl⟩))))
  right_inv := Quot.ind fun _ => rfl

/-- The dots that closing by discs puts on a component. -/
def closeUpDots (k : Y.Component) : ℕ :=
  fiberSum (Sum.elim d e) (fun c => Y.endComp (Sum.map (fun c => Quot.mk _ (inl c))
    (fun c => Quot.mk _ (inl c)) c)) k

variable {Y}

/-- The dots on a component of a surface without dots, closed by discs with dots. -/
theorem dotsOn_closeUp (hY : ∀ r, Y.dots r = 0) (k : (Y.closeUp d e).Component) :
    (Y.closeUp d e).dotsOn k = Y.closeUpDots d e (Y.closeUpComponent d e k) := by
  let A := (cups d).comp Y
  let L := caps (S := T) e
  let Z := Y.closeUp d e
  let ψ : S.Circle ⊕ T.Circle → Z.Component :=
    Sum.elim (fun c => Z.compOf (Quot.mk _ (inl (Quot.mk _ (inl c)))))
      fun c => Z.compOf (Quot.mk _ (inr c))
  have low : fiberSum A.dots (fun r => Z.compOf (Quot.mk _ (inl r))) k =
      fiberSum d (ψ ∘ inl) k := by
    refine (fiberSum_fiberSum (Sum.elim (cups d).dots Y.dots) (Quot.mk _) _ k).trans ?_
    rw [fiberSum_elim, show Y.dots = fun _ => 0 from funext hY, fiberSum_zero, add_zero]
    rfl
  refine (fiberSum_fiberSum (Sum.elim A.dots L.dots) (Quot.mk _) Z.compOf k).trans ?_
  refine (fiberSum_elim _ _ _ k).trans ?_
  refine (congrArg (· + _) low).trans ?_
  refine ((fiberSum_elim d e ψ k).symm.trans ?_)
  refine (fiberSum_read (Y.closeUpComponent d e) _ _ ψ (fun c => ?_) k).symm
  rcases c with c | c
  · exact congrArg (Y.closeUpComponent d e) (congrArg (fun x => Z.compOf (Quot.mk _ (inl x)))
      (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm)
  · exact congrArg (Y.closeUpComponent d e) (congrArg Z.compOf (Quot.sound (.inl ⟨c, rfl, rfl⟩)))

/-- A spherical surface closed by discs consists of spheres. -/
theorem IsSpherical.euler_closeUp (hY : Y.IsSpherical) (k : (Y.closeUp d e).Component) :
    fiberSum (Y.closeUp d e).euler (Y.closeUp d e).compOf k = 2 := by
  let Z := Y.closeUp d e
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype T.Circle := Fintype.ofFinite _
  let _ : Fintype Z.Component := Fintype.ofFinite _
  have : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have hd : (cups d).eulerChar = Nat.card S.Circle := by
    rw [eulerChar_eq_finsum]
    show ∑ᶠ _ : S.Circle, (1 : ℤ) = _
    simp [finsum_eq_sum_of_fintype]
  have he : (caps e).eulerChar = Nat.card T.Circle := by
    rw [eulerChar_eq_finsum]
    show ∑ᶠ _ : T.Circle, (1 : ℤ) = _
    simp [finsum_eq_sum_of_fintype]
  have hχ : Z.eulerChar = 2 * (Fintype.card Z.Component : ℤ) := by
    rw [eulerChar_comp, eulerChar_comp, hd, he, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Y.closeUpComponent d e), ← hY.euler, DisCob.natCard_endCycle,
      DisCob.natCard_endCycle]
    ring
  have hsum : ∑ k, fiberSum Z.euler Z.compOf k = ∑ _ : Z.Component, 2 := by
    rw [← finsum_eq_sum_of_fintype, finsum_fiberSum, ← eulerChar_eq_finsum, hχ]
    simp [mul_comm]
  refine (Finset.sum_eq_sum_iff_of_le fun k _ => ?_).1 hsum k (Finset.mem_univ _)
  obtain ⟨g, hg⟩ := Z.exists_euler_component k
  omega

/-- The twisted sum of a coloured spherical surface closed by discs. -/
theorem IsSpherical.twistSum_closeUp (hY : Y.IsSpherical) [Fintype Y.Component] (p : Y.Colouring)
    {a : S.Circle → Bool} {b : T.Circle → Bool} (ha : ∀ c, p.1 (Y.regionOf (inl c)) = a c)
    (hb : ∀ c, p.1 (Y.regionOf (inr (inl c))) = b c) :
    (Y.closeUp d e).twistSum rootHalf imaginaryUnit =
      (((cups d).colourUnit rootHalf imaginaryUnit a * Y.colourUnit rootHalf imaginaryUnit p.1 *
        (caps e).colourUnit rootHalf imaginaryUnit b : ℂˣ) : ℂ) *
        ∏ k, (1 - (-1) ^ Y.closeUpDots d e k) := by
  let _ : Fintype (Y.closeUp d e).Component := Fintype.ofFinite _
  obtain ⟨col, hcol, hw⟩ := exists_colouring_comp rootHalf imaginaryUnit (cups d) Y
    ⟨a, fun z => z.elim⟩ p fun c => (ha c).symm
  obtain ⟨col', -, hw'⟩ := exists_colouring_comp rootHalf imaginaryUnit ((cups d).comp Y) (caps e)
    col ⟨b, fun z => z.elim⟩ fun c => (hcol _).trans (hb c)
  rw [(Y.closeUp d e).twistSum_eq_mul_prod imaginaryUnit_mul_self col', hw', hw]
  refine congrArg (_ * ·) (Fintype.prod_equiv (Y.closeUpComponent d e) _ _ fun k => ?_)
  rw [← dotsOn_closeUp d e hY.dots, reverseUnit, hY.euler_closeUp]
  have h2 : imaginaryUnit ^ (2 : ℤ) = -1 :=
    (zpow_ofNat _ 2).trans ((pow_two _).trans imaginaryUnit_mul_self)
  rw [h2]
  simp [sub_eq_add_neg]

end closing

section congr

variable {S T : DisorientedSmoothing} {Y Y' : DisorientedSurface S T}
  (h : Function.Surjective Y.endComp) (h' : Function.Surjective Y'.endComp)
  (hk : ∀ c c', Y.endComp c = Y.endComp c' ↔ Y'.endComp c = Y'.endComp c')

/-- Surfaces that divide the circles of their ends alike have the same components. -/
def componentCongr : Y.Component ≃ Y'.Component :=
  Equiv.ofBijective (fun k => Y'.endComp (Function.surjInv h k))
    ⟨fun k k' e => by simpa only [Function.surjInv_eq] using (hk _ _).2 e, fun k => by
      obtain ⟨c, rfl⟩ := h' k
      exact ⟨Y.endComp c, (hk _ _).1 (Function.surjInv_eq h _)⟩⟩

theorem componentCongr_endComp (c) : componentCongr h h' hk (Y.endComp c) = Y'.endComp c :=
  (hk _ _).1 (Function.surjInv_eq h _)

end congr

end DisorientedSurface

namespace DisCob

open DisorientedSurface DottedDiscs

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink]

/-- Morphisms between circles are equal if they are whenever both ends are closed by discs with
dots. -/
theorem hom_ext_circles {R : Type} [CommRing R] {ω : Rˣ} {f g : (of S : DisCob R ω) ⟶ of T}
    (h : ∀ d e, ofSurface (cups d) ≫ f ≫ ofSurface (caps e) =
      ofSurface (cups d) ≫ g ≫ ofSurface (caps e)) : f = g := by
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype T.Circle := Fintype.ofFinite _
  rw [← Category.id_comp f, ← Category.id_comp g, id_eq_sum_caps_cups (S := S)]
  simp only [Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun d _ => congrArg (ofSurface (caps _) ≫ ·) ?_
  refine (circlesEquiv R ω T).injective (funext fun e => ?_)
  exact (Category.assoc _ _ _).trans ((h _ _).trans (Category.assoc _ _ _).symm)

/-- Surfaces between circles are proportional if the twisted sums of the closed surfaces are. -/
theorem ofSurface_eq_smul_of_gradedTwist {Y Y' : DisorientedSurface S T} {c : GaussianInt}
    (h : ∀ d e, (Y.closeUp d e).gradedTwist rootHalf imaginaryUnit =
      GaussianInt.toComplex c * (Y'.closeUp d e).gradedTwist rootHalf imaginaryUnit) :
    (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) = c • ofSurface Y' := by
  refine hom_ext_circles fun d e => ?_
  have hZ : ∀ X : DisorientedSurface S T,
      (ofSurface (cups d) ≫ ofSurface X ≫ ofSurface (caps e) :
        (of _ : DisCob GaussianInt gaussianI) ⟶ of _) = ofSurface (X.closeUp d e) := fun X => by
    rw [← Category.assoc, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
      SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)]
  obtain ⟨u, hu⟩ := exists_eq_smul_id (R := GaussianInt) (ω := gaussianI)
    (ofSurface (Y.closeUp d e))
  obtain ⟨u', hu'⟩ := exists_eq_smul_id (R := GaussianInt) (ω := gaussianI)
    (ofSurface (Y'.closeUp d e))
  rw [Linear.smul_comp, Linear.comp_smul, hZ, hZ, hu, hu', smul_smul]
  refine congrArg (· • _) (GaussianInt.toComplex_inj.1 ?_)
  rw [map_mul, ← gradedTwist_eq_of_eq_smul_id _ hu, ← gradedTwist_eq_of_eq_smul_id _ hu', h]

/-- Spherical surfaces between circles without marks that divide them alike and take the same
colours there differ by a power of `i`. -/
theorem exists_pow_smul_of_isSpherical_circles {Y Y' : DisorientedSurface S T} (hY : Y.IsSpherical)
    (hY' : Y'.IsSpherical) (hk : ∀ c c', Y.endComp c = Y.endComp c' ↔ Y'.endComp c = Y'.endComp c')
    {a b} (hc : Y.IsColouredBy a b) (hc' : Y'.IsColouredBy a b) :
    ∃ k : ℕ, (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) =
      (gaussianI : GaussianInt) ^ k • ofSurface Y' := by
  obtain ⟨p, ⟨ha, -⟩, hb, -⟩ := hc
  obtain ⟨p', ⟨ha', -⟩, hb', -⟩ := hc'
  let η := componentCongr hY.ends hY'.ends hk
  let _ : Fintype Y.Component := Fintype.ofFinite _
  let _ : Fintype Y'.Component := Fintype.ofFinite _
  let w := Y.colourUnit rootHalf imaginaryUnit p.1
  let w' := Y'.colourUnit rootHalf imaginaryUnit p'.1
  have hχ : Y.eulerChar = Y'.eulerChar := by
    have h₁ := hY.euler
    have h₂ := hY'.euler
    rw [Nat.card_congr η] at h₁
    omega
  have hu : (w * w'⁻¹) ^ 4 = 1 := by
    rw [mul_pow, inv_pow, colourUnit_pow_four imaginaryUnit_mul_self,
      colourUnit_pow_four imaginaryUnit_mul_self, ← eulerChar_eq_finsum, ← eulerChar_eq_finsum, hχ,
      mul_inv_cancel]
  obtain ⟨k, hk⟩ := exists_toComplex_pow_eq hu
  refine ⟨k, ofSurface_eq_smul_of_gradedTwist fun d e => ?_⟩
  have hdeg : (Y.closeUp d e).degree = (Y'.closeUp d e).degree := by
    have h₀ : ∀ {X : DisorientedSurface S T}, (∀ r, X.dots r = 0) → X.degree = X.eulerChar :=
      fun {X} h => by simp [degree, h]
    have h₁ : ∀ X : DisorientedSurface S T, (X.closeUp d e).degree =
        (cups d).degree + X.degree + (caps e).degree := fun X =>
      (Discs.degree_comp (.mk ((cups d).comp X)) (.mk (caps e))).trans
        (congrArg (· + _) (Discs.degree_comp (.mk (cups d)) (.mk X)))
    rw [h₁, h₁, h₀ hY.dots, h₀ hY'.dots, hχ]
  have hdots : ∏ k, (1 - (-1 : ℂ) ^ Y.closeUpDots d e k) =
      ∏ k, (1 - (-1 : ℂ) ^ Y'.closeUpDots d e k) := by
    refine Fintype.prod_equiv η _ _ fun k => congrArg (fun n => 1 - (-1 : ℂ) ^ n) ?_
    exact (fiberSum_read η _ _ _ (fun c => (componentCongr_endComp _ _ _ _).symm) k).symm
  show (Y.closeUp d e).gradedTwist _ _ = _ * (Y'.closeUp d e).gradedTwist _ _
  rw [gradedTwist, gradedTwist, hdeg, hk]
  split_ifs
  · rw [hY.twistSum_closeUp d e p (fun c => ha c) fun c => hb c,
      hY'.twistSum_closeUp d e p' (fun c => ha' c) fun c => hb' c, hdots]
    have hw' : (w' : ℂ) ≠ 0 := w'.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · simp

end DisCob

namespace PairCancel

open DisorientedSurface DisorientationNumber SeamTurn

variable {S T : DisorientedSmoothing}

/-- The colours that a surface takes at the marks of its lower end are opposite at each mark and
constant along each interval. -/
theorem isColouring_lower {Y : DisorientedSurface S T} {a b} (h : Y.IsColouredBy a b) :
    IsColouring fun q => a (inr q) := by
  obtain ⟨col, ⟨-, ha⟩, -⟩ := h
  refine ⟨fun m => ?_, fun y => ?_⟩ <;> beta_reduce <;> rw [← ha, ← ha]
  · exact col.2 _
  · exact congrArg col.1 (Y.regionOf_step _ _ (.inl ⟨y, rfl, rfl⟩))

/-- The same at the upper end. -/
theorem isColouring_upper {Y : DisorientedSurface S T} {a b} (h : Y.IsColouredBy a b) :
    IsColouring fun q => b (inr q) := by
  obtain ⟨col, -, -, hb⟩ := h
  refine ⟨fun m => ?_, fun y => ?_⟩ <;> beta_reduce <;> rw [← hb, ← hb]
  · exact col.2 _
  · exact congrArg col.1 (Y.regionOf_step _ _ (.inr ⟨y, rfl, rfl⟩))

variable (x : S.Source × Bool) (hx : (S.interval x).2 = x.2)
  {a : S.Circle ⊕ S.Mark × Bool → Bool} (ha : IsColouring fun q => a (inr q))

/-- The colours of the regions of half the turn. -/
def halfColour (a : S.Circle ⊕ S.Mark × Bool → Bool) : S.Circle ⊕ Merged x → Bool :=
  Sum.elim (fun c => a (inl c)) fun y => a (inr (inl y.1.1, y.1.2))

include hx ha in
/-- The region along an interval has the colour of the interval. -/
theorem halfColour_merge (m : S.Mark) (i : Bool) :
    halfColour x a (inr (merge x (stripOf m i))) = a (inr (m, i)) := by
  have hflip : ∀ m i, a (inr (m, !i)) = !a (inr (m, i)) := fun m i => by
    have h : a (inr (m, false)) = !a (inr (m, true)) := ha.1 m
    cases i <;> simp [h]
  have hi : ∀ y : S.Source × Bool,
      a (inr (inl y.1, y.2)) = a (inr (inr (S.interval y).1, (S.interval y).2)) := ha.2
  have key : ∀ y, halfColour x a (inr (merge x y)) = a (inr (inl y.1, y.2)) := fun y => by
    unfold merge
    split_ifs with h
    · subst h
      have h₁ := hi x
      rw [hx] at h₁
      rw [hi (sinkSide x), Equiv.apply_symm_apply]
      exact (hflip _ _).trans ((congrArg not h₁).trans (hflip _ _).symm)
    · rfl
  rcases m with s | t
  · exact key _
  · refine (key _).trans ((hi _).trans ?_)
    simp [stripOf]

include ha in
/-- The cup takes given colours at its upper end. -/
theorem exists_isColouredBy_cup : ∃ a', (cup x hx).IsColouredBy a' a := by
  let Y := cup x hx
  refine ⟨Sum.elim (fun c => halfColour x a (Y.regionOf (inl c)))
      fun q => halfColour x a (Y.regionOf (sidePiece Y.seamOf (inl q.1) q.2)),
    ⟨halfColour x a, fun z => ?_⟩, ⟨fun c => rfl, fun m i => rfl⟩, fun c => rfl, fun m i => ?_⟩
  · exact (halfColour_merge x hx ha _ _).trans ((ha.1 _).trans
      (congrArg not (halfColour_merge x hx ha _ _).symm))
  · exact (congrArg (halfColour x a ∘ inr) (merge_upperSeam x hx m i)).trans
      (halfColour_merge x hx ha m i)

include ha in
/-- The cap takes given colours at its lower end. -/
theorem exists_isColouredBy_cap : ∃ a', (cap x hx).IsColouredBy a a' := by
  let Y := cap x hx
  refine ⟨Sum.elim (fun c => halfColour x a (Y.regionOf (inr (inl c))))
      fun q => halfColour x a (Y.regionOf (sidePiece Y.seamOf (inr q.1) q.2)),
    ⟨halfColour x a, fun z => ?_⟩, ⟨fun c => rfl, fun m i => ?_⟩, fun c => rfl, fun m i => rfl⟩
  · exact (halfColour_merge x hx ha _ _).trans ((ha.1 _).trans
      (congrArg not (halfColour_merge x hx ha _ _).symm))
  · exact (congrArg (halfColour x a ∘ inr) (merge_lowerSeam x hx m i)).trans
      (halfColour_merge x hx ha m i)

end PairCancel

namespace DisCob

open DisorientedSurface PairCancel

/-- **Spherical surfaces between smoothings with potentials that divide the circles of the ends
alike and take the same colours there differ by a power of `i`**, over the Gaussian integers at
`ω = i`. -/
theorem exists_pow_smul_of_isSpherical {S T : DisorientedSmoothing} (hS : HasPotential S)
    (hT : HasPotential T) {Y Y' : DisorientedSurface S T} (hY : Y.IsSpherical)
    (hY' : Y'.IsSpherical) (hk : ∀ c c', Y.endComp c = Y.endComp c' ↔ Y'.endComp c = Y'.endComp c')
    {a b} (hc : Y.IsColouredBy a b) (hc' : Y'.IsColouredBy a b) :
    ∃ k : ℕ, (ofSurface Y : (of S : DisCob GaussianInt gaussianI) ⟶ of T) =
      (gaussianI : GaussianInt) ^ k • ofSurface Y' := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card S.Source + Nat.card T.Source = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S T with | _ n ih => ?_
  have less : ∀ {U : DisorientedSmoothing} (x : U.Source × Bool) (hx : (U.interval x).2 = x.2),
      Nat.card (cancel x hx).Source < Nat.card U.Source := fun x hx =>
    Finite.card_subtype_lt (x := x.1) fun h => h rfl
  rcases isEmpty_or_nonempty S.Source with hS₀ | hS₀
  · rcases isEmpty_or_nonempty T.Source with hT₀ | hT₀
    · have : IsEmpty S.Sink := ⟨fun t => hS₀.elim (S.interval.symm (t, true)).1⟩
      have : IsEmpty T.Sink := ⟨fun t => hT₀.elim (T.interval.symm (t, true)).1⟩
      exact exists_pow_smul_of_isSpherical_circles hY hY' hk hc hc'
    · obtain ⟨x, hx⟩ := hT.exists_interval
      have := less x hx
      have hf := connects_cap x hx
      have hχ := eulerChar_cap x hx
      obtain ⟨b', hb⟩ := exists_isColouredBy_cap x hx (isColouring_upper hc)
      obtain ⟨k, hk'⟩ := ih _ (by omega) hS (hT.cancel x hx) (hY.comp hf hχ fun _ => rfl)
        (hY'.comp hf hχ fun _ => rfl) (fun c c' => by
          rw [hf.endComp_comp_eq_iff_above Y hχ, hf.endComp_comp_eq_iff_above Y' hχ, hk])
        (hc.comp hb) (hc'.comp hb) rfl
      refine ⟨k, (cancel_mono (cancelIso x hx).hom).1 ?_⟩
      simp only [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)] at hk'
      rw [Linear.smul_comp]
      exact hk'
  · obtain ⟨x, hx⟩ := hS.exists_interval
    have := less x hx
    have hf := connects_cup x hx
    have hχ := eulerChar_cup x hx
    obtain ⟨a', ha⟩ := exists_isColouredBy_cup x hx (isColouring_lower hc)
    obtain ⟨k, hk'⟩ := ih _ (by omega) (hS.cancel x hx) hT (hY.comp_left hf hχ fun _ => rfl)
      (hY'.comp_left hf hχ fun _ => rfl) (fun c c' => by
        rw [hf.endComp_comp_eq_iff Y hχ, hf.endComp_comp_eq_iff Y' hχ, hk])
      (ha.comp hc) (ha.comp hc') rfl
    refine ⟨k, (cancel_epi (cancelIso x hx).inv).1 ?_⟩
    rw [Linear.comp_smul]
    simp only [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)] at hk'
    show (_ • ofSurface (cup x hx)) ≫ _ = _ • (_ • ofSurface (cup x hx)) ≫ _
    rw [Linear.smul_comp, Linear.smul_comp, hk', smul_comm]

end DisCob

end ClarkMorrisonWalker

end
