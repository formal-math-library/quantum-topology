/-
The fusion of the identity defect of the subset net with itself.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Dual.Double
import Canon.Lemmas.FurtherNotions.VonNeumann.DiagonalFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectAxioms

/-!
# Defects and sectors of the subset net

The subset net has the bounded functions on the sets of interior points of an interval. The fusion
of its identity defect with itself has the functions of two sets, one in each part of the interval.
A pair of maps of the two parts to the upper half circle gives a sector of the fusion, on which the
points of the parts act at their images.

## Main definitions

* `FurtherNotions.Subsets.fused`: the fused defect, with `FurtherNotions.Subsets.fusion`.
* `FurtherNotions.Subsets.vacuum`: the vacuum sector of the identity defect.
* `FurtherNotions.Subsets.moved`: the sector of two maps.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.SubsetNet FurtherNotions.Diagonal

noncomputable section

namespace FurtherNotions.Subsets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section DiagonalSector

variable {A B : Net} {D E : BicolouredNet A B} {S : Type} [DecidableEq S]

/-- A sector on `ℓ²(S)` on which all algebras act by functions on `S`. -/
def diagonalSector
    (w : ∀ J : Interval, J.IsWhite → NormalStarAlgHom (A.alg J).alg (alg S).alg)
    (b : ∀ J : Interval, J.IsBlack → NormalStarAlgHom (B.alg J).alg (alg S).alg)
    (u : ∀ I : BiInterval, I.IsUpper → NormalStarAlgHom (D.alg I).alg (alg S).alg)
    (l : ∀ I : BiInterval, I.IsLower → NormalStarAlgHom (E.alg I).alg (alg S).alg)
    (white_incl : ∀ {J K : Interval} (hJ : J.IsWhite) (hK : K.IsWhite) (h₁ : K.lo ≤ J.lo)
      (h₂ : J.hi ≤ K.hi) x, w K hK (A.map (Interval.Emb.incl h₁ h₂) x) = w J hJ x)
    (black_incl : ∀ {J K : Interval} (hJ : J.IsBlack) (hK : K.IsBlack) (h₁ : K.lo ≤ J.lo)
      (h₂ : J.hi ≤ K.hi) x, b K hK (B.map (Interval.Emb.incl h₁ h₂) x) = b J hJ x)
    (upper_incl : ∀ {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsUpper) (h₁ : K.lo ≤ I.lo)
      (h₂ : I.hi ≤ K.hi) x, u K hK (D.map (BiInterval.Emb.incl h₁ h₂) x) = u I hI x)
    (lower_incl : ∀ {I K : BiInterval} (hI : I.IsLower) (hK : K.IsLower) (h₁ : K.lo ≤ I.lo)
      (h₂ : I.hi ≤ K.hi) x, l K hK (E.map (BiInterval.Emb.incl h₁ h₂) x) = l I hI x)
    (upper_white : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsWhite) (hI : I.IsUpper)
      (h : I.lo ≤ J.lo) x, u I hI (D.white (BiInterval.WhiteEmb.incl h hJ.2) x) = w J hJ x)
    (upper_black : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsBlack) (hI : I.IsUpper)
      (h : J.hi ≤ I.hi) x, u I hI (D.black (BiInterval.BlackEmb.incl hJ.1 h) x) = b J hJ x)
    (lower_white : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsWhite) (hI : I.IsLower)
      (h : I.lo ≤ -2 - J.hi) x, l I hI (E.white (BiInterval.WhiteEmb.below hJ.1 h) x) = w J hJ x)
    (lower_black : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsBlack) (hI : I.IsLower)
      (h : 2 - J.lo ≤ I.hi) x, l I hI (E.black (BiInterval.BlackEmb.below hJ.2 h) x) = b J hJ x) :
    Sector D E where
  space := lp (fun _ : S => ℂ) 2
  white J h := (alg S).alg.toStarSubalgebra.subtype.comp (w J h).toStarAlgHom
  black J h := (alg S).alg.toStarSubalgebra.subtype.comp (b J h).toStarAlgHom
  upper I h := (alg S).alg.toStarSubalgebra.subtype.comp (u I h).toStarAlgHom
  lower I h := (alg S).alg.toStarSubalgebra.subtype.comp (l I h).toStarAlgHom
  white_normal J h := (w J h).isNormal
  black_normal J h := (b J h).isNormal
  upper_normal I h := (u I h).isNormal
  lower_normal I h := (l I h).isNormal
  white_incl hJ hK h₁ h₂ x := congrArg Subtype.val (white_incl hJ hK h₁ h₂ x)
  black_incl hJ hK h₁ h₂ x := congrArg Subtype.val (black_incl hJ hK h₁ h₂ x)
  upper_incl hI hK h₁ h₂ x := congrArg Subtype.val (upper_incl hI hK h₁ h₂ x)
  lower_incl hI hK h₁ h₂ x := congrArg Subtype.val (lower_incl hI hK h₁ h₂ x)
  upper_white hJ hI h x := congrArg Subtype.val (upper_white hJ hI h x)
  upper_black hJ hI h x := congrArg Subtype.val (upper_black hJ hI h x)
  lower_white hJ hI h x := congrArg Subtype.val (lower_white hJ hI h x)
  lower_black hJ hI h x := congrArg Subtype.val (lower_black hJ hI h x)
  white_white_comm _ _ _ x y := DiagonalOperators.mul_comm_of_mem_diagonal (w _ _ x).2 (w _ _ y).2
  black_black_comm _ _ _ x y := DiagonalOperators.mul_comm_of_mem_diagonal (b _ _ x).2 (b _ _ y).2
  white_black_comm _ _ x y := DiagonalOperators.mul_comm_of_mem_diagonal (w _ _ x).2 (b _ _ y).2
  white_upper_comm _ _ _ x y := DiagonalOperators.mul_comm_of_mem_diagonal (w _ _ x).2 (u _ _ y).2
  black_upper_comm _ _ _ x y := DiagonalOperators.mul_comm_of_mem_diagonal (b _ _ x).2 (u _ _ y).2
  white_lower_comm _ _ _ x y := DiagonalOperators.mul_comm_of_mem_diagonal (w _ _ x).2 (l _ _ y).2
  black_lower_comm _ _ _ x y := DiagonalOperators.mul_comm_of_mem_diagonal (b _ _ x).2 (l _ _ y).2
  upper_lower_comm _ _ _ _ x y := DiagonalOperators.mul_comm_of_mem_diagonal (u _ _ x).2 (l _ _ y).2

end DiagonalSector

section Continuation

open BiInterval

variable {I J K : BiInterval} {L : Interval}

/-- The continuation of an embedding to the left parts. -/
def contLeft (f : Emb I J) : Emb I.leftPart J.leftPart := f.exists_isLeftContinuation.choose

/-- The continuation of an embedding to the right parts. -/
def contRight (f : Emb I J) : Emb I.rightPart J.rightPart := f.exists_isRightContinuation.choose

/-- There is one continuation to the left parts. -/
theorem eq_contLeft {f : Emb I J} {f' : Emb I.leftPart J.leftPart}
    (h : IsLeftContinuation f f') : f' = contLeft f := by
  have h' : IsLeftContinuation f (contLeft f) := f.exists_isLeftContinuation.choose_spec
  refine Emb.ext (funext fun x => Subtype.ext ?_)
  rcases le_total 0 (x : ℝ) with hx | hx
  · exact ((h x).1 hx).trans ((h' x).1 hx).symm
  · exact ((h x).2 ⟨x, x.2.1, hx.trans I.hi_pos.le⟩ rfl hx).trans
      ((h' x).2 ⟨x, x.2.1, hx.trans I.hi_pos.le⟩ rfl hx).symm

/-- There is one continuation to the right parts. -/
theorem eq_contRight {f : Emb I J} {f' : Emb I.rightPart J.rightPart}
    (h : IsRightContinuation f f') : f' = contRight f := by
  have h' : IsRightContinuation f (contRight f) := f.exists_isRightContinuation.choose_spec
  refine Emb.ext (funext fun x => Subtype.ext ?_)
  rcases le_total (x : ℝ) 0 with hx | hx
  · exact ((h x).1 hx).trans ((h' x).1 hx).symm
  · exact ((h x).2 ⟨x, I.lo_neg.le.trans hx, x.2.2⟩ rfl hx).trans
      ((h' x).2 ⟨x, I.lo_neg.le.trans hx, x.2.2⟩ rfl hx).symm

/-- The continuation of the identity to the left parts is the identity. -/
theorem contLeft_id (I : BiInterval) : contLeft (Emb.id I) = Emb.id I.leftPart :=
  (eq_contLeft fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩).symm

/-- The continuation of the identity to the right parts is the identity. -/
theorem contRight_id (I : BiInterval) : contRight (Emb.id I) = Emb.id I.rightPart :=
  (eq_contRight fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩).symm

/-- The continuation of a composite to the left parts is the composite of the continuations. -/
theorem contLeft_comp (g : Emb J K) (f : Emb I J) :
    contLeft (g.comp f) = (contLeft g).comp (contLeft f) := by
  have hf : IsLeftContinuation f (contLeft f) := f.exists_isLeftContinuation.choose_spec
  have hg : IsLeftContinuation g (contLeft g) := g.exists_isLeftContinuation.choose_spec
  refine (eq_contLeft fun x => ⟨fun h => ?_, fun y hy h => ?_⟩).symm
  · exact ((hg _).1 (h.trans_eq ((hf x).1 h).symm)).trans ((hf x).1 h)
  · exact (hg _).2 (f.toFun y) ((hf x).2 y hy h).symm (f.apply_nonpos h)

/-- The continuation of a composite to the right parts is the composite of the continuations. -/
theorem contRight_comp (g : Emb J K) (f : Emb I J) :
    contRight (g.comp f) = (contRight g).comp (contRight f) := by
  have hf : IsRightContinuation f (contRight f) := f.exists_isRightContinuation.choose_spec
  have hg : IsRightContinuation g (contRight g) := g.exists_isRightContinuation.choose_spec
  refine (eq_contRight fun x => ⟨fun h => ?_, fun y hy h => ?_⟩).symm
  · exact ((hg _).1 (((hf x).1 h).trans_le h)).trans ((hf x).1 h)
  · exact (hg _).2 (f.toFun y) ((hf x).2 y hy h).symm (f.apply_nonneg h)

end Continuation

section Fused

open BiInterval FieldTheoryResults.ConformalNets.FusionAxioms

variable {I J K : BiInterval} {L : Interval}

/-- Pulling back is a homomorphism and an antihomomorphism. -/
theorem isOrientedHom_pullback {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (p : Prop) (r : κ → ι) :
    IsOrientedHom p (pullback r) :=
  ⟨pullback_one r, pullback_star r, fun _ => pullback_mul r, fun _ x y =>
    (pullback_mul r x y).trans (Subtype.ext (DiagonalOperators.mul_comm_of_mem_diagonal
      (pullback r x).2 (pullback r y).2)), isNormalMap_pullback r⟩

/-- Pulling back along a composite. -/
theorem pullback_eq {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {r : κ → ι}
    {s : μ → κ} {t : μ → ι} (h : ∀ k, t k = r (s k)) (x : (alg ι).Elements) :
    pullback t x = pullback s (pullback r x) := by
  rw [pullback_pullback]
  exact congrArg (fun r => pullback r x) (funext h)

/-- The sets of points of the two parts of an interval. -/
abbrev Pair (I : BiInterval) : Type := Index I.leftPart.oriented × Index I.rightPart.oriented

/-- The sets of the parts pulled back along an embedding. -/
def pairMap (f : Emb I J) : Pair J → Pair I :=
  Prod.map (preimage (contLeft f).oriented) (preimage (contRight f).oriented)

/-- Pulling back the sets of the parts along a composite is pulling back twice. -/
theorem pairMap_comp (g : Emb J K) (f : Emb I J) (s : Pair K) :
    pairMap (g.comp f) s = pairMap f (pairMap g s) := by
  rw [pairMap, contLeft_comp, contRight_comp, Emb.oriented_comp, Emb.oriented_comp]
  rfl

/-- Pulling back the sets of the parts along the identity does nothing. -/
theorem pairMap_id (I : BiInterval) (s : Pair I) : pairMap (Emb.id I) s = s := by
  have h : ∀ J : BiInterval, (Emb.id J).oriented = Interval.Emb.id J.oriented := fun J =>
    Interval.Emb.ext (funext fun t => Subtype.ext (J.sign_mul_sign_mul t))
  rw [pairMap, contLeft_id, contRight_id, h, h]
  rfl

/-- A white interval sees the set of the left part. -/
def pairWhite (g : WhiteEmb L I) (s : Pair I) : Index L :=
  preimage (I.leftPart.toOriented.comp (inLeftPart g).toEmb) s.1

/-- A black interval sees the set of the right part. -/
def pairBlack (g : BlackEmb L I) (s : Pair I) : Index L :=
  preimage (I.rightPart.toOriented.comp (inRightPart g).toEmb) s.2

/-- A white interval sees the same set through an embedding and after pulling back along it. -/
theorem pairWhite_pairMap (f : Emb I J) (g : WhiteEmb L I) (s : Pair J) :
    pairWhite (f.compWhite g) s = pairWhite g (pairMap f s) := by
  have h : (inLeftPart (f.compWhite g)).toEmb = (contLeft f).toEmb.comp (inLeftPart g).toEmb :=
    Interval.Emb.ext (funext fun x => Subtype.ext
      ((f.exists_isLeftContinuation.choose_spec ((inLeftPart g).toFun x)).2 (g.toFun x) rfl
        (g.neg x).le).symm)
  rw [pairWhite, h, Emb.oriented_comp_toOriented]
  rfl

/-- A black interval sees the same set through an embedding and after pulling back along it. -/
theorem pairBlack_pairMap (f : Emb I J) (g : BlackEmb L I) (s : Pair J) :
    pairBlack (f.compBlack g) s = pairBlack g (pairMap f s) := by
  have h : (inRightPart (f.compBlack g)).toEmb = (contRight f).toEmb.comp (inRightPart g).toEmb :=
    Interval.Emb.ext (funext fun x => Subtype.ext
      ((f.exists_isRightContinuation.choose_spec ((inRightPart g).toFun x)).2 (g.toFun x) rfl
        (g.pos x).le).symm)
  rw [pairBlack, h, Emb.oriented_comp_toOriented]
  rfl

/-- The fusion of the identity defect of the subset net with itself. -/
def fused : BicolouredNet net net where
  alg I := alg (Pair I)
  map f := pullback (pairMap f)
  white g := pullback (pairWhite g)
  black g := pullback (pairBlack g)
  map_oriented _ := isOrientedHom_pullback _ _
  white_oriented _ := isOrientedHom_pullback _ _
  black_oriented _ := isOrientedHom_pullback _ _
  map_injective _ := pullback_injective
    (Function.Surjective.prodMap (preimage_surjective _) (preimage_surjective _))
  map_id I x := (congrArg (fun r => pullback r x) (funext (pairMap_id I))).trans (pullback_id x)
  map_comp g f := pullback_eq (pairMap_comp g f)
  white_comp g f x := pullback_eq (r := preimage f) (s := pairWhite g) (fun _ => rfl) x
  black_comp g f x := pullback_eq (r := preimage f) (s := pairBlack g) (fun _ => rfl) x
  map_white f g x := pullback_eq (pairWhite_pairMap f g) x
  map_black f g x := pullback_eq (pairBlack_pairMap f g) x

end Fused

section Sectors

open BiInterval

/-- The sets of points of the upper half circle. -/
abbrev Half : Type := Index standard.oriented

/-- A set of interior points as a set of numbers. -/
def points {J : Interval} (s : Index J) : Set ℝ := Subtype.val '' (show Set (Point J) from s)

/-- The points of `J` that `g` sends into a set of points of the upper half circle. -/
def pull (J : Interval) (g : ℝ → ℝ) (s : Half) : Index J := ({x | g x ∈ points s} : Set (Point J))

/-- Preimages of the sets of points that a map sends into a given one. -/
theorem preimage_pull {J L : Interval} (f : Interval.Emb L J) {g g' : ℝ → ℝ}
    (h : ∀ x : Point L, g (point f x) = g' x) (s : Half) :
    preimage f (pull J g s) = pull L g' s := by
  refine Set.ext fun x => ?_
  show g (point f x) ∈ points s ↔ g' x ∈ points s
  rw [h]

/-- A white interval of the circle in the upper half: the points below `-1` are reflected and the
others moved by `a`. -/
def whiteMap (a : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ -1 then -2 - x else a x

/-- A black interval of the circle in the upper half: the points above `1` are reflected and the
others moved by `b`. -/
def blackMap (b : ℝ → ℝ) (x : ℝ) : ℝ := if 1 ≤ x then 2 - x else b x

/-- An interval around the lower defect point in the upper half: the points of the lower half are
reflected, and the others are white or black points of the upper half. -/
def lowerMap (a b : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < -1 then a (-2 - x) else if 1 < x then b (2 - x) else x

/-- At the reflection of `x` in `-1` the map of the lower half circle is the white map at `x`. -/
theorem lowerMap_white (a b : ℝ → ℝ) {x : ℝ} (hx : -2 < x) :
    lowerMap a b (-2 - x) = whiteMap a x := by
  rw [lowerMap, whiteMap]
  split_ifs <;> first | linarith | (congr 1; ring)

/-- At the reflection of `x` in `1` the map of the lower half circle is the black map at `x`. -/
theorem lowerMap_black (a b : ℝ → ℝ) {x : ℝ} (hx : x < 2) :
    lowerMap a b (2 - x) = blackMap b x := by
  rw [lowerMap, blackMap]
  split_ifs <;> first | linarith | (congr 1; ring)

/-- The sets that an interval around the lower defect point sees. -/
def pullLower (a b : ℝ → ℝ) (I : BiInterval) : Half → Index I.oriented :=
  pull I.oriented fun x => lowerMap a b (I.sign * x)

/-- The sets that an interval of the fused defect sees. -/
def pullPair (a b : ℝ → ℝ) (I : BiInterval) (s : Half) : Pair I :=
  (pull I.leftPart.oriented (fun x => whiteMap a (I.sign * x)) s,
    pull I.rightPart.oriented (fun x => blackMap b (I.sign * x)) s)

/-- The sets seen around the lower defect point restrict along an inclusion of intervals. -/
theorem preimage_pullLower (a b : ℝ → ℝ) {I K : BiInterval} (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi)
    (s : Half) : preimage (Emb.incl h₁ h₂).oriented (pullLower a b K s) = pullLower a b I s :=
  preimage_pull (Emb.incl h₁ h₂).oriented (g := fun x => lowerMap a b (K.sign * x))
    (g' := fun x => lowerMap a b (I.sign * x))
    (fun x => congrArg (lowerMap a b) (K.sign_mul_sign_mul (I.sign * x))) s

/-- A white interval that is reflected into an interval around the lower defect point sees the set
of the white map. -/
theorem preimage_pullLower_white (a b : ℝ → ℝ) {J : Interval} {I : BiInterval} (hJ : J.IsWhite)
    (h : I.lo ≤ -2 - J.hi) (s : Half) :
    preimage (I.toOriented.comp (WhiteEmb.below hJ.1 h).toEmb) (pullLower a b I s) =
      pull J (whiteMap a) s :=
  preimage_pull (I.toOriented.comp (WhiteEmb.below hJ.1 h).toEmb)
    (g := fun x => lowerMap a b (I.sign * x))
    (fun x => (congrArg (lowerMap a b) (I.sign_mul_sign_mul (-2 - x))).trans
      (lowerMap_white a b (hJ.1.trans x.2.1))) s

/-- A black interval that is reflected into an interval around the lower defect point sees the set
of the black map. -/
theorem preimage_pullLower_black (a b : ℝ → ℝ) {J : Interval} {I : BiInterval} (hJ : J.IsBlack)
    (h : 2 - J.lo ≤ I.hi) (s : Half) :
    preimage (I.toOriented.comp (BlackEmb.below hJ.2 h).toEmb) (pullLower a b I s) =
      pull J (blackMap b) s :=
  preimage_pull (I.toOriented.comp (BlackEmb.below hJ.2 h).toEmb)
    (g := fun x => lowerMap a b (I.sign * x))
    (fun x => (congrArg (lowerMap a b) (I.sign_mul_sign_mul (2 - x))).trans
      (lowerMap_black a b (x.2.2.trans hJ.2))) s

/-- The sets that the intervals of the fused defect see restrict along an inclusion. -/
theorem pairMap_pullPair (a b : ℝ → ℝ) {I K : BiInterval} (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi)
    (s : Half) : pairMap (Emb.incl h₁ h₂) (pullPair a b K s) = pullPair a b I s := by
  have hl : contLeft (Emb.incl h₁ h₂) = Emb.incl (I := I.leftPart) (J := K.leftPart) h₁ le_rfl :=
    (eq_contLeft fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩).symm
  have hr : contRight (Emb.incl h₁ h₂) = Emb.incl (I := I.rightPart) (J := K.rightPart) le_rfl h₂ :=
    (eq_contRight fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩).symm
  rw [pairMap, hl, hr]
  exact Prod.ext (preimage_pull (Emb.incl (I := I.leftPart) (J := K.leftPart) h₁ le_rfl).oriented
      (g := fun x => whiteMap a (K.sign * x)) (g' := fun x => whiteMap a (I.sign * x))
      (fun x => congrArg (whiteMap a) (K.sign_mul_sign_mul (I.sign * x))) s)
    (preimage_pull (Emb.incl (I := I.rightPart) (J := K.rightPart) le_rfl h₂).oriented
      (g := fun x => blackMap b (K.sign * x)) (g' := fun x => blackMap b (I.sign * x))
      (fun x => congrArg (blackMap b) (K.sign_mul_sign_mul (I.sign * x))) s)

/-- A white interval inside an interval of the fused defect sees the set of the white map. -/
theorem pairWhite_pullPair (a b : ℝ → ℝ) {J : Interval} {I : BiInterval} (h : I.lo ≤ J.lo)
    (hJ : J.hi < 0) (s : Half) :
    pairWhite (WhiteEmb.incl h hJ) (pullPair a b I s) = pull J (whiteMap a) s :=
  preimage_pull (I.leftPart.toOriented.comp
      (FieldTheoryResults.ConformalNets.FusionAxioms.inLeftPart (WhiteEmb.incl h hJ)).toEmb)
    (g := fun x => whiteMap a (I.sign * x))
    (fun x => congrArg (whiteMap a) (I.sign_mul_sign_mul x)) s

/-- A black interval inside an interval of the fused defect sees the set of the black map. -/
theorem pairBlack_pullPair (a b : ℝ → ℝ) {J : Interval} {I : BiInterval} (h : J.hi ≤ I.hi)
    (hJ : 0 < J.lo) (s : Half) :
    pairBlack (BlackEmb.incl hJ h) (pullPair a b I s) = pull J (blackMap b) s :=
  preimage_pull (I.rightPart.toOriented.comp
      (FieldTheoryResults.ConformalNets.FusionAxioms.inRightPart (BlackEmb.incl hJ h)).toEmb)
    (g := fun x => blackMap b (I.sign * x))
    (fun x => congrArg (blackMap b) (I.sign_mul_sign_mul x)) s

/-- The sector of the fused defect on which the points of the left part act at their images under
`a` and those of the right part at their images under `b`. -/
def moved (a b : ℝ → ℝ) : Sector fused (BicolouredNet.identity net) :=
  diagonalSector (S := Half) (fun J _ => pullHom (pull J (whiteMap a)))
    (fun J _ => pullHom (pull J (blackMap b))) (fun I _ => pullHom (pullPair a b I))
    (fun I _ => pullHom (pullLower a b I))
    (fun _ _ h₁ h₂ x => (pullback_eq (fun s => (preimage_pull (Interval.Emb.incl h₁ h₂)
      (fun _ => rfl) s).symm) x).symm)
    (fun _ _ h₁ h₂ x => (pullback_eq (fun s => (preimage_pull (Interval.Emb.incl h₁ h₂)
      (fun _ => rfl) s).symm) x).symm)
    (fun _ _ h₁ h₂ x => (pullback_eq (fun s => (pairMap_pullPair a b h₁ h₂ s).symm) x).symm)
    (fun _ _ h₁ h₂ x => (pullback_eq (fun s => (preimage_pullLower a b h₁ h₂ s).symm) x).symm)
    (fun hJ _ h x => (pullback_eq (fun s => (pairWhite_pullPair a b h hJ.2 s).symm) x).symm)
    (fun hJ _ h x => (pullback_eq (fun s => (pairBlack_pullPair a b h hJ.1 s).symm) x).symm)
    (fun hJ _ h x => (pullback_eq (fun s => (preimage_pullLower_white a b hJ h s).symm) x).symm)
    (fun hJ _ h x => (pullback_eq (fun s => (preimage_pullLower_black a b hJ h s).symm) x).symm)

/-- If the white and black points are not moved, then on negative numbers the map of the lower half
circle is the white map. -/
theorem lowerMap_id_white {x : ℝ} (hx : x < 0) : lowerMap id id x = whiteMap id x := by
  rw [lowerMap, whiteMap]
  split_ifs <;> first | linarith | rfl

/-- If the white and black points are not moved, then on positive numbers the map of the lower half
circle is the black map. -/
theorem lowerMap_id_black {x : ℝ} (hx : 0 < x) : lowerMap id id x = blackMap id x := by
  rw [lowerMap, blackMap]
  split_ifs <;> first | linarith | rfl

/-- The vacuum sector of the identity defect of the subset net: both half circles act by the
functions of the sets of points of the upper one. -/
def vacuum : Sector (BicolouredNet.identity net) (BicolouredNet.identity net) :=
  diagonalSector (S := Half) (fun J _ => pullHom (pull J (whiteMap id)))
    (fun J _ => pullHom (pull J (blackMap id))) (fun I _ => pullHom (pullLower id id I))
    (fun I _ => pullHom (pullLower id id I))
    (fun _ _ h₁ h₂ x => (pullback_eq (fun s => (preimage_pull (Interval.Emb.incl h₁ h₂)
      (fun _ => rfl) s).symm) x).symm)
    (fun _ _ h₁ h₂ x => (pullback_eq (fun s => (preimage_pull (Interval.Emb.incl h₁ h₂)
      (fun _ => rfl) s).symm) x).symm)
    (fun _ _ h₁ h₂ x => (pullback_eq (fun s => (preimage_pullLower id id h₁ h₂ s).symm) x).symm)
    (fun _ _ h₁ h₂ x => (pullback_eq (fun s => (preimage_pullLower id id h₁ h₂ s).symm) x).symm)
    (fun {_ I} hJ _ h x => (pullback_eq (fun s => (preimage_pull
      (I.toOriented.comp (WhiteEmb.incl h hJ.2).toEmb) (g := fun x => lowerMap id id (I.sign * x))
      (fun x => (congrArg (lowerMap id id) (I.sign_mul_sign_mul x)).trans
        (lowerMap_id_white (x.2.2.trans hJ.2))) s).symm) x).symm)
    (fun {_ I} hJ _ h x => (pullback_eq (fun s => (preimage_pull
      (I.toOriented.comp (BlackEmb.incl hJ.1 h).toEmb) (g := fun x => lowerMap id id (I.sign * x))
      (fun x => (congrArg (lowerMap id id) (I.sign_mul_sign_mul x)).trans
        (lowerMap_id_black (hJ.1.trans x.2.1))) s).symm) x).symm)
    (fun hJ _ h x => (pullback_eq (fun s => (preimage_pullLower_white id id hJ h s).symm) x).symm)
    (fun hJ _ h x => (pullback_eq (fun s => (preimage_pullLower_black id id hJ h s).symm) x).symm)

/-- A map that fixes the points of the upper half circle fixes the sets. -/
theorem pull_of_fixed {g : ℝ → ℝ} (h : ∀ x : Point standard.oriented, g x = x) (s : Half) :
    pull standard.oriented g s = s := Set.ext fun x => by
  show g x ∈ points s ↔ x ∈ (show Set (Point standard.oriented) from s)
  rw [h]
  exact Subtype.val_injective.mem_set_image

/-- It is a vacuum sector. -/
theorem isVacuum_vacuum : vacuum.IsVacuum := by
  have hm : ∀ x : Point standard.oriented, lowerMap id id x = x := fun x => by
    have h₁ : (-1 : ℝ) < x := x.2.1
    have h₂ : (x : ℝ) < 1 := x.2.2
    rw [lowerMap, if_neg (not_lt.2 h₁.le), if_neg (not_lt.2 h₂.le)]
  refine ⟨Diagonal.standard Half, LinearIsometryEquiv.refl ℂ _, fun x v => ?_, fun y v => ?_⟩
  · have h : pullHom (pullLower id id standard) x = x := (congrArg (fun r => pullback r x)
      (funext fun s => pull_of_fixed (fun x => (congrArg (lowerMap id id) (one_mul _)).trans (hm x))
        s)).trans (pullback_id x)
    exact congrArg (fun z : (alg Half).Elements => toOp z v) h.symm
  · have h : ∀ s : Half, preimage standard.flip.oriented (pullLower id id standard.reverse s) = s :=
      fun s => (preimage_pull standard.flip.oriented
        (g := fun x => lowerMap id id (standard.reverse.sign * x)) (g' := fun x => x)
        (fun x => (congrArg (lowerMap id id) ((standard.reverse.sign_mul_sign_mul _).trans
          (one_mul _))).trans (hm x)) s).trans (pull_of_fixed (fun _ => rfl) s)
    exact congrArg (fun z : (alg Half).Elements => toOp z v)
      ((pullback_id y).symm.trans (pullback_eq (fun s => (h s).symm) y))

/-- The set that the gluing interval sees on the first vacuum sector. -/
def glueFirst (s : Half) : Index gluingInterval :=
  preimage toGluingBlack (pull gluingBlack (blackMap id) s)

/-- The set that the gluing interval sees on the second vacuum sector. -/
def glueSecond (s : Half) : Index gluingInterval :=
  preimage toGluingWhite (pull gluingWhite (whiteMap id) s)

/-- The horizontal fusion of the vacuum sector with itself: the functions of two sets that agree
along the gluing interval. -/
def gluing : Sector.Gluing vacuum vacuum where
  std := Diagonal.standard (Index gluingInterval)
  product := Diagonal.fusion (p := glueFirst) (q := glueSecond)
    (l := pullHom (pullLower id id standard.leftPart))
    (r := (pullHom (pullLower id id standard.rightPart.reverse)).comp
      (pullHom (preimage standard.rightPart.flip.oriented)))
    (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
    (fun y v => congrArg (fun z : (alg Half).Elements => toOp z v)
      (pullback_eq (r := preimage toGluingBlack) (t := glueFirst) (fun _ => rfl) y).symm)
    (fun y v => congrArg (fun z : (alg Half).Elements => toOp z v)
      (pullback_eq (r := preimage toGluingWhite) (t := glueSecond) (fun _ => rfl) y).symm)
    fun _ _ => rfl

/-- The sets of the two parts of the upper half circle that two sets see which agree along the
gluing interval. -/
def pairOfFibre (c : Fibre glueFirst glueSecond) : Pair standard :=
  (pullLower id id standard.leftPart c.1.1, pullLower id id standard.rightPart c.1.2)

/-- A set of points as a set of points of the upper half circle. -/
def extend {J : Interval} (s : Index J) : Half :=
  ({x | (x : ℝ) ∈ points s} : Set (Point standard.oriented))

/-- The points of the extended set are those of the set that lie between `-1` and `1`. -/
theorem mem_points_extend {J : Interval} {s : Index J} {x : ℝ} :
    x ∈ points (extend s) ↔ (-1 < x ∧ x < 1) ∧ x ∈ points s :=
  ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩

/-- The map of the lower half circle fixes the upper one. -/
theorem lowerMap_id_self {x : ℝ} (h₁ : -1 < x) (h₂ : x < 1) : lowerMap id id x = x := by
  rw [lowerMap, if_neg (not_lt.2 h₁.le), if_neg (not_lt.2 h₂.le)]

/-- The set is seen again by its interval. -/
theorem pullLower_extend {I : BiInterval} (hI : I.positive = true) (h₁ : -1 ≤ I.lo) (h₂ : I.hi ≤ 1)
    (s : Index I.oriented) : pullLower id id I (extend s) = s := by
  have hs : I.sign = 1 := if_pos hI
  refine Set.ext fun x => ?_
  have hx₁ : -1 < (x : ℝ) := (h₁.trans_eq (if_pos hI).symm).trans_lt x.2.1
  have hx₂ : (x : ℝ) < 1 := x.2.2.trans_le ((if_pos hI).trans_le h₂)
  show lowerMap id id (I.sign * x) ∈ points (extend s) ↔ x ∈ (show Set (Point I.oriented) from s)
  rw [hs, one_mul, lowerMap_id_self hx₁ hx₂, mem_points_extend,
    and_iff_right (show -1 < (x : ℝ) ∧ (x : ℝ) < 1 from ⟨hx₁, hx₂⟩)]
  exact Subtype.val_injective.mem_set_image

/-- All pairs of sets arise. -/
theorem pairOfFibre_surjective : Function.Surjective pairOfFibre := by
  rintro ⟨s, t⟩
  have h : glueFirst (extend s) = glueSecond (extend t) := by
    refine Set.ext fun x => ?_
    have h₁ : (-2 / 3 : ℝ) < x := x.2.1
    have h₂ : (x : ℝ) < 2 / 3 := x.2.2
    refine iff_of_false (fun h => ?_) fun h => ?_
    · obtain ⟨y, -, hy⟩ := (mem_points_extend.1 h).2
      have h₃ : (y : ℝ) < 1 / 3 := y.2.2
      have h₄ : (y : ℝ) = blackMap id (1 - x) := hy
      rw [blackMap, id] at h₄
      split_ifs at h₄ <;> linarith
    · obtain ⟨y, -, hy⟩ := (mem_points_extend.1 h).2
      have h₃ : -(1 / 3) < (y : ℝ) := y.2.1
      have h₄ : (y : ℝ) = whiteMap id (x + -1) := hy
      rw [whiteMap, id] at h₄
      split_ifs at h₄ <;> linarith
  exact ⟨⟨(extend s, extend t), h⟩, Prod.ext
    (pullLower_extend rfl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num) s)
    (pullLower_extend rfl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl t)⟩

/-- Functions on two sets are generated by those on one of them. -/
theorem isGeneratedBy_prod {ι κ : Type} [DecidableEq ι] [DecidableEq κ] :
    (alg (ι × κ)).alg.IsGeneratedBy (Set.range (fun x => (pullHom (Prod.fst : ι × κ → ι) x).1) ∪
      Set.range fun y => (pullHom (Prod.snd : ι × κ → κ) y).1) := by
  refine ⟨?_, fun Q hQ x hx => ?_⟩
  · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    exacts [(pullHom Prod.fst x).2, (pullHom Prod.snd y).2]
  rw [← Q.commutant_commutant]
  refine VonNeumannAlgebra.mem_commutant_iff.2 fun z hz => ?_
  refine DiagonalOperators.mul_comm_of_mem_diagonal
    (DiagonalOperators.mem_diagonal_iff_commute.2 fun c => ?_) hx
  obtain ⟨u, hu⟩ := exists_indicator c.1
  obtain ⟨v, hv⟩ := exists_indicator c.2
  refine VonNeumannAlgebra.mem_commutant_iff.1 hz _ ?_
  have h : DiagonalOperators.coordProj (ι × κ) c =
      (pullHom (Prod.fst : ι × κ → ι) u).1 * (pullHom (Prod.snd : ι × κ → κ) v).1 := by
    refine DiagonalOperators.ext_single fun d => ?_
    show _ = toOp (pullHom Prod.fst u) (toOp (pullHom Prod.snd v) _)
    rw [toOp_single, map_smul, toOp_single, entry_pullHom, entry_pullHom, hu, hv,
      DiagonalOperators.coordProj_apply]
    rcases eq_or_ne d c with rfl | hd
    · rw [lp.single_apply_self, if_pos rfl, if_pos rfl, one_smul, one_smul]
    · rw [lp.single_apply_ne _ _ _ hd.symm, zero_smul]
      by_cases h₁ : d.1 = c.1
      · rw [if_neg fun h₂ => hd (Prod.ext h₁ h₂), zero_smul]
      · rw [if_neg h₁, zero_smul, smul_zero]
  exact h ▸ mul_mem (hQ (Or.inl ⟨u, rfl⟩)) (hQ (Or.inr ⟨v, rfl⟩))

/-- **The fused defect is the fusion of the identity defect with itself.** -/
def fusion :
    BicolouredNet.Fusion (BicolouredNet.identity net) (BicolouredNet.identity net) fused where
  left I := pullHom Prod.fst
  right I := pullHom Prod.snd
  left_natural f f' h x := by
    obtain rfl := eq_contLeft h
    exact (pullback_eq (r := preimage (contLeft f).oriented) (s := Prod.fst)
      (fun _ => rfl) x).symm.trans (pullback_eq (r := Prod.fst) (s := pairMap f) (fun _ => rfl) x)
  right_natural f f' h x := by
    obtain rfl := eq_contRight h
    exact (pullback_eq (r := preimage (contRight f).oriented) (s := Prod.snd)
      (fun _ => rfl) x).symm.trans (pullback_eq (r := Prod.snd) (s := pairMap f) (fun _ => rfl) x)
  left_white g g' h x := by
    obtain rfl : g' = FieldTheoryResults.ConformalNets.FusionAxioms.inLeftPart g :=
      WhiteEmb.ext (funext fun x => Subtype.ext (h x))
    exact (pullback_eq (s := Prod.fst) (t := pairWhite g) (fun _ => rfl) x).symm
  right_black g g' h x := by
    obtain rfl : g' = FieldTheoryResults.ConformalNets.FusionAxioms.inRightPart g :=
      BlackEmb.ext (funext fun x => Subtype.ext (h x))
    exact (pullback_eq (s := Prod.snd) (t := pairBlack g) (fun _ => rfl) x).symm
  generate I := isGeneratedBy_prod
  realised := by
    refine ⟨vacuum, vacuum, isVacuum_vacuum, isVacuum_vacuum, gluing,
      (alg (Fibre glueFirst glueSecond)).alg.toStarSubalgebra.subtype.comp
        (pullHom pairOfFibre).toStarAlgHom, ?_, (pullHom pairOfFibre).isNormal,
      fun x ξ ξ' η h => ?_, fun y ξ η => ?_⟩
    · exact Subtype.val_injective.comp (pullback_injective pairOfFibre_surjective)
    · refine Eq.trans ?_ (gluing.product.left_tmul x ξ ξ' η h)
      exact congrArg (fun z : (alg (Fibre glueFirst glueSecond)).Elements => toOp z _)
        ((pullback_eq (r := Prod.fst) (s := pairOfFibre) (fun _ => rfl) x).symm.trans
          (pullback_eq (r := pullLower id id standard.leftPart) (fun _ => rfl) x))
    · refine Eq.trans ?_ (toOp_pullHom_pair (pullHom (pullLower id id standard.rightPart) y) _ η)
      exact congrArg (fun z : (alg (Fibre glueFirst glueSecond)).Elements => toOp z _)
        ((pullback_eq (r := Prod.snd) (s := pairOfFibre) (fun _ => rfl) y).symm.trans
          (pullback_eq (r := pullLower id id standard.rightPart) (fun _ => rfl) y))

end Sectors

end FurtherNotions.Subsets

end
