/-
Sectors on which the two halves of the circle read the points of a fused defect differently.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.PointFusion

/-!
# Reading the points of a fused defect

The fusion of two defects of functions consists of the functions on a fibre product `R`. Two
permutations `u` and `l` of `R` that keep the points of the outer nets give a sector on `ℓ²(R)`: the
upper half of the circle reads the points after `u` and the lower half after `l`. It is the
horizontal fusion of the vacuum sectors exactly when the two permutations are equal.

## Main definitions

* `FurtherNotions.ConformalNets.reading`: the sector of two permutations.

## Main results

* `FurtherNotions.ConformalNets.isHorizontalFusion_reading_iff`: when it is the horizontal fusion of the
  vacuum sectors.
-/

open VonNeumannAlgebra GroupVonNeumann ConformalNet
open ConformalNet.BiInterval (standard)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {S T Y R : Type}
  [DecidableEq R]

omit [DecidableEq R] in
/-- A fibre product, read after a permutation. -/
theorem IsFibreProduct.comp_perm {j : S → Y} {j' : T → Y} {p : R → S} {q : R → T}
    (h : IsFibreProduct j j' p q) (g : Equiv.Perm R) :
    IsFibreProduct j j' (fun r => p (g r)) fun r => q (g r) where
  comm r := h.comm (g r)
  existsUnique w w' hw := by
    obtain ⟨r, ⟨rfl, rfl⟩, hr⟩ := h.existsUnique w w' hw
    refine ⟨g.symm r, ⟨?_, ?_⟩, fun s hs => g.injective ?_⟩
    · rw [Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]
      exact hr _ hs

omit [DecidableEq R] in
/-- Pairs with the same first component are triples. -/
theorem isFibreProduct_prod (Y S T : Type) :
    IsFibreProduct (Prod.fst : Y × S → Y) (Prod.fst : Y × T → Y)
      (fun r : Y × S × T => (r.1, r.2.1)) fun r => (r.1, r.2.2) where
  comm _ := rfl
  existsUnique w w' h := ⟨(w.1, w.2, w'.2), ⟨rfl, Prod.ext h rfl⟩, fun r hr =>
    Prod.ext (congrArg Prod.fst hr.1 : (r.1, r.2.1).1 = w.1)
      (Prod.ext (congrArg Prod.snd hr.1 : (r.1, r.2.1).2 = w.2)
        (congrArg Prod.snd hr.2 : (r.1, r.2.2).2 = w'.2))⟩

/-- The sector `ℓ²(R)` on which the upper half of the circle reads the points after `u` and the
lower half after `l`. -/
abbrev reading (a : R → NetPoint A) (c : R → NetPoint C) (u l : Equiv.Perm R)
    (ha : ∀ r, a (u r) = a (l r)) (hc : ∀ r, c (u r) = c (l r)) :
    Sector (functionDefect a c) (functionDefect a c) :=
  pointSector (fun r => functionPoint a c (u r)) (fun r => functionPoint a c (l r)) ha hc

variable {d : S → DefectPoint D} (hD : IsPointDefect d) {e : T → DefectPoint E}
  (hE : IsPointDefect e) {b : Y → NetPoint B} (hB : IsPointNet b) {j : S → Y} {j' : T → Y}
  {p : R → S} {q : R → T} (hj : ∀ s, (d s).black = b (j s)) (hj' : ∀ t, (e t).white = b (j' t))
  (hR : IsFibreProduct j j' p q) {a : R → NetPoint A} {c : R → NetPoint C}
  (ha : ∀ r, (d (p r)).white = a r) (hc : ∀ r, (e (q r)).black = c r)

/-- The gluing of the two vacuum sectors, with the points read after a permutation. -/
abbrev readingGluing (g : Equiv.Perm R) :
    Sector.Gluing (pointSector d d (fun _ => rfl) fun _ => rfl)
      (pointSector e e (fun _ => rfl) fun _ => rfl) :=
  pointGluing hB _ _ _ _ hj hj' (hR.comp_perm g)

section Actions

variable {g u l : Equiv.Perm R} (hu : ∀ r, a (u r) = a (l r)) (hl : ∀ r, c (u r) = c (l r))

/-- If the upper half reads the points of the first defect as the gluing does, then that defect acts
on the upper half through the first space. -/
theorem actsOnFirst_upper (h : ∀ r, p (u r) = p (g r))
    (x : (D.alg BiInterval.standard.leftPart).Elements) :
    (readingGluing hB hj hj' hR g).ActsOnFirst
      ((pointSector d d (fun _ => rfl) fun _ => rfl).upper _ BiInterval.isUpper_leftPart x)
      ((reading a c u l hu hl).upper _ BiInterval.isUpper_standard
        ((functionFusion hD hE hB hj hj' hR ha hc).left _ x)) :=
  actsOnFirst_pointGluing hB _ _ _ _ hj hj' (hR.comp_perm g) (fun v w => multiply_apply _ x v w)
    fun v r => (multiply_apply _ _ v r).trans (congrArg (· * v r)
      ((value_restrictDefect (fun r => d (p r)) _ x (u r)).trans
        (congrArg (fun s => (d s).character _ x) (h r))))

/-- If the upper half reads the points of the second defect as the gluing does, then that defect
acts on the upper half through the second space. -/
theorem actsOnSecond_upper (h : ∀ r, q (u r) = q (g r))
    (y : (E.alg BiInterval.standard.rightPart).Elements) :
    (readingGluing hB hj hj' hR g).ActsOnSecond
      ((pointSector e e (fun _ => rfl) fun _ => rfl).upper _ BiInterval.isUpper_rightPart y)
      ((reading a c u l hu hl).upper _ BiInterval.isUpper_standard
        ((functionFusion hD hE hB hj hj' hR ha hc).right _ y)) :=
  actsOnSecond_pointGluing hB _ _ _ _ hj hj' (hR.comp_perm g) (fun v w => multiply_apply _ y v w)
    fun v r => (multiply_apply _ _ v r).trans (congrArg (· * v r)
      ((value_restrictDefect (fun r => e (q r)) _ y (u r)).trans
        (congrArg (fun s => (e s).character _ y) (h r))))

/-- If the lower half reads the points of the first defect as the gluing does, then that defect acts
on the lower half through the first space. -/
theorem actsOnFirst_lower (h : ∀ r, p (l r) = p (g r))
    (x : (D.alg BiInterval.standard.reverse.leftPart).Elements) :
    (readingGluing hB hj hj' hR g).ActsOnFirst
      ((pointSector d d (fun _ => rfl) fun _ => rfl).lower _ BiInterval.isLower_leftPart x)
      ((reading a c u l hu hl).lower _ BiInterval.isLower_standard_reverse
        ((functionFusion hD hE hB hj hj' hR ha hc).left _ x)) :=
  actsOnFirst_pointGluing hB _ _ _ _ hj hj' (hR.comp_perm g) (fun v w => multiply_apply _ x v w)
    fun v r => (multiply_apply _ _ v r).trans (congrArg (· * v r)
      ((value_restrictDefect (fun r => d (p r)) _ x (l r)).trans
        (congrArg (fun s => (d s).character _ x) (h r))))

/-- If the lower half reads the points of the second defect as the gluing does, then that defect
acts on the lower half through the second space. -/
theorem actsOnSecond_lower (h : ∀ r, q (l r) = q (g r))
    (y : (E.alg BiInterval.standard.reverse.rightPart).Elements) :
    (readingGluing hB hj hj' hR g).ActsOnSecond
      ((pointSector e e (fun _ => rfl) fun _ => rfl).lower _ BiInterval.isLower_rightPart y)
      ((reading a c u l hu hl).lower _ BiInterval.isLower_standard_reverse
        ((functionFusion hD hE hB hj hj' hR ha hc).right _ y)) :=
  actsOnSecond_pointGluing hB _ _ _ _ hj hj' (hR.comp_perm g) (fun v w => multiply_apply _ y v w)
    fun v r => (multiply_apply _ _ v r).trans (congrArg (· * v r)
      ((value_restrictDefect (fun r => e (q r)) _ y (l r)).trans
        (congrArg (fun s => (e s).character _ y) (h r))))

end Actions

omit [DecidableEq R] in
/-- Maps along which all functions of an algebra are read alike agree. -/
theorem eq_of_multiply_eq {M : VonNeumannAlgCat.{0}} {χ : S → (M.Elements →⋆ₐ[ℂ] ℂ)}
    (hχ : IsCoordinates χ) {p q : R → S}
    (h : ∀ x, multiply (fun r => χ (p r)) x = multiply (fun r => χ (q r)) x) (r : R) :
    p r = q r := by
  obtain ⟨x, hx⟩ := hχ.exists_eq (fun k => delta (p r) k) 1 fun k =>
    (lp.norm_apply_le_norm two_ne_zero (delta (p r)) k).trans (norm_delta (p r)).le
  by_contra hne
  have h₁ := congrArg (fun T : GroupL2 R →L[ℂ] GroupL2 R => T (delta r) r) (h x)
  simp only [multiply_apply, delta_apply_self, mul_one, hx, delta_apply_ne (Ne.symm hne)] at h₁
  exact one_ne_zero h₁

/-- Multiplications by functions commute. -/
private theorem multiply_comp_comm {M N : VonNeumannAlgCat.{0}} (χ : S → (M.Elements →⋆ₐ[ℂ] ℂ))
    (ω : S → (N.Elements →⋆ₐ[ℂ] ℂ)) (x : M.Elements) (y : N.Elements) :
    multiply χ x ∘L multiply ω y = multiply ω y ∘L multiply χ x :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun s => by
    simp only [ContinuousLinearMap.comp_apply, multiply_apply, mul_left_comm])

/-- An intertwiner followed by an operator that commutes with the action is an intertwiner. -/
private theorem comp_intertwines {V W : Type*} {_ : AddCommMonoid V} {_ : TopologicalSpace V}
    {_ : Module ℂ V} {_ : AddCommMonoid W} {_ : TopologicalSpace W} {_ : Module ℂ W}
    {F Z : W →L[ℂ] W} {X : V →L[ℂ] W} {Q : V →L[ℂ] V} (hX : X ∘L Q = Z ∘L X)
    (hF : F ∘L Z = Z ∘L F) : (F ∘L X) ∘L Q = Z ∘L (F ∘L X) :=
  ContinuousLinearMap.ext fun v =>
    (congrArg F (DFunLike.congr_fun hX v)).trans (DFunLike.congr_fun hF (X v))

/-- The elementary tensors span a dense subspace of a gluing of the vacuum sectors. -/
private theorem dense_tmul
    (G : Sector.Gluing (pointSector d d (fun _ => rfl) fun _ => rfl)
      (pointSector e e (fun _ => rfl) fun _ => rfl)) :
    Dense (Submodule.span ℂ {z | ∃ ξ η, G.product.tmul ξ η = z} : Set G.space) := by
  have key (P : type_of% G.product) :
      Dense (SetLike.coe (Submodule.span ℂ {z | ∃ ξ η, P.tmul ξ η = z})) := by
    refine P.dense_span.mono (SetLike.coe_subset_coe.2 (Submodule.span_mono ?_))
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, p.2, rfl⟩
  exact key G.product

/-- A function of the first defect acts on a gluing of the vacuum sectors in only one way. -/
private theorem eq_of_actsOnFirst
    (G : Sector.Gluing (pointSector d d (fun _ => rfl) fun _ => rfl)
      (pointSector e e (fun _ => rfl) fun _ => rfl))
    {x : (D.alg BiInterval.standard.leftPart).Elements} {V W : G.space →L[ℂ] G.space}
    (h : G.ActsOnFirst
      ((pointSector d d (fun _ => rfl) fun _ => rfl).upper _ BiInterval.isUpper_leftPart x) V)
    (h' : G.ActsOnFirst
      ((pointSector d d (fun _ => rfl) fun _ => rfl).upper _ BiInterval.isUpper_leftPart x) W) :
    V = W := by
  have hd : Dense (Submodule.span ℂ {z | ∃ ξ η, G.product.tmul ξ η = z} : Set G.space) :=
    dense_tmul G
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨ξ, η, rfl⟩
  refine (h ξ ⟨(pointSector d d (fun _ => rfl) fun _ => rfl).upper _
    BiInterval.isUpper_leftPart x ∘L ξ.1, ?_⟩ η rfl).trans (h' ξ _ η rfl).symm
  intro k
  exact comp_intertwines (ξ.2 k) (multiply_comp_comm _ _ _ _)

/-- An operator on the second space acts on a gluing of the vacuum sectors in only one way. -/
private theorem eq_of_actsOnSecond
    (G : Sector.Gluing (pointSector d d (fun _ => rfl) fun _ => rfl)
      (pointSector e e (fun _ => rfl) fun _ => rfl))
    {y : (E.alg BiInterval.standard.rightPart).Elements} {V W : G.space →L[ℂ] G.space}
    (h : G.ActsOnSecond
      ((pointSector e e (fun _ => rfl) fun _ => rfl).upper _ BiInterval.isUpper_rightPart y) V)
    (h' : G.ActsOnSecond
      ((pointSector e e (fun _ => rfl) fun _ => rfl).upper _ BiInterval.isUpper_rightPart y) W) :
    V = W := by
  have hd : Dense (Submodule.span ℂ {z | ∃ ξ η, G.product.tmul ξ η = z} : Set G.space) :=
    dense_tmul G
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨ξ, η, rfl⟩
  exact (h ξ η).trans (h' ξ η).symm

/-- **The sector of two permutations is the horizontal fusion of the vacuum sectors exactly when
they are equal.** -/
theorem isHorizontalFusion_reading_iff {u l : Equiv.Perm R} (hu : ∀ r, a (u r) = a (l r))
    (hl : ∀ r, c (u r) = c (l r)) :
    Sector.IsHorizontalFusion (functionFusion hD hE hB hj hj' hR ha hc)
      (functionFusion hD hE hB hj hj' hR ha hc) (pointSector d d (fun _ => rfl) fun _ => rfl)
      (pointSector e e (fun _ => rfl) fun _ => rfl) (reading a c u l hu hl) ↔ u = l := by
  constructor
  · rintro ⟨G, U, -, -, h₁, h₂, h₃, h₄⟩
    have hp : ∀ r, p (u r) = p (l r) := eq_of_multiply_eq (hD.coordinates standard.leftPart)
      fun x => by
        let y := D.map standard.leftPart.flip x
        have hy : (pointSector d d (fun _ => rfl) fun _ => rfl).lower _
              BiInterval.isLower_leftPart y =
            (pointSector d d (fun _ => rfl) fun _ => rfl).upper _ BiInterval.isUpper_leftPart x :=
          multiply_congr fun s => (d s).natural standard.leftPart.flip x
        have h := eq_of_actsOnFirst G
          (h₁ _ BiInterval.isUpper_standard x) (hy ▸ h₃ _ BiInterval.isLower_standard_reverse y)
        have h' : (reading a c u l hu hl).upper _ BiInterval.isUpper_standard
              ((functionFusion hD hE hB hj hj' hR ha hc).left _ x) =
            (reading a c u l hu hl).lower _ BiInterval.isLower_standard_reverse
              ((functionFusion hD hE hB hj hj' hR ha hc).left _ y) :=
          EquivLike.injective U.symm.conjStarAlgEquiv h
        refine (multiply_congr fun r =>
          (value_restrictDefect (fun r => d (p r)) _ x (u r)).symm).trans (h'.trans ?_)
        exact multiply_congr fun r => (value_restrictDefect (fun r => d (p r)) _ y (l r)).trans
          ((d (p (l r))).natural standard.leftPart.flip x)
    have hq : ∀ r, q (u r) = q (l r) := eq_of_multiply_eq (hE.coordinates standard.rightPart)
      fun x => by
        let y := E.map standard.rightPart.flip x
        have hy : (pointSector e e (fun _ => rfl) fun _ => rfl).lower _
              BiInterval.isLower_rightPart y =
            (pointSector e e (fun _ => rfl) fun _ => rfl).upper _ BiInterval.isUpper_rightPart x :=
          multiply_congr fun s => (e s).natural standard.rightPart.flip x
        have h := eq_of_actsOnSecond G (h₂ _ BiInterval.isUpper_standard x)
          (hy ▸ h₄ _ BiInterval.isLower_standard_reverse y)
        have h' : (reading a c u l hu hl).upper _ BiInterval.isUpper_standard
              ((functionFusion hD hE hB hj hj' hR ha hc).right _ x) =
            (reading a c u l hu hl).lower _ BiInterval.isLower_standard_reverse
              ((functionFusion hD hE hB hj hj' hR ha hc).right _ y) :=
          EquivLike.injective U.symm.conjStarAlgEquiv h
        refine (multiply_congr fun r =>
          (value_restrictDefect (fun r => e (q r)) _ x (u r)).symm).trans (h'.trans ?_)
        exact multiply_congr fun r => (value_restrictDefect (fun r => e (q r)) _ y (l r)).trans
          ((e (q (l r))).natural standard.rightPart.flip x)
    exact Equiv.ext fun r => hR.ext _ _ (hp r) (hq r)
  · rintro rfl
    have h : ∀ r, IsFusionPoint (functionFusion hD hE hB hj hj' hR ha hc) (d (p (u r)))
        (e (q (u r))) (functionPoint a c (u r)) := fun r =>
      ⟨fun _ x => value_restrictDefect (fun r => d (p r)) _ x (u r),
        fun _ y => value_restrictDefect (fun r => e (q r)) _ y (u r)⟩
    exact isHorizontalFusion_pointSector hB _ _ _ _ hj hj' (hR.comp_perm u) h h _ _

end FurtherNotions.ConformalNets

end
