/-
The triangle identity fixes how unit and counit correspond.
-/
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.Dual.DefectIsoTransport
import Canon.Lemmas.ConformalNet.FusedHalves
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantNet
import Canon.Lemmas.FurtherNotions.ConformalNets.PointAdjunction

/-!
# The triangle identities for defects of functions

Let `F` and `G` be defects of functions. On a counit some functions of `F` act as functions of `G`
do, and on a unit functions of `G` act as functions of `F` do. If unit and counit satisfy a triangle
identity, the two correspondences are inverse to each other. So unit and counit of an adjunction no
longer satisfy it when the maps of `G` and `F` into their composite are changed by a permutation of
the points of the composite.

## Main results

* `FurtherNotions.ConformalNets.eq_of_satisfiesTriangle`,
  `FurtherNotions.ConformalNets.eq_of_satisfiesTriangle'`: the two correspondences.
* `FurtherNotions.ConformalNets.eq_one_of_satisfiesTriangle`: the maps changed by a permutation.
* `FurtherNotions.ConformalNets.exists_fusion_not_satisfiesTriangle`: an example.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.Sector
open ConformalNet.BiInterval (standard isUpper_standard isLower_standard_reverse isUpper_leftPart
  isUpper_rightPart isLower_leftPart isLower_rightPart)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net}

section Horizontal

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}
  {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁}
  {K : Sector D₂ E₂} {L : Sector F₁ F₂}

/-- Operators of a unitarily equivalent space are equal when they are so after transport. -/
theorem eq_of_conj {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (U : V ≃ₗᵢ[ℂ] W) {T T' : W →L[ℂ] W}
    (h : (U.symm.toContinuousLinearEquiv : W →L[ℂ] V) ∘L T ∘L
        (U.toContinuousLinearEquiv : V →L[ℂ] W) =
      (U.symm.toContinuousLinearEquiv : W →L[ℂ] V) ∘L T' ∘L
        (U.toContinuousLinearEquiv : V →L[ℂ] W)) : T = T' := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := U.surjective v
  exact U.symm.injective (congrArg (fun S : V →L[ℂ] V => S v) h)

/-- Elements that act alike from above on the first factor do so on a horizontal fusion. -/
theorem upper_left_congr (h : IsHorizontalFusion φ ψ H K L)
    {x x' : (D₁.alg standard.leftPart).Elements}
    (hx : H.upper _ isUpper_leftPart x = H.upper _ isUpper_leftPart x') :
    L.upper _ isUpper_standard (φ.left _ x) = L.upper _ isUpper_standard (φ.left _ x') := by
  obtain ⟨G, U, h₁, -, -, -⟩ := h.hasFusedHalves
  exact eq_of_conj U (G.actsOnFirst_unique (upper_comp_mem_boundedVectors G x) (h₁ x)
    (hx ▸ h₁ x'))

/-- If an element acts from above on the first factor as another one does from below, it does so on
a horizontal fusion. -/
theorem upper_left_eq_lower (h : IsHorizontalFusion φ ψ H K L)
    {x : (D₁.alg standard.leftPart).Elements} {x' : (E₁.alg standard.reverse.leftPart).Elements}
    (hx : H.upper _ isUpper_leftPart x = H.lower _ isLower_leftPart x') :
    L.upper _ isUpper_standard (φ.left _ x) =
      L.lower _ isLower_standard_reverse (ψ.left _ x') := by
  obtain ⟨G, U, h₁, -, h₃, -⟩ := h.hasFusedHalves
  exact eq_of_conj U (G.actsOnFirst_unique (upper_comp_mem_boundedVectors G x) (h₁ x)
    (hx ▸ h₃ x'))

/-- The same for the second factor. -/
theorem upper_right_eq_lower (h : IsHorizontalFusion φ ψ H K L)
    {y : (D₂.alg standard.rightPart).Elements} {y' : (E₂.alg standard.reverse.rightPart).Elements}
    (hy : K.upper _ isUpper_rightPart y = K.lower _ isLower_rightPart y') :
    L.upper _ isUpper_standard (φ.right _ y) =
      L.lower _ isLower_standard_reverse (ψ.right _ y') := by
  obtain ⟨G, U, -, h₂, -, h₄⟩ := h.hasFusedHalves
  exact eq_of_conj U (G.actsOnSecond_unique (h₂ y) (hy ▸ h₄ y'))

/-- Elements that act alike from below on the second factor do so on a horizontal fusion. -/
theorem lower_right_congr (h : IsHorizontalFusion φ ψ H K L)
    {y y' : (E₂.alg standard.reverse.rightPart).Elements}
    (hy : K.lower _ isLower_rightPart y = K.lower _ isLower_rightPart y') :
    L.lower _ isLower_standard_reverse (ψ.right _ y) =
      L.lower _ isLower_standard_reverse (ψ.right _ y') := by
  obtain ⟨G, U, -, -, -, h₄⟩ := h.hasFusedHalves
  exact eq_of_conj U (G.actsOnSecond_unique (h₄ y) (hy ▸ h₄ y'))

/-- An operator of the lower half left over preserves the bounded vectors. -/
theorem lower_comp_mem_boundedVectors (G : Gluing H K)
    (x : (E₁.alg standard.reverse.leftPart).Elements) (ξ : G.std.boundedVectors H.firstBimodule) :
    H.lower _ isLower_leftPart x ∘L (ξ.1 : G.std.space →L[ℂ] H.space) ∈
      G.std.boundedVectors H.firstBimodule :=
  (G.std.boundedVectorsComp (X := H.firstBimodule) (X' := H.firstBimodule)
    (H.lower _ isLower_leftPart x) (fun y => (H.black_lower_comm isBlack_gluingBlack
      isLower_leftPart (show (1 / 3 : ℝ) ≤ 2 - 5 / 3 by norm_num) (B.map toGluingBlack y) x).symm)
    ξ).2

/-- Elements that act alike from below on the first factor do so on a horizontal fusion. -/
theorem lower_left_congr (h : IsHorizontalFusion φ ψ H K L)
    {x x' : (E₁.alg standard.reverse.leftPart).Elements}
    (hx : H.lower _ isLower_leftPart x = H.lower _ isLower_leftPart x') :
    L.lower _ isLower_standard_reverse (ψ.left _ x) =
      L.lower _ isLower_standard_reverse (ψ.left _ x') := by
  obtain ⟨G, U, -, -, h₃, -⟩ := h.hasFusedHalves
  exact eq_of_conj U (G.actsOnFirst_unique (lower_comp_mem_boundedVectors G x) (h₃ x)
    (hx ▸ h₃ x'))

/-- Elements that act alike from above on the second factor do so on a horizontal fusion. -/
theorem upper_right_congr (h : IsHorizontalFusion φ ψ H K L)
    {y y' : (D₂.alg standard.rightPart).Elements}
    (hy : K.upper _ isUpper_rightPart y = K.upper _ isUpper_rightPart y') :
    L.upper _ isUpper_standard (φ.right _ y) = L.upper _ isUpper_standard (φ.right _ y') := by
  obtain ⟨G, U, -, h₂, -, -⟩ := h.hasFusedHalves
  exact eq_of_conj U (G.actsOnSecond_unique (h₂ y) (hy ▸ h₂ y'))

end Horizontal

section Vertical

variable {M N P : VonNeumannAlgCat.{0}} {S : StandardForm N.alg} {X : Bimodule M.alg N.alg}
  {Y : Bimodule N.alg P.alg} (F : RelativeTensorProduct S X Y)

include F in
/-- A central element passes through a fusion. -/
theorem tmul_central {n : N.Elements} (hn : ∀ y, Commute n y) (ξ ξ' : S.boundedVectors X)
    (h : ξ'.1 = (X.right n).unop ∘L ξ.1) (η : Y.space) :
    F.tmul ξ' η = F.tmul ξ (Y.left n η) :=
  F.tmul_balanced ξ ξ' n η <| h.trans <| by
    rw [← StandardForm.mem_boundedVectors.1 ξ.2 n, S.right_of_mem_center n
      (mem_commutant_iff.2 fun g hg => congrArg Subtype.val (hn ⟨g, hg⟩).eq.symm)]

/-- An element from above passes through the middle of a fusion to one from below. -/
theorem left_eq_right {x : M.Elements} {n₁ n₂ n₃ : N.Elements} {y : P.Elements}
    (c₁ : ∀ z, Commute n₁ z) (c₂ : ∀ z, Commute n₂ z) (c₃ : ∀ z, Commute n₃ z)
    (hx : X.left x = (X.right n₁).unop) (h₁₂ : Y.left n₁ = Y.left n₂)
    (h₂₃ : (X.right n₂).unop = (X.right n₃).unop) (hy : Y.left n₃ = (Y.right y).unop) :
    F.toBimodule.left x = (F.toBimodule.right y).unop := by
  refine F.ext_tmul fun ξ η => ?_
  have hmem : ∀ {n : N.Elements}, (∀ z, Commute n z) →
      (X.right n).unop ∘L ξ.1 ∈ S.boundedVectors X := fun {n} hn =>
    StandardForm.mem_boundedVectors.2 fun y => by
      rw [ContinuousLinearMap.comp_assoc, StandardForm.mem_boundedVectors.1 ξ.2 y,
        ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc]
      refine congrArg (· ∘L ξ.1) ?_
      have h := congrArg (fun z => (X.right z).unop) (hn y).eq
      simp only [map_mul, MulOpposite.unop_mul] at h
      exact h.symm
  rw [F.left_tmul x ξ ⟨_, hmem c₁⟩ η (congrArg (· ∘L ξ.1) hx.symm), tmul_central F c₁ ξ _ rfl,
    h₁₂, ← tmul_central F c₂ ξ ⟨_, hmem c₂⟩ rfl, F.tmul_right, ← hy]
  exact tmul_central F c₃ ξ ⟨_, hmem c₂⟩ (congrArg (· ∘L ξ.1) h₂₃) η

end Vertical

section Triangle

variable {F : BicolouredNet A B} {G : BicolouredNet B A} {FG : BicolouredNet A A}
  {GF : BicolouredNet B B} {φ : BicolouredNet.Fusion F G FG} {ψ : BicolouredNet.Fusion G F GF}
  {η : Sector (BicolouredNet.identity B) GF} {ε : Sector FG (BicolouredNet.identity A)}

/-- On a vacuum sector of a commutative defect the elements that all intervals have in common act
alike from above and from below. -/
theorem upper_eq_lower_of_isVacuum {H : Sector F F} (hH : H.IsVacuum)
    {x : ∀ I, (F.alg I).Elements} (hF : ∀ u, Commute (x standard) u)
    (hx : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), F.map f (x I) = x J) :
    H.upper _ isUpper_standard (x _) = H.lower _ isLower_standard_reverse (x _) := by
  have h := hH.right_eq_left hF
  rw [toBimodule_right, hx] at h
  exact h.symm

/-- The same for the left parts of the two halves. -/
theorem upper_leftPart_eq_lower {H : Sector F F} (hH : H.IsVacuum)
    {x : ∀ I, (F.alg I).Elements} (hF : ∀ u, Commute (x standard) u)
    (hx : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), F.map f (x I) = x J) :
    H.upper _ isUpper_leftPart (x _) = H.lower _ isLower_leftPart (x _) := by
  rw [← H.upper_incl isUpper_leftPart isUpper_standard le_rfl
      (by norm_num [standard, BiInterval.leftPart]), hx,
    ← H.lower_incl isLower_leftPart isLower_standard_reverse le_rfl
      (by norm_num [standard, BiInterval.leftPart, BiInterval.reverse]), hx]
  exact upper_eq_lower_of_isVacuum hH hF hx

/-- The same for the right parts of the two halves. -/
theorem upper_rightPart_eq_lower {H : Sector F F} (hH : H.IsVacuum)
    {x : ∀ I, (F.alg I).Elements} (hF : ∀ u, Commute (x standard) u)
    (hx : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), F.map f (x I) = x J) :
    H.upper _ isUpper_rightPart (x _) = H.lower _ isLower_rightPart (x _) := by
  rw [← H.upper_incl isUpper_rightPart isUpper_standard
      (by norm_num [standard, BiInterval.rightPart]) le_rfl, hx,
    ← H.lower_incl isLower_rightPart isLower_standard_reverse
      (by norm_num [standard, BiInterval.rightPart, BiInterval.reverse]) le_rfl, hx]
  exact upper_eq_lower_of_isVacuum hH hF hx

/-- Common elements of all intervals stay so in a fusion. -/
theorem map_flip_left {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
    (φ : BicolouredNet.Fusion D E F) (I : BiInterval) {w : ∀ I, (D.alg I).Elements}
    (hw : ∀ I : BiInterval, D.map I.flip (w I) = w I.reverse) :
    F.map I.flip (φ.left I (w I.leftPart)) = φ.left I.reverse (w I.reverse.leftPart) :=
  (φ.left_natural _ _ (BicolouredNet.isLeftContinuation_flip I) _).symm.trans
    (congrArg (φ.left I.reverse) (hw I.leftPart))

/-- Common elements of all intervals stay so in a fusion. -/
theorem map_flip_right {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
    (φ : BicolouredNet.Fusion D E F) (I : BiInterval) {w : ∀ I, (E.alg I).Elements}
    (hw : ∀ I : BiInterval, E.map I.flip (w I) = w I.reverse) :
    F.map I.flip (φ.right I (w I.rightPart)) = φ.right I.reverse (w I.reverse.rightPart) :=
  (φ.right_natural _ _ (BicolouredNet.isRightContinuation_flip I) _).symm.trans
    (congrArg (φ.right I.reverse) (hw I.rightPart))

/-- **The correspondences of counit and unit are inverse to each other.** -/
theorem eq_of_satisfiesTriangle (h : BicolouredNet.SatisfiesTriangle φ ψ η ε)
    (hF : ∀ I (u v : (F.alg I).Elements), Commute u v)
    (hFG : ∀ I (u v : (FG.alg I).Elements), Commute u v)
    {x z : ∀ I, (F.alg I).Elements} {y : ∀ I, (G.alg I).Elements}
    (hx : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), F.map f (x I) = x J)
    (hy : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), G.map f (y I) = y J)
    (hz : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), F.map f (z I) = z J)
    (hε : ε.upper _ isUpper_leftPart (φ.left _ (x _)) =
      ε.upper _ isUpper_leftPart (φ.right _ (y _)))
    (hη : η.lower _ isLower_rightPart (ψ.left _ (y _)) =
      η.lower _ isLower_rightPart (ψ.right _ (z _))) :
    x standard = z standard := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, V, l, r, hass, hH, hU₁, hU₂, hV, hl, hr, hVl⟩ := h
  have c₁ := b.commute_left b.commute_left_right_standard (hFG _ (φ.left standard.leftPart (x _)))
  have c₂ := b.commute_left b.commute_left_right_standard (hFG _ (φ.right standard.leftPart (y _)))
  have c₃ := b.commute_right b.commute_left_right_standard (hF _ (z standard.rightPart))
  have hb₁ : P.map standard.flip (b.left _ (φ.left standard.leftPart (x _))) =
      b.left standard.reverse (φ.left standard.reverse.leftPart (x _)) :=
    map_flip_left b standard fun I => map_flip_left φ I fun _ => hx _
  have hb₂ : P.map standard.flip (b.left _ (φ.right standard.leftPart (y _))) =
      b.left standard.reverse (φ.right standard.reverse.leftPart (y _)) :=
    map_flip_left b standard fun I => map_flip_right φ I fun _ => hy _
  have hb₃ : P.map standard.flip (b.right _ (z standard.rightPart)) =
      b.right standard.reverse (z standard.reverse.rightPart) :=
    map_flip_right b standard fun _ => hz _
  have hd : Y.map standard.flip (d.right _ (z standard.rightPart)) =
      d.right standard.reverse (z standard.reverse.rightPart) :=
    map_flip_right d standard fun _ => hz _
  obtain ⟨hass₁, hass₂, hass₃⟩ := hass standard.reverse
  have hVV : V.toBimodule.left (a.left _ (x _)) = (V.toBimodule.right (d.right _ (z _))).unop := by
    obtain ⟨S, R, W, hWl, hWr⟩ := hV
    have h := left_eq_right R c₁ c₂ c₃ (x := a.left _ (x _)) (y := d.right _ (z _)) ?_ ?_ ?_ ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨v, rfl⟩ := W.surjective v
      exact (hWl _ v).symm.trans ((congrArg (fun T => W (T v)) h).trans (hWr _ v))
    · show U₁.upper _ isUpper_standard _ =
        U₁.lower _ isLower_standard_reverse (α.hom _ (P.map standard.flip _))
      rw [hb₁, hass₁]
      exact upper_left_eq_lower hU₁ (upper_leftPart_eq_lower hH (hF _ _) hx)
    · exact upper_left_congr hU₂ hε
    · show U₁.lower _ isLower_standard_reverse (α.hom _ (P.map standard.flip _)) =
        U₁.lower _ isLower_standard_reverse (α.hom _ (P.map standard.flip _))
      rw [hb₂, hb₃, hass₂, hass₃]
      exact lower_right_congr hU₁ hη
    · show U₂.upper _ isUpper_standard _ =
        U₂.lower _ isLower_standard_reverse (Y.map standard.flip _)
      rw [hd]
      exact upper_right_eq_lower hU₂ (upper_rightPart_eq_lower hH (hF _ _) hz)
  have hll : l.toBimodule.left (d.right _ (z _)) = (l.toBimodule.right (z standard)).unop := by
    obtain ⟨-, -, H₁, U, -, r₁, hH₁, -, -, -, h₂, h₃⟩ := hl
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := U.surjective v
    rw [toBimodule_right, hz]
    refine (h₂ _ v).symm.trans (Eq.trans ?_ (h₃ _ v))
    rw [hz, upper_eq_lower_of_isVacuum hH₁ (hF _ _) hz]
  have hrr : r.toBimodule.left (a.left _ (x _)) = (r.toBimodule.right (z standard)).unop := by
    obtain ⟨S, R, W, hWl, hWr⟩ := hVl
    have c := d.commute_right d.commute_left_right_standard (hF _ (z standard.rightPart))
    have h := left_eq_right R c c c hVV rfl rfl hll
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := W.surjective v
    exact (hWl _ v).symm.trans ((congrArg (fun T => W (T v)) h).trans (hWr _ v))
  obtain ⟨-, -, H₂, U, l₂, -, hH₂, -, -, h₁, -, h₃⟩ := hr
  refine hH₂.left_injective (ContinuousLinearMap.ext fun (v : H₂.space) => U.injective ?_)
  have h := (h₁ (x _) v).trans (congrArg (fun T => T (U v)) hrr)
  rw [hx, toBimodule_right, hz] at h
  refine h.trans ((h₃ (z _) v).symm.trans ?_)
  rw [← upper_eq_lower_of_isVacuum hH₂ (hF _ _) hz]
  rfl

/-- The same for the second triangle identity. -/
theorem eq_of_satisfiesTriangle' (h : BicolouredNet.SatisfiesTriangle' φ ψ η ε)
    (hG : ∀ I (u v : (G.alg I).Elements), Commute u v)
    (hGF : ∀ I (u v : (GF.alg I).Elements), Commute u v)
    {x : ∀ I, (F.alg I).Elements} {y z : ∀ I, (G.alg I).Elements}
    (hx : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), F.map f (x I) = x J)
    (hy : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), G.map f (y I) = y J)
    (hz : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), G.map f (z I) = z J)
    (hε : ε.upper _ isUpper_rightPart (φ.left _ (x _)) =
      ε.upper _ isUpper_rightPart (φ.right _ (y _)))
    (hη : η.lower _ isLower_leftPart (ψ.left _ (z _)) =
      η.lower _ isLower_leftPart (ψ.right _ (x _))) :
    y standard = z standard := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, V, l, r, hass, hH, hU₁, hU₂, hV, hl, hr, hVl⟩ := h
  have c₁ := b.commute_right b.commute_left_right_standard (hG _ (y standard.rightPart))
  have c₂ := b.commute_left b.commute_left_right_standard (hGF _ (ψ.right standard.leftPart (x _)))
  have c₃ := b.commute_left b.commute_left_right_standard (hGF _ (ψ.left standard.leftPart (z _)))
  have hb₁ : P.map standard.flip (b.right _ (y standard.rightPart)) =
      b.right standard.reverse (y standard.reverse.rightPart) :=
    map_flip_right b standard fun _ => hy _
  have hb₂ : P.map standard.flip (b.left _ (ψ.right standard.leftPart (x _))) =
      b.left standard.reverse (ψ.right standard.reverse.leftPart (x _)) :=
    map_flip_left b standard fun I => map_flip_right ψ I fun _ => hx _
  have hb₃ : P.map standard.flip (b.left _ (ψ.left standard.leftPart (z _))) =
      b.left standard.reverse (ψ.left standard.reverse.leftPart (z _)) :=
    map_flip_left b standard fun I => map_flip_left ψ I fun _ => hz _
  have hd : Y.map standard.flip (d.left _ (z standard.leftPart)) =
      d.left standard.reverse (z standard.reverse.leftPart) :=
    map_flip_left d standard fun _ => hz _
  obtain ⟨hass₁, hass₂, hass₃⟩ := hass standard
  have hVV : V.toBimodule.left (a.right _ (y _)) = (V.toBimodule.right (d.left _ (z _))).unop := by
    obtain ⟨S, R, W, hWl, hWr⟩ := hV
    have h := left_eq_right R c₁ c₂ c₃ (x := a.right _ (y _)) (y := d.left _ (z _)) ?_ ?_ ?_ ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨v, rfl⟩ := W.surjective v
      exact (hWl _ v).symm.trans ((congrArg (fun T => W (T v)) h).trans (hWr _ v))
    · show U₁.upper _ isUpper_standard _ =
        U₁.lower _ isLower_standard_reverse (P.map standard.flip _)
      rw [hb₁]
      exact upper_right_eq_lower hU₁ (upper_rightPart_eq_lower hH (hG _ _) hy)
    · show U₂.upper _ isUpper_standard (α.hom _ _) = U₂.upper _ isUpper_standard (α.hom _ _)
      rw [hass₂, hass₃]
      exact upper_right_congr hU₂ hε.symm
    · show U₁.lower _ isLower_standard_reverse (P.map standard.flip _) =
        U₁.lower _ isLower_standard_reverse (P.map standard.flip _)
      rw [hb₂, hb₃]
      exact lower_left_congr hU₁ hη.symm
    · show U₂.upper _ isUpper_standard (α.hom _ _) =
        U₂.lower _ isLower_standard_reverse (Y.map standard.flip _)
      rw [hd, hass₁]
      exact upper_left_eq_lower hU₂ (upper_leftPart_eq_lower hH (hG _ _) hz)
  have hrr : r.toBimodule.left (d.left _ (z _)) = (r.toBimodule.right (z standard)).unop := by
    obtain ⟨-, -, H₁, U, l₁, -, hH₁, -, -, h₁, -, h₃⟩ := hr
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := U.surjective v
    rw [toBimodule_right, hz]
    refine (h₁ _ v).symm.trans (Eq.trans ?_ (h₃ _ v))
    rw [hz, upper_eq_lower_of_isVacuum hH₁ (hG _ _) hz]
  have hll : l.toBimodule.left (a.right _ (y _)) = (l.toBimodule.right (z standard)).unop := by
    obtain ⟨S, R, W, hWl, hWr⟩ := hVl
    have c := d.commute_left d.commute_left_right_standard (hG _ (z standard.leftPart))
    have h := left_eq_right R c c c hVV rfl rfl hrr
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := W.surjective v
    exact (hWl _ v).symm.trans ((congrArg (fun T => W (T v)) h).trans (hWr _ v))
  obtain ⟨-, -, H₂, U, -, r₂, hH₂, -, -, -, h₂, h₃⟩ := hl
  refine hH₂.left_injective (ContinuousLinearMap.ext fun (v : H₂.space) => U.injective ?_)
  have h := (h₂ (y _) v).trans (congrArg (fun T => T (U v)) hll)
  rw [hy, toBimodule_right, hz] at h
  refine h.trans ((h₃ (z _) v).symm.trans ?_)
  rw [← upper_eq_lower_of_isVacuum hH₂ (hG _ _) hz]
  rfl

end Triangle

section Permutation

variable {R : Type} [DecidableEq R]

/-- A permutation of the points that keeps the points of the nets is an automorphism of a defect of
functions. -/
def permuteDefect (a : R → NetPoint A) (b : R → NetPoint B) (ρ : Equiv.Perm R)
    (ha : ∀ r, a (ρ r) = a r) (hb : ∀ r, b (ρ r) = b r) :
    DefectIso (functionDefect a b) (functionDefect a b) where
  hom I := restrictDefect (fun r => functionPoint a b (ρ r)) I
  bijective I := by
    refine ⟨fun x y h => isCoordinates_value.ext fun r => ?_, fun y =>
      ⟨restrictDefect (fun r => functionPoint a b (ρ.symm r)) I y,
        isCoordinates_value.ext fun r => ?_⟩⟩
    · have h := congrArg (SubsetNet.value (ρ.symm r)) h
      have e : ∀ z : ((functionDefect a b).alg I).Elements, SubsetNet.value (ρ.symm r)
          (restrictDefect (fun r => functionPoint a b (ρ r)) I z) = SubsetNet.value r z := fun z =>
        (value_restrictDefect _ I z _).trans
          (congrArg (fun s => SubsetNet.value s z) (ρ.apply_symm_apply r))
      exact (e x).symm.trans (h.trans (e y))
    · exact (value_restrictDefect _ I _ r).trans ((value_restrictDefect _ I y _).trans
        (congrArg (fun s => SubsetNet.value s y) (ρ.symm_apply_apply r)))
  natural f x := restrictDefect_map _ f x
  natural_white g x := restrictDefect_white ha g x
  natural_black g x := restrictDefect_black hb g x

end Permutation

variable {X Y S : Type} [DecidableEq S] {a : X → NetPoint A} (hA : IsPointNet a)
  {b : Y → NetPoint B} (hB : IsPointNet b) (w : S → X) (k : S → Y)

/-- The pairs over one point, with the second component permuted. -/
def permutePairs (τ : Equiv.Perm S) (hw : ∀ s, w (τ s) = w s) : Equiv.Perm (Pairs w) where
  toFun r := ⟨(r.1.1, τ r.1.2), r.2.trans (hw _).symm⟩
  invFun r := ⟨(r.1.1, τ.symm r.1.2), r.2.trans
    ((congrArg w (τ.apply_symm_apply r.1.2).symm).trans (hw _))⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (τ.symm_apply_apply _))
  right_inv _ := Subtype.ext (Prod.ext rfl (τ.apply_symm_apply _))

/-- The composite over the first net with other maps of the two defects into it: the second
component of the pairs is permuted. -/
def permutedPairs {τ : Equiv.Perm S} (hw : ∀ s, w (τ s) = w s) (hk : ∀ s, k (τ s) = k s) :
    BicolouredNet.Fusion (spanDefect b a k w) (spanDefect a b w k)
      (spanDefect b b (fun r : Pairs w => k r.1.1) fun r => k r.1.2) :=
  (fusionPairs (a := b) hA k w).congr (.refl _) (.refl _)
    (permuteDefect _ _ (permutePairs w τ hw) (fun _ => rfl) fun _ => congrArg b (hk _))

/-- **Other maps into the composite.** With the permuted maps the unit and the counit on the
diagonals satisfy either triangle identity only for the identity permutation. -/
theorem eq_one_of_satisfiesTriangle {τ : Equiv.Perm S} (hw : ∀ s, w (τ s) = w s)
    (hk : ∀ s, k (τ s) = k s)
    (h : BicolouredNet.SatisfiesTriangle (fusionPairs (a := a) hB w k)
        (permutedPairs (b := b) hA w k hw hk) (diagonalUnit b w k) (diagonalCounit a w k) ∨
      BicolouredNet.SatisfiesTriangle' (fusionPairs (a := a) hB w k)
        (permutedPairs (b := b) hA w k hw hk) (diagonalUnit b w k) (diagonalCounit a w k)) :
    τ = 1 := by
  refine Equiv.ext fun s => ?_
  obtain ⟨e, he⟩ := isCoordinates_value.exists_eq (fun t : S => if t = s then (1 : ℂ) else 0) 1
    fun t => by split_ifs <;> simp
  obtain ⟨e', he'⟩ := isCoordinates_value.exists_eq
    (fun t : S => if t = τ s then (1 : ℂ) else 0) 1 fun t => by split_ifs <;> simp
  have hε (I : BiInterval) (hI : I.IsUpper) (u : (SubsetNet.alg S).Elements) :
      (diagonalCounit a w k).upper I hI ((fusionPairs (a := a) hB w k).left I u) =
        (diagonalCounit a w k).upper I hI ((fusionPairs (a := a) hB w k).right I u) :=
    multiply_congr fun t => (value_restrictDefect (fun r : Pairs k => spanPoint a b w k r.1.1) _ u
      ⟨(t, t), rfl⟩).trans (value_restrictDefect (fun r : Pairs k => spanPoint b a k w r.1.2) _ u
        ⟨(t, t), rfl⟩).symm
  have hη (I : BiInterval) (hI : I.IsLower) :
      (diagonalUnit b w k).lower I hI ((permutedPairs (b := b) hA w k hw hk).left I e) =
        (diagonalUnit b w k).lower I hI ((permutedPairs (b := b) hA w k hw hk).right I e') := by
    have hσ (t : S) (u : (SubsetNet.alg (Pairs w)).Elements) := value_restrictDefect
      (fun r => functionPoint (fun r : Pairs w => b (k r.1.1)) (fun r => b (k r.1.2))
        (permutePairs w τ hw r)) I u ⟨(t, t), rfl⟩
    refine multiply_congr fun t => (hσ t _).trans (Eq.trans ?_ (hσ t _).symm)
    refine (value_restrictDefect (fun r : Pairs w => spanPoint b a k w r.1.1) _ e _).trans
      (Eq.trans ?_ (value_restrictDefect (fun r : Pairs w => spanPoint a b w k r.1.2) _ e' _).symm)
    refine (he t).trans (Eq.trans ?_ (he' (τ t)).symm)
    simp only [τ.apply_eq_iff_eq]
  have h' : e = e' := h.elim
    (fun h => eq_of_satisfiesTriangle h (fun _ => isCoordinates_value.comm)
      (fun _ => isCoordinates_value.comm) (x := fun _ => e) (z := fun _ => e') (y := fun _ => e)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hε _ _ e) (hη _ _))
    fun h => (eq_of_satisfiesTriangle' h (fun _ => isCoordinates_value.comm)
      (fun _ => isCoordinates_value.comm) (x := fun _ => e') (z := fun _ => e) (y := fun _ => e')
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hε _ _ e') (hη _ _)).symm
  have h1 := he s
  rw [h', he', if_pos rfl] at h1
  by_contra hs
  rw [if_neg fun h => hs h.symm] at h1
  exact zero_ne_one h1

/-- The triangle identities depend on the maps of the two defects into their composite. -/
theorem exists_fusion_not_satisfiesTriangle :
    ∃ (F G : BicolouredNet Net.trivial Net.trivial) (a : BicolouredNet.Adjunction F G)
      (ψ : BicolouredNet.Fusion G F a.compGF),
      ¬ BicolouredNet.SatisfiesTriangle a.fusionFG ψ a.unit a.counit ∧
        ¬ BicolouredNet.SatisfiesTriangle' a.fusionFG ψ a.unit a.counit := by
  have hN := isPointNet_trivialPoint
  exact ⟨_, _, spanAdjunction hN hN (fun _ : Bool => ()) fun _ => (),
    permutedPairs hN _ _ (τ := Equiv.swap true false) (fun _ => rfl) fun _ => rfl,
    not_or.1 fun h => absurd (DFunLike.congr_fun (eq_one_of_satisfiesTriangle hN hN _ _ _ _ h) true)
      (by decide)⟩

end FurtherNotions.ConformalNets
