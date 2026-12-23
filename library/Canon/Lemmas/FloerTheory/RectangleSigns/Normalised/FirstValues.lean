/-
The values of gluing a disc at the first corner and at the first vertex of a glued rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.FirstSlide
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndSign

/-!
# A disc at the first corner and at the first vertex of a glued rectangle

A disc far below two triangles glued at a long neck is seen in two ways: as a disc glued at the
first corner of the first triangle, and as a disc glued at the first vertex of the rectangle.  Both
give the value of a system of signs on the border made of the blocks of the three pieces.

## Main results

* `FloerTheory.RectangleSigns.exists_incomingValue_eq`: the value at the first corner.
* `FloerTheory.RectangleSigns.exists_vertexValue_eq`: the value at the first vertex.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripTargets StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential IsTriangleStaticPotential
  IsTriangleFraming IsTriangleSignSystem SignFunction incomingField sideShift sideBorder
  movedTarget triangleSpaces spacedStripRealisation spacedStripMap triangleModelMap)
open scoped ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {a' a b m c e : Fin d → ℝ} {S₁ S₂ D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {R : ℝ} {g : StripBorder d} {xg : Fin g.n → ℝ × ℝ} {lg : Fin g.n → (Fin d → ℂ) →L[ℝ] ℝ}

/-- The forms of a disc moved down evaluate at the moved points. -/
theorem sideBorder_Q_eq (hQ : ∀ i, (fun u => g.Q u i) = fun ξ => lg i (ξ (xg i))) (U : ℝ)
    (i : Fin g.n) (u : ℝ × ℝ → Fin d → ℂ) :
    (sideBorder (-1) g U).Q u i = lg i (u ((xg i).1, (xg i).2 + sideShift (-1) U)) :=
  (congrFun (hQ i) _).trans (by simp [HeegaardFloer.stripShift])

/-- An evaluation moved far down is seen within a window. -/
theorem isSeenWithin_belowForms {U w : ℝ} (hx : ∀ i, xg i ∈ strip) (hw : ∀ i, |(xg i).2| ≤ w)
    (hU : w + 4 ≤ U) (i : Fin g.n) : IsSeenWithin (w + 2 * U) (belowForms xg lg U i) :=
  isSeenWithin_of_eq (below_mem_zero (hx i) (hw i) hU).1 (below_mem_zero (hx i) (hw i) hU).2.2
    (lg i) fun _ => rfl

/-- The signs of two values at necks and at the first corner combine. -/
theorem combine_values {σ' σ z x₁ x₂ : ℤ} {gm A A' B : ℕ}
    (h₁ : σ' * ((-1) ^ ((gm + A) * B) * ((-1) ^ (gm * A') * (z * x₁) * x₂)) = 1)
    (h₂ : σ * ((-1) ^ (A * B) * (x₁ * x₂)) = 1) :
    σ' * σ * z = (-1) ^ (gm * (A' + B)) := by
  have hu : (x₁ * x₂) * (x₁ * x₂) = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one
      (show (x₁ * x₂) * (σ * (-1) ^ (A * B)) = 1 by linear_combination h₂) with h | h <;>
      rw [h] <;> norm_num
  have e : (-1 : ℤ) ^ ((gm + A) * B) * (-1) ^ (A * B) * (-1) ^ (gm * A') *
      (-1) ^ (gm * (A' + B)) = 1 := by
    rw [← pow_add, ← pow_add, ← pow_add, show (gm + A) * B + A * B + gm * A' + gm * (A' + B) =
      2 * (gm * A' + gm * B + A * B) by ring, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : ℤ) ^ (gm * (A' + B)) * congrArg₂ (· * ·) h₁ h₂ -
    σ' * σ * z * ((x₁ * x₂) * (x₁ * x₂)) * e - σ' * σ * z * hu

/-- The first triangle with the disc below it has inverses with one bound at all late positions
of the disc. -/
theorem exists_inverse_incoming (ha' : IsGeneric a') (ha : IsGeneric a) (hb : IsGeneric b)
    (hm : IsGeneric m) (hD : IsPotential a' a D) (kD : IsStatic a' a R D)
    (hS₁ : IsTrianglePotential a b m S₁) (k₁ : IsTriangleStaticPotential a b m R S₁)
    (hS₂ : IsTrianglePotential m c e S₂) (k₂ : IsTriangleStaticPotential m c e R S₂)
    (hg : IsModelFraming g D)
    (hQ : ∀ i, (fun u => g.Q u i) = fun ξ => lg i (ξ (xg i))) {f₁ : StripBorder d}
    (hf₁ : IsTriangleFraming f₁ S₁) {ℓ₁ : Fin f₁.n → TriangleW d →L[ℝ] ℝ}
    (hℓ₁ : ∀ i (y : TriangleW d), f₁.Q (rep y) i = ℓ₁ i y) :
    ∃ M₀ U' : ℝ, ∀ U ≥ U', ∃ q : (TriangleW d × (Fin (g.m + f₁.m) → ℝ)) ≃L[ℝ]
      TriangleE d × (Fin (g.n + f₁.n) → ℝ),
      (∀ y, q y = bordered (triangleModelMap d (incomingField D S₁ U))
        (Fin.append (belowVectors hg.1 U) fun j => (triangleSpaces d).tgt ⟨f₁.ψ j, hf₁.1 j⟩)
        (Fin.append (belowForms xg lg U) ℓ₁) ((sideBorder (-1) g U).append f₁).M y) ∧
        ‖q.symm.toContinuousLinearMap‖ ≤ M₀ := by
  obtain ⟨C, L, hin⟩ := FarFloer.Signs.exists_hasInverse_sideField (K := ({()} : Set Unit))
    isCompact_singleton ha hb hm ha' ha (S := fun _ => S₁) (S' := fun _ => D) (fun _ _ => hS₁)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hD)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (fun _ _ => FarFloer.Signs.isJunction_incoming kD k₁) (fun _ _ => hf₁) (fun _ _ => hg)
  obtain ⟨Lp, hpot⟩ := exists_isRectanglePotential_incoming a' a b m c e R
  refine ⟨C, max L Lp, fun U hU => ?_⟩
  have hX := (hpot U ((le_max_right _ _).trans hU) (2 * R + 2) le_rfl D S₁ S₂ hD kD hS₁ k₁ hS₂
    k₂).1
  obtain ⟨-, hψ', ℓ', hℓ', q, hq, hqn⟩ := (hin U ((le_max_left _ _).trans hU) () rfl a' b m
    (by rw [FarFloer.Signs.sideField_neg_one]; exact hX)).2
  rw [FarFloer.Signs.sideField_neg_one] at hq
  have hℓe : ℓ' = Fin.append (belowForms xg lg U) ℓ₁ := funext fun i =>
    ContinuousLinearMap.ext fun y => by
    change Fin (g.n + f₁.n) at i
    rw [hℓ' i y]
    show Fin.append ((sideBorder (-1) g U).Q (rep y)) (f₁.Q (rep y)) i = _
    induction i using Fin.addCases with
    | left i =>
      exact (Fin.append_left _ _ i).trans ((sideBorder_Q_eq hQ U i (rep y)).trans
        (DFunLike.congr_fun (Fin.append_left (belowForms xg lg U) ℓ₁ i).symm y))
    | right i =>
      exact (Fin.append_right _ _ i).trans ((hℓ₁ i y).trans
        (DFunLike.congr_fun (Fin.append_right (belowForms xg lg U) ℓ₁ i).symm y))
  have hψe : (fun j => (triangleSpaces d).tgt ⟨((sideBorder (-1) g U).append f₁).ψ j, hψ' j⟩) =
      Fin.append (belowVectors hg.1 U) fun j => (triangleSpaces d).tgt ⟨f₁.ψ j, hf₁.1 j⟩ :=
    funext fun j => by
    change Fin (g.m + f₁.m) at j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact congrArg (triangleSpaces d).tgt (Subtype.ext (Fin.append_left
        (fun j => movedTarget (-1) U (g.ψ j)) f₁.ψ j))
    | right j =>
      rw [Fin.append_right]
      exact congrArg (triangleSpaces d).tgt (Subtype.ext (Fin.append_right
        (fun j => movedTarget (-1) U (g.ψ j)) f₁.ψ j))
  rw [hℓe, hψe] at hq
  exact ⟨q, hq, hqn⟩

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {τ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn sgn' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
  {f₁ f₂ : StripBorder d}

/-- **The value at the first corner.**  For a late position of the disc and long necks, the
orientations of the rectangle with the disc, of the rectangle and of the disc differ by the sign
of reordering. -/
theorem exists_incomingValue_eq (hτ : IsTriangleSignSystem s τ) (ha' : IsGeneric a')
    (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hn : IsNeckSign a b m c e (τ a b m) (τ m c e)
      (fun T => sgn (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (hn' : IsNeckSign a' b m c e (τ a' b m) (τ m c e)
      (fun T => sgn' (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (hD : IsPotential a' a D) (kD : IsStatic a' a R D) (hS₁ : IsTrianglePotential a b m S₁)
    (k₁ : IsTriangleStaticPotential a b m R S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (k₂ : IsTriangleStaticPotential m c e R S₂) (hg : IsModelFraming g D)
    (hx : ∀ i, xg i ∈ strip) (hQ : ∀ i, (fun u => g.Q u i) = fun ξ => lg i (ξ (xg i)))
    (hf₁ : IsTriangleFraming f₁ S₁) (hf₂ : IsTriangleFraming f₂ S₂)
    {ℓ₁ : Fin f₁.n → TriangleW d →L[ℝ] ℝ} {ℓ₂ : Fin f₂.n → TriangleW d →L[ℝ] ℝ}
    (hℓ₁ : ∀ i, ∀ u : FarFloer.Signs.triangleSectionSubmodule d,
      f₁.Q u i = ℓ₁ i ((triangleSpaces d).emb u))
    (hℓ₂ : ∀ i, ∀ u : FarFloer.Signs.triangleSectionSubmodule d,
      f₂.Q u i = ℓ₂ i ((triangleSpaces d).emb u))
    {w : ℝ} (hw : ∀ i, |(xg i).2| ≤ w) (h₁ : ∀ i, IsSeenWithin w (ℓ₁ i))
    (h₂ : ∀ i, IsSeenWithin w (ℓ₂ i)) :
    ∃ L : ℝ, ∀ U ≥ L, ∀ᶠ T : NeckLength in atTop,
      let P := trianglePatching d T
      let e₁ := fun j => (triangleSpaces d).tgt ⟨f₁.ψ j, hf₁.1 j⟩
      let B₂ := pushBorder P.cutE' P.resW'
        (fun j => (triangleSpaces d).tgt ⟨f₂.ψ j, hf₂.1 j⟩) ℓ₂ f₂.M
      sgn' (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential (T : ℝ) (incomingField D S₁ U) S₂)
          (((pushBorder P.cutE P.resW (belowVectors hg.1 U) (belowForms xg lg U) g.M).append
            (pushBorder P.cutE P.resW e₁ ℓ₁ f₁.M)).append B₂) *
        sgn (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential (T : ℝ) S₁ S₂)
          ((pushBorder P.cutE P.resW e₁ ℓ₁ f₁.M).append B₂) * s a' a D g =
        (-1) ^ (g.m * (f₁.m + f₁.n + (f₂.m + f₂.n))) := by
  obtain ⟨A, hinc⟩ := hτ.incoming a' a b m ha' ha hb hm R D S₁ g f₁ hD kD hS₁ k₁ hg hf₁
  obtain ⟨Lp, hpot⟩ := exists_isRectanglePotential_incoming a' a b m c e R
  refine ⟨max (max A Lp) (max (w + 4) (max R 0)), fun U hU => ?_⟩
  obtain ⟨hUA, hUp, hUw, hU0⟩ : A ≤ U ∧ Lp ≤ U ∧ w + 4 ≤ U ∧ 0 ≤ U :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hU,
      ((le_max_right _ _).trans (le_max_left _ _)).trans hU,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hU,
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hU⟩
  obtain ⟨hX, hXk, -⟩ := hpot U hUp (2 * R + 2) le_rfl D S₁ S₂ hD kD hS₁ k₁ hS₂ k₂
  obtain ⟨hFX, hvX⟩ := hinc U hUA
  rw [← FarFloer.Signs.sideBorder_neg_one] at hFX hvX
  have hℓX : ∀ i, ∀ u : FarFloer.Signs.triangleSectionSubmodule d,
      ((sideBorder (-1) g U).append f₁).Q u i =
        Fin.append (belowForms xg lg U) ℓ₁ i ((triangleSpaces d).emb u) := fun i u => by
    change Fin (g.n + f₁.n) at i
    show Fin.append ((sideBorder (-1) g U).Q u) (f₁.Q u) i = _
    induction i using Fin.addCases with
    | left i =>
      exact (Fin.append_left _ _ i).trans ((sideBorder_Q_eq hQ U i u).trans ((congrArg (lg i)
        (congrFun (FarFloer.Signs.rep_triangleSectionEmb two_lt_four four_ne_top u) _).symm).trans
        (DFunLike.congr_fun (Fin.append_left (belowForms xg lg U) ℓ₁ i).symm
          ((triangleSpaces d).emb u))))
    | right i =>
      exact (Fin.append_right _ _ i).trans ((hℓ₁ i u).trans (DFunLike.congr_fun
        (Fin.append_right (belowForms xg lg U) ℓ₁ i).symm ((triangleSpaces d).emb u)))
  have hseen : ∀ i, IsSeenWithin (w + 2 * U) (Fin.append (belowForms xg lg U) ℓ₁ i) := fun i => by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact isSeenWithin_belowForms hx hw hUw i
    | right i => rw [Fin.append_right]; exact (h₁ i).mono (by linarith)
  have eX : (fun j => (triangleSpaces d).tgt ⟨((sideBorder (-1) g U).append f₁).ψ j, hFX.1 j⟩) =
      Fin.append (belowVectors hg.1 U) fun j => (triangleSpaces d).tgt ⟨f₁.ψ j, hf₁.1 j⟩ :=
    funext fun j => by
    change Fin (g.m + f₁.m) at j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact congrArg (triangleSpaces d).tgt (Subtype.ext (Fin.append_left
        (fun j => movedTarget (-1) U (g.ψ j)) f₁.ψ j))
    | right j =>
      rw [Fin.append_right]
      exact congrArg (triangleSpaces d).tgt (Subtype.ext (Fin.append_right
        (fun j => movedTarget (-1) U (g.ψ j)) f₁.ψ j))
  have N₁ := hn' _ S₂ _ hX hS₂ (isGluedPotential_gluedPotential hX hS₂ hXk
    (k₂.mono (by linarith))) _ f₂ hFX hf₂ _ ℓ₂ (w + 2 * U) hℓX hℓ₂ hseen
    fun i => (h₂ i).mono (by linarith)
  have N₂ := hn S₁ S₂ _ hS₁ hS₂ (isGluedPotential_gluedPotential hS₁ hS₂ k₁ k₂) f₁ f₂ hf₁ hf₂
    ℓ₁ ℓ₂ w hℓ₁ hℓ₂ h₁ h₂
  filter_upwards [N₁, N₂] with T v₁ v₂
  intro P e₁ B₂
  unfold neckValue at v₁ v₂
  rw [eX] at v₁
  replace v₁ := (congrArg (fun Z : RectangleBorder d (neckHeight_le T) =>
      sgn' (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential (T : ℝ) (incomingField D S₁ U) S₂)
        (Z.append B₂) * pieceValue (τ a' b m (incomingField D S₁ U)) (τ m c e S₂)
          ((sideBorder (-1) g U).append f₁) f₂)
    (pushBorder_append P.cutE P.resW (sideBorder (-1) g U) f₁ (belowVectors (g := g) hg.1 U) e₁
      (belowForms xg lg U) ℓ₁)).symm.trans v₁
  rw [pieceValue, hvX, one_mul] at v₁
  rw [pieceValue] at v₂
  exact combine_values (A := f₁.m) (A' := f₁.m + f₁.n) (B := f₂.m + f₂.n) v₁ v₂

/-- **The value at the first vertex.**  A sign at the first vertex is the value of the border of
the rectangle followed by the disc, at arbitrarily late positions of the disc. -/
theorem exists_vertexValue_eq {T : NeckLength} (hT : 2 * R + 2 ≤ (T : ℝ)) {κ : ℤ}
    (hκ : IsVertexSign (-1) (neckHeight_le T) ![a, b, c, e] ![a', b, c, e] a' a (s a' a)
      (sgn (2 * (T : ℝ)) (neckHeight_le T)) (sgn' (2 * (T : ℝ)) (neckHeight_le T)) κ)
    (hD : IsPotential a' a D) (kD : IsStatic a' a R D) (hS₁ : IsTrianglePotential a b m S₁)
    (k₁ : IsTriangleStaticPotential a b m R S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (k₂ : IsTriangleStaticPotential m c e R S₂) (hg : IsModelFraming g D)
    (hx : ∀ i, xg i ∈ strip) (hQ : ∀ i, (fun u => g.Q u i) = fun ξ => lg i (ξ (xg i)))
    {w : ℝ} (hw : ∀ i, |(xg i).2| ≤ w) {f : RectangleBorder d (neckHeight_le T)}
    {xR : Fin f.n → ℝ × ℝ} (hxR : ∀ i, xR i ∈ puncturedStrip ({0, 2 * (T : ℝ)} : Finset ℝ))
    {lR : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ} (hQR : ∀ i, ∀ u, f.Q u i = lR i (rep u (xR i)))
    (hf : f.IsFraming (rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) S₁ S₂)) ⊤ ⊤
      (pointForms d 4 (isSpaced_pair (neckHeight_le T)))) (U₀ : ℝ) :
    ∃ U ≥ U₀, sgn' (2 * (T : ℝ)) (neckHeight_le T)
        (gluedPotential (T : ℝ) (incomingField D S₁ U) S₂)
        (f.append (pushBorder (trianglePatching d T).cutE (trianglePatching d T).resW
          (belowVectors hg.1 U) (belowForms xg lg U) g.M)) *
      pieceValue (sgn (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential (T : ℝ) S₁ S₂))
        (s a' a D) f g = κ := by
  have hT0 : (4 : ℝ) < T := T.2
  have hR := k₁.1
  have hB₀ := isRectanglePotential_gluedPotential k₁ k₂ hT hS₁ hS₂
  obtain ⟨Lp, hpot⟩ := exists_isRectanglePotential_incoming a' a b m c e R
  obtain ⟨cE, KE, -, hKE, hPE⟩ := exists_isPatched_endPatching d 4
    ({0, 2 * (T : ℝ)} : Finset ℝ) (isSpaced_pair (neckHeight_le T)) (zero_le_one (α := ℝ))
  obtain ⟨η, hη, hval⟩ := hκ _ D hB₀ hD f g hf hg
    (fun i => (lR i).comp (pointEval two_lt_four four_ne_top (xR i)))
    (fun i => (lg i).comp (pointEval two_lt_four four_ne_top (xg i))) (fun i u => hQR i u)
    (fun i u => (congrFun (hQ i) _).trans (congrArg (lg i)
      (FarFloer.Signs.rep_spacedStrip_emb two_lt_four four_ne_top u (hx i)).symm)) cE
  obtain ⟨am, ham, Lm, hLm⟩ := exists_isBlock_main (hC := isSpaced_pair (neckHeight_le T))
    two_lt_four four_ne_top f.ψ hxR lR hη
  obtain ⟨as, has, Ls, hLs⟩ := exists_isBlock_strip (C := ({0, 2 * (T : ℝ)} : Finset ℝ))
    (hC := isSpaced_pair (neckHeight_le T)) two_lt_four four_ne_top
    (fun j => (spacedStripRealisation two_lt_four four_ne_top).tgt ⟨g.ψ j, hg.1 j⟩) hx lg hη
  choose Lc hLc using fun j => exists_norm_cutE_main_sub_le
    (hC := isSpaced_pair (neckHeight_le T)) four_ne_top (f.ψ j) ham
  choose Lv hLv using fun j => exists_norm_pushed_movedTarget_sub_le ⟨g.ψ j, hg.1 j⟩ has
  obtain ⟨U, hUv, hU₀, hUp, hUm, hUs, hUK, hUR, hUw, hUc, hUl, hU4, hUF⟩ :=
    (hval.and ((eventually_ge_atTop U₀).and ((eventually_ge_atTop Lp).and
      ((eventually_ge_atTop Lm).and ((eventually_ge_atTop Ls).and
      ((eventually_ge_atTop (KE / η)).and ((eventually_ge_atTop (2 * R)).and
      ((eventually_ge_atTop (max (w + 4) (4 * w))).and
      ((Filter.eventually_all.2 fun j => eventually_ge_atTop (Lc j)).and
      ((Filter.eventually_all.2 fun j => eventually_ge_atTop (Lv j)).and
      ((eventually_ge_atTop (4 : ℝ)).and
      (eventually_isFarBelow ({0, 2 * (T : ℝ)} : Finset ℝ))))))))))))).exists
  obtain ⟨hUw, hU4w⟩ := max_le_iff.1 hUw
  refine ⟨U, hU₀, ?_⟩
  have hB := (hpot U hUp T hT D S₁ S₂ hD kD hS₁ k₁ hS₂ k₂).2.2
  have hpatch : (endPatching d 4 (-1) (isSpaced_pair (neckHeight_le T)) le_rfl hU4
      hUF).IsPatched
      (rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) (incomingField D S₁ U) S₂))
      (rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) S₁ S₂)) (spacedStripMap D)
      cE η := by
    obtain ⟨M, hM⟩ := hD.exists_bound
    have hmul : ∀ v : Fin d → ℂ, ‖Gauge.mulI d v‖ ≤ 1 * ‖v‖ := fun v =>
      (FarFloer.Signs.norm_mulI v).trans_le (one_mul _).ge
    refine (hPE (-1) U U le_rfl hU4 hUF (fun _ => Gauge.mulI d) (fun _ => Gauge.mulI d)
      (fun _ => Gauge.mulI d) _ (gluedPotential (T : ℝ) S₁ S₂) D _ _ _
      (isLeadMap_rectangleModelMap hB) (isLeadMap_rectangleModelMap hB₀)
      (FarFloer.Signs.isModelMap_spacedStripMap hD.contDiffOn.continuousOn hM)
      (fun _ _ v => ⟨hmul v, hmul v, hmul v⟩)
      (fun y _ hy => ⟨rfl, ?_⟩) (fun y _ hy => ⟨rfl, ?_⟩)).mono
      (by rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ hη] at hUK; linarith)
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hy
      unfold gluedPotential
      split_ifs
      · rw [incomingField]
        split_ifs with hi
        · rw [(kD y.1 (y.2 + 2 * U)).2 (by linarith), (k₁.2 y.1 y.2).1 (by linarith)]
        · rfl
      · rfl
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hy
      rw [gluedPotential, if_pos (by linarith), incomingField,
        show moveTime (sideShift (-1) U) y = (y.1, y.2 + 2 * U) by simp [moveTime, sideShift]]
      split_ifs with hi
      · rfl
      · rw [(k₁.2 y.1 y.2).1 (by linarith), (kD y.1 (y.2 + 2 * U)).2 (by linarith)]
  have hQG : ∀ i, ∀ u : RectangleW d (neckHeight_le T),
      belowForms xg lg U i ((trianglePatching d T).resW u) =
        lg i (rep u ((xg i).1, (xg i).2 + sideShift (-1) U)) := fun i u => by
    have hlt : (xg i).2 + sideShift (-1) U + glueShift (T : ℝ) false ∈
        clearSide (T : ℝ) T false := by
      simp [clearSide, glueShift, sideShift]
      linarith [hw i, le_abs_self (xg i).2]
    rw [(trianglePatching_res T).1]
    have := DFunLike.congr_fun (evalForms_cutPatching (isNeckCut_self T)
      (below_mem_zero (hx i) (hw i) hUw).1 hlt (lg i)) u
    simpa [glueShift, belowForms] using this
  exact hUv hU4 hUF _ hB hpatch f.ψ f.Q _ _ _
    (fun i => (lg i).comp (pointEval two_lt_four four_ne_top
      ((xg i).1, (xg i).2 + sideShift (-1) U)))
    ⟨fun _ => trivial, fun _ => trivial, fun i => ⟨xR i, hxR i, lR i, funext fun u => hQR i u⟩,
      fun i u => hQR i u, hLm (-1) U U hUm le_rfl hU4 hUF _ fun j =>
        hLc j (-1) U U (hUc j) le_rfl hU4 hUF⟩
    ⟨hg.1, fun _ => trivial,
      fun i => ⟨_, (moved_mem_puncturedStrip le_rfl hU4 hUF (hx i)
        (by linarith [hw i, hU4w])).1, lg i, funext fun u => hQG i u⟩,
      fun i u => hQG i u,
      hLs (-1) U U hUs le_rfl hU4 hUF _ fun j => hLv j T U (hUl j) hU4 hUF⟩

end FloerTheory.RectangleSigns

end
