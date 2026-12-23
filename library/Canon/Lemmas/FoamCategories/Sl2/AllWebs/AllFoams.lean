/-
Every foam in space between two sl2 webs is exactly one 2-morphism.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.FrameCells
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.RepeatedLevels
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Sphere
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Structure
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Universal

/-!
# Foams in space as 2-morphisms

Let `f` and `g` be webs between two sequences of labels. They are drawn in a frame of bricks, with
enough columns on both sides and enough repeated levels above and below. A foam in space from `f` to
`g` is a piece in a disc round the frame that fits into all closed webs in which `f` and `g` are
seen there. It evaluates like a combination of composites of elementary foams, and all combinations
that evaluate like it are the same 2-morphism. So every foam in space is exactly one 2-morphism of
`FoamCat.Sl2.AllWebs m False ℤ`. In particular isotopic foams are the same 2-morphism, as they
evaluate equally.

* `FoamCat.Sl2.AllWebs.pad`, `FoamCat.Sl2.AllWebs.nonempty_pad_iso`: repeated levels.
* `FoamCat.Sl2.AllWebs.IsPiece`, `FoamCat.Sl2.AllWebs.exists_isPiece`: foams in space.
* `FoamCat.Sl2.AllWebs.IsClassOf`: the 2-morphism of a foam in space.
* `FoamCat.Sl2.AllWebs.existsUnique_isClassOf`: **every foam in space is exactly one 2-morphism.**
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open FreeAlgebra (ι)
open MvPolynomial (X)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {h : Level} {u v : List Row} {M k a : ℕ} {U : Set (ℝ × ℝ)} {σ τ : Cell} {P : LocalTerm 2}

/-- The piece `P` in the disc `U` is a foam in space from the web `u` to the web `v` over the level
`h`: with the identity outside the disc it is a foam between any two closed webs in which `u` and
`v` are seen in a frame with `M` columns, `k` of which are on the left of the level. -/
def IsPiece (M k a : ℕ) (U : Set (ℝ × ℝ)) (h : Level) (u v : List Row) (P : LocalTerm 2) : Prop :=
  ∀ H H' : ℤ × ℤ →₀ ℤ, SeenAt M u.length a (k, 0) (height h u) (height h v) H H' →
    ∃ V : FoamBetween (web H) (web H'), P.IsRealizedBy U V

/-- The surfaces of the combination `σ` of elementary foams from the web `u` to the web `v` over
the level `h` evaluate like the piece `P` in the disc `U`, however they are closed off, in all
closed webs in which `u` and `v` are seen in a frame with `M` columns, `k` of which are on the left
of the level. -/
def EvaluatesLike (M k a : ℕ) (U : Set (ℝ × ℝ)) (h : Level) (u v : List Row) (σ : Cell)
    (P : LocalTerm 2) : Prop :=
  ∀ (H H' : ℤ × ℤ →₀ ℤ) (V : FoamBetween (web H) (web H')),
    SeenAt M u.length a (k, 0) (height h u) (height h v) H H' → P.IsRealizedBy U V →
      (place (k, 0) (draw σ), fun A B =>
        oppositeValue (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
          frameValues M u.length H H'

/-- **A combination of foams that evaluates to zero** in a frame, however it is closed off, is a
relation. -/
theorem mem_ideal_of_mem_frameValues (hh : IsFinite h) (huv : u.sum = v.sum)
    (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v)
    (h0 : ∀ H H' : ℤ × ℤ →₀ ℤ, SeenAt M u.length a (k, 0) (height h u) (height h v) H H' →
      (place (k, 0) (draw σ), 0) ∈ frameValues M u.length H H') :
    σ ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) (some h) u v := by
  obtain ⟨θ, φ, -, hφθ, hφ, hx, hvar⟩ := exists_oppositeVars
  refine (mem_ideal_iff_evaluation hσ).2 fun s hs => ?_
  obtain ⟨N, hN⟩ := hh.exists_closure hs
  obtain ⟨N', hN'⟩ := actsBy_draw hφ hx hh hσ
  obtain ⟨N'', hN''⟩ := exists_height_eq (h := h) huv
  obtain ⟨n, hn⟩ : ∃ n, n = N + N' + M + u.length + a + k := ⟨_, rfl⟩
  obtain ⟨H, b, hH, hb, rfl, -⟩ := hN n (by omega)
  obtain ⟨H', hH'⟩ := exists_replaced H hN''
  have hseen : SeenAt M u.length a (k, 0) (height h u) (height h v) (moveHeight (k, 0) H)
      (moveHeight (k, 0) H') := by
    refine ⟨isBounded_moveHeight.2 (natAbs_jump_le b), ⟨0, fun i j hi hi' hj hj' => ?_⟩,
      fun p => ?_⟩
    · rw [moveHeight_apply, hH _ (mem_box.2 (by simp; omega)), zero_add]
      congr 1
      simp [sub_eq_neg_add]
    · rw [moveHeight_add_apply, moveHeight_add_apply, hH']
  have hzero : ∀ w, moveHom φ (draw σ) w b.1 = 0 := fun w => by
    have e : moveHom φ (draw σ) w b.1 = moveHom φ (place (k, 0) (draw σ))
        (fun a => w (movePair (-((k : ℤ), 0)) a)) (familyEquiv (k, 0) H b).1 := by
      refine ((moveHom_place _ _ _ _).trans ?_).symm
      exact congrArg (moveHom φ (draw σ) · b.1) (funext fun a => congrArg w (funext fun x =>
        moveHeight_neg_moveHeight _ _))
    rw [e, moveHom_eq_zero hφθ hφ (frameValues_le (h0 _ _ hseen))]
  classical
  ext t
  have key := hN' n (by omega) H H' hH hH' b.1 hb
    (seen n v.length b.1 fun r => if r = t then 1 else 0) (fun r => if r = t then 1 else 0)
      (fun _ => rfl) b
  rw [hzero, seen, if_pos fun _ _ _ => rfl, hvar] at key
  simpa [Finsupp.linearCombination_apply, Finsupp.sum_ite_eq'] using key.symm

/-- **Foams that evaluate like the same piece** are equal. -/
theorem EvaluatesLike.sub_mem_ideal (hh : IsFinite h) (huv : u.sum = v.sum)
    (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v)
    (hτ : τ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v)
    (hP : IsPiece M k a U h u v P)
    (h₁ : EvaluatesLike M k a U h u v σ P) (h₂ : EvaluatesLike M k a U h u v τ P) :
    σ - τ ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) (some h) u v := by
  refine mem_ideal_of_mem_frameValues (M := M) (k := k) (a := a) hh huv (sub_mem hσ hτ)
    fun H H' hH => ?_
  obtain ⟨V, hV⟩ := hP H H' hH
  have e : place ((k : ℤ), 0) (draw (σ - τ)) =
      place (k, 0) (draw σ) + (-1 : ℤ) • place (k, 0) (draw τ) := by
    rw [map_sub, map_sub, sub_eq_add_neg, neg_one_zsmul]
  exact (congrArg (· ∈ frameValues M u.length H H') (Prod.ext e.symm (by ext; simp))).mp
    (add_mem (h₁ H H' V hH hV) (Submodule.smul_mem _ (-1) (h₂ H H' V hH hV)))

/-! ### Repeated levels -/

variable {m s t t' : ℕ}

/-- The rows `u` with `s` repeated levels above and `t` below. -/
def padRows (s t : ℕ) (u : List Row) : List Row := List.replicate s 0 ++ (u ++ List.replicate t 0)

/-- The heights of a web with repeated levels. -/
theorem height_padRows (i j : ℤ) : height h (padRows s t u) (i, j) = height h u (i, j - s) := by
  have h0 : ∀ n k : ℕ, ((List.replicate n (0 : Row)).drop k).sum = 0 := fun n k => by simp
  simp only [height, padRows, sum_drop_append, h0, List.length_replicate, zero_add, add_zero,
    show j.toNat - s = (j - s).toNat by omega]

/-- Webs with repeated levels are seen at the places where the webs are seen. -/
theorem seenAt_padRows {L : ℕ} {H H' : ℤ × ℤ →₀ ℤ} :
    SeenAt M L a (k, 0) (height h (padRows s t u)) (height h (padRows s t' v)) H H' ↔
      SeenAt M L a (k, s) (height h u) (height h v) H H' := by
  constructor
  · rintro ⟨h₁, ⟨c, h₂⟩, h₃⟩
    refine ⟨h₁, ⟨c, fun i j hi hi' hj hj' => ?_⟩, fun ⟨i, j⟩ => ?_⟩
    · simpa [height_padRows] using h₂ i j hi hi' hj hj'
    · simpa [height_padRows] using h₃ (i, s + j)
  · rintro ⟨h₁, ⟨c, h₂⟩, h₃⟩
    refine ⟨h₁, ⟨c, fun i j hi hi' hj hj' => ?_⟩, fun ⟨i, j⟩ => ?_⟩
    · simpa [height_padRows] using h₂ i j hi hi' hj hj'
    · simpa [height_padRows] using h₃ (i, j - s)

/-- Levels of a sequence of labels can be repeated. -/
theorem wordAct_replicate (x : Option (Labels m)) (n : ℕ) :
    wordAct Row.act (List.replicate n 0) (x.map labelLevel) = x.map labelLevel := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, wordAct_cons, ih]
    rcases x with _ | ℓ
    · rfl
    · refine act_zero fun i => ?_
      have := labelLevel_succ_le ℓ (i - 1)
      rw [sub_add_cancel] at this
      omega

variable {Z : Prop} {R : Type} [CommRing R] {x y : AllWebs m Z R}

/-- The web `f` with `s` repeated levels above and `t` below. -/
def pad (s t : ℕ) (f : x ⟶ y) : x ⟶ y :=
  Bicategory.InducedBicategory.mkHom ⟨padRows s t f.hom.1, wordAct_append_of_eq
    (wordAct_append_of_eq (wordAct_replicate x t) f.hom.2) (wordAct_replicate y s)⟩

/-- Repeated levels are harmless. -/
theorem nonempty_pad_iso (f : x ⟶ y) : Nonempty (pad s t f ≅ f) := by
  obtain ⟨σ, hσ, τ, hτ, -, -, h₁, h₂⟩ := exists_inverse_of_filter_eq Z R (x.map labelLevel)
    (u := padRows s t f.hom.1) (u' := f.hom.1) (by simp [padRows])
  exact ⟨Bicategory.InducedBicategory.isoMk ⟨Hom₂.mk _ σ hσ, Hom₂.mk _ τ hτ,
    Hom₂.mk_eq_mk_iff.2 h₁, Hom₂.mk_eq_mk_iff.2 h₂⟩⟩

/-! ### All foams -/

variable {ℓ ℓ' : Labels m}

/-- Webs between the same labels have the same sum of rows. -/
theorem sum_eq_sum (hx : x = some ℓ) (hy : y = some ℓ') (f g : x ⟶ y) :
    f.hom.1.sum = g.hom.1.sum := by
  subst hx hy
  exact Finsupp.ext fun i => add_left_cancel ((eq_of_wordAct_eq f.hom.2 i).symm.trans
    (eq_of_wordAct_eq g.hom.2 i))

/-- The 2-morphism `η` between two webs over the labels `ℓ` is the class of the foam `P` in space:
the class of a combination of elementary foams that evaluates like `P`. -/
def IsClassOf (M k a : ℕ) (U : Set (ℝ × ℝ)) (ℓ : Labels m) (P : LocalTerm 2)
    {x y : AllWebs m False ℤ} {f g : x ⟶ y} (η : f ⟶ g) : Prop :=
  ∃ σ hσ, Hom₂.mk (relations False) σ hσ = η.hom ∧
    EvaluatesLike M k a U (labelLevel ℓ) f.hom.1 g.hom.1 σ P

/-- A foam in space is at most one 2-morphism. -/
theorem IsClassOf.eq {x y : AllWebs m False ℤ} (hx : x = some ℓ) {f g : x ⟶ y}
    (hfg : f.hom.1.sum = g.hom.1.sum) (hP : IsPiece M k a U (labelLevel ℓ) f.hom.1 g.hom.1 P)
    {η θ : f ⟶ g} (hη : IsClassOf M k a U ℓ P η) (hθ : IsClassOf M k a U ℓ P θ) : η = θ := by
  subst hx
  obtain ⟨σ, hσ, hη, h⟩ := hη
  obtain ⟨τ, hτ, hθ, h'⟩ := hθ
  refine Bicategory.InducedBicategory.hom₂_ext (hη.symm.trans (Eq.trans ?_ hθ))
  exact Hom₂.mk_eq_mk_iff.2 (h.sub_mem_ideal (isFinite_labelLevel ℓ) hfg hσ hτ hP h')

/-- **Every foam in space is a piece** that fits into all closed webs, up to collars that do not
change its matrix. -/
theorem exists_isPiece {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ')
    (f g : x ⟶ y) :
    ∃ N : ℕ, ∀ (k e s t t' a : ℕ) (U : Set (ℝ × ℝ)), N ≤ k → N ≤ e → N ≤ s → N ≤ t →
      f.hom.1.length + t = g.hom.1.length + t' →
        IsLadderDisc (k + m + e) (s + f.hom.1.length + t) a U → ∀ {H H' : ℤ × ℤ →₀ ℤ},
          SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s) (height (labelLevel ℓ) f.hom.1)
            (height (labelLevel ℓ) g.hom.1) H H' → ∀ (P : LocalTerm 2)
              (V : FoamBetween (web H) (web H')), P.IsRealizedBy U V → ∃ S : LocalTerm 2,
                IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1)
                  (padRows s t' g.hom.1) S ∧ ∃ V' : FoamBetween (web H) (web H'),
                    S.IsRealizedBy U V' ∧ V'.colourMatrix 2 = V.colourMatrix 2 := by
  subst hx hy
  obtain ⟨N, hN⟩ := (isWeb_height f.hom.2).1.exists_sameRows (isWeb_height g.hom.2).1
  refine ⟨N, fun k e s t t' a U hk he hs ht hlen hU H H' hH P V hV => ?_⟩
  obtain ⟨hag, hsame⟩ := hN k e s _ a hk he hs (by omega) hH
  obtain ⟨S, hS⟩ := exists_realisations hU H H' P
  obtain ⟨h₁, h₂⟩ := hS H H' V (hsame hH).1 (hsame hH).2 hag hV
  refine ⟨S, fun G G' hG => ?_, h₁⟩
  rw [seenAt_padRows, show (padRows s t f.hom.1).length = s + f.hom.1.length + t by
    simp [padRows, add_assoc]] at hG
  exact h₂ G G' (hsame hG).1 (hsame hG).2 (hN k e s _ a hk he hs (by omega) hG).1

/-- Every foam in space evaluates like a combination of elementary foams that repeats no levels, and
like one that has its degree. The webs `f` and `g` are drawn with `s` repeated levels above and `t`
and `t'` below, between `k` and `e` columns of bricks. -/
theorem exists_evaluatesLike {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ')
    (f g : x ⟶ y) :
    ∃ N : ℕ, ∀ k e : ℕ, N ≤ k → N ≤ e → ∃ M : ℕ, ∀ (s t t' a : ℕ) (U : Set (ℝ × ℝ)),
      M ≤ s → M ≤ t → f.hom.1.length + t = g.hom.1.length + t' →
        IsLadderDisc (k + m + e) (s + f.hom.1.length + t) a U → ∀ P : LocalTerm 2,
          IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1) (padRows s t' g.hom.1) P →
            (∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some (labelLevel ℓ))
                (padRows s t f.hom.1) (padRows s t' g.hom.1), σ ∈ localCells ∧
              EvaluatesLike (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1)
                (padRows s t' g.hom.1) σ P) ∧
            ∀ d : ℤ, (∀ {H H' : ℤ × ℤ →₀ ℤ} {V : FoamBetween (web H) (web H')},
              P.IsRealizedBy U V → V.toDecoratedFoam.IsHomogeneous ∧
                V.toDecoratedFoam.degree 2 = d) →
              ∃ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some (labelLevel ℓ))
                  (padRows s t f.hom.1) (padRows s t' g.hom.1),
                σ ∈ PreCell.homogeneousPart ℤ Gen.degree d ∧
                  EvaluatesLike (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1)
                    (padRows s t' g.hom.1) σ P := by
  subst hx hy
  obtain ⟨N, hN⟩ := (isWeb_height f.hom.2).1.exists_universal (isWeb_height g.hom.2).1
  refine ⟨N, fun k e hk he => ?_⟩
  obtain ⟨M, hM⟩ := hN k e hk he
  refine ⟨M, fun s t t' a U hs ht hlen hU P hP => ?_⟩
  have hL : (padRows s t f.hom.1).length = s + f.hom.1.length + t := by simp [padRows, add_assoc]
  have hlen' : (padRows s t' g.hom.1).length = (padRows s t f.hom.1).length := by
    simp [padRows, hlen]
  rw [← hL] at hU
  obtain ⟨H₁, H₁', hseen, h₁⟩ := hM s (padRows s t f.hom.1).length a U hs (by omega) hU
  rw [← seenAt_padRows (t := t) (t' := t')] at hseen
  obtain ⟨V₁, hV₁⟩ := hP _ _ hseen
  obtain ⟨⟨F, hF⟩, h₂⟩ := h₁ P V₁ hV₁
  have hu := (isWeb_height (pad s t f).hom.2).1.isPlaneWeb
  have hv := (isWeb_height (pad s t' g).hom.2).1.isPlaneWeb
  have hev : ∀ {σ}, (place (k, 0) (draw σ), _) ∈ frameValues _ _ H₁ H₁' → EvaluatesLike (k + m + e)
      k a U (labelLevel ℓ) (padRows s t f.hom.1) (padRows s t' g.hom.1) σ P :=
    fun h H H' V hH hV => h₂ _ h _ _ _ (seenAt_padRows.1 hH) hV
  obtain ⟨σ, hσ, hσ', h⟩ := exists_cell_mem_frameValues hu hv hlen' hseen hF
  refine ⟨⟨σ, hσ, hσ', hev h⟩, fun d hd => ?_⟩
  obtain ⟨hd₁, rfl⟩ := hd hV₁
  obtain ⟨F', hF'⟩ := exists_mem_degreeValues hd₁ hF
  obtain ⟨τ, hτ, -, hdeg, h'⟩ := exists_cell_mem_degreeValues hu hv hlen' hseen hF'
  exact ⟨τ, hτ, hdeg, hev (degreeValues_le_frameValues h')⟩

/-- **Every foam in space is exactly one 2-morphism**, and that has the degree of the foam. The webs
`f` and `g` are drawn with `s` repeated levels above and `t` and `t'` below, between `k` and `e`
columns of bricks. -/
theorem existsUnique_isClassOf {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ')
    (f g : x ⟶ y) :
    ∃ N : ℕ, ∀ k e : ℕ, N ≤ k → N ≤ e → ∃ M : ℕ, ∀ (s t t' a : ℕ) (U : Set (ℝ × ℝ)),
      M ≤ s → M ≤ t → f.hom.1.length + t = g.hom.1.length + t' →
        IsLadderDisc (k + m + e) (s + f.hom.1.length + t) a U → ∀ P : LocalTerm 2,
          IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1) (padRows s t' g.hom.1) P →
            (∃! η : pad s t f ⟶ pad s t' g, IsClassOf (k + m + e) k a U ℓ P η) ∧
              ∀ (η : pad s t f ⟶ pad s t' g) (d : ℤ), IsClassOf (k + m + e) k a U ℓ P η →
                (∀ {H H' : ℤ × ℤ →₀ ℤ} {V : FoamBetween (web H) (web H')}, P.IsRealizedBy U V →
                  V.toDecoratedFoam.IsHomogeneous ∧ V.toDecoratedFoam.degree 2 = d) →
                    η ∈ (grading m False ℤ).deg (pad s t f) (pad s t' g) d := by
  obtain ⟨N, hN⟩ := exists_evaluatesLike hx hy f g
  refine ⟨N, fun k e hk he => ?_⟩
  obtain ⟨M, hM⟩ := hN k e hk he
  refine ⟨M, fun s t t' a U hs ht hlen hU P hP => ?_⟩
  obtain ⟨⟨σ, hσ, -, h⟩, hdeg⟩ := hM s t t' a U hs ht hlen hU P hP
  have heq : ∀ η θ : pad s t f ⟶ pad s t' g, IsClassOf (k + m + e) k a U ℓ P η →
      IsClassOf (k + m + e) k a U ℓ P θ → η = θ := fun η θ hη hθ =>
    hη.eq hx (sum_eq_sum hx hy (pad s t f) (pad s t' g)) hP hθ
  subst hx hy
  refine ⟨⟨⟨Hom₂.mk _ σ hσ⟩, ⟨σ, hσ, rfl, h⟩, fun η hη => heq _ _ hη ⟨σ, hσ, rfl, h⟩⟩,
    fun η d hη hd => ?_⟩
  obtain ⟨τ, hτ, hdeg, h'⟩ := hdeg d hd
  exact mem_deg_iff.2 ⟨τ, hτ, hdeg, congrArg Bicategory.InducedBicategory.Hom₂.hom
    (heq ⟨Hom₂.mk _ τ hτ⟩ η ⟨τ, hτ, rfl, h'⟩ hη)⟩

end FoamCat.Sl2.AllWebs
