/-
Translation invariant prefactorization algebras on the line.
-/
import Canon.FieldTheory.TranslationAction
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Translation invariant prefactorization algebras on the line

When the maps of inclusions of intervals are bijective in degree zero, the value of the whole line
is an associative unital algebra: two elements are multiplied by pulling them back to two half
lines on either side of a point, whichever the point. A smooth action of the translations makes it
act on this algebra by automorphisms, and the derivative of this action is a derivation.

## Main results

* `FurtherTheory.TranslationLine.prod_single`: the product of a family of one element extends it.
* `FurtherTheory.TranslationLine.exists_algebra_derivation`: the algebra with its derivation.
-/

open CategoryTheory TopologicalSpace PrefactorizationAlgebra

noncomputable section

namespace FurtherTheory.TranslationLine

/-- The product of a family of one element is its extension. -/
theorem prod_single {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X]
    (F : PrefactorizationAlgebra R X) (U : Fin 1 → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) (a : ∀ i, (F.obj (U i)).X 0) :
    F.prod U hU h (p := fun _ => 0) (r := 0) (by simp) a = (F.extend (hU 0)).f 0 (a 0) := by
  simp only [PrefactorizationAlgebra.prod]
  have key : ∀ (q : ℤ) (hq : 0 = q) (hq' : 0 + q = 0) (V : Opens X) (hV : V ≤ W)
      (hd : Disjoint (U 0) V),
      F.mul (hU 0) hV hd hq' (a 0) ((F.extend (bot_le : ⊥ ≤ V)).f q
        (((F.obj ⊥).XIsoOfEq hq).hom F.one)) = (F.extend (hU 0)).f 0 (a 0) := by
    intro q hq hq' V hV hd
    subst hq
    rw [F.mul_comm, zero_mul, Int.negOnePow_zero, one_smul]
    have h₁ := F.mul_extend (U' := ⊥) (V' := U 0) bot_le le_rfl hV (hU 0) hd.symm (zero_add 0)
      F.one (a 0)
    rw [F.extend_refl] at h₁
    exact h₁.trans (F.one_mul (hU 0) (a 0))
  exact key _ (by simp) _ _ _ _

/-- The line. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The open half line to the left of `c`. -/
def left (c : ℝ) : Opens Line :=
  ⟨{y | y 0 < c}, isOpen_lt (by fun_prop) continuous_const⟩

/-- The open half line to the right of `c`. -/
def right (c : ℝ) : Opens Line :=
  ⟨{y | c < y 0}, isOpen_lt continuous_const (by fun_prop)⟩

theorem disjoint_left_right {b c : ℝ} (h : b ≤ c) : Disjoint (left b) (right c) := by
  rw [disjoint_iff]
  ext y
  simp only [left, right, Opens.coe_inf, Opens.coe_mk, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hy
  linarith

theorem translateOpens_top (x : Line) : translateOpens x ⊤ = ⊤ := rfl

theorem translateOpens_left (x : Line) (c : ℝ) : translateOpens x (left c) = left (c + x 0) := by
  ext y
  change (y - x) 0 < c ↔ y 0 < c + x 0
  simp only [PiLp.sub_apply]
  constructor <;> intro h <;> linarith

theorem translateOpens_right (x : Line) (c : ℝ) :
    translateOpens x (right c) = right (c + x 0) := by
  ext y
  change c < (y - x) 0 ↔ c + x 0 < y 0
  simp only [PiLp.sub_apply]
  constructor <;> intro h <;> linarith

/-- On the line, a translation invariant prefactorization algebra whose maps of intervals are
bijective in degree zero gives an associative unital algebra on the value of the line, with the
translations acting by automorphisms whose derivative at zero is a derivation. The product is that
of the prefactorization algebra for a pair of opens separated by a point. -/
theorem exists_algebra_derivation (F : PrefactorizationAlgebra.{0} ℝ Line)
    {P : ∀ (U : Opens Line) (p : ℤ), Set ((F.obj U).X p → ℝ)} (τ : F.TranslationAction P)
    (hI : ∀ (U V : Opens Line), Convex ℝ (U : Set Line) → (U : Set Line).Nonempty →
      Convex ℝ (V : Set Line) → ∀ h : U ≤ V, Function.Bijective ((F.extend h).f 0)) :
    ∃ (m : (F.obj ⊤).X 0 →ₗ[ℝ] (F.obj ⊤).X 0 →ₗ[ℝ] (F.obj ⊤).X 0)
      (D : (F.obj ⊤).X 0 →ₗ[ℝ] (F.obj ⊤).X 0) (e : (F.obj ⊤).X 0),
      (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a, m e a = a ∧ m a e = a) ∧
      (∀ (c : ℝ) (U V : Opens Line) (hU : U ≤ left c) (hV : V ≤ right c)
        (a : (F.obj U).X 0) (b : (F.obj V).X 0),
        F.mul (le_top : U ≤ ⊤) (le_top : V ≤ ⊤)
            ((disjoint_left_right le_rfl).mono hU hV) (add_zero 0) a b =
          m ((F.extend le_top).f 0 a) ((F.extend le_top).f 0 b)) ∧
      (∀ a b, D (m a b) = m (D a) b + m a (D b)) ∧ D e = 0 ∧
      (∀ (x : Line) (a b : (F.obj ⊤).X 0), (τ.translate (translateOpens_top x)).f 0 (m a b) =
          m ((τ.translate (translateOpens_top x)).f 0 a)
            ((τ.translate (translateOpens_top x)).f 0 b) ∧
        (τ.translate (translateOpens_top x)).f 0 e = e) ∧
      ∀ φ ∈ P ⊤ 0, ∀ a, HasDerivAt
        (fun t : ℝ => φ ((τ.translate (translateOpens_top (t • EuclideanSpace.single 0 1))).f 0 a))
        (φ (D a)) 0 := by
  have hnl : ∀ c, (left c : Set Line).Nonempty := fun c =>
    ⟨(c - 1) • EuclideanSpace.single 0 1, by change _ < c; simp⟩
  have hnr : ∀ c, (right c : Set Line).Nonempty := fun c =>
    ⟨(c + 1) • EuclideanSpace.single 0 1, by change c < _; simp⟩
  have hcl : ∀ c, Convex ℝ (left c : Set Line) := fun c =>
    convex_halfSpace_lt ((EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).toLinearMap.isLinear) c
  have hcr : ∀ c, Convex ℝ (right c : Set Line) := fun c =>
    convex_halfSpace_gt ((EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).toLinearMap.isLinear) c
  have ht : Convex ℝ ((⊤ : Opens Line) : Set Line) := convex_univ
  let L (c : ℝ) := LinearEquiv.ofBijective ((F.extend (le_top : left c ≤ ⊤)).f 0).hom
    (hI _ _ (hcl c) (hnl c) ht le_top)
  let R (c : ℝ) := LinearEquiv.ofBijective ((F.extend (le_top : right c ≤ ⊤)).f 0).hom
    (hI _ _ (hcr c) (hnr c) ht le_top)
  let M (c : ℝ) : (F.obj ⊤).X 0 →ₗ[ℝ] (F.obj ⊤).X 0 →ₗ[ℝ] (F.obj ⊤).X 0 :=
    (F.mul (le_top : left c ≤ ⊤) (le_top : right c ≤ ⊤) (disjoint_left_right le_rfl)
      (add_zero 0)).compl₁₂ (L c).symm.toLinearMap (R c).symm.toLinearMap
  -- pairs of opens separated by a point compute the product at that point
  have hM : ∀ (c : ℝ) (U V : Opens Line) (hU : U ≤ left c) (hV : V ≤ right c)
      (a : (F.obj U).X 0) (b : (F.obj V).X 0),
      F.mul (le_top : U ≤ ⊤) (le_top : V ≤ ⊤) ((disjoint_left_right le_rfl).mono hU hV)
          (add_zero 0) a b =
        M c ((F.extend le_top).f 0 a) ((F.extend le_top).f 0 b) := fun c U V hU hV a b => by
    have ea : (L c).symm ((F.extend le_top).f 0 a) = (F.extend hU).f 0 a :=
      (L c).symm_apply_eq.2 (by rw [← F.extend_trans hU le_top]; rfl)
    have eb : (R c).symm ((F.extend le_top).f 0 b) = (F.extend hV).f 0 b :=
      (R c).symm_apply_eq.2 (by rw [← F.extend_trans hV le_top]; rfl)
    change _ = F.mul _ _ _ _ ((L c).symm _) ((R c).symm _)
    rw [ea, eb, F.mul_extend]
  -- the point does not matter
  have hmono : ∀ b c : ℝ, b ≤ c → M b = M c := fun b c hbc => by
    refine LinearMap.ext fun a => LinearMap.ext fun a' => ?_
    obtain ⟨u, hu⟩ := (L b).surjective a
    obtain ⟨v, hv⟩ := (R c).surjective a'
    have hl : left b ≤ left c := fun y (hy : y 0 < b) => show y 0 < c by linarith
    have hr : right c ≤ right b := fun y (hy : c < y 0) => show b < y 0 by linarith
    rw [← hu, ← hv]
    exact (hM b _ _ le_rfl hr u v).symm.trans (hM c _ _ hl le_rfl u v)
  have hM0 : ∀ c, M c = M 0 := fun c =>
    (le_total c 0).elim (hmono c 0) fun h => (hmono 0 c h).symm
  let T (x : Line) := (τ.translate (translateOpens_top x)).f 0
  let e : (F.obj ⊤).X 0 := (F.extend bot_le).f 0 F.one
  have he : ∀ a, M 0 e a = a ∧ M 0 a e = a := fun a => by
    obtain ⟨v, hv⟩ := (R 0).surjective a
    obtain ⟨u, hu⟩ := (L 0).surjective a
    constructor
    · rw [← hv]
      exact (hM 0 ⊥ _ bot_le le_rfl F.one v).symm.trans (F.one_mul le_top v)
    · rw [← hu]
      refine (hM 0 _ ⊥ le_rfl bot_le u F.one).symm.trans ?_
      rw [F.mul_comm, zero_mul, Int.negOnePow_zero, one_smul]
      exact F.one_mul le_top u
  refine ⟨M 0, (τ.deriv 0).app ⊤ (add_zero 0), e, ?_, he, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    let mid : Opens Line := right 0 ⊓ left 1
    have hmid : Function.Bijective ((F.extend (le_top : mid ≤ ⊤)).f 0) := hI mid ⊤
      ((hcr 0).inter (hcl 1)) ⟨(1 / 2 : ℝ) • EuclideanSpace.single 0 1,
        ⟨show (0 : ℝ) < ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 by simp,
          show ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 < 1 by
            simp; norm_num⟩⟩ ht le_top
    obtain ⟨u, rfl⟩ := (L 0).surjective a
    obtain ⟨v, rfl⟩ := hmid.2 b
    obtain ⟨w, rfl⟩ := (R 1).surjective c
    have hl : left 0 ≤ left 1 := fun y (hy : y 0 < 0) => show y 0 < 1 by linarith
    have hr : right 1 ≤ right 0 := fun y (hy : 1 < y 0) => show (0 : ℝ) < y 0 by linarith
    have d₁ : Disjoint (left 0) mid := (disjoint_left_right le_rfl).mono_right inf_le_left
    have d₂ : Disjoint mid (right 1) := (disjoint_left_right le_rfl).mono_left inf_le_right
    have e₁ := hM 0 _ _ le_rfl inf_le_left u v
    have e₂ := hM 1 _ _ inf_le_right le_rfl v w
    rw [hM0] at e₂
    have k₁ : (F.extend le_top).f 0 (F.mul hl inf_le_right d₁ (add_zero 0) u v) =
        F.mul (le_top : left 0 ≤ ⊤) le_top d₁ (add_zero 0) u v := F.extend_mul ..
    have k₂ : (F.extend le_top).f 0 (F.mul inf_le_left hr d₂ (add_zero 0) v w) =
        F.mul (le_top : mid ≤ ⊤) le_top d₂ (add_zero 0) v w := F.extend_mul ..
    change M 0 (M 0 ((F.extend le_top).f 0 u) _) ((F.extend le_top).f 0 w) =
      M 0 ((F.extend le_top).f 0 u) (M 0 _ ((F.extend le_top).f 0 w))
    rw [← e₁, ← e₂, ← k₁, ← k₂]
    refine Eq.trans ?_ (hM 0 _ _ le_rfl le_rfl _ _)
    conv_lhs => rw [← hM0 1]
    refine (hM 1 _ _ le_rfl le_rfl _ _).symm.trans ?_
    exact F.mul_assoc hl inf_le_right d₁ inf_le_left hr d₂ le_top le_top _ le_top le_top _
      (add_zero 0) (add_zero 0) (add_zero 0) u v w
  · exact fun c U V hU hV a b => (hM c U V hU hV a b).trans (by rw [hM0])
  · intro a b
    obtain ⟨u, rfl⟩ := (L 0).surjective a
    obtain ⟨v, rfl⟩ := (R 0).surjective b
    change (τ.deriv 0).app ⊤ _ (M 0 ((F.extend le_top).f 0 u) ((F.extend le_top).f 0 v)) =
      M 0 ((τ.deriv 0).app ⊤ _ ((F.extend le_top).f 0 u)) ((F.extend le_top).f 0 v) +
        M 0 ((F.extend le_top).f 0 u) ((τ.deriv 0).app ⊤ _ ((F.extend le_top).f 0 v))
    rw [(τ.deriv 0).app_extend le_top (add_zero 0) u, (τ.deriv 0).app_extend le_top (add_zero 0) v,
      ← hM 0 _ _ le_rfl le_rfl, ← hM 0 _ _ le_rfl le_rfl, ← hM 0 _ _ le_rfl le_rfl,
      (τ.deriv 0).app_mul, mul_zero, Int.negOnePow_zero, one_smul]
  · change (τ.deriv 0).app ⊤ _ ((F.extend bot_le).f 0 F.one) = 0
    rw [(τ.deriv 0).app_extend bot_le (add_zero 0), Derivation.app_one, map_zero]
  · intro x a b
    obtain ⟨u, rfl⟩ := (L 0).surjective a
    obtain ⟨v, rfl⟩ := (R 0).surjective b
    refine ⟨?_, ?_⟩
    · change T x (M 0 ((F.extend le_top).f 0 u) ((F.extend le_top).f 0 v)) =
        M 0 (T x ((F.extend le_top).f 0 u)) (T x ((F.extend le_top).f 0 v))
      rw [← hM 0 _ _ le_rfl le_rfl, show (T x) (F.mul _ _ _ _ u v) = _ from
        τ.translate_mul (translateOpens_left x 0) (translateOpens_right x 0) (translateOpens_top x)
          le_top le_top (disjoint_left_right le_rfl) le_top le_top (disjoint_left_right le_rfl)
          (add_zero 0) u v, hM (0 + x 0) _ _ le_rfl le_rfl, hM0]
      congr 1
      · exact congrArg (M 0) (ConcreteCategory.congr_hom (congrArg (fun g : F.obj _ ⟶ F.obj _ =>
          g.f 0) (τ.translate_extend (translateOpens_left x 0) (translateOpens_top x) le_top
            le_top)) u)
      · exact ConcreteCategory.congr_hom (congrArg (fun g : F.obj _ ⟶ F.obj _ => g.f 0)
          (τ.translate_extend (translateOpens_right x 0) (translateOpens_top x) le_top le_top)) v
    · have hb : translateOpens x (⊥ : Opens Line) = ⊥ := rfl
      exact (ConcreteCategory.congr_hom (congrArg (fun g : F.obj _ ⟶ F.obj _ => g.f 0)
        (τ.translate_extend hb (translateOpens_top x) bot_le bot_le)) F.one).symm.trans
          (congrArg ((F.extend bot_le).f 0) (τ.translate_one hb))
  · intro φ hφ a
    obtain ⟨g, hg, hg₁, hg₂⟩ := τ.smooth (k := 1) (fun _ => (⊤ : Opens Line)) ⊤
      (p := fun _ => 0) (r := 0) (by simp) (fun _ => a) φ hφ
    have hD : translationDomain (fun _ : Fin 1 => (⊤ : Opens Line)) ⊤ = Set.univ :=
      Set.eq_univ_of_forall fun _ =>
        ⟨fun _ => le_top, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    have hval : ∀ x : Fin 1 → Line, g x = φ (T (x 0) a) := fun x => by
      have hx : x ∈ translationDomain (fun _ : Fin 1 => (⊤ : Opens Line)) ⊤ := by rw [hD]; trivial
      rw [hg x hx, prod_single]
      refine congrArg φ ?_
      have key : ∀ {V : Opens Line} (h : translateOpens (x 0) ⊤ = V) (h' : V ≤ ⊤),
          (F.extend h').f 0 ((τ.translate h).f 0 a) = T (x 0) a := by
        intro V h h'
        obtain rfl : V = ⊤ := h.symm.trans rfl
        rw [F.extend_refl]
        rfl
      exact key rfl _
    have hi : ∀ x, x ∈ interior (translationDomain (fun _ : Fin 1 => (⊤ : Opens Line)) ⊤) :=
      fun x => by rw [hD, interior_univ]; trivial
    let v : Fin 1 → Line := Pi.single 0 (EuclideanSpace.single 0 1)
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hd : DifferentiableAt ℝ g ((0 : ℝ) • v) :=
      ((hg₁.differentiableOn (by simp)) _ (hi _)).differentiableAt
        (isOpen_interior.mem_nhds (hi _))
    have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
    have hcomp : (g ∘ fun t : ℝ => t • v) =
        fun t => φ (T (t • EuclideanSpace.single 0 1) a) :=
      funext fun t => by simp [hval, v]
    rw [hcomp, hg₂ _ (hi _) 0 0, prod_single] at h
    refine Eq.mp (congrArg (fun z => HasDerivAt _ (φ z) 0) ?_) h
    have key : ∀ {x : Line} {V : Opens Line} (h : translateOpens x ⊤ = V) (h' : V ≤ ⊤) (b),
        x = 0 → (F.extend h').f 0 ((τ.translate h).f 0 b) = b := by
      intro x V h h' b hx
      subst hx
      obtain rfl : V = ⊤ := h.symm.trans rfl
      rw [F.extend_refl, τ.translate_zero h]
      rfl
    refine (key rfl _ _ (by simp)).trans ?_
    simp [Function.update_self]

end FurtherTheory.TranslationLine
