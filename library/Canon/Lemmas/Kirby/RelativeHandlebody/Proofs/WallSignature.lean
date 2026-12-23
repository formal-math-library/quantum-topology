/-
The signature of forms that are glued along walls is the signature of Kirby diagrams.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Signature
import Canon.Lemmas.Kirby.RelativeHandlebody.HandleArcs
import Canon.Lemmas.Kirby.RelativeHandlebody.Proofs.WallForms
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnUndotted
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The signature of glued forms

Let integral forms of the morphisms of relative 2-handlebodies be glued along walls, and let the
form of a closed diagram without dotted unknots have the signature of the diagram.  Then the form of
every morphism has the signature of its diagrams.

The ends of a morphism are closed one after the other, and every dotted unknot is traded for an
undotted circle.  The elements that are composed for this have no 2-dimensional classes of their own
and no classes of the wall bound in them, with one exception, the traded circle: its class `s` is in
the radical of its form, and it meets exactly those classes that pass the wall.  So `s` and one such
class span a hyperbolic plane, or no class passes the wall; in both cases the signature is kept.

## Main results

* `Kirby.HandlebodyCat.WallForms.hasSignature_signature`: the signature.
* `Kirby.HandlebodyCat.WallForms.finite_cycles`: the groups are finitely generated if those of the
  closed diagrams without dotted unknots are.
-/

open CategoryTheory MonoidalCategory

namespace Kirby

open KirbyDiagram

/-- A property of diagrams that trades keep is decided on the diagram without dotted unknots. -/
theorem KirbyDiagram.Context.fill_of_eraseDots {A B : ℕ} {P : KirbyDiagram A B → Prop}
    (h : ∀ {n : ℕ} (T : Context n n A B), P (T.fill (meridianCircle n)) → P (T.fill (ring n)))
    {a b : ℕ} (D : KirbyDiagram a b) (T : Context a b A B)
    (hT : P (T.fill (StatementNotions.KirbyReading.eraseDots D))) : P (T.fill D) := by
  induction D with
  | comp f g ihf ihg =>
    have h1 := ihf (T.trans (.compAbove .hole (StatementNotions.KirbyReading.eraseDots g)))
    have h2 := ihg (T.trans (.compBelow f .hole))
    simp only [Context.fill_trans, Context.fill] at h1 h2
    exact h2 (h1 hT)
  | tensor f g ihf ihg =>
    have h1 := ihf (T.trans (.tensorRight .hole (StatementNotions.KirbyReading.eraseDots g)))
    have h2 := ihg (T.trans (.tensorLeft f .hole))
    simp only [Context.fill_trans, Context.fill] at h1 h2
    exact h2 (h1 hT)
  | ring n => exact h T hT
  | _ => exact hT

namespace HandlebodyCat.WallForms

open HandleCalculus.Wall LinearMap StatementNotions.KirbyReading

variable {G : WallForms} {X Y Z : HandlebodyCat} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The first part of a composite without classes has no classes. -/
theorem subsingleton_left (h : Subsingleton (G.cycles (f ≫ g))) : Subsingleton (G.cycles f) :=
  ⟨fun x y => congrArg Prod.fst (G.injective f g (a₁ := (x, 0)) (a₂ := (y, 0))
    (Subsingleton.elim _ _))⟩

/-- The second part of a composite without classes has no classes. -/
theorem subsingleton_right (h : Subsingleton (G.cycles (f ≫ g))) : Subsingleton (G.cycles g) :=
  ⟨fun x y => congrArg Prod.snd (G.injective f g (a₁ := (0, x)) (a₂ := (0, y))
    (Subsingleton.elim _ _))⟩

/-- The section of a class with the wall bounds on both sides. -/
theorem wall_mem (f : X ⟶ Y) (g : Y ⟶ Z) (x : G.cycles (f ≫ g)) :
    G.wall f g x ∈ G.top f ⊓ G.bottom g :=
  (G.range_wall f g).le ⟨x, rfl⟩

/-- A class that does not pass the wall is made of classes of the two sides. -/
theorem exists_eq_add {x : G.cycles (f ≫ g)} (h : G.wall f g x = 0) :
    ∃ y z, x = G.below f g y + G.above f g z := by
  obtain ⟨⟨y, z⟩, rfl⟩ := (G.exact f g).ge h
  exact ⟨y, z, rfl⟩

/-- If the two sides have no classes, a class is determined by its section with the wall. -/
theorem injective_wall [Subsingleton (G.cycles f)] [Subsingleton (G.cycles g)] :
    Function.Injective (G.wall f g) := by
  rw [← LinearMap.ker_eq_bot, ← G.exact, LinearMap.range_eq_bot]
  exact Subsingleton.elim _ _

/-! ### Arcs over the handles -/

/-- Arcs over the handles have no classes. -/
theorem subsingleton_arcsOver {c : one ⟶ 𝟙_ HandlebodyCat} (hc : cointegralHandle ≫ c = 𝟙 _)
    (n : ℕ) : Subsingleton (G.cycles (arcsOver c n)) := by
  induction n with
  | zero => exact G.subsingleton_id
  | succ n ih =>
    rw [← cointegralHandle_arcsOver hc] at ih
    exact subsingleton_right ih

/-- Arcs under the handles have no classes. -/
theorem subsingleton_arcsUnder (n : ℕ) : Subsingleton (G.cycles (arcsUnder n)) := by
  induction n with
  | zero => exact G.subsingleton_id
  | succ n ih =>
    rw [← arcsUnder_counitHandle] at ih
    exact subsingleton_left ih

/-- A form with positive signature has a positive square. -/
theorem HasSignature.exists_pos {σ : ℤ} (h : G.HasSignature f σ) (hσ : 0 < σ) :
    ∃ x, 0 < G.form f x x := by
  obtain ⟨p, q, ⟨⟨⟨v, hv⟩, -⟩, -⟩, rfl⟩ := h
  obtain _ | p := p
  · simp at hσ
    omega
  · refine ⟨v 0, ?_⟩
    have := hv (Pi.single 0 1) (by simp)
    simpa using this

/-- A form with negative signature has a negative square. -/
theorem HasSignature.exists_neg {σ : ℤ} (h : G.HasSignature f σ) (hσ : σ < 0) :
    ∃ x, G.form f x x < 0 := by
  obtain ⟨p, q, ⟨-, ⟨v, hv⟩, -⟩, rfl⟩ := h
  obtain _ | q := q
  · simp at hσ
    omega
  · refine ⟨v 0, ?_⟩
    have := hv (Pi.single 0 1) (by simp)
    simpa using this

/-- Curled arcs over and under `n` handles have `n` independent classes with positive squares. -/
theorem exists_positive (hu : G.HasSignature (unitHandle ≫ curledArc true) 1) (n : ℕ) :
    ∃ v : Fin n → G.cycles (arcsUnder n ≫ arcsOver (curledArc true) n),
      IsPositiveFamily (G.form _) v := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun c hc => absurd (Subsingleton.elim c 0) hc⟩
  | succ n ih =>
    rw [arcsUnder_arcsOver]
    obtain ⟨v, hv⟩ := ih
    obtain ⟨x, hx⟩ := hu.exists_pos one_pos
    refine ⟨_, IsPositiveFamily.cons (G.form_comm _) (x := G.below _ _ x) (v := G.above _ _ ∘ v)
      (by rwa [G.form_below]) (fun c hc => ?_) fun i => G.form_below_above _ _ _ _⟩
    have e : Fintype.linearCombination ℤ (G.above (unitHandle ≫ curledArc true) _ ∘ v) c =
        G.above _ _ (Fintype.linearCombination ℤ v c) := by
      simp [Fintype.linearCombination_apply]
    rw [e, G.form_above]
    exact hv c hc

/-- Every class of the handles bounds, up to a multiple, in the arcs under and in the curled arcs
over them. -/
theorem exists_smul_mem (hu : G.HasSignature (unitHandle ≫ curledArc true) 1) (n : ℕ)
    (x : Fin n → ℤ) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ G.top (arcsUnder n) ⊓ G.bottom (arcsOver (curledArc true) n) := by
  obtain ⟨v, hv⟩ := exists_positive hu n
  have := subsingleton_arcsUnder (G := G) n
  have := subsingleton_arcsOver (G := G) (cointegralHandle_curledArc true) n
  let w : Fin n → Fin n → ℤ := G.wall (arcsUnder n) (arcsOver (curledArc true) n) ∘ v
  have hw : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra h
    refine (hv c fun h0 => h (congrFun h0)).ne' ?_
    have h0 : Fintype.linearCombination ℤ v c = 0 := by
      refine injective_wall (f := arcsUnder n) (g := arcsOver (curledArc true) n) ?_
      rw [map_zero, ← hc, Fintype.linearCombination_apply, map_sum]
      simp [w]
    rw [h0, map_zero]
  have hd : ¬ LinearIndependent ℤ (Fin.cons x w : Fin (n + 1) → Fin n → ℤ) := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  rw [Fintype.linearIndependent_iff] at hd
  simp only [not_forall] at hd
  obtain ⟨c, hc, i, hi⟩ := hd
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have h0 : c 0 ≠ 0 := fun h0 => by
    rw [h0, zero_smul, zero_add] at hc
    exact hi (Fin.cases h0 (Fintype.linearIndependent_iff.1 hw _ hc) i)
  refine ⟨c 0, h0, ?_⟩
  rw [← G.range_wall, eq_neg_of_add_eq_zero_left hc]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ ⟨_, rfl⟩)

/-! ### Closing a handle -/

/-- A first part without classes in which no class of the wall bounds does not change the
signature. -/
theorem hasSignature_comp_left [Subsingleton (G.cycles f)] (hf : G.top f = ⊥) {σ : ℤ} :
    G.HasSignature (f ≫ g) σ ↔ G.HasSignature g σ := by
  refine exists_congr fun p => exists_congr fun q => and_congr_left' ?_
  refine (hasSquares_iff_of_correspondence (g := LinearMap.id) Function.surjective_id
    (f := G.above f g) (fun x => ?_) fun x => G.form_above f g x x).symm
  obtain ⟨y, z, rfl⟩ := exists_eq_add (x := x) (by
    have := wall_mem f g x
    rwa [hf, bot_inf_eq] at this)
  exact ⟨z, by rw [Subsingleton.elim y 0, map_zero, zero_add]⟩

/-- A second part without classes in which no class of the wall bounds does not change the
signature. -/
theorem hasSignature_comp_right [Subsingleton (G.cycles g)] (hg : G.bottom g = ⊥) {σ : ℤ} :
    G.HasSignature (f ≫ g) σ ↔ G.HasSignature f σ := by
  refine exists_congr fun p => exists_congr fun q => and_congr_left' ?_
  refine (hasSquares_iff_of_correspondence (g := LinearMap.id) Function.surjective_id
    (f := G.below f g) (fun x => ?_) fun x => G.form_below f g x x).symm
  obtain ⟨y, z, rfl⟩ := exists_eq_add (x := x) (by
    have := wall_mem f g x
    rwa [hg, inf_bot_eq] at this)
  exact ⟨y, by rw [Subsingleton.elim z 0, map_zero, add_zero]⟩

/-- The integral element has no classes. -/
theorem subsingleton_cointegralHandle (n : ℕ) : Subsingleton
    (G.cycles ((ρ_ (HandlebodyCat.mk n)).inv ≫ HandlebodyCat.mk n ◁ cointegralHandle)) := by
  have h := subsingleton_arcsOver (G := G) (cointegralHandle_curledArc true) n
  rw [← cointegralHandle_arcsOver (cointegralHandle_curledArc true)] at h
  exact subsingleton_left h

/-- No class of the handles bounds in the integral element. -/
theorem top_cointegralHandle (hu : G.HasSignature (unitHandle ≫ curledArc true) 1) (n : ℕ) :
    G.top ((ρ_ (HandlebodyCat.mk n)).inv ≫ HandlebodyCat.mk n ◁ cointegralHandle) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨m, hm, -, h⟩ := exists_smul_mem hu (n + 1) x
  have h' := subsingleton_arcsOver (G := G) (cointegralHandle_curledArc true) n
  rw [← cointegralHandle_arcsOver (cointegralHandle_curledArc true)] at h'
  obtain ⟨y, hy⟩ := (G.range_wall _ (arcsOver (curledArc true) (n + 1))).ge
    ⟨Submodule.smul_mem _ m hx, h⟩
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact (smul_eq_zero.1 hy.symm).resolve_left hm

/-- The counit has no classes. -/
theorem subsingleton_counitHandle (n : ℕ) : Subsingleton
    (G.cycles (HandlebodyCat.mk n ◁ counitHandle ≫ (ρ_ (HandlebodyCat.mk n)).hom)) := by
  have h := subsingleton_arcsUnder (G := G) n
  rw [← arcsUnder_counitHandle] at h
  exact subsingleton_right h

/-- No class of the handles bounds in the counit. -/
theorem bottom_counitHandle (hu : G.HasSignature (unitHandle ≫ curledArc true) 1) (n : ℕ) :
    G.bottom (HandlebodyCat.mk n ◁ counitHandle ≫ (ρ_ (HandlebodyCat.mk n)).hom) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨m, hm, h, -⟩ := exists_smul_mem hu (n + 1) x
  have h' := subsingleton_arcsUnder (G := G) n
  rw [← arcsUnder_counitHandle] at h'
  obtain ⟨y, hy⟩ := (G.range_wall (arcsUnder (n + 1)) _).ge ⟨h, Submodule.smul_mem _ m hx⟩
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact (smul_eq_zero.1 hy.symm).resolve_left hm

/-! ### The traded circle -/

/-- A form of rank one has squares of one sign. -/
theorem false_of_pos_of_neg {V : Type*} [AddCommGroup V] {Q : LinearMap.BilinForm ℤ V}
    (φ : V →ₗ[ℤ] (Fin 1 → ℤ)) (h : ∀ x y, φ x = φ y → Q x x = Q y y) {x y : V} (hx : 0 < Q x x)
    (hy : Q y y < 0) : False := by
  have h1 := h (φ y 0 • x) (φ x 0 • y) (by
    ext i
    rw [Subsingleton.elim i 0]
    simp [mul_comm])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 : φ y 0 ≠ 0 := fun h0 => by
    have := h y 0 (by
      ext i
      rw [Subsingleton.elim i 0, h0]
      simp)
    simp [this] at hy
  nlinarith [mul_self_pos.2 h2, mul_self_nonneg (φ x 0), mul_pos (mul_self_pos.2 h2) hx,
    mul_nonneg (mul_self_nonneg (φ x 0)) (neg_nonneg.2 hy.le)]

/-- A form of rank one and signature zero is zero. -/
theorem HasSignature.form_self (h : G.HasSignature f 0) (φ : G.cycles f →ₗ[ℤ] (Fin 1 → ℤ))
    (hφ : ∀ x y, φ x = φ y → G.form f x x = G.form f y y) (x : G.cycles f) :
    G.form f x x = 0 := by
  obtain ⟨p, q, ⟨⟨⟨v, hv⟩, hp⟩, ⟨w, hw⟩, hq⟩, hpq⟩ := h
  by_contra hx
  have hc (c : Fin 1 → ℤ) (hc : c ≠ 0) : 0 < c 0 * c 0 :=
    mul_self_pos.2 fun h0 => hc (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
  obtain hx | hx := lt_or_gt_of_ne hx
  · have hq1 : 1 ≤ q := hq ⟨fun _ => x, fun c h => by
      have := hc c h
      simp [Fintype.linearCombination_apply, ← mul_assoc]
      nlinarith⟩
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have := hv (Pi.single 0 1) (by simp)
    exact false_of_pos_of_neg φ hφ (x := v 0) (by simpa using this) hx
  · have hp1 : 1 ≤ p := hp ⟨fun _ => x, fun c h => by
      have := hc c h
      simp [Fintype.linearCombination_apply, ← mul_assoc]
      nlinarith⟩
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have := hw (Pi.single 0 1) (by simp)
    exact false_of_pos_of_neg φ hφ (y := w 0) hx (by simpa using this)

/-- The form of the traded circle is zero. -/
theorem form_tradedHandle (h0 : G.HasSignature (unitHandle ≫ integralHandle) 0)
    (x y : G.cycles tradedHandle) : G.form tradedHandle x y = 0 := by
  have hs : ∀ z, G.form tradedHandle z z = 0 := fun z => by
    have h1 := subsingleton_arcsUnder (G := G) 1
    have h2 := subsingleton_arcsOver (G := G) cointegralHandle_integral 1
    have h3 : G.HasSignature (arcsUnder 1 ≫ arcsOver integralHandle 1) 0 := by
      have e : arcsUnder 0 ≫ arcsOver integralHandle 0 = 𝟙 (𝟙_ HandlebodyCat) := Category.id_comp _
      rwa [arcsUnder_arcsOver, e, Category.comp_id]
    have h4 := h3.form_self (G.wall (arcsUnder 1) (arcsOver integralHandle 1)) fun x y h => by
      rw [injective_wall h]
    rw [← tradedHandle_counit] at h4
    rw [← G.form_below tradedHandle, h4]
  have h := hs (x + y)
  simp only [map_add, LinearMap.add_apply, hs, G.form_comm tradedHandle y x] at h
  omega

/-- The class of the traded circle meets a class that passes the wall. -/
theorem exists_form_ne_zero
    (h : ∀ b, G.HasSignature (unitHandle ≫ curledArc b) (if b then 1 else -1)) :
    ∃ (x : G.cycles tradedHandle) (y : G.cycles (tradedHandle ≫ arcsOver (curledArc false) 1)),
      G.form _ (G.below tradedHandle _ x) y ≠ 0 := by
  by_contra! h0
  obtain ⟨x, hx⟩ := (h false).exists_neg (by simp)
  obtain ⟨y, hy⟩ := (h true).exists_pos (by simp)
  rw [← G.form_below (unitHandle ≫ curledArc false) (unitHandle ≫ curledArc true)] at hx
  rw [← G.form_above (unitHandle ≫ curledArc false) (unitHandle ≫ curledArc true)] at hy
  generalize G.below (unitHandle ≫ curledArc false) (unitHandle ≫ curledArc true) x = x' at hx
  generalize G.above (unitHandle ≫ curledArc false) (unitHandle ≫ curledArc true) y = y' at hy
  revert x' y'
  rw [← tradedHandle_arcsOver]
  intro x hx y hy
  have := subsingleton_arcsOver (G := G) (cointegralHandle_curledArc false) 1
  refine false_of_pos_of_neg (G.wall tradedHandle (arcsOver (curledArc false) 1))
    (fun x y h => ?_) hy hx
  obtain ⟨a, b, e⟩ := exists_eq_add (x := x - y) (by rw [map_sub, h, sub_self])
  rw [Subsingleton.elim b 0, map_zero, add_zero, sub_eq_iff_eq_add] at e
  rw [e]
  simp [h0, G.form_comm _ y]

/-- The traded circle does not change the signature. -/
theorem hasSignature_tradedHandle
    (h : ∀ b, G.HasSignature (unitHandle ≫ curledArc b) (if b then 1 else -1))
    (h0 : G.HasSignature (unitHandle ≫ integralHandle) 0) (V : HandlebodyCat.mk 0 ⊗ one ⟶ Y)
    (σ : ℤ) : G.HasSignature (tradedHandle ≫ V) σ ↔ G.HasSignature V σ := by
  have hform (a : G.cycles tradedHandle × G.cycles V) :
      G.form (tradedHandle ≫ V) ((G.below tradedHandle V).coprod (G.above tradedHandle V) a)
        ((G.below tradedHandle V).coprod (G.above tradedHandle V) a) =
          G.form V (LinearMap.snd ℤ _ _ a) (LinearMap.snd ℤ _ _ a) := by
    obtain ⟨x, y⟩ := a
    simp [G.form_below, G.form_above, G.form_below_above, G.form_comm _ (G.above tradedHandle V y),
      form_tradedHandle h0]
  by_cases hw : ∀ x, G.wall tradedHandle V x = 0
  · refine exists_congr fun p => exists_congr fun q => and_congr_left' ?_
    refine (hasSquares_iff_of_correspondence LinearMap.snd_surjective (fun x => ?_) hform).symm
    obtain ⟨y, z, rfl⟩ := exists_eq_add (hw x)
    exact ⟨(y, z), rfl⟩
  · simp only [not_forall] at hw
    obtain ⟨u, hu⟩ := hw
    obtain ⟨s, t, hst⟩ := exists_form_ne_zero h
    have hs (y) : G.form tradedHandle s y = 0 := form_tradedHandle h0 s y
    have h1 (x) (hx : G.wall tradedHandle V x ≠ 0) :
        G.form _ (G.below tradedHandle V s) x ≠ 0 := by
      have e (a b : Fin 1 → ℤ) : b 0 • a = a 0 • b := funext fun i => by
        rw [Subsingleton.elim i 0]
        exact mul_comm _ _
      have h2 := G.form_below_eq tradedHandle V _ s hs
        (G.wall tradedHandle (arcsOver (curledArc false) 1) t (0 : Fin 1) • x)
        (G.wall tradedHandle V x (0 : Fin 1) • t)
        (by rw [map_smul, map_smul]; exact e _ _)
      have h3 : G.wall tradedHandle V x (0 : Fin 1) ≠ 0 := fun h3 => hx (funext fun i : Fin 1 => by
        rw [Subsingleton.elim i 0, h3]
        rfl)
      intro h4
      rw [map_smul, map_smul, h4, smul_zero] at h2
      exact smul_ne_zero h3 hst h2.symm
    have key {p q : ℕ} : HasSquares (G.form (tradedHandle ≫ V)) (p + 1) (q + 1) ↔
        HasSquares (G.form V) p q := by
      refine hasSquares_succ_iff (G.form_comm _) LinearMap.snd_surjective hform
        (a := G.below tradedHandle V s) (u := u) (by rw [G.form_below, hs]) (h1 u hu) ?_
      rw [G.exact]
      ext x
      constructor
      · intro hx
        obtain ⟨y, z, rfl⟩ := exists_eq_add hx
        simp [G.form_below, G.form_below_above, hs]
      · exact fun hx => not_not.1 fun h => h1 x h hx
    constructor
    · rintro ⟨p, q, hpq, rfl⟩
      obtain ⟨hp, hq⟩ := hpq.pos (G.form_comm _) (a := G.below tradedHandle V s) (u := u)
        (by rw [G.form_below, hs]) (h1 u hu)
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact ⟨p, q, key.1 hpq, by push_cast; ring⟩
    · rintro ⟨p, q, hpq, rfl⟩
      exact ⟨p + 1, q + 1, key.2 hpq, by push_cast; ring⟩

/-! ### All diagrams -/

/-- Erasing dots keeps the unknots with framing `1` and `-1`. -/
theorem eraseDots_framedUnknot (b : Bool) : eraseDots (framedUnknot b) = framedUnknot b := by
  cases b <;> simp [framedUnknot, bundleKink, bundleCrossing, nestedCup, nestedCap, eraseDots,
    eraseDots_strands]

/-- A diagram without linking has signature zero. -/
theorem signature_eq_zero_of_linkingBilin {a b : ℕ} {D : KirbyDiagram a b}
    (h : linkingBilin D = 0) : D.signature = 0 := by
  have h0 : -linkingBilin D = linkingBilin D := by
    ext
    simp [h]
  rw [signature_eq_posIndex, h0, sub_self]

/-- A closed morphism is given by a diagram without ends. -/
theorem exists_eq_ofDiagram (f : HandlebodyCat.mk 0 ⟶ HandlebodyCat.mk 0) :
    ∃ D : KirbyDiagram 0 0, f = ofDiagram (g := 0) (h := 0) D ∧ signature f = D.signature := by
  obtain ⟨D, hD⟩ := KirbyTangleCat.homMk_surjective (tangle f)
  refine ⟨D, hom_ext ?_, signature_ofTangle hD.symm⟩
  change tangle f = idClass 0 ≫ KirbyTangleCat.homMk D ≫ idClass 0
  rw [hD]
  exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

variable (G) in
/-- **The signature of the glued forms is the signature of the diagrams**, if it is so for the
closed diagrams without dotted unknots. -/
theorem hasSignature_signature (hlink : ∀ D : KirbyDiagram 0 0,
      G.HasSignature (ofDiagram (g := 0) (h := 0) (eraseDots D)) (eraseDots D).signature)
    (f : X ⟶ Y) : G.HasSignature f (signature f) := by
  have hu (b : Bool) : G.HasSignature (unitHandle ≫ curledArc b) (if b then 1 else -1) := by
    have h := hlink (framedUnknot b)
    have e : (framedUnknot b).signature = (KirbyDiagram.id 0).signature + _ :=
      signature_fill_framedUnknot .hole b
    rwa [eraseDots_framedUnknot, ofDiagram_framedUnknot, e, signature_eq_zero_of_linkingBilin rfl,
      zero_add] at h
  have h0 : G.HasSignature (unitHandle ≫ integralHandle) 0 := by
    have h : G.HasSignature (ofDiagram (g := 0) (h := 0) (KirbyDiagram.cup.comp KirbyDiagram.cap))
        (KirbyDiagram.cup.comp KirbyDiagram.cap).signature :=
      hlink (KirbyDiagram.cup.comp KirbyDiagram.cap)
    rwa [ofDiagram_cup_cap, signature_eq_zero_of_linkingBilin (by
      ext x y
      exact add_zero (0 : ℝ))] at h
  have h1 : G.HasSignature (unitHandle ≫ curledArc true) 1 := hu true
  obtain ⟨s⟩ := X
  obtain ⟨t⟩ := Y
  induction t with
  | zero =>
    induction s with
    | zero =>
      obtain ⟨D, rfl, hD⟩ := exists_eq_ofDiagram f
      rw [hD]
      refine Context.fill_of_eraseDots (P := fun E : KirbyDiagram 0 0 =>
        G.HasSignature (ofDiagram (g := 0) (h := 0) E) E.signature) (fun {n} T hT => ?_) D .hole
        (hlink D)
      obtain ⟨V, hV, hV'⟩ := exists_ofDiagram_fill_trade (g := 0) (h := 0) n T
      beta_reduce at hT ⊢
      have := subsingleton_cointegralHandle (G := G) 0
      rw [hV', ← bentHandle_meridianCircle, ← Category.assoc, hasSignature_tradedHandle hu h0] at hT
      rw [hV, ← Category.assoc, hasSignature_comp_left (top_cointegralHandle h1 0),
        ← signature_fill_trade]
      exact hT
    | succ s ih =>
      have := subsingleton_cointegralHandle (G := G) s
      have h := ih ((ρ_ (HandlebodyCat.mk s)).inv ≫ HandlebodyCat.mk s ◁ cointegralHandle ≫ f)
      rw [signature_cointegralHandle_comp (X := HandlebodyCat.mk s) f, ← Category.assoc] at h
      exact (hasSignature_comp_left (top_cointegralHandle h1 s)).1 h
  | succ t ih =>
    have := subsingleton_counitHandle (G := G) t
    have h := ih (f ≫ HandlebodyCat.mk t ◁ counitHandle ≫ (ρ_ (HandlebodyCat.mk t)).hom)
    rw [signature_comp_counitHandle (Y := HandlebodyCat.mk t) f] at h
    exact (hasSignature_comp_right (bottom_counitHandle h1 t)).1 h

/-- The classes of the first part of a composite embed in those of the composite. -/
theorem finite_left (h : Module.Finite ℤ (G.cycles (f ≫ g))) : Module.Finite ℤ (G.cycles f) :=
  .of_injective (G.below f g) fun x y hxy => congrArg Prod.fst
    (G.injective f g (a₁ := (x, 0)) (a₂ := (y, 0)) (by simpa using hxy))

/-- The classes of the second part of a composite embed in those of the composite. -/
theorem finite_right (h : Module.Finite ℤ (G.cycles (f ≫ g))) : Module.Finite ℤ (G.cycles g) :=
  .of_injective (G.above f g) fun x y hxy => congrArg Prod.snd
    (G.injective f g (a₁ := (0, x)) (a₂ := (0, y)) (by simpa using hxy))

/-- The classes of a composite are finitely generated if those of its parts are. -/
theorem finite_comp (hf : Module.Finite ℤ (G.cycles f)) (hg : Module.Finite ℤ (G.cycles g)) :
    Module.Finite ℤ (G.cycles (f ≫ g)) := by
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (G.wall f g) (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq, ← G.exact, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

variable (G) in
/-- The groups are finitely generated, if those of the closed diagrams without dotted unknots
are. -/
theorem finite_cycles (hlink : ∀ D : KirbyDiagram 0 0,
      Module.Finite ℤ (G.cycles (ofDiagram (g := 0) (h := 0) (eraseDots D)))) (f : X ⟶ Y) :
    Module.Finite ℤ (G.cycles f) := by
  obtain ⟨s⟩ := X
  obtain ⟨t⟩ := Y
  induction t with
  | zero =>
    induction s with
    | zero =>
      obtain ⟨D, rfl, -⟩ := exists_eq_ofDiagram f
      refine Context.fill_of_eraseDots (P := fun E : KirbyDiagram 0 0 =>
        Module.Finite ℤ (G.cycles (ofDiagram (g := 0) (h := 0) E))) (fun {n} T hT => ?_) D .hole
        (hlink D)
      obtain ⟨V, hV, hV'⟩ := exists_ofDiagram_fill_trade (g := 0) (h := 0) n T
      beta_reduce at hT ⊢
      have := subsingleton_cointegralHandle (G := G) 0
      rw [hV', ← Category.assoc] at hT
      rw [hV, ← Category.assoc]
      exact finite_comp inferInstance (finite_right hT)
    | succ s ih => exact finite_right (ih (((ρ_ (HandlebodyCat.mk s)).inv ≫
        HandlebodyCat.mk s ◁ cointegralHandle) ≫ f))
  | succ t ih => exact finite_left (ih (f ≫ HandlebodyCat.mk t ◁ counitHandle ≫
      (ρ_ (HandlebodyCat.mk t)).hom))

end HandlebodyCat.WallForms

end Kirby
