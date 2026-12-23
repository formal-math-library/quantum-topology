/-
The Bar-Natan category of an open subset of the plane, by embedded dotted surfaces.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Stack
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Vertical
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The Bar-Natan category of an open subset of the plane

The curves in an open subset `M` of the plane are the objects of a linear category, whose morphisms
are the linear combinations of dotted surfaces modulo the relations of Bar-Natan, composed by
stacking.

## Main definitions

* `FurtherNotions.AnnularCobordism.BarNatan k M`: the category.

## Main results

* `FurtherNotions.AnnularCobordism.cls_stack_eq`: a surface that is a cylinder near some level is the
  composition of its parts below and above this level.
-/

open Set TopologicalSpace Function CategoryTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D E : Curve M} {k : Type*} [CommRing k]

/-- A reparametrisation of the line that is the identity near `0` and near `1`, halves the levels
from near `0` to near `c` and maps the levels `t` from near `c` to near `1` to `(t + 1) / 2`. -/
theorem exists_split {c ε : ℝ} (hε : 0 < ε) (h0 : 2 * ε < c) (h1 : c < 1 - 2 * ε) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, t < ε / 4 ∨ 1 - ε / 4 < t → θ t = t) ∧ (∀ t, ε ≤ t → t ≤ c - ε → θ t = t / 2) ∧
      ∀ t, c + ε ≤ t → t ≤ 1 - ε → θ t = (t + 1) / 2 := by
  obtain ⟨ψ₁, a₁, b₁, c₁, d₁⟩ := BarNatan.Reparam.exists_bridge (φ := fun t => t) (a := 0)
    (p := ε / 4) (q := ε) (α := 1) (β := 0) (α' := 1 / 2) (β' := 0) contDiff_id
    (fun t => by rw [deriv_id'']; exact one_pos) (fun t _ => by ring) one_pos (by norm_num)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨ψ₂, a₂, b₂, c₂, d₂⟩ := BarNatan.Reparam.exists_bridge (a := ε) (p := c - ε)
    (q := c + ε) (α' := 1 / 2) (β' := 1 / 2) a₁ b₁ d₁ (by norm_num) (by norm_num) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨ψ₃, a₃, b₃, c₃, d₃⟩ := BarNatan.Reparam.exists_bridge (a := c + ε) (p := 1 - ε)
    (q := 1 - ε / 4) (α' := 1) (β' := 0) a₂ b₂ d₂ (by norm_num) one_pos (by linarith)
    (by linarith) (by linarith)
  refine ⟨ψ₃, a₃, b₃, fun t ht => ?_, fun t ht ht' => ?_, fun t ht ht' => ?_⟩
  · rcases ht with ht | ht
    · rw [c₃ t (by linarith), c₂ t (by linarith), c₁ t ht.le]
    · rw [d₃ t ht.le]
      ring
  · rw [c₃ t (by linarith), c₂ t ht', d₁ t ht]
    ring
  · rw [c₃ t ht', d₂ t ht]
    ring

/-- **The cut formula.**  If the surface `X` is near the level `c` the cylinder over `D`, then it is
the composition of its part below `c`, continued upwards by the cylinder, and of its part above
`c`, continued downwards. -/
theorem cls_stack_eq {W : DottedSurface C D} {V : DottedSurface D E} {X : DottedSurface C E}
    {c δ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 < δ)
    (hW : ∀ z t, t < c + δ → ((z, t) ∈ W.carrier ↔ (z, t) ∈ X.carrier))
    (hW' : ∀ z t, c - δ < t → ((z, t) ∈ W.carrier ↔ z ∈ D.carrier))
    (hV : ∀ z t, c - δ < t → ((z, t) ∈ V.carrier ↔ (z, t) ∈ X.carrier))
    (hV' : ∀ z t, t < c + δ → ((z, t) ∈ V.carrier ↔ z ∈ D.carrier))
    (hP : X.dots = W.dots ∪ V.dots) (hWP : ∀ p ∈ W.dots, p.2 < c) (hVP : ∀ p ∈ V.dots, c < p.2) :
    cls k (W.stack V) = cls k X := by
  obtain ⟨εW, hεW, colW⟩ := W.exists_collar
  obtain ⟨εV, hεV, colV⟩ := V.exists_collar
  obtain ⟨εX, hεX, colX⟩ := X.exists_collar
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have a₁ := (W.finite_dots.eventually_all (l := 𝓝[>] (0 : ℝ))
    (p := fun p ε => ε < p.2 ∧ ε < c - p.2)).2 fun p hp =>
      (small (W.dots_subset hp).2.2.1).and (small (sub_pos.2 (hWP p hp)))
  have a₂ := (V.finite_dots.eventually_all (l := 𝓝[>] (0 : ℝ))
    (p := fun p ε => ε < p.2 - c ∧ ε < 1 - p.2)).2 fun p hp =>
      (small (sub_pos.2 (hVP p hp))).and (small (sub_pos.2 (V.dots_subset hp).2.2.2))
  have a₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hεc0, hεc1, hεδ, hε1, hε2, hε3, hPW, hPV, hε⟩ :=
    ((small (half_pos hc0)).and ((small (half_pos (sub_pos.2 hc1))).and ((small hδ).and
      ((small hεW).and ((small hεV).and ((small hεX).and (a₁.and (a₂.and a₃)))))))).exists
  obtain ⟨θ, hθ, hpos, hid, hθ1, hθ2⟩ := exists_split (c := c) hε (by linarith) (by linarith)
  have hmono := strictMono_of_deriv_pos hpos
  obtain ⟨η, hη, hst1, hst2⟩ := exists_mem_stackCarrier_iff W V
  have hlow : ∀ z u, u ≤ 1 / 2 → ((z, u) ∈ (W.stack V).carrier ↔ (z, 2 * u) ∈ W.carrier) :=
    fun z u hu => (hst1 (z, u) (by show u < _; linarith)).trans (by simp [squeeze])
  have hup : ∀ z u, 1 / 2 ≤ u → ((z, u) ∈ (W.stack V).carrier ↔ (z, 2 * u - 1) ∈ V.carrier) :=
    fun z u hu => (hst2 (z, u) (by show _ < u; linarith)).trans (by simp [squeeze, sub_eq_add_neg])
  have e1 : θ ε = ε / 2 := hθ1 ε le_rfl (by linarith)
  have e2 : θ (c - ε) = (c - ε) / 2 := hθ1 _ (by linarith) le_rfl
  have e3 : θ (c + ε) = (c + ε + 1) / 2 := hθ2 _ le_rfl (by linarith)
  have e4 : θ (1 - ε) = (1 - ε + 1) / 2 := hθ2 _ (by linarith) le_rfl
  symm
  refine cls_eq_of_vertical hθ hpos (δ := ε / 4) (by linarith) hid (fun z t => ?_) fun z t => ?_
  · rcases le_total t ε with h | h
    · have h1 : θ t ≤ ε / 2 := e1 ▸ hmono.monotone h
      rw [hlow z _ (by linarith), (colX z t).1 (by linarith), (colW z _).1 (by linarith)]
    rcases le_total t (c - ε) with h' | h'
    · rw [hθ1 t h h', hlow z _ (by linarith), mul_div_cancel₀ t two_ne_zero]
      exact hW z t (by linarith)
    rcases le_total t (c + ε) with h'' | h''
    · have h1 : (c - ε) / 2 ≤ θ t := e2 ▸ hmono.monotone h'
      have h2 : θ t ≤ (c + ε + 1) / 2 := e3 ▸ hmono.monotone h''
      rw [← hW z t (by linarith), hW' z t (by linarith)]
      rcases le_total (θ t) (1 / 2) with h3 | h3
      · rw [hlow z _ h3, hW' z _ (by linarith)]
      · rw [hup z _ h3, hV' z _ (by linarith)]
    rcases le_total t (1 - ε) with h''' | h'''
    · rw [hθ2 t h'' h''', hup z _ (by linarith), mul_div_cancel₀ _ two_ne_zero,
        add_sub_cancel_right]
      exact hV z t (by linarith)
    · have h1 : (1 - ε + 1) / 2 ≤ θ t := e4 ▸ hmono.monotone h'''
      rw [hup z _ (by linarith), (colX z t).2 (by linarith), (colV z _).2 (by linarith)]
  · have hd1 : ∀ p ∈ W.dots, squeeze (1 / 2) 0 p = (p.1, θ p.2) := fun p hp =>
      Prod.ext rfl (by
        show 1 / 2 * p.2 + 0 = θ p.2
        rw [hθ1 p.2 (hPW p hp).1.le (by linarith [(hPW p hp).2])]; ring)
    have hd2 : ∀ p ∈ V.dots, squeeze (1 / 2) (1 / 2) p = (p.1, θ p.2) := fun p hp =>
      Prod.ext rfl (by
        show 1 / 2 * p.2 + 1 / 2 = θ p.2
        rw [hθ2 p.2 (by linarith [(hPV p hp).1]) (by linarith [(hPV p hp).2])]; ring)
    have hinj : ∀ {p : ℂ × ℝ}, (p.1, θ p.2) = (z, θ t) → p = (z, t) := fun {p} h =>
      Prod.ext (Prod.mk.inj h).1 (hmono.injective (Prod.mk.inj h).2)
    rw [hP]
    constructor
    · rintro (⟨p, hp, he⟩ | ⟨p, hp, he⟩)
      · exact Or.inl (hinj ((hd1 p hp).symm.trans he) ▸ hp)
      · exact Or.inr (hinj ((hd2 p hp).symm.trans he) ▸ hp)
    · rintro (h | h)
      · exact Or.inl ⟨_, h, hd1 _ h⟩
      · exact Or.inr ⟨_, h, hd2 _ h⟩

/-! ### Composition -/

/-- A property of morphisms that holds for the dotted surfaces and passes to linear combinations
holds for all morphisms. -/
theorem mor_induction {P : Mor k C D → Prop} (f : Mor k C D) (cls : ∀ W, P (cls k W))
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (a : k) f, P f → P (a • f)) :
    P f := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ f
  induction x using Finsupp.induction_linear with
  | zero => simpa using zero
  | add x y hx hy => simpa using add _ _ hx hy
  | single W a =>
    rw [← Finsupp.smul_single_one, map_smul]
    exact smul a _ (cls W)

/-- Composition of morphisms by stacking. -/
def comp (C D E : Curve M) : Mor k C D →ₗ[k] Mor k D E →ₗ[k] Mor k C E :=
  lift (fun W => (isPlacement_stack_right E W).map) fun x hx => mor_ext fun V => by
    have e : LinearMap.applyₗ (cls k V) ∘ (fun W => (isPlacement_stack_right E W).map) =
        fun W : DottedSurface C D => cls k (W.stack V) :=
      funext fun W => (isPlacement_stack_right E W).map_cls V
    rw [LinearMap.zero_apply, ← LinearMap.applyₗ_apply_apply (cls k V),
      Finsupp.apply_linearCombination, e]
    exact (isPlacement_stack_left C V).linearCombination_eq_zero hx

/-- The composition of the classes of two dotted surfaces is the class of their stack. -/
theorem comp_cls (W : DottedSurface C D) (V : DottedSurface D E) :
    comp C D E (cls k W) (cls k V) = cls k (W.stack V) := by
  rw [comp, lift_cls, IsPlacement.map_cls]

/-- Below the middle level a stack is its lower part. -/
theorem mem_stack_of_le (W : DottedSurface C D) (V : DottedSurface D E) {z : ℂ} {t : ℝ}
    (h : t ≤ 1 / 2) : (z, t) ∈ (W.stack V).carrier ↔ (z, 2 * t) ∈ W.carrier := by
  obtain ⟨η, hη, hst, -⟩ := exists_mem_stackCarrier_iff W V
  exact (hst (z, t) (by show t < _; linarith)).trans (by simp [squeeze])

/-- Above the middle level a stack is its upper part. -/
theorem mem_stack_of_ge (W : DottedSurface C D) (V : DottedSurface D E) {z : ℂ} {t : ℝ}
    (h : 1 / 2 ≤ t) : (z, t) ∈ (W.stack V).carrier ↔ (z, 2 * t - 1) ∈ V.carrier := by
  obtain ⟨η, hη, -, hst⟩ := exists_mem_stackCarrier_iff W V
  exact (hst (z, t) (by show _ < t; linarith)).trans (by simp [squeeze, sub_eq_add_neg])

/-- A cylinder below a dotted surface does not change its class. -/
theorem cls_cylinder_stack (W : DottedSurface C D) :
    cls k ((cylinder C).stack W) = cls k W := by
  obtain ⟨ε, hε, col⟩ := W.exists_collar
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have a₁ := (W.finite_dots.eventually_all (l := 𝓝[>] (0 : ℝ)) (p := fun p c => c < p.2)).2
    fun p hp => small (W.dots_subset hp).2.2.1
  have a₂ : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c, h1, h2, h3, h4⟩ :=
    ((small (half_pos hε)).and ((small one_pos).and (a₁.and a₂))).exists
  exact cls_stack_eq h4 h2 (half_pos hε)
    (fun z t ht => by simpa [cylinder] using ((col z t).1 (by linarith)).symm)
    (fun z t _ => by simp [cylinder]) (fun z t _ => Iff.rfl)
    (fun z t ht => (col z t).1 (by linarith)) (by simp [cylinder]) (by simp [cylinder]) h3

/-- A cylinder above a dotted surface does not change its class. -/
theorem cls_stack_cylinder (W : DottedSurface C D) :
    cls k (W.stack (cylinder D)) = cls k W := by
  obtain ⟨ε, hε, col⟩ := W.exists_collar
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  have a₁ := (W.finite_dots.eventually_all (l := 𝓝[>] (0 : ℝ)) (p := fun p c => c < 1 - p.2)).2
    fun p hp => small (sub_pos.2 (W.dots_subset hp).2.2.2)
  have a₂ : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c, h1, h2, h3, h4⟩ :=
    ((small (half_pos hε)).and ((small one_pos).and (a₁.and a₂))).exists
  exact cls_stack_eq (c := 1 - c) (by linarith) (by linarith) (half_pos hε) (fun z t _ => Iff.rfl)
    (fun z t ht => (col z t).2 (by linarith))
    (fun z t ht => by simpa [cylinder] using ((col z t).2 (by linarith)).symm)
    (fun z t _ => by simp [cylinder]) (by simp [cylinder]) (fun p hp => by linarith [h3 p hp])
    (by simp [cylinder])

/-- The composition of morphisms is associative. -/
theorem comp_assoc {F : Curve M} (f : Mor k C D) (g : Mor k D E) (h : Mor k E F) :
    comp C E F (comp C D E f g) h = comp C D F f (comp D E F g h) := by
  induction f using mor_induction with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | smul a f hf => simp [hf]
  | cls W =>
  induction g using mor_induction with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | smul a f hf => simp [hf]
  | cls V =>
  induction h using mor_induction with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | smul a f hf => simp [hf]
  | cls U =>
  obtain ⟨ε, hε, colV⟩ := V.exists_collar
  obtain ⟨ε', hε', colU⟩ := U.exists_collar
  have hm : 0 < min (min ε ε') 1 / 4 := div_pos (lt_min (lt_min hε hε') one_pos) (by norm_num)
  have h1 : min (min ε ε') 1 ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min ε ε') 1 ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min ε ε') 1 ≤ 1 := min_le_right _ _
  have hcut := cls_stack_eq (k := k) (W := W.stack (V.stack (cylinder E)))
    (V := (cylinder E).stack ((cylinder E).stack U)) (X := W.stack (V.stack U)) (c := 3 / 4)
    (δ := min (min ε ε') 1 / 4) (by norm_num) (by norm_num) hm (fun z t ht => ?_)
    (fun z t ht => ?_) (fun z t ht => ?_) (fun z t ht => ?_) ?_ ?_ ?_
  · have e1 : cls k (W.stack (V.stack (cylinder E))) = cls k (W.stack V) := by
      rw [← comp_cls, cls_stack_cylinder, comp_cls]
    have e2 : cls k ((cylinder E).stack ((cylinder E).stack U)) = cls k U := by
      rw [cls_cylinder_stack, cls_cylinder_stack]
    rw [← comp_cls, e1, e2] at hcut
    rw [comp_cls, hcut, comp_cls, comp_cls]
  · rcases le_total t (1 / 2) with h | h
    · rw [mem_stack_of_le _ _ h, mem_stack_of_le _ _ h]
    · rw [mem_stack_of_ge _ _ h, mem_stack_of_ge _ _ h]
      rcases le_total (2 * t - 1) (1 / 2) with h' | h'
      · rw [mem_stack_of_le _ _ h', mem_stack_of_le _ _ h']
      · rw [mem_stack_of_ge _ _ h', mem_stack_of_ge _ _ h', (colU z _).1 (by linarith)]
        simp [cylinder]
  · have h : 1 / 2 ≤ t := by linarith
    rw [mem_stack_of_ge _ _ h]
    rcases le_total (2 * t - 1) (1 / 2) with h' | h'
    · rw [mem_stack_of_le _ _ h', (colV z _).2 (by linarith)]
    · rw [mem_stack_of_ge _ _ h']
      simp [cylinder]
  · have h : 1 / 2 ≤ t := by linarith
    rw [mem_stack_of_ge _ _ h, mem_stack_of_ge _ _ h]
    rcases le_total (2 * t - 1) (1 / 2) with h' | h'
    · rw [mem_stack_of_le _ _ h', mem_stack_of_le _ _ h', (colV z _).2 (by linarith)]
      simp [cylinder]
    · rw [mem_stack_of_ge _ _ h', mem_stack_of_ge _ _ h']
  · rcases le_total t (1 / 2) with h | h
    · rw [mem_stack_of_le _ _ h]
      simp [cylinder]
    · rw [mem_stack_of_ge _ _ h]
      rcases le_total (2 * t - 1) (1 / 2) with h' | h'
      · rw [mem_stack_of_le _ _ h']
        simp [cylinder]
      · rw [mem_stack_of_ge _ _ h', (colU z _).1 (by linarith)]
  · simp [stack, cylinder, image_union, union_assoc]
  · rintro _ (⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩)
    · have := (W.dots_subset hp).2.2.2
      show 1 / 2 * p.2 + 0 < 3 / 4
      linarith
    · have := (V.dots_subset hp).2.2.2
      show 1 / 2 * (1 / 2 * p.2 + 0) + 1 / 2 < 3 / 4
      linarith
    · exact absurd hp (notMem_empty p)
  · rintro _ (⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩)
    · exact absurd hp (notMem_empty p)
    · exact absurd hp (notMem_empty p)
    · have := (U.dots_subset hp).2.2.1
      show 3 / 4 < 1 / 2 * (1 / 2 * p.2 + 1 / 2) + 1 / 2
      linarith

/-- The Bar-Natan category of the open subset `M` of the plane, over the ring `k`: its objects are
the smooth closed curves in `M`, its morphisms the linear combinations of dotted surfaces in
`M × [0, 1]` modulo the relations of Bar-Natan, composed by stacking. -/
@[ext]
structure BarNatan (k : Type*) (M : Opens ℂ) where
  /-- The curve. -/
  curve : Curve M

instance : Category (BarNatan k M) where
  Hom C D := Mor k C.curve D.curve
  id C := cls k (cylinder C.curve)
  comp f g := comp _ _ _ f g
  id_comp f := by
    show comp _ _ _ (cls k (cylinder _)) f = f
    induction f using mor_induction with
    | zero => simp
    | add f f' hf hf' => simp [hf, hf']
    | smul a f hf => simp [hf]
    | cls W => rw [comp_cls, cls_cylinder_stack]
  comp_id f := by
    show comp _ _ _ f (cls k (cylinder _)) = f
    induction f using mor_induction with
    | zero => simp
    | add f f' hf hf' => simp [hf, hf']
    | smul a f hf => simp [hf]
    | cls W => rw [comp_cls, cls_stack_cylinder]
  assoc f g h := comp_assoc f g h

instance : Preadditive (BarNatan k M) where
  homGroup C D := inferInstanceAs (AddCommGroup (Mor k C.curve D.curve))
  add_comp C D E f f' g := LinearMap.map_add₂ (comp (k := k) C.curve D.curve E.curve) f f' g
  comp_add C D E f g g' := (comp (k := k) C.curve D.curve E.curve f).map_add g g'

instance : Linear k (BarNatan k M) where
  homModule C D := inferInstanceAs (Module k (Mor k C.curve D.curve))
  smul_comp C D E a f g := LinearMap.map_smul₂ (comp (k := k) C.curve D.curve E.curve) a f g
  comp_smul C D E f a g := (comp (k := k) C.curve D.curve E.curve f).map_smul a g

end FurtherNotions.AnnularCobordism
