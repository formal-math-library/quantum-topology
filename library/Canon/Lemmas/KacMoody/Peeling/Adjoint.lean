/-
The endomorphisms of a composite with a 1-morphism that has an adjoint.
-/
import Canon.Bicategory.Shifted
import Canon.Lemmas.Bicategory.Hcomp
import Canon.Lemmas.KacMoody.Peeling.Corner
import Canon.Lemmas.KacMoody.Peeling.SumsThrough
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The endomorphisms of a composite with an adjoint

Let `p` be a 1-morphism with a right adjoint `q` such that `p ≫ q` is a summand of a sum of shifted
identities and of other 1-morphisms `z`. Then the 2-endomorphisms of `g ≫ p` are sums of horizontal
composites of 2-endomorphisms of `g` and of `p` of opposite degrees, up to sums of composites
through the 1-morphisms `g ≫ z ≫ p`. The same holds for `p ≫ g` where `p` has a left adjoint.

* `Supplements.exists_sub_eq_of_adjoint`, `Supplements.exists_sub_eq_of_adjoint'`: the two
  statements.
* `Supplements.mem_sumsThrough_or_of_left`, `Supplements.mem_sumsThrough_or_of_right`: so an
  idempotent of the product of a summand of `g` with local endomorphism ring and a summand of `p`
  with scalar endomorphisms, or its complement, is a sum of such composites.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory

namespace Supplements

section

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
  {a b c : B}

/-- The 2-endomorphisms of `g ≫ p` factor through the summands of `p ≫ q`, where `q` is a right
adjoint of `p`. -/
theorem exists_sum_whiskerRight {g : a ⟶ b} {p : b ⟶ c} {q : c ⟶ b} (adj : p ⊣ q) {ι : Type*}
    {Z : ι → (b ⟶ b)} (h : IsSumRetract Z (p ≫ q)) (x : g ≫ p ⟶ g ≫ p) :
    ∃ (τ : Type) (_ : Fintype τ) (σ : τ → ι) (s : ∀ t, g ⟶ g ≫ Z (σ t))
      (w : ∀ t, Z (σ t) ≫ p ⟶ p), ∑ t, s t ▷ p ≫ (α_ _ _ _).hom ≫ g ◁ w t = x := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := h
  refine ⟨τ, inferInstance, σ, fun t => adj.homEquiv₂ x ≫ (α_ _ _ _).hom ≫ g ◁ u t,
    fun t => adj.homEquiv₂.symm (v t), ?_⟩
  have h1 : adj.homEquiv₂ x =
      ∑ t, (adj.homEquiv₂ x ≫ (α_ _ _ _).hom ≫ g ◁ u t) ≫ g ◁ v t ≫ (α_ _ _ _).inv := by
    have h2 : ∀ t, (adj.homEquiv₂ x ≫ (α_ _ _ _).hom ≫ g ◁ u t) ≫ g ◁ v t ≫ (α_ _ _ _).inv =
        adj.homEquiv₂ x ≫ (α_ _ _ _).hom ≫ g ◁ (u t ≫ v t) ≫ (α_ _ _ _).inv := fun t => by
      simp
    simp only [h2]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← Bicategory.whiskerLeft_sum, huv]
    simp
  conv_rhs => rw [← adj.homEquiv₂.symm_apply_apply x, h1]
  rw [Adjunction.homEquiv₂_symm_apply, Bicategory.sum_whiskerRight, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  beta_reduce
  rw [Adjunction.homEquiv₂_symm_apply]
  bicategory

/-- The 2-endomorphisms of `p ≫ g` factor through the summands of `q ≫ p`, where `q` is a left
adjoint of `p`. -/
theorem exists_sum_whiskerLeft {g : b ⟶ c} {p : a ⟶ b} {q : b ⟶ a} (adj : q ⊣ p) {ι : Type*}
    {Z : ι → (b ⟶ b)} (h : IsSumRetract Z (q ≫ p)) (x : p ≫ g ⟶ p ≫ g) :
    ∃ (τ : Type) (_ : Fintype τ) (σ : τ → ι) (s : ∀ t, g ⟶ Z (σ t) ≫ g)
      (w : ∀ t, p ≫ Z (σ t) ⟶ p), ∑ t, p ◁ s t ≫ (α_ _ _ _).inv ≫ w t ▷ g = x := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := h
  refine ⟨τ, inferInstance, σ, fun t => adj.homEquiv₁.symm x ≫ (α_ _ _ _).inv ≫ u t ▷ g,
    fun t => adj.homEquiv₁ (v t), ?_⟩
  have h1 : adj.homEquiv₁.symm x =
      ∑ t, (adj.homEquiv₁.symm x ≫ (α_ _ _ _).inv ≫ u t ▷ g) ≫ v t ▷ g ≫ (α_ _ _ _).hom := by
    have h2 : ∀ t, (adj.homEquiv₁.symm x ≫ (α_ _ _ _).inv ≫ u t ▷ g) ≫ v t ▷ g ≫ (α_ _ _ _).hom =
        adj.homEquiv₁.symm x ≫ (α_ _ _ _).inv ≫ (u t ≫ v t) ▷ g ≫ (α_ _ _ _).hom := fun t => by
      simp
    simp only [h2]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← Bicategory.sum_whiskerRight, huv]
    simp
  conv_rhs => rw [← adj.homEquiv₁.apply_symm_apply x, h1]
  rw [Adjunction.homEquiv₁_apply, Bicategory.whiskerLeft_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  beta_reduce
  rw [Adjunction.homEquiv₁_apply]
  bicategory

end

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b c : Shifted B}

/-- The sums of horizontal composites of 2-endomorphisms of opposite degrees. -/
def oppositeDegrees {a b c : B} (g : a ⟶ b) (p : b ⟶ c) : AddSubgroup (g ≫ p ⟶ g ≫ p) :=
  AddSubgroup.closure {y | ∃ d : ℤ, ∃ s ∈ Grading.deg g g d, ∃ w ∈ Grading.deg p p (-d),
    y = hcomp₂B s w}

/-- A 2-endomorphism of `g ≫ p` that factors through a shifted identity between `g` and `p` is a
horizontal composite. -/
theorem comp_mem_oppositeDegrees {g : a ⟶ b} {p : b ⟶ c} (t : ℤ)
    (s : g ⟶ g ≫ Shifted.shift (𝟙 b.as) t) (w : Shifted.shift (𝟙 b.as) t ≫ p ⟶ p) :
    (s ▷ p ≫ (α_ _ _ _).hom ≫ g ◁ w).1 ∈ oppositeDegrees g.1 p.1 := by
  have hs : s.1 ∈ Grading.deg g.1 (g.1 ≫ 𝟙 b.as) (-t) :=
    Grading.mem_of_eq (show g.2 - (g.2 + t) = -t by omega) s.2
  have hw : w.1 ∈ Grading.deg (𝟙 b.as ≫ p.1) p.1 (-(-t)) :=
    Grading.mem_of_eq (show t + p.2 - p.2 = -(-t) by omega) w.2
  refine AddSubgroup.subset_closure ⟨-t, s.1 ≫ (ρ_ g.1).hom, ?_, (λ_ p.1).inv ≫ w.1, ?_, ?_⟩
  · exact Grading.mem_of_eq (add_zero _) (Grading.comp_mem hs (Grading.rightUnitor_hom_mem _))
  · exact Grading.mem_of_eq (zero_add _) (Grading.comp_mem (Grading.leftUnitor_inv_mem _) hw)
  · change s.1 ▷ p.1 ≫ (α_ g.1 (𝟙 b.as) p.1).hom ≫ g.1 ◁ w.1 = _
    rw [hcomp₂B]
    bicategory

/-- A 2-endomorphism of `p ≫ g` that factors through a shifted identity between `p` and `g` is a
horizontal composite. -/
theorem comp_mem_oppositeDegrees' {g : b ⟶ c} {p : a ⟶ b} (t : ℤ)
    (s : g ⟶ Shifted.shift (𝟙 b.as) t ≫ g) (w : p ≫ Shifted.shift (𝟙 b.as) t ⟶ p) :
    (p ◁ s ≫ (α_ _ _ _).inv ≫ w ▷ g).1 ∈ oppositeDegrees p.1 g.1 := by
  have hs : s.1 ∈ Grading.deg g.1 (𝟙 b.as ≫ g.1) (-t) :=
    Grading.mem_of_eq (show g.2 - (t + g.2) = -t by omega) s.2
  have hw : w.1 ∈ Grading.deg (p.1 ≫ 𝟙 b.as) p.1 t :=
    Grading.mem_of_eq (show p.2 + t - p.2 = t by omega) w.2
  refine AddSubgroup.subset_closure ⟨t, (ρ_ p.1).inv ≫ w.1, ?_, s.1 ≫ (λ_ g.1).hom, ?_, ?_⟩
  · exact Grading.mem_of_eq (zero_add _) (Grading.comp_mem (Grading.rightUnitor_inv_mem _) hw)
  · exact Grading.mem_of_eq (add_zero _) (Grading.comp_mem hs (Grading.leftUnitor_hom_mem _))
  · change p.1 ◁ s.1 ≫ (α_ p.1 (𝟙 b.as) g.1).inv ≫ w.1 ▷ g.1 = _
    rw [hcomp₂B, ← whisker_exchange]
    bicategory

/-- The 2-endomorphisms of `g ≫ p` are sums of horizontal composites, up to sums of composites
through objects of `S`, if the summands of `p ≫ q` are shifted identities or give objects of `S`. -/
theorem exists_sub_eq_of_adjoint {g : a ⟶ b} {p : b ⟶ c} {q : c ⟶ b} (adj : p ⊣ q) {ι : Type*}
    {Z : ι → (b ⟶ b)} (h : IsSumRetract Z (p ≫ q)) {S : (a ⟶ c) → Prop}
    (hZ : ∀ i, (∃ t, Z i = Shifted.shift (𝟙 b.as) t) ∨ S ((g ≫ Z i) ≫ p)) (x : g ≫ p ⟶ g ≫ p) :
    ∃ y ∈ oppositeDegrees g.1 p.1, ∃ z ∈ sumsThrough S (g ≫ p) (g ≫ p), x.1 - y = z.1 := by
  obtain ⟨τ, _, σ, s, w, rfl⟩ := exists_sum_whiskerRight adj h x
  have hid : ∀ (z : b ⟶ b) (s : g ⟶ g ≫ z) (w : z ≫ p ⟶ p), (∃ t, z = Shifted.shift (𝟙 b.as) t) →
      (s ▷ p ≫ (α_ _ _ _).hom ≫ g ◁ w).1 ∈ oppositeDegrees g.1 p.1 := by
    rintro _ s w ⟨t, rfl⟩
    exact comp_mem_oppositeDegrees t s w
  have key : ∀ t, ∃ y ∈ oppositeDegrees g.1 p.1, ∃ z ∈ sumsThrough S (g ≫ p) (g ≫ p),
      (s t ▷ p ≫ (α_ _ _ _).hom ≫ g ◁ w t).1 - y = z.1 := by
    intro t
    rcases hZ (σ t) with h | hS
    · exact ⟨_, hid _ (s t) (w t) h, 0, zero_mem _, sub_self _⟩
    · exact ⟨0, zero_mem _, s t ▷ p ≫ (α_ _ _ _).hom ≫ g ◁ w t,
        AddSubgroup.subset_closure ⟨_, hS, _, _, rfl⟩, sub_zero _⟩
  choose y hy z hz hyz using key
  refine ⟨∑ t, y t, sum_mem fun t _ => hy t, ∑ t, z t, sum_mem fun t _ => hz t, ?_⟩
  rw [AddSubgroup.val_finsetSum, AddSubgroup.val_finsetSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => hyz t

/-- The 2-endomorphisms of `p ≫ g` are sums of horizontal composites, up to sums of composites
through objects of `S`, if the summands of `q ≫ p` are shifted identities or give objects of `S`. -/
theorem exists_sub_eq_of_adjoint' {g : b ⟶ c} {p : a ⟶ b} {q : b ⟶ a} (adj : q ⊣ p) {ι : Type*}
    {Z : ι → (b ⟶ b)} (h : IsSumRetract Z (q ≫ p)) {S : (a ⟶ c) → Prop}
    (hZ : ∀ i, (∃ t, Z i = Shifted.shift (𝟙 b.as) t) ∨ S (p ≫ Z i ≫ g)) (x : p ≫ g ⟶ p ≫ g) :
    ∃ y ∈ oppositeDegrees p.1 g.1, ∃ z ∈ sumsThrough S (p ≫ g) (p ≫ g), x.1 - y = z.1 := by
  obtain ⟨τ, _, σ, s, w, rfl⟩ := exists_sum_whiskerLeft adj h x
  have hid : ∀ (z : b ⟶ b) (s : g ⟶ z ≫ g) (w : p ≫ z ⟶ p), (∃ t, z = Shifted.shift (𝟙 b.as) t) →
      (p ◁ s ≫ (α_ _ _ _).inv ≫ w ▷ g).1 ∈ oppositeDegrees p.1 g.1 := by
    rintro _ s w ⟨t, rfl⟩
    exact comp_mem_oppositeDegrees' t s w
  have key : ∀ t, ∃ y ∈ oppositeDegrees p.1 g.1, ∃ z ∈ sumsThrough S (p ≫ g) (p ≫ g),
      (p ◁ s t ≫ (α_ _ _ _).inv ≫ w t ▷ g).1 - y = z.1 := by
    intro t
    rcases hZ (σ t) with h | hS
    · exact ⟨_, hid _ (s t) (w t) h, 0, zero_mem _, sub_self _⟩
    · exact ⟨0, zero_mem _, p ◁ s t ≫ (α_ _ _ _).inv ≫ w t ▷ g,
        AddSubgroup.subset_closure ⟨_, hS, _, _, rfl⟩, sub_zero _⟩
  choose y hy z hz hyz using key
  refine ⟨∑ t, y t, sum_mem fun t _ => hy t, ∑ t, z t, sum_mem fun t _ => hz t, ?_⟩
  rw [AddSubgroup.val_finsetSum, AddSubgroup.val_finsetSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => hyz t

section Peel

/-- The 2-endomorphisms of degree zero form a ring. -/
def degreeZero {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {a b : B} (f : a ⟶ b) : Subring (End f) where
  carrier := {x | (x : f ⟶ f) ∈ Grading.deg f f 0}
  mul_mem' hx hy := Grading.mem_of_eq (add_zero 0) (Grading.comp_mem hy hx)
  one_mem' := Grading.id_mem f
  add_mem' hx hy := (Grading.deg f f 0).add_mem hx hy
  zero_mem' := (Grading.deg f f 0).zero_mem
  neg_mem' hx := (Grading.deg f f 0).neg_mem hx

/-- The elements of the ring are the 2-endomorphisms of degree zero. -/
theorem mem_degreeZero {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} {f : a ⟶ b} {x : f ⟶ f} :
    x ∈ degreeZero f ↔ x ∈ Grading.deg f f 0 :=
  Iff.rfl

/-- If the 2-endomorphisms of `X` are sums of products `m s w` of opposite degrees up to sums of
composites through objects of `S`, then an idempotent of the corner of `m ε e`, or its complement,
is a sum of composites through objects of `S`. -/
theorem mem_sumsThrough_or_sub_mem {X : a ⟶ c} {a₁ b₁ a₂ b₂ : B} {g : a₁ ⟶ b₁} {p : a₂ ⟶ b₂}
    {m : End g →+ End p →+ End X.1} (hm : ∀ s s' w w', m s w * m s' w' = m (s * s') (w * w'))
    (hm0 : ∀ d : ℤ, ∀ s ∈ Grading.deg g g d, ∀ w ∈ Grading.deg p p (-d), m s w ∈ degreeZero X.1)
    {S : (a ⟶ c) → Prop}
    (hS : ∀ x : X ⟶ X, ∃ y ∈ AddSubgroup.closure {y : X.1 ⟶ X.1 | ∃ d : ℤ,
      ∃ s ∈ Grading.deg g g d, ∃ w ∈ Grading.deg p p (-d), y = m s w},
        ∃ z ∈ sumsThrough S X X, x.1 - y = z.1)
    (hbdd : ∃ N : ℤ, ∀ d < N, Grading.deg g g d = ⊥)
    {ε : g ⟶ g} (hε0 : ε ∈ Grading.deg g g 0) (hε : ε ≫ ε = ε)
    (hloc : ∀ x ∈ Grading.deg g g 0, ε ≫ x ≫ ε = x →
      (∃ y ∈ Grading.deg g g 0, ε ≫ y ≫ ε = y ∧ x ≫ y = ε) ∨
        ∃ y ∈ Grading.deg g g 0, ε ≫ y ≫ ε = y ∧ (ε - x) ≫ y = ε)
    {e : p ⟶ p} (he0 : e ∈ Grading.deg p p 0) (he : e ≫ e = e)
    (hneg : ∀ d < 0, ∀ w ∈ Grading.deg p p d, e ≫ w ≫ e = 0)
    (hzero : ∀ w ∈ Grading.deg p p 0, ∀ x ∈ Grading.deg g g 0, ε ≫ x ≫ ε = x →
      ∃ y ∈ Grading.deg g g 0, ε ≫ y ≫ ε = y ∧ m x (e ≫ w ≫ e) = m y e)
    {x c : X ⟶ X} (hc : c.1 = m ε e) (hx : x ≫ x = x) (hxc : c ≫ x ≫ c = x) :
    x ∈ sumsThrough S X X ∨ c - x ∈ sumsThrough S X X := by
  let G (d : ℤ) : AddSubgroup (End g) := Grading.deg g g d
  let P (d : ℤ) : AddSubgroup (End p) := Grading.deg p p d
  let J : AddSubgroup (End X.1) := (sumsThrough S X X).map (AddSubgroup.subtype _)
  obtain ⟨N, hN⟩ := hbdd
  have hJ : ∀ x ∈ degreeZero X.1, ∀ z ∈ J, x * z ∈ J ∧ z * x ∈ J := by
    rintro x hx _ ⟨z, hz, rfl⟩
    let x' : X ⟶ X := ⟨x, Grading.mem_of_eq (sub_self _).symm (mem_degreeZero.1 hx)⟩
    exact ⟨⟨(z ≫ x' : X ⟶ X), sumsThrough_comp_mem hz x', rfl⟩,
      ⟨(x' ≫ z : X ⟶ X), comp_sumsThrough_mem hz x', rfl⟩⟩
  have hval : ∀ z : X ⟶ X, z.1 ∈ J → z ∈ sumsThrough S X X := by
    rintro z ⟨z', hz', e⟩
    rwa [← Subtype.ext e]
  have key := mem_or_sub_mem_of_isLocal (𝒜 := G) (ℬ := P) (m := m) (ε := ε) (e := e) hm
    (fun hs hs' => Grading.mem_of_eq (add_comm _ _) (Grading.comp_mem hs' hs))
    (fun hs hs' => Grading.mem_of_eq (add_comm _ _) (Grading.comp_mem hs' hs))
    (N := (-N).toNat) (fun d hd => hN d (by omega)) hε0 hε
    (fun s hs h => (hloc s hs h).imp (fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2, h3⟩)
      fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2, h3⟩) he0 he hneg
    (fun w hw s hs h => hzero w hw s hs h) (R₀ := degreeZero X.1) hm0
    hJ (f := x.1) (Grading.mem_of_eq (sub_self _) x.2) (congrArg Subtype.val hx) ?_ ?_
  · refine key.imp (hval x) fun h => hval (c - x) ?_
    change c.1 - x.1 ∈ J
    rw [hc]
    exact h
  · have h : c.1 ≫ x.1 ≫ c.1 = x.1 := congrArg Subtype.val hxc
    rw [hc] at h
    exact h
  · obtain ⟨y, hy, z, hz, h⟩ := hS x
    exact ⟨y, hy, z, hz, h.symm⟩

/-- Horizontal composition of endomorphisms. -/
def hcompHom {a b c : B} (g : a ⟶ b) (p : b ⟶ c) : End g →+ End p →+ End (g ≫ p) :=
  AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun w => hcomp₂B s w) fun w w' =>
    hcomp₂_add_right s w w') fun s s' => AddMonoidHom.ext fun w => hcomp₂_add_left s s' w

/-- An idempotent of the horizontal composite of idempotents of `g` and `p`, or its complement, is a
sum of composites through objects of `S`. -/
theorem mem_sumsThrough_or_of_left {g : a ⟶ b} {p : b ⟶ c} {S : (a ⟶ c) → Prop}
    (hS : ∀ x : g ≫ p ⟶ g ≫ p, ∃ y ∈ oppositeDegrees g.1 p.1,
      ∃ z ∈ sumsThrough S (g ≫ p) (g ≫ p), x.1 - y = z.1)
    (hbdd : ∃ N : ℤ, ∀ d < N, Grading.deg g.1 g.1 d = ⊥)
    {ε : g.1 ⟶ g.1} (hε0 : ε ∈ Grading.deg g.1 g.1 0) (hε : ε ≫ ε = ε)
    (hloc : ∀ x ∈ Grading.deg g.1 g.1 0, ε ≫ x ≫ ε = x →
      (∃ y ∈ Grading.deg g.1 g.1 0, ε ≫ y ≫ ε = y ∧ x ≫ y = ε) ∨
        ∃ y ∈ Grading.deg g.1 g.1 0, ε ≫ y ≫ ε = y ∧ (ε - x) ≫ y = ε)
    {e : p.1 ⟶ p.1} (he0 : e ∈ Grading.deg p.1 p.1 0) (he : e ≫ e = e)
    (hneg : ∀ d < 0, ∀ w ∈ Grading.deg p.1 p.1 d, e ≫ w ≫ e = 0)
    (hzero : ∀ w ∈ Grading.deg p.1 p.1 0, ∀ x ∈ Grading.deg g.1 g.1 0, ε ≫ x ≫ ε = x →
      ∃ y ∈ Grading.deg g.1 g.1 0, ε ≫ y ≫ ε = y ∧ hcomp₂B x (e ≫ w ≫ e) = hcomp₂B y e)
    {x c : g ≫ p ⟶ g ≫ p} (hc : c.1 = hcomp₂B ε e) (hx : x ≫ x = x) (hxc : c ≫ x ≫ c = x) :
    x ∈ sumsThrough S (g ≫ p) (g ≫ p) ∨ c - x ∈ sumsThrough S (g ≫ p) (g ≫ p) :=
  mem_sumsThrough_or_sub_mem (X := g ≫ p) (m := hcompHom g.1 p.1)
    (fun s s' w w' => (hcomp₂_comp s' s w' w).symm)
    (fun d _ hs _ hw => mem_degreeZero.2 <| Grading.mem_of_eq (add_neg_cancel d)
      (Grading.comp_mem (Grading.whiskerRight_mem p.1 hs) (Grading.whiskerLeft_mem g.1 hw)))
    hS hbdd hε0 hε hloc he0 he hneg hzero hc hx hxc

/-- An idempotent of the horizontal composite of idempotents of `p` and `g`, or its complement, is a
sum of composites through objects of `S`. -/
theorem mem_sumsThrough_or_of_right {p : a ⟶ b} {g : b ⟶ c} {S : (a ⟶ c) → Prop}
    (hS : ∀ x : p ≫ g ⟶ p ≫ g, ∃ y ∈ oppositeDegrees p.1 g.1,
      ∃ z ∈ sumsThrough S (p ≫ g) (p ≫ g), x.1 - y = z.1)
    (hbdd : ∃ N : ℤ, ∀ d < N, Grading.deg g.1 g.1 d = ⊥)
    {ε : g.1 ⟶ g.1} (hε0 : ε ∈ Grading.deg g.1 g.1 0) (hε : ε ≫ ε = ε)
    (hloc : ∀ x ∈ Grading.deg g.1 g.1 0, ε ≫ x ≫ ε = x →
      (∃ y ∈ Grading.deg g.1 g.1 0, ε ≫ y ≫ ε = y ∧ x ≫ y = ε) ∨
        ∃ y ∈ Grading.deg g.1 g.1 0, ε ≫ y ≫ ε = y ∧ (ε - x) ≫ y = ε)
    {e : p.1 ⟶ p.1} (he0 : e ∈ Grading.deg p.1 p.1 0) (he : e ≫ e = e)
    (hneg : ∀ d < 0, ∀ w ∈ Grading.deg p.1 p.1 d, e ≫ w ≫ e = 0)
    (hzero : ∀ w ∈ Grading.deg p.1 p.1 0, ∀ x ∈ Grading.deg g.1 g.1 0, ε ≫ x ≫ ε = x →
      ∃ y ∈ Grading.deg g.1 g.1 0, ε ≫ y ≫ ε = y ∧ hcomp₂B (e ≫ w ≫ e) x = hcomp₂B e y)
    {x c : p ≫ g ⟶ p ≫ g} (hc : c.1 = hcomp₂B e ε) (hx : x ≫ x = x) (hxc : c ≫ x ≫ c = x) :
    x ∈ sumsThrough S (p ≫ g) (p ≫ g) ∨ c - x ∈ sumsThrough S (p ≫ g) (p ≫ g) :=
  mem_sumsThrough_or_sub_mem (X := p ≫ g) (m := (hcompHom p.1 g.1).flip)
    (fun s s' w w' => (hcomp₂_comp w' w s' s).symm)
    (fun d _ hs _ hw => mem_degreeZero.2 <| Grading.mem_of_eq (neg_add_cancel d)
      (Grading.comp_mem (Grading.whiskerRight_mem g.1 hw) (Grading.whiskerLeft_mem p.1 hs)))
    (fun x => by
      obtain ⟨y, hy, h⟩ := hS x
      refine ⟨y, AddSubgroup.closure_mono ?_ hy, h⟩
      rintro _ ⟨d, w, hw, s, hs, rfl⟩
      exact ⟨-d, s, hs, w, by rwa [neg_neg], rfl⟩)
    hbdd hε0 hε hloc he0 he hneg hzero hc hx hxc

end Peel

end Supplements
