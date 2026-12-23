/-
Fullness and faithfulness up to bubbles of evaluations of the 2-category of Khovanov and Lauda,
reduced to words in the letters `F`.
-/
import Canon.Bicategory.LinearRepresentation
import Canon.Lemmas.Bicategory.EvaluationMate
import Canon.Lemmas.Bicategory.GradedIdEndAction
import Canon.Lemmas.KacMoody.Canonical.Sort
import Mathlib.Order.Filter.Finite

/-!
# Evaluations, reduced to words in the letters `F`

A linear representation of the shifted 1-morphisms of `U` and an object at a weight evaluate
the 2-morphisms between 1-morphisms out of that weight. If these evaluations are surjective
between the words in the letters `F`, they are surjective between all words; if, along a filter,
they vanish there only on the 2-morphisms divisible by an endomorphism of positive degree of
the identity of the weight, the same holds for all words.

* `KacMoody.U.surjective_app_of_lowering`: fullness.
* `KacMoody.U.eventually_mem_divisible_of_lowering`: faithfulness up to bubbles.
* `CategoryTheory.Bicategory.Grading.comp_comp_eq_zero_of_mem_divisible`: what is divisible is
  killed by idempotents that kill the lower degrees.
-/

universe u v w u' v'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory Filter

namespace CategoryTheory.Bicategory.Grading

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B}

/-- A 2-morphism of degree `n` divisible by an endomorphism of degree at least `1` is killed by
any two 2-morphisms that kill, from both sides, all 2-morphisms of degree less than `n`. -/
theorem comp_comp_eq_zero_of_mem_divisible {f f' g g' : a ⟶ b} {n : ℤ} {x : f' ⟶ g}
    (hx : x ∈ divisible f' g 1 n) (e : f ⟶ f') (e' : g ⟶ g')
    (hlow : ∀ m < n, ∀ y ∈ deg f' g m, e ≫ y ≫ e' = 0) : e ≫ x ≫ e' = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, π, η, hm, -, hη, rfl⟩ := hx
    rw [idEndAct_comp, comp_idEndAct, hlow _ (by omega) η hη, idEndAct_zero]
  | zero => rw [Limits.zero_comp, Limits.comp_zero]
  | add x y _ _ hx hy => rw [Preadditive.add_comp, Preadditive.comp_add, hx, hy, add_zero]
  | neg x _ hx => rw [Preadditive.neg_comp, Preadditive.comp_neg, hx, neg_zero]

/-- Whiskering on the right keeps divisibility. -/
theorem whiskerRight_mem_divisible {c : B} {f g : a ⟶ b} (r : b ⟶ c) {d n : ℤ} {x : f ⟶ g}
    (hx : x ∈ divisible f g d n) :
    x ▷ r ∈ divisible (f ≫ r) (g ≫ r) d n := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, π, η, hm, hπ, hη, rfl⟩ := hx
    rw [idEndAct_whiskerRight]
    exact idEndAct_mem_divisible hm hπ (whiskerRight_mem r hη)
  | zero =>
    have h0 : (0 : f ⟶ g) ▷ r = 0 := by
      have := LocallyPreadditive.add_whiskerRight (0 : f ⟶ g) 0 r
      rwa [add_zero, left_eq_add] at this
    rw [h0]
    exact zero_mem _
  | add x y _ _ hx hy => rw [LocallyPreadditive.add_whiskerRight]; exact add_mem hx hy
  | neg x _ hx =>
    have h0 : (-x) ▷ r = -(x ▷ r) := map_neg
      (AddMonoidHom.mk' (fun x : f ⟶ g => x ▷ r)
        fun x y => LocallyPreadditive.add_whiskerRight x y r) x
    rw [h0]
    exact neg_mem hx

/-- Composition with a homogeneous 2-morphism on the left keeps divisibility. -/
theorem comp_left_mem_divisible {f g g' : a ⟶ b} {i d n n' : ℤ} {u : f ⟶ g} {x : g ⟶ g'}
    (hu : u ∈ deg f g i) (hx : x ∈ divisible g g' d n) (hn : i + n = n') :
    u ≫ x ∈ divisible f g' d n' := by
  have h := comp_mem_divisible (deg_le_divisible_zero _ _ _ hu) hx
  rwa [zero_add, hn] at h

/-- Composition with a homogeneous 2-morphism on the right keeps divisibility. -/
theorem comp_right_mem_divisible {f g g' : a ⟶ b} {d n j n' : ℤ} {x : f ⟶ g} {v : g ⟶ g'}
    (hx : x ∈ divisible f g d n) (hv : v ∈ deg g g' j) (hn : n + j = n') :
    x ≫ v ∈ divisible f g' d n' := by
  have h := comp_mem_divisible hx (deg_le_divisible_zero _ _ _ hv)
  rwa [add_zero, hn] at h

end CategoryTheory.Bicategory.Grading

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)] {lam : X}

/-- Surjectivity of the evaluation passes to a 1-morphism whose identity is a sum of composites
through others. -/
theorem surjective_app_of_sum_comp {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    (Φ : Pseudofunctor B Cat.{v', u'}) [∀ a, Preadditive (Φ.obj a)]
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (x y : f ⟶ g),
      (Φ.map₂ (x + y)).toNatTrans = (Φ.map₂ x).toNatTrans + (Φ.map₂ y).toNatTrans)
    {a b : B} (X₀ : Φ.obj a) {f g : a ⟶ b} {T : Type} [Fintype T] (v : T → (a ⟶ b))
    (p : ∀ t, f ⟶ v t) (q : ∀ t, v t ⟶ f) (hsum : ∑ t, p t ≫ q t = 𝟙 f)
    (hv : ∀ t, Function.Surjective fun η : v t ⟶ g => (Φ.map₂ η).toNatTrans.app X₀) :
    Function.Surjective fun η : f ⟶ g => (Φ.map₂ η).toNatTrans.app X₀ := by
  intro z
  choose y hy using fun t => hv t ((Φ.map₂ (q t)).toNatTrans.app X₀ ≫ z)
  let ev : ∀ g' : a ⟶ b, (f ⟶ g') →+ ((Φ.map f).toFunctor.obj X₀ ⟶
      (Φ.map g').toFunctor.obj X₀) := fun g' =>
    AddMonoidHom.mk' (fun η => (Φ.map₂ η).toNatTrans.app X₀) fun η θ => by rw [hadd]; rfl
  refine ⟨∑ t, p t ≫ y t, ?_⟩
  change ev g (∑ t, p t ≫ y t) = z
  have h1 : ∀ t, ev g (p t ≫ y t) = ev f (p t ≫ q t) ≫ z := fun t => by
    simp [ev, hy t]
  rw [map_sum, Finset.sum_congr rfl fun t _ => h1 t, ← Preadditive.sum_comp, ← map_sum, hsum]
  simp [ev]

/-- The evaluations at an object are surjective between all words when they are between the
words in the letters `F`. -/
theorem surjective_app_of_lowering :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ (Φ : LinearRepresentation.{_, _, _, v', u'} k (Shifted (U k α h Q c)))
      (X₀ : Φ.obj (Shifted.mk (obj k α h Q c lam))),
      (∀ {b : Shifted (U k α h Q c)}
          (f g : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b),
          (∀ x ∈ f.1.1, x.1 = -1) → (∀ x ∈ g.1.1, x.1 = -1) →
          Function.Surjective fun η : f ⟶ g => (Φ.map₂ η).toNatTrans.app X₀) →
      ∀ {b : Shifted (U k α h Q c)}
        (f g : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b),
        Function.Surjective fun η : f ⟶ g => (Φ.map₂ η).toNatTrans.app X₀ := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro Φ X₀ hF
  refine forall_of_lowering C hα hQ0 hQ
    (fun f g => Function.Surjective fun η : f ⟶ g => (Φ.map₂ η).toNatTrans.app X₀)
    (fun f g T _ v p q hsum hv => surjective_app_of_sum_comp Φ.toPseudofunctor Φ.map₂_add X₀
      v p q hsum hv)
    (fun l r adj f g => Φ.toPseudofunctor.surjective_app_homEquiv₂_iff adj X₀) hF

/-- Along a filter, evaluations vanish only on the 2-morphisms divisible by an endomorphism of
positive degree of the identity, for all words, when they do for the words in the letters
`F`. -/
theorem eventually_mem_divisible_of_lowering :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {κ : Type*} (l : Filter κ)
      (Φ : κ → LinearRepresentation.{_, _, _, v', u'} k (Shifted (U k α h Q c)))
      (X₀ : ∀ m, (Φ m).obj (Shifted.mk (obj k α h Q c lam))),
      (∀ {b : Shifted (U k α h Q c)}
          (f g : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b),
          (∀ x ∈ f.1.1, x.1 = -1) → (∀ x ∈ g.1.1, x.1 = -1) →
          ∀ᶠ m in l, ∀ η : f ⟶ g, ((Φ m).map₂ η).toNatTrans.app (X₀ m) = 0 →
            η.1 ∈ Grading.divisible f.1 g.1 1 (f.2 - g.2)) →
      ∀ {b : Shifted (U k α h Q c)}
        (f g : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ b),
        ∀ᶠ m in l, ∀ η : f ⟶ g, ((Φ m).map₂ η).toNatTrans.app (X₀ m) = 0 →
          η.1 ∈ Grading.divisible f.1 g.1 1 (f.2 - g.2) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro κ l Φ X₀ hF
  refine forall_of_lowering C hα hQ0 hQ
    (fun f g => ∀ᶠ m in l, ∀ η : f ⟶ g, ((Φ m).map₂ η).toNatTrans.app (X₀ m) = 0 →
      η.1 ∈ Grading.divisible f.1 g.1 1 (f.2 - g.2))
    (fun {b} f g T _ v p q hsum hv => ?_) (fun {m₀ b} L R adj f g => ?_) hF
  · filter_upwards [eventually_all.2 hv] with m hm η hη
    have h1 : ∀ t, ((Φ m).map₂ (q t ≫ η)).toNatTrans.app (X₀ m) = 0 := fun t => by
      simp [hη]
    have e : η = ∑ t, p t ≫ q t ≫ η := by
      simp only [← Category.assoc]
      rw [← Preadditive.sum_comp, hsum, Category.id_comp]
    have hsub : ∀ u : f ⟶ g, (∃ t, u = p t ≫ q t ≫ η) →
        u.1 ∈ Grading.divisible f.1 g.1 1 (f.2 - g.2) := by
      rintro u ⟨t, rfl⟩
      exact Grading.comp_left_mem_divisible (p t).2 (hm t _ (h1 t)) (by omega)
    rw [e]
    exact Finset.sum_induction _ (fun u : f ⟶ g => u.1 ∈ Grading.divisible f.1 g.1 1 (f.2 - g.2))
      (fun _ _ => add_mem) (zero_mem _) fun t _ => hsub _ ⟨t, rfl⟩
  · refine eventually_congr (Eventually.of_forall fun m => ?_)
    constructor
    · intro hL η hη
      obtain ⟨y, rfl⟩ := adj.homEquiv₂.surjective η
      have hy := hL y (((Φ m).toPseudofunctor.app_homEquiv₂_eq_zero_iff adj (X₀ m) y).1 hη)
      rw [Adjunction.homEquiv₂_apply]
      exact Grading.comp_left_mem_divisible (ρ_ f).inv.2
        (Grading.comp_left_mem_divisible (f ◁ adj.unit).2
          (Grading.comp_left_mem_divisible (α_ f L R).inv.2
            (Grading.whiskerRight_mem_divisible R.1 hy) rfl) rfl)
        (by
          have h1 : ∀ {x y z : Shifted (U k α h Q c)} (u : x ⟶ y) (v : y ⟶ z),
              (u ≫ v).2 = u.2 + v.2 := fun _ _ => rfl
          have h2 : ∀ x : Shifted (U k α h Q c), (𝟙 x : x ⟶ x).2 = 0 := fun _ => rfl
          simp only [h1, h2]
          ring)
    · intro hR y hy
      have h0 := hR _ (((Φ m).toPseudofunctor.app_homEquiv₂_eq_zero_iff adj (X₀ m) y).2 hy)
      rw [← adj.homEquiv₂.symm_apply_apply y, Adjunction.homEquiv₂_symm_apply]
      exact Grading.comp_right_mem_divisible (Grading.whiskerRight_mem_divisible L.1 h0)
        ((α_ g R L).hom ≫ g ◁ adj.counit ≫ (ρ_ g).hom).2
        (by
          have h1 : ∀ {x y z : Shifted (U k α h Q c)} (u : x ⟶ y) (v : y ⟶ z),
              (u ≫ v).2 = u.2 + v.2 := fun _ _ => rfl
          simp only [h1]
          ring)

end KacMoody.U
