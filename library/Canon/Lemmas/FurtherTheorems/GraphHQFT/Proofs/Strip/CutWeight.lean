/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressPart

/-!
# The weight of a graph that is cut at marked points

A ribbon graph is composed of two graphs which meet at marked points, where a coupon with one input
and one output is inserted.  If these coupons have the isomorphisms of the colours of both parts,
then the weight of the graph is the sum over the states of the marked points of the products of the
weights of both parts.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Splitting`: a ribbon graph that is composed of two.
* `FurtherTheory.GraphHQFT.Dress.Splitting`: a dressed graph that is composed of two.

## Main results

* `FurtherTheory.GraphHQFT.Dress.Splitting.openWeight_eq`: the weight of a graph that is cut.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function
open _root_.StateSum (sphericalTrace)
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

section Strand

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The trace of a composite as a sum over the standard vectors. -/
theorem sum_trace_mul_trace (hC : IsNonDegenerate C) {X Y : C} (x : X ⟶ Y) (y : Y ⟶ X) :
    ∑ n ∈ Finset.range (Module.finrank k (X ⟶ Y)), sphericalTrace k X (x ≫ covec k X Y n) *
      sphericalTrace k X (vec k X Y n ≫ y) = sphericalTrace k X (x ≫ y) := by
  conv_rhs => rw [← sum_vec (k := k) hC x, Preadditive.sum_comp, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [Linear.smul_comp, map_smul, smul_eq_mul]

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- **The weight of a coupon with one input and one output** that has an isomorphism of their
colours. -/
theorem couponWeight_tensorIso {m n : ℕ} (h : m = n) (hm : 1 = m) {A : Fin m → D} {B : Fin n → D}
    (φ : ∀ l, A l ≅ (𝟭 D).obj (B (l.cast h))) {i : Fin (m + 1) → C} {j : Fin (n + 1) → C}
    (h₀ : j 0 = i 0) (h₁ : i (Fin.succ ⟨0, by omega⟩) = j (Fin.succ ⟨0, by omega⟩))
    (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
    (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc) :
    couponWeight k F (tensorIso (𝟭 D) h φ).hom i j x y = sphericalTrace k (i 0)
      (x ⟨0, by omega⟩ ≫ F.map (φ ⟨0, by omega⟩).hom ▷ _ ≫ _ ◁ eqToHom h₁ ≫ y ⟨0, by omega⟩ ≫
        eqToHom h₀) := by
  subst hm h
  have h₂ : ∀ (U : D) (Y : C), F.obj U ◁ ((λ_ Y).inv ≫ ε F ▷ Y) ≫ (α_ _ _ _).inv ≫
      μ F U (𝟙_ D) ▷ Y = F.map (ρ_ U).inv ▷ Y := fun U Y => by
    have h := Functor.LaxMonoidal.right_unitality_inv F U
    rw [← h]
    monoidal
  have h₃ : ∀ (V : D) (Y : C), δ F V (𝟙_ D) ▷ Y ≫ (α_ _ _ _).hom ≫
      F.obj V ◁ (η F ▷ Y ≫ (λ_ Y).hom) = F.map (ρ_ V).hom ▷ Y := fun V Y => by
    have h := Functor.OplaxMonoidal.right_unitality_hom F V
    rw [← h]
    monoidal
  have key : ∀ {X Y Y' Z Z' : C} {U V : D} (x : X ⟶ F.obj U ⊗ Y) (φ : U ≅ V) (h : Y = Y')
      (y : F.obj V ⊗ Y' ⟶ Z) (z : Z ⟶ Z'), (x ≫ F.obj U ◁ ((λ_ Y).inv ≫ ε F ▷ Y) ≫
        (α_ _ _ _).inv ≫ μ F U (𝟙_ D) ▷ Y) ≫ F.map (φ.hom ⊗ₘ 𝟙 (𝟙_ D)) ▷ Y ≫
          F.obj (V ⊗ 𝟙_ D) ◁ eqToHom h ≫ (δ F V (𝟙_ D) ▷ Y' ≫ (α_ _ _ _).hom ≫
            F.obj V ◁ (η F ▷ Y' ≫ (λ_ Y').hom) ≫ y) ≫ z =
        x ≫ F.map φ.hom ▷ Y ≫ F.obj V ◁ eqToHom h ≫ y ≫ z := by
    intro X Y Y' Z Z' U V x φ h y z
    subst h
    rw [h₂, reassoc_of% h₃]
    simp
  have h₄ : (tensorIso (𝟭 D) rfl φ).hom = (φ 0).hom ⊗ₘ 𝟙 (𝟙_ D) := Category.comp_id _
  refine (dif_pos ⟨h₀, h₁⟩).trans (congrArg (sphericalTrace k (i 0)) ?_)
  rw [h₄]
  exact key (x 0) (φ 0) h₁ (y 0) (eqToHom h₀)

variable [RightRigidCategory D] [PivotalCategoryB D] {F}

omit [PivotalCategoryB D] in
theorem signedIso_id_trans {X Y Z : D} (f : X ≅ Y) (g : Y ≅ Z) {e e' e'' : Bool} (h₁ : e = e')
    (h₂ : e' = e'') (h₃ : e = e'') : (signedIso (𝟭 D) (Y := Z) (f ≪≫ g) h₃).hom =
      (signedIso (𝟭 D) (Y := Y) f h₁).hom ≫ (signedIso (𝟭 D) (Y := Z) g h₂).hom := by
  have h := signedIso_transIso (Functor.leftUnitor (𝟭 D)) (Y := Y) (Z := Z) f g h₁ h₂ h₃
  rw [transIso_id, transIso_id] at h
  exact congrArg Iso.hom h

/-- A strand that goes on behind a marked point, as a sum over the states of this point. -/
theorem trace_junction (hC : IsNonDegenerate C) {X₀ X₁ Y₀ Y₁ Z Z' : C} {U₀ U₁ V₀ V₁ : D}
    {e₀ e₁ e₀' e₁' : Bool} (hX₀ : Z = X₀) (hX₁ : X₁ = Z') (hZ : Z' = Z) (hY : Y₀ = Y₁)
    (x : X₀ ⟶ F.obj (signed (e₀ != false) U₀) ⊗ Y₀) (y : Y₁ ⟶ F.obj (signed (e₁ != false) U₁) ⊗ X₁)
    (ψ : U₀ ≅ U₁) (he : (e₀ != false) = (e₁ != true)) (φ₀ : U₀ ≅ V₀) (φ₁ : U₁ ≅ V₁) (hV : V₀ = V₁)
    (h : ψ ≪≫ φ₁ = φ₀ ≪≫ eqToIso hV) (he₀ : e₀ = e₀') (he₁ : e₁ = e₁')
    (h₀ : (e₀ != false) = (e₀' != false)) (h₁ : (e₁ != false) = (e₁' != false)) :
    sphericalTrace k Z ((eqToHom hX₀ ≫ x) ≫ F.map (signedIso (𝟭 D) (Y := U₁) ψ he).hom ▷ Y₀ ≫
      _ ◁ eqToHom hY ≫ (asOutput F U₁ e₁ y ≫ eqToHom hX₁) ≫ eqToHom hZ) =
    ∑ n ∈ Finset.range (Module.finrank k (X₀ ⟶ F.obj (signed (e₀' != false) V₀) ⊗ Y₀)),
      sphericalTrace k X₀
        ((x ≫ F.map (signedIso (𝟭 D) (Y := V₀) φ₀ h₀).hom ▷ Y₀) ≫ covec k _ _ n) *
      sphericalTrace k X₁ (vec k X₁ (F.obj (signed (e₁' != true) V₁) ⊗ Y₁) n ≫
        asOutput F V₁ e₁' (y ≫ F.map (signedIso (𝟭 D) (Y := V₁) φ₁ h₁).hom ▷ X₁)) := by
  subst hX₀ hZ hX₁ hY hV he₀ he₁
  obtain rfl : e₀ = !e₁ := by
    cases e₀ <;> cases e₁ <;> simp at he ⊢
  have h₂ : signedIso (𝟭 D) (Y := V₀) φ₀ h₀ = signedIso (𝟭 D) (Y := V₀) (ψ ≪≫ φ₁) h₀ := by
    rw [h]
    simp
  rw [← asOutput_comp F φ₁ rfl rfl h₁ y, h₂]
  cases e₁
  all_goals
    have h₃ := signedIso_id_trans ψ φ₁ he rfl h₀
    refine Eq.trans ?_ (sum_trace_mul_trace hC _ _).symm
    refine congrArg (sphericalTrace k _) ?_
    rw [h₃]
    simp

end Strand

/-- A product of finite sums over numbers, where both factors have a common state. -/
theorem finsum_mul_finsum {k : Type*} [Field k] {X Y M : Type*} [Finite X] [Finite Y] [Finite M]
    {A : (M → ℕ) → (X → ℕ) → k} {B : (M → ℕ) → (Y → ℕ) → k} (a : X → ℕ) (b : Y → ℕ) (c : M → ℕ)
    (hA : ∀ n m r, a r ≤ m r → A n m = 0) (hB : ∀ n m r, b r ≤ m r → B n m = 0)
    (hc : ∀ n m r, c r ≤ n r → A n m = 0) :
    ∑ᶠ n, (∑ᶠ m, A n m) * ∑ᶠ m, B n m = ∑ᶠ p : (X → ℕ) × (Y → ℕ), ∑ᶠ n, A n p.1 * B n p.2 := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite M
  have h₁ : ∀ p : (X → ℕ) × (Y → ℕ), ∑ᶠ n, A n p.1 * B n p.2 =
      ∑ n ∈ Fintype.piFinset fun r => Finset.range (c r), A n p.1 * B n p.2 := fun p =>
    finsum_eq_sum_piFinset c fun n r hn => by rw [hc n _ r hn, zero_mul]
  have h₂ : ∀ n, ∑ᶠ m, A n m = ∑ m ∈ Fintype.piFinset fun r => Finset.range (a r), A n m :=
    fun n => finsum_eq_sum_piFinset a (hA n)
  have h₃ : ∀ n, ∑ᶠ m, B n m = ∑ m ∈ Fintype.piFinset fun r => Finset.range (b r), B n m :=
    fun n => finsum_eq_sum_piFinset b (hB n)
  rw [finsum_eq_sum_piFinset c fun n r hn => by
      rw [h₂, Finset.sum_eq_zero fun m _ => hc n m r hn, zero_mul],
    finsum_eq_sum_of_support_subset (s := (Fintype.piFinset fun r => Finset.range (a r)) ×ˢ
      Fintype.piFinset fun r => Finset.range (b r)) _ fun p hp => ?_]
  · simp only [h₁, h₂, h₃, Finset.sum_product, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact Finset.sum_comm
  · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_range]
    refine ⟨fun r => not_le.1 fun h => hp ?_, fun r => not_le.1 fun h => hp ?_⟩
    · exact finsum_eq_zero_of_forall_eq_zero fun n => by rw [hA n _ r h, zero_mul]
    · exact finsum_eq_zero_of_forall_eq_zero fun n => by rw [hB n _ r h, mul_zero]

/-- A product of sums over the states of some points, as a sum of products. -/
theorem prod_sum_eq_finsum {k : Type*} [Field k] {M : Type*} [Fintype M] (N : M → ℕ)
    {p : M → ℕ → k} (hp : ∀ a n, N a ≤ n → p a n = 0) (q : M → ℕ → k) (c₀ c₁ e₀ e₁ : k) :
    (∏ a, ∑ n ∈ Finset.range (N a), p a n * q a n) * (c₀ * c₁) * (e₀ * e₁) =
      ∑ᶠ n : M → ℕ, c₀ * (e₀ * ∏ a, p a (n a)) * (c₁ * ((∏ a, q a (n a)) * e₁)) := by
  classical
  rw [Finset.prod_univ_sum, finsum_eq_sum_piFinset N fun n a hn => by
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (hp a _ hn)]
    ring, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

variable {W W₀ W₁ : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {Γ₀ : RibbonGraph W₀}
  {Γ₁ : RibbonGraph W₁} {L M N : Type} {tip₀ : L ⊕ M → Fin Γ₀.arcs × Bool}
  {tip₁ : M ⊕ N → Fin Γ₁.arcs × Bool} {tip : L ⊕ N → Fin Γ.arcs × Bool}

variable (tip₀ tip₁ Γ) in
/-- **A ribbon graph that is composed of two others**, which meet at the points of `M`.  At each of
them a coupon is inserted, with the arc of the first graph at its bottom base and that of the second
one at its top base. -/
structure RibbonGraph.Splitting where
  /-- The arcs of the first graph. -/
  arc₀ : Fin Γ₀.arcs → Fin Γ.arcs
  /-- The arcs of the second graph. -/
  arc₁ : Fin Γ₁.arcs → Fin Γ.arcs
  /-- The coupons of the first graph. -/
  coupon₀ : Fin Γ₀.coupons → Fin Γ.coupons
  /-- The coupons of the second graph. -/
  coupon₁ : Fin Γ₁.coupons → Fin Γ.coupons
  /-- The inserted coupons. -/
  junction : M → Fin Γ.coupons
  legs₀ : ∀ c top, Γ.legs (coupon₀ c) top = (Γ₀.legs c top).map (Prod.map arc₀ id)
  legs₁ : ∀ c top, Γ.legs (coupon₁ c) top = (Γ₁.legs c top).map (Prod.map arc₁ id)
  legs_bottom : ∀ a, Γ.legs (junction a) false = [Prod.map arc₀ id (tip₀ (.inr a))]
  legs_top : ∀ a, Γ.legs (junction a) true = [Prod.map arc₁ id (tip₁ (.inl a))]
  bijective_arc : Bijective (Sum.elim arc₀ arc₁)
  bijective_coupon : Bijective (Sum.elim junction (Sum.elim coupon₀ coupon₁))
  sign_eq : ∀ a, (tip₁ (.inl a)).2 = !(tip₀ (.inr a)).2

namespace RibbonGraph.Splitting

variable (K : Splitting Γ tip₀ tip₁) (a : M)

theorem length_bottom : (Γ.legs (K.junction a) false).length = 1 :=
  congrArg List.length (K.legs_bottom a)

theorem length_top : (Γ.legs (K.junction a) true).length = 1 :=
  congrArg List.length (K.legs_top a)

theorem length_eq :
    (Γ.legs (K.junction a) false).length = (Γ.legs (K.junction a) true).length :=
  (K.length_bottom a).trans (K.length_top a).symm

theorem sign_eq_get (i : Fin (Γ.legs (K.junction a) false).length) :
    (((Γ.legs (K.junction a) false).get i).2 != false) =
      (((Γ.legs (K.junction a) true).get (i.cast (K.length_eq a))).2 != true) := by
  have h := K.sign_eq a
  simp [K.legs_bottom, K.legs_top, h]

/-- The place at the bottom base of an inserted coupon. -/
def bottom : Γ.Leg :=
  ⟨K.junction a, false, ⟨0, (K.length_bottom a).symm ▸ zero_lt_one⟩⟩

/-- The place at the top base of an inserted coupon. -/
def top : Γ.Leg :=
  ⟨K.junction a, true, ⟨0, (K.length_top a).symm ▸ zero_lt_one⟩⟩

/-- The free ends of the first graph. -/
def free₀ : L ⊕ M → Γ.Leg ⊕ (L ⊕ N) :=
  Sum.elim (fun l => .inr (.inl l)) fun a => .inl (K.bottom a)

/-- The free ends of the second graph. -/
def free₁ : M ⊕ N → Γ.Leg ⊕ (L ⊕ N) :=
  Sum.elim (fun a => .inl (K.top a)) fun n => .inr (.inr n)

/-- The ends of the arcs of the first graph. -/
abbrev place₀ : Γ₀.Leg ⊕ (L ⊕ M) → Γ.Leg ⊕ (L ⊕ N) :=
  mapPlace K.legs₀ K.free₀

/-- The ends of the arcs of the second graph. -/
abbrev place₁ : Γ₁.Leg ⊕ (M ⊕ N) → Γ.Leg ⊕ (L ⊕ N) :=
  mapPlace K.legs₁ K.free₁

end RibbonGraph.Splitting

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] {F : D ⥤ C}

namespace Dress

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] [F.Monoidal] {ι : Type}
  [Finite ι] {last : ι → Fin Γ.arcs × Bool} (d : Dress F Γ last)
  {ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C} (hm : IsMatched fun l => ob (.inl l))

theorem value_eq_zero (out : ι → Bool) (b : ι → ℕ) {y : ∀ h, d.Strand ob h} {h : Γ.Leg ⊕ ι}
    (hy : y h = 0) : d.value (k := k) out b hm y = 0 := by
  obtain ⟨Θ, hΘ⟩ := d.exists_value (k := k) out b hm
  rw [← hΘ]
  exact Θ.map_coord_zero h hy

/-- The states of the arcs in their middles are bounded. -/
theorem exists_forall_value_eq_zero {ρ : Γ.Flank → Bool} {s : Γ.Leg ⊕ ι → Bool → Bool → ℕ}
    (ht : Bijective (endOf last)) {V : Fin Γ.arcs → D} (φ : ∀ r, V r ≅ d.mid r) :
    ∃ N : Fin Γ.arcs → ℕ, ∀ (m : Fin Γ.arcs → ℕ) r, N r ≤ m r → ∀ out b,
      d.value (k := k) out b hm (fun h => halfStrand k
        (fun L R => fromMiddle k F (V (endOf last h).1) (m (endOf last h).1) L R (endOf last h).2 ≫
          F.map (signedIso (𝟭 D) (Y := d.mid _) (φ _) rfl).hom ▷ R)
        (d.pass h) (fun o => ρ (endOf last h, !o)) (ob h) (s h)) = 0 := by
  choose l hl using fun r => ht.2 (r, true)
  refine ⟨fun r => Module.finrank k
    (ob (l r) false true (bif ρ (endOf last (l r), false) then 0 else 2) ⟶
      F.obj (V (endOf last (l r)).1) ⊗
        ob (l r) false false (bif ρ (endOf last (l r), true) then 0 else 2)),
    fun m r hr out b => d.value_eq_zero hm out b (h := l r) ?_⟩
  have h₁ : ∀ {V : D} {e : Bool} (_ : e = true) {X Y : C} {n : ℕ}
      (_ : Module.finrank k (X ⟶ F.obj V ⊗ Y) ≤ n), fromMiddle k F V n X Y e = 0 := by
    rintro V _ rfl X Y n h
    exact vec_eq_zero h
  refine (congrArg (strand _ · _ _) ((congrArg (· ≫ _) (h₁ (congrArg Prod.snd (hl r)) ?_)).trans
    Limits.zero_comp)).trans (isLinearMap_strand k _ _ _).map_zero
  exact hr.trans_eq (congrArg m (congrArg Prod.fst (hl r)).symm)

end Dress

/-- **A dressed graph that is composed of two others**: at the inserted coupons it has the
composites of the isomorphisms with the colours of both parts. -/
structure Dress.Splitting (K : RibbonGraph.Splitting Γ tip₀ tip₁) (d₀ : Dress F Γ₀ tip₀)
    (d₁ : Dress F Γ₁ tip₁) (d : Dress F Γ tip) where
  /-- The first part. -/
  part₀ : d₀.Part d K.legs₀ K.free₀
  /-- The second part. -/
  part₁ : d₁.Part d K.legs₁ K.free₁
  near₀ : ∀ l, ∃ e, part₀.near (.inr (.inl l)) = eqToIso e
  near₁ : ∀ n, ∃ e, part₁.near (.inr (.inr n)) = eqToIso e
  near_eq : ∀ a, d₀.near (.inr (.inr a)) = d₁.near (.inr (.inl a))
  hom_eq : ∀ a, ∃ ψ : ∀ i, d.near (.inl ⟨K.junction a, false, i⟩) ≅
      (𝟭 D).obj (d.near (.inl ⟨K.junction a, true, i.cast (K.length_eq a)⟩)),
    d.hom (K.junction a) = (tensorIso (𝟭 D)
      (Y := fun i => signed (((Γ.legs (K.junction a) true).get i).2 != true)
        (d.near (.inl ⟨_, _, i⟩)))
      (K.length_eq a) fun i => signedIso (𝟭 D) (ψ i) (K.sign_eq_get a i)).hom ∧
    ψ (K.bottom a).2.2 ≪≫ part₁.near (.inr (.inl a)) =
      part₀.near (.inr (.inr a)) ≪≫ eqToIso (near_eq a)

namespace Dress.Splitting

variable {K : RibbonGraph.Splitting Γ tip₀ tip₁} {d₀ : Dress F Γ₀ tip₀} {d₁ : Dress F Γ₁ tip₁}
  {d : Dress F Γ tip} (I : Splitting K d₀ d₁ d) [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [F.Monoidal] {γ : Grading G C} (hγ : γ.IsGFusion k)
  {ob : Γ.Leg ⊕ (L ⊕ N) → Bool → Bool → Fin 3 → C} (hm : IsMatched fun l => ob (.inl l))
  (hr : ∀ a, ob (.inl (K.bottom a)) true false 1 = ob (.inl (K.top a)) true true 1)

include hγ hr in
/-- **The weight of an inserted coupon** as a sum over the states of the marked point. -/
theorem couponWeight_junction (y : ∀ h, d.Strand ob h) (a : M) :
    couponWeight k F (d.hom (K.junction a)) _ _
      (fun i => d.input hm (K.junction a) i (y (.inl ⟨K.junction a, false, i⟩)))
      (fun i => d.output hm (K.junction a) i (y (.inl ⟨K.junction a, true, i⟩))) =
    ∑ n ∈ Finset.range (Module.finrank k (d₀.Strand (fun h => ob (K.place₀ h)) (.inr (.inr a)))),
      sphericalTrace k _
        ((y (.inl (K.bottom a)) ≫ I.part₀.nearHom (.inr (.inr a)) ▷ _) ≫ covec k _ _ n) *
      sphericalTrace k _ (vec k _ _ n ≫ asOutput F (d₁.near (.inr (.inl a))) (tip₁ (.inl a)).2
        (y (.inl (K.top a)) ≫ I.part₁.nearHom (.inr (.inl a)) ▷ _)) := by
  obtain ⟨ψ, hψ, h⟩ := I.hom_eq a
  rw [hψ, couponWeight_tensorIso F (K.length_eq a) (K.length_bottom a).symm _ rfl (hr a)]
  exact trace_junction hγ.isNonDegenerate (hm.bottom (K.junction a) (K.bottom a).2.2)
    (hm.top (K.junction a) (K.top a).2.2).symm rfl (hr a) (y (.inl (K.bottom a)))
    (y (.inl (K.top a))) (ψ (K.bottom a).2.2) _ (I.part₀.near (.inr (.inr a)))
    (I.part₁.near (.inr (.inl a))) (I.near_eq a) h
    (congrArg Prod.snd (I.part₀.endOf_eq (.inr (.inr a))))
    (congrArg Prod.snd (I.part₁.endOf_eq (.inr (.inl a)))) _ _

variable (b : L ⊕ N → ℕ)

include hγ hr in
/-- **The value of vectors of the strands** of a composed graph as a sum over the states of the
marked points. -/
theorem value_eq [Finite L] [Finite M] [Finite N] (y : ∀ h, d.Strand ob h) :
    d.value (k := k) (Sum.elim (fun _ => false) fun _ => true) b hm y = ∑ᶠ n : M → ℕ,
      d₀.value (ob := fun h => ob (K.place₀ h)) (Sum.elim (fun _ => false) fun _ => true)
        (Sum.elim (fun l => b (.inl l)) n) hm.comp_mapLeg
          (fun h => y (K.place₀ h) ≫ I.part₀.nearHom h ▷ _) *
      d₁.value (ob := fun h => ob (K.place₁ h)) (Sum.elim (fun _ => false) fun _ => true)
        (Sum.elim n fun l => b (.inr l)) hm.comp_mapLeg
          (fun h => y (K.place₁ h) ≫ I.part₁.nearHom h ▷ _) := by
  classical
  have := Fintype.ofFinite L
  have := Fintype.ofFinite M
  have := Fintype.ofFinite N
  have hprod : ∀ f : Fin Γ.coupons → k, ∏ c, f c =
      (∏ a, f (K.junction a)) * ((∏ c, f (K.coupon₀ c)) * ∏ c, f (K.coupon₁ c)) := fun f =>
    ((Equiv.ofBijective _ K.bijective_coupon).prod_comp f).symm.trans
      (by simp [Fintype.prod_sum_type])
  simp only [value, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  rw [hprod]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ =>
    I.couponWeight_junction hγ hm hr y a) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ =>
      I.part₀.couponWeight_eq hm hm.comp_mapLeg y c) (Finset.prod_congr rfl fun c _ =>
        I.part₁.couponWeight_eq hm hm.comp_mapLeg y c))) (congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun l _ => endTrace_eq (I.near₀ l)
            (congrArg Prod.snd (I.part₀.endOf_eq (.inr (.inl l))))
              (congrArg (·.2 != false) (I.part₀.endOf_eq (.inr (.inl l)))) (y (.inr (.inl l))) _ _)
          (Finset.prod_congr rfl fun n _ => endTrace_eq (I.near₁ n)
            (congrArg Prod.snd (I.part₁.endOf_eq (.inr (.inr n))))
              (congrArg (·.2 != false) (I.part₁.endOf_eq (.inr (.inr n)))) (y (.inr (.inr n)))
                _ _))).trans ?_
  refine (prod_sum_eq_finsum _ (fun a n hn => ?_) _ _ _ _ _).trans (finsum_congr fun n => rfl)
  exact (congrArg _ ((congrArg _ (covec_eq_zero hn)).trans Limits.comp_zero)).trans (map_zero _)

variable (ρ : Γ.Flank → Bool) {X Y : Fin Γ.arcs → C} (hj : IsJoined tip ρ ob X Y)
  (ht₀ : Bijective (endOf tip₀)) (ht₁ : Bijective (endOf tip₁))
  (s : Γ.Leg ⊕ (L ⊕ N) → Bool → Bool → ℕ)

include I hγ hm hr hj ht₀ ht₁ in
/-- **The weight of a composed graph** is the sum over the states of the marked points of the
products of the weights of both parts. -/
theorem openWeight_eq [Finite L] [Finite M] [Finite N] :
    d.openWeight (k := k) ρ (Sum.elim (fun _ => false) fun _ => true) b ob s = ∑ᶠ n : M → ℕ,
      d₀.openWeight (fun a => ρ (Prod.map K.arc₀ id a.1, a.2))
        (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun l => b (.inl l)) n)
          (fun h => ob (K.place₀ h)) (fun h => s (K.place₀ h)) *
      d₁.openWeight (fun a => ρ (Prod.map K.arc₁ id a.1, a.2))
        (Sum.elim (fun _ => false) fun _ => true) (Sum.elim n fun l => b (.inr l))
          (fun h => ob (K.place₁ h)) fun h => s (K.place₁ h) := by
  have hm₀ : IsMatched fun l => ob (K.place₀ (.inl l)) := hm.comp_mapLeg
  have hm₁ : IsMatched fun l => ob (K.place₁ (.inl l)) := hm.comp_mapLeg
  refine Eq.trans ?_ (finsum_congr fun n => congrArg₂ (· * ·)
    ((d₀.openWeight_eq (ob := fun h => ob (K.place₀ h)) _ _ _ _ hm₀ hγ).trans
      (d₀.sum_mid_iso _ _ _ hm₀ hγ (I.part₀.isJoined hj) ht₀ fun r => I.part₀.mid r _ rfl))
    ((d₁.openWeight_eq (ob := fun h => ob (K.place₁ h)) _ _ _ _ hm₁ hγ).trans
      (d₁.sum_mid_iso _ _ _ hm₁ hγ (I.part₁.isJoined hj) ht₁ fun r => I.part₁.mid r _ rfl))).symm
  obtain ⟨N₀, hN₀⟩ := d₀.exists_forall_value_eq_zero (k := k) (ob := fun h => ob (K.place₀ h)) hm₀
    (ρ := fun a => ρ (Prod.map K.arc₀ id a.1, a.2)) (s := fun h => s (K.place₀ h)) ht₀
      fun r => I.part₀.mid r _ rfl
  obtain ⟨N₁, hN₁⟩ := d₁.exists_forall_value_eq_zero (k := k) (ob := fun h => ob (K.place₁ h)) hm₁
    (ρ := fun a => ρ (Prod.map K.arc₁ id a.1, a.2)) (s := fun h => s (K.place₁ h)) ht₁
      fun r => I.part₁.mid r _ rfl
  refine Eq.trans ?_ (finsum_mul_finsum N₀ N₁
    (fun a => Module.finrank k (d₀.Strand (fun h => ob (K.place₀ h)) (.inr (.inr a))))
      (fun n m r h => hN₀ m r h _ _) (fun n m r h => hN₁ m r h _ _) fun n m a h => ?_).symm
  · rw [d.openWeight_eq ρ _ b s hm hγ]
    let E : (Fin Γ.arcs → ℕ) ≃ (Fin Γ₀.arcs → ℕ) × (Fin Γ₁.arcs → ℕ) :=
      ((Equiv.ofBijective _ K.bijective_arc).symm.arrowCongr (Equiv.refl ℕ)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _)
    refine Eq.trans (finsum_congr fun m => ?_) (finsum_comp_equiv E)
    refine (I.value_eq hγ hm hr b _).trans (finsum_congr fun n => ?_)
    exact congrArg₂ (· * ·) (congrArg _ (funext fun h => I.part₀.strandVec_comp ρ s m h))
      (congrArg _ (funext fun h => I.part₁.strandVec_comp ρ s m h))
  · have := Fintype.ofFinite (L ⊕ M)
    refine mul_eq_zero_of_right _ ?_
    rw [finprod_eq_prod_of_fintype]
    refine Finset.prod_eq_zero (Finset.mem_univ (.inr a)) ?_
    exact (congrArg _ ((congrArg _ (covec_eq_zero h)).trans Limits.comp_zero)).trans (map_zero _)

end Dress.Splitting

end FurtherTheory.GraphHQFT

end
