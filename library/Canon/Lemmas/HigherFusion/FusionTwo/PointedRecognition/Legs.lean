/-
Objects presented as sums of a family of objects without further 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.HomCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.Semisimple.FullImage

/-!
# Objects presented as sums of a family of simple objects

A family `X g` of objects of a linear bicategory is simple here when different members have only
zero 1-morphisms between them and every endomorphism of a member is a finite sum of identities,
which have scalar endomorphisms. An object with legs over a graded 2-vector space `A` is a sum
of the members `X (A.deg x)`. Then 2-morphisms out of it are families on the legs, and the legs
from one member generate the 1-morphisms from it.

## Main definitions and results

* `HigherFusion.IsSimpleFamily`: the hypothesis on the family.
* `HigherFusion.Legs`: the presentation.
* `HigherFusion.Legs.eq_of_whiskerLeft`, `HigherFusion.Legs.exists_whiskerLeft`: 2-morphisms out of
  the object.
* `HigherFusion.Legs.nonempty_decomposition`, `HigherFusion.Legs.homOrthogonal_legAt`,
  `HigherFusion.Legs.exists_smul_legAt`: the legs at one member.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion

variable {k : Type z} [Field k] {G : Type} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

variable (k) in
/-- A family of objects whose 1-morphisms are sums of identities, with scalar endomorphisms. -/
structure IsSimpleFamily (X : G → D) : Prop where
  /-- Different members have only zero 1-morphisms between them. -/
  isZero_hom {g h : G} (hgh : g ≠ h) (f : X g ⟶ X h) : IsZero f
  /-- The endomorphisms of an identity are scalars. -/
  exists_smul (g : G) (η : 𝟙 (X g) ⟶ 𝟙 (X g)) : ∃ c : k, η = c • 𝟙 _
  /-- The identities are nonzero. -/
  id_ne_zero (g : G) : 𝟙 (𝟙 (X g)) ≠ 0
  /-- Every endomorphism of a member is a sum of identities. -/
  decomposition (g : G) (f : X g ⟶ X g) :
    Nonempty (Decomposition (fun _ : Unit => 𝟙 (X g)) f)

variable (k) in
/-- Whiskering on the left passes through finite sums. -/
theorem whiskerLeft_finsetSum [LocallyLinear k D] {a b c : D} {ι : Type*} (s : Finset ι)
    (f : a ⟶ b) {g h : b ⟶ c} (η : ι → (g ⟶ h)) :
    f ◁ (∑ x ∈ s, η x) = ∑ x ∈ s, f ◁ η x :=
  have := precomp_additive k c f
  (precomp c f).map_sum η s

variable (k) in
/-- Whiskering on the right passes through finite sums. -/
theorem finsetSum_whiskerRight [LocallyLinear k D] {a b c : D} {ι : Type*} (s : Finset ι)
    {f g : a ⟶ b} (η : ι → (f ⟶ g)) (h : b ⟶ c) :
    (∑ x ∈ s, η x) ▷ h = ∑ x ∈ s, η x ▷ h :=
  have := postcomp_additive k a h
  (postcomp a h).map_sum η s

/-- A presentation of the object `a` as the sum of the members `X (A.deg x)`. -/
structure Legs (X : G → D) (A : GradedTwoVect k G) (a : D) where
  /-- The inclusions. -/
  leg : ∀ x, X (A.deg x) ⟶ a
  /-- The projections. -/
  proj : ∀ x, a ⟶ X (A.deg x)
  /-- An inclusion followed by its projection is the identity. -/
  unit : ∀ x, Nonempty (leg x ≫ proj x ≅ 𝟙 _)
  /-- Different summands are orthogonal. -/
  orth : ∀ x y, x ≠ y → IsZero (leg x ≫ proj y)
  /-- The summands exhaust the identity. -/
  total : ∃ (p : ∀ x, 𝟙 a ⟶ proj x ≫ leg x) (i : ∀ x, proj x ≫ leg x ⟶ 𝟙 a),
    ∑ x, p x ≫ i x = 𝟙 _

namespace Legs

variable {X : G → D} {A : GradedTwoVect k G} {a c : D} (L : Legs X A a)

/-- The inclusion of a summand as a 1-morphism out of the member of its degree. -/
def legAt (x : A.ι) : ∀ {g : G}, A.deg x = g → (X g ⟶ a)
  | _, rfl => L.leg x

/-- The projection to a summand as a 1-morphism to the member of its degree. -/
def projAt (x : A.ι) : ∀ {g : G}, A.deg x = g → (a ⟶ X g)
  | _, rfl => L.proj x

omit [Field k] [∀ a b : D, Linear k (a ⟶ b)] in
@[simp]
theorem legAt_rfl (x : A.ι) : L.legAt x rfl = L.leg x := rfl

omit [Field k] [∀ a b : D, Linear k (a ⟶ b)] in
@[simp]
theorem projAt_rfl (x : A.ι) : L.projAt x rfl = L.proj x := rfl

omit [Field k] [∀ a b : D, Linear k (a ⟶ b)] in
theorem unitAt (x : A.ι) {g : G} (h : A.deg x = g) :
    Nonempty (L.legAt x h ≫ L.projAt x h ≅ 𝟙 (X g)) := by
  subst h
  exact L.unit x

omit [Field k] [∀ a b : D, Linear k (a ⟶ b)] in
theorem isZero_legAt_proj {x y : A.ι} (hxy : x ≠ y) {g : G} (h : A.deg x = g) :
    IsZero (L.legAt x h ≫ L.proj y) := by
  subst h
  exact L.orth x y hxy

variable [LocallyLinear k D]

/-- The expansion of a 2-morphism out of the object along the summands. -/
theorem exists_expand {f f' : a ⟶ c} :
    ∃ (p : ∀ x, f ⟶ L.proj x ≫ L.leg x ≫ f) (i : ∀ x, L.proj x ≫ L.leg x ≫ f' ⟶ f'),
      ∀ η : f ⟶ f', η = ∑ x, p x ≫ L.proj x ◁ L.leg x ◁ η ≫ i x := by
  obtain ⟨p, i, h⟩ := L.total
  refine ⟨fun x => (λ_ f).inv ≫ p x ▷ f ≫ (α_ _ _ _).hom,
    fun x => (α_ _ _ _).inv ≫ i x ▷ f' ≫ (λ_ f').hom, fun η => ?_⟩
  have hx : ∀ x, ((λ_ f).inv ≫ p x ▷ f ≫ (α_ _ _ _).hom) ≫ L.proj x ◁ L.leg x ◁ η ≫
      (α_ _ _ _).inv ≫ i x ▷ f' ≫ (λ_ f').hom =
      (λ_ f).inv ≫ (p x ≫ i x) ▷ f ≫ (λ_ f).hom ≫ η := by
    intro x
    calc _ = 𝟙 _ ⊗≫ p x ▷ f ⊗≫ ((L.proj x ≫ L.leg x) ◁ η ≫ i x ▷ f') ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ p x ▷ f ⊗≫ i x ▷ f ⊗≫ η ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
      _ = _ := by bicategory
  rw [Finset.sum_congr rfl fun x _ => hx x, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← finsetSum_whiskerRight k, h]
  simp

include L in
/-- A 2-morphism out of the object is determined on the legs. -/
theorem eq_of_whiskerLeft {f f' : a ⟶ c} {η θ : f ⟶ f'}
    (h : ∀ x, L.leg x ◁ η = L.leg x ◁ θ) : η = θ := by
  obtain ⟨p, i, he⟩ := L.exists_expand (f := f) (f' := f')
  rw [he η, he θ]
  simp only [h]

include L in
/-- A 2-morphism into the object is determined on the projections. -/
theorem eq_of_whiskerRight {f f' : c ⟶ a} {η θ : f ⟶ f'}
    (h : ∀ x, η ▷ L.proj x = θ ▷ L.proj x) : η = θ := by
  obtain ⟨p, i, ht⟩ := L.total
  have key : ∀ η : f ⟶ f', η = ∑ x, 𝟙 _ ⊗≫ f ◁ p x ⊗≫ η ▷ L.proj x ▷ L.leg x ⊗≫ f' ◁ i x ⊗≫
      𝟙 _ := fun η => by
    have hx : ∀ x, 𝟙 _ ⊗≫ f ◁ p x ⊗≫ η ▷ L.proj x ▷ L.leg x ⊗≫ f' ◁ i x ⊗≫ 𝟙 _ =
        η ≫ (ρ_ f').inv ≫ f' ◁ (p x ≫ i x) ≫ (ρ_ f').hom := by
      intro x
      calc _ = 𝟙 _ ⊗≫ (f ◁ p x ≫ η ▷ (L.proj x ≫ L.leg x)) ⊗≫ f' ◁ i x ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [whisker_exchange]; bicategory
    rw [Finset.sum_congr rfl fun x _ => hx x, ← Preadditive.comp_sum, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, ← whiskerLeft_finsetSum k, ht]
    simp
  rw [key η, key θ]
  simp only [h]

/-- Legs at different summands have only the zero 2-morphism between them. -/
theorem eq_zero_legAt {x y : A.ι} (hxy : x ≠ y) {g : G} (h : A.deg x = g) (h' : A.deg y = g)
    (η : L.legAt x h ⟶ L.legAt y h') : η = 0 := by
  refine L.eq_of_whiskerRight fun z => ?_
  by_cases hz : x = z
  · subst hz
    exact (L.isZero_legAt_proj (Ne.symm hxy) h').eq_of_tgt _ _
  · exact (L.isZero_legAt_proj hz h).eq_of_src _ _

/-- The legs at one member are Hom-orthogonal. -/
theorem homOrthogonal_legAt (g : G) :
    HomOrthogonal fun x : {x : A.ι // A.deg x = g} => L.legAt x.1 x.2 := fun _ _ hxy =>
  ⟨fun η θ => (L.eq_zero_legAt (fun h => hxy (Subtype.ext h)) _ _ η).trans
    (L.eq_zero_legAt (fun h => hxy (Subtype.ext h)) _ _ θ).symm⟩

variable (hX : IsSimpleFamily k X)
include hX

/-- The endomorphisms of a leg are scalars. -/
theorem exists_smul_leg (x : A.ι) (η : L.leg x ⟶ L.leg x) : ∃ c : k, η = c • 𝟙 _ := by
  obtain ⟨e⟩ := L.unit x
  obtain ⟨c, hc⟩ := hX.exists_smul _ (e.inv ≫ η ▷ L.proj x ≫ e.hom)
  refine ⟨c, L.eq_of_whiskerRight fun y => ?_⟩
  by_cases hy : x = y
  · subst hy
    rw [LocallyLinear.smul_whiskerRight, id_whiskerRight,
      ← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc]
    refine hc.trans ?_
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Iso.inv_hom_id]
  · exact (L.orth x y hy).eq_of_src _ _

/-- The endomorphisms of a leg are scalars. -/
theorem exists_smul_legAt (x : A.ι) {g : G} (h : A.deg x = g) (η : L.legAt x h ⟶ L.legAt x h) :
    ∃ c : k, η = c • 𝟙 _ := by
  subst h
  exact L.exists_smul_leg hX x η

/-- A leg is not zero. -/
theorem id_legAt_ne_zero (x : A.ι) {g : G} (h : A.deg x = g) : 𝟙 (L.legAt x h) ≠ 0 := by
  subst h
  intro h0
  obtain ⟨e⟩ := L.unit x
  have hz : IsZero (L.leg x) := (IsZero.iff_id_eq_zero _).2 h0
  exact hX.id_ne_zero _ ((IsZero.iff_id_eq_zero _).1
    ((isZero_comp_left k hz (L.proj x)).of_iso e.symm))

/-- Every family of 2-morphisms on the legs comes from a 2-morphism out of the object. -/
theorem exists_whiskerLeft {f f' : a ⟶ c} (φ : ∀ x, L.leg x ≫ f ⟶ L.leg x ≫ f') :
    ∃ η : f ⟶ f', ∀ x, L.leg x ◁ η = φ x := by
  obtain ⟨p, i, ht⟩ := L.total
  refine ⟨∑ x, (λ_ f).inv ≫ p x ▷ f ≫ (α_ _ _ _).hom ≫ L.proj x ◁ φ x ≫ (α_ _ _ _).inv ≫
    i x ▷ f' ≫ (λ_ f').hom, fun y => ?_⟩
  rw [whiskerLeft_finsetSum k]
  obtain ⟨e⟩ := L.unit y
  -- only the summand at `y` is left
  have hz : ∀ x, x ≠ y → L.leg y ◁ ((λ_ f).inv ≫ p x ▷ f ≫ (α_ _ _ _).hom ≫ L.proj x ◁ φ x ≫
      (α_ _ _ _).inv ≫ i x ▷ f' ≫ (λ_ f').hom) = 0 := by
    intro x hx
    have h0 : L.leg y ◁ p x = 0 :=
      ((isZero_comp_left k (L.orth y x (Ne.symm hx)) (L.leg x)).of_iso
        (α_ _ _ _).symm).eq_zero_of_tgt _
    calc _ = 𝟙 _ ⊗≫ (L.leg y ◁ p x) ▷ f ⊗≫ (L.leg y ≫ L.proj x) ◁ φ x ⊗≫
          L.leg y ◁ i x ▷ f' ⊗≫ 𝟙 _ := by bicategory
      _ = 0 := by
        have := postcomp_additive k (X (A.deg y)) f
        rw [h0, show (0 : L.leg y ≫ 𝟙 a ⟶ L.leg y ≫ L.proj x ≫ L.leg x) ▷ f = 0 from
          (postcomp (X (A.deg y)) f).map_zero _ _]
        simp [bicategoricalComp]
  rw [Finset.sum_eq_single y (fun x _ hx => hz x hx) fun h => absurd (Finset.mem_univ _) h]
  -- the two legs of the summand at `y` are inverse scalars
  let s : L.leg y ⟶ L.leg y := 𝟙 _ ⊗≫ L.leg y ◁ p y ⊗≫ e.hom ▷ L.leg y ⊗≫ 𝟙 _
  let t : L.leg y ⟶ L.leg y := 𝟙 _ ⊗≫ e.inv ▷ L.leg y ⊗≫ L.leg y ◁ i y ⊗≫ 𝟙 _
  obtain ⟨cs, hcs⟩ := L.exists_smul_leg hX y s
  obtain ⟨ct, hct⟩ := L.exists_smul_leg hX y t
  have hst : s ≫ t = 𝟙 _ := by
    calc s ≫ t = 𝟙 _ ⊗≫ L.leg y ◁ p y ⊗≫ (e.hom ≫ e.inv) ▷ L.leg y ⊗≫ L.leg y ◁ i y ⊗≫ 𝟙 _ := by
          simp only [s, t]; bicategory
      _ = (ρ_ _).inv ≫ L.leg y ◁ (p y ≫ i y) ≫ (ρ_ _).hom := by
          rw [Iso.hom_inv_id]; bicategory
      _ = (ρ_ _).inv ≫ L.leg y ◁ (∑ x, p x ≫ i x) ≫ (ρ_ _).hom := by
          rw [whiskerLeft_finsetSum k, Finset.sum_eq_single y (fun x _ hx => ?_)
            fun h => absurd (Finset.mem_univ _) h]
          rw [whiskerLeft_comp, ((isZero_comp_left k (L.orth y x (Ne.symm hx)) (L.leg x)).of_iso
                (α_ _ _ _).symm).eq_zero_of_tgt (L.leg y ◁ p x), zero_comp]
      _ = _ := by rw [ht]; simp
  calc _ = 𝟙 _ ⊗≫ (L.leg y ◁ p y) ▷ f ⊗≫
        ((L.leg y ≫ L.proj y) ◁ φ y ≫ (e.hom ≫ e.inv) ▷ (L.leg y ≫ f')) ⊗≫
        L.leg y ◁ i y ▷ f' ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (L.leg y ◁ p y) ▷ f ⊗≫
        ((L.leg y ≫ L.proj y) ◁ φ y ≫ e.hom ▷ (L.leg y ≫ f')) ⊗≫
        e.inv ▷ (L.leg y ≫ f') ⊗≫ L.leg y ◁ i y ▷ f' ⊗≫ 𝟙 _ := by bicategory
    _ = s ▷ f ≫ φ y ≫ t ▷ f' := by
        rw [whisker_exchange]
        simp only [s, t]
        bicategory
    _ = φ y := by
        rw [hcs, hct, LocallyLinear.smul_whiskerRight, LocallyLinear.smul_whiskerRight]
        simp only [id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
          Category.comp_id, Category.id_comp, smul_smul]
        rw [hcs, hct, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at hst
        have h1 : cs * ct = 1 := by
          by_contra hne
          have h2 : (cs * ct - 1) • 𝟙 (L.leg y) = 0 := by rw [sub_smul, one_smul, hst, sub_self]
          exact L.id_legAt_ne_zero hX y rfl
            ((smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne))
        rw [mul_comm, h1, one_smul]

/-- Every 1-morphism from a member into the object is a sum of legs. -/
theorem nonempty_decomposition {g : G} (u : X g ⟶ a) :
    Nonempty (Decomposition (fun x : {x : A.ι // A.deg x = g} => L.legAt x.1 x.2) u) := by
  obtain ⟨P, I, hPI⟩ := L.total
  have hzero : ∀ x, A.deg x ≠ g → u ◁ (P x ≫ I x) = 0 := fun x hx => by
    rw [whiskerLeft_comp, ((isZero_comp_left k (hX.isZero_hom (Ne.symm hx) (u ≫ L.proj x))
      (L.leg x)).of_iso (α_ _ _ _).symm).eq_zero_of_tgt (u ◁ P x), zero_comp]
  choose PA IA hA using fun x : {x : A.ι // A.deg x = g} =>
    (show ∃ (P' : 𝟙 a ⟶ L.projAt x.1 x.2 ≫ L.legAt x.1 x.2)
        (I' : L.projAt x.1 x.2 ≫ L.legAt x.1 x.2 ⟶ 𝟙 a),
        P' ≫ I' = P x.1 ≫ I x.1 by
      obtain ⟨x, rfl⟩ := x
      exact ⟨P x, I x, rfl⟩)
  let d := fun x : {x : A.ι // A.deg x = g} => (hX.decomposition g (u ≫ L.projAt x.1 x.2)).some
  let p : ∀ t : Σ x, Fin (d x).n, u ⟶ L.legAt t.1.1 t.1.2 := fun t =>
    (ρ_ u).inv ≫ u ◁ PA t.1 ≫ (α_ _ _ _).inv ≫ (d t.1).π t.2 ▷ _ ≫ (λ_ _).hom
  let i : ∀ t : Σ x, Fin (d x).n, L.legAt t.1.1 t.1.2 ⟶ u := fun t =>
    (λ_ _).inv ≫ (d t.1).ι t.2 ▷ _ ≫ (α_ _ _ _).hom ≫ u ◁ IA t.1 ≫ (ρ_ u).hom
  have hsum : ∑ t, p t ≫ i t = 𝟙 u := by
    rw [Fintype.sum_sigma]
    have hx : ∀ x, ∑ j, p ⟨x, j⟩ ≫ i ⟨x, j⟩ = (ρ_ u).inv ≫ u ◁ (P x.1 ≫ I x.1) ≫ (ρ_ u).hom := by
      intro x
      have hj : ∀ j, p ⟨x, j⟩ ≫ i ⟨x, j⟩ = (ρ_ u).inv ≫ u ◁ PA x ≫ (α_ _ _ _).inv ≫
          ((d x).π j ≫ (d x).ι j) ▷ L.legAt x.1 x.2 ≫ (α_ _ _ _).hom ≫
            u ◁ IA x ≫ (ρ_ u).hom := fun j => by
        simp [p, i]
      rw [Finset.sum_congr rfl fun j _ => hj j]
      simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← finsetSum_whiskerRight k,
        (d x).total, id_whiskerRight]
      rw [← hA x, whiskerLeft_comp]
      simp
    rw [Finset.sum_congr rfl fun x _ => hx x, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      show (∑ x : {x : A.ι // A.deg x = g}, u ◁ (P x.1 ≫ I x.1)) =
        ∑ x, u ◁ (P x ≫ I x) from ?_, ← whiskerLeft_finsetSum k, hPI]
    · simp
    · refine (Finset.sum_subtype (Finset.univ.filter fun x => A.deg x = g) (by simp)
        (fun x => u ◁ (P x ≫ I x))).symm.trans (Finset.sum_filter_of_ne fun x _ hne => ?_)
      exact not_imp_comm.1 (hzero x) hne
  obtain ⟨T, hT, idx, α, β, h₁, h₂, h₃⟩ := exists_orthonormal_of_sum_comp_of_finset
    (L.homOrthogonal_legAt g) (fun x f => L.exists_smul_legAt hX x.1 x.2 f) Sigma.fst
    Finset.univ (𝟙 u) p i (Category.id_comp _) hsum
  exact Decomposition.nonempty_of_orthonormal idx α β h₁ h₂ h₃

end Legs

end HigherFusion

end
