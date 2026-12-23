/-
Kelly products of semisimple categories.
-/
import Canon.Lemmas.FurtherProofs.CatC.SemisimpleFunctors
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Kelly products of semisimple categories

A functor of several variables in semisimple categories, linear in some of the variables and
independent of the others, is a Kelly product of the former when it enumerates the simple objects of
a semisimple category by families of simple objects.

## Main results

* `FurtherProofs.CatC.isKelly_of_isSimpleBasis`: the criterion.
-/

open CategoryTheory CategoryTheory.Limits

universe v u u'

namespace FurtherProofs.CatC

variable {ι : Type} {A : ι → Type u} [∀ i, Category.{v} (A i)]

/-- A morphism with one coordinate left open factors through a slot. -/
private theorem exists_slot_comp {a b : ∀ j, A j} (f : a ⟶ b) [DecidableEq ι] (i : ι) :
    ∃ (φ : A i ⥤ ∀ j, A j) (u : a ⟶ φ.obj (a i)) (w : φ.obj (b i) ⟶ b), IsSlot i φ ∧
      ∀ x : a i ⟶ b i, (Function.update f i x : a ⟶ b) = u ≫ φ.map x ≫ w := by
  obtain ⟨F, hi, hF⟩ : ∃ F : ∀ j, A i ⥤ A j, F i = 𝟭 (A i) ∧
      ∀ j ≠ i, F j = (Functor.const (A i)).obj (a j) :=
    ⟨Function.update (fun j => (Functor.const (A i)).obj (a j)) i (𝟭 (A i)),
      Function.update_self .., fun j hj => Function.update_of_ne hj ..⟩
  have h : ∀ j, ∃ (u : a j ⟶ (F j).obj (a i)) (w : (F j).obj (b i) ⟶ b j),
      ∀ x : a i ⟶ b i, (Function.update f i x : a ⟶ b) j = u ≫ (F j).map x ≫ w := fun j => by
    by_cases hj : j = i
    · subst hj
      rw [hi]
      exact ⟨𝟙 _, 𝟙 _, fun x => by simp⟩
    · rw [hF j hj]
      exact ⟨𝟙 _, f j, fun x => by simp [Function.update_of_ne hj]⟩
  choose u w h using h
  exact ⟨Functor.pi' F, u, w, ⟨⟨eqToIso hi⟩, fun j hj => ⟨a j, ⟨eqToIso (hF j hj)⟩⟩⟩,
    fun x => funext fun j => h j x⟩

variable [∀ i, Preadditive (A i)] [∀ i, Linear ℂ (A i)] {S : Set ι} {E : Type u'}
  [Category.{v} E] [Preadditive E] [Linear ℂ E] {T : (∀ i, A i) ⥤ E}

/-- A functor of several variables that is linear in those in `S` and does not depend on the others
is multilinear on morphisms. -/
theorem exists_multilinearMap
    (hT : ∀ i ∈ S, ∀ φ : A i ⥤ ∀ j, A j, IsSlot i φ →
      ∃ _ : (φ ⋙ T).Additive, (φ ⋙ T).Linear ℂ)
    (hi : ∀ {a b : ∀ i, A i} (f : a ⟶ b), (∀ i ∈ S, IsIso (f i)) → IsIso (T.map f))
    (a b : ∀ i, A i) : ∃ L : MultilinearMap ℂ (fun i : S => (a i ⟶ b i)) (T.obj a ⟶ T.obj b),
      ∀ f : a ⟶ b, L (fun i => f i) = T.map f := by
  classical
  let e : (∀ i : S, a i ⟶ b i) → (a ⟶ b) := fun m j => if h : j ∈ S then m ⟨j, h⟩ else 0
  have he : ∀ m (i : S) x, e (Function.update m i x) = Function.update (e m) i x := fun m i x => by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [e]
    · by_cases h : j ∈ S
      · have : (⟨j, h⟩ : S) ≠ i := fun h' => hj (congrArg Subtype.val h')
        simp [e, h, Function.update_of_ne hj, Function.update_of_ne this]
      · simp [e, h, Function.update_of_ne hj]
  refine ⟨MultilinearMap.mk' (fun m => T.map (e m)) (fun m i x y => ?_) (fun m i z x => ?_),
    fun f => ?_⟩
  · obtain ⟨φ, u, w, hφ, h⟩ := exists_slot_comp (e m) (i : ι)
    obtain ⟨h1, -⟩ := hT i i.2 φ hφ
    have h3 : T.map (φ.map (x + y)) = T.map (φ.map x) + T.map (φ.map y) := h1.map_add
    simp only [he, h, T.map_comp, h3, Preadditive.comp_add, Preadditive.add_comp]
  · obtain ⟨φ, u, w, hφ, h⟩ := exists_slot_comp (e m) (i : ι)
    obtain ⟨-, h2⟩ := hT i i.2 φ hφ
    have h3 : T.map (φ.map (z • x)) = z • T.map (φ.map x) := h2.map_smul x z
    simp only [he, h, T.map_comp, h3, Linear.comp_smul, Linear.smul_comp]
  · let g : b ⟶ b := fun j => if j ∈ S then 𝟙 _ else 0
    have hg : IsIso (T.map g) := hi g fun i h => by
      simp only [g, h, if_true]
      infer_instance
    have h1 : e (fun i => f i) ≫ g = f ≫ g := by
      funext j
      by_cases h : j ∈ S <;> simp [e, g, h]
    exact (cancel_mono (T.map g)).1 ((T.map_comp _ _).symm.trans
      ((congrArg T.map h1).trans (T.map_comp _ _)))

/-- The value of such a functor at any family of objects is a sum of its values at families of
simple objects. -/
theorem exists_sum_map [Finite ι] {σ : S → Type} {s : ∀ i : S, σ i → A i}
    (hs : ∀ i, IsSimpleBasis (s i)) {c : (∀ i, σ i) → ∀ i, A i}
    (hc : ∀ r (i : S), Nonempty (c r i ≅ s i (r i))) (a : ∀ i, A i) :
    ∃ (κ : Type) (_ : Fintype κ) (r : κ → ∀ i, σ i) (f : ∀ k, c (r k) ⟶ a) (g : ∀ k, a ⟶ c (r k)),
      ∀ T : (∀ i, A i) ⥤ E, (∃ L : MultilinearMap ℂ (fun i : S => (a i ⟶ a i))
        (T.obj a ⟶ T.obj a), ∀ f : a ⟶ a, L (fun i => f i) = T.map f) →
          ∑ k, T.map (g k ≫ f k) = 𝟙 _ := by
  classical
  have := Fintype.ofFinite S
  have e := fun r i => (hc r i).some
  choose n u j p h1 h0 hsum using fun i : S => (hs i).exists_sum (a i)
  let r (k : ∀ i, Fin (n i)) (i : S) : σ i := u i (k i)
  let f (k : ∀ i, Fin (n i)) : c (r k) ⟶ a := fun i =>
    if h : i ∈ S then (e (r k) ⟨i, h⟩).hom ≫ j ⟨i, h⟩ (k ⟨i, h⟩) else 0
  let g (k : ∀ i, Fin (n i)) : a ⟶ c (r k) := fun i =>
    if h : i ∈ S then p ⟨i, h⟩ (k ⟨i, h⟩) ≫ (e (r k) ⟨i, h⟩).inv else 0
  have hgf : ∀ k (i : S), (g k ≫ f k) i = p i (k i) ≫ j i (k i) := fun k i => by simp [g, f]
  refine ⟨∀ i, Fin (n i), inferInstance, r, f, g, fun T ⟨L, hL⟩ => ?_⟩
  simp only [← hL, hgf]
  rw [← L.map_sum fun i l => p i l ≫ j i l]
  simp only [hsum]
  exact (hL (𝟙 a)).trans (T.map_id a)

/-- Natural transformations between such functors are families of morphisms for the families of
simple objects. -/
private theorem existsUnique_natTrans_pi [Finite ι] {σ : S → Type} {s : ∀ i : S, σ i → A i}
    (hs : ∀ i, IsSimpleBasis (s i)) {T' : (∀ i, A i) ⥤ E}
    (hT : ∀ a b : ∀ i, A i, ∃ L : MultilinearMap ℂ (fun i : S => (a i ⟶ b i)) (T.obj a ⟶ T.obj b),
      ∀ f : a ⟶ b, L (fun i => f i) = T.map f)
    (hT' : ∀ a b : ∀ i, A i, ∃ L : MultilinearMap ℂ (fun i : S => (a i ⟶ b i))
      (T'.obj a ⟶ T'.obj b), ∀ f : a ⟶ b, L (fun i => f i) = T'.map f)
    {c : (∀ i, σ i) → ∀ i, A i} (hc : ∀ r (i : S), Nonempty (c r i ≅ s i (r i)))
    (θ : ∀ r, T.obj (c r) ⟶ T'.obj (c r)) : ∃! τ : T ⟶ T', ∀ r, τ.app (c r) = θ r := by
  have e := fun r i => (hc r i).some
  refine existsUnique_natTrans (fun a => ?_) θ fun {r r'} g => ?_
  · obtain ⟨κ, _, r, f, g, h⟩ := exists_sum_map (E := E) hs hc a
    exact ⟨κ, inferInstance, r, f, g, h T (hT a a), h T' (hT' a a)⟩
  · obtain ⟨L, hL⟩ := hT (c r) (c r')
    obtain ⟨L', hL'⟩ := hT' (c r) (c r')
    by_cases h : r = r'
    · subst h
      have hg : ∀ i : S, ∃ z : ℂ, g i = z • 𝟙 (c r i) := fun i => by
        obtain ⟨z, hz⟩ := (hs i).exists_smul _ ((e r i).inv ≫ g i ≫ (e r i).hom)
        refine ⟨z, ?_⟩
        rw [← cancel_epi (e r i).inv, ← cancel_mono (e r i).hom]
        simpa using hz
      choose z hz using hg
      have h1 : (fun i : S => g i) = fun i => z i • (𝟙 (c r) : c r ⟶ c r) i := funext hz
      have := Fintype.ofFinite S
      rw [← hL, ← hL', h1, L.map_smul_univ, L'.map_smul_univ, hL, hL', T.map_id, T'.map_id]
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      have h1 : g i = 0 := by
        have h2 := (hs i).eq_zero _ _ hi ((e r i).inv ≫ g i ≫ (e r' i).hom)
        simpa using h2
      rw [← hL, ← hL', L.map_coord_zero i h1, L'.map_coord_zero i h1, zero_comp, comp_zero]

/-- **Kelly products of semisimple categories.**  Between semisimple categories a functor of several
variables is a Kelly product when it enumerates the simple objects by families of simple objects. -/
theorem isKelly_of_isSimpleBasis {ι : Type} [Finite ι] {A : ι → Type} [∀ i, SmallCategory (A i)]
    [∀ i, Preadditive (A i)] [∀ i, Linear ℂ (A i)] [∀ i, HasFiniteColimits (A i)] {S : Set ι}
    {K : Type} [SmallCategory K] [Preadditive K] [Linear ℂ K] [HasFiniteColimits K]
    {q : (∀ i, A i) ⥤ K} {σ : S → Type} {s : ∀ i : S, σ i → A i} (hs : ∀ i, IsSimpleBasis (s i))
    (hq : ∀ i ∈ S, ∀ φ : A i ⥤ ∀ j, A j, IsSlot i φ →
      ∃ _ : (φ ⋙ q).Additive, (φ ⋙ q).Linear ℂ)
    (hi : ∀ {a b : ∀ i, A i} (f : a ⟶ b), (∀ i ∈ S, IsIso (f i)) → IsIso (q.map f))
    {t : (∀ i, σ i) → K} (ht : IsSimpleBasis t)
    (h : ∀ (r : ∀ i, σ i) (a : ∀ i, A i), (∀ i : S, Nonempty (a i ≅ s i (r i))) →
      Nonempty (q.obj a ≅ t r)) :
    IsKelly S q := by
  classical
  let c (r : ∀ i, σ i) : ∀ i, A i := fun i => if h : i ∈ S then s ⟨i, h⟩ (r ⟨i, h⟩) else ⊥_ (A i)
  have hc : ∀ r (i : S), Nonempty (c r i ≅ s i (r i)) := fun r i => ⟨eqToIso (by simp [c])⟩
  have e := fun r => (h r (c r) (hc r)).some
  have hqG : ∀ {E : Type 1} [Category.{0} E] [Preadditive E] [Linear ℂ E] {G : K ⥤ E}, IsRex G →
      ∀ a b : ∀ i, A i, ∃ L : MultilinearMap ℂ (fun i : S => (a i ⟶ b i))
        ((q ⋙ G).obj a ⟶ (q ⋙ G).obj b), ∀ f : a ⟶ b, L (fun i => f i) = (q ⋙ G).map f :=
    fun {E} _ _ _ {G} hG => exists_multilinearMap (fun i hi φ hφ => by
      obtain ⟨h1, h2⟩ := hq i hi φ hφ
      have := hG.additive
      have := hG.linear
      exact ⟨inferInstanceAs ((φ ⋙ q) ⋙ G).Additive, inferInstanceAs (((φ ⋙ q) ⋙ G).Linear ℂ)⟩)
      fun f hf => by
        have := hi f hf
        exact inferInstanceAs (IsIso (G.map (q.map f)))
  refine ⟨⟨fun i hi φ hφ => ?_, hi⟩, fun {E} _ _ _ {G G'} hG hG' η => ?_,
    fun {E} _ _ _ _ {T} hT => ?_⟩
  · obtain ⟨h1, h2⟩ := hq i hi φ hφ
    exact (hs ⟨i, hi⟩).isRex (φ ⋙ q)
  · have := hG.additive
    have := hG.linear
    have := hG'.additive
    have := hG'.linear
    obtain ⟨τ, hτ, huniq⟩ := ht.existsUnique_natTrans (F := G) (F' := G') fun r =>
      G.map (e r).inv ≫ η.app (c r) ≫ G'.map (e r).hom
    refine ⟨τ, (existsUnique_natTrans_pi hs (hqG hG) (hqG hG') hc fun r => η.app (c r)).unique
      (fun r => ?_) fun r => rfl, fun τ' hτ' => huniq τ' fun r => ?_⟩
    · have h1 := τ.naturality (e r).hom
      rw [hτ, Iso.map_hom_inv_id_assoc] at h1
      exact (cancel_mono (G'.map (e r).hom)).1 h1.symm
    · simp [← hτ']
  · have hTm := exists_multilinearMap (fun i hi φ hφ =>
      ⟨(hT.isRex i hi φ hφ).additive, (hT.isRex i hi φ hφ).linear⟩) hT.isIso_map
    have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := E)
    obtain ⟨G, _, _, hG⟩ := ht.exists_functor fun r => T.obj (c r)
    have hGr := ht.isRex G
    have ψ := fun r => (G.mapIso (e r)).trans (hG r).some
    obtain ⟨α, hα, -⟩ := existsUnique_natTrans_pi hs (hqG hGr) hTm hc fun r => (ψ r).hom
    obtain ⟨β, hβ, -⟩ := existsUnique_natTrans_pi hs hTm (hqG hGr) hc fun r => (ψ r).inv
    refine ⟨G, hGr, ⟨⟨α, β, ?_, ?_⟩⟩⟩
    · exact (existsUnique_natTrans_pi hs (hqG hGr) (hqG hGr) hc fun r => 𝟙 _).unique
        (fun r => by simp [hα, hβ]) fun r => rfl
    · exact (existsUnique_natTrans_pi hs hTm hTm hc fun r => 𝟙 _).unique
        (fun r => by simp [hα, hβ]) fun r => rfl

end FurtherProofs.CatC
