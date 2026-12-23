import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Transformation
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.LegSums

/-!
# Transformations from generating endomorphisms

Let the identity of every object of a category be, in the values of two functors, a finite sum of
morphisms through the members of a family. Then natural isomorphisms of the two functors on the
members of the family extend to all objects. If the objects are the endomorphisms of an object of a
bicategory and the isomorphisms respect the products of members, we obtain a transformation on the
endomorphisms of the object.

## Main results

* `FurtherProofs.EmergentFermions.exists_natIso_of_generators`
* `FurtherProofs.EmergentFermions.exists_pointTrans_of_generators`
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

section Functor

variable {C : Type u} [Category.{v} C] {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  {E' : Type u₂} [Category.{v₂} E'] [Preadditive E'] {I : Type*} {s : I → C}

/-- In the values of two functors, the identity of an object is a finite sum of morphisms through
the members of a family. -/
def IsGenerated (s : I → C) (H : C ⥤ E) (H' : C ⥤ E') (c : C) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → I) (p : ∀ j, c ⟶ s (a j)) (i : ∀ j, s (a j) ⟶ c),
    ∑ j, H.map (p j ≫ i j) = 𝟙 _ ∧ ∑ j, H'.map (p j ≫ i j) = 𝟙 _

namespace IsGenerated

variable {H : C ⥤ E} {H' : C ⥤ E'} {c : C} (h : IsGenerated s H H' c)

include h

theorem symm : IsGenerated s H' H c :=
  let ⟨J, hJ, a, p, i, h, h'⟩ := h
  ⟨J, hJ, a, p, i, h', h⟩

theorem self : IsGenerated s H H c :=
  let ⟨J, hJ, a, p, i, h, _⟩ := h
  ⟨J, hJ, a, p, i, h, h⟩

theorem comp {T T' : Type*} [Category* T] [Preadditive T] [Category* T'] [Preadditive T']
    (K : E ⥤ T) [K.Additive] (K' : E' ⥤ T') [K'.Additive] :
    IsGenerated s (H ⋙ K) (H' ⋙ K') c := by
  obtain ⟨J, hJ, a, p, i, h, h'⟩ := h
  exact ⟨J, hJ, a, p, i, by simpa using congrArg K.map h, by simpa using congrArg K'.map h'⟩

end IsGenerated

variable {H H' : C ⥤ E}

/-- Natural transformations are determined by their values at generators. -/
theorem nat_ext_of_generators (hs : ∀ c, IsGenerated s H H c) {N N' : H ⟶ H'}
    (h : ∀ a, N.app (s a) = N'.app (s a)) : N = N' := by
  ext c
  obtain ⟨J, _, a, p, i, hH, -⟩ := hs c
  rw [← Category.id_comp (N.app c), ← Category.id_comp (N'.app c), ← hH, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [H.map_comp, Category.assoc, Category.assoc, N.naturality, N'.naturality, h]

/-- Natural families of morphisms at generators extend. -/
theorem exists_nat_of_generators (hs : ∀ c, IsGenerated s H H' c)
    (n : ∀ a, H.obj (s a) ⟶ H'.obj (s a))
    (hn : ∀ {a b} (θ : s a ⟶ s b), H.map θ ≫ n b = n a ≫ H'.map θ) :
    ∃ N : H ⟶ H', ∀ a, N.app (s a) = n a := by
  choose J hJ a p i h h' using hs
  have key {b : I} {c : C} (θ : s b ⟶ c) :
      H.map θ ≫ ∑ j, H.map (p c j) ≫ n (a c j) ≫ H'.map (i c j) = n b ≫ H'.map θ := by
    rw [← Category.comp_id (H'.map θ), ← h', Preadditive.comp_sum, Preadditive.comp_sum,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← H.map_comp_assoc, reassoc_of% hn, H'.map_comp, H'.map_comp, Category.assoc]
  refine ⟨{ app := fun c => ∑ j, H.map (p c j) ≫ n (a c j) ≫ H'.map (i c j)
            naturality := fun c d η => ?_ }, fun b => ?_⟩
  · rw [← Category.id_comp (H.map η), ← h, Preadditive.sum_comp, Preadditive.sum_comp,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← H.map_comp, Category.assoc, H.map_comp, Category.assoc, key, H'.map_comp, Category.assoc,
      Category.assoc]
  · simpa using key (𝟙 (s b))

/-- **Natural isomorphisms at generators extend.** -/
theorem exists_natIso_of_generators (hs : ∀ c, IsGenerated s H H' c)
    (n : ∀ a, H.obj (s a) ≅ H'.obj (s a))
    (hn : ∀ {a b} (θ : s a ⟶ s b), H.map θ ≫ (n b).hom = (n a).hom ≫ H'.map θ) :
    ∃ N : H ≅ H', ∀ a, N.app (s a) = n a := by
  obtain ⟨N, hN⟩ := exists_nat_of_generators hs (fun a => (n a).hom) hn
  obtain ⟨N', hN'⟩ := exists_nat_of_generators (fun c => (hs c).symm) (fun a => (n a).inv)
    fun {a b} θ => by rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  exact ⟨⟨N, N', nat_ext_of_generators (fun c => (hs c).self) fun a => by simp [hN, hN'],
    nat_ext_of_generators (fun c => (hs c).symm.self) fun a => by simp [hN, hN']⟩,
    fun a => Iso.ext (hN a)⟩

end Functor

section Bicategory

variable (k : Type w) [Field k] {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂}
  [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [LocallyLinear k D]

include k in
/-- 2-morphisms through a composite, against the composition constraint. -/
theorem sum_mapComp_inv (F : M ⥤ᵖ D) {a b c : M} {f : a ⟶ b} {g : b ⟶ c} {J J' : Type*} [Fintype J]
    [Fintype J'] {f' : J → (a ⟶ b)} {g' : J' → (b ⟶ c)} (p : ∀ j, f ⟶ f' j) (i : ∀ j, f' j ⟶ f)
    (q : ∀ j, g ⟶ g' j) (i' : ∀ j, g' j ⟶ g) (h : ∑ j, F.map₂ (p j ≫ i j) = 𝟙 _)
    (h' : ∑ j, F.map₂ (q j ≫ i' j) = 𝟙 _) :
    ∑ j, ∑ l, (F.map₂ (p j) ▷ F.map g ≫ F.map (f' j) ◁ F.map₂ (q l)) ≫
      (F.mapComp (f' j) (g' l)).inv ≫ F.map₂ (i j ▷ g' l ≫ f ◁ i' l) = (F.mapComp f g).inv := by
  have e (j l) : (F.map₂ (p j) ▷ F.map g ≫ F.map (f' j) ◁ F.map₂ (q l)) ≫
      (F.mapComp (f' j) (g' l)).inv ≫ F.map₂ (i j ▷ g' l ≫ f ◁ i' l) =
      F.map₂ (p j ≫ i j) ▷ F.map g ≫ F.map f ◁ F.map₂ (q l ≫ i' l) ≫ (F.mapComp f g).inv := by
    simp [whisker_exchange_assoc]
  simp only [e]
  simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp]
  rw [← LocallyLinear.whiskerLeft_sum (k := k), ← LocallyLinear.sum_whiskerRight (k := k), h, h']
  simp

variable {F F' : M ⥤ᵖ D} {R : M} {I : Type*} {s : I → (R ⟶ R)}

include k in
/-- **Squares at generating endomorphisms extend to a transformation on all endomorphisms.** -/
theorem exists_pointTrans_of_generators
    (hs : ∀ c, IsGenerated s (F.mapFunctor R R) (F'.mapFunctor R R) c) {u : F.obj R ⟶ F'.obj R}
    (n : ∀ a, F.map (s a) ≫ u ≅ u ≫ F'.map (s a))
    (hn : ∀ {a b} (θ : s a ⟶ s b), LegsComm (n a) (n b) (F.map₂ θ) (F'.map₂ θ))
    (hm : ∀ a b, ∃ (c : I) (e : s a ≫ s b ≅ s c), LegsComm (sqVPaste (n a) (n b)) (n c)
      ((F.mapComp _ _).inv ≫ F.map₂ e.hom) ((F'.mapComp _ _).inv ≫ F'.map₂ e.hom)) :
    ∃ t : PointTrans R F F', t.app = u := by
  have := postcomp_additive k (F.obj R) u
  have := precomp_additive k (F'.obj R) u
  obtain ⟨N, hN, hN₂⟩ : ∃ N : ∀ c, F.map c ≫ u ≅ u ≫ F'.map c, (∀ a, N (s a) = n a) ∧
      ∀ {c d : R ⟶ R} (η : c ⟶ d), LegsComm (N c) (N d) (F.map₂ η) (F'.map₂ η) := by
    obtain ⟨N, hN⟩ := exists_natIso_of_generators
      (fun c => (hs c).comp (postcomp (F.obj R) u) (precomp (F'.obj R) u)) n hn
    exact ⟨fun c => N.app c, hN, fun η => N.hom.naturality η⟩
  have hm' (a b : I) : LegsComm (sqVPaste (N (s a)) (N (s b))) (N (s a ≫ s b))
      (F.mapComp _ _).inv (F'.mapComp _ _).inv := by
    obtain ⟨c, e, h⟩ := hm a b
    rw [← hN, ← hN, ← hN] at h
    have h := h.comp (hN₂ e.inv)
    rwa [Category.assoc, Category.assoc, ← F.map₂_comp, ← F'.map₂_comp, e.hom_inv_id, F.map₂_id,
      F'.map₂_id, Category.comp_id, Category.comp_id] at h
  have key (c d : R ⟶ R) : LegsComm (sqVPaste (N c) (N d)) (N (c ≫ d)) (F.mapComp c d).inv
      (F'.mapComp c d).inv := by
    obtain ⟨J, _, a, p, i, h, h'⟩ := hs c
    obtain ⟨J', _, b, q, i', g, g'⟩ := hs d
    rw [← sum_mapComp_inv k F p i q i' h g, ← sum_mapComp_inv k F' p i q i' h' g']
    exact legsComm_sum k _ fun j _ => legsComm_sum k _ fun l _ =>
      ((hN₂ (p j)).sqVPaste (hN₂ (q l))).comp ((hm' (a j) (b l)).comp (hN₂ _))
  refine ⟨⟨u, N, hN₂, fun c d => ?_⟩, rfl⟩
  have h := key c d
  unfold LegsComm at h
  rw [← cancel_epi ((F.mapComp c d).inv ▷ u), reassoc_of% h]
  simp [sqVPaste]

end Bicategory

end FurtherProofs.EmergentFermions
