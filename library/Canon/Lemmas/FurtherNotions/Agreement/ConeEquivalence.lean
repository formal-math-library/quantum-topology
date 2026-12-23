/-
Equivalence through null homotopic cones is homotopy equivalence.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Transport
import Canon.Lemmas.BorderedKnot.MinimumProduct
import Canon.Lemmas.FurtherTheory.BorderedKnot.BimoduleMorphisms

/-!
# Null homotopic cones and homotopy equivalences

Three copies of the cone of a morphism, joined by identities and by a null homotopy, form a type DA
bimodule.  Read part by part, its structure equation says that the morphism is a homomorphism, that
one part of the null homotopy is a homomorphism the other way, and that two further parts are
homotopies from the composites to the identities.

## Main results

* `FurtherNotions.homotopies_of_threeCopies`: the maps and homotopies in a null homotopic cone.
* `FurtherNotions.homotopyEquivalent_of_isEquivalentAlong`: the two ends of a null homotopic cone are
  homotopy equivalent.
* `FurtherNotions.homotopyEquivalent_of_chain`: so are the ends of a chain of such cones.
-/

namespace FurtherNotions

open BorderedKnot DAOperations FurtherTheory SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
  {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}

/-- A part of a type DA bimodule is one, when no two operations lead out of it and back. -/
theorem isDABimodule_of_part {T : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (hT : T.IsDABimodule)
    (ι : P.Gen → T.Gen) (hι : Function.Injective ι) (hleft : ∀ x, T.left (ι x) = P.left x)
    (hright : ∀ x, T.right (ι x) = P.right x) {d : ℤ} (hmas : ∀ x, T.maslov (ι x) = P.maslov x + d)
    (halex : ∀ x, T.alexander (ι x) = P.alexander x)
    (hop : ∀ x as y, T.op (ι x) as (ι y) = P.op x as y)
    (hout : ∀ x y z as bs, z ∉ Set.range ι → T.op (ι x) as z * T.op z bs (ι y) = 0) :
    P.IsDABimodule where
  outgoing x as y b hb := by
    rw [← hleft, ← hleft]
    exact hT.outgoing _ as _ b (by rwa [hop])
  incoming x as y hne := by
    rw [← hright, ← hright]
    exact hT.incoming _ as _ (by rwa [hop])
  unit_self x := by rw [← hright, ← hleft, ← hop]; exact hT.unit_self _
  unit_other x y hxy := by rw [← hright, ← hop]; exact hT.unit_other _ _ (hι.ne hxy)
  unit_among x as y hl hs := by rw [← hop]; exact hT.unit_among _ as _ hl hs
  maslov_op x as y b hb := by
    have := hT.maslov_op (ι x) as (ι y) b (by rwa [hop])
    rw [hmas, hmas] at this
    omega
  alexander_op x as y b hb := by
    have := hT.alexander_op (ι x) as (ι y) b (by rwa [hop])
    rwa [halex, halex] at this
  structure_eq x as y := by
    refine Eq.trans ?_ (hT.structure_eq (ι x) as (ι y))
    unfold relation
    simp only [hop]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨ι, hι⟩)), Finset.sum_map]
    · exact Finset.sum_congr rfl fun z _ => by rw [Function.Embedding.coeFn_mk, hop, hop]
    · exact fun z _ hz => hout x y z _ _ fun ⟨w, hw⟩ => hz (by simp [← hw])

/-- A sum over three copies of a cone. -/
theorem sum_conesGen {M : Type*} [AddCommMonoid M]
    {F : P.Gen → List (PureElement m₁ k₁ S₁) → Q.Gen → SliceAlgebra m₂ k₂ S₂}
    {H : (coneOf P Q F).Gen → List (PureElement m₁ k₁ S₁) → (coneOf P Q F).Gen →
      SliceAlgebra m₂ k₂ S₂} (φ : (threeCopies (coneOf P Q F) H).Gen → M) :
    ∑ z, φ z = (∑ x : P.Gen, (φ (.inl x, 0) + φ (.inl x, 1) + φ (.inl x, 2))) +
      ∑ y : Q.Gen, (φ (.inr y, 0) + φ (.inr y, 1) + φ (.inr y, 2)) := by
  refine (Fintype.sum_prod_type (α₁ := P.Gen ⊕ Q.Gen) (α₂ := Fin 3) φ).trans ?_
  rw [Fintype.sum_sum_type]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Fin.sum_univ_three _

/-- The differential of a morphism whose maps are operations of a bimodule `T`, by the composites in
the structure equation. -/
theorem differential_eq_of_op {X Y T : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (hT : T.IsDABimodule)
    (f : DAMaps X Y) {x : X.Gen} {y : Y.Gen} {s t : T.Gen}
    (hf : ∀ as, T.op s as t = f x as y) (as : List (PureElement m₁ k₁ S₁)) :
    f.differential x as y =
      (∑ j ∈ Finset.range (as.length + 1),
        ∑ z : T.Gen, T.op s (as.take j) z * T.op z (as.drop j) t) +
        (DAMaps.comp (X := X) (Y := X) X.op f x as y +
          DAMaps.comp (X := X) (Y := Y) (Z := Y) f Y.op x as y) := by
  have h := hT.structure_eq s as t
  unfold relation at h
  simp only [hf] at h
  refine congrArg (· + _) ?_
  exact add_eq_zero_iff_eq_neg.1 h |>.trans (ZModModule.neg_eq_self _)

/-- The degree of a morphism whose maps are operations of a bimodule `T`. -/
theorem isMorphism_of_op {X Y T : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (hT : T.IsDABimodule)
    (f : DAMaps X Y) (s : X.Gen → T.Gen) (t : Y.Gen → T.Gen)
    (hf : ∀ x as y, T.op (s x) as (t y) = f x as y)
    (hs : ∀ x, T.left (s x) = X.left x ∧ T.right (s x) = X.right x ∧
      T.alexander (s x) = X.alexander x)
    (ht : ∀ y, T.left (t y) = Y.left y ∧ T.right (t y) = Y.right y ∧
      T.alexander (t y) = Y.alexander y) {c d e : ℤ} (hc : ∀ x, T.maslov (s x) = X.maslov x + c)
    (hd : ∀ y, T.maslov (t y) = Y.maslov y + d) (he : c = d + 1 + e) : f.IsMorphism e :=
  fun x as y b hb => by
    rw [← hf] at hb
    have h0 : T.op (s x) as (t y) ≠ 0 := fun h => hb (by rw [h]; rfl)
    have h1 := hT.outgoing _ as _ b hb
    have h2 := hT.incoming _ as _ h0
    have h3 := hT.maslov_op _ as _ b hb
    have h4 := hT.alexander_op _ as _ b hb
    rw [(hs x).1, (ht y).1] at h1
    rw [(hs x).2.1, (ht y).2.1] at h2
    rw [hc, hd] at h3
    rw [(hs x).2.2, (ht y).2.2] at h4
    exact ⟨h1, h2, by omega, h4⟩

/-- The two ends of the cone of a morphism are type DA bimodules when three copies of it are. -/
theorem isDABimodule_of_threeCopies {F : P.Gen → List (PureElement m₁ k₁ S₁) → Q.Gen →
      SliceAlgebra m₂ k₂ S₂}
    {H : (coneOf P Q F).Gen → List (PureElement m₁ k₁ S₁) → (coneOf P Q F).Gen →
      SliceAlgebra m₂ k₂ S₂} (hT : (threeCopies (coneOf P Q F) H).IsDABimodule) :
    P.IsDABimodule ∧ Q.IsDABimodule := by
  have hlate : ∀ (z y : (coneOf P Q F).Gen) (i : Fin 3) bs, i ≠ 0 →
      (threeCopies (coneOf P Q F) H).op (z, i) bs (y, 0) = 0 := fun z y i bs h =>
    threeCopies_op_back (Nat.pos_of_ne_zero fun e => h (Fin.ext e)) bs
  have hback : ∀ (z : Q.Gen) (y : P.Gen) (i : Fin 3) bs,
      (threeCopies (coneOf P Q F) H).op (.inr z, i) bs (.inl y, 0) = 0 := fun z y i bs => by
    by_cases hi : i = 0
    · subst hi
      exact threeCopies_op_self _ _ bs 0
    · exact hlate _ _ i bs hi
  constructor
  · refine isDABimodule_of_part hT (fun x => (.inl x, 0))
      (fun x y e => Sum.inl.inj (congrArg Prod.fst e)) (fun _ => rfl) (fun _ => rfl) (d := 3)
      (fun x => ?_) (fun _ => rfl) (fun x as y => threeCopies_op_self _ _ as 0) ?_
    · show P.maslov x + 1 + (2 - ((0 : ℕ) : ℤ)) = _
      push_cast
      ring
    · rintro x y ⟨z | z, i⟩ as bs hz
      · exact mul_eq_zero_of_right _ (hlate _ _ i bs fun e => hz ⟨z, by rw [e]⟩)
      · exact mul_eq_zero_of_right _ (hback z y i bs)
  · refine isDABimodule_of_part hT (fun x => (.inr x, 0))
      (fun x y e => Sum.inr.inj (congrArg Prod.fst e)) (fun _ => rfl) (fun _ => rfl) (d := 2)
      (fun x => rfl) (fun _ => rfl) (fun x as y => threeCopies_op_self _ _ as 0) ?_
    rintro x y ⟨z | z, i⟩ as bs hz
    · by_cases hi : i = 0
      · subst hi
        exact mul_eq_zero_of_left (hback x z 0 as) _
      · exact mul_eq_zero_of_right _ (hlate _ _ i bs hi)
    · exact mul_eq_zero_of_right _ (hlate _ _ i bs fun e => hz ⟨z, by rw [e]⟩)

/-- **The parts of a null homotopic cone**: the map of the cone and one part of the null homotopy
are homomorphisms, and two further parts are homotopies from their composites to the identities. -/
theorem homotopies_of_threeCopies {F : P.Gen → List (PureElement m₁ k₁ S₁) → Q.Gen →
      SliceAlgebra m₂ k₂ S₂}
    {H : (coneOf P Q F).Gen → List (PureElement m₁ k₁ S₁) → (coneOf P Q F).Gen →
      SliceAlgebra m₂ k₂ S₂} (hT : (threeCopies (coneOf P Q F) H).IsDABimodule) :
    let f : DAMaps P Q := F
    let g : DAMaps Q P := fun y as x => H (.inr y) as (.inl x)
    let a : DAMaps P P := fun x as y => H (.inl x) as (.inl y)
    let b : DAMaps Q Q := fun x as y => H (.inr x) as (.inr y)
    (f.IsMorphism 0 ∧ f.differential = 0) ∧ (g.IsMorphism 0 ∧ g.differential = 0) ∧
      (a.IsMorphism 1 ∧ f.comp g - DAMaps.id P = a.differential) ∧
      b.IsMorphism 1 ∧ g.comp f - DAMaps.id Q = b.differential := by
  intro f g a b
  have h2 : ∀ u v : SliceAlgebra m₂ k₂ S₂, u + v + (u + v) = 0 := fun u v => ZModModule.add_self _
  have h3 : ∀ u v w t : SliceAlgebra m₂ k₂ S₂, u + v = w + v + t + u + (w + t) := fun u v w t => by
    rw [show w + v + t + u + (w + t) = u + v + (w + t + (w + t)) by abel, h2, add_zero]
  have hid : ∀ X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁, (DAMaps.id X).comp (DAMaps.id X) = DAMaps.id X :=
    fun X => DAMaps.id_comp fun x as y b hb => (DAMaps.isMorphism_id X x as y b hb).1.1
  have hl : ∀ (i : Fin 3) (x : P.Gen), (threeCopies (coneOf P Q F) H).maslov (.inl x, i) =
      P.maslov x + (3 - ((i : ℕ) : ℤ)) := fun i x => by simp [threeCopies, coneOf]; ring
  have hr : ∀ (i : Fin 3) (y : Q.Gen), (threeCopies (coneOf P Q F) H).maslov (.inr y, i) =
      Q.maslov y + (2 - ((i : ℕ) : ℤ)) := fun i x => rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact isMorphism_of_op hT f (fun x => (.inl x, 0)) (fun y => (.inr y, 0))
      (fun x as y => threeCopies_op_self _ _ as 0) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl, rfl⟩) (hl 0) (hr 0) (by simp)
  · funext x as y
    rw [differential_eq_of_op hT f (s := (.inl x, 0)) (t := (.inr y, 0))
      (fun as => threeCopies_op_self _ _ as 0) as]
    simp only [sum_conesGen]
    simp only [threeCopies, coneOf, DAMaps.comp, f]
    simp [Finset.sum_add_distrib, h2]
  · exact isMorphism_of_op hT g (fun x => (.inr x, 0)) (fun y => (.inl y, 2))
      (fun x as y => threeCopies_op_far _ _ as) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl, rfl⟩) (hr 0) (hl 2) (by simp)
  · funext x as y
    rw [differential_eq_of_op hT g (s := (.inr x, 0)) (t := (.inl y, 2))
      (fun as => threeCopies_op_far _ _ as) as, add_comm (DAMaps.comp _ _ _ _ _)]
    simp only [sum_conesGen]
    simp only [threeCopies, coneOf, DAMaps.comp, g]
    simp [Finset.sum_add_distrib, h2]
  · exact isMorphism_of_op hT a (fun x => (.inl x, 0)) (fun y => (.inl y, 2))
      (fun x as y => threeCopies_op_far _ _ as) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl, rfl⟩) (hl 0) (hl 2) (by simp)
  · rw [DAMaps.sub_eq_add, ← hid P]
    funext x as y
    rw [differential_eq_of_op hT a (s := (.inl x, 0)) (t := (.inl y, 2))
      (fun as => threeCopies_op_far _ _ as) as]
    simp only [sum_conesGen]
    simp only [threeCopies, coneOf, DAMaps.comp, a, f, g, Pi.add_apply, DAMaps.id_apply]
    simpa [Finset.sum_add_distrib] using h3 _ _ _ _
  · exact isMorphism_of_op hT b (fun x => (.inr x, 0)) (fun y => (.inr y, 2))
      (fun x as y => threeCopies_op_far _ _ as) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl, rfl⟩) (hr 0) (hr 2) (by simp)
  · rw [DAMaps.sub_eq_add, ← hid Q]
    funext x as y
    rw [differential_eq_of_op hT b (s := (.inr x, 0)) (t := (.inr y, 2))
      (fun as => threeCopies_op_far _ _ as) as]
    simp only [sum_conesGen]
    simp only [threeCopies, coneOf, DAMaps.comp, b, f, g, Pi.add_apply, DAMaps.id_apply]
    simpa [Finset.sum_add_distrib] using
      (h3 _ _ _ _).trans (congrArg (· + _) (add_comm _ _))

/-- **The two ends of a null homotopic cone are homotopy equivalent.** -/
theorem homotopyEquivalent_of_isEquivalentAlong (h : P.IsEquivalentAlong W Q) :
    DAHomotopyEquivalent P Q := by
  obtain ⟨F, H, hT, -⟩ := h
  obtain ⟨hP, hQ⟩ := isDABimodule_of_threeCopies hT
  exact ⟨hP, hQ, _, _, _, _, homotopies_of_threeCopies hT⟩

/-- A renaming can be undone. -/
theorem isRelabelling_symm {e : P.Gen ≃ Q.Gen} (he : IsRelabelling P Q e) :
    IsRelabelling Q P e.symm where
  left g := by rw [← he.left, e.apply_symm_apply]
  right g := by rw [← he.right, e.apply_symm_apply]
  maslov g := by rw [← he.maslov, e.apply_symm_apply]
  alexander g := by rw [← he.alexander, e.apply_symm_apply]
  op g as h := by rw [← he.op, e.apply_symm_apply, e.apply_symm_apply]

/-- The ends of a chain of null homotopic cones and renamings are homotopy equivalent, when one of
them is a type DA bimodule. -/
theorem homotopyEquivalent_of_chain (h : IsEquivalentChain W P Q) (hP : P.IsDABimodule) :
    DAHomotopyEquivalent P Q := by
  have key : (P.IsDABimodule ↔ Q.IsDABimodule) ∧
      (P.IsDABimodule → DAHomotopyEquivalent P Q) := by
    clear hP
    induction h with
    | rel P Q h =>
      rcases h with h | ⟨e, he⟩
      · have := homotopyEquivalent_of_isEquivalentAlong h
        exact ⟨iff_of_true this.1 this.2.1, fun _ => this⟩
      · have hiff : P.IsDABimodule ↔ Q.IsDABimodule :=
          ⟨he.isDABimodule, (isRelabelling_symm he).isDABimodule⟩
        exact ⟨hiff, fun hP => .of_equiv hP (hiff.1 hP) e he.left he.right he.maslov he.alexander
          he.op⟩
    | refl P => exact ⟨Iff.rfl, .refl⟩
    | symm P Q _ ih => exact ⟨ih.1.symm, fun hQ => (ih.2 (ih.1.2 hQ)).symm⟩
    | trans P Q R _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hP => (ih.2 hP).trans (ih'.2 (ih.1.1 hP))⟩
  exact key.2 hP

end FurtherNotions
