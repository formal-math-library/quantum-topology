/-
2-morphisms of the Drinfeld centre to a sum of copies that are permuted by conjugation.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Conjugates
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.Degrees
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.PermutingHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.UnitConjugation

/-!
# Permuted copies

Let the objects of a linear monoidal 2-category be covered by objects `R g` with
`R g ⊗ R h ≃ R (g h)`, and let `q` be a homomorphism from the degrees `g` onto a finite group `Q`
whose fibres are the components. Let the 1-morphism `s` of the Drinfeld centre be a direct sum of
copies of a 1-morphism `f₀` indexed by `Q`, which are permuted by conjugation through `q`. Then a
2-morphism of the centre to `s` is the same as any 2-morphism to `f₀`: its parts are conjugates of
one another.

## Main results

* `FurtherProofs.EmergentFermions.exists_subgroup_of_components`: the group of components.
* `FurtherProofs.EmergentFermions.bijective_comp_of_permuted`: 2-morphisms to permuted copies.
* `FurtherProofs.EmergentFermions.exists_permuted_unit`: permuted copies of an identity.
-/

universe w₀ w₁ w₂ w v₁ v₂ v u₁ u₂ u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open HigherFusion.Reduction (nonempty_pointRetraction_of_retract nonempty_pointRetraction_trans)
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- The degrees of the component of the unit form a normal subgroup, whose cosets are the
components. -/
theorem exists_subgroup_of_components (hD : IsFusionTwoCategory k MD) {Γ : Type*} [Group Γ]
    {R : Γ → D} (hR : ∀ g, Simple (𝟙 (R g))) (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b))
    (hp : ∀ a b, Bicategory.IsEquivalence (p a b)) :
    ∃ N : Subgroup Γ, N.Normal ∧ (∀ {g h : Γ} (x : R g ⟶ R h), ¬ IsZero x → g⁻¹ * h ∈ N) ∧
      ∀ {g h : Γ}, g⁻¹ * h ∈ N → Nonempty (PointRetraction (R g) (R h)) := by
  have := hD.isLinear.toLocallyLinear
  have hM := hD.isFiniteSemisimpleTwoCategory
  let P (a b : D) : Prop := Nonempty (PointRetraction a b)
  have hs {g h : Γ} (x : R g ⟶ R h) (hx : ¬ IsZero x) : P (R h) (R g) :=
    nonempty_pointRetraction_of_simple hM hx
  have hs' {g h : Γ} : P (R h) (R g) → P (R g) (R h) := fun ⟨r⟩ =>
    hs r.point (not_isZero_of_pointRetraction k r (Simple.not_isZero _)).2
  have hmul {g g' h h' : Γ} (H : P (R g) (R h)) (H' : P (R g') (R h')) :
      P (R (g * g')) (R (h * h')) := by
    obtain ⟨r⟩ := (nonempty_pointRetraction_of_isEquivalence (hp g g')).2
    obtain ⟨r'⟩ := nonempty_pointRetraction_tensor MD H.some H'.some
    obtain ⟨s⟩ := (nonempty_pointRetraction_of_isEquivalence (hp h h')).1
    obtain ⟨t⟩ := nonempty_pointRetraction_trans r' s
    exact nonempty_pointRetraction_trans r t
  have hI (g : Γ) : P (R g) (R g) :=
    nonempty_pointRetraction_of_retract (.ofIso (λ_ (𝟙 (R g))).symm)
  let N : Subgroup Γ :=
    { carrier := {g | P (R 1) (R g)}
      one_mem' := hI 1
      mul_mem' := fun hg hh => by simpa using hmul hg hh
      inv_mem' := fun {g} hg => hs' (by simpa using hmul (hI g⁻¹) hg) }
  refine ⟨N, ⟨fun g hg h => ?_⟩, fun {g h} x hx => ?_, fun {g h} H => ?_⟩
  · simpa using! hmul (hmul (hI h) hg) (hI h⁻¹)
  · simpa using! hmul (hI g⁻¹) (hs' (hs x hx))
  · simpa using hmul (hI g) H

section Permuted

variable (hD : MD.IsLinear k) {Γ : Type*} [Group Γ] {R : Γ → D}
  (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z))
  (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
  (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
  {Q : Type*} [Group Q] [Fintype Q] {q : Γ →* Q} (hq : Function.Surjective q)
  (hq' : ∀ {g h : Γ}, q g = q h → Nonempty (PointRetraction (R g) (R h)))
include hD hR h₁ hp hq hq'

/-- **2-morphisms of the centre to permuted copies** are all 2-morphisms to one copy. -/
theorem bijective_comp_of_permuted {X X' : HalfBraided MD}
    {F S : TwoHalfBraiding.Hom X.braiding X'.braiding} {ι : Q → (F.hom ⟶ S.hom)}
    {π : Q → (S.hom ⟶ F.hom)} (h₀ : ∀ i, ι i ≫ π i = 𝟙 _) (h₀' : ∀ i j, i ≠ j → ι i ≫ π j = 0)
    (hs : ∑ i, π i ≫ ι i = 𝟙 _)
    (hι : ∀ g i, Related F.cell S.cell (R g) (ι i) (ι (i * q g)))
    (H : TwoHalfBraiding.Hom X.braiding X'.braiding) : Function.Bijective
      fun θ : {θ : H.hom ⟶ S.hom // CellCompatible H.cell S.cell θ} => θ.1 ≫ π 1 := by
  classical
  obtain ⟨e, he⟩ := h₁
  have hinv {m : Γ} (hm : m = 1) {T : D} {P : T ⟶ R m} (hP : Bicategory.IsEquivalence P) :
      Equivalent D MD.tensorUnit.unit T := by
    subst hm
    obtain ⟨l, ⟨u⟩, ⟨v⟩⟩ := hP
    exact ⟨e ≫ l, he.comp ⟨P, ⟨v.symm⟩, ⟨u.symm⟩⟩⟩
  -- conjugates by the objects of the family
  have hex {F : TwoHalfBraiding.Hom X.braiding X'.braiding} (g : Γ) (φ : H.hom ⟶ F.hom) :
      ∃! φ', Related H.cell F.cell (R g) φ φ' := by
    obtain ⟨l, hl⟩ := X.braiding.isEquivalence (R g)
    have hX : Bicategory.IsEquivalence (X.braiding.braid.app (R g)) :=
      hl ▸ ⟨l.inv, ⟨l.unit⟩, ⟨l.counit⟩⟩
    exact existsUnique_related H.cell F.cell (hinv (mul_inv_cancel g) (hp _ _))
      (hinv (inv_mul_cancel g) (hp _ _)) hX φ
  choose conj hconj hconj' using @hex
  let c := Function.surjInv hq
  have hc (i) : q (c i) = i := Function.surjInv_eq hq i
  have hone (φ : H.hom ⟶ F.hom) : conj (c 1) φ = φ := by
    obtain ⟨r⟩ := (nonempty_pointRetraction_of_isEquivalence he).1
    obtain ⟨r'⟩ := hq' (g := 1) (h := c 1) (by rw [map_one, hc])
    exact (hconj' _ _ _ (((related_unit φ).of_pointRetraction H.natural F.natural
      r).of_pointRetraction H.natural F.natural r')).symm
  have key (φ : H.hom ⟶ F.hom) (g : Γ) (i : Q) :
      Related H.cell F.cell (R g) (conj (c i) φ) (conj (c (i * q g)) φ) := by
    have h := (hconj (c i) φ).tensorObj H.monoidal F.monoidal (hconj g (conj (c i) φ))
    obtain ⟨r⟩ := (nonempty_pointRetraction_of_isEquivalence (hp (c i) g)).1
    obtain ⟨r'⟩ := hq' (g := c i * g) (h := c (i * q g)) (by rw [map_mul, hc, hc])
    rw [← hconj' _ _ _ ((h.of_pointRetraction H.natural F.natural r).of_pointRetraction H.natural
      F.natural r')]
    exact hconj _ _
  refine ⟨fun θ θ' h => Subtype.ext ?_, fun φ => ?_⟩
  · -- the parts of a 2-morphism of the centre are conjugates of the first one
    have hθ (θ : H.hom ⟶ S.hom) (hθ : CellCompatible H.cell S.cell θ) (i : Q) :
        θ ≫ π i = conj (c i) (θ ≫ π 1) := by
      have h : ∑ j, conj (c i) (θ ≫ π j) ≫ ι (j * i) = θ := by
        have h := Related.sum hD (s := Finset.univ) fun j =>
          (hconj (c i) (θ ≫ π j)).comp (hι (c i) j)
        have e : ∑ j, (θ ≫ π j) ≫ ι j = θ := by
          simp only [Category.assoc, ← Preadditive.comp_sum, hs, Category.comp_id]
        rw [e] at h
        have := (hconj' _ _ _ h).trans (hconj' _ _ _ (hθ (R (c i)))).symm
        simpa only [hc] using this
      have h' := h =≫ π i
      rw [Preadditive.sum_comp, Finset.sum_eq_single 1] at h'
      · simpa [h₀] using h'.symm
      · intro j _ hj
        rw [Category.assoc, h₀' _ _ fun h => hj (by simpa using h), comp_zero]
      · simp
    rw [← Category.comp_id θ.1, ← Category.comp_id θ'.1, ← hs, Preadditive.comp_sum,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Category.assoc, ← Category.assoc, hθ _ θ.2, hθ _ θ'.2]
    exact congrArg (fun t => conj (c i) t ≫ ι i) h
  · refine ⟨⟨∑ i, conj (c i) φ ≫ ι i, cellCompatible_of_points k hD hR H.natural S.natural
      fun g => ?_⟩, ?_⟩
    · have h := Related.sum hD (s := Finset.univ) fun i => (key φ g i).comp (hι g i)
      exact (congrArg (Related _ _ _ _) (Equiv.sum_comp (Equiv.mulRight (q g))
        fun i => conj (c i) φ ≫ ι i)).mp h
    · show (∑ i, conj (c i) φ ≫ ι i) ≫ π 1 = φ
      rw [Preadditive.sum_comp, Finset.sum_eq_single 1]
      · rw [Category.assoc, h₀, Category.comp_id, hone]
      · exact fun j _ hj => by rw [Category.assoc, h₀' _ _ hj, comp_zero]
      · simp

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD} (hK : K.IsDrinfeldCentre)

include hK in
/-- 2-morphisms of a Drinfeld centre to permuted copies. -/
theorem bijective_map₂_comp_of_permuted {b d : Z} {f₀ s : b ⟶ d} {ι : Q → (K.map f₀ ⟶ K.map s)}
    {π : Q → (K.map s ⟶ K.map f₀)} (h₀ : ∀ i, ι i ≫ π i = 𝟙 _) (h₀' : ∀ i j, i ≠ j → ι i ≫ π j = 0)
    (hs : ∑ i, π i ≫ ι i = 𝟙 _)
    (hι : ∀ g i, Related (K.cell f₀) (K.cell s) (R g) (ι i) (ι (i * q g))) (f : b ⟶ d) :
    Function.Bijective fun θ : f ⟶ s => K.map₂ θ ≫ π 1 := by
  have := hK.isEquivalence_lift b d
  let L := K.lift b d
  exact (bijective_comp_of_permuted (X := ⟨K.obj b, K.halfBraiding b⟩)
    (X' := ⟨K.obj d, K.halfBraiding d⟩) (F := L.obj f₀) (S := L.obj s) hD hR h₁ p hp hq hq' h₀ h₀'
    hs hι (L.obj f)).comp (f := L.map (X := f) (Y := s)) ⟨L.map_injective, L.map_surjective⟩

end Permuted

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}

/-- Copies of an identity that are permuted by a grading, in a Drinfeld centre. -/
theorem exists_permuted_unit (hD : IsFusionTwoCategory k MD) (hK : K.IsDrinfeldCentre) {Γ : Type}
    [Group Γ] {R : Γ → D} (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
    {Q : Type} [Group Q] [Fintype Q] (q : Γ →* Q)
    (hq : ∀ {g h : Γ} (x : R g ⟶ R h), ¬ IsZero x → q g = q h) (b : Z) :
    ∃ (t : b ⟶ b) (ι : Q → (K.map (𝟙 b) ⟶ K.map t)) (π : Q → (K.map t ⟶ K.map (𝟙 b))),
      (∀ i, ι i ≫ π i = 𝟙 _) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ i, π i ≫ ι i = 𝟙 _ ∧
        ∀ g i, Related (K.cell (𝟙 b)) (K.cell t) (R g) (ι i) (ι (i * q g)) := by
  have := hD.isLinear.toLocallyLinear
  have hM := hD.isFiniteSemisimpleTwoCategory
  have (a b : D) : HasFiniteBiproducts (a ⟶ b) := by
    have := (hM.isFiniteSemisimple a b).1
    infer_instance
  obtain ⟨s, ι, π, h₀, h₀', hs, hι⟩ : ∃ (s : TwoHalfBraiding.Hom (K.halfBraiding b)
      (K.halfBraiding b)) (ι : Q → (𝟙 (K.obj b) ⟶ s.hom)) (π : Q → (s.hom ⟶ 𝟙 (K.obj b))),
      (∀ i, ι i ≫ π i = 𝟙 _) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ i, π i ≫ ι i = 𝟙 _ ∧
        ∀ g i, Related (idCell (K.halfBraiding b).app) s.cell (R g) (ι i) (ι (i * q g)) :=
    exists_permuting_hom hD.isLinear hR p hp q hq ⟨K.obj b, K.halfBraiding b⟩
  have := hK.isEquivalence_lift b b
  let e := (K.lift b b).objObjPreimageIso s
  let e' : K.map ((K.lift b b).objPreimage s) ≅ s.hom :=
    ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩
  refine ⟨(K.lift b b).objPreimage s, fun i => (K.mapId b).hom ≫ ι i ≫ e'.inv,
    fun i => e'.hom ≫ π i ≫ (K.mapId b).inv, fun i => by simp [reassoc_of% h₀ i],
    fun i j h => by simp [reassoc_of% h₀' i j h], ?_, fun g i => (Related.of_compatible
      (K.cell_id b) _).comp ((hι g i).comp (Related.of_compatible e.inv.2 _))⟩
  have h := e'.hom ≫= hs =≫ e'.inv
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h

end FurtherProofs.EmergentFermions

end
