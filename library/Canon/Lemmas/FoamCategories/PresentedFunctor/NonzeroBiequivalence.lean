/-
Biequivalences from translations of the words that do not end at a zero object.
-/
import Canon.Bicategory.Presented.Graded
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.Lemmas.FoamCategories.InducedLinear
import Canon.Lemmas.FoamCategories.PresentedFunctor.CompletionBiequivalence
import Canon.Lemmas.FoamCategories.PresentedFunctor.NonzeroTranslation

/-!
# Biequivalences from translations outside a zero object

A translation outside a zero object (`FoamCat.NonzeroTranslation`) that keeps degrees extends to the
formal direct sums of shifted 1-morphisms. If it is bijective on 2-morphisms, and every 1-morphism
is a direct sum of shifted translations, the extension is a biequivalence.

* `FoamCat.NonzeroTranslation.isLinear_toPseudofunctor`: a translation is linear.
* `FoamCat.NonzeroTranslation.completion`: the extension.
* `FoamCat.NonzeroTranslation.isLinear_completion`: it is linear.
* `FoamCat.NonzeroTranslation.bijOn_deg`: bijectivity in every degree.
* `FoamCat.NonzeroTranslation.isBiequivalence_completion`: **the biequivalence.**
-/

universe u v w

noncomputable section

open CategoryTheory Bicategory PresentedBicategory

namespace FoamCat

/-- An additive bijection that takes homogeneous elements to homogeneous elements of the same degree
is bijective in every degree. -/
theorem bijOn_of_isInternal {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {𝒜 : ℤ → AddSubgroup A} {ℬ : ℤ → AddSubgroup B} (h𝒜 : DirectSum.IsInternal 𝒜)
    (hℬ : DirectSum.IsInternal ℬ) (φ : A →+ B) (hφ : Function.Bijective φ)
    (h : ∀ n, ∀ x ∈ 𝒜 n, φ x ∈ ℬ n) (n : ℤ) : Set.BijOn φ (𝒜 n) (ℬ n) := by
  classical
  let := h𝒜.chooseDecomposition
  let := hℬ.chooseDecomposition
  have key (x : A) : (DirectSum.decompose ℬ (φ x) n : B) = φ (DirectSum.decompose 𝒜 x n) := by
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i x =>
      obtain rfl | hi := eq_or_ne i n
      · rw [DirectSum.decompose_of_mem_same ℬ (h i x x.2), DirectSum.decompose_of_mem_same 𝒜 x.2]
      · rw [DirectSum.decompose_of_mem_ne ℬ (h i x x.2) hi, DirectSum.decompose_of_mem_ne 𝒜 x.2 hi,
          map_zero]
    | add x y hx hy => simp [hx, hy]
  refine ⟨h n, hφ.1.injOn, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hφ.2 y
  exact ⟨_, (DirectSum.decompose 𝒜 x n).2,
    (key x).symm.trans (DirectSum.decompose_of_mem_same ℬ hy)⟩

namespace NonzeroTranslation

variable {X : Type u} {L G : Type w} {X' : Type v} {L' G' k : Type w} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {act' : L' → X' → X'} {reg' : G' → X'}
  {dom' cod' : G' → List L'} {R' : X' → List L' → List L' → Set (PreCell k L' G')} {z : X}
  {obj : X → X'} (T : NonzeroTranslation act reg dom cod R act' reg' dom' cod' R' z obj)
  [Grading (PresentedBicategory k act reg dom cod R)]
  [Grading (PresentedBicategory k act' reg' dom' cod' R')]
  {a b : PresentedBicategory k act reg dom cod R}

attribute [local instance] InducedLinear.homPreadditive InducedLinear.homLinear
  InducedLinear.grading

omit [Grading (PresentedBicategory k act reg dom cod R)] in
/-- The isomorphisms between equal 1-morphisms have degree zero. -/
theorem unitIso_hom_mem {f g : (PresentedBicategory.mk (obj a.as) :
    PresentedBicategory k act' reg' dom' cod' R') ⟶ PresentedBicategory.mk (obj b.as)}
    (h : b.as ≠ z → f.1 = g.1) : (T.unitIso h).hom ∈ Grading.deg f g 0 := by
  by_cases hb : b.as = z
  · rw [(T.subsingleton_hom hb).elim (T.unitIso h).hom 0]
    exact zero_mem _
  · obtain rfl : f = g := Subtype.ext (h hb)
    rw [show (T.unitIso h).hom = 𝟙 f from cell_congr (T.unit_of_ne hb)]
    exact Grading.id_mem f

omit [Grading (PresentedBicategory k act reg dom cod R)]
  [Grading (PresentedBicategory k act' reg' dom' cod' R')] in
/-- The translation is linear on 2-morphisms. -/
theorem isLinear_toPseudofunctor : T.toPseudofunctor.IsLinear k :=
  ⟨fun _ _ => ⟨fun {_ _ η θ} => congrArg InducedBicategory.mkHom₂ (map_add T.map₂ η θ)⟩,
    fun _ _ => ⟨fun η r => congrArg InducedBicategory.mkHom₂ (map_smul T.map₂ r η)⟩⟩

variable (hdeg : ∀ {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b} {n : ℤ}
  {η : f ⟶ g}, b.as ≠ z → η ∈ Grading.deg f g n → T.map₂ η ∈ Grading.deg (T.map f) (T.map g) n)

include hdeg in
/-- The translation keeps degrees. -/
theorem map₂_mem_deg {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g} (hη : η ∈ Grading.deg f g n) :
    T.map₂ η ∈ Grading.deg (T.map f) (T.map g) n := by
  by_cases hb : b.as = z
  · rw [(T.subsingleton_hom hb).elim (T.map₂ η) 0]
    exact zero_mem _
  · exact hdeg hb hη

omit [Grading (PresentedBicategory k act reg dom cod R)] in
/-- The constraints for identities have degree zero. -/
theorem mapId_hom_mem (a : PresentedBicategory k act reg dom cod R) :
    (T.toPseudofunctor.mapId a).hom ∈
      Grading.deg (T.toPseudofunctor.map (𝟙 a)) (𝟙 (T.toPseudofunctor.obj a)) 0 :=
  T.unitIso_hom_mem fun ha => T.map_val ha (𝟙 a)

omit [Grading (PresentedBicategory k act reg dom cod R)] in
/-- The constraints for composites have degree zero. -/
theorem mapComp_hom_mem {a b c : PresentedBicategory k act reg dom cod R} (f : a ⟶ b) (g : b ⟶ c) :
    (T.toPseudofunctor.mapComp f g).hom ∈ Grading.deg (T.toPseudofunctor.map (f ≫ g))
      (T.toPseudofunctor.map f ≫ T.toPseudofunctor.map g) 0 :=
  T.unitIso_hom_mem fun hc => T.map_comp_val hc f g

/-- The pseudofunctor on formal sums of shifted 1-morphisms. -/
def completion : Pseudofunctor (FormalSums (Shifted (PresentedBicategory k act reg dom cod R)))
    (FormalSums (Shifted (InducedBicategory (PresentedBicategory k act' reg' dom' cod' R')
      fun x : X => PresentedBicategory.mk (obj x)))) :=
  formalSumsPseudofunctor (shiftedPseudofunctor T.toPseudofunctor
    (fun hη => T.map₂_mem_deg hdeg hη) T.mapId_hom_mem T.mapComp_hom_mem)
    fun η θ => Subtype.ext (congrArg InducedBicategory.mkHom₂ (map_add T.map₂ η.1 θ.1))

/-- The extension is linear on 2-morphisms. -/
theorem isLinear_completion (hs) (hs') :
    letI := Shifted.formalSumsHomLinear k (PresentedBicategory k act reg dom cod R) hs
    letI := Shifted.formalSumsHomLinear k (InducedBicategory
      (PresentedBicategory k act' reg' dom' cod' R') fun x => PresentedBicategory.mk (obj x)) hs'
    (T.completion hdeg).IsLinear k := by
  let := Shifted.formalSumsHomLinear k (PresentedBicategory k act reg dom cod R) hs
  let := Shifted.formalSumsHomLinear k (InducedBicategory
    (PresentedBicategory k act' reg' dom' cod' R') fun x => PresentedBicategory.mk (obj x)) hs'
  exact ⟨fun a b => ⟨fun {M N φ ψ} => Mat_.hom_ext _ _ fun i j =>
      Subtype.ext (InducedBicategory.hom₂_ext (map_add T.map₂ (φ i j).1 (ψ i j).1))⟩,
    fun a b => ⟨fun {M N} φ r => Mat_.hom_ext _ _ fun i j =>
      Subtype.ext (InducedBicategory.hom₂_ext (map_smul T.map₂ r (φ i j).1))⟩⟩

variable (hR : 1 ∈ R z [] [])
  (hbij : ∀ {a b : PresentedBicategory k act reg dom cod R} (f g : a ⟶ b), b.as ≠ z →
    Function.Bijective fun η : f ⟶ g => T.map₂ η)

include hdeg hR hbij in
/-- A translation that is bijective on 2-morphisms away from the zero object is so in every degree,
and to the zero object as well. -/
theorem bijOn_deg (f g : a ⟶ b) (n : ℤ) : Set.BijOn (fun η : f ⟶ g => T.toPseudofunctor.map₂ η)
    (Grading.deg f g n) (Grading.deg (T.toPseudofunctor.map f) (T.toPseudofunctor.map g) n) := by
  refine bijOn_of_isInternal (Grading.isInternal f g) (Grading.isInternal _ _)
    (AddMonoidHom.mk' (fun η => T.toPseudofunctor.map₂ η)
      fun η θ => congrArg InducedBicategory.mkHom₂ (map_add T.map₂ η θ)) ?_
    (fun n η hη => T.map₂_mem_deg hdeg hη) n
  by_cases hb : b.as = z
  · have h := FurtherTheory.isZero_of_absorbing (reg := reg) (dom := dom) (cod := cod) T.act_zero
      hR (a := a) (b := b) (.inr (Subtype.ext hb))
    exact ⟨fun η θ _ => (h f).eq_of_src η θ, fun η =>
      ⟨0, InducedBicategory.hom₂_ext ((T.subsingleton_hom hb).elim _ _)⟩⟩
  · exact (InducedLinear.homEquiv _ _).symm.bijective.comp (hbij f g hb)

include hR hbij in
/-- **The biequivalence of completions** from a translation that is bijective on 2-morphisms away
from the zero object, if every 1-morphism there is a direct sum of shifted translations. -/
theorem isBiequivalence_completion
    (hsum : ∀ {a b : PresentedBicategory k act reg dom cod R}
      (g : T.toPseudofunctor.obj a ⟶ T.toPseudofunctor.obj b), b.as ≠ z →
      ∃ (n : ℕ) (f : Fin n → (a ⟶ b)) (t : Fin n → ℤ),
        Nonempty (Shifted.oneSum (a := FormalSums.of ⟨T.toPseudofunctor.obj a⟩)
          (b := FormalSums.of ⟨T.toPseudofunctor.obj b⟩) (Shifted.shift g 0) ≅
          ⟨Fin n, fun i => Shifted.Hom.mk (T.toPseudofunctor.map (f i)) (t i)⟩)) :
    (T.completion hdeg).IsBiequivalence := by
  have hobj : Function.Surjective T.toPseudofunctor.obj := fun x => ⟨PresentedBicategory.mk x, rfl⟩
  refine isBiequivalence_formalSums_shifted T.toPseudofunctor
    (fun η θ => congrArg InducedBicategory.mkHom₂ (map_add T.map₂ η θ))
    (fun hη => T.map₂_mem_deg hdeg hη) T.mapId_hom_mem T.mapComp_hom_mem hobj
    (T.bijOn_deg hdeg hR hbij) fun {a b} g => ?_
  by_cases hb : b.as = z
  · exact ⟨0, Fin.elim0, Fin.elim0, ⟨{
      hom := fun _ j => j.elim0
      inv := fun i _ => i.elim0
      hom_inv_id := Mat_.hom_ext _ _ fun _ _ => Subtype.ext
        (InducedBicategory.hom₂_ext ((T.subsingleton_hom hb).elim _ _))
      inv_hom_id := Mat_.hom_ext _ _ fun i _ => i.elim0 }⟩⟩
  · exact hsum g hb

end NonzeroTranslation

end FoamCat
