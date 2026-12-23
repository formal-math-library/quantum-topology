import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.NatIso

/-!
# Normalisation at a slice and the cocycle

Inverse images along all maps, such as those of D-modules along all maps of smooth schemes, compose
up to coherent isomorphisms and need not be exact.  When inverse image along `p : Z ⟶ X` is full, a
map `a^* K → p^* K'` out of a module with `a^* K ≅ p^* K` is determined by its restriction to a
common section `s` of `a` and `p`.  So an isomorphism normalised at `s` is natural, and it
satisfies the cocycle of a product, an action and a projection which go to the slice on a slice.

## Main definitions

* `LanglandsSatake.InverseImages`, `LanglandsSatake.InverseImages.pulledHom`.

## Main results

* `LanglandsSatake.InverseImages.exists_normalised`,
  `LanglandsSatake.InverseImages.naturality_of_normalised`.
* `LanglandsSatake.InverseImages.pulledHom_cocycle`.
-/

noncomputable section

universe v v' u u'

open CategoryTheory

namespace LanglandsSatake

/-- Inverse images of modules along maps, composing up to coherent isomorphisms.  Nothing is asked
of their exactness. -/
structure InverseImages {V : Type u'} [Category.{v'} V] (M : V → Type u)
    [∀ P, Category.{v} (M P)] where
  /-- The inverse image. -/
  pull {P W : V} (f : P ⟶ W) : M W ⥤ M P
  /-- The comparison for a composite. -/
  compIso {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) :
    pull h ≅ pull f ⋙ pull g
  /-- The comparison for an identity. -/
  idIso (P : V) : pull (𝟙 P) ≅ 𝟭 (M P)
  compIso_assoc {R Q P W : V} (r : R ⟶ Q) (s : Q ⟶ P) (t : P ⟶ W) {rs : R ⟶ P} {st : Q ⟶ W}
    {rst : R ⟶ W} (e₁ : r ≫ s = rs) (e₂ : s ≫ t = st) (e₃ : rs ≫ t = rst) (e₄ : r ≫ st = rst)
    (Z : M W) :
    (compIso rs t rst e₃).hom.app Z ≫ (compIso r s rs e₁).hom.app ((pull t).obj Z) =
      (compIso r st rst e₄).hom.app Z ≫ (pull r).map ((compIso s t st e₂).hom.app Z)

namespace InverseImages

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  (I : InverseImages M)

variable {Z Z₂ R X : V} {a p : Z ⟶ X} {A B : Z₂ ⟶ X} {K K' : M X}

/-- A map between two inverse images of modules, pulled back along `g`. -/
def pulledHom (g : Z₂ ⟶ Z) (hA : g ≫ a = A) (hB : g ≫ p = B)
    (i : (I.pull a).obj K ⟶ (I.pull p).obj K') : (I.pull A).obj K ⟶ (I.pull B).obj K' :=
  (I.compIso g a A hA).hom.app K ≫ (I.pull g).map i ≫ (I.compIso g p B hB).inv.app K'

variable {g : Z₂ ⟶ Z} {hA : g ≫ a = A} {hB : g ≫ p = B}

/-- An inverse image of a map pulls back to its inverse image. -/
theorem pulledHom_map {hA' : g ≫ p = B} (f : K ⟶ K') :
    I.pulledHom g hA' hA' ((I.pull p).map f) = (I.pull B).map f :=
  NatIso.naturality_1 (I.compIso g p B hA').symm f

/-- Pulling back a composite. -/
theorem pulledHom_comp {q : Z ⟶ X} {C : Z₂ ⟶ X} (hC : g ≫ q = C) {K'' : M X}
    (i : (I.pull a).obj K ⟶ (I.pull p).obj K') (j : (I.pull p).obj K' ⟶ (I.pull q).obj K'') :
    I.pulledHom g hA hC (i ≫ j) = I.pulledHom g hA hB i ≫ I.pulledHom g hB hC j := by
  simp [pulledHom]

/-- Pulling back twice is pulling back along the composite. -/
theorem pulledHom_pulledHom {A' B' : R ⟶ X} (r : R ⟶ Z₂) (rg : R ⟶ Z) (e : r ≫ g = rg)
    (hA' : r ≫ A = A') (hB' : r ≫ B = B') (i : (I.pull a).obj K ⟶ (I.pull p).obj K') :
    I.pulledHom r hA' hB' (I.pulledHom g hA hB i) =
      I.pulledHom rg (by rw [← e, Category.assoc, hA, hA']) (by rw [← e, Category.assoc, hB, hB'])
        i := by
  have ha := I.compIso_assoc r g a e hA (by rw [← e, Category.assoc, hA, hA']) hA' K
  have hp := I.compIso_assoc r g p e hB (by rw [← e, Category.assoc, hB, hB']) hB' K'
  have hn := (I.compIso r g rg e).hom.naturality i
  simp only [Functor.comp_map] at hn
  simp only [pulledHom, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% ha, ← reassoc_of% hn]
  refine congrArg (_ ≫ _ ≫ ·) ?_
  rw [← cancel_epi ((I.compIso rg p B' (by rw [← e, Category.assoc, hB, hB'])).hom.app K'),
    reassoc_of% hp, ← Functor.map_comp_assoc]
  simp

variable {s : X ⟶ Z} (hsa : s ≫ a = 𝟙 X) (hsp : s ≫ p = 𝟙 X)

/-- Inverse image along an identity is fully faithful. -/
theorem bijective_map_pull_id (K K' : M X) :
    Function.Bijective ((I.pull (𝟙 X)).map : (K ⟶ K') → _) :=
  (Functor.FullyFaithful.ofFullyFaithful (𝟭 (M X))).ofIso (I.idIso X).symm |>.map_bijective K K'

include hsp in
/-- **Two maps of inverse images along `p` which agree on the slice agree**, when inverse image
along `p` is full. -/
theorem eq_of_slice_eq (hfull : Function.Surjective ((I.pull p).map : (K ⟶ K') → _))
    (g g' : (I.pull p).obj K ⟶ (I.pull p).obj K')
    (h : I.pulledHom s hsp hsp g = I.pulledHom s hsp hsp g') : g = g' := by
  obtain ⟨f, rfl⟩ := hfull g
  obtain ⟨f', rfl⟩ := hfull g'
  rw [pulledHom_map, pulledHom_map] at h
  rw [(I.bijective_map_pull_id K K').1 h]

/-- **Normalised maps are unique**: maps out of an inverse image isomorphic to one along `p` agree
when they agree on the slice. -/
theorem eq_of_normalised (hfull : Function.Surjective ((I.pull p).map : (K ⟶ K') → _))
    (i : (I.pull a).obj K ⟶ (I.pull p).obj K) [IsIso i]
    (j j' : (I.pull a).obj K ⟶ (I.pull p).obj K')
    (h : I.pulledHom s hsa hsp j = I.pulledHom s hsa hsp j') : j = j' := by
  rw [← cancel_epi (inv i)]
  refine I.eq_of_slice_eq hsp hfull _ _ ?_
  rw [I.pulledHom_comp (hB := hsa) hsp, I.pulledHom_comp (hB := hsa) hsp, h]

/-- **An isomorphism can be normalised.** -/
theorem exists_normalised (i : (I.pull a).obj K ≅ (I.pull p).obj K) :
    ∃ i' : (I.pull a).obj K ≅ (I.pull p).obj K, I.pulledHom s hsa hsp i'.hom = 𝟙 _ := by
  have : IsIso (I.pulledHom s hsa hsp i.hom) := by
    unfold pulledHom
    infer_instance
  obtain ⟨v, hv⟩ := (I.bijective_map_pull_id K K).2 (inv (I.pulledHom s hsa hsp i.hom))
  obtain ⟨w, hw⟩ := (I.bijective_map_pull_id K K).2 (I.pulledHom s hsa hsp i.hom)
  let e : K ≅ K :=
    { hom := v
      inv := w
      hom_inv_id := (I.bijective_map_pull_id K K).1 (by simp [hv, hw])
      inv_hom_id := (I.bijective_map_pull_id K K).1 (by simp [hv, hw]) }
  refine ⟨i ≪≫ (I.pull p).mapIso e, ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, e]
  rw [I.pulledHom_comp (hB := hsp) hsp, pulledHom_map, hv, IsIso.hom_inv_id]

/-- **Normalised isomorphisms are natural.** -/
theorem naturality_of_normalised (hfull : Function.Surjective ((I.pull p).map : (K ⟶ K') → _))
    (i : (I.pull a).obj K ≅ (I.pull p).obj K) (hi : I.pulledHom s hsa hsp i.hom = 𝟙 _)
    (i' : (I.pull a).obj K' ≅ (I.pull p).obj K') (hi' : I.pulledHom s hsa hsp i'.hom = 𝟙 _)
    (f : K ⟶ K') : (I.pull a).map f ≫ i'.hom = i.hom ≫ (I.pull p).map f := by
  refine I.eq_of_normalised hsa hsp hfull i.hom _ _ ?_
  rw [I.pulledHom_comp (hB := hsa) hsp, I.pulledHom_comp (hB := hsp) hsp, hi, hi', pulledHom_map,
    pulledHom_map, Category.comp_id, Category.id_comp]

variable {P : Z₂ ⟶ X} {m n q : Z₂ ⟶ Z} (hma : m ≫ a = A) (hna : n ≫ a = A)
  (hnp : n ≫ p = B) (hqa : q ≫ a = B) (hqp : q ≫ p = P) (hmp : m ≫ p = P) {s₂ : X ⟶ Z₂}
  (hm : s₂ ≫ m = s) (hn : s₂ ≫ n = s) (hq : s₂ ≫ q = s)

include hm hn hq hsa hsp in
/-- **The cocycle.** With `m` the product, `n` the action of the second jet and `q` the second
jet, a normalised isomorphism pulled back along `m` is the composite of those along `n` and `q`. -/
theorem pulledHom_cocycle (hfull : Function.Surjective ((I.pull P).map : (K ⟶ K) → _))
    (i : (I.pull a).obj K ≅ (I.pull p).obj K) (hi : I.pulledHom s hsa hsp i.hom = 𝟙 _) :
    I.pulledHom m hma hmp i.hom =
      I.pulledHom n hna hnp i.hom ≫ I.pulledHom q hqa hqp i.hom := by
  have hA : s₂ ≫ A = 𝟙 X := by rw [← hma, reassoc_of% hm, hsa]
  have hB : s₂ ≫ B = 𝟙 X := by rw [← hnp, reassoc_of% hn, hsp]
  have hP : s₂ ≫ P = 𝟙 X := by rw [← hqp, reassoc_of% hq, hsp]
  have : IsIso (I.pulledHom m hma hmp i.hom) := by
    unfold pulledHom
    infer_instance
  refine I.eq_of_normalised hA hP hfull (I.pulledHom m hma hmp i.hom) _ _ ?_
  rw [I.pulledHom_comp (hB := hB) hP, I.pulledHom_pulledHom s₂ s hm hA hP,
    I.pulledHom_pulledHom s₂ s hn hA hB, I.pulledHom_pulledHom s₂ s hq hB hP, hi]
  simp

end InverseImages

end LanglandsSatake

end
