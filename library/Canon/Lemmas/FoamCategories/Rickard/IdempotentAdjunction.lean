/-
Adjunctions between images of idempotents on shifted 1-morphisms, and their conjugates.
-/
import Canon.Lemmas.Bicategory.FormalSumsAdjunction
import Canon.Lemmas.Bicategory.ShiftedAdjunction
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.FurtherTheory.Bicategory.RetractAdjunction
import Canon.Lemmas.FoamCategories.Rickard.Terms

/-!
# Adjunctions between images of idempotents

Let `l ⊣ r` be an adjunction of 1-morphisms of a graded bicategory, and let `e` and `e'` be
idempotents of degree zero on `l` and `r`.  If `e = p ≫ q`, and `e'` is conjugate to `q ≫ p`, then
the image of `e` is left adjoint to the image of `e'` in the completed bicategory, with grading
shifts that make up for the degrees of the unit and of `p`.

* `FoamCat.idemAdjunction`: the adjunction.
* `FoamCat.conjugateEquiv_idemAdjunction`: a 2-morphism `y` between images of left adjoints is
  conjugate to `x` between the images of the right adjoints when `p₂ ≫ z = y ≫ p₁`, where `z` is
  conjugate to `x` before the idempotents are split.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace FoamCat

section Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- A map of left adjoints and a map of right adjoints that agree against the counits are
conjugate. -/
theorem conjugateEquiv_eq_of_counit {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) {y : l₂ ⟶ l₁} {x : r₁ ⟶ r₂}
    (h : x ▷ l₂ ≫ adj₂.counit = r₁ ◁ y ≫ adj₁.counit) : conjugateEquiv adj₁ adj₂ y = x := by
  have key : ∀ x : r₁ ⟶ r₂, x = 𝟙 _ ⊗≫ r₁ ◁ adj₂.unit ⊗≫ (x ▷ l₂ ≫ adj₂.counit) ▷ r₂ ⊗≫ 𝟙 _ := by
    intro x
    calc
      _ = x ⊗≫ rightZigzag adj₂.unit adj₂.counit ⊗≫ 𝟙 _ := by
        rw [adj₂.right_triangle]
        bicategory
      _ = 𝟙 _ ⊗≫ (x ▷ 𝟙 a ≫ r₂ ◁ adj₂.unit) ⊗≫ adj₂.counit ▷ r₂ ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        bicategory
  rw [key (conjugateEquiv adj₁ adj₂ y), Adjunction.conjugateEquiv_counit, ← h, ← key]

/-- Let `l' ⊣ r`, and let the idempotent `e = p ≫ q` of `l` factor through `l'`.  If `q ≫ p`
corresponds to an idempotent of `r`, then the images of the two idempotents are adjoint. -/
theorem exists_adjunction_karoubi {l l' : a ⟶ b} {r : b ⟶ a} (adj : l' ⊣ r) {e : l ⟶ l}
    (he : e ≫ e = e) {e' : r ⟶ r} (he' : e' ≫ e' = e') {p : l ⟶ l'} {q : l' ⟶ l}
    (hpq : p ≫ q = e) (hep : e ≫ p = p) (hqe : q ≫ e = q)
    (h : e' ▷ l' ≫ adj.counit = r ◁ (q ≫ p) ≫ adj.counit) :
    ∃ A : Bicategory.Adjunction (B := LocalIdempotentCompletion B) (a := a) (b := b)
      (⟨l, e, he⟩ : Idempotents.Karoubi (a ⟶ b)) (⟨r, e', he'⟩ : Idempotents.Karoubi (b ⟶ a)),
      A.counit.f = r ◁ p ≫ adj.counit := by
  let P : Idempotents.Karoubi (a ⟶ b) := ⟨l, e, he⟩
  let R : Idempotents.Karoubi (b ⟶ a) := ⟨r, e', he'⟩
  let i : P ⟶ (Idempotents.toKaroubi _).obj l' := ⟨p, by simp [P, hep]⟩
  let s : (Idempotents.toKaroubi _).obj l' ⟶ P := ⟨q, by simp [P, hqe]⟩
  refine ⟨FurtherTheory.adjunctionOfRetracts
    ((LocalIdempotentCompletion.inclusion B).mapAdjunction adj)
    i s (Idempotents.Karoubi.Hom.ext hpq) R.decompId_i R.decompId_p R.decompId.symm
    (Idempotents.Karoubi.Hom.ext ?_), ?_⟩
  · change hcomp₂ (e' ≫ e') (𝟙 l') ≫ 𝟙 (r ≫ l') ≫ adj.counit ≫ 𝟙 (𝟙 b) =
        hcomp₂ (𝟙 r) (q ≫ p) ≫ 𝟙 (r ≫ l') ≫ adj.counit ≫ 𝟙 (𝟙 b)
    simpa [hcomp₂, he'] using h
  · change hcomp₂ e' p ≫ hcomp₂ e' (𝟙 l') ≫ 𝟙 (r ≫ l') ≫ adj.counit ≫ 𝟙 (𝟙 b) = _
    have h1 : r ◁ p ≫ e' ▷ l' ≫ adj.counit = r ◁ p ≫ adj.counit := by
      rw [h, ← whiskerLeft_comp_assoc, reassoc_of% hpq, hep]
    simp [hcomp₂, ← whisker_exchange_assoc, h1]

end Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B}

/-- The horizontal composite of two matrices of 2-morphisms is the matrix of the horizontal
composites. -/
theorem hcomp₂_formalSums {a b c : FormalSums (Shifted B)} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') : hcomp₂ η θ = matCompMap (B := Shifted B) η θ := by
  refine Eq.trans (show _ = matCompMap (B := Shifted B) η (𝟙 g) ≫
    matCompMap (B := Shifted B) (𝟙 f') θ from rfl) ?_
  rw [← matCompMap_comp, Category.comp_id, Category.id_comp]

section Entry

variable {l : a ⟶ b} {r : b ⟶ a} {t t' : ℤ} {e : l ⟶ l} {he : e ≫ e = e}
  {hd : e ∈ Grading.deg l l 0} {e' : r ⟶ r} {he' : e' ≫ e' = e'} {hd' : e' ∈ Grading.deg r r 0}

/-- The one entry of the matrix of the counit of an adjunction between two images of idempotents
on shifted 1-morphisms. -/
abbrev counitEntry
    (A : Bicategory.Adjunction (B := LocalIdempotentCompletion (FormalSums (Shifted B)))
      (a := (Shifted.mk a : Shifted B)) (b := (Shifted.mk b : Shifted B))
      (Shifted.idemObj l t e he hd) (Shifted.idemObj r t' e' he' hd')) : r ≫ l ⟶ 𝟙 b :=
  (A.counit.f (PUnit.unit, PUnit.unit) PUnit.unit).1

/-- The idempotents fix the entry of the counit. -/
theorem hcomp_comp_counitEntry
    (A : Bicategory.Adjunction (B := LocalIdempotentCompletion (FormalSums (Shifted B)))
      (a := (Shifted.mk a : Shifted B)) (b := (Shifted.mk b : Shifted B))
      (Shifted.idemObj l t e he hd) (Shifted.idemObj r t' e' he' hd')) :
    (e' ▷ l ≫ r ◁ e) ≫ counitEntry A = counitEntry A := by
  have h := congrArg (fun z => (z (PUnit.unit, PUnit.unit) PUnit.unit).1)
    (Idempotents.Karoubi.p_comp A.counit)
  refine Eq.trans ?_ h
  erw [LocalIdempotentCompletion.comp_p, hcomp₂_formalSums, Mat_.comp_apply,
    Fintype.sum_eq_single (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ hb => absurd rfl hb)]
  rfl

end Entry

section Adjunction

variable {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r) {n d t t' : ℤ}
  (hu : adj.unit ∈ Grading.deg _ _ n) (hc : adj.counit ∈ Grading.deg _ _ (-n)) {e : l ⟶ l}
  (he : e ≫ e = e) (hd : e ∈ Grading.deg l l 0) {e' : r ⟶ r} (he' : e' ≫ e' = e')
  (hd' : e' ∈ Grading.deg r r 0) {p q : l ⟶ l} (hp : p ∈ Grading.deg l l d)
  (hq : q ∈ Grading.deg l l (-d)) (hpq : p ≫ q = e) (hqp : conjugateEquiv adj adj (q ≫ p) = e')
  (ht : t + t' = d - n)

include hu hc hp hq hpq hqp ht in
/-- The images of an idempotent `e = p ≫ q` on a left adjoint and of the conjugate of `q ≫ p` on the
right adjoint are adjoint. -/
theorem exists_adjunction_idemObj :
    ∃ A : Bicategory.Adjunction (B := LocalIdempotentCompletion (FormalSums (Shifted B)))
      (a := (Shifted.mk a : Shifted B)) (b := (Shifted.mk b : Shifted B))
      (Shifted.idemObj l t e he hd) (Shifted.idemObj r t' e' he' hd'),
      counitEntry A = r ◁ (e ≫ p) ≫ adj.counit := by
  have hqp' : q ≫ e ≫ p = q ≫ p := by
    refine (conjugateEquiv adj adj).injective (Eq.trans ?_ (hqp.trans he'.symm).symm)
    rw [← hpq, ← hqp, Bicategory.conjugateEquiv_comp, Category.assoc, Category.assoc]
  let pp : Shifted.shift l t ⟶ Shifted.shift l (t - d) := ⟨e ≫ p,
    Grading.mem_of_eq (show 0 + d = t - (t - d) by ring) (Grading.comp_mem hd hp)⟩
  let qq : Shifted.shift l (t - d) ⟶ Shifted.shift l t := ⟨q ≫ e,
    Grading.mem_of_eq (show -d + 0 = t - d - t by ring) (Grading.comp_mem hq hd)⟩
  have h1 : matOfMap (B := Shifted B) pp ≫ matOfMap (B := Shifted B) qq =
      (Shifted.idemObj l t e he hd).p := by
    rw [matOfMap_comp]
    exact congrArg (matOfMap (B := Shifted B)) (Subtype.ext
      (show (e ≫ p) ≫ q ≫ e = e by rw [Category.assoc, reassoc_of% hpq, he, he]))
  have h2 : (Shifted.idemObj l t e he hd).p ≫ matOfMap (B := Shifted B) pp =
      matOfMap (B := Shifted B) pp := by
    refine (matOfMap_comp (B := Shifted B) _ _).trans ?_
    exact congrArg (matOfMap (B := Shifted B)) (Subtype.ext
      (show e ≫ e ≫ p = e ≫ p by rw [reassoc_of% he]))
  have h3 : matOfMap (B := Shifted B) qq ≫ (Shifted.idemObj l t e he hd).p =
      matOfMap (B := Shifted B) qq := by
    refine (matOfMap_comp (B := Shifted B) _ _).trans ?_
    exact congrArg (matOfMap (B := Shifted B)) (Subtype.ext
      (show (q ≫ e) ≫ e = q ≫ e by rw [Category.assoc, he]))
  have h4 : matOfMap (B := Shifted B) qq ≫ matOfMap (B := Shifted B) pp =
      matOfMap (B := Shifted B) (qq ≫ pp) := matOfMap_comp (B := Shifted B) _ _
  have hl := congrArg Subtype.val (FormalSums.id_single (Shifted.shift l (t - d)))
  have hr := congrArg Subtype.val (FormalSums.id_single (Shifted.shift r t'))
  obtain ⟨A, hA⟩ := exists_adjunction_karoubi (FormalSums.adjunctionSingle
    (Shifted.adjunction adj hu hc (s := t - d) (t := t') (by linarith)))
    (Shifted.idemObj l t e he hd).idem (Shifted.idemObj r t' e' he' hd').idem h1 h2 h3 (by
      refine Eq.trans ?_ (congrArg (fun z => FormalSums.single (Shifted.shift r t') ◁ z ≫
        (FormalSums.adjunctionSingle (Shifted.adjunction adj hu hc _)).counit) h4.symm)
      refine funext fun ⟨⟨⟩, ⟨⟩⟩ => funext fun ⟨⟩ => ?_
      erw [Mat_.comp_apply, Mat_.comp_apply,
        Fintype.sum_eq_single (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ hb => absurd rfl hb),
        Fintype.sum_eq_single (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ hb => absurd rfl hb)]
      refine Subtype.ext ?_
      refine (congrArg (fun z : l ⟶ l => hcomp₂B e' z ≫ adj.counit) hl).trans (Eq.trans ?_
        (congrArg (fun z : r ⟶ r => hcomp₂B z ((q ≫ e) ≫ e ≫ p) ≫ adj.counit) hr).symm)
      show (e' ▷ l ≫ r ◁ 𝟙 l) ≫ adj.counit = (𝟙 r ▷ l ≫ r ◁ ((q ≫ e) ≫ e ≫ p)) ≫ adj.counit
      rw [whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.id_comp, Category.assoc,
        reassoc_of% he, hqp', ← hqp, Adjunction.conjugateEquiv_counit])
  refine ⟨A, (congrArg (fun z => (z (PUnit.unit, PUnit.unit) PUnit.unit).1) hA).trans ?_⟩
  erw [Mat_.comp_apply,
    Fintype.sum_eq_single (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ hb => absurd rfl hb)]
  refine (congrArg (fun z : r ⟶ r => hcomp₂B z (e ≫ p) ≫ adj.counit) hr).trans ?_
  show (𝟙 r ▷ l ≫ r ◁ (e ≫ p)) ≫ adj.counit = _
  rw [id_whiskerRight, Category.id_comp]

/-- The adjunction between the image of an idempotent `e = p ≫ q` on a left adjoint and the image of
the conjugate of `q ≫ p` on the right adjoint. -/
def idemAdjunction :
    Bicategory.Adjunction (B := LocalIdempotentCompletion (FormalSums (Shifted B)))
      (a := (Shifted.mk a : Shifted B)) (b := (Shifted.mk b : Shifted B))
      (Shifted.idemObj l t e he hd) (Shifted.idemObj r t' e' he' hd') :=
  (exists_adjunction_idemObj adj hu hc he hd he' hd' hp hq hpq hqp ht).choose

/-- The counit of the adjunction is `p` followed by the given counit. -/
theorem counitEntry_idemAdjunction :
    counitEntry (idemAdjunction adj hu hc he hd he' hd' hp hq hpq hqp ht) =
      r ◁ (e ≫ p) ≫ adj.counit :=
  (exists_adjunction_idemObj adj hu hc he hd he' hd' hp hq hpq hqp ht).choose_spec

end Adjunction

/-- Two 2-morphisms between images of idempotents that agree against the counits are
conjugate. -/
theorem conjugateEquiv_idemMap {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} {t₁ t₂ t₁' t₂' : ℤ}
    {e₁ : l₁ ⟶ l₁} {he₁ : e₁ ≫ e₁ = e₁} {hd₁ : e₁ ∈ Grading.deg l₁ l₁ 0}
    {e₂ : l₂ ⟶ l₂} {he₂ : e₂ ≫ e₂ = e₂} {hd₂ : e₂ ∈ Grading.deg l₂ l₂ 0}
    {e₁' : r₁ ⟶ r₁} {he₁' : e₁' ≫ e₁' = e₁'} {hd₁' : e₁' ∈ Grading.deg r₁ r₁ 0}
    {e₂' : r₂ ⟶ r₂} {he₂' : e₂' ≫ e₂' = e₂'} {hd₂' : e₂' ∈ Grading.deg r₂ r₂ 0}
    (A₁ : Bicategory.Adjunction (B := LocalIdempotentCompletion (FormalSums (Shifted B)))
      (a := (Shifted.mk a : Shifted B)) (b := (Shifted.mk b : Shifted B))
      (Shifted.idemObj l₁ t₁ e₁ he₁ hd₁) (Shifted.idemObj r₁ t₁' e₁' he₁' hd₁'))
    (A₂ : Bicategory.Adjunction (B := LocalIdempotentCompletion (FormalSums (Shifted B)))
      (a := (Shifted.mk a : Shifted B)) (b := (Shifted.mk b : Shifted B))
      (Shifted.idemObj l₂ t₂ e₂ he₂ hd₂) (Shifted.idemObj r₂ t₂' e₂' he₂' hd₂'))
    {y : l₂ ⟶ l₁} (hy : y ∈ Grading.deg l₂ l₁ (t₂ - t₁)) (hfix : e₂ ≫ y ≫ e₁ = y)
    {x : r₁ ⟶ r₂} (hx : x ∈ Grading.deg r₁ r₂ (t₁' - t₂')) (hfix' : e₁' ≫ x ≫ e₂' = x)
    (h : x ▷ l₂ ≫ counitEntry A₂ = r₁ ◁ y ≫ counitEntry A₁) :
    conjugateEquiv A₁ A₂ (idemMap y hy hfix) = idemMap x hx hfix' := by
  refine conjugateEquiv_eq_of_counit A₁ A₂ (Idempotents.Karoubi.Hom.ext ?_)
  refine funext fun ⟨⟨⟩, ⟨⟩⟩ => funext fun ⟨⟩ => Subtype.ext ?_
  have hx' : x ≫ e₂' = x := by
    rw [← hfix', Category.assoc, Category.assoc, he₂']
  have hy' : y ≫ e₁ = y := by
    rw [← hfix, Category.assoc, Category.assoc, he₁]
  have hL : (x ▷ l₂ ≫ r₂ ◁ e₂) ≫ counitEntry A₂ = x ▷ l₂ ≫ counitEntry A₂ := by
    refine Eq.trans ?_ (congrArg (x ▷ l₂ ≫ ·) (hcomp_comp_counitEntry A₂))
    rw [Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, hx']
  have hR : (e₁' ▷ l₂ ≫ r₁ ◁ y) ≫ counitEntry A₁ = r₁ ◁ y ≫ counitEntry A₁ := by
    refine Eq.trans ?_ (congrArg (r₁ ◁ y ≫ ·) (hcomp_comp_counitEntry A₁))
    rw [← whisker_exchange e₁' e₁, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc, hy',
      whisker_exchange_assoc]
  refine Eq.trans ?_ ((hL.trans (h.trans hR.symm)).trans ?_)
  · erw [Idempotents.Karoubi.comp_f, LocalIdempotentCompletion.whiskerRight_f,
      hcomp₂_formalSums, Mat_.comp_apply,
      Fintype.sum_eq_single (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ hb => absurd rfl hb)]
    rfl
  · erw [Idempotents.Karoubi.comp_f, LocalIdempotentCompletion.whiskerLeft_f,
      hcomp₂_formalSums, Mat_.comp_apply,
      Fintype.sum_eq_single (PUnit.unit, PUnit.unit) (fun ⟨⟨⟩, ⟨⟩⟩ hb => absurd rfl hb)]
    rfl

/-- Conjugates between images of idempotents: if `z` is conjugate to `x` and `p₂ ≫ z = y ≫ p₁`, then
`y` is conjugate to `x` between the images. -/
theorem conjugateEquiv_idemAdjunction {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) {n₁ n₂ d₁ d₂ t₁ t₂ t₁' t₂' : ℤ}
    (hu₁ : adj₁.unit ∈ Grading.deg _ _ n₁) (hc₁ : adj₁.counit ∈ Grading.deg _ _ (-n₁))
    (hu₂ : adj₂.unit ∈ Grading.deg _ _ n₂) (hc₂ : adj₂.counit ∈ Grading.deg _ _ (-n₂))
    {e₁ p₁ q₁ : l₁ ⟶ l₁} (he₁ : e₁ ≫ e₁ = e₁) (hd₁ : e₁ ∈ Grading.deg l₁ l₁ 0)
    {e₂ p₂ q₂ : l₂ ⟶ l₂} (he₂ : e₂ ≫ e₂ = e₂) (hd₂ : e₂ ∈ Grading.deg l₂ l₂ 0)
    {e₁' : r₁ ⟶ r₁} (he₁' : e₁' ≫ e₁' = e₁') (hd₁' : e₁' ∈ Grading.deg r₁ r₁ 0)
    {e₂' : r₂ ⟶ r₂} (he₂' : e₂' ≫ e₂' = e₂') (hd₂' : e₂' ∈ Grading.deg r₂ r₂ 0)
    (hp₁ : p₁ ∈ Grading.deg l₁ l₁ d₁) (hq₁ : q₁ ∈ Grading.deg l₁ l₁ (-d₁)) (hpq₁ : p₁ ≫ q₁ = e₁)
    (hqp₁ : conjugateEquiv adj₁ adj₁ (q₁ ≫ p₁) = e₁') (ht₁ : t₁ + t₁' = d₁ - n₁)
    (hp₂ : p₂ ∈ Grading.deg l₂ l₂ d₂) (hq₂ : q₂ ∈ Grading.deg l₂ l₂ (-d₂)) (hpq₂ : p₂ ≫ q₂ = e₂)
    (hqp₂ : conjugateEquiv adj₂ adj₂ (q₂ ≫ p₂) = e₂') (ht₂ : t₂ + t₂' = d₂ - n₂)
    {y : l₂ ⟶ l₁} (hy : y ∈ Grading.deg l₂ l₁ (t₂ - t₁)) (hfix : e₂ ≫ y ≫ e₁ = y)
    {x : r₁ ⟶ r₂} (hx : x ∈ Grading.deg r₁ r₂ (t₁' - t₂')) (hfix' : e₁' ≫ x ≫ e₂' = x)
    {z : l₂ ⟶ l₁} (hz : conjugateEquiv adj₁ adj₂ z = x) (h : p₂ ≫ z = y ≫ p₁) :
    conjugateEquiv (idemAdjunction adj₁ hu₁ hc₁ he₁ hd₁ he₁' hd₁' hp₁ hq₁ hpq₁ hqp₁ ht₁)
        (idemAdjunction adj₂ hu₂ hc₂ he₂ hd₂ he₂' hd₂' hp₂ hq₂ hpq₂ hqp₂ ht₂)
        (idemMap y hy hfix) = idemMap x hx hfix' := by
  refine conjugateEquiv_idemMap _ _ hy hfix hx hfix' ?_
  have h1 : e₂ ≫ p₂ ≫ z = y ≫ e₁ ≫ p₁ := by
    rw [h, ← hfix]
    simp only [Category.assoc, reassoc_of% he₁, reassoc_of% he₂]
  rw [counitEntry_idemAdjunction, counitEntry_idemAdjunction, ← hz, ← whisker_exchange_assoc,
    Adjunction.conjugateEquiv_counit, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc, h1]

end FoamCat

end
