/-
Translations between presented 2-categories over all rings.
-/
import Canon.Lemmas.FurtherTheory.PresentedBaseChange
import Canon.Lemmas.FoamCategories.PresentedFunctor.NonzeroTranslation

/-!
# Translations over all rings

A translation of diagrams with integral coefficients (`FoamCat.NonzeroTranslation`) gives one over
every commutative ring. If it is bijective on 2-morphisms, so is the one over the ring.

* `FoamCat.NonzeroTranslation.bijective_map₂_iff`: which translations are bijective.
* `FoamCat.NonzeroTranslation.overRing`: the translation over the ring.
* `FoamCat.NonzeroTranslation.bijective_overRing_map₂`: **it is bijective.**
-/

universe u₁ u₂ u₃ v₁ v₂ v₃ w

open PresentedBicategory FurtherTheory.PresentedBaseChange

noncomputable section

namespace FoamCat.NonzeroTranslation

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {X' : Type v₁} {L' : Type v₂} {G' : Type v₃}
  {k : Type w} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {act' : L' → X' → X'} {reg' : G' → X'} {dom' cod' : G' → List L'} {z : X} {obj : X → X'}
  {Rₖ : X → List L → List L → Set (PreCell k L G)}
  {Rₖ' : X' → List L' → List L' → Set (PreCell k L' G')}

/-- A translation is bijective on 2-morphisms if and only if it reflects relations, and every diagram
is a translation up to relations. -/
theorem bijective_map₂_iff
    (T : NonzeroTranslation act reg dom cod Rₖ act' reg' dom' cod' Rₖ' z obj)
    {a b : PresentedBicategory k act reg dom cod Rₖ} (f g : a ⟶ b) (hb : b.as ≠ z) :
    (Function.Bijective fun η : f ⟶ g => T.map₂ η) ↔
      (∀ m ∈ cells k act reg dom cod a.as f.1 g.1,
        T.diag m ∈ ideal k act' reg' dom' cod' Rₖ' (obj a.as) (f.1.map T.letter)
          (g.1.map T.letter) → m ∈ ideal k act reg dom cod Rₖ a.as f.1 g.1) ∧
      ∀ n ∈ cells k act' reg' dom' cod' (obj a.as) (f.1.map T.letter) (g.1.map T.letter),
        ∃ m ∈ cells k act reg dom cod a.as f.1 g.1, T.diag m - n ∈
          ideal k act' reg' dom' cod' Rₖ' (obj a.as) (f.1.map T.letter) (g.1.map T.letter) := by
  have e (m : PreCell k L G) : T.unit b.as * T.diag m = T.diag m := by
    rw [T.unit_of_ne hb, one_mul]
  have hT {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
      T.diag m ∈ cells k act' reg' dom' cod' (obj a.as) (T.map f).1 (T.map g).1 :=
    e m ▸ T.unit_mul_mem hm
  have key {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
      T.map₂ (cell f g m hm) = cell (T.map f) (T.map g) (T.diag m) (hT hm) := cell_congr (e m)
  rw [← T.map_val hb, ← T.map_val hb]
  refine and_congr ((injective_iff_map_eq_zero (T.map₂ (f := f) (g := g))).trans
    ⟨fun h m hm hm' => ?_, fun h η hη => ?_⟩) ⟨fun h n hn => ?_, fun h θ => ?_⟩
  · have h₀ := h (cell f g m hm)
    rw [key hm, cell_eq_zero_iff, cell_eq_zero_iff] at h₀
    exact h₀ hm'
  · obtain ⟨m, hm, rfl⟩ := exists_cell η
    rw [key hm, cell_eq_zero_iff] at hη
    exact cell_eq_zero_iff.2 (h m hm hη)
  · obtain ⟨η, hη⟩ := h (cell (T.map f) (T.map g) n hn)
    obtain ⟨m, hm, rfl⟩ := exists_cell η
    dsimp only at hη
    rw [key hm, cell_eq_cell_iff] at hη
    exact ⟨m, hm, hη⟩
  · obtain ⟨n, hn, rfl⟩ := exists_cell θ
    obtain ⟨m, hm, h⟩ := h n hn
    refine ⟨cell f g m hm, ?_⟩
    dsimp only
    rw [key hm, cell_eq_cell_iff]
    exact h

variable {R : X → List L → List L → Set (PreCell ℤ L G)}
  {R' : X' → List L' → List L' → Set (PreCell ℤ L' G')}
  (S : NonzeroTranslation act reg dom cod R act' reg' dom' cod' R' z obj)

variable (k) in
/-- The translation of diagrams with coefficients in `k`. -/
def diagOver : PreCell k L G →ₐ[k] PreCell k L' G' :=
  FreeAlgebra.lift k fun l => toRing k (S.diag (FreeAlgebra.ι ℤ l))

/-- The translation of a layer. -/
theorem diagOver_ι (l : Layer L G) :
    S.diagOver k (FreeAlgebra.ι k l) = toRing k (S.diag (FreeAlgebra.ι ℤ l)) :=
  FreeAlgebra.lift_ι_apply _ l

/-- Combinations of diagrams can be translated before their coefficients are read in `k`. -/
theorem diagOver_toRing (m : PreCell ℤ L G) :
    S.diagOver k (toRing k m) = toRing k (S.diag m) := by
  induction m using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 l => rw [toRing_ι, diagOver_ι]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- Words beside a diagram go to their images beside its image. -/
theorem diagOver_whisk (u v : List L) (m : PreCell k L G) :
    S.diagOver k (whisk k u v m) = whisk k (u.map S.letter) (v.map S.letter) (S.diagOver k m) := by
  induction m using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 l =>
    rw [← toRing_ι, ← toRing_whisk, diagOver_toRing, diag_whisk, toRing_whisk, diagOver_toRing]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

variable {a : X} {u v : List L} {m : PreCell k L G}

/-- Diagrams go to diagrams between the images of their words. -/
theorem diagOver_mem (hu : wordAct act u a ≠ z) (hm : m ∈ cells k act reg dom cod a u v) :
    S.diagOver k m ∈ cells k act' reg' dom' cod' (obj a) (u.map S.letter) (v.map S.letter) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [← toRing_prod, diagOver_toRing]
    exact toRing_mem_cells (S.diag_mem hu (prod_mem_cells hd))
  | zero => simp
  | add m n _ _ hm hn => rw [map_add]; exact add_mem hm hn
  | smul c m _ hm => rw [map_smul]; exact Submodule.smul_mem _ c hm

/-- Relations go to relations. -/
theorem diagOver_mem_ideal (hu : wordAct act u a ≠ z)
    (hm : m ∈ ideal k act reg dom cod (relationsOver k act reg dom cod R) a u v) :
    S.diagOver k m ∈ ideal k act' reg' dom' cod' (relationsOver k act' reg' dom' cod' R') (obj a)
      (u.map S.letter) (v.map S.letter) := by
  let Φ : Hom₂ ℤ act reg dom cod R a u v →ₗ[ℤ]
      Hom₂ ℤ act' reg' dom' cod' R' (obj a) (u.map S.letter) (v.map S.letter) :=
    Submodule.mapQ _ _ (S.diag.toLinearMap.restrict fun _ h => S.diag_mem hu h)
      fun _ h => S.diag_ideal hu h
  obtain ⟨g, hg, -⟩ := existsUnique_lift_homOver (k := k)
    ((homOver k act' reg' dom' cod' R' (obj a) (u.map S.letter) (v.map S.letter)).comp
      Φ.toAddMonoidHom)
  have key : ∀ m (hm : m ∈ cells k act reg dom cod a u v),
      g (Hom₂.mk _ m hm) = Hom₂.mk _ (S.diagOver k m) (S.diagOver_mem hu hm) := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨d, hd, rfl⟩ := hm
      refine (congrArg g (Hom₂.mk_congr (toRing_prod k d).symm)).trans
        ((hg (Hom₂.mk R _ (prod_mem_cells hd))).trans (Hom₂.mk_congr ?_))
      exact (S.diagOver_toRing _).symm.trans (congrArg _ (toRing_prod k d))
    | zero => rw [Hom₂.mk_zero, map_zero, ← Hom₂.mk_zero]; exact Hom₂.mk_congr (map_zero _).symm
    | add m n hm hn ihm ihn =>
      rw [Hom₂.mk_add hm hn, map_add, ihm, ihn, ← Hom₂.mk_add]
      exact Hom₂.mk_congr (map_add _ _ _).symm
    | smul c m hm ih =>
      rw [Hom₂.mk_smul c hm, map_smul, ih, ← Hom₂.mk_smul]
      exact Hom₂.mk_congr (map_smul _ _ _).symm
  have hc := ideal_le_cells _ _ _ hm
  rw [← Hom₂.mk_eq_zero_iff (hm := S.diagOver_mem hu hc), ← key m hc,
    Hom₂.mk_eq_zero_iff.2 hm, map_zero]

/-- **The translation over the ring**: the relations there are the integral ones. -/
def overRing (hR : Rₖ = relationsOver k act reg dom cod R)
    (hR' : Rₖ' = relationsOver k act' reg' dom' cod' R') :
    NonzeroTranslation act reg dom cod Rₖ act' reg' dom' cod' Rₖ' z obj where
  letter := S.letter
  diag := S.diagOver k
  toZero := S.toZero
  act_zero := S.act_zero
  act_obj_zero := S.act_obj_zero
  one_mem := hR' ▸ ⟨1, ⟨S.one_mem, one_mem_cells _ _⟩, map_one _⟩
  wordAct_toZero := S.wordAct_toZero
  wordAct_map := S.wordAct_map
  diag_whisk := S.diagOver_whisk
  diag_mem := S.diagOver_mem
  diag_ideal := by
    subst hR hR'
    exact S.diagOver_mem_ideal

/-- **A translation that is bijective on 2-morphisms over the integers is so over every ring.** -/
theorem bijective_overRing_map₂ (hR : Rₖ = relationsOver k act reg dom cod R)
    (hR' : Rₖ' = relationsOver k act' reg' dom' cod' R')
    (h : ∀ {a b : PresentedBicategory ℤ act reg dom cod R} (f g : a ⟶ b), b.as ≠ z →
      Function.Bijective fun η : f ⟶ g => S.map₂ η)
    {a b : PresentedBicategory k act reg dom cod Rₖ} (f g : a ⟶ b) (hb : b.as ≠ z) :
    Function.Bijective fun η : f ⟶ g => (S.overRing hR hR').map₂ η := by
  subst hR hR'
  let a₀ : PresentedBicategory ℤ act reg dom cod R := .mk a.as
  let b₀ : PresentedBicategory ℤ act reg dom cod R := .mk b.as
  let f₀ : a₀ ⟶ b₀ := homMk f.1 f.2
  let g₀ : a₀ ⟶ b₀ := homMk g.1 g.2
  let Φ := AddEquiv.ofBijective (S.map₂ (f := f₀) (g := g₀)).toAddMonoidHom (h f₀ g₀ hb)
  let p := homOver k act reg dom cod R a.as f.1 g.1
  let q := homOver k act' reg' dom' cod' R' (obj a.as) (S.map f₀).1 (S.map g₀).1
  let F : (f ⟶ g) →ₗ[k] _ := (S.overRing rfl rfl).map₂
  have hF : ∀ η, F (p η) = q (Φ η) := fun η => by
    obtain ⟨m, hm, rfl⟩ := exists_cell (f := f₀) (g := g₀) η
    refine Hom₂.mk_congr ?_
    change unit _ b.as * S.diagOver k (toRing k m) = toRing k (S.unit b₀.as * S.diag m)
    rw [unit_of_ne _ hb, S.unit_of_ne (b := b₀) hb, one_mul, one_mul, diagOver_toRing]
  obtain ⟨H, hH, -⟩ := existsUnique_lift_homOver (k := k) (p.comp Φ.symm.toAddMonoidHom)
  have h₁ : H ∘ₗ F = LinearMap.id := LinearMap.ext_on span_range_homOver <| by
    rintro _ ⟨η, rfl⟩
    exact (congrArg H (hF η)).trans ((hH _).trans (congrArg p (Φ.symm_apply_apply η)))
  have h₂ : F ∘ₗ H = LinearMap.id := LinearMap.ext_on span_range_homOver <| by
    rintro _ ⟨η, rfl⟩
    exact (congrArg F (hH η)).trans ((hF _).trans (congrArg q (Φ.apply_symm_apply η)))
  exact Function.bijective_iff_has_inverse.2
    ⟨H, LinearMap.congr_fun h₁, LinearMap.congr_fun h₂⟩

end FoamCat.NonzeroTranslation
