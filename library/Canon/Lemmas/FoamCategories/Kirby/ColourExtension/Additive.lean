import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Variables
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Functors additive in each variable, and their extension to formal sums and summands

A functor of tuples that is additive in each variable extends to tuples of formal sums and to
tuples of direct summands, staying additive in each variable, and a natural transformation
between two such extensions is determined by, and exists for, one between the restrictions.

## Main results

* `FoamCat.AdditiveInEach.exists_matExtension`, `FoamCat.AdditiveInEach.whiskerLeft_mat_bijective`.
* `FoamCat.AdditiveInEach.exists_karoubiExtension`, `FoamCat.whiskerLeft_karoubi_bijective`.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace FoamCat

variable {r : ℕ} {C : Type u} [Category.{v} C] [Preadditive C]
  {E : Type u'} [Category.{v'} E] [Preadditive E]

/-- The functor is additive in each entry of a tuple of morphisms. -/
def AdditiveInEach (F : (Fin r → C) ⥤ E) : Prop :=
  ∀ ⦃A B : Fin r → C⦄ (f : A ⟶ B) (i : Fin r) (g h : A i ⟶ B i),
    F.map (Function.update f i (g + h)) =
      F.map (Function.update f i g) + F.map (Function.update f i h)

/-- Additivity of the functors of one variable is additivity in each entry. -/
theorem additiveInEach_of_lines {F : (Fin r → C) ⥤ E}
    (hF : ∀ i Y, (Prod.sectR Y C ⋙ colourInsert i ⋙ F).Additive) : AdditiveInEach F := by
  intro A B f i g h
  let Y : {j : Fin r // j ≠ i} → C := fun j => A j
  let Y' : {j : Fin r // j ≠ i} → C := fun j => B j
  let line (x : A i ⟶ B i) : (colourInsert i).obj (Y, A i) ⟶ (colourInsert i).obj (Y, B i) :=
    (Prod.sectR Y C ⋙ colourInsert i).map x
  let move : ((Y, B i) : ({j : Fin r // j ≠ i} → C) × C) ⟶ (Y', B i) :=
    Prod.mkHom (fun j => f j.1) (𝟙 (B i))
  let rest : (colourInsert i).obj (Y, B i) ⟶ B :=
    (colourInsert i).map move ≫ (colourInsertRestrictIso i B).hom
  have key : ∀ x : A i ⟶ B i, Function.update f i x =
      (colourInsertRestrictIso i A).inv ≫ line x ≫ rest := by
    intro x
    refine (Iso.eq_inv_comp (colourInsertRestrictIso i A)).2 ?_
    refine (colourInsertRestrictIso_naturality i _).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ (colourInsertRestrictIso i B).hom) ?_
    refine Eq.trans (congrArg (colourInsert i).map ?_) ((colourInsert i).map_comp _ _)
    refine Prod.ext (funext fun j => ?_) ?_
    · change Function.update f i x j = 𝟙 _ ≫ f j
      rw [Function.update_of_ne j.2, Category.id_comp]
    · change Function.update f i x i = x ≫ 𝟙 _
      rw [Function.update_self, Category.comp_id]
  have hadd : F.map (line (g + h)) = F.map (line g) + F.map (line h) := (hF i Y).map_add
  simp only [key, Functor.map_comp, hadd, Preadditive.add_comp, Preadditive.comp_add]

/-- Additivity in each entry is additivity of the functors of one variable. -/
theorem AdditiveInEach.lines {F : (Fin r → C) ⥤ E} (hF : AdditiveInEach F) (i : Fin r)
    (Y : {j : Fin r // j ≠ i} → C) : (Prod.sectR Y C ⋙ colourInsert i ⋙ F).Additive where
  map_add {a b} g h := by
    let L := Prod.sectR Y C ⋙ colourInsert i
    let s := colourInsertSelfIso i Y
    let conj (x : a ⟶ b) : L.obj a i ⟶ L.obj b i := s.hom.app a ≫ x ≫ s.inv.app b
    have conj_add : conj (g + h) = conj g + conj h := by
      change s.hom.app a ≫ (g + h) ≫ s.inv.app b =
        s.hom.app a ≫ g ≫ s.inv.app b + s.hom.app a ≫ h ≫ s.inv.app b
      rw [Preadditive.add_comp, Preadditive.comp_add]
    have key : ∀ x : a ⟶ b, L.map x = Function.update (L.map 0) i (conj x) := by
      intro x
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        exact (NatIso.naturality_2 s x).symm
      · rw [Function.update_of_ne hj]
        have h0 := (colourInsertOtherIso i Y j hj).hom.naturality x
        have h1 := (colourInsertOtherIso i Y j hj).hom.naturality (0 : a ⟶ b)
        exact (cancel_mono ((colourInsertOtherIso i Y j hj).hom.app b)).1 (h0.trans h1.symm)
    change F.map (L.map (g + h)) = F.map (L.map g) + F.map (L.map h)
    rw [key, key g, key h, conj_add, hF]

namespace AdditiveInEach

variable {F : (Fin r → C) ⥤ E} (hF : AdditiveInEach F)

/-- A functor additive in each entry, on the maps between two tuples, as a multilinear map. -/
def mapMultilinear (A B : Fin r → C) :
    MultilinearMap ℕ (fun i => A i ⟶ B i) (F.obj A ⟶ F.obj B) where
  toFun f := F.map f
  map_update_add' {_} f i g h := by convert hF f i g h
  map_update_smul' {inst} f i c g := by
    obtain rfl : inst = instDecidableEqFin r := Subsingleton.elim _ _
    exact map_nsmul (AddMonoidHom.mk' (fun g => F.map (Function.update f i g)) (hF f i)) c g

include hF in
/-- A tuple with a zero entry acts by zero. -/
theorem map_eq_zero {A B : Fin r → C} (f : A ⟶ B) (i : Fin r) (hi : f i = 0) : F.map f = 0 :=
  (hF.mapMultilinear A B).map_coord_zero i hi

include hF in
/-- Sums in all entries expand. -/
theorem map_sum {A B : Fin r → C} {α : Fin r → Type} [∀ i, Fintype (α i)]
    (g : ∀ i, α i → (A i ⟶ B i)) :
    F.map (fun i => ∑ a, g i a : A ⟶ B) = ∑ s : ∀ i, α i, F.map (fun i => g i (s i) : A ⟶ B) :=
  (hF.mapMultilinear A B).map_sum g

end AdditiveInEach

section Mat

/-- The summands of a tuple of formal sums. -/
abbrev summands (M : Fin r → Mat_ C) : Type := ∀ i, (M i).ι

/-- A tuple of summands as a tuple of objects. -/
abbrev summand (M : Fin r → Mat_ C) (s : summands M) : Fin r → C := fun i => (M i).X (s i)

/-- The projection to a tuple of summands. -/
def summandProj (M : Fin r → Mat_ C) (s : summands M) :
    M ⟶ (Functor.pi fun _ : Fin r => Mat_.embedding C).obj (summand M s) :=
  fun i => (M i).isoBiproductEmbedding.hom ≫ biproduct.π _ (s i)

/-- The inclusion of a tuple of summands. -/
def summandIncl (M : Fin r → Mat_ C) (s : summands M) :
    (Functor.pi fun _ : Fin r => Mat_.embedding C).obj (summand M s) ⟶ M :=
  fun i => biproduct.ι (fun a => (Mat_.embedding C).obj ((M i).X a)) (s i) ≫
    (M i).isoBiproductEmbedding.inv

/-- Over a functor additive in each entry the tuples of summands decompose a tuple. -/
theorem sum_map_proj_incl {G : (Fin r → Mat_ C) ⥤ E} (hG : AdditiveInEach G)
    (M : Fin r → Mat_ C) :
    ∑ s, G.map (summandProj M s) ≫ G.map (summandIncl M s) = 𝟙 (G.obj M) := by
  simp only [← G.map_comp]
  have h := hG.map_sum (A := M) (B := M) fun i a => (M i).isoBiproductEmbedding.hom ≫
    biproduct.π _ a ≫ biproduct.ι (fun a => (Mat_.embedding C).obj ((M i).X a)) a ≫
      (M i).isoBiproductEmbedding.inv
  have hid : (fun i => ∑ a, (M i).isoBiproductEmbedding.hom ≫
      biproduct.π _ a ≫ biproduct.ι (fun a => (Mat_.embedding C).obj ((M i).X a)) a ≫
        (M i).isoBiproductEmbedding.inv : M ⟶ M) = 𝟙 M := by
    funext i
    rw [← Preadditive.comp_sum, Finset.sum_congr rfl fun a _ => (Category.assoc _ _ _).symm,
      ← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]
    rfl
  rw [hid, G.map_id] at h
  refine Eq.trans (Finset.sum_congr rfl fun s _ => congrArg G.map (funext fun i => ?_)) h.symm
  exact Category.assoc ((M i).isoBiproductEmbedding.hom) _ _

/-- A natural transformation between functors additive in each entry is one between their
restrictions to tuples of objects. -/
theorem AdditiveInEach.whiskerLeft_mat_bijective {G G' : (Fin r → Mat_ C) ⥤ E}
    (hG : AdditiveInEach G) (hG' : AdditiveInEach G') :
    Function.Bijective fun β : G ⟶ G' =>
      Functor.whiskerLeft (Functor.pi fun _ : Fin r => Mat_.embedding C) β := by
  let K := Functor.pi fun _ : Fin r => Mat_.embedding C
  have lift : ∀ {a b : Fin r → C} (w : K.obj a ⟶ K.obj b), ∃ u : a ⟶ b, K.map u = w := fun w =>
    ⟨fun i => (Mat_.embedding C).preimage (w i),
      funext fun i => (Mat_.embedding C).map_preimage (w i)⟩
  refine ⟨fun β β' h => NatTrans.ext <| funext fun M => ?_, fun α => ?_⟩
  · rw [← Category.id_comp (β.app M), ← Category.id_comp (β'.app M), ← sum_map_proj_incl hG M,
      Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Category.assoc, Category.assoc, β.naturality, β'.naturality]
    exact congrArg (fun t => G.map (summandProj M s) ≫ t ≫ G'.map (summandIncl M s))
      (NatTrans.congr_app h (summand M s))
  · let β (M : Fin r → Mat_ C) : G.obj M ⟶ G'.obj M :=
      ∑ s, G.map (summandProj M s) ≫ α.app (summand M s) ≫ G'.map (summandIncl M s)
    have nat : ∀ {M N : Fin r → Mat_ C} (f : M ⟶ N), G.map f ≫ β N = β M ≫ G'.map f := by
      intro M N f
      have hmid : ∀ s t, G.map (summandIncl M s) ≫ G.map f ≫ G.map (summandProj N t) ≫
          α.app (summand N t) = α.app (summand M s) ≫ G'.map (summandIncl M s) ≫ G'.map f ≫
            G'.map (summandProj N t) := by
        intro s t
        obtain ⟨u, hu⟩ := lift (summandIncl M s ≫ f ≫ summandProj N t)
        simp only [← Functor.map_comp, ← Functor.map_comp_assoc, ← hu]
        exact α.naturality u
      calc G.map f ≫ β N = (∑ s, G.map (summandProj M s) ≫ G.map (summandIncl M s)) ≫
            G.map f ≫ β N := by rw [sum_map_proj_incl hG, Category.id_comp]
        _ = ∑ s, ∑ t, G.map (summandProj M s) ≫ (G.map (summandIncl M s) ≫ G.map f ≫
            G.map (summandProj N t) ≫ α.app (summand N t)) ≫ G'.map (summandIncl N t) := by
          simp only [β, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          exact Finset.sum_comm
        _ = ∑ s, G.map (summandProj M s) ≫ α.app (summand M s) ≫ G'.map (summandIncl M s) ≫
            G'.map f ≫ ∑ t, G'.map (summandProj N t) ≫ G'.map (summandIncl N t) := by
          simp only [hmid, Preadditive.comp_sum, Category.assoc]
        _ = β M ≫ G'.map f := by
          rw [sum_map_proj_incl hG', Preadditive.sum_comp]
          simp only [Category.comp_id, Category.assoc]
    refine ⟨{ app := β, naturality := fun _ _ f => nat f }, NatTrans.ext <| funext fun X => ?_⟩
    have hβ : ∀ s, G.map (summandProj (K.obj X) s) ≫ α.app (summand (K.obj X) s) =
        α.app X ≫ G'.map (summandProj (K.obj X) s) := fun s => by
      obtain ⟨u, hu⟩ := lift (summandProj (K.obj X) s)
      rw [← hu]
      exact α.naturality u
    change β (K.obj X) = α.app X
    simp only [β, ← Category.assoc, hβ]
    simp only [Category.assoc, ← Preadditive.comp_sum, sum_map_proj_incl hG']
    exact Category.comp_id _

/-- The extension to formal sums. -/
theorem AdditiveInEach.exists_matExtension {F : (Fin r → C) ⥤ E} (hF : AdditiveInEach F)
    [HasFiniteBiproducts E] :
    ∃ G : (Fin r → Mat_ C) ⥤ E, AdditiveInEach G ∧
      Nonempty ((Functor.pi fun _ : Fin r => Mat_.embedding C) ⋙ G ≅ F) := by
  classical
  let entries {M N : Fin r → Mat_ C} (f : M ⟶ N) (s : summands M) (t : summands N) :
      F.obj (summand M s) ⟶ F.obj (summand N t) := F.map fun i => f i (s i) (t i)
  let G : (Fin r → Mat_ C) ⥤ E :=
    { obj := fun M => ⨁ fun s : summands M => F.obj (summand M s)
      map := fun f => biproduct.matrix (entries f)
      map_id := fun M => biproduct.hom_ext' _ _ fun s => biproduct.hom_ext _ _ fun t => by
        simp only [biproduct.matrix_π, biproduct.ι_desc, Category.comp_id, biproduct.ι_π,
          Category.assoc]
        split_ifs with h
        · subst h
          refine (congrArg F.map ?_).trans ((F.map_id _).trans (eqToHom_refl _ _).symm)
          funext i
          exact Mat_.id_apply_self _ _
        · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
          exact hF.map_eq_zero _ i (Mat_.id_apply_of_ne _ _ _ hi)
      map_comp := fun {L M N} f g => biproduct.hom_ext' _ _ fun s =>
        biproduct.hom_ext _ _ fun t => by
        simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_desc,
          biproduct.ι_matrix_assoc, biproduct.lift_desc]
        refine (congrArg F.map (funext fun i => Mat_.comp_apply _ _ _ _)).trans ?_
        refine (hF.map_sum (A := summand L s) (B := summand N t)
          fun i a => f i (s i) a ≫ g i a (t i)).trans ?_
        exact Finset.sum_congr rfl fun u _ => F.map_comp
          (fun i => f i (s i) (u i)) (fun i => g i (u i) (t i)) }
  let unique (M : Fin r → Mat_ C) (s₀ : summands M) (h₀ : ∀ s, s = s₀) :
      G.obj M ≅ F.obj (summand M s₀) :=
    { hom := biproduct.π _ s₀
      inv := biproduct.ι (fun s => F.obj (summand M s)) s₀
      hom_inv_id := biproduct.hom_ext' _ _ fun s => by
        obtain rfl := h₀ s
        erw [Category.comp_id, biproduct.ι_π_self_assoc]
      inv_hom_id := biproduct.ι_π_self _ _ }
  have unique_nat : ∀ {M N : Fin r → Mat_ C} (f : M ⟶ N) (s₀ : summands M) (hs : ∀ s, s = s₀)
      (t₀ : summands N) (ht : ∀ t, t = t₀),
      G.map f ≫ (unique N t₀ ht).hom = (unique M s₀ hs).hom ≫ entries f s₀ t₀ := by
    intro M N f s₀ hs t₀ ht
    refine biproduct.hom_ext' _ _ fun s => ?_
    obtain rfl := hs s
    change biproduct.ι _ _ ≫ biproduct.matrix _ ≫ biproduct.π _ _ = _
    rw [biproduct.matrix_π, biproduct.ι_desc]
    exact (biproduct.ι_π_self_assoc (fun s => F.obj (summand M s)) s (entries f s t₀)).symm
  refine ⟨G, fun M N f i g h => biproduct.hom_ext' _ _ fun s => biproduct.hom_ext _ _ fun t => ?_,
    ⟨NatIso.ofComponents (fun X => unique _ (fun _ => PUnit.unit) fun _ => rfl)
      fun {X Y} f => unique_nat ((Functor.pi fun _ : Fin r => Mat_.embedding C).map f) _
        (fun _ => rfl) _ fun _ => rfl⟩⟩
  · have key : ∀ x : M i ⟶ N i, (fun j => Function.update f i x j (s j) (t j) :
        summand M s ⟶ summand N t) =
        Function.update (fun j => f j (s j) (t j)) i (x (s i) (t i)) := by
      intro x
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    simp only [G, entries, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      biproduct.matrix_π, biproduct.ι_desc]
    erw [key, key, key]
    exact hF _ i _ _

end Mat

section Karoubi

/-- The tuples of direct summands as direct summands of tuples. -/
def karoubiTuple : (Fin r → Karoubi C) ⥤ Karoubi (Fin r → C) where
  obj P := ⟨fun i => (P i).X, fun i => (P i).p, funext fun i => (P i).idem⟩
  map f := ⟨fun i => (f i).f, funext fun i => (f i).comm⟩

/-- A tuple of direct summands as a retract of a tuple of objects. -/
def retractIncl (P : Fin r → Karoubi C) :
    P ⟶ (Functor.pi fun _ : Fin r => toKaroubi C).obj fun i => (P i).X :=
  fun i => Karoubi.decompId_i (P i)

/-- The retraction onto a tuple of direct summands. -/
def retractProj (P : Fin r → Karoubi C) :
    ((Functor.pi fun _ : Fin r => toKaroubi C).obj fun i => (P i).X) ⟶ P :=
  fun i => Karoubi.decompId_p (P i)

omit [Preadditive C] in
/-- A tuple is a retract of its objects. -/
theorem retractIncl_proj (P : Fin r → Karoubi C) : retractIncl P ≫ retractProj P = 𝟙 P :=
  funext fun i => (Karoubi.decompId (P i)).symm

/-- The underlying morphisms of a tuple of morphisms of summands. -/
def underlying {P Q : Fin r → Karoubi C} (f : P ⟶ Q) :
    (fun i => (P i).X) ⟶ fun i => (Q i).X :=
  fun i => (f i).f

omit [Preadditive C] in
/-- A morphism of tuples commutes with the inclusions. -/
theorem retractIncl_naturality {P Q : Fin r → Karoubi C} (f : P ⟶ Q) :
    f ≫ retractIncl Q =
      retractIncl P ≫ (Functor.pi fun _ : Fin r => toKaroubi C).map (underlying f) :=
  funext fun i => Karoubi.Hom.ext ((Karoubi.comp_p (f i)).trans (Karoubi.p_comp (f i)).symm)

omit [Preadditive C] in
/-- A morphism of tuples commutes with the retractions. -/
theorem retractProj_naturality {P Q : Fin r → Karoubi C} (f : P ⟶ Q) :
    retractProj P ≫ f =
      (Functor.pi fun _ : Fin r => toKaroubi C).map (underlying f) ≫ retractProj Q :=
  funext fun i => Karoubi.Hom.ext ((Karoubi.p_comp (f i)).trans (Karoubi.comp_p (f i)).symm)

/-- The extension to direct summands. -/
theorem AdditiveInEach.exists_karoubiExtension {F : (Fin r → C) ⥤ E} (hF : AdditiveInEach F)
    [IsIdempotentComplete E] :
    ∃ G : (Fin r → Karoubi C) ⥤ E, AdditiveInEach G ∧
      Nonempty ((Functor.pi fun _ : Fin r => toKaroubi C) ⋙ G ≅ F) := by
  let F' := (functorExtension₂ (Fin r → C) E).obj F ⋙ (toKaroubiEquivalence E).inverse
  let G := karoubiTuple ⋙ F'
  let K := Functor.pi fun _ : Fin r => toKaroubi C
  let e : K ⋙ G ≅ F :=
    Functor.isoWhiskerRight (show K ⋙ karoubiTuple ≅ toKaroubi (Fin r → C) from Iso.refl _) F' ≪≫
      Functor.isoWhiskerRight
        ((functorExtension₂CompWhiskeringLeftToKaroubiIso (Fin r → C) E).app F)
        (toKaroubiEquivalence E).inverse ≪≫
      Functor.isoWhiskerLeft F (toKaroubiEquivalence E).unitIso.symm
  refine ⟨G, fun P Q f i g h => ?_, ⟨e⟩⟩
  have hG : ∀ x : P ⟶ Q, G.map x = G.map (retractIncl P) ≫
      (e.hom.app _ ≫ F.map (underlying x) ≫ e.inv.app _) ≫ G.map (retractProj Q) := by
    intro x
    rw [show e.hom.app _ ≫ F.map (underlying x) ≫ e.inv.app _ = G.map (K.map (underlying x)) from
      NatIso.naturality_2 e (underlying x), ← G.map_comp, ← G.map_comp, ← Category.assoc,
      ← retractIncl_naturality, Category.assoc, retractIncl_proj, Category.comp_id]
  have key : ∀ x : P i ⟶ Q i, underlying (Function.update f i x) =
      Function.update (underlying f) i x.f := by
    intro x
    funext j
    rcases eq_or_ne j i with rfl | hj
    · change (Function.update f j x j).f = _
      rw [Function.update_self, Function.update_self]
    · change (Function.update f i x j).f = _
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
      rfl
  rw [hG, hG (Function.update f i g), hG (Function.update f i h), key, key, key]
  have hadd : (g + h).f = g.f + h.f := rfl
  rw [hadd, hF, Preadditive.add_comp, Preadditive.comp_add, Preadditive.add_comp,
    Preadditive.comp_add]

omit [Preadditive C] [Preadditive E] in
/-- A natural transformation on tuples of direct summands is one on tuples of objects. -/
theorem whiskerLeft_karoubi_bijective (G G' : (Fin r → Karoubi C) ⥤ E) :
    Function.Bijective fun β : G ⟶ G' =>
      Functor.whiskerLeft (Functor.pi fun _ : Fin r => toKaroubi C) β := by
  refine ⟨fun β β' h => NatTrans.ext <| funext fun P => ?_, fun α => ?_⟩
  · rw [← Category.id_comp (β.app P), ← Category.id_comp (β'.app P), ← G.map_id,
      ← retractIncl_proj, G.map_comp, Category.assoc, Category.assoc, β.naturality,
      β'.naturality]
    exact congrArg (fun t => G.map (retractIncl P) ≫ t ≫ G'.map (retractProj P))
      (NatTrans.congr_app h fun i => (P i).X)
  · let K := Functor.pi fun _ : Fin r => toKaroubi C
    refine ⟨{
      app := fun P => G.map (retractIncl P) ≫ α.app _ ≫ G'.map (retractProj P)
      naturality := fun P Q f => ?_ }, NatTrans.ext <| funext fun X => ?_⟩
    · have := α.naturality (underlying f)
      rw [← Category.assoc, ← G.map_comp, retractIncl_naturality, G.map_comp, Category.assoc,
        Category.assoc, Category.assoc, ← G'.map_comp, retractProj_naturality, G'.map_comp]
      exact congrArg (G.map (retractIncl P) ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G'.map (retractProj Q)) this).trans (Category.assoc _ _ _)))
    · have hi : retractIncl (K.obj X) = 𝟙 (K.obj X) := funext fun i => Karoubi.Hom.ext rfl
      have hp : retractProj (K.obj X) = 𝟙 (K.obj X) := funext fun i => Karoubi.Hom.ext rfl
      change G.map (retractIncl (K.obj X)) ≫ α.app X ≫ G'.map (retractProj (K.obj X)) = α.app X
      rw [hi, hp]
      exact (congrArg₂ (fun s t => s ≫ α.app X ≫ t) (G.map_id _) (G'.map_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _))

end Karoubi

end FoamCat
