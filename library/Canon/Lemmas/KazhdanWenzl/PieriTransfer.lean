import Canon.Lemmas.Grothendieck.ClassIso
import Canon.Lemmas.KazhdanWenzl.PieriSystem
import Canon.Lemmas.TensorCat.FusionMultiplicity

/-!
# Transfer of a Pieri system along an isomorphism of based Grothendieck rings

Let `C` and `D` be semisimple multitensor categories over an algebraically closed field, and
`i` an isomorphism from the Grothendieck ring of `D` onto that of `C` that maps the set of
classes of simple objects onto the set of classes of simple objects. A Pieri system of `D`
(`KazhdanWenzl.PieriSystem`) then gives a Pieri system of `C` with the same labels and the same
relation between consecutive levels: the objects of `C` are the simple objects whose classes are
the images of the classes of the objects of `D`, and the decompositions of their products with
the generating object hold because an object of `C` is determined by its class.

* `KazhdanWenzl.PieriSystem.simple_T`: the objects of a Pieri system are simple.
* `KazhdanWenzl.PieriSystem.mk_tensor_right`, `KazhdanWenzl.PieriSystem.mk_tensor_left`: the
  classes of the products of an object of the system with the generating object.
* `KazhdanWenzl.PieriSystem.exists_of_ringEquiv`: the transfer.
-/

namespace KazhdanWenzl

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.GrothendieckRing

universe w v₁ u₁ v₂ u₂

section Sums

/-- The sum over a subtype of a function that vanishes outside of it is the sum over the whole
type. -/
theorem sum_subtype_of_forall_eq_zero {ι M : Type*} [Fintype ι] [AddCommMonoid M] (p : ι → Prop)
    [DecidablePred p] (f : ι → M) (h : ∀ j, ¬ p j → f j = 0) :
    ∑ j : {j // p j}, f j = ∑ j, f j := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f]
  exact Finset.sum_filter_of_ne fun j _ hj => by_contra fun hp => hj (h j hp)

end Sums

section Classes

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [HasFiniteBiproducts C]

/-- The class of an object that is the direct sum of a finite family, given by inclusions and
projections, is the sum of the classes of the members of the family. -/
theorem mk_eq_sum_of_incl_proj {J : Type} [Fintype J] {F : J → C} {A : C}
    (incl : ∀ j, F j ⟶ A) (proj : ∀ j, A ⟶ F j) (h₁ : ∀ j, incl j ≫ proj j = 𝟙 (F j))
    (h₂ : ∀ j j', j ≠ j' → incl j ≫ proj j' = 0) (h₃ : ∑ j, proj j ≫ incl j = 𝟙 A) :
    (mk A : GrothendieckRing C) = ∑ j, mk (F j) := by
  classical
  let b : Bicone F :=
    { pt := A
      π := proj
      ι := incl
      ι_π := fun j j' => by
        by_cases h : j = j'
        · subst h
          simp [h₁]
        · simp [h, h₂ j j' h] }
  have hb : b.IsBilimit := isBilimitOfTotal b h₃
  rw [mk_eq_of_iso (biproduct.uniqueUpToIso F hb), mk_biproduct, finsum_eq_sum_of_fintype]

end Classes

section Transfer

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultitensor k C] [IsSemisimple C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultitensor k D] [IsSemisimple D]
  {X' : D} {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}

omit [MonoidalCategory C] [IsMultitensor k C] in
/-- In a semisimple multitensor category over an algebraically closed field, an object whose
class is the sum of the classes of the members `T j`, `p j`, of a finite family is their direct
sum: there are inclusions and projections, zero for the members outside `p`. -/
theorem exists_incl_proj_of_mk_eq (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsMultitensor k C] [IsSemisimple C] {ι : Type} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (T : ι → C) (A : C)
    (h : (mk A : GrothendieckRing C) = ∑ j : {j // p j}, mk (T j)) :
    ∃ (incl : ∀ j, T j ⟶ A) (proj : ∀ j, A ⟶ T j),
      (∀ j, p j → incl j ≫ proj j = 𝟙 (T j)) ∧ (∀ j, ¬ p j → incl j = 0) ∧
        (∀ j, ¬ p j → proj j = 0) ∧ ∑ j, proj j ≫ incl j = 𝟙 A := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  let F : {j // p j} → C := fun j => T j
  have hF : (mk A : GrothendieckRing C) = mk (⨁ F) := by
    rw [h, mk_biproduct, finsum_eq_sum_of_fintype]
  obtain ⟨φ⟩ := nonempty_iso_of_mk_eq k hF
  let incl : ∀ j, T j ⟶ A := fun j =>
    if hj : p j then (biproduct.ι F ⟨j, hj⟩ : T j ⟶ ⨁ F) ≫ φ.inv else 0
  let proj : ∀ j, A ⟶ T j := fun j =>
    if hj : p j then φ.hom ≫ (biproduct.π F ⟨j, hj⟩ : ⨁ F ⟶ T j) else 0
  refine ⟨incl, proj, fun j hj => ?_, fun j hj => dif_neg hj, fun j hj => dif_neg hj, ?_⟩
  · simp only [incl, proj, dif_pos hj, Category.assoc, Iso.inv_hom_id_assoc]
    exact biproduct.ι_π_self F ⟨j, hj⟩
  · rw [← sum_subtype_of_forall_eq_zero p (fun j => proj j ≫ incl j) fun j hj => by
      simp only [proj, dif_neg hj, zero_comp]]
    have h1 : ∀ j : {j // p j}, proj j ≫ incl j =
        φ.hom ≫ (biproduct.π F j ≫ biproduct.ι F j) ≫ φ.inv := fun j => by
      simp only [incl, proj, dif_pos j.2, Category.assoc]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      biproduct.total, Category.id_comp, Iso.hom_inv_id]

omit [IsMultitensor k D] [MonoidalCategory D] in
/-- The objects of a Pieri system of a locally finite semisimple category over an algebraically
closed field are simple. -/
theorem PieriSystem.simple_T [MonoidalCategory D] [IsLocallyFinite k D]
    (P : PieriSystem k X' I edge) (m : ℕ) (j : I m) : Simple (P.T m j) := by
  refine TensorCat.simple_of_finrank_end_eq_one k (P.T m j) ?_
  rw [finrank_eq_one_iff_of_nonzero' (𝟙 (P.T m j)) (P.ne_zero m j)]
  intro f
  obtain ⟨c, hc⟩ := P.scalar m j f
  exact ⟨c, hc.symm⟩

open Classical in
omit [IsAlgClosed k] [IsSemisimple D] in
/-- The class of the product of an object of a Pieri system with the generating object on the
right is the sum of the classes of the objects of the next level along the edges. -/
theorem PieriSystem.mk_tensor_right (P : PieriSystem k X' I edge) {m : ℕ} (a : I m) :
    (GrothendieckRing.mk (P.T m a ⊗ X') : GrothendieckRing D) =
      ∑ j : {j // edge m a j}, GrothendieckRing.mk (P.T (m + 1) j) := by
  have := IsLocallyFinite.hasFiniteBiproducts k D
  refine mk_eq_sum_of_incl_proj (F := fun j : {j // edge m a j} => P.T (m + 1) j)
    (fun j => P.inclR a j) (fun j => P.projR a j) (fun j => P.inclR_projR a j j.2)
    (fun j j' hjj' => ?_) ?_
  · exact (P.orth (m + 1)).eq_zero (fun h => hjj' (Subtype.ext h)) _
  · rw [sum_subtype_of_forall_eq_zero (edge m a) (fun j => P.projR a j ≫ P.inclR a j)
      fun j hj => by rw [P.projR_eq_zero a j hj, zero_comp]]
    exact P.sum_projR_inclR a

open Classical in
omit [IsAlgClosed k] [IsSemisimple D] in
/-- The class of the product of an object of a Pieri system with the generating object on the
left is the sum of the classes of the objects of the next level along the edges. -/
theorem PieriSystem.mk_tensor_left (P : PieriSystem k X' I edge) {m : ℕ} (a : I m) :
    (GrothendieckRing.mk (X' ⊗ P.T m a) : GrothendieckRing D) =
      ∑ j : {j // edge m a j}, GrothendieckRing.mk (P.T (m + 1) j) := by
  have := IsLocallyFinite.hasFiniteBiproducts k D
  refine mk_eq_sum_of_incl_proj (F := fun j : {j // edge m a j} => P.T (m + 1) j)
    (fun j => P.inclL a j) (fun j => P.projL a j) (fun j => P.inclL_projL a j j.2)
    (fun j j' hjj' => ?_) ?_
  · exact (P.orth (m + 1)).eq_zero (fun h => hjj' (Subtype.ext h)) _
  · rw [sum_subtype_of_forall_eq_zero (edge m a) (fun j => P.projL a j ≫ P.inclL a j)
      fun j hj => by rw [P.projL_eq_zero a j hj, zero_comp]]
    exact P.sum_projL_inclL a

/-- **Transfer of a Pieri system along an isomorphism of based rings.** Let `C` and `D` be
semisimple multitensor categories over an algebraically closed field `k`, and let `i` be an
isomorphism from the Grothendieck ring of `D` onto the Grothendieck ring of `C` that maps the
set of classes of simple objects onto the set of classes of simple objects. Let `P` be a Pieri
system for an object `X'` of `D` whose objects contain an isomorphic copy of every simple
object of `D`. Then there are an object `X` of `C` whose class is the image of the class of
`X'` and a Pieri system `Q` for `X`, with the same labels and the same edges, such that

* the class of `Q.T m j` is the image under `i` of the class of `P.T m j`;
* every simple object of `C` is isomorphic to an object of `Q`;
* two objects of `Q` are isomorphic exactly when the objects of `P` with the same labels are. -/
theorem PieriSystem.exists_of_ringEquiv (P : PieriSystem k X' I edge)
    (hP : ∀ Z : D, Simple Z → ∃ m j, Nonempty (Z ≅ P.T m j))
    (i : GrothendieckRing D ≃+* GrothendieckRing C)
    (hi : i '' simpleClasses D = simpleClasses C) :
    ∃ (X : C) (Q : PieriSystem k X I edge),
      (GrothendieckRing.mk X : GrothendieckRing C) = i (GrothendieckRing.mk X') ∧
      (∀ m j, (GrothendieckRing.mk (Q.T m j) : GrothendieckRing C) =
        i (GrothendieckRing.mk (P.T m j))) ∧
      (∀ Z : C, Simple Z → ∃ m j, Nonempty (Z ≅ Q.T m j)) ∧
      ∀ m j m' j', Nonempty (P.T m j ≅ P.T m' j') ↔ Nonempty (Q.T m j ≅ Q.T m' j') := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have hiso : ∀ {A B : C},
      (GrothendieckRing.mk A : GrothendieckRing C) = GrothendieckRing.mk B → Nonempty (A ≅ B) :=
    fun h => nonempty_iso_of_mk_eq k h
  -- the objects of the new system
  have hT : ∀ m (j : I m), ∃ Z : C, Simple Z ∧
      (GrothendieckRing.mk Z : GrothendieckRing C) = i (GrothendieckRing.mk (P.T m j)) := fun m j => by
    have hmem : i (GrothendieckRing.mk (P.T m j)) ∈ simpleClasses C :=
      hi ▸ Set.mem_image_of_mem i ⟨P.T m j, P.simple_T m j, rfl⟩
    obtain ⟨Z, hZ, h⟩ := hmem
    exact ⟨Z, hZ, h.symm⟩
  choose T hTs hTmk using hT
  obtain ⟨X, hX⟩ := exists_mk_eq_of_image_simpleClasses k
    (i : GrothendieckRing D →+* GrothendieckRing C) hi.subset X'
  replace hX : (GrothendieckRing.mk X : GrothendieckRing C) = i (GrothendieckRing.mk X') := hX
  -- the decompositions of the products with `X`
  have hR : ∀ m (a : I m), ∃ (incl : ∀ j, T (m + 1) j ⟶ T m a ⊗ X)
      (proj : ∀ j, T m a ⊗ X ⟶ T (m + 1) j),
      (∀ j, edge m a j → incl j ≫ proj j = 𝟙 (T (m + 1) j)) ∧
        (∀ j, ¬ edge m a j → incl j = 0) ∧ (∀ j, ¬ edge m a j → proj j = 0) ∧
          ∑ j, proj j ≫ incl j = 𝟙 (T m a ⊗ X) := fun m a => by
    refine exists_incl_proj_of_mk_eq k (edge m a) (T (m + 1)) (T m a ⊗ X) ?_
    rw [mk_tensor, hTmk, hX, ← map_mul, ← mk_tensor, P.mk_tensor_right a, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hTmk (m + 1) j).symm
  have hL : ∀ m (a : I m), ∃ (incl : ∀ j, T (m + 1) j ⟶ X ⊗ T m a)
      (proj : ∀ j, X ⊗ T m a ⟶ T (m + 1) j),
      (∀ j, edge m a j → incl j ≫ proj j = 𝟙 (T (m + 1) j)) ∧
        (∀ j, ¬ edge m a j → incl j = 0) ∧ (∀ j, ¬ edge m a j → proj j = 0) ∧
          ∑ j, proj j ≫ incl j = 𝟙 (X ⊗ T m a) := fun m a => by
    refine exists_incl_proj_of_mk_eq k (edge m a) (T (m + 1)) (X ⊗ T m a) ?_
    rw [mk_tensor, hTmk, hX, ← map_mul, ← mk_tensor, P.mk_tensor_left a, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hTmk (m + 1) j).symm
  choose inclR projR hR1 hR2 hR3 hR4 using hR
  choose inclL projL hL1 hL2 hL3 hL4 using hL
  have hunit : Nonempty (T 0 P.root ≅ 𝟙_ C) :=
    hiso (by rw [hTmk, mk_eq_of_iso P.unitIso, mk_unit, map_one, mk_unit])
  refine ⟨X,
    { T := T
      orth := fun m j j' hjj' => ⟨fun f g => ?_⟩
      scalar := fun m j f =>
        haveI := hTs m j
        FSymbol.exists_eq_smul_id_of_simple (k := k) (T m j) f
      ne_zero := fun m j =>
        haveI := hTs m j
        id_nonzero (T m j)
      root := P.root
      root_unique := P.root_unique
      unitIso := hunit.some
      inclR := fun {m} a j => inclR m a j
      projR := fun {m} a j => projR m a j
      inclR_projR := fun {m} a j h => hR1 m a j h
      inclR_eq_zero := fun {m} a j h => hR2 m a j h
      projR_eq_zero := fun {m} a j h => hR3 m a j h
      sum_projR_inclR := fun {m} a => hR4 m a
      inclL := fun {m} a j => inclL m a j
      projL := fun {m} a j => projL m a j
      inclL_projL := fun {m} a j h => hL1 m a j h
      inclL_eq_zero := fun {m} a j h => hL2 m a j h
      projL_eq_zero := fun {m} a j h => hL3 m a j h
      sum_projL_inclL := fun {m} a => hL4 m a }, hX, hTmk, fun Z hZ => ?_, ?_⟩
  · -- no nonzero morphisms between different objects of one level
    have key : ∀ h : T m j ⟶ T m j', h = 0 := by
      intro h
      by_contra hne
      have := hTs m j
      have := hTs m j'
      have := isIso_of_hom_simple hne
      have h1 : (GrothendieckRing.mk (P.T m j) : GrothendieckRing D) =
          GrothendieckRing.mk (P.T m j') :=
        i.injective (by rw [← hTmk, ← hTmk, mk_eq_of_iso (asIso h)])
      obtain ⟨e⟩ := nonempty_iso_of_mk_eq k h1
      apply P.ne_zero m j
      rw [← e.hom_inv_id, (P.orth m).eq_zero hjj' e.hom, zero_comp]
    rw [key f, key g]
  · -- every simple object occurs
    have hmem : (GrothendieckRing.mk Z : GrothendieckRing C) ∈ simpleClasses C := ⟨Z, hZ, rfl⟩
    rw [← hi] at hmem
    obtain ⟨y, ⟨Y, hY, rfl⟩, hy⟩ := hmem
    obtain ⟨m, j, ⟨e⟩⟩ := hP Y hY
    exact ⟨m, j, hiso (by rw [hTmk, ← mk_eq_of_iso e, hy])⟩
  · refine fun m j m' j' => ⟨fun ⟨e⟩ => hiso (by rw [hTmk, hTmk, mk_eq_of_iso e]), fun ⟨e⟩ => ?_⟩
    exact nonempty_iso_of_mk_eq k (i.injective (by rw [← hTmk, ← hTmk, mk_eq_of_iso e]))

end Transfer

end KazhdanWenzl
