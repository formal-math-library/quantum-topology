/-
Closed signed families of 4-simplices are the closed oriented pseudomanifolds of dimension four.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Relabel
import Canon.Lemmas.Links2.Proofs.CraneYetter.FacetClosed
import Canon.Published2.SimplicialComplex.Generated

/-!
# Closed signed families of 4-simplices

When the vertices have an order, the proofs give an orientation of a 4-simplex by a sign, that of
its increasing listing.  A family of signed 4-simplices is closed when each tetrahedron lies in two
of them, which induce opposite signs on it.  The closed families are the official closed oriented
pseudomanifolds of dimension four.

## Main definitions and results

* `Published2.Links.SignedFacets.toClosedOriented`: the pseudomanifold of a closed family.
* `Published2.Links.SignedFacets.isClosedSigned_iff`: closed families and pseudomanifolds.
-/

open Finset Canon.Pachner DouglasReutter.Locality Geometry.SimplicialComplex
open Published2.Links.FacetMove Published2.Pseudomanifold
open Published2.SimplicialComplex (generatedBy)

noncomputable section

namespace Published2.Links.SignedFacets

variable {V : Type*} [LinearOrder V] {F : Finset (Finset V)} {σ : Finset V → ℤˣ}

/-- The sign of a listing of a signed 4-simplex. -/
def listSign (σ : Finset V → ℤˣ) (t : Fin 5 → V) : ℤˣ :=
  tupleSign t * σ (univ.image t)

/-- Reordering a listing multiplies its sign by the sign of the permutation. -/
theorem listSign_comp {t : Fin 5 → V} (ht : Function.Injective t) (e : Equiv.Perm (Fin 5)) :
    listSign σ (t ∘ e) = Equiv.Perm.sign e * listSign σ t := by
  rw [listSign, tupleSign_comp ht, image_comp_perm, mul_assoc, listSign]

/-- The sign of a listing that begins with the vertex `a`, from the sign that the 4-simplex induces
on the tetrahedron opposite `a`. -/
theorem listSign_cons {a : V} {q : Fin 4 → V} (hq : Function.Injective q) (ha : a ∉ univ.image q) :
    listSign σ (Fin.cons a q) = faceSign σ (insert a (univ.image q)) a * tupleSign q := by
  rw [listSign, tupleSign_cons hq ha, image_cons, faceSign]
  ac_rfl

open Classical in
/-- The sign of a listing of a simplex of the realisation. -/
def signOf (F : Finset (Finset V)) (σ : Finset V → ℤˣ) (v : Fin 5 → V →₀ ℝ) : ℤ :=
  if h : ∃ t : Fin 5 → V, (Function.Injective t ∧ univ.image t ∈ F) ∧
    (fun k => Finsupp.single (t k) (1 : ℝ)) = v then listSign σ h.choose else 0

theorem signOf_single {t : Fin 5 → V} (ht : Function.Injective t) (h : univ.image t ∈ F) :
    signOf F σ (fun k => Finsupp.single (t k) (1 : ℝ)) = listSign σ t := by
  have h' : ∃ u : Fin 5 → V, (Function.Injective u ∧ univ.image u ∈ F) ∧
      (fun k => Finsupp.single (u k) (1 : ℝ)) = fun k => Finsupp.single (t k) (1 : ℝ) :=
    ⟨t, ⟨ht, h⟩, rfl⟩
  rw [signOf, dif_pos h', single_one_injective.comp_left h'.choose_spec.2]

omit [LinearOrder V] in
/-- The faces with five vertices of the complex that a family of 4-simplices generates are the
members of the family. -/
theorem facets_generatedBy (hF : ∀ f ∈ F, f.card = 5) :
    PureComplex.facets (generatedBy (F : Set (Finset V))) 4 = F := by
  ext s
  constructor
  · rintro ⟨⟨-, t, ht, hst⟩, hs⟩
    rwa [eq_of_subset_of_card_le hst (by rw [hF t ht, hs])]
  · exact fun hs => ⟨⟨card_pos.1 (by rw [hF s hs]; omega), s, hs, subset_rfl⟩, hF s hs⟩

/-- A listing with five different entries lists a face exactly when it lists a facet. -/
theorem image_mem_faces_iff {K : PreAbstractSimplicialComplex V}
    (hK : PureComplex.facets K 4 = (F : Set (Finset V))) {t : Fin 5 → V}
    (ht : Function.Injective t) : univ.image t ∈ K.faces ↔ univ.image t ∈ F := by
  rw [← mem_coe, ← hK]
  exact ⟨fun h => ⟨h, by rw [card_image_of_injective _ ht]; simp⟩, fun h => h.1⟩

/-- The orientation that coherent signs give. -/
def orientation (hF : ∀ f ∈ F, f.card = 5) (hσ : IsCoherent F σ) :
    (generatedBy (F : Set (Finset V))).realization.Orientation 4 where
  toFun := signOf F σ
  toFun_eq_zero v hv := dif_neg fun ⟨t, ⟨ht, h⟩, htv⟩ => hv <| htv ▸ isOrderedFace_single_iff.2
    ⟨ht, (image_mem_faces_iff (facets_generatedBy hF) ht).2 h⟩
  toFun_eq_one_or v hv := by
    obtain ⟨t, rfl⟩ := exists_single_eq hv
    obtain ⟨ht, h⟩ := isOrderedFace_single_iff.1 hv
    rw [signOf_single ht ((image_mem_faces_iff (facets_generatedBy hF) ht).1 h)]
    rcases Int.units_eq_one_or (listSign σ t) with h | h <;> simp [h]
  toFun_comp_perm v π := by
    by_cases hv : (generatedBy (F : Set (Finset V))).realization.IsOrderedFace v
    · obtain ⟨t, rfl⟩ := exists_single_eq hv
      obtain ⟨ht, h⟩ := isOrderedFace_single_iff.1 hv
      have hF' := (image_mem_faces_iff (facets_generatedBy hF) ht).1 h
      refine (signOf_single (ht.comp π.injective) (by rwa [image_comp_perm])).trans ?_
      rw [signOf_single ht hF', listSign_comp ht, Units.val_mul]
    · have h0 : ∀ v : Fin 5 → V →₀ ℝ,
          ¬ (generatedBy (F : Set (Finset V))).realization.IsOrderedFace v → signOf F σ v = 0 :=
        fun v hv => dif_neg fun ⟨t, ⟨ht, h⟩, htv⟩ => hv <| htv ▸ isOrderedFace_single_iff.2
          ⟨ht, (image_mem_faces_iff (facets_generatedBy hF) ht).2 h⟩
      rw [h0 v hv, h0 _ fun h => hv ?_, mul_zero]
      exact ⟨(Equiv.injective_comp π v).1 h.1, by
        rw [← image_univ_equiv π, image_image]; exact h.2⟩
  opposite a b g hab _ ha hb := by
    obtain ⟨t, ht⟩ := exists_single_eq ha
    obtain ⟨u, hu⟩ := exists_single_eq hb
    let q : Fin 4 → V := fun k => t k.succ
    have hA : (fun k => Finsupp.single ((Fin.cons (t 0) q : Fin 5 → V) k) (1 : ℝ)) =
        Fin.cons a g := by
      rw [← ht]
      exact funext (Fin.cases rfl fun _ => rfl)
    have hB : (fun k => Finsupp.single ((Fin.cons (u 0) q : Fin 5 → V) k) (1 : ℝ)) =
        Fin.cons b g :=
      funext (Fin.cases (congrFun hu 0) fun k => congrFun ht k.succ)
    rw [← hA] at ha ⊢
    rw [← hB] at hb ⊢
    have hne : t 0 ≠ u 0 := fun h => hab (by
      rw [← Fin.cons_zero (α := fun _ => V →₀ ℝ) a g, ← hA, h]
      exact congrFun hB 0)
    obtain ⟨hx, hx'⟩ := isOrderedFace_single_iff.1 ha
    obtain ⟨hy, hy'⟩ := isOrderedFace_single_iff.1 hb
    rw [image_mem_faces_iff (facets_generatedBy hF) hx] at hx'
    rw [image_mem_faces_iff (facets_generatedBy hF) hy] at hy'
    obtain ⟨hxq, hq⟩ := Fin.cons_injective_iff.1 hx
    have hxq' : t 0 ∉ univ.image q := by simpa using hxq
    have hyq' : u 0 ∉ univ.image q := by simpa using (Fin.cons_injective_iff.1 hy).1
    rw [signOf_single hx hx', signOf_single hy hy', listSign_cons hq hxq', listSign_cons hq hyq',
      hσ _ _ _ hxq' hyq' hne (image_cons _ q ▸ hx') (image_cons _ q ▸ hy'), neg_mul, Units.val_neg]

/-- The closed oriented pseudomanifold of a closed family of signed 4-simplices. -/
def toClosedOriented (h : IsClosedSigned F σ) : ClosedOriented V 4 where
  complex := generatedBy F
  finite := (F.biUnion powerset).finite_toSet.subset fun s ⟨_, t, ht, hst⟩ =>
    mem_coe.2 (mem_biUnion.2 ⟨t, ht, mem_powerset.2 hst⟩)
  isPseudomanifold :=
    { isPure s hs := by
        obtain ⟨-, t, ht, hst⟩ := hs
        exact ⟨t, (facets_generatedBy h.card_eq).ge ht, hst⟩
      ncard_facets r hr := by
        obtain ⟨⟨t, ht, hrt⟩, hcard⟩ := hr
        rw [facets_generatedBy h.card_eq, ← h.tetrahedron r hcard t
          ((facets_generatedBy h.card_eq).le ht) hrt, ← Set.ncard_coe_finset,
          coe_filter]
        rfl }
  orientation := orientation h.card_eq h.coherent

/-- The facets of the pseudomanifold `X` are the 4-simplices of the family `F`, and the increasing
listing of each of them has the sign that `σ` gives it. -/
def IsGivenBy (X : ClosedOriented V 4) (F : Finset (Finset V)) (σ : Finset V → ℤˣ) : Prop :=
  PureComplex.facets X.complex 4 = F ∧ ∀ t : Fin 5 → V, StrictMono t → univ.image t ∈ F →
    X.orientation.toFun (fun k => Finsupp.single (t k) (1 : ℝ)) = σ (univ.image t)

/-- The signs of all listings of the facets. -/
theorem IsGivenBy.toFun_eq {X : ClosedOriented V 4} (hX : IsGivenBy X F σ) {t : Fin 5 → V}
    (ht : Function.Injective t) (h : univ.image t ∈ F) :
    X.orientation.toFun (fun k => Finsupp.single (t k) (1 : ℝ)) = listSign σ t := by
  have hc : (univ.image t).card = 5 := by rw [card_image_of_injective _ ht]; simp
  let g := (univ.image t).orderEmbOfFin hc
  have hg : univ.image g = univ.image t := image_orderEmbOfFin_univ _ _
  obtain ⟨e, he⟩ := exists_comp_eq ht hg.symm
  rw [← he, toFun_comp, hX.2 g g.strictMono (hg ▸ h), listSign_comp g.injective, listSign,
    tupleSign_of_strictMono g.strictMono, one_mul, Units.val_mul]

theorem isGivenBy_toClosedOriented (h : IsClosedSigned F σ) :
    IsGivenBy (toClosedOriented h) F σ :=
  ⟨facets_generatedBy h.card_eq, fun t ht hF => (signOf_single ht.injective hF).trans (by
    rw [listSign, tupleSign_of_strictMono ht, one_mul])⟩

/-- The facets and their signs determine a pseudomanifold. -/
theorem IsGivenBy.unique {X Y : ClosedOriented V 4} (hX : IsGivenBy X F σ)
    (hY : IsGivenBy Y F σ) : X = Y := by
  have hc {X : ClosedOriented V 4} (hX : IsGivenBy X F σ) :
      X.complex = generatedBy (F : Set (Finset V)) := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ?_, fun hs => ?_⟩)
    · obtain ⟨u, hu, hsu⟩ := X.isPseudomanifold.isPure s hs
      exact ⟨(X.complex.isRelLowerSet_faces hs).1, u, hX.1.le hu, hsu⟩
    · obtain ⟨hs, t, ht, hst⟩ := hs
      exact (X.complex.isRelLowerSet_faces (hX.1.ge ht).1).2 hst hs
  refine closedOriented_ext ((hc hX).trans (hc hY).symm) (funext fun v => ?_)
  by_cases hv : (generatedBy (F : Set (Finset V))).realization.IsOrderedFace v
  · obtain ⟨t, rfl⟩ := exists_single_eq hv
    obtain ⟨ht, h⟩ := isOrderedFace_single_iff.1 hv
    have hF := (image_mem_faces_iff hX.1 ht).1 (hc hX ▸ h)
    exact (hX.toFun_eq ht hF).trans (hY.toFun_eq ht hF).symm
  · rw [X.orientation.toFun_eq_zero v (by rwa [hc hX]),
      Y.orientation.toFun_eq_zero v (by rwa [hc hY])]

/-- **Closed signed families.**  A family of signed 4-simplices is closed in the sense of the proofs
exactly when it consists of the facets of an official closed oriented pseudomanifold of dimension
four, with the signs of their increasing listings.  This pseudomanifold is unique. -/
theorem isClosedSigned_iff : IsClosedSigned F σ ↔ ∃! X : ClosedOriented V 4, IsGivenBy X F σ := by
  constructor
  · exact fun h => ⟨toClosedOriented h, isGivenBy_toClosedOriented h, fun X hX =>
      hX.unique (isGivenBy_toClosedOriented h)⟩
  · rintro ⟨X, hX, -⟩
    have hcard : ∀ f ∈ F, f.card = 5 := fun f hf => (hX.1.ge hf).2
    refine ⟨hcard, fun τ hτ f hf hτf => ?_, fun τ a b ha hb hab haF hbF => ?_⟩
    · have h := X.isPseudomanifold.ncard_facets τ ⟨⟨f, hX.1.ge hf, hτf⟩, hτ⟩
      rw [hX.1] at h
      rw [← h, ← Set.ncard_coe_finset, coe_filter]
      rfl
    · have hτ : τ.card = 4 := by
        have h := hcard _ haF
        rw [card_insert_of_notMem ha] at h
        omega
      obtain ⟨q, hq, rfl⟩ := exists_listing hτ
      have hinj {c : V} (hc : c ∉ univ.image q) : Function.Injective (Fin.cons c q : Fin 5 → V) :=
        Fin.cons_injective_iff.2 ⟨by simpa using hc, hq⟩
      rw [← image_cons] at haF hbF
      have h := toFun_cons hab (hinj ha) (hX.1.ge haF).1 (hinj hb) (hX.1.ge hbF).1
      rw [hX.toFun_eq (hinj ha) haF, hX.toFun_eq (hinj hb) hbF, ← Units.val_neg,
        Units.val_inj, listSign_cons hq ha, listSign_cons hq hb, ← neg_mul] at h
      exact mul_right_cancel h

end Published2.Links.SignedFacets
