import Canon.Lemmas.DefectTQFT.Orbifold.DualBordism
import Canon.Lemmas.FurtherTheory.SurfaceDual.FaceCoefficient
import Canon.Lemmas.Triangulation.OrientationCycle

/-!
# Signs of the orderings of numbered simplices

Signs on the top simplices of a triangulation with numbered vertices give a sign to every ordering
of the numbers of a top simplex.  The sum of the signs at the orderings that end with a given one of
a face is the coefficient of that face in the boundary.

## Main definitions

* `FurtherTheory.SurfaceDual.numberedFaces`, `FurtherTheory.SurfaceDual.numberedSign`: the numbered
  simplices and their signs.
* `FurtherTheory.SurfaceDual.orderingSign`: the signs of the orderings.

## Main results

* `FurtherTheory.SurfaceDual.finsum_orderingSign`: the boundary of the signs.
* `FurtherTheory.SurfaceDual.isOrientation_orderingSign`: signs that cancel give an orientation.
-/

open Finset Function Pachner DefectTQFT

noncomputable section

namespace FurtherTheory.SurfaceDual

/-- Reordering multiplies the sign of an ordering by that of the permutation. -/
theorem natSign_ofFn_comp (σ : Finset ℕ → ℤˣ) {k : ℕ} {f : Fin k → ℕ} (hf : Injective f)
    (π : Equiv.Perm (Fin k)) :
    natSign σ (List.ofFn (f ∘ π)) = Equiv.Perm.sign π * natSign σ (List.ofFn f) := by
  obtain ⟨τ, hτ⟩ := exists_orderEmb_comp hf (by simp [card_image_of_injective _ hf])
  rw [natSign, natSign, toFinset_ofFn, toFinset_ofFn, ← image_image, image_univ_equiv, hτ,
    comp_assoc, ← Equiv.Perm.coe_mul, neg_one_pow_inversions_ofFn, neg_one_pow_inversions_ofFn,
    map_mul]
  ac_rfl

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The signs of the top simplices when the vertices have the numbers `g`. -/
def numberedSign (ε : T.Simplex d → ℤˣ) (g : Fin T.numVertices → ℕ) (F : Finset ℕ) : ℤˣ :=
  extendSign ε (univ.filter fun i => g i ∈ F)

/-- The simplices when the vertices have the numbers `g`, and the empty face. -/
def numberedFaces (T : TriangulationB X) (g : Fin T.numVertices → ℕ) : Set (Finset ℕ) :=
  rename g (augment T.complex.toPreAbstractSimplicialComplex)

open Classical in
/-- The signs on the orderings of the numbered top simplices. -/
def orderingSign (ε : T.Simplex d → ℤˣ) (g : Fin T.numVertices → ℕ) (f : Fin (d + 1) → ℕ) : ℤ :=
  if Injective f ∧ univ.image f ∈ numberedFaces T g then
    (natSign (numberedSign ε g) (List.ofFn f) : ℤˣ) else 0

variable {ε : T.Simplex d → ℤˣ} {g : Fin T.numVertices → ℕ}

theorem orderingSign_comp (f : Fin (d + 1) → ℕ) (π : Equiv.Perm (Fin (d + 1))) :
    orderingSign ε g (f ∘ π) = (Equiv.Perm.sign π : ℤ) * orderingSign ε g f := by
  by_cases h : Injective f ∧ univ.image f ∈ numberedFaces T g
  · rw [orderingSign, orderingSign, if_pos h, if_pos, natSign_ofFn_comp _ h.1, Units.val_mul]
    rwa [EquivLike.injective_comp, ← image_image, image_univ_equiv]
  · rw [orderingSign, orderingSign, if_neg h, if_neg, mul_zero]
    rwa [EquivLike.injective_comp, ← image_image, image_univ_equiv]

/-- The numbers in an ordering of a simplex. -/
theorem image_vertex_comp (s : T.Simplex d) (π : Equiv.Perm (Fin (d + 1))) :
    univ.image (g ∘ s.vertex ∘ π) = s.1.image g := by
  rw [← image_image, ← image_image, image_univ_equiv]
  exact congrArg (image g) (image_orderEmbOfFin_univ s.1 s.2.2)

/-- The sign of an ordering of a top simplex. -/
theorem orderingSign_vertex_comp (hg : StrictMono g) (s : T.Simplex d)
    (π : Equiv.Perm (Fin (d + 1))) :
    orderingSign ε g (g ∘ s.vertex ∘ π) = (Equiv.Perm.sign π : ℤ) * (ε s : ℤ) := by
  have himg : univ.image (g ∘ s.vertex) = s.1.image g := image_vertex_comp s 1
  have hinv : inversions (List.ofFn (g ∘ s.vertex)) = 0 :=
    inversions_eq_zero (List.pairwise_ofFn.2 fun i j h => (hg (s.vertex.strictMono h)).le)
  rw [← comp_assoc, orderingSign_comp, orderingSign,
    if_pos ⟨hg.injective.comp s.vertex.injective, himg ▸ ⟨s.1, Or.inr s.2.1, rfl⟩⟩, natSign,
    toFinset_ofFn, himg, hinv, pow_zero, mul_one, numberedSign]
  simp only [hg.injective.mem_finset_image, filter_univ_mem]
  rw [extendSign, dif_pos s.2]

/-- An ordering of numbers that span a simplex is one of that simplex. -/
theorem exists_eq_vertex_comp (hg : StrictMono g) {f : Fin (d + 1) → ℕ} (hf : Injective f)
    (hm : univ.image f ∈ numberedFaces T g) :
    ∃ (s : T.Simplex d) (π : Equiv.Perm (Fin (d + 1))), f = g ∘ s.vertex ∘ π := by
  obtain ⟨u, hu, e⟩ := hm
  replace e : u.image g = univ.image f := e
  have hcard : (univ.image f).card = d + 1 := by simp [card_image_of_injective _ hf]
  have hu' : u.card = d + 1 := by rw [← hcard, ← e, card_image_of_injective _ hg.injective]
  let s : T.Simplex d := ⟨u, hu.resolve_left fun h => by simp [h] at hu', hu'⟩
  obtain ⟨τ, hτ⟩ := exists_orderEmb_comp hf hcard
  refine ⟨s, τ, hτ.trans (congrArg (· ∘ τ) (orderEmbOfFin_unique hcard (fun i => ?_)
    (hg.comp s.vertex.strictMono)).symm)⟩
  exact e ▸ mem_image_of_mem g (orderEmbOfFin_mem u hu' i)

/-- **The boundary of the signs.**  The signs of the orderings that end with the increasing one of
a face add up to the coefficient of the face in the boundary. -/
theorem finsum_orderingSign (hg : StrictMono g) (ε : T.Simplex (d + 1) → ℤˣ) (t : T.Simplex d) :
    ∑ᶠ x, orderingSign ε g (Fin.cons x (g ∘ t.vertex)) = faceCoefficient ε t := by
  set P := univ.filter fun p : T.Simplex (d + 1) × Fin (d + 2) => p.1.1.erase (p.1.vertex p.2) = t.1
  rw [faceCoefficient, ← Fintype.sum_prod_type', ← sum_filter,
    finsum_eq_sum_of_support_subset _ (s := P.image fun p => g (p.1.vertex p.2)), sum_image]
  · refine sum_congr rfl fun p hp => ?_
    obtain rfl : p.1.face p.2 = t := Subtype.ext (mem_filter.1 hp).2
    have e : (Fin.cons (g (p.1.vertex p.2)) (g ∘ (p.1.face p.2).vertex) : Fin (d + 2) → ℕ) =
        g ∘ p.1.vertex ∘ p.2.cycleRange.symm := funext fun j => by
      cases j using Fin.cases <;>
        simp [Fin.cycleRange_symm_succ, TriangulationB.Simplex.face_vertex]
    rw [e, orderingSign_vertex_comp hg, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    simp
  · intro p hp q hq h
    have hmem : ∀ {p}, p ∈ P → p.1.1 = insert (p.1.vertex p.2) t.1 := fun {p} hp => by
      rw [← (mem_filter.1 hp).2,
        insert_erase (show p.1.vertex p.2 ∈ p.1.1 from orderEmbOfFin_mem _ _ _)]
    have h' := hg.injective h
    obtain ⟨s, i⟩ := p
    obtain ⟨s', j⟩ := q
    obtain rfl : s = s' := Subtype.ext ((hmem hp).trans ((congrArg (insert · t.1) h').trans
      (hmem hq).symm))
    exact Prod.ext rfl (s.vertex.injective h')
  · intro x hx
    obtain ⟨hi, hm⟩ : Injective (Fin.cons x (g ∘ t.vertex) : Fin (d + 2) → ℕ) ∧ _ :=
      by_contra fun h => hx (if_neg h)
    obtain ⟨s, π, e⟩ := exists_eq_vertex_comp hg hi hm
    have e0 : x = g (s.vertex (π 0)) := congrFun e 0
    refine mem_coe.2 (mem_image.2 ⟨(s, π 0), mem_filter.2 ⟨mem_univ _, ?_⟩, e0.symm⟩)
    refine (eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
    · obtain ⟨j, rfl⟩ : ∃ j, t.vertex j = v := by
        have := (range_orderEmbOfFin t.1 t.2.2).symm ▸ (mem_coe.2 hv)
        exact this
      have ej : t.vertex j = s.vertex (π j.succ) := hg.injective (congrFun e j.succ)
      exact ej ▸ mem_erase.2 ⟨fun h => Fin.succ_ne_zero j (π.injective (s.vertex.injective h)),
        orderEmbOfFin_mem _ _ _⟩
    · rw [card_erase_of_mem (show s.vertex (π 0) ∈ s.1 from orderEmbOfFin_mem _ _ _), s.2.2, t.2.2]
      rfl

/-- The numbered simplices form a finite complex. -/
theorem isFiniteComplex_numberedFaces (T : TriangulationB X) (g : Fin T.numVertices → ℕ) :
    IsFiniteComplex (numberedFaces T g) :=
  (isFiniteComplex_augment (Set.toFinite _)).rename g

/-- **Signs that cancel give an orientation.** -/
theorem isOrientation_orderingSign (hg : StrictMono g) (ε : T.Simplex (d + 1) → ℤˣ)
    {B : Set (Finset ℕ)}
    (hcancel : ∀ t : T.Simplex d, t.1.image g ∉ B → faceCoefficient ε t = 0) :
    IsOrientation (d + 1) B (numberedFaces T g) (orderingSign ε g) where
  mem_of_ne_zero f hf := by_contra fun h => hf (if_neg h)
  finite := by
    refine (Set.finite_range fun h : Fin (d + 2) → Fin T.numVertices => g ∘ h).subset fun f hf => ?_
    obtain ⟨hi, hm⟩ : Injective f ∧ _ := by_contra fun h => hf (if_neg h)
    obtain ⟨s, π, rfl⟩ := exists_eq_vertex_comp hg hi hm
    exact ⟨_, rfl⟩
  natAbs_eq f hf hm := by rw [orderingSign, if_pos ⟨hf, hm⟩, Int.units_natAbs]
  alternating := orderingSign_comp
  boundary h hh := by
    by_cases ht : Injective h ∧ univ.image h ∈ numberedFaces T g
    · obtain ⟨t, π, rfl⟩ := exists_eq_vertex_comp hg ht.1 ht.2
      refine (finsum_cons_perm orderingSign_comp (g ∘ t.vertex) π).trans ?_
      rw [finsum_orderingSign hg, hcancel t (by rwa [image_vertex_comp] at hh), mul_zero]
    · refine (finsum_congr fun x => if_neg fun hx => ht ⟨?_, ?_⟩).trans finsum_zero
      · exact (Fin.cons_injective_iff.1 hx.1).2
      · refine (isFiniteComplex_numberedFaces T g).mem_of_subset hx.2 fun y hy => ?_
        obtain ⟨j, -, rfl⟩ := mem_image.1 hy
        exact mem_image.2 ⟨j.succ, mem_univ _, rfl⟩

end FurtherTheory.SurfaceDual

end
