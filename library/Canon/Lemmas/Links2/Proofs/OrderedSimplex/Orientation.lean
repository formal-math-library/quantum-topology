/-
Signs on the simplices of an ordered complex are the official orientations of its realisation.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.VertexLink
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# Coherent signs and orientations

In the proofs an oriented complex has ordered simplices, and its orientation is a sign on each
simplex of the top dimension, such that two simplices at a common face induce opposite signs on it.
Officially an orientation gives a sign to every listing of the vertices of such a simplex. The
official sign of the increasing listing makes these the same.

## Main definitions and results

* `Published2.Links.OrderedSimplex.IsCoherent`: the condition on the signs in the proofs.
* `Published2.Links.OrderedSimplex.orientationEquiv`: coherent signs are official orientations.
* `Published2.Links.OrderedSimplex.orientationEquiv_apply`: the sign of any listing.
-/

open Equiv Geometry.SimplicialComplex

noncomputable section

universe u

namespace Published2.Links.OrderedSimplex

variable {V : Type u} [DecidableEq V] {T : Canon.OrderedSimplicialComplex V} {n : ℕ}

/-- The basis vector of a vertex. -/
abbrev vertexVector (v : V) : V →₀ ℝ := Finsupp.single v 1

variable (T) in
/-- The official standard realisation of an ordered complex. -/
abbrev realization : Geometry.SimplicialComplex ℝ (V →₀ ℝ) :=
  onFinsupp T.toAbstractSimplicialComplex.toPreAbstractSimplicialComplex

/-- Every listing of the vertices of a simplex arises from the increasing one by a permutation. -/
theorem exists_comp_eq {v : Fin (n + 1) → V} (hv : Function.Injective v)
    (hf : Finset.univ.image v ∈ T.faces) : ∃ (τ : T.Simplex n) (π : Perm (Fin (n + 1))),
      v = τ.1 ∘ π := by
  obtain ⟨τ, hτ⟩ := Canon.OrderedSimplicialComplex.exists_simplex (n := n) hf
    (by rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin])
  have hmem (i : Fin (n + 1)) : ∃ j, τ.1 j = v i := by
    have : v i ∈ τ.vertices := hτ ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
    simpa [Canon.OrderedSimplicialComplex.Simplex.vertices] using this
  choose π hπ using hmem
  exact ⟨τ, Equiv.ofBijective π (Finite.injective_iff_bijective.1 fun i j h =>
    hv (by rw [← hπ i, ← hπ j, h])), funext fun i => (hπ i).symm⟩

/-- A listing determines the simplex and the permutation. -/
theorem comp_eq_comp {σ τ : T.Simplex n} {π ρ : Perm (Fin (n + 1))} (h : σ.1 ∘ π = τ.1 ∘ ρ) :
    σ = τ ∧ π = ρ := by
  obtain rfl : σ = τ := Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (by
    have := congrArg (Finset.univ.image ·) h
    simp only [← Finset.image_image, Finset.image_univ_equiv] at this
    exact this)
  exact ⟨rfl, Equiv.ext fun i => σ.injective (congrFun h i)⟩

/-- The listings of the vertices of the simplices of the realisation. -/
theorem isOrderedFace_iff {w : Fin (n + 1) → V →₀ ℝ} : (realization T).IsOrderedFace w ↔
    ∃ (τ : T.Simplex n) (π : Perm (Fin (n + 1))), w = vertexVector ∘ τ.1 ∘ π := by
  constructor
  · rintro ⟨hw, hf⟩
    obtain ⟨u, hu, he⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hf
    have h : ∀ i, ∃ v ∈ u, vertexVector v = w i := fun i =>
      Finset.mem_image.1 (he.superset (Finset.mem_image_of_mem w (Finset.mem_univ i)))
    choose v hv hvw using h
    have hvi : Function.Injective v := fun i j hij => hw (by rw [← hvw, ← hvw, hij])
    have hvu : Finset.univ.image v = u := Finset.image_injective single_one_injective (by
      rw [Finset.image_image, he]
      exact congrArg (fun w => Finset.univ.image w) (funext hvw))
    obtain ⟨τ, π, h⟩ := exists_comp_eq hvi (hvu ▸ hu)
    exact ⟨τ, π, by rw [← h]; exact (funext hvw).symm⟩
  · rintro ⟨τ, π, rfl⟩
    refine ⟨single_one_injective.comp (τ.injective.comp π.injective), ?_⟩
    rw [← Finset.image_image, ← Finset.image_image, Finset.image_univ_equiv]
    exact (image_single_mem_faces_onFinsupp _ _).2 τ.2.2

/-- If two listings of simplices agree but for the first vertex, the simplices have the face
opposite to it in common, and the signs of the permutations differ by the places of the first
vertices in the increasing listings. -/
theorem face_eq_and_sign_eq {σ τ : T.Simplex (n + 1)} {π ρ : Perm (Fin (n + 2))}
    (h : ∀ i, i ≠ 0 → σ.1 (π i) = τ.1 (ρ i)) :
    σ.face (π 0) = τ.face (ρ 0) ∧
      (-1) ^ (π 0 : ℕ) * Perm.sign π = (-1) ^ (ρ 0 : ℕ) * Perm.sign ρ := by
  have key (υ : T.Simplex (n + 1)) (κ : Perm (Fin (n + 2))) (x : V) :
      x ∈ (υ.face (κ 0)).vertices ↔ ∃ i, i ≠ 0 ∧ υ.1 (κ i) = x := by
    rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face, Finset.mem_erase,
      Canon.OrderedSimplicialComplex.Simplex.vertices, Finset.mem_image]
    constructor
    · rintro ⟨hx, j, -, rfl⟩
      exact ⟨κ.symm j, fun e => hx (by rw [← e, κ.apply_symm_apply]), by rw [κ.apply_symm_apply]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fun e => hi (κ.injective (υ.injective e)), κ i, Finset.mem_univ _, rfl⟩
  have hface : σ.face (π 0) = τ.face (ρ 0) :=
    Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.ext fun x => by
      rw [key, key]
      exact exists_congr fun i => and_congr_right fun hi => by rw [h i hi])
  refine ⟨hface, ?_⟩
  have hperm : Fin.cycleRange (π 0) * π = Fin.cycleRange (ρ 0) * ρ := by
    ext1 j
    rw [Perm.mul_apply, Perm.mul_apply]
    by_cases hj0 : j = 0
    · rw [hj0, Fin.cycleRange_self, Fin.cycleRange_self]
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (fun e => hj0 (π.injective e) : π j ≠ π 0)
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (fun e => hj0 (ρ.injective e) : ρ j ≠ ρ 0)
      have hab : b = a := by
        refine (τ.face (ρ 0)).injective ?_
        calc (τ.face (ρ 0)).1 b = τ.1 ((ρ 0).succAbove b) := rfl
          _ = σ.1 ((π 0).succAbove a) := by rw [hb, ha, h j hj0]
          _ = (τ.face (ρ 0)).1 a := by rw [← hface]; rfl
      rw [← ha, ← hb, hab, Fin.cycleRange_succAbove, Fin.cycleRange_succAbove]
  have hsign := congrArg Perm.sign hperm
  rwa [map_mul, map_mul, Fin.sign_cycleRange, Fin.sign_cycleRange] at hsign

/-- The signs on the simplices of dimension `n + 1` of an ordered complex are coherent when two
different simplices at a common face induce opposite signs on it. -/
def IsCoherent (s : T.Simplex (n + 1) → ℤˣ) : Prop :=
  ∀ (t t' : T.Simplex (n + 1)) (i j : Fin (n + 2)), t ≠ t' → t.face i = t'.face j →
    s t' * (-1) ^ (j : ℕ) = -(s t * (-1) ^ (i : ℕ))

open scoped Classical in
/-- The sign that a listing gets from signs on the ordered simplices: the sign of the simplex times
that of the permutation that leads to the increasing listing. -/
def listingSign (s : T.Simplex n → ℤˣ) (w : Fin (n + 1) → V →₀ ℝ) : ℤ :=
  if h : ∃ (p : T.Simplex n × Perm (Fin (n + 1))), w = vertexVector ∘ p.1.1 ∘ p.2 then
    Perm.sign h.choose.2 * s h.choose.1 else 0

/-- The sign of a listing. -/
theorem listingSign_comp (s : T.Simplex n → ℤˣ) (τ : T.Simplex n) (π : Perm (Fin (n + 1))) :
    listingSign s (vertexVector ∘ τ.1 ∘ π) = Perm.sign π * s τ := by
  have h : ∃ (p : T.Simplex n × Perm (Fin (n + 1))),
      (vertexVector ∘ τ.1 ∘ π : Fin (n + 1) → V →₀ ℝ) = vertexVector ∘ p.1.1 ∘ p.2 := ⟨(τ, π), rfl⟩
  obtain ⟨h1, h2⟩ := comp_eq_comp (single_one_injective.comp_left h.choose_spec)
  rw [listingSign, dif_pos h, ← h1, ← h2]

/-- The official orientation given by coherent signs. -/
def orientationOfSigns (s : T.Simplex (n + 1) → ℤˣ) (hs : IsCoherent s) :
    (realization T).Orientation (n + 1) where
  toFun := listingSign s
  toFun_eq_zero w hw := dif_neg fun ⟨p, hp⟩ => hw (isOrderedFace_iff.2 ⟨p.1, p.2, hp⟩)
  toFun_eq_one_or w hw := by
    obtain ⟨τ, π, rfl⟩ := isOrderedFace_iff.1 hw
    rw [listingSign_comp]
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;>
      rcases Int.units_eq_one_or (s τ) with h' | h' <;> simp [h, h']
  toFun_comp_perm w π := by
    by_cases hw : (realization T).IsOrderedFace w
    · obtain ⟨τ, ρ, rfl⟩ := isOrderedFace_iff.1 hw
      rw [listingSign_comp, show (vertexVector ∘ τ.1 ∘ ρ) ∘ π =
        (vertexVector ∘ τ.1 ∘ (ρ * π : Perm (Fin (n + 2))) : Fin (n + 2) → V →₀ ℝ) from rfl,
        listingSign_comp, map_mul]
      push_cast
      ring
    · have hw' : ¬ (realization T).IsOrderedFace (w ∘ π) := fun h => hw ⟨fun i j hij =>
        π.symm.injective (h.1 (by simpa using hij)), by
          have := h.2
          rwa [← Finset.image_image, Finset.image_univ_equiv] at this⟩
      rw [listingSign, dif_neg fun ⟨p, hp⟩ => hw' (isOrderedFace_iff.2 ⟨p.1, p.2, hp⟩), listingSign,
        dif_neg fun ⟨p, hp⟩ => hw (isOrderedFace_iff.2 ⟨p.1, p.2, hp⟩), mul_zero]
  opposite a b g hab hg ha hb := by
    obtain ⟨σ, π, hσ⟩ := isOrderedFace_iff.1 ha
    obtain ⟨τ, ρ, hτ⟩ := isOrderedFace_iff.1 hb
    have hne : ∀ i, i ≠ 0 → σ.1 (π i) = τ.1 (ρ i) := fun i hi => by
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
      exact single_one_injective ((congrFun hσ k.succ).symm.trans (congrFun hτ k.succ))
    obtain ⟨hface, hsign⟩ := face_eq_and_sign_eq hne
    have hστ : σ ≠ τ := by
      rintro rfl
      have h0 : π 0 = ρ 0 := by
        by_contra h
        have he := congrArg Canon.OrderedSimplicialComplex.Simplex.vertices hface
        rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face,
          Canon.OrderedSimplicialComplex.Simplex.vertices_face] at he
        have hn := Finset.notMem_erase (σ.1 (π 0)) σ.vertices
        rw [he, Finset.mem_erase, not_and'] at hn
        exact hn (Finset.mem_image_of_mem _ (Finset.mem_univ _)) fun e => h (σ.injective e)
      exact hab ((congrFun hσ 0).trans
        ((congrArg (fun k => vertexVector (σ.1 k)) h0).trans (congrFun hτ 0).symm))
    have hc := hs σ τ _ _ hστ hface
    rw [hσ, hτ, listingSign_comp, listingSign_comp]
    have key : ∀ a b p q e f : ℤˣ, f * b = -(e * a) → a * p = b * q →
        (p : ℤ) * e = -((q : ℤ) * f) := by decide
    exact key _ _ _ _ _ _ hc hsign

/-- A listing which starts with the vertex in the place `i` of a simplex and goes on with the
opposite face. -/
theorem cons_face (τ : T.Simplex (n + 1)) (i : Fin (n + 2)) :
    (Fin.cons (vertexVector (τ.1 i)) (vertexVector ∘ (τ.face i).1) : Fin (n + 2) → V →₀ ℝ) =
      vertexVector ∘ τ.1 ∘ (Fin.cycleRange i).symm := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp only [Fin.cons_succ, Function.comp_apply, Fin.cycleRange_symm_succ]
    rfl

variable (T n) in
/-- **Coherent signs are orientations.** The coherent signs on the simplices of dimension `n + 1` of
an ordered complex are the official orientations of its standard realisation in this dimension. -/
def orientationEquiv : {s : T.Simplex (n + 1) → ℤˣ // IsCoherent s} ≃
    (realization T).Orientation (n + 1) :=
  Equiv.ofBijective (fun s => orientationOfSigns s.1 s.2) (by
    constructor
    · intro s s' h
      refine Subtype.ext (funext fun τ => Units.ext ?_)
      have h1 := listingSign_comp s.1 τ 1
      have h2 := listingSign_comp s'.1 τ 1
      rw [map_one, Units.val_one, one_mul] at h1 h2
      exact h1.symm.trans ((congrFun (congrArg Geometry.SimplicialComplex.Orientation.toFun h) _).trans
        h2)
    · intro ω
      have h1 : ∀ τ : T.Simplex (n + 1), ∃ u : ℤˣ, (u : ℤ) = ω.toFun (vertexVector ∘ τ.1) :=
        fun τ => (ω.toFun_eq_one_or _ (isOrderedFace_iff.2 ⟨τ, 1, rfl⟩)).elim
          (fun h => ⟨1, h.symm⟩) fun h => ⟨-1, h.symm⟩
      choose s hs using h1
      have h2 : ∀ (τ : T.Simplex (n + 1)) (π : Perm (Fin (n + 2))),
          ω.toFun (vertexVector ∘ τ.1 ∘ π) = Perm.sign π * s τ := fun τ π => by
        rw [hs]
        exact ω.toFun_comp_perm (vertexVector ∘ τ.1) π
      refine ⟨⟨s, fun t t' i j hne hface => ?_⟩,
        Geometry.SimplicialComplex.Orientation.ext (funext fun w => ?_)⟩
      · have hij : t.1 i ≠ t'.1 j := fun e => hne <| by
          have he := congrArg Canon.OrderedSimplicialComplex.Simplex.vertices hface
          rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face,
            Canon.OrderedSimplicialComplex.Simplex.vertices_face] at he
          exact Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq <|
            (Finset.insert_erase (Finset.mem_image_of_mem t.1 (Finset.mem_univ i))).symm.trans <|
              (congrArg₂ insert e he).trans <|
                Finset.insert_erase (Finset.mem_image_of_mem t'.1 (Finset.mem_univ j))
        have hc := ω.opposite (vertexVector (t.1 i)) (vertexVector (t'.1 j))
          (vertexVector ∘ (t.face i).1) (single_one_injective.ne hij)
          (isOrderedFace_iff.2 ⟨t.face i, 1, rfl⟩).2
          (cons_face t i ▸ isOrderedFace_iff.2 ⟨t, _, rfl⟩)
          (hface ▸ cons_face t' j ▸ isOrderedFace_iff.2 ⟨t', _, rfl⟩)
        rw [cons_face, hface, cons_face, h2, h2, Perm.sign_symm, Perm.sign_symm,
          Fin.sign_cycleRange, Fin.sign_cycleRange] at hc
        refine Units.ext ?_
        push_cast at hc ⊢
        linear_combination hc
      · by_cases hw : (realization T).IsOrderedFace w
        · obtain ⟨τ, π, rfl⟩ := isOrderedFace_iff.1 hw
          exact (listingSign_comp s τ π).trans (h2 τ π).symm
        · rw [Geometry.SimplicialComplex.Orientation.toFun_eq_zero _ _ hw, ω.toFun_eq_zero _ hw])

/-- The sign of a listing of the vertices of a simplex under the official orientation given by
coherent signs is the sign of the simplex times that of the permutation to the increasing
listing. -/
theorem orientationEquiv_apply (s : {s : T.Simplex (n + 1) → ℤˣ // IsCoherent s})
    (τ : T.Simplex (n + 1)) (π : Perm (Fin (n + 2))) :
    (orientationEquiv T n s).toFun (vertexVector ∘ τ.1 ∘ π) = Perm.sign π * s.1 τ :=
  listingSign_comp s.1 τ π

end Published2.Links.OrderedSimplex
