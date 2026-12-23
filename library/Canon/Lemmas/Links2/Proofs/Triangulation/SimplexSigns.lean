/-
Orientations by signs on increasing simplices and orientations by signs on all listings.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.SimplicialComplex.OrderedSimplexFace
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormOrder

/-!
# Signs on ordered simplices and official orientations

The proofs orient an ordered complex by a sign on each simplex of the top dimension, read in the
increasing order of its vertices, such that two simplices induce opposite signs on a common face.
The official orientations of a geometric complex give a sign to every listing of the vertices of a
simplex.  For the standard realisation of an ordered complex the two are the same.

## Main definitions

* `Published2.Links.Triangulation.IsCoherent`: the condition on the signs in the proofs.
* `Published2.Links.Triangulation.orientationEquiv`: the bijection, in every dimension.
-/

open Geometry Geometry.SimplicialComplex Equiv

noncomputable section

namespace Published2.Links.Triangulation

universe u

variable {V : Type u} [DecidableEq V] {K : Canon.OrderedSimplicialComplex V} {n : ℕ}

/-- The listing of the vertices of a simplex in the order `π`, in the standard realisation. -/
def listing (t : K.Simplex n) (π : Perm (Fin (n + 1))) (i : Fin (n + 1)) : V →₀ ℝ :=
  Finsupp.single (t.1 (π i)) 1

/-- A listing determines the simplex and the order. -/
theorem eq_of_listing_eq {t t' : K.Simplex n} {π π' : Perm (Fin (n + 1))}
    (h : listing t π = listing t' π') : t = t' ∧ π = π' := by
  have h' : ∀ i, t.1 (π i) = t'.1 (π' i) := fun i => single_one_injective (congrFun h i)
  obtain rfl : t = t' := Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq <| by
    have h := congrArg (Finset.univ.image ·) (funext h' : t.1 ∘ π = t'.1 ∘ π')
    simp only [← Finset.image_image, Finset.image_univ_equiv] at h
    exact h
  exact ⟨rfl, Equiv.ext fun i => t.injective (h' i)⟩

/-- The listings of simplices in the standard realisation. -/
theorem isOrderedFace_iff (v : Fin (n + 1) → V →₀ ℝ) :
    (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsOrderedFace v ↔
      ∃ (t : K.Simplex n) (π : Perm (Fin (n + 1))), v = listing t π := by
  constructor
  · rintro ⟨hinj, hv⟩
    obtain ⟨u, hu, huv⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hv
    have h : ∀ i, ∃ x ∈ u, Finsupp.single x (1 : ℝ) = v i := fun i => by
      have := huv.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
      simpa using this
    choose x hx hxv using h
    obtain rfl : v = fun i => Finsupp.single (x i) 1 := funext fun i => (hxv i).symm
    have hxu : Finset.univ.image x = u := Finset.image_injective single_one_injective <| by
      rw [huv, Finset.image_image]
      rfl
    obtain ⟨t, π, h⟩ := Canon.CupOrder.exists_simplex_comp K (g := x)
      (fun i j hij => hinj (congrArg (fun y => Finsupp.single y (1 : ℝ)) hij)) (hxu ▸ hu)
    exact ⟨t, π, funext fun i => congrArg (fun y => Finsupp.single y (1 : ℝ)) (congrFun h i)⟩
  · rintro ⟨t, π, rfl⟩
    refine ⟨single_one_injective.comp (t.injective.comp π.injective), ?_⟩
    have h : Finset.univ.image (listing t π) =
        t.vertices.image fun x => Finsupp.single x (1 : ℝ) := by
      have h := congrArg (Finset.image fun i => Finsupp.single (t.1 i) (1 : ℝ))
        (Finset.image_univ_equiv π)
      rw [Finset.image_image] at h
      exact h.trans (Finset.image_image (g := fun x => Finsupp.single x (1 : ℝ))).symm
    rw [h, image_single_mem_faces_onFinsupp]
    exact t.2.2

/-- If two listings agree but for the first vertex, the simplices have the face opposite to it in
common, and the signs of the two orders differ by the places of the first vertices in the increasing
orders. -/
theorem face_eq_and_sign_eq {t t' : K.Simplex (n + 1)} {π π' : Perm (Fin (n + 2))}
    (h : ∀ l : Fin (n + 1), t.1 (π l.succ) = t'.1 (π' l.succ)) :
    t.face (π 0) = t'.face (π' 0) ∧
      (-1) ^ (π 0 : ℕ) * Perm.sign π = (-1) ^ (π' 0 : ℕ) * Perm.sign π' := by
  have key (s : K.Simplex (n + 1)) (κ : Perm (Fin (n + 2))) (x : V) :
      x ∈ (s.face (κ 0)).vertices ↔ ∃ l : Fin (n + 1), s.1 (κ l.succ) = x := by
    rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face, Finset.mem_erase,
      Canon.OrderedSimplicialComplex.Simplex.vertices, Finset.mem_image]
    constructor
    · rintro ⟨hx, j, -, rfl⟩
      obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 fun e : κ.symm j = 0 =>
        hx (by rw [← e, κ.apply_symm_apply])
      exact ⟨l, by rw [hl, κ.apply_symm_apply]⟩
    · rintro ⟨l, rfl⟩
      exact ⟨fun e => Fin.succ_ne_zero l (κ.injective (s.injective e)), _, Finset.mem_univ _, rfl⟩
  have hface : t.face (π 0) = t'.face (π' 0) := by
    refine Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.ext fun x => ?_)
    rw [key, key]
    exact exists_congr fun l => by rw [h l]
  refine ⟨hface, ?_⟩
  have hperm : Fin.cycleRange (π 0) * π = Fin.cycleRange (π' 0) * π' := by
    ext1 j
    rw [Perm.mul_apply, Perm.mul_apply]
    refine Fin.cases (by rw [Fin.cycleRange_self, Fin.cycleRange_self]) (fun l => ?_) j
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq
      fun e : π l.succ = π 0 => Fin.succ_ne_zero l (π.injective e)
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq
      fun e : π' l.succ = π' 0 => Fin.succ_ne_zero l (π'.injective e)
    have hab : b = a := by
      refine (t'.face (π' 0)).injective ?_
      calc (t'.face (π' 0)).1 b = t'.1 ((π' 0).succAbove b) := rfl
        _ = t.1 ((π 0).succAbove a) := by rw [hb, ha, h l]
        _ = (t'.face (π' 0)).1 a := by rw [← hface]; rfl
    rw [← ha, ← hb, hab, Fin.cycleRange_succAbove, Fin.cycleRange_succAbove]
  have hsign := congrArg Perm.sign hperm
  rwa [map_mul, map_mul, Fin.sign_cycleRange, Fin.sign_cycleRange] at hsign

/-- The signs `ε` on the simplices of dimension `n + 1` are coherent: two of them induce opposite
signs on a common face. -/
def IsCoherent (ε : K.Simplex (n + 1) → ℤˣ) : Prop :=
  ∀ (t t' : K.Simplex (n + 1)) (i j : Fin (n + 2)), t ≠ t' → t.face i = t'.face j →
    ε t' * (-1) ^ (j : ℕ) = -(ε t * (-1) ^ (i : ℕ))

/-- A relation between six signs. -/
theorem mul_eq_neg_mul : ∀ {a b p q e f : ℤˣ}, f * b = -(e * a) → a * p = b * q →
    p * e = -(q * f) := by
  decide

open Classical in
/-- The sign of a tuple of vectors: for a listing of a simplex, the sign of this simplex times that
of the permutation which leads from the increasing order to the listing. -/
def listingSign (ε : K.Simplex n → ℤˣ) (v : Fin (n + 1) → V →₀ ℝ) : ℤ :=
  if h : ∃ p : K.Simplex n × Perm (Fin (n + 1)), v = listing p.1 p.2 then
    Perm.sign h.choose.2 * ε h.choose.1 else 0

/-- The sign of a listing. -/
theorem listingSign_listing (ε : K.Simplex n → ℤˣ) (t : K.Simplex n) (π : Perm (Fin (n + 1))) :
    listingSign ε (listing t π) = Perm.sign π * ε t := by
  have h : ∃ p : K.Simplex n × Perm (Fin (n + 1)), listing t π = listing p.1 p.2 := ⟨(t, π), rfl⟩
  obtain ⟨h1, h2⟩ := eq_of_listing_eq h.choose_spec
  rw [listingSign, dif_pos h, ← h1, ← h2]

/-- Coherent signs on increasing simplices orient the standard realisation. -/
def orientationOfSigns (ε : K.Simplex (n + 1) → ℤˣ) (hε : IsCoherent ε) :
    (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).Orientation (n + 1) where
  toFun := listingSign ε
  toFun_eq_zero v hv := dif_neg fun ⟨p, hp⟩ => hv ((isOrderedFace_iff v).2 ⟨p.1, p.2, hp⟩)
  toFun_eq_one_or v hv := by
    obtain ⟨t, π, rfl⟩ := (isOrderedFace_iff v).1 hv
    rw [listingSign_listing, ← Units.val_mul]
    exact (Int.units_eq_one_or (Perm.sign π * ε t)).imp (congrArg Units.val) (congrArg Units.val)
  toFun_comp_perm v π := by
    by_cases hv : (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsOrderedFace v
    · obtain ⟨t, ρ, rfl⟩ := (isOrderedFace_iff v).1 hv
      rw [show listing t ρ ∘ π = listing t (ρ * π) from rfl, listingSign_listing,
        listingSign_listing, map_mul, Units.val_mul]
      ring
    · have hz (w : Fin (n + 2) → V →₀ ℝ)
          (hw : ¬ (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsOrderedFace w) :
          listingSign ε w = 0 :=
        dif_neg fun ⟨p, hp⟩ => hw ((isOrderedFace_iff w).2 ⟨p.1, p.2, hp⟩)
      rw [hz v hv, hz _ fun h => hv ((isOrderedFace_comp_perm v π).1 h), mul_zero]
  opposite a b g hab _ ha hb := by
    obtain ⟨t, π, h⟩ := (isOrderedFace_iff _).1 ha
    obtain ⟨t', π', h'⟩ := (isOrderedFace_iff _).1 hb
    have hg (l : Fin (n + 1)) : t.1 (π l.succ) = t'.1 (π' l.succ) :=
      single_one_injective ((congrFun h l.succ).symm.trans (congrFun h' l.succ))
    obtain ⟨hface, hsign⟩ := face_eq_and_sign_eq hg
    have hne : t ≠ t' := by
      rintro rfl
      refine hab ((congrFun h 0).trans (Eq.trans ?_ (congrFun h' 0).symm))
      have he := congrArg Canon.OrderedSimplicialComplex.Simplex.vertices hface
      rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face,
        Canon.OrderedSimplicialComplex.Simplex.vertices_face] at he
      exact congrArg (fun x => Finsupp.single x (1 : ℝ)) ((Finset.erase_inj _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))).1 he)
    have hc := hε t t' (π 0) (π' 0) hne hface
    rw [h, h', listingSign_listing, listingSign_listing, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_neg]
    exact congrArg Units.val (mul_eq_neg_mul hc hsign)

/-- The sign of an increasing simplex for an official orientation. -/
def simplexSign
    (ω : (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).Orientation (n + 1))
    (t : K.Simplex (n + 1)) : ℤˣ :=
  if ω.toFun (listing t 1) = 1 then 1 else -1

/-- The sign of an increasing simplex is the value of the orientation on its vertices. -/
theorem simplexSign_eq
    (ω : (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).Orientation (n + 1))
    (t : K.Simplex (n + 1)) : (simplexSign ω t : ℤ) = ω.toFun (listing t 1) := by
  rcases ω.toFun_eq_one_or _ ((isOrderedFace_iff _).2 ⟨t, 1, rfl⟩) with h | h <;>
    rw [simplexSign, h] <;> rfl

/-- The signs of an official orientation are coherent. -/
theorem isCoherent_simplexSign
    (ω : (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).Orientation (n + 1)) :
    IsCoherent (simplexSign ω) := by
  intro t t' i j hne hface
  have hsign (s : K.Simplex (n + 1)) (l : Fin (n + 2)) :
      ω.toFun (Fin.cons (Finsupp.single (s.1 l) 1) (listing (s.face l) 1)) =
        ((-1) ^ (l : ℕ) * simplexSign ω s : ℤˣ) := by
    rw [Units.val_mul, simplexSign_eq]
    exact (ω.toFun_cons_succAbove (listing s 1) l).trans (by push_cast; rfl)
  have hcons (s : K.Simplex (n + 1)) (l : Fin (n + 2)) := by_contra fun h =>
    (Units.ne_zero _) ((hsign s l).symm.trans (ω.toFun_eq_zero _ h))
  have hv : t.1 i ≠ t'.1 j := fun e => hne <| by
    have h := congrArg Canon.OrderedSimplicialComplex.Simplex.vertices hface
    rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face,
      Canon.OrderedSimplicialComplex.Simplex.vertices_face, e] at h
    have hm : t'.1 j ∈ t.vertices := e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hm' : t'.1 j ∈ t'.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      ((Finset.insert_erase hm).symm.trans
        ((congrArg (insert (t'.1 j)) h).trans (Finset.insert_erase hm')))
  have h := ω.opposite _ _ (listing (t.face i) 1) (single_one_injective.ne hv)
    ((isOrderedFace_iff _).2 ⟨_, 1, rfl⟩).2 (hcons t i) (hface ▸ hcons t' j)
  rw [hsign t i, hface, hsign t' j] at h
  refine Units.ext ?_
  push_cast at h ⊢
  linear_combination h

/-- **Orientations of ordered complexes.**  In every positive dimension, the coherent signs on the
increasing simplices of an ordered complex are the official orientations of its standard
realisation: the sign of a simplex is the sign of its increasing listing. -/
def orientationEquiv (K : Canon.OrderedSimplicialComplex V) (n : ℕ) :
    {ε : K.Simplex (n + 1) → ℤˣ // IsCoherent ε} ≃
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).Orientation (n + 1) where
  toFun ε := orientationOfSigns ε.1 ε.2
  invFun ω := ⟨simplexSign ω, isCoherent_simplexSign ω⟩
  left_inv ε := Subtype.ext <| funext fun t => Units.ext <| by
    rw [simplexSign_eq]
    exact (listingSign_listing ε.1 t 1).trans (by rw [Perm.sign_one, Units.val_one, one_mul])
  right_inv ω := by
    refine Orientation.ext (funext fun v => ?_)
    by_cases hv : (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsOrderedFace v
    · obtain ⟨t, π, rfl⟩ := (isOrderedFace_iff v).1 hv
      refine (listingSign_listing _ t π).trans ?_
      rw [simplexSign_eq]
      exact (ω.toFun_comp_perm _ π).symm
    · exact ((orientationOfSigns _ (isCoherent_simplexSign ω)).toFun_eq_zero v hv).trans
        (ω.toFun_eq_zero v hv).symm

end Published2.Links.Triangulation
