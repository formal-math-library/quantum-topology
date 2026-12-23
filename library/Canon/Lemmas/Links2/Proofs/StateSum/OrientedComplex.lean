import Canon.Bridge.Proofs.StateSum.SingularManifold
import Canon.SimplicialComplex.Ordered

/-!
# Oriented singular 3-manifolds with signs and with positive orderings

An oriented singular 3-manifold with ordered simplices is given either by a sign on each
tetrahedron (`Canon.OrientedSingularManifold`) or as a singular manifold with a relation that
orders each simplex and an orientation, the set of its positively ordered tetrahedra.  The sign of
a tetrahedron is `1` when its increasing ordering is positive, and this is a bijection between the
two descriptions.

## Main results

* `Published2.Links.StateSum.orientedManifoldEquiv`: the bijection.
* `Published2.Links.StateSum.isSingularManifold_complex`,
  `Published2.Links.StateSum.isOrientation_positiveOrderings`: the complex and the positive
  orderings of an oriented singular manifold with signs.
-/

open PreAbstractSimplicialComplex Equiv

universe t

namespace Published2.Links.StateSum

variable {V : Type t} [DecidableEq V]

/-- Every ordering of the vertices of a tetrahedron arises from the increasing one by a
permutation. -/
theorem exists_comp_eq {K : Canon.OrderedSimplicialComplex V} {v : Fin 4 → V}
    (hv : Function.Injective v) (hf : Finset.univ.image v ∈ K.faces) :
    ∃ (τ : K.Simplex 3) (π : Perm (Fin 4)), v = τ.1 ∘ π := by
  obtain ⟨τ, hτ⟩ := Canon.OrderedSimplicialComplex.exists_simplex (n := 3) hf
    (by rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin])
  have hmem (i : Fin 4) : ∃ j, τ.1 j = v i := by
    have : v i ∈ τ.vertices := hτ ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
    simpa [Canon.OrderedSimplicialComplex.Simplex.vertices] using this
  choose π hπ using hmem
  exact ⟨τ, Equiv.ofBijective π (Finite.injective_iff_bijective.1 fun i j h =>
    hv (by rw [← hπ i, ← hπ j, h])), funext fun i => (hπ i).symm⟩

/-- If two orderings of tetrahedra agree but for the first vertex, the tetrahedra have the face
opposite to it in common, and the signs of the two permutations differ by the places of the first
vertices in the increasing orderings. -/
theorem face_eq_and_sign_eq {K : Canon.OrderedSimplicialComplex V} {σ τ : K.Simplex 3}
    {π ρ : Perm (Fin 4)} (h : ∀ i, i ≠ 0 → σ.1 (π i) = τ.1 (ρ i)) :
    σ.face (π 0) = τ.face (ρ 0) ∧
      (-1) ^ (π 0 : ℕ) * Perm.sign π = (-1) ^ (ρ 0 : ℕ) * Perm.sign ρ := by
  have key (υ : K.Simplex 3) (κ : Perm (Fin 4)) (x : V) :
      x ∈ (υ.face (κ 0)).vertices ↔ ∃ i, i ≠ 0 ∧ υ.1 (κ i) = x := by
    rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face, Finset.mem_erase,
      Canon.OrderedSimplicialComplex.Simplex.vertices, Finset.mem_image]
    constructor
    · rintro ⟨hx, j, -, rfl⟩
      exact ⟨κ.symm j, fun e => hx (by rw [← e, κ.apply_symm_apply]), by rw [κ.apply_symm_apply]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fun e => hi (κ.injective (υ.injective e)), κ i, Finset.mem_univ _, rfl⟩
  have hface : σ.face (π 0) = τ.face (ρ 0) := by
    refine Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (Finset.ext fun x => ?_)
    rw [key, key]
    exact exists_congr fun i => and_congr_right fun hi => by rw [h i hi]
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

/-- A relation between six signs. -/
theorem units_iff : ∀ a b p q e f : ℤˣ, f * b = -(e * a) → a * p = b * q →
    (p = e ↔ ¬ q = f) := by
  decide

variable [Fintype V] (T : Canon.OrientedSingularManifold V)

/-- The complex of an oriented singular manifold, without the order and the signs. -/
abbrev complex : PreAbstractSimplicialComplex V :=
  T.toAbstractSimplicialComplex.toPreAbstractSimplicialComplex

/-- The positive orderings of an oriented singular manifold: the orderings of the vertices of a
tetrahedron that arise from the increasing one by a permutation with the sign of the
tetrahedron. -/
def positiveOrderings : Set (Fin 4 → V) :=
  {v | ∃ (τ : T.Simplex 3) (π : Perm (Fin 4)), v = τ.1 ∘ π ∧ Perm.sign π = T.sign τ}

/-- The order of the simplices of an oriented singular manifold is a vertex order. -/
theorem isVertexOrder_rel : (complex T).IsVertexOrder T.rel := fun _ hs =>
  ⟨fun v _ => T.rel_irrefl v, fun u hu v hv w hw => T.rel_trans hs u hu v hv w hw,
    fun v hv w hw => T.rel_or_rel hs v hv w hw⟩

/-- The complex of an oriented singular manifold is a singular manifold. -/
theorem isSingularManifold_complex : (complex T).IsSingularManifold :=
  (AbstractSimplicialComplex.isSingularManifold_iff_other
    T.toAbstractSimplicialComplex).2 T.isSingularManifold

variable {T}

/-- A permutation of the increasing ordering of a tetrahedron is positive when it has the sign of
the tetrahedron. -/
theorem comp_mem_positiveOrderings_iff (τ : T.Simplex 3) (π : Perm (Fin 4)) :
    τ.1 ∘ π ∈ positiveOrderings T ↔ Perm.sign π = T.sign τ := by
  refine ⟨?_, fun h => ⟨τ, π, rfl, h⟩⟩
  rintro ⟨τ', π', h, hs⟩
  obtain rfl : τ = τ' := Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (by
    have := congrArg (Finset.univ.image ·) h
    simp only [← Finset.image_image, Finset.image_univ_equiv] at this
    exact this)
  rw [show π = π' from Equiv.ext fun i => τ.injective (congrFun h i), hs]

/-- The increasing ordering of a tetrahedron is positive exactly when its sign is `1`. -/
theorem mem_positiveOrderings_iff (τ : T.Simplex 3) :
    τ.1 ∈ positiveOrderings T ↔ T.sign τ = 1 := by
  have h := comp_mem_positiveOrderings_iff τ 1
  rw [map_one] at h
  exact h.trans eq_comm

variable (T) in
/-- The positive orderings of an oriented singular manifold orient its complex. -/
theorem isOrientation_positiveOrderings : (complex T).IsOrientation (positiveOrderings T) := by
  refine ⟨?_, ?_, ?_, Set.toFinite _, T.isSingularManifold.card_le⟩
  · rintro _ ⟨τ, π, rfl, -⟩
    refine ⟨τ.injective.comp π.injective, ?_⟩
    rw [← Finset.image_image, Finset.image_univ_equiv]
    exact τ.2.2
  · intro v hv hf π
    obtain ⟨τ, ρ, rfl⟩ := exists_comp_eq (K := T.toOrderedSimplicialComplex) hv hf
    rw [show (τ.1 ∘ ρ) ∘ π = τ.1 ∘ (ρ * π : Perm (Fin 4)) from rfl, comp_mem_positiveOrderings_iff,
      comp_mem_positiveOrderings_iff, map_mul]
    rcases Int.units_eq_one_or (Perm.sign ρ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Perm.sign π) with h2 | h2 <;>
      rcases Int.units_eq_one_or (T.sign τ) with h3 | h3 <;> simp [h1, h2, h3]
  · intro v w hv hvf hw hwf h0 h
    obtain ⟨σ, π, rfl⟩ := exists_comp_eq (K := T.toOrderedSimplicialComplex) hv hvf
    obtain ⟨τ, ρ, rfl⟩ := exists_comp_eq (K := T.toOrderedSimplicialComplex) hw hwf
    obtain ⟨hface, hsign⟩ := face_eq_and_sign_eq h
    have hne : σ ≠ τ := by
      rintro rfl
      have he := congrArg Canon.OrderedSimplicialComplex.Simplex.vertices hface
      rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face,
        Canon.OrderedSimplicialComplex.Simplex.vertices_face] at he
      have hn := Finset.notMem_erase (σ.1 (π 0)) σ.vertices
      rw [he, Finset.mem_erase, not_and'] at hn
      exact hn (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h0
    rw [comp_mem_positiveOrderings_iff, comp_mem_positiveOrderings_iff]
    exact units_iff _ _ _ _ _ _ (T.sign_coherent σ τ _ _ hne hface) hsign

open Classical in
/-- The oriented singular manifold with signs of a singular manifold with an order of its simplices
and an orientation.  All points of `V` are vertices and only the ends of edges are related. -/
noncomputable def ofOrientation {K : PreAbstractSimplicialComplex V} {r : V → V → Prop}
    {P : Set (Fin 4 → V)} (hV : ∀ v, {v} ∈ K.faces) (hr : ∀ v w, r v w → {v, w} ∈ K.faces)
    (hK : K.IsSingularManifold) (hO : K.IsVertexOrder r) (hP : K.IsOrientation P) :
    Canon.OrientedSingularManifold V where
  toPreAbstractSimplicialComplex := K
  singleton_mem := hV
  rel := r
  mem_of_rel := hr _ _
  rel_irrefl v := (hO {v} (hV v)).1 v (Finset.mem_singleton_self v)
  rel_trans hs := (hO _ hs).2.1
  rel_or_rel hs := (hO _ hs).2.2
  isSingularManifold := (AbstractSimplicialComplex.isSingularManifold_iff_other ⟨K, hV⟩).1 hK
  sign τ := if τ.1 ∈ P then 1 else -1
  sign_coherent σ τ i j hne h := by
    have hinj {κ : Perm (Fin 4)} (υ : Fin 4 → V) (hυ : Function.Injective υ) :
        Function.Injective (υ ∘ κ) := hυ.comp κ.injective
    have hf {κ : Perm (Fin 4)} (υ : Fin 4 → V) (hυ : Finset.univ.image υ ∈ K.faces) :
        Finset.univ.image (υ ∘ κ) ∈ K.faces := by
      rwa [← Finset.image_image, Finset.image_univ_equiv]
    have h0 : σ.1 i ≠ τ.1 j := fun e => hne <| by
      have he := congrArg Canon.OrderedSimplicialComplex.Simplex.vertices h
      rw [Canon.OrderedSimplicialComplex.Simplex.vertices_face,
        Canon.OrderedSimplicialComplex.Simplex.vertices_face] at he
      exact Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq <|
        (Finset.insert_erase (Finset.mem_image_of_mem σ.1 (Finset.mem_univ i))).symm.trans <|
          (congrArg₂ insert e he).trans <|
            Finset.insert_erase (Finset.mem_image_of_mem τ.1 (Finset.mem_univ j))
    have key := hP.2.2.1 (σ.1 ∘ (Fin.cycleRange i).symm) (τ.1 ∘ (Fin.cycleRange j).symm)
      (hinj _ σ.injective) (hf _ σ.2.2) (hinj _ τ.injective) (hf _ τ.2.2)
      (by simpa using h0) fun a ha => by
        obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 ha
        rw [Function.comp_apply, Function.comp_apply, Fin.cycleRange_symm_succ,
          Fin.cycleRange_symm_succ]
        exact congrFun (congrArg Subtype.val h) b
    rw [hP.2.1 _ σ.injective σ.2.2, hP.2.1 _ τ.injective τ.2.2, Perm.sign_symm, Perm.sign_symm,
      Fin.sign_cycleRange, Fin.sign_cycleRange] at key
    rcases Int.units_eq_one_or ((-1) ^ (i : ℕ)) with hi | hi <;>
      rcases Int.units_eq_one_or ((-1) ^ (j : ℕ)) with hj | hj <;>
      by_cases hσ : σ.1 ∈ P <;> by_cases hτ : τ.1 ∈ P <;> simp_all

/-- An oriented singular 3-manifold with a sign on each tetrahedron is the same as a singular
manifold with a relation that orders its simplices and an orientation, on the same finite set of
vertices. -/
noncomputable def orientedManifoldEquiv : Canon.OrientedSingularManifold V ≃
    {X : PreAbstractSimplicialComplex V × (V → V → Prop) × Set (Fin 4 → V) //
      (∀ v, {v} ∈ X.1.faces) ∧ (∀ v w, X.2.1 v w → {v, w} ∈ X.1.faces) ∧
        X.1.IsSingularManifold ∧ X.1.IsVertexOrder X.2.1 ∧ X.1.IsOrientation X.2.2} where
  toFun T := ⟨(complex T, T.rel, positiveOrderings T), T.singleton_mem, fun _ _ => T.mem_of_rel,
    isSingularManifold_complex T, isVertexOrder_rel T, isOrientation_positiveOrderings T⟩
  invFun X := ofOrientation X.2.1 X.2.2.1 X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2
  left_inv T := by
    have key (s : T.Simplex 3 → ℤˣ) (hs : s = T.sign) (h) :
        ({ T with sign := s, sign_coherent := h } : Canon.OrientedSingularManifold V) = T := by
      subst hs
      rfl
    refine key _ (funext fun τ => ?_) _
    have hτ := mem_positiveOrderings_iff τ
    rcases Int.units_eq_one_or (T.sign τ) with h | h
    · exact (if_pos (hτ.2 h)).trans h.symm
    · exact (if_neg fun h' => absurd ((hτ.1 h').symm.trans h) (by decide)).trans h.symm
  right_inv := by
    rintro ⟨⟨K, r, P⟩, hV, hr, hK, hO, hP⟩
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (Set.ext fun v => ?_)))
    let T := ofOrientation hV hr hK hO hP
    have key (τ : T.Simplex 3) (π : Perm (Fin 4)) :
        τ.1 ∘ π ∈ positiveOrderings T ↔ τ.1 ∘ π ∈ P := by
      rw [comp_mem_positiveOrderings_iff, hP.2.1 _ τ.injective τ.2.2]
      by_cases h : τ.1 ∈ P
      · rw [show T.sign τ = 1 from if_pos h]
        exact (iff_true_left h).symm
      · rw [show T.sign τ = -1 from if_neg h]
        refine Iff.trans ?_ (iff_false_left h).symm
        rcases Int.units_eq_one_or (Perm.sign π) with h' | h' <;> rw [h'] <;> decide
    constructor
    · rintro ⟨τ, π, rfl, h⟩
      exact (key τ π).1 ⟨τ, π, rfl, h⟩
    · intro hv
      obtain ⟨τ, π, rfl⟩ := exists_comp_eq (K := T.toOrderedSimplicialComplex) (hP.1 v hv).1
        (hP.1 v hv).2
      exact (key τ π).2 hv

end Published2.Links.StateSum
