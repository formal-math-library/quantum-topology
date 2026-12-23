import Canon.Lemmas.SimplicialComplex.ChainReorder
import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Null
import Canon.Published2.Topology.SimplicialCohomology
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Cocycles on triangles

The proofs describe a cocycle of degree two by its values on all ordered triples of points: an
alternating function of the triple, zero if two of the points agree, whose alternating sum over the
faces of each tetrahedron vanishes.  These are the official simplicial cocycles, whose values are
given on the triangles with their vertices in increasing order.

## Main results

* `Published2.Links.TriangleCocycle.isTriangleCocycle_iff`: an alternating function is a cocycle in
  both senses or in neither.
* `Published2.Links.TriangleCocycle.exists_complex`: the families of the proofs come from complexes.
* `Published2.Links.TriangleCocycle.existsUnique_alternating`: every official cochain comes from
  exactly one alternating function that vanishes outside the complex.
-/

universe u v

open AbstractSimplicialComplex Equiv Finset Published2.SimplicialCohomology

namespace Published2.Links.TriangleCocycle

/-! ### Alternating functions -/

section Alternating

variable {V : Type u} {A : Type v} [AddCommGroup A]

/-- Any permutation of the arguments changes an alternating function by its sign. -/
theorem apply_comp_perm {n : ℕ} {h : (Fin n → V) → A}
    (hs : ∀ (a : Fin n → V) (i j : Fin n), i ≠ j → h (a ∘ swap i j) = -h a) (σ : Perm (Fin n))
    (a : Fin n → V) : h (a ∘ σ) = (Perm.sign σ : ℤ) • h a := by
  induction σ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ i j hij ih =>
    rw [Perm.coe_mul, ← Function.comp_assoc, hs _ _ _ hij, ih, Perm.sign_mul, Perm.sign_swap hij]
    simp

/-- A permutation of `n + 2` places takes the places other than `i` to those other than the image of
`i`, by a permutation of `n + 1` places. -/
theorem exists_succAbove {n : ℕ} (σ : Perm (Fin (n + 2))) (i : Fin (n + 2)) :
    ∃ τ : Perm (Fin (n + 1)), ∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j) := by
  refine ⟨(finSuccAboveEquiv i).trans ((σ.subtypeEquiv (p := (· ≠ i)) (q := (· ≠ σ i)) fun _ =>
    σ.injective.ne_iff.symm).trans (finSuccAboveEquiv (σ i)).symm), fun j => ?_⟩
  have h := (finSuccAboveEquiv (σ i)).apply_symm_apply
    ⟨σ (i.succAbove j), σ.injective.ne (i.succAbove_ne j)⟩
  exact (congrArg Subtype.val h).symm

/-- A permutation of the vertices changes the alternating sum over the faces by its sign. -/
theorem sum_comp_perm {n : ℕ} {h : (Fin (n + 1) → V) → A}
    (hs : ∀ (a : Fin (n + 1) → V) (i j : Fin (n + 1)), i ≠ j → h (a ∘ swap i j) = -h a)
    (σ : Perm (Fin (n + 2))) (b : Fin (n + 2) → V) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • h ((b ∘ σ) ∘ i.succAbove) =
      (Perm.sign σ : ℤ) • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • h (b ∘ i.succAbove) := by
  rw [← Equiv.sum_comp σ fun i => (-1 : ℤ) ^ (i : ℕ) • h (b ∘ i.succAbove), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨τ, hτ⟩ := exists_succAbove σ i
  have e : (b ∘ σ) ∘ i.succAbove = (b ∘ (σ i).succAbove) ∘ τ := funext fun j => congrArg b (hτ j)
  rw [e, apply_comp_perm hs, smul_smul, smul_smul]
  congr 1
  have h2 : (-1 : ℤ) ^ (i : ℕ) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
  rw [Perm.sign_eq_of_succAbove σ i τ hτ]
  push_cast
  rw [pow_add]
  linear_combination ((-1 : ℤ) ^ (σ i : ℕ) * (Perm.sign σ : ℤ)) * h2

/-- The alternating sum over the faces vanishes if two of the four vertices agree. -/
theorem sum_eq_zero_of_not_injective {h : (Fin 3 → V) → A}
    (hs : ∀ (a : Fin 3 → V) (i j : Fin 3), i ≠ j → h (a ∘ swap i j) = -h a)
    (hd : ∀ a : Fin 3 → V, ¬ Function.Injective a → h a = 0) {b : Fin 4 → V}
    (hb : ¬ Function.Injective b) :
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • h (b ∘ i.succAbove) = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, b i = b j ∧ i ≠ j := by simpa [Function.Injective] using hb
  have hex : ∀ i j : Fin 4, i ≠ j → ∃ σ : Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by decide
  obtain ⟨σ, rfl, rfl⟩ := hex i j hne
  have h0 : ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • h ((b ∘ σ) ∘ i.succAbove) = 0 := by
    have e : (b ∘ σ) ∘ (0 : Fin 4).succAbove = (b ∘ σ) ∘ (1 : Fin 4).succAbove := by
      funext k
      fin_cases k
      exacts [hij.symm, rfl, rfl]
    rw [Fin.sum_univ_four, e, hd ((b ∘ σ) ∘ (2 : Fin 4).succAbove) fun hi =>
      absurd (@hi 0 1 hij) (by decide), hd ((b ∘ σ) ∘ (3 : Fin 4).succAbove) fun hi =>
      absurd (@hi 0 1 hij) (by decide)]
    simp
  rw [sum_comp_perm hs] at h0
  rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1 <;> simpa [h1] using h0

end Alternating

/-! ### Cochains -/

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) {A : Type v}
  [AddCommGroup A]

/-- The official cochain of a function `h` on triples of points: on a triangle it takes the value
of `h` at its vertices in increasing order. -/
noncomputable def cochain (h : (Fin 3 → V) → A) : (K.simplicialChainComplex ℤ).X 2 →ₗ[ℤ] A :=
  (Finsupp.linearCombination ℤ fun s : K.Simplex 2 => h s.vertex : (K.Simplex 2 →₀ ℤ) →ₗ[ℤ] A)

variable {K}

/-- The official cochain of a function is a cocycle exactly if the alternating sums over the faces
of the tetrahedra vanish, the vertices being taken in increasing order. -/
theorem cochain_mem_cocycles_iff {h : (Fin 3 → V) → A} :
    cochain K h ∈ cocycles K ℤ A 2 ↔
      ∀ s : K.Simplex 3, ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • h (s.vertex ∘ i.succAbove) = 0 := by
  have hd : (K.simplicialChainComplex ℤ).d 3 2 = ModuleCat.ofHom (simplicialBoundaryMap K ℤ 2) :=
    ChainComplex.of_d (fun q => ModuleCat.of ℤ (K.Simplex q →₀ ℤ))
      (fun q => ModuleCat.ofHom (simplicialBoundaryMap K ℤ q)) 2
  have key : ∀ s : K.Simplex 3, Finsupp.linearCombination ℤ (fun s : K.Simplex 2 => h s.vertex)
      (simplicialBoundaryMap K ℤ 2 (Finsupp.single s 1)) =
        ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • h (s.vertex ∘ i.succAbove) := fun s => by
    rw [simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Finsupp.linearCombination_single, one_smul]
    congr 2
    exact funext fun j => s.vertex_deleteVertex_apply i j
  have hmem : cochain K h ∈ cocycles K ℤ A 2 ↔
      (Finsupp.linearCombination ℤ fun s : K.Simplex 2 => h s.vertex) ∘ₗ
        simplicialBoundaryMap K ℤ 2 = 0 := by
    rw [cocycles, LinearMap.mem_ker, coboundary, hd]
    rfl
  rw [hmem]
  refine ⟨fun h0 s => ?_, fun h0 => Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_⟩
  · rw [← key]
    exact LinearMap.congr_fun h0 _
  · exact (key s).trans (h0 s)

/-- The set of the vertices of a simplex. -/
theorem image_vertex {q : ℕ} (s : K.Simplex q) : univ.image s.vertex = s.vertices :=
  image_orderEmbOfFin_univ _ s.card_eq

/-- The vertices of a simplex, in any order, are a permutation of its vertices in increasing
order. -/
theorem exists_vertex_comp_perm {q : ℕ} {b : Fin (q + 1) → V} (hb : Function.Injective b)
    (hK : univ.image b ∈ K) : ∃ s : K.Simplex q, s.vertices = univ.image b ∧
      b = s.vertex ∘ (Tuple.sort b).symm := by
  have hc : (univ.image b).card = q + 1 := by
    rw [card_image_of_injective _ hb, card_univ, Fintype.card_fin]
  refine ⟨⟨univ.image b, hK, hc⟩, rfl, ?_⟩
  have h := orderEmbOfFin_unique hc (f := b ∘ Tuple.sort b)
    (fun x => mem_image_of_mem _ (mem_univ _))
    ((Tuple.monotone_sort b).strictMono_of_injective (hb.comp (Tuple.sort b).injective))
  change b = ((univ.image b).orderEmbOfFin hc) ∘ _
  rw [← h, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

omit [LinearOrder V] in
/-- Every family of sets that contains the nonempty subsets of its members has the same tetrahedra
as a complex. -/
theorem exists_complex {faces : Set (Finset V)}
    (hf : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces) :
    ∃ K : AbstractSimplicialComplex V, ∀ s : Finset V, s.card = 4 → (s ∈ K ↔ s ∈ faces) := by
  let P : PreAbstractSimplicialComplex V :=
    ⟨{s ∈ faces | s.Nonempty}, fun _ hs => ⟨hs.2, fun _ ht hn => ⟨hf _ hs.1 _ ht hn, hn⟩⟩⟩
  refine ⟨P.addSingletons, fun s hs => ⟨?_, fun h => .inl ⟨h, card_pos.1 (by omega)⟩⟩⟩
  rintro (h | ⟨v, rfl⟩)
  · exact h.1
  · simp at hs

/-- **Cocycles on triangles**: let `K` have the same tetrahedra as a family of sets.  An alternating
function on triples of points is a cocycle for the family, in the sense of the proofs, exactly if
its official cochain is a cocycle of `K`. -/
theorem isTriangleCocycle_iff {faces : Set (Finset V)}
    (hK : ∀ s : Finset V, s.card = 4 → (s ∈ K ↔ s ∈ faces)) {h : (Fin 3 → V) → A}
    (hs : ∀ (a : Fin 3 → V) (i j : Fin 3), i ≠ j → h (a ∘ swap i j) = -h a)
    (hd : ∀ a : Fin 3 → V, ¬ Function.Injective a → h a = 0) :
    Canon.PiTwo.IsTriangleCocycle faces h ↔ cochain K h ∈ cocycles K ℤ A 2 := by
  rw [cochain_mem_cocycles_iff]
  refine ⟨fun hh s => hh.boundary _ ?_, fun hh => ⟨hs, hd, fun b hb => ?_⟩⟩
  · rw [image_vertex]
    exact (hK _ s.card_eq).1 s.mem
  · by_cases hi : Function.Injective b
    · have hc : (univ.image b).card = 4 := by
        rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
      obtain ⟨s, -, e⟩ := exists_vertex_comp_perm hi ((hK _ hc).2 hb)
      rw [e, sum_comp_perm hs, hh, smul_zero]
    · exact sum_eq_zero_of_not_injective hs hd hi

/-- The value of the official cochain of a function on a triangle. -/
theorem cochain_single (h : (Fin 3 → V) → A) (s : K.Simplex 2) :
    cochain K h (Finsupp.single s 1 : K.Simplex 2 →₀ ℤ) = h s.vertex :=
  (Finsupp.linearCombination_single ℤ (1 : ℤ) s).trans (one_smul ℤ _)

/-- **All cochains arise**: every official cochain of degree two comes from exactly one alternating
function on triples of points that is zero on the triples that do not span a simplex. -/
theorem existsUnique_alternating (f : (K.simplicialChainComplex ℤ).X 2 →ₗ[ℤ] A) :
    ∃! h : (Fin 3 → V) → A,
      (∀ (a : Fin 3 → V) (i j : Fin 3), i ≠ j → h (a ∘ swap i j) = -h a) ∧
      (∀ a : Fin 3 → V, ¬ Function.Injective a → h a = 0) ∧
      (∀ a : Fin 3 → V, univ.image a ∉ K → h a = 0) ∧ cochain K h = f := by
  classical
  let c : K.Simplex 2 → A := fun s => f (Finsupp.single s 1 : K.Simplex 2 →₀ ℤ)
  have hcard : ∀ {a : Fin 3 → V}, Function.Injective a → (univ.image a).card = 2 + 1 := fun ha => by
    rw [card_image_of_injective _ ha, card_univ, Fintype.card_fin]
  let h : (Fin 3 → V) → A := fun a =>
    if ha : Function.Injective a ∧ univ.image a ∈ K then
      (Perm.sign (Tuple.sort a) : ℤ) • c ⟨univ.image a, ha.2, hcard ha.1⟩ else 0
  refine ⟨h, ⟨fun a i j hij => ?_, fun a ha => dif_neg fun h' => ha h'.1,
    fun a ha => dif_neg fun h' => ha h'.2, ?_⟩, ?_⟩
  · have himage : univ.image (a ∘ swap i j) = univ.image a := by
      rw [← image_image, image_univ_equiv]
    by_cases ha : Function.Injective a ∧ univ.image a ∈ K
    · have ha' : Function.Injective (a ∘ swap i j) ∧ univ.image (a ∘ swap i j) ∈ K :=
        ⟨ha.1.comp (swap i j).injective, himage ▸ ha.2⟩
      have hsort : Tuple.sort a = swap i j * Tuple.sort (a ∘ swap i j) :=
        Equiv.ext fun k => ha.1 (congrFun
          (Tuple.comp_perm_comp_sort_eq_comp_sort (f := a) (σ := swap i j)) k).symm
      change dite _ _ _ = - dite _ _ _
      rw [dif_pos ha, dif_pos ha', hsort, Perm.sign_mul, Perm.sign_swap hij]
      simp [himage]
    · have ha' : ¬ (Function.Injective (a ∘ swap i j) ∧ univ.image (a ∘ swap i j) ∈ K) := fun h' =>
        ha ⟨by simpa using h'.1.comp (swap i j).injective, himage ▸ h'.2⟩
      exact (dif_neg ha').trans ((congrArg Neg.neg (dif_neg ha)).trans neg_zero).symm
  · refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ((cochain_single h s).trans ?_)
    have hs : Function.Injective s.vertex ∧ univ.image s.vertex ∈ K :=
      ⟨s.vertex.injective, (image_vertex s).symm ▸ s.mem⟩
    refine (dif_pos hs).trans ?_
    rw [Tuple.sort_eq_refl_iff_monotone.2 s.vertex.monotone, Perm.sign_refl]
    exact (one_smul ℤ _).trans (congrArg c (Simplex.ext (image_vertex s)))
  · rintro h' ⟨hs, hd, hK, rfl⟩
    funext a
    by_cases ha : Function.Injective a ∧ univ.image a ∈ K
    · obtain ⟨s, hv, e⟩ := exists_vertex_comp_perm ha.1 ha.2
      have hc : c ⟨univ.image a, ha.2, hcard ha.1⟩ = h' s.vertex :=
        (congrArg c (Simplex.ext hv.symm)).trans (cochain_single h' s)
      refine Eq.trans ?_ (dif_pos ha).symm
      rw [hc, ← Perm.sign_symm, ← apply_comp_perm hs, ← e]
    · refine Eq.trans ?_ (dif_neg ha).symm
      by_cases hi : Function.Injective a
      exacts [hK a fun h => ha ⟨hi, h⟩, hd a hi]

end Published2.Links.TriangleCocycle
