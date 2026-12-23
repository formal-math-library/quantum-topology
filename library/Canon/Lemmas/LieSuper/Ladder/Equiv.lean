import Canon.LieSuper.DiagramTensor
import Canon.LieSuper.Classical
import Canon.Lemmas.LieSuper.Classical

/-!
# Transport along an isomorphism of Lie superalgebras

Let `e : L ≃ₗ[K] L'` be a linear equivalence that preserves the degrees and the brackets of two
Lie superalgebras `g` on `L` and `g'` on `L'`, and let `B` be a bilinear form on `L`. The form
`B'(x, y) = B(e⁻¹ x, e⁻¹ y)` on `L'` metrizes `g'` when `B` metrizes `g`, the tensors of the
diagrams are the same in corresponding homogeneous bases, and so are the characters of Vogel's
`Λ`. Simplicity and the property of being basic simple pass along isomorphisms, and every Lie
superalgebra has an isomorphic copy in every higher universe.

## Main definitions and results

* `LieSuperalgebraB.HomogeneousBasis.mapEquiv`: the image of a homogeneous basis.
* `LieSuperalgebraB.IsMetrized.of_linearEquiv`: the transported form metrizes.
* `LieSuperalgebraB.tensorCoeff_mapEquiv`, `LieSuperalgebraB.diagramTensor_mapEquiv`: the
  tensors in corresponding bases.
* `LieSuperalgebraB.vogelCharacter_comp_symm`: the characters agree.
* `LieSuperalgebraB.IsSimple.of_isIsomorphic`, `LieSuperalgebraB.IsBasicSimple.of_isIsomorphic`.
* `LieSuperalgebraB.ofLinearEquiv`: the structure carried to another module, and
  `LieSuperalgebraB.exists_isIsomorphic_ulift`: a copy in a higher universe.
-/

namespace LieSuperalgebraB

section Transport

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {L' : Type*} [AddCommGroup L'] [Module R L']
  {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}

/-- The inverse of a linear equivalence that preserves the degrees of two Lie superalgebras
preserves the degrees. -/
theorem symm_mem_part_of_linearEquiv (e : L ≃ₗ[R] L')
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i) (i : ZMod 2) (y : L')
    (hy : y ∈ g'.part i) : e.symm y ∈ g.part i := by
  have htop : e.symm y ∈ g.part 0 ⊔ g.part 1 := by
    rw [g.isCompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
  have hy' : e a + e b = y := by rw [← map_add, hab, LinearEquiv.apply_symm_apply]
  have hi : i = 0 ∨ i = 1 := by
    have key : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    exact key i
  rcases hi with rfl | rfl
  · have hb0 : e b = 0 := by
      refine g'.eq_zero_of_mem_part_zero_of_mem_part_one ?_ (hp 1 b hb)
      have hsub : e b = y - e a := by rw [← hy', add_sub_cancel_left]
      rw [hsub]
      exact Submodule.sub_mem _ hy (hp 0 a ha)
    have hb0' : b = 0 := (LinearEquiv.map_eq_zero_iff e).mp hb0
    rw [← hab, hb0', add_zero]
    exact ha
  · have ha0 : e a = 0 := by
      refine g'.eq_zero_of_mem_part_zero_of_mem_part_one (hp 0 a ha) ?_
      have hsub : e a = y - e b := by rw [← hy', add_sub_cancel_right]
      rw [hsub]
      exact Submodule.sub_mem _ hy (hp 1 b hb)
    have ha0' : a = 0 := (LinearEquiv.map_eq_zero_iff e).mp ha0
    rw [← hab, ha0', zero_add]
    exact hb

/-- The inverse of a linear equivalence that preserves the brackets of two Lie superalgebras
preserves the brackets. -/
theorem symm_bracket_of_linearEquiv (e : L ≃ₗ[R] L')
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)) (x y : L') :
    e.symm (g'.bracket x y) = g.bracket (e.symm x) (e.symm y) := by
  apply e.injective
  rw [hb, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The image of a homogeneous basis under a linear equivalence that preserves the degrees. -/
noncomputable def HomogeneousBasis.mapEquiv {ι : Type*} (b : g.HomogeneousBasis ι) (e : L ≃ₗ[R] L')
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i) : g'.HomogeneousBasis ι where
  basis := b.basis.map e
  degree := b.degree
  mem_part i := by
    rw [Module.Basis.map_apply]
    exact hp _ _ (b.mem_part i)

/-- The form `B'(x, y) = B(e⁻¹ x, e⁻¹ y)` metrizes `g'` when `B` metrizes `g` and the linear
equivalence `e` preserves the degrees and the brackets. -/
theorem IsMetrized.of_linearEquiv {B : LinearMap.BilinForm R L} (h : g.IsMetrized B)
    (e : L ≃ₗ[R] L') (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)) :
    g'.IsMetrized (B.comp (e.symm : L' →ₗ[R] L) (e.symm : L' →ₗ[R] L)) := by
  have hs := symm_mem_part_of_linearEquiv e hp
  refine ⟨h.nondegenerate.congr e, fun x hx y hy => ?_, fun i j x y hx hy => ?_,
    fun x y z => ?_⟩
  · exact h.even _ (hs 0 x hx) _ (hs 1 y hy)
  · exact h.supersymmetric i j _ _ (hs i x hx) (hs j y hy)
  · change B (e.symm (g'.bracket x y)) (e.symm z) = B (e.symm x) (e.symm (g'.bracket y z))
    rw [symm_bracket_of_linearEquiv e hb, symm_bracket_of_linearEquiv e hb, h.invariant]

/-- A form is its transport along a linear equivalence and back. -/
theorem comp_symm_comp (B : LinearMap.BilinForm R L) (e : L ≃ₗ[R] L') :
    (B.comp (e.symm : L' →ₗ[R] L) (e.symm : L' →ₗ[R] L)).comp
      (e.symm.symm : L →ₗ[R] L') (e.symm.symm : L →ₗ[R] L') = B := by
  ext x y
  change B (e.symm (e x)) (e.symm (e y)) = B x y
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Casimir coefficients of the transported form in the image of a basis are those of the
form in the basis. -/
theorem casimirMatrix_comp_symm_map (B : LinearMap.BilinForm R L) (w : Module.Basis ι R L)
    (e : L ≃ₗ[R] L') :
    casimirMatrix (B.comp (e.symm : L' →ₗ[R] L) (e.symm : L' →ₗ[R] L)) (w.map e) =
      casimirMatrix B w := by
  unfold casimirMatrix
  congr 1
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
    Module.Basis.map_apply, Module.Basis.map_apply]
  change B (e.symm (e (w i))) (e.symm (e (w j))) = B (w i) (w j)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The tensor of a diagram for `g'` with the transported form, in the image of a homogeneous
basis, is its tensor for `g` in the basis. -/
theorem tensorCoeff_mapEquiv (B : LinearMap.BilinForm R L) (b : g.HomogeneousBasis ι)
    (e : L ≃ₗ[R] L') (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)) {n m : ℕ}
    (D : Jacobi.Diagram (Fin n) (Fin m)) :
    g'.tensorCoeff (B.comp (e.symm : L' →ₗ[R] L) (e.symm : L' →ₗ[R] L)) (b.mapEquiv e hp) D =
      g.tensorCoeff B b D := by
  funext a
  unfold tensorCoeff
  have h1 : (b.mapEquiv e hp).basis = b.basis.map e := rfl
  have h2 : (b.mapEquiv e hp).degree = b.degree := rfl
  rw [h1, h2, casimirMatrix_comp_symm_map]
  congr 1
  funext i j k
  rw [Module.Basis.map_apply, Module.Basis.map_apply, Module.Basis.map_apply, ← hb]
  change -B (e.symm (e (g.bracket (b.basis i) (b.basis j)))) (e.symm (e (b.basis k))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end Transport

section Field

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {L' : Type*} [AddCommGroup L'] [Module K L']
  {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tensors of the diagrams for `g'` with the transported form, in the image of a homogeneous
basis, are those for `g` in the basis. -/
theorem diagramTensor_mapEquiv (k : Type*) [CommRing k] [Algebra k K]
    (B : LinearMap.BilinForm K L) (b : g.HomogeneousBasis ι)
    (e : L ≃ₗ[K] L') (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)) (m : ℕ) :
    g'.diagramTensor k (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L))
        (b.mapEquiv e hp) m =
      g.diagramTensor k B b m := by
  by_cases h : g.IsMetrized B
  · have h' := h.of_linearEquiv e hp hb
    unfold diagramTensor
    rw [dif_pos h, dif_pos h']
    refine LinearMap.ext fun x => ?_
    induction x using Jacobi.Space.induction_on with
    | h0 => rw [map_zero, map_zero]
    | hof n D =>
      rw [Jacobi.Space.lift_of, Jacobi.Space.lift_of]
      exact tensorCoeff_mapEquiv B b e hp hb D
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul c x hx => rw [map_smul, map_smul, hx]
  · have h' : ¬ g'.IsMetrized (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) := by
      intro h'
      have h2 := h'.of_linearEquiv e.symm (symm_mem_part_of_linearEquiv e hp)
        (symm_bracket_of_linearEquiv e hb)
      rw [comp_symm_comp] at h2
      exact h h2
    unfold diagramTensor
    rw [dif_neg h, dif_neg h']

/-- The tensors of the diagrams for `g'` with the transported form in a homogeneous basis are
those for `g` in the preimage of the basis. -/
theorem diagramTensor_mapEquiv_symm (k : Type*) [CommRing k] [Algebra k K]
    (B : LinearMap.BilinForm K L) (e : L ≃ₗ[K] L')
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y))
    (b' : g'.HomogeneousBasis ι) (m : ℕ) :
    g.diagramTensor k B (b'.mapEquiv e.symm (symm_mem_part_of_linearEquiv e hp)) m =
      g'.diagramTensor k (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) b' m := by
  have h := diagramTensor_mapEquiv k (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) b'
    e.symm (symm_mem_part_of_linearEquiv e hp) (symm_bracket_of_linearEquiv e hb) m
  rwa [comp_symm_comp] at h

/-- **The character is invariant under isomorphism.** If the linear equivalence `e` preserves the
degrees and the brackets of `g` and `g'`, the character of `g'` for the transported form
`B'(x, y) = B(e⁻¹ x, e⁻¹ y)` is the character of `g` for `B`. -/
theorem vogelCharacter_comp_symm [Algebra ℚ K] (B : LinearMap.BilinForm K L) (e : L ≃ₗ[K] L')
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)) (u : Jacobi.Lambda) :
    g'.vogelCharacter (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) u =
      g.vogelCharacter B u := by
  classical
  have hP : ∀ c : K,
      (∀ (d : ℕ) (b : g'.HomogeneousBasis (Fin d)) (m n : ℕ)
        (D : Jacobi.Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
        g'.diagramTensor ℚ (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) b m
            (Jacobi.Lambda.act (Fin m) u (Jacobi.Space.of ℚ n D)) =
          c • g'.diagramTensor ℚ (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) b m
            (Jacobi.Space.of ℚ n D)) ↔
      ∀ (d : ℕ) (b : g.HomogeneousBasis (Fin d)) (m n : ℕ)
        (D : Jacobi.Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
        g.diagramTensor ℚ B b m (Jacobi.Lambda.act (Fin m) u (Jacobi.Space.of ℚ n D)) =
          c • g.diagramTensor ℚ B b m (Jacobi.Space.of ℚ n D) := by
    intro c
    constructor
    · intro h d b m n D hD hn
      have h1 := h d (b.mapEquiv e hp) m n D hD hn
      rwa [diagramTensor_mapEquiv ℚ B b e hp hb m] at h1
    · intro h d b' m n D hD hn
      have h1 := h d (b'.mapEquiv e.symm (symm_mem_part_of_linearEquiv e hp)) m n D hD hn
      rwa [diagramTensor_mapEquiv_symm ℚ B e hp hb b' m] at h1
  have hM : g'.IsMetrized (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) ↔
      g.IsMetrized B := by
    constructor
    · intro h'
      have h2 := h'.of_linearEquiv e.symm (symm_mem_part_of_linearEquiv e hp)
        (symm_bracket_of_linearEquiv e hb)
      rwa [comp_symm_comp] at h2
    · intro h
      exact h.of_linearEquiv e hp hb
  unfold vogelCharacter
  by_cases hc : g.IsMetrized B ∧ ∃! c : K, ∀ (d : ℕ) (b : g.HomogeneousBasis (Fin d)) (m n : ℕ)
      (D : Jacobi.Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Jacobi.Lambda.act (Fin m) u (Jacobi.Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Jacobi.Space.of ℚ n D)
  · have hc' : g'.IsMetrized (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) ∧
        ∃! c : K, ∀ (d : ℕ) (b : g'.HomogeneousBasis (Fin d)) (m n : ℕ)
        (D : Jacobi.Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
        g'.diagramTensor ℚ (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) b m
            (Jacobi.Lambda.act (Fin m) u (Jacobi.Space.of ℚ n D)) =
          c • g'.diagramTensor ℚ (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) b m
            (Jacobi.Space.of ℚ n D) :=
      ⟨hM.mpr hc.1, (existsUnique_congr hP).mpr hc.2⟩
    rw [dif_pos hc, dif_pos hc']
    exact hc.2.unique ((hP _).mp hc'.2.choose_spec.1) hc.2.choose_spec.1
  · have hc' : ¬(g'.IsMetrized (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) ∧
        ∃! c : K, ∀ (d : ℕ) (b : g'.HomogeneousBasis (Fin d)) (m n : ℕ)
        (D : Jacobi.Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
        g'.diagramTensor ℚ (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) b m
            (Jacobi.Lambda.act (Fin m) u (Jacobi.Space.of ℚ n D)) =
          c • g'.diagramTensor ℚ (B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L)) b m
            (Jacobi.Space.of ℚ n D)) :=
      fun hc' => hc ⟨hM.mp hc'.1, (existsUnique_congr hP).mp hc'.2⟩
    rw [dif_neg hc, dif_neg hc']

end Field

section Simple

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {L' : Type*} [AddCommGroup L'] [Module R L']
  {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}

/-- The preimage of an ideal under a linear equivalence that preserves the degrees and the
brackets is an ideal. -/
theorem IsIdeal.comap_of_linearEquiv {I : Submodule R L'} (hI : g'.IsIdeal I) (e : L ≃ₗ[R] L')
    (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y)) :
    g.IsIdeal (I.comap (e : L →ₗ[R] L')) := by
  have hs := symm_mem_part_of_linearEquiv e hp
  refine ⟨fun x hx => ?_, fun x y hy => ?_⟩
  · obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp (hI.1 (Submodule.mem_comap.mp hx))
    have hx' : x = e.symm a + e.symm c := by
      rw [← map_add, hac, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hx']
    refine Submodule.add_mem_sup ⟨?_, hs 0 a ha.2⟩ ⟨?_, hs 1 c hc.2⟩
    · rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact ha.1
    · rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact hc.1
  · rw [Submodule.mem_comap, LinearEquiv.coe_coe, hb]
    exact hI.2 _ _ (Submodule.mem_comap.mp hy)

/-- A Lie superalgebra isomorphic to a simple one is simple. -/
theorem IsSimple.of_isIsomorphic (hs : g.IsSimple) (hiso : g.IsIsomorphic g') :
    g'.IsSimple := by
  obtain ⟨e, hp, hb⟩ := hiso
  obtain ⟨⟨x, y, hxy⟩, hI⟩ := hs
  refine ⟨⟨e x, e y, ?_⟩, fun I hIg => ?_⟩
  · rw [← hb]
    exact fun h0 => hxy ((LinearEquiv.map_eq_zero_iff e).mp h0)
  · rcases hI _ (hIg.comap_of_linearEquiv e hp hb) with h0 | h1
    · left
      rw [eq_bot_iff]
      intro z hz
      have hz' : e.symm z ∈ I.comap (e : L →ₗ[R] L') := by
        rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact hz
      rw [h0, Submodule.mem_bot] at hz'
      rw [Submodule.mem_bot]
      exact (LinearEquiv.map_eq_zero_iff e.symm).mp hz'
    · right
      rw [eq_top_iff]
      intro z _
      have hz' : e.symm z ∈ I.comap (e : L →ₗ[R] L') := by
        rw [h1]
        exact Submodule.mem_top
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hz'
      exact hz'

end Simple

section BasicSimple

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {L : Type*} [AddCommGroup L]
  [Module K L] {L' : Type*} [AddCommGroup L'] [Module K L']
  {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'}

/-- A Lie superalgebra isomorphic to a basic simple one is basic simple. -/
theorem IsBasicSimple.of_isIsomorphic (h : g.IsBasicSimple) (hiso : g.IsIsomorphic g') :
    g'.IsBasicSimple := by
  obtain ⟨hfin, hs, hfam⟩ := h
  obtain ⟨e, hp, hb⟩ := id hiso
  refine ⟨Module.Finite.equiv e, hs.of_isIsomorphic hiso, ?_⟩
  rcases hfam with h1 | ⟨m, n, hmn, h1⟩ | ⟨n, h1⟩ | ⟨m, n, h1⟩ | ⟨α, h0, h0', h1⟩ | h1 | h1
  · left
    rw [eq_bot_iff]
    intro z hz
    have hz' := symm_mem_part_of_linearEquiv e hp 1 z hz
    rw [h1, Submodule.mem_bot] at hz'
    rw [Submodule.mem_bot]
    exact (LinearEquiv.map_eq_zero_iff e.symm).mp hz'
  · exact Or.inr (Or.inl ⟨m, n, hmn, IsSubquotientOf.of_isIsomorphic h1 hiso⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n, IsSubquotientOf.of_isIsomorphic h1 hiso⟩))
  · obtain ⟨k, hk, h2⟩ := h1
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨m, n, k, hk, IsSubquotientOf.of_isIsomorphic h2 hiso⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨α, h0, h0', IsSubquotientOf.of_isIsomorphic h1 hiso⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (IsSubquotientOf.of_isIsomorphic h1 hiso))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (IsSubquotientOf.of_isIsomorphic h1 hiso))))))

end BasicSimple

section OfLinearEquiv

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {L' : Type*} [AddCommGroup L'] [Module R L']

/-- The Lie superalgebra structure carried to another module by a linear equivalence `e`: the
parts are the images of the parts and the bracket of `x` and `y` is `e [e⁻¹ x, e⁻¹ y]`. -/
def ofLinearEquiv (g : LieSuperalgebraB R L) (e : L ≃ₗ[R] L') : LieSuperalgebraB R L' where
  part i := (g.part i).map (e : L →ₗ[R] L')
  isCompl := (Submodule.orderIsoMapComap e).isCompl g.isCompl
  bracket := (g.bracket.compl₁₂ (e.symm : L' →ₗ[R] L) (e.symm : L' →ₗ[R] L)).compr₂
    (e : L →ₗ[R] L')
  bracket_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
    refine ⟨g.bracket a c, g.bracket_mem i j a c ha hc, ?_⟩
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  bracket_skew := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rw [g.bracket_skew i j a c ha hc, map_neg, map_smul]
  jacobi := by
    rintro i j k _ _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    have h := congrArg e (g.jacobi i j k a c d ha hc hd)
    rwa [map_add, map_add, map_smul, map_smul, map_smul, map_zero] at h

/-- The linear equivalence `e` preserves the degrees from `g` to the structure carried by
`e`. -/
theorem apply_mem_part_ofLinearEquiv (g : LieSuperalgebraB R L) (e : L ≃ₗ[R] L') (i : ZMod 2)
    (x : L) (hx : x ∈ g.part i) : e x ∈ (g.ofLinearEquiv e).part i :=
  ⟨x, hx, rfl⟩

/-- The linear equivalence `e` preserves the brackets from `g` to the structure carried by
`e`. -/
theorem apply_bracket_ofLinearEquiv (g : LieSuperalgebraB R L) (e : L ≃ₗ[R] L') (x y : L) :
    e (g.bracket x y) = (g.ofLinearEquiv e).bracket (e x) (e y) := by
  change e (g.bracket x y) = e (g.bracket (e.symm (e x)) (e.symm (e y)))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

universe u

/-- Every Lie superalgebra has an isomorphic copy on the lift of its module to any higher
universe. -/
theorem exists_isIsomorphic_ulift (g : LieSuperalgebraB R L) :
    ∃ (g' : LieSuperalgebraB R (ULift.{u} L)) (e : L ≃ₗ[R] ULift.{u} L),
      (∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i) ∧
        ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y) :=
  ⟨g.ofLinearEquiv ULift.moduleEquiv.symm, ULift.moduleEquiv.symm,
    g.apply_mem_part_ofLinearEquiv _, g.apply_bracket_ofLinearEquiv _⟩

end OfLinearEquiv

end LieSuperalgebraB
