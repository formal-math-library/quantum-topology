/-
The two spaces of weight systems that come from simple Lie superalgebras agree.
-/
import Canon.Lemmas.Links2.Proofs.LieSuper.DirectSum
import Canon.Lemmas.Links2.Proofs.LieSuper.UniversalWeight
import Canon.Published2.LieSuper.OfLieAlgebra
import Canon.Published2.LieSuper.SimpleWeightSystems
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Weight systems of the simple Lie superalgebras in the two parts of the library

Both parts of the library have the space of the weight systems in degree `n` that come from the simple Lie
superalgebras and their direct sums.  The official members are linear functionals on the supercentre
of the enveloping superalgebra, composed with the universal weight system; the proofs take linear
functionals on the whole enveloping superalgebra, only the Lie superalgebras on the spaces `Kᵈ`, and
also the zero algebra.  The two spaces are equal.

## Main results

* `Published2.Links.SuperLie.map_simpleWeightSystems`: the two spaces of weight systems are equal.
* `Published2.Links.SuperLie.exists_algHom_universalWeightSystem`: isomorphic metrized Lie
  superalgebras have the same universal weight system.
* `Published2.Links.SuperLie.vectorProduct`: the Lie algebra of the vector product, which is simple
  and metrized over every field.
-/

noncomputable section

namespace Published2.Links.SuperLie

open _root_.LieSuper

section Naturality

variable {K L L' : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] [AddCommGroup L'] [Module K L'] [FiniteDimensional K L']
  {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'}
  {B : LinearMap.BilinForm K L} {B' : LinearMap.BilinForm K L'}

/-- An isomorphism of metrized Lie superalgebras carries the universal weight system of one to the
universal weight system of the other. -/
theorem exists_algHom_universalWeightSystem (h : g.IsMetrized B) (h' : g'.IsMetrized B')
    (e : L ≃ₗ[K] L') (hp : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → e x ∈ g'.part i)
    (hb : ∀ x y : L, e (g.bracket x y) = g'.bracket (e x) (e y))
    (hB : ∀ x y : L, B' (e x) (e y) = B x y) :
    ∃ f : UniversalEnveloping g →ₐ[K] UniversalEnveloping g', ∀ D,
      f (universalWeightSystem g B h D) = universalWeightSystem g' B' h' D := by
  obtain rfl : B' = B.comp (e.symm : L' →ₗ[K] L) (e.symm : L' →ₗ[K] L) := by
    ext x y
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, hB]
    simp
  let f : UniversalEnveloping g →ₐ[K] UniversalEnveloping g' :=
    UniversalEnveloping.lift (UniversalEnveloping.ι g' ∘ₗ (e : L →ₗ[K] L'))
      fun i j x y hx hy => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hb]
        rw [UniversalEnveloping.ι_mul_ι (hp i x hx) (hp j y hy)]
  refine ⟨f, fun D => ?_⟩
  have hw : ∀ a ∈ Classical.choose D.2 0, (Classical.choose D.2 0).count a = 2 := fun a ha => by
    simpa using (Classical.choose_spec D.2).1 0 a ha
  set w := Classical.choose D.2 0
  let b := g.finiteHomogeneousBasis
  let G : Jacobi.Diagram (Fin 0) (Fin w.length) := (Jacobi.chordTangle w hw).graph
  have hG : ∀ i j : Fin w.length, G.pair (Sum.inr i) = Sum.inr j → w.get j = w.get i :=
    fun i j hij => ((Jacobi.chordPartner_spec hw i j).1 (Sum.inr_injective hij)).2
  show f (universalWeightSystem.codeWeight g B h.nondegenerate w) =
    universalWeightSystem.codeWeight g' _ h'.nondegenerate w
  rw [← sum_tensorCoeff_smul_prod_eq_codeWeight h b w hw G hG,
    ← sum_tensorCoeff_smul_prod_eq_codeWeight h' (b.mapEquiv e hp) w hw G hG,
    LieSuperalgebraB.tensorCoeff_mapEquiv B b e hp hb, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_list_prod, List.map_ofFn]
  refine congrArg _ (congrArg List.prod (congrArg List.ofFn (funext fun k => ?_)))
  exact UniversalEnveloping.lift_ι _ _ _

end Naturality

section VectorProduct

open Matrix

variable (K : Type*) [Field K]

/-- The Lie algebra of the vector product on `K³`, as a Lie superalgebra. -/
def vectorProduct : LieSuperalgebraB K (Fin 3 → K) :=
  letI : LieRing (Fin 3 → K) := Cross.lieRing
  letI : LieAlgebra K (Fin 3 → K) := { lie_smul := fun c x y => map_smul (crossProduct x) c y }
  Published2.LieSuper.ofLieAlgebra K (Fin 3 → K)

/-- The bracket of the Lie algebra of the vector product. -/
theorem vectorProduct_bracket (x y : Fin 3 → K) : (vectorProduct K).bracket x y = x ⨯₃ y :=
  rfl

/-- The vector product makes `K³` a simple Lie superalgebra. -/
theorem vectorProduct_isSimple : (vectorProduct K).IsSimple := by
  refine ⟨⟨![1, 0, 0], ![0, 1, 0], fun h => ?_⟩, fun I hI => or_iff_not_imp_left.2 fun hne => ?_⟩
  · rw [vectorProduct_bracket] at h
    simpa [cross_apply] using congrFun h 2
  have key : ∀ v ∈ I, ∀ i j : Fin 3, i ≠ j → v j ≠ 0 → Pi.single i 1 ∈ I := by
    intro v hv i j hij hj
    have h1 := hI.2 (Pi.single j 1) _ (hI.2 (Pi.single i 1) v hv)
    rw [vectorProduct_bracket, vectorProduct_bracket] at h1
    have h2 : crossProduct (Pi.single j 1) (crossProduct (Pi.single i 1) v) =
        v j • (Pi.single i 1 : Fin 3 → K) := by
      ext k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cross_apply]
    exact (I.smul_mem_iff hj).1 (h2 ▸ h1)
  obtain ⟨v, hv, hv0⟩ := I.ne_bot_iff.1 hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  have hall : ∀ l : Fin 3, Pi.single l (1 : K) ∈ I := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · obtain ⟨i, hi⟩ := exists_ne l
      exact key _ (key v hv i l hi hj) l i hi.symm (by simp)
    · exact key v hv l j hl hj
  refine eq_top_iff.2 fun w _ => ?_
  rw [← Finset.univ_sum_single w]
  refine I.sum_mem fun l _ => ?_
  have h := I.smul_mem (w l) (hall l)
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at h

/-- The Lie algebra of the vector product is a sum of one simple Lie superalgebra. -/
theorem vectorProduct_isDirectSumOfSimple : (vectorProduct K).IsDirectSumOfSimple :=
  ⟨0, fun _ => Fin 3 → K, inferInstance, inferInstance, fun _ => vectorProduct K,
    fun _ => vectorProduct_isSimple K, (LinearEquiv.funUnique (Fin 1) K _).symm,
    fun _ _ hx _ _ => hx, fun _ _ => rfl⟩

/-- The scalar product metrizes the Lie algebra of the vector product. -/
theorem vectorProduct_isMetrized : (vectorProduct K).IsMetrized (Matrix.toBilin' 1) := by
  have happ : ∀ x y : Fin 3 → K, Matrix.toBilin' (1 : Matrix (Fin 3) (Fin 3) K) x y = x ⬝ᵥ y :=
    fun x y => by rw [Matrix.toBilin'_apply', Matrix.one_mulVec]
  refine ⟨LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp), ?_, ?_, ?_⟩
  · intro x _ y hy
    obtain rfl : y = 0 := hy
    simp
  · intro i j x y hx hy
    by_cases hi : i = 0
    · subst hi
      simp [happ, dotProduct_comm]
    · obtain rfl : x = 0 := by
        have hx' : x ∈ (if i = 0 then ⊤ else ⊥ : Submodule K (Fin 3 → K)) := hx
        rwa [if_neg hi, Submodule.mem_bot] at hx'
      simp
  · intro x y z
    rw [happ, happ, vectorProduct_bracket, vectorProduct_bracket, triple_product_permutation,
      triple_product_permutation, dotProduct_comm]

end VectorProduct

universe u

variable {K : Type u} [Field K] [CharZero K]

/-- A metrized Lie superalgebra that is simple or a direct sum of simple ones gives a member of the
space of the proofs. -/
theorem comp_otherEquiv_mem {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (h : g.IsMetrized B)
    (hs : g.IsDirectSumOfSimple) (ξ : superCenter (UniversalEnveloping.part g) →ₗ[K] K) (n : ℕ) :
    (fun D => ξ (universalWeightSystem g B h (ChordDiagram.OnCircles.ofOther D))) ∈
      Canon.FiniteType.simpleLieWeightSystems K n := by
  let e := (Module.finBasis K L).equivFun
  let g' : Canon.FiniteType.LieSuperalgebra K (Fin (Module.finrank K L) → K) :=
    (equiv K _).symm (g.ofLinearEquiv e)
  have hp := g.apply_mem_part_ofLinearEquiv e
  have hb := g.apply_bracket_ofLinearEquiv e
  have hp' := LieSuperalgebraB.symm_mem_part_of_linearEquiv e hp
  have hb' := LieSuperalgebraB.symm_bracket_of_linearEquiv e hb
  have h' := h.of_linearEquiv e hp hb
  have hm : g'.IsMetric _ := isMetric_iff.2 h'
  obtain ⟨f, hf⟩ := exists_algHom_universalWeightSystem h' h e.symm hp' hb' fun x y => rfl
  obtain ⟨ξ', hξ⟩ := LinearMap.exists_extend ξ
  obtain ⟨k, V, _, _, s, hs, e', hp₁, hb₁⟩ := hs
  refine Submodule.subset_span ⟨_, g', _, hm, isDirectSumOfSimple_of_isIsomorphic s hs
    ⟨e.symm.trans e', fun i x hx => hp₁ i _ (hp' i x hx), fun x y => ?_⟩,
    ξ' ∘ₗ f.toLinearMap ∘ₗ (envelopingEquiv g').toLinearMap, funext fun D => ?_⟩
  · exact (congrArg e' (hb' x y)).trans (hb₁ _ _)
  · have h1 := (hf (ChordDiagram.OnCircles.ofOther D)).symm.trans
      (congrArg f (coe_universalWeightSystem_ofOther hm D))
    exact (LinearMap.congr_fun hξ _).symm.trans (congrArg ξ' h1)

/-- The universal weight system of the proofs takes the value `1` at the diagram without chords. -/
theorem universalLieWeightSystem_zero {L : Type*} [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] {g : Canon.FiniteType.LieSuperalgebra K L}
    {B : LinearMap.BilinForm K L} (hB : g.IsMetric B)
    (D : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle 0) :
    Canon.FiniteType.universalLieWeightSystem hB 0 D = 1 := by
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  change g.envelopingWordValue B (v.word (Sum.inl 0)).get = 1
  match v.word (Sum.inl 0) with
  | [] =>
    simp [Canon.FiniteType.LieSuperalgebra.envelopingWordValue, Canon.FiniteType.crossingSign,
      Canon.FiniteType.chordCrossings, Canon.FiniteType.chordEnds]

/-- The zero algebra gives the zero function on the diagrams with chords. -/
theorem universalLieWeightSystem_of_subsingleton {L : Type*} [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] [Subsingleton L] {g : Canon.FiniteType.LieSuperalgebra K L}
    {B : LinearMap.BilinForm K L} (hB : g.IsMetric B) {n : ℕ} (hn : n ≠ 0)
    (D : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle n) :
    Canon.FiniteType.universalLieWeightSystem hB n D = 0 := by
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  change g.envelopingWordValue B (v.word (Sum.inl 0)).get = 0
  have hv : v.word (Sum.inl 0) ≠ [] := fun h0 => by
    have h1 := v.count_eq_two ⟨0, Nat.pos_of_ne_zero hn⟩
    rw [Fintype.sum_sum_type] at h1
    simp [h0] at h1
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [List.prod_eq_zero (List.mem_ofFn.2 ⟨⟨0, List.length_pos_of_ne_nil hv⟩, ?_⟩), smul_zero]
  rw [Subsingleton.elim (g.toSuperGrading.homogeneousBasis _) 0, map_zero]

/-- **The weight systems of the simple Lie superalgebras agree**: in every degree `n` and over every
field of characteristic zero, the space `Canon.FiniteType.simpleLieWeightSystems` consists of the
functions of the official space `Published2.LieSuper.simpleWeightSystems`, read on the chord
diagrams of the proofs. -/
theorem map_simpleWeightSystems (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    (Published2.LieSuper.simpleWeightSystems K n).map
        (LinearMap.funLeft K K (ChordDiagram.otherEquiv 1 n)) =
      Canon.FiniteType.simpleLieWeightSystems K n := by
  refine le_antisymm ?_ ?_
  · rw [Published2.LieSuper.simpleWeightSystems, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨L, _, _, _, g, B, h, ξ, hs, rfl⟩, rfl⟩
    exact comp_otherEquiv_mem h hs ξ n
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨d, g, B, hB, hs, φ, rfl⟩
    rcases subsingleton_or_nontrivial (Fin d → K) with hd | hd
    · rcases eq_or_ne n 0 with rfl | hn
      · let g₀ : Canon.FiniteType.LieSuperalgebra K (Fin 3 → K) :=
          (equiv K _).symm (vectorProduct K)
        have h₀ : g₀.IsMetric _ := isMetric_iff.2 (vectorProduct_isMetrized K)
        let ε : UniversalEnveloping (vectorProduct K) →ₐ[K] K :=
          UniversalEnveloping.lift 0 fun i j x y _ _ => by simp
        refine ⟨_, Submodule.subset_span ⟨Fin 3 → K, inferInstance, inferInstance, inferInstance,
          vectorProduct K, _, vectorProduct_isMetrized K,
          φ 1 • ε.toLinearMap ∘ₗ Submodule.subtype _, vectorProduct_isDirectSumOfSimple K, rfl⟩,
          funext fun D => ?_⟩
        have h1 := coe_universalWeightSystem_ofOther h₀ D
        rw [universalLieWeightSystem_zero, map_one (envelopingEquiv g₀)] at h1
        rw [universalLieWeightSystem_zero]
        exact (congrArg (fun u => φ 1 * ε u) h1).trans
          ((congrArg (φ 1 * ·) (map_one ε)).trans (mul_one _))
      · have h0 : (fun D => φ (Canon.FiniteType.universalLieWeightSystem hB n D)) = 0 :=
          funext fun D => by
            rw [universalLieWeightSystem_of_subsingleton hB hn, map_zero, Pi.zero_apply]
        rw [h0]
        exact Submodule.zero_mem _
    · let ξ : superCenter (UniversalEnveloping.part (toOfficial g)) →ₗ[K] K :=
        φ ∘ₗ (envelopingEquiv g).symm.toLinearMap ∘ₗ Submodule.subtype _
      refine ⟨_, Submodule.subset_span ⟨Fin d → K, inferInstance, inferInstance, inferInstance,
        toOfficial g, B, isMetric_iff.1 hB, ξ, (isDirectSumOfSimple_iff g).2 ⟨hs, hd⟩, rfl⟩,
        funext fun D => ?_⟩
      have h1 := coe_universalWeightSystem_ofOther hB D
      exact congrArg φ ((AlgEquiv.symm_apply_eq _).2 h1)

end Published2.Links.SuperLie

end
