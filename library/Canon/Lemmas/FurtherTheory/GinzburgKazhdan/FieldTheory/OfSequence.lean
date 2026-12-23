/-
The field theory of a sequence of Hamiltonian algebras that glue.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Sequence
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Theory
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.ThreeHoles

/-!
# The field theory of algebras that glue

Symmetric Hamiltonian algebras `A n` of `G^n`, for `n ≥ 1`, that glue through an involution of the
group, with `A 2` the cotangent bundle read through the involution at one leg, are the values on the
spheres with `n` holes of a field theory.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_isFieldTheory_of_gluing`: the field theory.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory BordismB RightComodule GarsideBaxter.MooreTachikawa
open HamiltonianAlgebra (isomorphic_iff)

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- The value of the sphere with three incoming circles, as an isomorphism. -/
theorem isPantsValue_iff {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}
    {W : HamiltonianAlgebra fun _ : Fin 3 ↦ G} : HamiltonianAlgebra.IsPantsValue Z W ↔
      W.Isomorphic ((Z threeIncoming).reindex threeCircles) := by
  unfold HamiltonianAlgebra.IsPantsValue HamiltonianAlgebra.IsIsomorphicAlong
  exact Iff.rfl

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

/-- The members of a sphere family are of finite type when those with legs are. -/
theorem SphereFamily.finiteType_value (D : SphereFamily G) (hμ : IsNormalizedIntegral μ)
    (hD : ∀ (α : Type) [Finite α] [Nonempty α], Algebra.FiniteType ℂ (D.value α).carrier)
    (α : Type) [Finite α] : Algebra.FiniteType ℂ (D.value α).carrier := by
  rcases isEmpty_or_nonempty α with h | h
  · have hp : IsJoinPairing () () (isEmptyElim : α → Unit ⊕ Unit) :=
      IsJoinPairing.of_injective (fun a ↦ isEmptyElim a) (fun a ↦ isEmptyElim a) (by simp)
    have := hD Unit
    have : Algebra.FiniteType ℂ (prod (D.value Unit) (D.value Unit)).carrier := finiteType_prod
    exact (D.glue _ _ _ hp).finiteType hμ (injective_pairs hp.injective)
  · exact hD α

/-- Symmetric algebras that glue through an involution, `A 2` being the cotangent bundle with one
leg read through it, give a field theory with `A 1`, `A 2` and `A 3` as the values of the spheres
with one, two and three incoming circles and `A 2` read through the involution as the value of the
cylinder. -/
theorem exists_isFieldTheory_of_gluing (hμ : IsNormalizedIntegral μ) (θ : GroupInvolution G)
    (A : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ G)
    (hA : ∀ n, 1 ≤ n → ∀ σ : Equiv.Perm (Fin n), (A n).Isomorphic ((A n).reindex σ))
    (hglue : ∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n),
      ∃ e, IsJoinPairing i j e ∧ IsTwistedReduction θ (prod (A m) (A n)) (fun _ : Unit ↦ Sum.inl i)
        (fun _ ↦ Sum.inr j) e (A (m + n - 2))) {u : Unit ⊕ Unit ≃ Fin 2}
    (hcyl : (twist θ ((A 2).reindex u) Sum.isRight).split.IsCotangent) :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
      HamiltonianAlgebra.IsFieldTheory Z False ∧
        ((∀ n, 1 ≤ n → Algebra.FiniteType ℂ (A n).carrier) →
          ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier) ∧
        HamiltonianAlgebra.IsCapValue Z ((A 1).reindex finOneEquiv.symm) ∧
        (twist θ ((A 2).reindex u) Sum.isRight).Isomorphic
          ((Z (𝟙 circle)).reindex cylinderEnds) ∧
        ((A 2).reindex u).Isomorphic ((Z twoIncoming).reindex tubeEnds) ∧
        HamiltonianAlgebra.IsPantsValue Z (A 3) := by
  obtain ⟨D, rfl, hD⟩ := exists_sphereFamily θ A hA hglue
  let F := D.surfaceFamily hμ
  have hF : ∀ (α : Type) [Finite α] (n : ℕ) (σ : α ≃ Fin n), 1 ≤ n →
      (F.value α 0).Isomorphic ((A n).reindex σ) := fun α _ n σ hn ↦
    isomorphic_trans (SphereFamily.surfaceFamily_value_zero hμ α) (hD α n σ hn)
  have hcyl' := isomorphic_twist D.involution (hF (Unit ⊕ Unit) 2 u (by norm_num)) Sum.isRight
  obtain ⟨Z, hZ, hfin, hval⟩ := F.exists_isFieldTheory hμ
    (isCotangent_split_of_isomorphic (isomorphic_symm hcyl') hcyl)
  refine ⟨Z, hZ, fun hfA M N f ↦ hfin (SphereFamily.finiteType_surfaceFamily hμ
    (D.finiteType_value hμ fun α _ _ ↦ ?_)) f, isCapValue_iff.2 ?_, ?_, ?_, isPantsValue_iff.2 ?_⟩
  · obtain ⟨e, -⟩ := isomorphic_iff.1 (isomorphic_symm (hD α _ (Finite.equivFin α) Nat.card_pos))
    exact Algebra.FiniteType.equiv (hfA _ Nat.card_pos) e
  · -- the disc out of the circle
    have := connectedSpace_cap
    let hV : Unique (ConnectedComponents cap.carrier) := Classical.choice (nonempty_unique _)
    have h := hval cap hV
      ((genus_reverse disc _).trans (genus_disc (default : ConnectedComponents cap.carrier))) capEnd
    exact isomorphic_trans (isomorphic_symm (hF Unit 1 finOneEquiv.symm le_rfl))
      (isomorphic_trans (isomorphic_symm (twist_of_eq_false _ _ fun _ ↦ rfl)) h)
  · -- the cylinder
    let hV : Unique (ConnectedComponents (cylinder circle).carrier) :=
      Equiv.unique ((_root_.Equiv.ofBijective _ (bijective_compIn_ofDiffeo
        (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (Manifold.Orientation.Preserves.id _))).symm.trans
          circleComponent.symm)
    have h := hval (cylinder circle) hV (genus_ofDiffeo (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
      (Manifold.Orientation.Preserves.id _) _) cylinderEnds
    rw [show Sum.isRight ∘ cylinderEnds = Sum.isRight from
      funext fun x ↦ by rcases x with u | u <;> rfl] at h
    exact isomorphic_trans (isomorphic_symm hcyl') h
  · -- the tube with both circles incoming
    obtain ⟨V, hV, hVf, hg⟩ := exists_rep_twoIncoming
    have h := hval V hV hg tubeEnds
    rw [hVf] at h
    exact isomorphic_trans (isomorphic_symm (hF (Unit ⊕ Unit) 2 u (by norm_num)))
      (isomorphic_trans (isomorphic_symm (twist_of_eq_false _ _ fun i ↦ by
        rcases i with _ | _ <;> rfl)) h)
  · -- the sphere with three incoming circles
    obtain ⟨V, hV, hVf, hg⟩ := exists_rep_threeIncoming
    have h := hval V hV hg threeCircles
    rw [hVf] at h
    refine isomorphic_trans (isomorphic_symm (isomorphic_trans
      (hF (Fin 3) 3 (Equiv.refl _) (by norm_num)) (reindex_refl _)))
      (isomorphic_trans (isomorphic_symm (twist_of_eq_false _ _ fun i ↦ ?_)) h)
    fin_cases i <;> rfl

end FurtherTheory.GinzburgKazhdan
