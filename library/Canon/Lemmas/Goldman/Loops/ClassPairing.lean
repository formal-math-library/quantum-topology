/-
Goldman's bracket on the free abelian group of free homotopy classes of loops.
-/
import Canon.Lemmas.Goldman.Loops.GenericPairs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The bracket of free homotopy classes

Every pair of classes has a generic pair of representatives, whose bracket defines a bilinear map
on the free abelian group on the classes.  Where the bracket of generic pairs only depends on the
classes this map is alternating, and on a connected surface without boundary it satisfies the
Jacobi identity: for three classes one takes a diagram that also has curves in all the classes
occurring in their brackets.

* `Goldman.curveClass α`: the class of a closed curve.
* `Goldman.HasWellDefinedBracket o`: generic pairs in the same classes have the same bracket.
* `Goldman.classPairing o`: the bilinear bracket.
* `Goldman.classPairing_jacobi_of_connected`: the Jacobi identity.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

section Pairing

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The free homotopy class of a smooth closed curve. -/
def curveClass (α : C^∞⟮𝓡 1, Circle; J, S⟯) : FreeLoopClass S :=
  FreeLoopClass.mk ⟨α, α.contMDiff.continuous⟩

variable [IsManifold J ∞ S] [T2Space S]

/-- Finitely many classes are the classes of the curves of a diagram. -/
theorem exists_isDiagram_curveClass (o : Manifold.Orientation J S) {k : ℕ}
    (x : Fin k → FreeLoopClass S) :
    ∃ c : Fin k → C^∞⟮𝓡 1, Circle; J, S⟯, IsDiagram J (fun i => circleCurve (c i)) ∧
      ∀ i, curveClass (c i) = x i := by
  have hx : ∀ i, ∃ γ : C(Circle, S), FreeLoopClass.mk γ = x i := fun i => Quotient.exists_rep (x i)
  choose γ hγ using hx
  obtain ⟨c, hc, hhom⟩ := exists_isDiagram_homotopic o γ
  exact ⟨c, hc, fun i => (Quotient.sound (hhom i)).trans (hγ i)⟩

/-- **Every pair of classes has a generic pair of representatives.** -/
theorem exists_isGenericPair (o : Manifold.Orientation J S) (a b : FreeLoopClass S) :
    ∃ α β : C^∞⟮𝓡 1, Circle; J, S⟯, IsGenericPair α β ∧ curveClass α = a ∧ curveClass β = b := by
  obtain ⟨c, hc, hcls⟩ := exists_isDiagram_curveClass o ![a, b]
  exact ⟨c 0, c 1, hc.isGenericPair Fin.zero_ne_one, hcls 0, hcls 1⟩

/-- Generic pairs in the same classes have the same bracket. -/
def HasWellDefinedBracket (o : Manifold.Orientation J S) : Prop :=
  ∀ α β α' β' : C^∞⟮𝓡 1, Circle; J, S⟯, IsGenericPair α β → IsGenericPair α' β' →
    curveClass α = curveClass α' → curveClass β = curveClass β' →
      loopBracket o α β = loopBracket o α' β'

/-- The bracket of two classes: that of a generic pair of representatives. -/
def pairBracket (o : Manifold.Orientation J S) (a b : FreeLoopClass S) : FreeLoopClass S →₀ ℤ :=
  loopBracket o (exists_isGenericPair o a b).choose
    (exists_isGenericPair o a b).choose_spec.choose

/-- **The bilinear bracket** on the free abelian group on the classes. -/
def classPairing (o : Manifold.Orientation J S) :
    (FreeLoopClass S →₀ ℤ) →ₗ[ℤ] (FreeLoopClass S →₀ ℤ) →ₗ[ℤ] (FreeLoopClass S →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun a => Finsupp.linearCombination ℤ (pairBracket o a)

/-- The bilinear bracket on the classes themselves. -/
theorem classPairing_single (o : Manifold.Orientation J S) (a b : FreeLoopClass S) :
    classPairing o (Finsupp.single a 1) (Finsupp.single b 1) = pairBracket o a b := by
  simp [classPairing]

variable {o : Manifold.Orientation J S}

/-- On a generic pair the bilinear bracket is Goldman's bracket. -/
theorem HasWellDefinedBracket.classPairing_eq (ho : HasWellDefinedBracket o)
    {α β : C^∞⟮𝓡 1, Circle; J, S⟯} (h : IsGenericPair α β) :
    classPairing o (Finsupp.single (curveClass α) 1) (Finsupp.single (curveClass β) 1) =
      loopBracket o α β := by
  rw [classPairing_single, pairBracket]
  obtain ⟨hg, ha, hb⟩ :=
    (exists_isGenericPair o (curveClass α) (curveClass β)).choose_spec.choose_spec
  exact ho _ _ _ _ hg h ha hb

/-- The bilinear bracket is alternating. -/
theorem HasWellDefinedBracket.classPairing_self (ho : HasWellDefinedBracket o)
    (u : FreeLoopClass S →₀ ℤ) : classPairing o u u = 0 := by
  have h : classPairing o + (classPairing o).flip = 0 := by
    refine Finsupp.lhom_ext fun a i => Finsupp.lhom_ext fun b j => ?_
    obtain ⟨α, β, hαβ, rfl, rfl⟩ := exists_isGenericPair o a b
    rw [← Finsupp.smul_single_one (curveClass α) i, ← Finsupp.smul_single_one (curveClass β) j]
    simp only [map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply,
      LinearMap.zero_apply]
    rw [ho.classPairing_eq hαβ, ho.classPairing_eq hαβ.symm, loopBracket_swap o α β,
      add_neg_cancel, smul_zero, smul_zero]
  have h2 : classPairing o u u + classPairing o u u = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun h u) u
  ext x
  have h3 := DFunLike.congr_fun h2 x
  simp only [Finsupp.add_apply, Finsupp.zero_apply] at h3
  simp only [Finsupp.zero_apply]
  omega

/-- It is enough to check the Jacobi identity on classes. -/
theorem classPairing_jacobi_of_single (o : Manifold.Orientation J S)
    (h : ∀ a b c : FreeLoopClass S,
      classPairing o (.single a 1) (classPairing o (.single b 1) (.single c 1)) +
          classPairing o (.single b 1) (classPairing o (.single c 1) (.single a 1)) +
            classPairing o (.single c 1) (classPairing o (.single a 1) (.single b 1)) = 0)
    (u v w : FreeLoopClass S →₀ ℤ) :
    classPairing o u (classPairing o v w) + classPairing o v (classPairing o w u) +
      classPairing o w (classPairing o u v) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply]
    rw [← sub_eq_zero_of_eq (hp.trans hq.symm)]
    linear_combination (norm := abel) (2 : ℤ) • hq
  | single a i =>
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply]
    rw [← sub_eq_zero_of_eq (hp.trans hq.symm)]
    linear_combination (norm := abel) (2 : ℤ) • hq
  | single b j =>
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply]
    rw [← sub_eq_zero_of_eq (hp.trans hq.symm)]
    linear_combination (norm := abel) (2 : ℤ) • hq
  | single c l =>
    rw [← Finsupp.smul_single_one a i, ← Finsupp.smul_single_one b j,
      ← Finsupp.smul_single_one c l]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [show l * j * i = i * (j * l) by ring, show i * l * j = i * (j * l) by ring,
      show j * i * l = i * (j * l) by ring, ← smul_add, ← smul_add, h a b c, smul_zero]

end Pairing

section Connected

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S]

/-- On a connected surface without boundary the bracket of generic pairs depends only on the
classes. -/
theorem hasWellDefinedBracket_of_connected (o : Manifold.Orientation (𝓡 2) S) :
    HasWellDefinedBracket o := fun _ _ _ _ h h' hα hβ =>
  loopBracket_eq_of_isGenericPair o h h' hα hβ

/-- **The Jacobi identity on a connected surface without boundary.** -/
theorem classPairing_jacobi_of_connected (o : Manifold.Orientation (𝓡 2) S)
    (u v w : FreeLoopClass S →₀ ℤ) :
    classPairing o u (classPairing o v w) + classPairing o v (classPairing o w u) +
      classPairing o w (classPairing o u v) = 0 := by
  classical
  refine classPairing_jacobi_of_single o (fun a b c => ?_) u v w
  have ho := hasWellDefinedBracket_of_connected o
  set X : Finset (FreeLoopClass S) :=
    (classPairing o (.single b 1) (.single c 1)).support ∪
      ((classPairing o (.single c 1) (.single a 1)).support ∪
        (classPairing o (.single a 1) (.single b 1)).support) with hX
  let f : Fin (3 + X.card) → FreeLoopClass S :=
    Fin.append ![a, b, c] fun i => (X.equivFin.symm i : FreeLoopClass S)
  obtain ⟨g, hg, hgf⟩ := exists_isDiagram_curveClass o f
  set i₀ : Fin (3 + X.card) := Fin.castAdd X.card 0 with hi₀
  set i₁ : Fin (3 + X.card) := Fin.castAdd X.card 1 with hi₁
  set i₂ : Fin (3 + X.card) := Fin.castAdd X.card 2 with hi₂
  have ha : curveClass (g i₀) = a := (hgf i₀).trans (Fin.append_left _ _ 0)
  have hb : curveClass (g i₁) = b := (hgf i₁).trans (Fin.append_left _ _ 1)
  have hc : curveClass (g i₂) = c := (hgf i₂).trans (Fin.append_left _ _ 2)
  have h01 : i₀ ≠ i₁ := by simp [hi₀, hi₁, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [hi₁, hi₂, Fin.ext_iff]
  have h20 : i₂ ≠ i₀ := by simp [hi₂, hi₀, Fin.ext_iff]
  -- the bracket with a class of the diagram, on sums of classes of the diagram
  have key : ∀ (i : Fin 3) (z : FreeLoopClass S →₀ ℤ), z.support ⊆ X →
      classPairing o (.single (curveClass (g (Fin.castAdd X.card i))) 1) z =
        -bracketWith o (g (Fin.castAdd X.card i)) z := by
    intro i z hz
    have hsingle : ∀ x ∈ X,
        classPairing o (.single (curveClass (g (Fin.castAdd X.card i))) 1) (.single x 1) =
          -bracketWith o (g (Fin.castAdd X.card i)) (.single x 1) := by
      intro x hx
      set m : Fin (3 + X.card) := Fin.natAdd 3 (X.equivFin ⟨x, hx⟩) with hm
      have hmx : curveClass (g m) = x := by
        rw [hgf m, hm]
        simp [f, Fin.append_right]
      have hne : Fin.castAdd X.card i ≠ m := by
        intro e
        have e' := congrArg Fin.val e
        simp [hm] at e'
        omega
      rw [← hmx, ho.classPairing_eq (hg.isGenericPair hne), loopBracket_swap o (g m),
        bracketWith, Finsupp.linearCombination_single, one_smul, curveClass,
        classBracket_mk_eq_loopBracket o (hg.circleVelocity_ne_zero _)
          (hg.areTransverse hne.symm)]
    conv_lhs => rw [← Finsupp.sum_single z]
    conv_rhs => rw [← Finsupp.sum_single z]
    rw [Finsupp.sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finsupp.smul_single_one x (z x), map_smul, map_smul, hsingle x (hz hx), smul_neg]
  have hbc : classPairing o (.single b 1) (.single c 1) = loopBracket o (g i₁) (g i₂) := by
    rw [← hb, ← hc, ho.classPairing_eq (hg.isGenericPair h12)]
  have hca : classPairing o (.single c 1) (.single a 1) = loopBracket o (g i₂) (g i₀) := by
    rw [← hc, ← ha, ho.classPairing_eq (hg.isGenericPair h20)]
  have hab : classPairing o (.single a 1) (.single b 1) = loopBracket o (g i₀) (g i₁) := by
    rw [← ha, ← hb, ho.classPairing_eq (hg.isGenericPair h01)]
  have e1 := key 0 _ (Finset.subset_union_left (s₁ := (classPairing o (.single b 1) (.single c 1)).support))
  have e2 := key 1 _ ((Finset.subset_union_left.trans Finset.subset_union_right :
    (classPairing o (.single c 1) (.single a 1)).support ⊆ X))
  have e3 := key 2 _ ((Finset.subset_union_right.trans Finset.subset_union_right :
    (classPairing o (.single a 1) (.single b 1)).support ⊆ X))
  rw [← hi₀, ha] at e1
  rw [← hi₁, hb] at e2
  rw [← hi₂, hc] at e3
  rw [e1, e2, e3, hbc, hca, hab, ← neg_add, ← neg_add, neg_eq_zero]
  refine bracketWith_jacobi o (hg.circleVelocity_ne_zero i₀) (hg.circleVelocity_ne_zero i₁)
    (hg.circleVelocity_ne_zero i₂) (hg.areTransverse h01) (hg.areTransverse h12)
    (hg.areTransverse h20) fun s t r hst htr => ?_
  rcases hg.eq_or_eq_circle hst (hst.trans htr) with h | h | h
  · exact h01 h.1
  · exact h20 h.1.symm
  · exact h12 h.1

end Connected

end Goldman

end
