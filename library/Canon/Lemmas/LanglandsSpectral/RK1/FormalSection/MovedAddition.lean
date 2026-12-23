import Canon.Lemmas.LanglandsSpectral.RK1.FormalSection.MovedPoints
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorAssociative

/-!
# Moving is adding the moved zero

On a torsor over `A × V` with an addition, `A` an abelian variety, the point moved from `g` along
a field of an invariant frame is the sum of `g` and the point moved from zero: the difference of
the two is a function on `Spec k[ε] × A × V`, so it does not depend on the point of `A`.

## Main results

* `LanglandsSpectral.IsMovedPoint.eq_add`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open DerivedGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj DualNumber

namespace LanglandsSpectral

open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {F : InvariantFrame A}
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {a : FrameDerivative F E.characterLine}
  {i : Fin F.rank} {e₀ : V ⟶ E.tot}

/-- A point moved from zero lies over the parameter. -/
theorem IsMovedPoint.proj_snd_zero {Y : Over (Spec (CommRingCat.of k))} {τ : Y ⟶ dualSpec k}
    {v : Y ⟶ V} {q : Y ⟶ E.tot} (hq : IsMovedPoint F a i τ (v ≫ e₀) q)
    (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V)) :
    q ≫ E.proj = lift (τ ≫ (F.tangent i).1) v := by
  rw [hq.proj, Category.assoc, he₀, tangentTranslate]
  simp [MonObj.comp_one]

variable [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A]

/-- **Moving is adding the moved zero.** -/
theorem IsMovedPoint.eq_add (Φ : E.Addition e₀) (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
    {Y : Over (Spec (CommRingCat.of k))} {τ : Y ⟶ dualSpec k} {g p q : Y ⟶ E.tot}
    (hp : IsMovedPoint F a i τ g p) (hq : IsMovedPoint F a i τ ((g ≫ E.proj ≫ snd A V) ≫ e₀) q)
    (h : g ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V) : p = Φ.add g q h := by
  let W := dualSpec k ⊗ E.tot
  let z₀ : W ⟶ E.tot := (snd (dualSpec k) E.tot ≫ E.proj ≫ snd A V) ≫ e₀
  obtain ⟨P₀, hP₀, -⟩ := existsUnique_movedPoint F a i (fst _ _ : W ⟶ _) (snd _ _)
  obtain ⟨Q₀, hQ₀, -⟩ := existsUnique_movedPoint F a i (fst _ _ : W ⟶ _) z₀
  have h₀ : snd (dualSpec k) E.tot ≫ E.proj ≫ snd A V = Q₀ ≫ E.proj ≫ snd A V := by
    rw [← Category.assoc Q₀, hQ₀.proj_snd_zero he₀, lift_snd]
  have hsum : Φ.add (snd _ _) Q₀ h₀ ≫ E.proj = P₀ ≫ E.proj := by
    rw [Φ.add_proj, hP₀.proj, ← Category.assoc Q₀, hQ₀.proj_snd_zero he₀, lift_fst]
    simp [tangentTranslate]
  let d : W ⟶ multiplicativeGroup k := E.fibreQuotient _ _ hsum
  obtain ⟨U, hU, hσ⟩ := E.exists_sectionCover
  obtain ⟨c, hc, -⟩ := existsUnique_descend (dualSpec k ◁ E.proj)
    (U := fun y => (snd (dualSpec k) (A ⊗ V)).left ⁻¹ᵁ U y)
    (hU.comap (snd (dualSpec k) (A ⊗ V)).left.base.hom) (fun y => by
      obtain ⟨σ, hσ⟩ := hσ y
      let O := (snd (dualSpec k) (A ⊗ V)).left ⁻¹ᵁ U y
      obtain ⟨o, ho, -⟩ := openOver_lift (U y) (openι O ≫ snd _ _) (by
        rintro _ ⟨z, rfl⟩
        exact (Scheme.Opens.ι_preimage_self O).ge (Set.mem_univ z))
      refine ⟨lift (openι O ≫ fst _ _) (o ≫ σ), ?_⟩
      rw [lift_whiskerLeft, Category.assoc, hσ, ho, ← comp_lift, lift_fst_snd, Category.comp_id])
    d fun Z x y hxy => by
      have hτ : x ≫ fst _ _ = y ≫ fst _ _ := by simpa using congrArg (· ≫ fst _ _) hxy
      have hπ : (x ≫ snd _ _) ≫ E.proj = (y ≫ snd _ _) ≫ E.proj := by
        simpa using congrArg (· ≫ snd _ _) hxy
      obtain ⟨g', hg', -⟩ := E.existsUnique_act _ _ hπ
      have hP : lift (x ≫ P₀) g' ≫ E.act = y ≫ P₀ := by
        have h₁ := (hP₀.comp x).act g'
        rw [hg', hτ] at h₁
        exact h₁.unique (hP₀.comp y)
      have hQ : x ≫ Q₀ = y ≫ Q₀ := by
        have hz : x ≫ z₀ = y ≫ z₀ := by
          simp only [z₀, ← Category.assoc] at hπ ⊢
          rw [hπ]
        have h₁ := hQ₀.comp x
        rw [hτ, hz] at h₁
        exact h₁.unique (hQ₀.comp y)
      refine (E.comp_fibreQuotient x _ _ hsum).trans (Eq.trans ?_
        (E.comp_fibreQuotient y _ _ hsum).symm)
      refine E.eq_fibreQuotient _ ?_
      have hxs : x ≫ Φ.add (snd _ _) Q₀ h₀ = Φ.add (x ≫ snd _ _) (x ≫ Q₀)
          (by simp only [Category.assoc, h₀]) := Φ.comp_add x _ _ h₀
      have hys : y ≫ Φ.add (snd _ _) Q₀ h₀ = lift (x ≫ Φ.add (snd _ _) Q₀ h₀) g' ≫ E.act := by
        rw [hxs, ← Φ.add_act_left _ _ g' _ (by rw [act_proj_snd]; simp only [Category.assoc, h₀]),
          Φ.comp_add]
        exact Φ.add_congr hg'.symm hQ.symm _ _
      rw [hys, act_act_comm, act_fibreQuotient, hP]
  -- the function does not depend on the point of `A`
  let φ : A ⊗ (dualSpec k ⊗ V) ⟶ dualSpec k ⊗ (A ⊗ V) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  have hconst := IsAbelianVariety.lift_comp_eq (φ ≫ c) (g ≫ E.proj ≫ fst A V)
    (lift τ (g ≫ E.proj ≫ snd A V))
  simp only [φ, comp_lift_assoc, comp_lift, lift_fst, lift_snd, lift_snd_assoc] at hconst
  -- the value at a point `x` of `W`
  have hval : ∀ (x : Y ⟶ E.tot) (p' q' : Y ⟶ E.tot), IsMovedPoint F a i τ x p' →
      IsMovedPoint F a i τ ((x ≫ E.proj ≫ snd A V) ≫ e₀) q' → ∀ hxq,
      lift (Φ.add x q' hxq) (lift τ (x ≫ E.proj) ≫ c) ≫ E.act = p' := by
    intro x p' q' hp' hq' hxq
    have e : lift τ (x ≫ E.proj) ≫ c = lift τ x ≫ d := by
      rw [← hc, ← Category.assoc, lift_whiskerLeft]
    have eP : lift τ x ≫ P₀ = p' := by
      have h₁ := hP₀.comp (lift τ x)
      rw [lift_fst, lift_snd] at h₁
      exact h₁.unique hp'
    have eQ : lift τ x ≫ Q₀ = q' := by
      have h₁ := hQ₀.comp (lift τ x)
      simp only [z₀, lift_fst, lift_snd_assoc, Category.assoc] at h₁ hq'
      exact h₁.unique hq'
    have eS : lift τ x ≫ Φ.add (snd _ _) Q₀ h₀ = Φ.add x q' hxq := by
      rw [Φ.comp_add]
      exact Φ.add_congr (lift_snd _ _) eQ _ _
    rw [e, ← eS, ← comp_lift, Category.assoc, act_fibreQuotient, eP]
  refine (hval g p q hp hq h).symm.trans ?_
  have hsplit : lift (g ≫ E.proj ≫ fst A V) (g ≫ E.proj ≫ snd A V) = g ≫ E.proj := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hsplit] at hconst
  let z := (g ≫ E.proj ≫ snd A V) ≫ e₀
  have hz : z ≫ E.proj = lift 1 (g ≫ E.proj ≫ snd A V) := by
    simp [z, reassoc_of% he₀, he₀, MonObj.comp_one]
  have hzz : (z ≫ E.proj ≫ snd A V) ≫ e₀ = z := by
    rw [← Category.assoc z, hz, lift_snd]
  obtain ⟨q₁, hq₁, -⟩ := existsUnique_movedPoint F a i τ z
  have hzq : z ≫ E.proj ≫ snd A V = q₁ ≫ E.proj ≫ snd A V := by
    rw [← Category.assoc z, hz, lift_snd, ← Category.assoc q₁, hq₁.proj_snd_zero he₀, lift_snd]
  have h1 := hval z q₁ q₁ hq₁ (by rw [hzz]; exact hq₁) hzq
  have hadd : Φ.add z q₁ hzq = q₁ := by
    refine (Φ.add_congr ?_ rfl _ ?_).trans (Φ.zero_add he₀ q₁ ?_)
    · rw [← hzq, hzz]
    all_goals simp [reassoc_of% he₀]
  rw [hadd, hz, ← hconst] at h1
  rw [E.eq_fibreQuotient rfl h1, ← E.eq_fibreQuotient rfl (E.action.act_one_point q₁),
    E.action.act_one_point]

end LanglandsSpectral

end
