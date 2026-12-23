import Canon.Lemmas.FurtherTheory.PointDefects.PointLabels

/-!
# The algebra of labels of points is unique

The product of two labels of points is read off from the ball with two such points, so there is only
one algebra of them, up to isomorphism.

## Main results

* `FurtherTheory.IsPointLabelAlgebra.iff_exists_algEquiv`: the algebras of the labels of points.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  FurtherTheory.PointDefects

noncomputable section

universe u v w

namespace FurtherTheory

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} (n + 1)} [IsEmpty (D.Label 0)] {P : Type u}
  {σ : P → PointSphere D} {S : PointSphere D} {k : Type w} [Field k]
  {Z : DefectObj (withPoints σ) ⥤ ModuleCat.{w} k} [Z.LaxMonoidal]

/-- In a complete theory the labels of points with equal states are equal. -/
theorem IsPointComplete.eq_of_stateOf_eq (hZ : IsPointComplete Z) {u v : PointLabel σ S}
    {C C' : DefectBordism (DefectObj.empty (withPoints σ)) ((addPoints σ).functor.obj S.1)}
    (hC : IsPointBall C (D := withPoints σ) u.1 1) (hC' : IsPointBall C' (D := withPoints σ) v.1 1)
    (h : stateOf Z C = stateOf Z C') : u = v := by
  have key {u : PointLabel σ S}
      {C C' : DefectBordism (DefectObj.empty (withPoints σ)) ((addPoints σ).functor.obj S.1)}
      (hC : IsPointBall C (D := withPoints σ) u.1 1)
      (hC' : IsPointBall C' (D := withPoints σ) u.1 1) : stateOf Z C' = stateOf Z C := by
    refine (map_stateOf_of_isPointBall hC hC' (Iso.refl _)).symm.trans ?_
    rw [isoHom_refl, CategoryTheory.Functor.map_id]
    rfl
  exact Subtype.ext ((hZ S (stateOf Z C) (ComplementaryLemmas.PointDefects.mem_invariantStates_iff.2
    fun e => map_stateOf_of_isPointBall hC hC e)).unique ⟨u.2, fun _ => key hC⟩
      ⟨v.2, fun _ hB => (key hC' hB).trans h.symm⟩)

/-- The algebra of the labels of points is unique up to isomorphism. -/
theorem IsPointLabelAlgebra.iff_exists_algEquiv {A A' : Type v} [Ring A] [Algebra k A] [Ring A']
    [Algebra k A'] {B : DefectBordism (DefectObj.empty D) S.1} {e : A ≃ PointLabel σ S}
    (he : IsPointLabelAlgebra Z B e) (hZ : IsPointComplete Z)
    (hB : ∃ W, IsTwicePunctured B.toHom W) {g : A' ≃ PointLabel σ S} :
    IsPointLabelAlgebra Z B g ↔ ∃ φ : A' ≃ₐ[k] A, ∀ a, e (φ a) = g a := by
  constructor
  · intro hg
    obtain ⟨W, hW⟩ := hB
    obtain ⟨f, hf⟩ := he.linear
    obtain ⟨f', hf'⟩ := hg.linear
    have hinj : Function.Injective f := fun a b hab => by
      obtain ⟨C, hC⟩ := (e a).exists_isPointBall
      obtain ⟨C', hC'⟩ := (e b).exists_isPointBall
      exact e.injective (hZ.eq_of_stateOf_eq hC hC' (by rw [hf a C hC, hab, hf b C' hC']))
    let φ : A' ≃ A := g.trans e.symm
    have hφ : ∀ a, e (φ a) = g a := fun a => e.apply_symm_apply _
    have hφ' : ∀ a, f (φ a) = f' a := fun a => by
      obtain ⟨C, hC⟩ := (g a).exists_isPointBall
      exact (hf _ C ((hφ a).symm ▸ hC)).symm.trans (hf' a C hC)
    have h1 : φ 1 = 1 := hinj <| by
      obtain ⟨C, hC⟩ := (g 1).exists_isPointBall
      obtain ⟨C', hC'⟩ := (e 1).exists_isPointBall
      rw [hφ', ← hf' 1 C hC, ← hf 1 C' hC', hg.one C hC, he.one C' hC']
    have hmul a b : φ (a * b) = φ a * φ b := hinj <| by
      obtain ⟨Ca, hCa⟩ := (g a).exists_isPointBall
      obtain ⟨Cb, hCb⟩ := (g b).exists_isPointBall
      obtain ⟨M, hM⟩ := DefectBordism.exists_toHom_eq (Ca.toHom ≫ fillWith (addPoints σ).functor
        Cb.toHom ((addPoints σ).functor.map W))
      have hM' : IsBallWithPoints B (g a) (g b) M := ⟨W, hW, Ca, Cb, hCa, hCb, hM⟩
      obtain ⟨C, hC⟩ := (g (a * b)).exists_isPointBall
      obtain ⟨C', hC'⟩ := (e (φ a * φ b)).exists_isPointBall
      rw [hφ', ← hf' _ C hC, ← hf _ C' hC', hg.mul a b M hM' C hC,
        he.mul (φ a) (φ b) M (by rwa [hφ, hφ]) C' hC']
    let ψ : A' →ₗ[k] A :=
      { toFun := φ
        map_add' := fun a b => hinj <| (hφ' _).trans <| (f'.map_add a b).trans <|
          (congrArg₂ (· + ·) (hφ' a) (hφ' b)).symm.trans (f.map_add _ _).symm
        map_smul' := fun c a => hinj <| (hφ' _).trans <| (f'.map_smul c a).trans <|
          (congrArg (c • ·) (hφ' a)).symm.trans (f.map_smul c _).symm }
    exact ⟨AlgEquiv.ofLinearEquiv (LinearEquiv.ofBijective ψ φ.bijective) h1 hmul, hφ⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨f, hf⟩ := he.linear
    refine ⟨⟨f ∘ₗ φ.toLinearMap, fun a C hC => hf _ C (hφ a ▸ hC)⟩, fun C hC => he.one C ?_,
      fun a b M hM C hC => he.mul (φ a) (φ b) M ?_ C ?_⟩
    · rwa [← _root_.map_one φ, hφ]
    · rwa [hφ, hφ]
    · rwa [← _root_.map_mul φ, hφ]

end FurtherTheory
