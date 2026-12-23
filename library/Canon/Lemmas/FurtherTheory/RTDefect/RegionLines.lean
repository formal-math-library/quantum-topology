/-
The lines inside one region.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.FusedWalls

/-!
# Lines inside one region

The walls from a region to itself act on lines as the Δ-separable symmetric Frobenius algebras of
its category, and the lines at given walls are the cyclic multimodules over these algebras.  So a
free module `A ⊗ X` labels a line at the wall of `A` for every object `X`.

* `FurtherTheory.RTDefect.exists_wallAlgebras`, `FurtherTheory.RTDefect.labelsLine_free`
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

/-- An algebra acts on a free module. -/
theorem isAction_free {D : Type*} [Category* D] [MonoidalCategory D] (A : Mon D) (X : D) :
    IsAction A ((α_ A.X A.X X).inv ≫ μ[A.X] ▷ X) := by
  constructor
  · calc _ = 𝟙 _ ⊗≫ (η[A.X] ▷ A.X ≫ μ[A.X]) ▷ X := by monoidal
      _ = _ := by rw [MonObj.one_mul]; monoidal
  · calc _ = 𝟙 _ ⊗≫ (μ[A.X] ▷ A.X ≫ μ[A.X]) ▷ X := by monoidal
      _ = _ := by rw [MonObj.mul_assoc]; monoidal

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The free modules over an algebra of a region label lines at the wall of the algebra. -/
theorem labelsLine_free (h : ∀ i, IsRibbon (θ i)) (r : ι) (A : C r) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ r) (h r).1; IsDeltaSeparableSymmetric A) (X : C r) :
    LabelsLine E (A ⊗ X) ![(⟨r, r, surfaceLeft P (h r) (h r) A hA⟩, 1)] := by
  have hr := Finset.mem_singleton_self r
  have hE : IsRibbon (regionProduct E {r}).twist := isRibbon_regionProduct _ fun _ => h _
  let F := regionFunctor E {r} hr
  have hm := (isAction_free (F.mapMon.obj ⟨A⟩) (F.obj X)).restrict
    (pairOneIso F F (P r r) _ (wallFunctorIso P E {r} hr hr)
      (isMonoidal_wallFunctorIso P E {r} hr hr) ⟨A⟩).hom
  refine (labelsLine_iff hE ![(⟨⟨r, r, surfaceLeft P (h r) (h r) A hA⟩, hr, hr⟩, 1)]
    (Fin.forall_fin_one.2 rfl) _).2
      ⟨.ofActions one_ne_zero (fun _ h0 h1 => absurd h0 (by omega)) (F.obj A ⊗ F.obj X)
        (fun i _ hi => hi ▸ match i with
          | 0 => { smul := _, one_smul := hm.1, mul_smul := hm.2 })
        fun i j hij => absurd hij (by omega), ⟨(Functor.Monoidal.μIso F A X).symm⟩⟩

attribute [local instance] regionPivotal

/-- The walls from the region `r` to itself act as the Δ-separable symmetric Frobenius algebras of
its category, and the lines at such walls are the cyclic multimodules over these algebras. -/
theorem exists_wallAlgebras [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
    (h : ∀ i, IsRibbon (θ i)) (r : ι) [Limits.HasFiniteBiproducts (C r)] :
    letI := twistPivotal (θ r) (h r).1
    ∃ A : WallAmong P {r} → DefectTQFT.SymmetricFrobeniusAlgebra (C r),
      ((∀ w hE, Nonempty ((⟨(w.algebra E hE).obj⟩ : Mon (regionProduct E {r}).carrier) ≅
        (regionFunctor E {r} (Finset.mem_singleton_self r)).mapMon.obj ⟨(A w).obj⟩)) ∧
      ∀ B : DefectTQFT.SymmetricFrobeniusAlgebra (C r), ∃ w,
        Nonempty ((⟨(A w).obj⟩ : Mon (C r)) ≅ ⟨B.obj⟩)) ∧
      ∀ {n : ℕ} (list : Fin n → WallAmong P {r} × ℤˣ) (X : C r),
        LabelsLine E X (fun i => ((list i).1.1, (list i).2)) ↔
          ∃ M : CyclicMultimodule (regionCat (k := k) r (h r)) (fun w => ⟨(A w).obj⟩) list,
            Nonempty (X ≅ M.obj) := by
  let _ := twistPivotal (θ r) (h r).1
  have hr := Finset.mem_singleton_self r
  have hE : IsRibbon (regionProduct E {r}).twist := isRibbon_regionProduct _ fun _ => h _
  obtain ⟨A, h₁, h₂⟩ := exists_regionAlgebra (P := P) (E := E) rfl hr hE (h r)
  refine ⟨A, ⟨fun w _ => (h₁ w).map Iso.symm, fun B => ?_⟩, fun list X =>
    (labelsLine_iff hE list (fun _ => rfl) X).trans (h₂ list X)⟩
  let w : WallAmong P {r} :=
    ⟨⟨r, r, surfaceLeft P (h r) (h r) B.obj B.isDeltaSeparableSymmetric⟩, hr, hr⟩
  obtain ⟨e⟩ := h₁ w
  let F := regionFunctor E {r} hr
  have hb := bijective_regionFunctor_map (E := E) rfl hr
  have : F.Full := ⟨fun f => (hb _ _).2 f⟩
  have : F.Faithful := ⟨fun h => (hb _ _).1 h⟩
  exact ⟨w, ⟨F.mapMon.preimageIso (e ≪≫ pairOneIso F F (P r r) _ (wallFunctorIso P E {r} hr hr)
    (isMonoidal_wallFunctorIso P E {r} hr hr) ⟨B.obj⟩)⟩⟩

end FurtherTheory.RTDefect

end
