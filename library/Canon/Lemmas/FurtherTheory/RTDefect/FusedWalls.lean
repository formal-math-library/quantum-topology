/-
Walls with the lines of two walls.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.OrientedWalls
import Canon.Lemmas.FurtherTheory.RTDefect.RegionMultimodule
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon

/-!
# Fusion of walls

A module over a tensor product of two algebras is a module over both whose actions commute up to the
braiding.  So a wall with the algebra `A ⊠ B` has the lines of two walls with the algebras `1 ⊠ B`
and `A ⊠ 1`.

* `FurtherTheory.RTDefect.exists_multimodule_tensor_iff`
* `FurtherTheory.RTDefect.labelsLine_pair_iff`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

noncomputable section

universe u v w t

namespace FurtherTheory.RTDefect

/-- An algebra that is the tensor product of two others has in one place the modules that these have
in two places. -/
theorem exists_multimodule_tensor_iff {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k}
    {L : Type t} {alg : L → Mon B.Obj} {a b c : L} (φ : alg c ≅ alg a ⊗ alg b) (hab : a ≠ b)
    (X : B.Obj) :
    (∃ N : CyclicMultimodule B alg ![(c, 1)], Nonempty (X ≅ N.obj)) ↔
      ∃ N : CyclicMultimodule B alg ![(a, 1), (b, 1)], Nonempty (X ≅ N.obj) := by
  constructor
  · rintro ⟨N, e⟩
    have h : IsAction (alg a ⊗ alg b) (φ.inv.hom ▷ N.obj ≫ (N.act 0 rfl).smul) :=
      IsAction.restrict φ.inv (N.isAction 0)
    have h₁ := h.restrict (inclFst (alg a) (alg b))
    have h₂ := h.restrict (inclSnd (alg a) (alg b))
    let act : ∀ i : Fin 2, ModObj (signedAlgebra B alg (![(a, 1), (b, 1)] i)).X N.obj
      | 0 => { smul := _, one_smul := h₁.1, mul_smul := h₁.2 }
      | 1 => { smul := _, one_smul := h₂.1, mul_smul := h₂.2 }
    refine ⟨.ofActions two_ne_zero (fun p h0 h2 => ⟨0, fun h => ?_⟩) N.obj
      (fun i _ hi => hi ▸ act i) fun i j hij => ?_, e⟩
    · obtain rfl : p = 1 := by omega
      exact hab (congrArg Prod.fst h).symm
    · match i, j, hij with
      | 0, 1, _ => exact h.comm
      | 0, 0, h => exact absurd h (lt_irrefl _)
      | 1, 0, h => exact absurd h (by decide)
      | 1, 1, h => exact absurd h (lt_irrefl _)
  · rintro ⟨N, e⟩
    have h : IsAction (alg c) (φ.hom.hom ▷ N.obj ≫ _) :=
      IsAction.restrict φ.hom (IsAction.joint (A := alg a) (D := alg b) (N.isAction 0)
        (N.isAction 1) (N.act_comm 0 1 (by decide)))
    exact ⟨.ofActions one_ne_zero (fun _ h0 h1 => absurd h0 (by omega)) N.obj
      (fun i _ hi => hi ▸ match i with
        | 0 => { smul := _, one_smul := h.1, mul_smul := h.2 })
      fun i j hij => absurd hij (by omega), e⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The object `X` of a region labels a line at the given walls with signs. -/
def LabelsLine (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)) {r : ι} (X : C r)
    {n : ℕ} (list : Fin n → WallLabel P × ℤˣ) : Prop :=
  ∃ (x : LineLabel P E) (hn : x.size = n), HasObject x X ∧
    ∀ i, ((x.wall i).1, x.sign i) = list (i.cast hn)

omit [∀ i, RightRigidCategory (C i)] in
/-- The lines at given walls inside the region `r` are the multimodules over these walls. -/
theorem labelsLine_iff {r : ι} (hE : IsRibbon (regionProduct E {r}).twist) {n : ℕ}
    (list : Fin n → WallAmong P {r} × ℤˣ) {list' : Fin n → WallLabel P × ℤˣ}
    (hl : ∀ i, list' i = ((list i).1.1, (list i).2)) (X : C r) :
    LabelsLine E X list' ↔ ∃ N : WallMultimodule {r} hE list,
      Nonempty ((regionFunctor E {r} (Finset.mem_singleton_self r)).obj X ≅ N.obj) := by
  obtain rfl : list' = _ := funext hl
  refine Iff.trans ?_ (exists_line_iff_exists_multimodule r hE list X)
  simp only [LabelsLine, Prod.mk.injEq]

variable (h : ∀ i, IsRibbon (θ i)) (r : ι) (A B : C r) [FrobeniusObj A] [FrobeniusObj B]
  (hA : letI := twistPivotal (θ r) (h r).1; IsDeltaSeparableSymmetric A)
  (hB : letI := twistPivotal (θ r) (h r).1; IsDeltaSeparableSymmetric B)

/-- Inside one region a wall `A ⊠ B` has the lines of the walls `1 ⊠ B` and `A ⊠ 1`. -/
theorem labelsLine_pair_iff
    (hne : surfaceLeft P (h r) (h r) A hA ≠ surfaceRight P (h r) (h r) B hB) (X : C r) :
    LabelsLine E X ![(⟨r, r, surfacePair P (h r) (h r) A B hA hB⟩, 1)] ↔
      LabelsLine E X ![(⟨r, r, surfaceRight P (h r) (h r) B hB⟩, 1),
        (⟨r, r, surfaceLeft P (h r) (h r) A hA⟩, 1)] := by
  have hr := Finset.mem_singleton_self r
  have hE : IsRibbon (regionProduct E {r}).twist := isRibbon_regionProduct _ fun _ => h _
  let a : WallAmong P {r} := ⟨⟨r, r, surfaceLeft P (h r) (h r) A hA⟩, hr, hr⟩
  let b : WallAmong P {r} := ⟨⟨r, r, surfaceRight P (h r) (h r) B hB⟩, hr, hr⟩
  let c : WallAmong P {r} := ⟨⟨r, r, surfacePair P (h r) (h r) A B hA hB⟩, hr, hr⟩
  let F := regionFunctor E {r} hr
  let e := wallFunctorIso P E {r} hr hr
  have he := isMonoidal_wallFunctorIso P E {r} hr hr
  let φ := pairMonIso F F (P r r) _ e he ⟨A⟩ ⟨B⟩ ≪≫
    ((onePairIso F F (P r r) _ e he ⟨B⟩).symm ⊗ᵢ (pairOneIso F F (P r r) _ e he ⟨A⟩).symm)
  have hab : b ≠ a := fun h =>
    hne (eq_of_heq (WallLabel.mk.inj (congrArg Subtype.val h)).2.2).symm
  exact (labelsLine_iff hE ![(c, 1)] (Fin.forall_fin_one.2 rfl) X).trans
    ((exists_multimodule_tensor_iff (a := b) (b := a) (c := c) φ hab _).trans
      (labelsLine_iff hE ![(b, 1), (a, 1)] (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) X).symm)

end FurtherTheory.RTDefect

end
