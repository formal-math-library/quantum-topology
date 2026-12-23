/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Split
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.InducedAbsorption
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.TracePairing

/-!
# Dual bases at all slits are an average of splittings

A colour splits into colours of slits in many ways.  The sum over all slits of the dual bases of the
morphisms to and from their colours is an average of such splittings.

## Main results

* `CategoryTheory.Semisimple.Decomposition.sum_dualBases`: dual bases of the morphisms between two
  objects that are sums of simple objects, in terms of these sums.
* `FurtherProofs.HQFTComparison.exists_colourSplit_average`: the average.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open TensorCat.Grading.GCentre HQFT.StateSum CenterInduction Pivotal

universe w w' v u

noncomputable section

/-- The mean of a function of one coordinate for a product of weights with sum `1`. -/
theorem Fintype.sum_prod_mul_eq {ι k : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring k]
    {S : ι → Type*} [∀ i, Fintype (S i)] {c : ∀ i, S i → k} (hc : ∀ i, ∑ s, c i s = 1) (i : ι)
    (f : S i → k) : ∑ σ : ∀ i, S i, (∏ i, c i (σ i)) * f (σ i) = ∑ s, c i s * f s := by
  have h1 : ∀ σ : ∀ i, S i, (∏ i, c i (σ i)) * f (σ i) =
      ∏ j, Function.update c i (fun s => c i s * f s) j (σ j) := by
    intro σ
    rw [← Finset.mul_prod_erase _ (fun i => c i (σ i)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => Function.update c i (fun s => c i s * f s) j (σ j))
        (Finset.mem_univ i), Function.update_self, mul_right_comm]
    refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [h1]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  refine (congrArg _ (Finset.prod_eq_one fun j hj => ?_)).trans (mul_one _)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), hc]

namespace CategoryTheory.Semisimple.Decomposition

variable {k : Type*} [Field k] {Z : Type*} [Category* Z] [Preadditive Z] [Linear k Z]
  {I : Type*} [DecidableEq I] {B : I → Z} {A X : Z}

/-- **Dual bases of the morphisms between two sums of simple objects**, as an element of the tensor
product of the two spaces of morphisms, in terms of these sums. -/
theorem sum_dualBases (o : HomOrthogonal B) (hs : ∀ i (f : B i ⟶ B i), ∃ c : k, f = c • 𝟙 (B i))
    (D : Decomposition B A) (E : Decomposition B X) {tr : ∀ Y : Z, (Y ⟶ Y) →ₗ[k] k}
    (htr : ∀ {Y Y' : Z} (f : Y ⟶ Y') (g : Y' ⟶ Y), tr Y (f ≫ g) = tr Y' (g ≫ f))
    (hd : ∀ l, tr _ (𝟙 (B (D.idx l))) ≠ 0) {N : ℕ} {p : Fin N → (A ⟶ X)} {q : Fin N → (X ⟶ A)}
    (hp : Submodule.span k (Set.range p) = ⊤) {t : k} (ht : t ≠ 0)
    (hpq : ∀ m n, tr A (p m ≫ q n) = if m = n then t else 0)
    (β : (A ⟶ X) →ₗ[k] (X ⟶ A) →ₗ[k] k) :
    ∑ l, (tr _ (𝟙 (B (D.idx l))))⁻¹ *
        ∑ x, β (D.π l ≫ E.incl (D.idx l) x) (E.proj (D.idx l) x ≫ D.ι l) =
      t⁻¹ * ∑ n, β (p n) (q n) := by
  -- morphisms to `X` in the first basis
  have h1 : ∀ f : A ⟶ X, f = t⁻¹ • ∑ n, tr A (f ≫ q n) • p n := by
    have h2 : (LinearMap.id : (A ⟶ X) →ₗ[k] (A ⟶ X)) =
        t⁻¹ • ∑ n, ((tr A ∘ₗ Linear.rightComp k A (q n)).smulRight (p n)) := by
      refine LinearMap.ext_on_range (v := p) hp fun m => ?_
      simp [hpq, ite_smul, smul_smul, inv_mul_cancel₀ ht]
    intro f
    have h3 := LinearMap.congr_fun h2 f
    simpa using h3
  -- morphisms from `X` in the sums of simple objects
  have h4 : ∀ g : X ⟶ A, ∑ l, ∑ x, ((tr _ (𝟙 (B (D.idx l))))⁻¹ *
      tr A ((D.π l ≫ E.incl (D.idx l) x) ≫ g)) • (E.proj (D.idx l) x ≫ D.ι l) = g := by
    intro g
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (D.comp_total g)
    obtain ⟨c, hc⟩ := E.exists_eq_sum_smul_proj o hs (g ≫ D.π l)
    have h5 : ∀ x, (tr _ (𝟙 (B (D.idx l))))⁻¹ * tr A ((D.π l ≫ E.incl (D.idx l) x) ≫ g) = c x := by
      intro x
      rw [Category.assoc, htr, Category.assoc, hc, Preadditive.comp_sum, Finset.sum_eq_single x]
      · rw [Linear.comp_smul, E.incl_proj, if_pos rfl, map_smul, smul_eq_mul, mul_comm,
          mul_assoc, mul_inv_cancel₀ (hd l), mul_one]
      · intro y _ hy
        rw [Linear.comp_smul, E.incl_proj, if_neg (Ne.symm hy), smul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [h5]
    rw [hc, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun x _ => (Linear.smul_comp _ _ _ _ _ _).symm
  calc _ = ∑ l, ∑ x, ∑ n, t⁻¹ * ((tr _ (𝟙 (B (D.idx l))))⁻¹ *
          tr A ((D.π l ≫ E.incl (D.idx l) x) ≫ q n) *
            β (p n) (E.proj (D.idx l) x ≫ D.ι l)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => rw [h1 (D.π l ≫ E.incl (D.idx l) x)]
        simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ n, t⁻¹ * β (p n) (∑ l, ∑ x, ((tr _ (𝟙 (B (D.idx l))))⁻¹ *
          tr A ((D.π l ≫ E.incl (D.idx l) x) ≫ q n)) • (E.proj (D.idx l) x ≫ D.ι l)) := by
        refine ((Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by
        simp only [h4, Finset.mul_sum]

end CategoryTheory.Semisimple.Decomposition

namespace FurtherProofs.HQFTComparison

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {γ : Grading G C} (R : Reps k γ)
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

/-- The colour of the slit with the upper label `hi` and the lower label `lo`. -/
abbrev slitObj (hi lo : R.Label) : γ.GCentre :=
  induced (R.isRepresentative 1) (R.obj lo ⊗ ((R.obj hi)ᘁ : C))

/-- **Dual bases of the morphisms to and from all slits are an average of splittings.** -/
theorem exists_colourSplit_average (hγ : γ.IsGFusion k)
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (a : G) (A : γ.GCentre)
    (hA : γ.component a A.1) {N : R.Label → R.Label → ℕ}
    (p : ∀ hi lo, ℕ → (A ⟶ slitObj R hi lo)) (q : ∀ hi lo, ℕ → (slitObj R hi lo ⟶ A))
    (hp : ∀ hi lo, hi.1 = a⁻¹ → lo.1 = 1 →
      Submodule.span k (Set.range fun n : Fin (N hi lo) => p hi lo n) = ⊤) {t : k} (ht : t ≠ 0)
    (hpq : ∀ hi lo, hi.1 = a⁻¹ → lo.1 = 1 → ∀ m n, m < N hi lo → n < N hi lo →
      _root_.StateSum.sphericalTrace k A.1 (p hi lo m ≫ q hi lo n).f = if m = n then t else 0) :
    ∃ (I : Type) (_ : Fintype I) (c : I → k) (D : I → ColourSplit R a A), ∑ i, c i = 1 ∧
      ∀ β : ∀ hi lo, (A ⟶ slitObj R hi lo) →ₗ[k] (slitObj R hi lo ⟶ A) →ₗ[k] k,
        ∑ i, c i * ∑ l, β ((D i).hi l) ((D i).lo l) ((D i).p l) ((D i).q l) =
          (t * PivotalCategoryB.categoryDim k (R.S 1))⁻¹ *
            ∑ i : Fin (R.n a⁻¹), ∑ j : Fin (R.n 1), R.weight ⟨a⁻¹, i⟩ * R.weight ⟨1, j⟩ *
              ∑ n ∈ Finset.range (N ⟨a⁻¹, i⟩ ⟨1, j⟩),
                β ⟨a⁻¹, i⟩ ⟨1, j⟩ (p ⟨a⁻¹, i⟩ ⟨1, j⟩ n) (q ⟨a⁻¹, i⟩ ⟨1, j⟩ n) := by
  classical
  have := hγ.isIdempotentComplete
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  have := Grading.GCentre.isSpherical γ
  set d₁ := PivotalCategoryB.categoryDim k (R.S 1) with hd₁
  have hd₁' : d₁ = ∑ i, PivotalCategoryB.scalarDim k (R.S 1 i) ^ 2 := by
    rw [hd₁, PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  have hfus := (DefectTQFT.SurgeryHQFT.isGModular_gCentre hγ (R.isRepresentative 1)
    (hd₁' ▸ hdim) fun g A => Grading.Crossing.ofAnchor (hγ.anchor g) A).1
  obtain ⟨n, I, hI⟩ := hfus.exists_representativeSet
  have hrep := hI.isRepresentativeSimples a
  have hs : ∀ i (f : I a i ⟶ I a i), ∃ c : k, f = c • 𝟙 (I a i) := fun i f => by
    obtain ⟨c, hc⟩ := (hrep.end_scalar i).2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have h0 : ∀ i, 𝟙 (I a i) ≠ 0 := fun i => Grading.id_ne_zero_of_end_bijective (hrep.end_scalar i)
  obtain ⟨D⟩ := hrep.nonempty_decomposition hA
  have hslit : ∀ (i : Fin (R.n a⁻¹)) (j : Fin (R.n 1)),
      γ.component a (slitObj R ⟨a⁻¹, i⟩ ⟨1, j⟩).1 := fun i j =>
    DefectTQFT.SurgeryHQFT.component_induced_tensor_rightDual (R.isRepresentative 1)
      ((R.isRepresentative 1).mem j) ((R.isRepresentative a⁻¹).mem i) (by simp)
  have hE : ∀ (i : Fin (R.n a⁻¹)) (j : Fin (R.n 1)),
      Nonempty (Decomposition (I a) (slitObj R ⟨a⁻¹, i⟩ ⟨1, j⟩)) := fun i j =>
    hrep.nonempty_decomposition (hslit i j)
  let E := fun i j => (hE i j).some
  -- the trace of the centre
  let tr : ∀ Y : γ.GCentre, (Y ⟶ Y) →ₗ[k] k := fun Y =>
    { toFun := fun f => _root_.StateSum.sphericalTrace k Y.1 f.f
      map_add' := fun f g => map_add _ _ _
      map_smul' := fun c f => map_smul _ _ _ }
  have htr : ∀ {Y Y' : γ.GCentre} (f : Y ⟶ Y') (g : Y' ⟶ Y), tr Y (f ≫ g) = tr Y' (g ≫ f) :=
    fun f g => _root_.StateSum.sphericalTrace_comp_comm k f.f g.f
  have htr1 : ∀ Y : γ.GCentre, tr Y (𝟙 Y) = PivotalCategoryB.scalarDim k Y.1 := fun Y =>
    _root_.StateSum.sphericalTrace_id k Y.1
  have hd : ∀ l, tr _ (𝟙 (I a (D.idx l))) ≠ 0 := fun l => by
    rw [htr1, ← DefectTQFT.SurgeryHQFT.scalarDim_gCentre_eq hγ]
    exact hfus.scalarDim_ne_zero (h0 _) (hs _)
  have hw : ∀ l : R.Label, R.weight l = PivotalCategoryB.scalarDim k (R.obj l) := fun l =>
    _root_.StateSum.sphericalTrace_id k (R.obj l)
  -- the slits at a summand, with their weights
  let S : Fin D.n → Type := fun l =>
    Σ (i : Fin (R.n a⁻¹)) (j : Fin (R.n 1)), {x : Fin (E i j).n // (E i j).idx x = D.idx l}
  let c : ∀ l, S l → k := fun l s =>
    d₁⁻¹ * (tr _ (𝟙 (I a (D.idx l))))⁻¹ * (R.weight ⟨a⁻¹, s.1⟩ * R.weight ⟨1, s.2.1⟩)
  have hc : ∀ l, ∑ s, c l s = 1 := by
    intro l
    have hY : γ.component a (I a (D.idx l)).1 := hrep.mem (D.idx l)
    have h1 := DefectTQFT.SurgeryHQFT.sum_scalarDim_mul_finrank_induced_tensor_rightDual hγ
      (R.isRepresentative 1) (R.isRepresentative 1) (R.isRepresentative a⁻¹) (I a (D.idx l))
      (by simpa using hY)
    rw [Finset.sum_comm, ← hd₁', ← htr1] at h1
    have h2 : ∑ s, c l s = d₁⁻¹ * (tr _ (𝟙 (I a (D.idx l))))⁻¹ *
        (d₁ * tr _ (𝟙 (I a (D.idx l)))) := by
      rw [← h1]
      simp only [Fintype.sum_sigma, Finset.mul_sum, c, S]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_const, Finset.card_univ, ← (E i j).finrank_hom_to hrep.homOrthogonal hs h0,
        nsmul_eq_mul, hw, hw]
      exact (by intros; ring : ∀ x y z f : k, f * (z * (x * y)) = z * (y * x * f)) _ _ _ _
    rw [h2]
    field_simp [hd l]
  -- the splitting for a choice of a slit at every summand
  have hip : ∀ (l) (s : S l), (E s.1 s.2.1).incl _ s.2.2 ≫ (E s.1 s.2.1).proj _ s.2.2 = 𝟙 _ :=
    fun l s => by rw [Decomposition.incl_proj, if_pos rfl]
  let F : (∀ l, S l) → ColourSplit R a A := fun σ =>
    { ι := Fin D.n
      hi := fun l => ⟨a⁻¹, (σ l).1⟩
      lo := fun l => ⟨1, (σ l).2.1⟩
      deg_hi := fun _ => rfl
      deg_lo := fun _ => rfl
      p := fun l => D.π l ≫ (E (σ l).1 (σ l).2.1).incl _ (σ l).2.2
      q := fun l => (E (σ l).1 (σ l).2.1).proj _ (σ l).2.2 ≫ D.ι l
      sum_p_q := by
        refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) D.total
        rw [Category.assoc, reassoc_of% hip l (σ l)]
      p_q_p := fun l => by
        rw [Category.assoc, Category.assoc, reassoc_of% hip l (σ l), reassoc_of% D.ι_π l]
      q_p_q := fun l => by
        rw [Category.assoc, Category.assoc, reassoc_of% D.ι_π l, reassoc_of% hip l (σ l)] }
  refine ⟨∀ l, S l, inferInstance, fun σ => ∏ l, c l (σ l), F,
    (Fintype.prod_sum _).symm.trans (Finset.prod_eq_one fun l _ => hc l), fun β => ?_⟩
  calc _ = ∑ l, ∑ s : S l, c l s * β ⟨a⁻¹, s.1⟩ ⟨1, s.2.1⟩
          (D.π l ≫ (E s.1 s.2.1).incl _ s.2.2) ((E s.1 s.2.1).proj _ s.2.2 ≫ D.ι l) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => ?_)
        exact Fintype.sum_prod_mul_eq hc l fun s => β ⟨a⁻¹, s.1⟩ ⟨1, s.2.1⟩
          (D.π l ≫ (E s.1 s.2.1).incl _ s.2.2) ((E s.1 s.2.1).proj _ s.2.2 ≫ D.ι l)
    _ = d₁⁻¹ * ∑ i : Fin (R.n a⁻¹), ∑ j : Fin (R.n 1), R.weight ⟨a⁻¹, i⟩ * R.weight ⟨1, j⟩ *
          ∑ l, (tr _ (𝟙 (I a (D.idx l))))⁻¹ * ∑ x, β ⟨a⁻¹, i⟩ ⟨1, j⟩
            (D.π l ≫ (E i j).incl (D.idx l) x) ((E i j).proj (D.idx l) x ≫ D.ι l) := by
        simp only [Finset.mul_sum, Fintype.sum_sigma, S]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
          (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun x _ => ?_))
        simp only [c]
        ring
    _ = _ := by
        rw [mul_inv_rev, mul_assoc d₁⁻¹ t⁻¹]
        refine congrArg (d₁⁻¹ * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [D.sum_dualBases hrep.homOrthogonal hs (E i j) htr hd
          (p := fun n : Fin (N ⟨a⁻¹, i⟩ ⟨1, j⟩) => p _ _ n) (q := fun n => q _ _ n)
          (hp ⟨a⁻¹, i⟩ ⟨1, j⟩ rfl rfl) ht (fun m n => (hpq _ _ rfl rfl m n m.2 n.2).trans
            (if_congr Fin.val_inj rfl rfl)), Finset.sum_range]
        ring

end FurtherProofs.HQFTComparison

end
