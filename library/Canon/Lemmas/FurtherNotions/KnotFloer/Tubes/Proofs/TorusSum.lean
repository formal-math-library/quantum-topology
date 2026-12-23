/-
The signed number of the common points of two tori.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TriangleParity

/-!
# The signed number of the common points of two tori

A common point of the tori of two transverse families of circles is a matching of the circles with
a crossing on every matched pair, and its sign is that of the matching times those of the crossings.
So the signs of all common points add up to the determinant of the intersection numbers.

## Main results

* `FurtherNotions.KnotFloer.finsum_torusSign`: the signed number of common points.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.MaslovParity
  HeegaardFloer.ClassMaslov FloerTheory.GradingAgreement FloerAnalysis

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S}

/-- **The signed number of common points** of the tori of two transverse families is the
determinant of their intersection numbers. -/
theorem finsum_torusSign (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) :
    ∑ᶠ x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)), (torusSign a b x.1 : ℤ) =
      (intersectionMatrix a b).det := by
  classical
  have hfin := FloerAnalysis.finite_crossings ha hb hab
  let X : Fin d → Fin d → Finset (Circle × Circle) := fun i j => (hfin i j).toFinset
  have hX : ∀ {i j p}, p ∈ X i j ↔ a i p.1 = b j p.2 := fun {i j p} => (hfin i j).mem_toFinset
  let Q : Finset (Σ _ : Equiv.Perm (Fin d), Fin d → Circle × Circle) :=
    Finset.univ.sigma fun ρ => Fintype.piFinset fun i => X (ρ i) i
  have hQ : ∀ {q}, q ∈ Q ↔ ∀ i, a (q.1 i) (q.2 i).1 = b i (q.2 i).2 := fun {q} => by
    simp [Q, hX]
  have hpar : ∀ q ∈ Q, IsParameters a b (SymmetricProductSpace.mk fun i => b i (q.2 i).2)
      (fun j => (q.2 (q.1.symm j)).1) (fun i => (q.2 i).2) q.1 := fun q hq => by
    have h : (fun i => b i (q.2 i).2) = (fun j => a j (q.2 (q.1.symm j)).1) ∘ q.1 :=
      funext fun i => by simp [hQ.1 hq i]
    exact ⟨(SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨q.1, h⟩, h⟩
  let e : ↥Q → ↥(torus (range ∘ a) ∩ torus (range ∘ b)) := fun q =>
    ⟨SymmetricProductSpace.mk fun i => b i (q.1.2 i).2,
      ⟨_, fun j => ⟨_, rfl⟩, (hpar q.1 q.2).1⟩, ⟨_, fun i => ⟨_, rfl⟩, rfl⟩⟩
  have he : Bijective e := by
    refine ⟨fun q q' h => ?_, fun x => ?_⟩
    · have hmk : (SymmetricProductSpace.mk fun i => b i (q'.1.2 i).2) =
          SymmetricProductSpace.mk fun i => b i (q.1.2 i).2 := (congrArg Subtype.val h).symm
      obtain ⟨h₁, h₂, h₃⟩ := (hpar q.1 q.2).unique ha hb (hmk ▸ hpar q'.1 q'.2)
      refine Subtype.ext (Sigma.ext h₃.symm (heq_of_eq (funext fun i => Prod.ext ?_ ?_)))
      · simpa [h₃] using (congrFun h₁ (q.1.1 i)).symm
      · exact (congrFun h₂ i).symm
    · obtain ⟨σ, τ, ρ, h₁, h₂⟩ := exists_isParameters x.2.1 x.2.2
      refine ⟨⟨⟨ρ, fun i => (σ (ρ i), τ i)⟩, hQ.2 fun i => (congrFun h₂ i).symm⟩, Subtype.ext ?_⟩
      exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ρ, h₂⟩).symm.trans h₁
  have hsign : ∀ q : ↥Q, (torusSign a b (e q).1 : ℤ) = (Equiv.Perm.sign q.1.1 : ℤ) *
      ∏ i, crossingSign (a (q.1.1 i)) (b i) (q.1.2 i).1 (q.1.2 i).2 := fun q => by
    rw [(hpar q.1 q.2).torusSign_eq ha hb, cornerSign, Units.val_mul, Units.coe_prod,
      ← Equiv.prod_comp q.1.1]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [crossingSign_eq_lineSign (hab _ _ _ _ (hQ.1 q.2 i)), q.1.1.symm_apply_apply]
  rw [← finsum_eq_of_bijective e he fun q => (hsign q).symm, finsum_eq_sum_of_fintype,
    Finset.sum_coe_sort Q fun q => (Equiv.Perm.sign q.1 : ℤ) *
      ∏ i, crossingSign (a (q.1 i)) (b i) (q.2 i).1 (q.2 i).2, Finset.sum_sigma, Matrix.det_apply']
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hM : ∀ i, intersectionMatrix a b (ρ i) i =
      ∑ p ∈ X (ρ i) i, crossingSign (a (ρ i)) (b i) p.1 p.2 := fun i =>
    finsum_mem_eq_finite_toFinset_sum _ (hfin _ _)
  rw [Finset.prod_congr rfl fun i _ => hM i, Finset.prod_univ_sum, Finset.mul_sum]
  rfl

end FurtherNotions.KnotFloer

end
