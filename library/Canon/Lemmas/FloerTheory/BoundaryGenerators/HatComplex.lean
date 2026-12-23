/-
Null-homologous generators read in the hat complex.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.HAT.Differential

/-!
# Null-homologous generators in the hat complex

`HeegaardFloer.IsBoundaryGenerator` is formed from the counts of the level zero.  These are the
coefficients of the differential of the hat Floer homology at the one basepoint, so the predicate
says that the generator is a cycle of that complex and is a boundary in it.

## Main results

* `FloerTheory.BoundaryGenerators.isBoundaryGenerator_iff_hatFloerDifferential`.
* `FloerTheory.BoundaryGenerators.isBoundaryGenerator_of_hatFloerDifferential_eq`.
* `FloerTheory.BoundaryGenerators.not_isBoundaryGenerator_of_hatFloerDifferential_ne`.
* `FloerTheory.BoundaryGenerators.cycle_and_not_isBoundaryGenerator_of_levelCount_eq_zero`.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BoundaryGenerators

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ}
    {c : G → G → ℤ → R} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b : Fin d → Set S) (z : S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The coefficients of the level zero are those of the hat differential at the one basepoint. -/
theorem levelCount_zero_eq [Finite ↥(torus a ∩ torus b)] (x y : ↥(torus a ∩ torus b)) :
    levelCount SymmetricProductSpace.mk a b z J (x : SymmetricProductSpace S d) y 0 =
      hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => z) (fun _ => z) J
        (Finsupp.single x 1) y := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := ‹_›
  rw [levelCount, if_neg (lt_irrefl 0)]
  refine Eq.trans ?_ (HatDifferential.single_apply x y).symm
  exact HatDifferential.diskCount_congr fun φ _ =>
    and_congr_right fun _ => ⟨fun h _ => h, fun h => h 0⟩

/-- The pairs of a generator and the one level of the hat complex are the generators. -/
def hatPairs (G : Type*) : G × Flavour.hat.levels ≃ G where
  toFun p := p.1
  invFun g := (g, ⟨0, rfl⟩)
  left_inv p := Prod.ext rfl (Subtype.ext p.2.2.symm)
  right_inv _ := rfl

/-- **The notion is that of the hat complex.** A generator is null-homologous exactly when it is
a cycle in the image of the differential of the hat Floer homology. -/
theorem isBoundaryGenerator_iff_hatFloerDifferential [Finite ↥(torus a ∩ torus b)]
    (x : ↥(torus a ∩ torus b)) :
    IsBoundaryGenerator a b z J x ↔
      hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => z) (fun _ => z) J
          (Finsupp.single x 1) = 0 ∧
        Finsupp.single x (1 : ZMod 2) ∈ LinearMap.range
          (hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => z) (fun _ => z) J) := by
  change IsBoundaryGenerator.model SymmetricProductSpace.mk a b z J x ↔ _
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹_›
  let G := ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b)
  set c : G → G → ℤ → ZMod 2 :=
    fun u v => levelCount SymmetricProductSpace.mk a b z J u.1 v.1
  set D := hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => z) (fun _ => z) J
  let e : (G × Flavour.hat.levels →₀ ZMod 2) ≃ₗ[ZMod 2] (G →₀ ZMod 2) :=
    Finsupp.domLCongr (hatPairs G)
  have : Finite Flavour.hat.levels := (Set.finite_singleton (0 : ℤ)).to_subtype
  have hfin : ∀ u v, ∀ i ∈ Flavour.hat.levels,
      {k | k ∈ Flavour.hat.levels ∧ c u v (i - k) ≠ 0}.Finite := fun u v i _ =>
    (Set.finite_singleton (0 : ℤ)).subset fun k hk => hk.1
  have hcomm : ∀ v, e (levelDifferential c Flavour.hat.levels v) = D (e v) := by
    refine LinearMap.congr_fun (f := (e : _ →ₗ[ZMod 2] _) ∘ₗ levelDifferential c Flavour.hat.levels)
      (g := D ∘ₗ (e : _ →ₗ[ZMod 2] _)) (Finsupp.lhom_ext fun p r => ?_)
    obtain ⟨u, i⟩ := p
    obtain rfl : i = ⟨0, rfl⟩ := Subtype.ext i.2
    ext v
    have he : e (Finsupp.single (u, ⟨0, rfl⟩) r) = r • Finsupp.single u (1 : ZMod 2) := by
      simp [e, hatPairs]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he, map_smul,
      Finsupp.smul_apply, smul_eq_mul, ← levelCount_zero_eq a b z J u v]
    refine (Finsupp.equivMapDomain_apply _ _ v).trans ?_
    refine (levelDifferential_single_apply hfin u _ r v _).trans ?_
    exact congrArg (fun n => r * c u v n) (sub_self 0)
  have he : e (Finsupp.single (x, ⟨0, rfl⟩) 1) = Finsupp.single x 1 :=
    Finsupp.equivMapDomain_single _ _ _
  change (levelDifferential c Flavour.hat.levels (Finsupp.single (x, ⟨0, rfl⟩) 1) = 0 ∧
      Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : ZMod 2) ∈
        LinearMap.range (levelDifferential c Flavour.hat.levels)) ↔ _
  refine and_congr ⟨fun h => ?_, fun h => e.injective ?_⟩
    ⟨fun ⟨w, hw⟩ => ⟨e w, ?_⟩, fun ⟨w, hw⟩ => ⟨e.symm w, e.injective ?_⟩⟩
  · exact (congrArg D he.symm).trans ((hcomm _).symm.trans ((congrArg e h).trans (map_zero e)))
  · exact (hcomm _).trans ((congrArg D he).trans (h.trans (map_zero e).symm))
  · exact (hcomm w).symm.trans ((congrArg e hw).trans he)
  · exact (hcomm _).trans ((congrArg D (e.apply_symm_apply w)).trans (hw.trans he.symm))

/-- A cycle that is the differential of a chain is null-homologous. -/
theorem isBoundaryGenerator_of_hatFloerDifferential_eq [Finite ↥(torus a ∩ torus b)]
    {x : ↥(torus a ∩ torus b)} {v : ↥(torus a ∩ torus b) →₀ ZMod 2}
    (hv : hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => z) (fun _ => z) J v =
      Finsupp.single x 1)
    (hx : hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => z) (fun _ => z) J
      (Finsupp.single x 1) = 0) :
    IsBoundaryGenerator a b z J x :=
  (isBoundaryGenerator_iff_hatFloerDifferential a b z J x).2 ⟨hx, v, hv⟩

/-- A generator whose differential is another one is not null-homologous. -/
theorem not_isBoundaryGenerator_of_hatFloerDifferential_ne [Finite ↥(torus a ∩ torus b)]
    {x : ↥(torus a ∩ torus b)}
    (hx : hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => z) (fun _ => z) J
      (Finsupp.single x 1) ≠ 0) :
    ¬ IsBoundaryGenerator a b z J x :=
  fun h => hx ((isBoundaryGenerator_iff_hatFloerDifferential a b z J x).1 h).1

/-- Where all counts vanish every generator is a cycle and none is null-homologous. -/
theorem cycle_and_not_isBoundaryGenerator_of_levelCount_eq_zero
    (h : ∀ (u v : ↥(torus a ∩ torus b)) (n : ℤ),
      levelCount SymmetricProductSpace.mk a b z J u.1 v.1 n = 0)
    (x : ↥(torus a ∩ torus b)) :
    levelDifferential (fun u v : ↥(torus a ∩ torus b) =>
        levelCount SymmetricProductSpace.mk a b z J u.1 v.1) Flavour.hat.levels
        (Finsupp.single (x, ⟨0, rfl⟩) 1) = 0 ∧
      ¬ IsBoundaryGenerator a b z J x := by
  have hδ : levelDifferential (fun u v : ↥(torus a ∩ torus b) =>
      levelCount SymmetricProductSpace.mk a b z J u.1 v.1) Flavour.hat.levels = 0 := by
    refine Finsupp.lhom_ext fun p r => ?_
    simp only [levelDifferential, Finsupp.linearCombination_single, LinearMap.zero_apply]
    rw [finsum_eq_zero_of_forall_eq_zero fun q => ?_, smul_zero]
    exact (congrArg (Finsupp.single q) (h p.1 q.1 _)).trans (Finsupp.single_zero q)
  refine ⟨LinearMap.congr_fun hδ _, fun ⟨_, w, hw⟩ => ?_⟩
  exact Finsupp.single_ne_zero.2 one_ne_zero (hw.symm.trans (LinearMap.congr_fun hδ w))

end FloerTheory.BoundaryGenerators
