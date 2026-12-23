/-
The plaquette term of the Walker–Wang model as a loop in the lattice.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.ClosedPatch
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.FluxKilling
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.LoopValue

/-!
# The plaquette term as a loop beside a string net

The plaquette term of the Walker–Wang model adds to a string net the loop of the plaquette with the
label `s`, weighted by `d_s / D²`, for all labels `s`, and fuses it into the edges. Here this is
proved for the matrix by which the term is defined: ribbon graphs in the thickened patch of the
plaquette, up to isotopy and the relations of the category, cannot tell the column of the term at a
configuration from the weighted loop beside the string net of the configuration.

## Main results

* `HigherFusion.WalkerWang.exists_isAdmissibleAt_patch`: the patch of an admissible configuration
  is closed up by an admissible one.
* `HigherFusion.WalkerWang.sum_plaquetteTerm_mul_spaceState`: the column of the plaquette term as
  the weighted loop beside the string net.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein
open LatticeConjectures LatticeConjectures.Doubling LatticeConjectures.Skein
open scoped ContDiff Manifold

set_option synthInstance.maxSize 2000

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {T : FusionTheory M} {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {X : M → C} {P : Type*}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- **The plaquette operator fuses a loop into a string net**: its column at an admissible
configuration, read on any set of configurations that it does not leave, is the value of the
weighted loop beside the graph of the configuration. -/
theorem sum_mul_spaceState_eq_sum_loops (hC : TensorCat.IsPremodular ℂ θ)
    (hX : B.IsCoordinatesOf θ X) (L : PlaquetteCurves Γ P) {p : P} {G : ThickGraph Γ}
    (σ : Splittings B θ X) (htail : G.tail = b.1)
    (hbase : ∀ v, G.base v = ThickGraph.rootDart b.2 L.trivalent v)
    {f : InManifold C spaceManifoldOrientation → ℂ}
    (hf : IsRegionInvariant ℂ θ G.collarBody f)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    {R : M → InManifold C spaceManifoldOrientation}
    (hR : ∀ s, (R s).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube L p)
      (shapeFigure (slabRing (X s) true 2 0)))
    {ι : Type*} [Fintype ι] {a : ι → ℂ} {π : ι → (x : E ⊕ V) → T.SiteBasis Γ x}
    (ha : ∀ i, a i ≠ 0 → a i = entries (L.plaquetteOp T B b p) (π i) c)
    (hinj : ∀ i j, a i ≠ 0 → a j ≠ 0 → π i = π j → i = j)
    (hsurj : ∀ m, entries (L.plaquetteOp T B b p) m c ≠ 0 → ∃ i, a i ≠ 0 ∧ π i = m) :
    ∑ i, a i * f (spaceState G b L σ (π i)) =
      ∑ s, ((T.qdim s / ∑ t, T.qdim t * T.qdim t : ℝ) : ℂ) *
        f (unionGraph (spaceState G b L σ c) (R s)) := by
  classical
  have hval : ∀ m, entries (L.plaquetteOp T B b p) m c ≠ 0 →
      stateValue T b (spaceState G b L σ) f m = f (spaceState G b L σ m) := fun m hm =>
    if_pos fun v => (isAdmissibleAt_iff_of_plaquetteOp_ne_zero L _ b hm v).2 (hc v)
  have hloop : ∑ s, ((T.qdim s / ∑ t, T.qdim t * T.qdim t : ℝ) : ℂ) *
        f (unionGraph (spaceState G b L σ c) (R s)) =
      ∑ m, entries (L.plaquetteOp T B b p) m c * f (spaceState G b L σ m) := by
    simp only [map_unionGraph_slabRing_eq_loopColumn hC hX L σ htail hbase hf hc (hR _),
      apply_single_eq_entries, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h : entries (L.plaquetteOp T B b p) m c =
        ∑ s, ((T.qdim s / ∑ t, T.qdim t * T.qdim t : ℝ) : ℂ) *
          entries (L.loopOp T B b p s) m c := by
      simp only [entries, PlaquetteCurves.plaquetteOp, map_smul, map_sum, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, Complex.ofReal_div, div_eq_inv_mul]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← h]
    by_cases hm : entries (L.plaquetteOp T B b p) m c = 0
    · rw [hm, zero_mul, zero_mul]
    · rw [hval m hm]
  rw [hloop]
  refine Finset.sum_bij_ne_zero (fun i _ _ => π i)
    (fun _ _ _ => Finset.mem_univ _) (fun i _ hi j _ hj he => ?_) (fun m _ hm => ?_)
    fun i _ hi => ?_
  · exact hinj i j (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj) he
  · obtain ⟨i, hi, rfl⟩ := hsurj m (left_ne_zero_of_mul hm)
    exact ⟨i, Finset.mem_univ _, by rwa [ha i hi], rfl⟩
  · rw [ha i (left_ne_zero_of_mul hi)]

end LatticeConjectures.Skein

namespace HigherFusion.WalkerWang

open Patch (withCopy)

universe v w

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {P : Plaquette} {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {X : M → C}

/-- A configuration that is admissible at the nodes of a plaquette gives an admissible configuration
of the patch, with a suitable configuration of the copy. -/
theorem exists_isAdmissibleAt_patch {c : ∀ x : plaquetteSites S P, Fin (localDim T x)}
    (hc : ∀ i, IsAdmissibleAt S T c (visit S P i).node) :
    ∃ d, ∀ v, T.IsAdmissibleAt (Patch.prism (visitOri S P)) (patchBranching S P).1
      (withCopy d (patchConfig S T P c)) v :=
  Patch.exists_isAdmissibleAt_withCopy (plaquetteLoop S P).trivalent (patchBranching S P)
    fun i => isAdmissibleAt_patchConfig P i (hc i)

/-- **The plaquette term fuses a loop into a string net.** Let the configuration `c` be admissible
at the nodes of the plaquette and closed up by `d`. Then the column of the plaquette term at `c`
takes on every invariant `f` of ribbon graphs in the thickened patch the value of the loops `R s` of
the plaquette with the labels `s` beside the string net of `c`, weighted by `d_s / D²`. -/
theorem sum_plaquetteTerm_mul_spaceState (hC : TensorCat.IsPremodular ℂ θ)
    (hX : (mirrorBraiding B).IsCoordinatesOf θ X)
    {G : ThickGraph (Patch.prism (visitOri S P))} (σ : Splittings (mirrorBraiding B) θ X)
    (htail : G.tail = (patchBranching S P).1)
    (hbase : ∀ v, G.base v =
      ThickGraph.rootDart (patchBranching S P).2 (plaquetteLoop S P).trivalent v)
    {f : InManifold C spaceManifoldOrientation → ℂ} (hf : IsRegionInvariant ℂ θ G.collarBody f)
    {c : ∀ x : plaquetteSites S P, Fin (localDim T x)}
    (hc : ∀ i, IsAdmissibleAt S T c (visit S P i).node)
    {d : (y : Patch.Edge (loopLength S P) ⊕ (Bool × Fin (loopLength S P))) →
      T.SiteBasis (Patch.prism (visitOri S P)) y}
    (hd : ∀ v, T.IsAdmissibleAt (Patch.prism (visitOri S P)) (patchBranching S P).1
      (withCopy d (patchConfig S T P c)) v)
    {R : M → InManifold C spaceManifoldOrientation}
    (hR : ∀ s, (R s).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube (plaquetteLoop S P) ())
      (shapeFigure (slabRing (X s) true 2 0))) :
    ∑ c', plaquetteTerm S T B P (EuclideanSpace.single c 1) c' *
        f (spaceState G (patchBranching S P) (plaquetteLoop S P) σ
          (withCopy d (patchConfig S T P c'))) =
      ∑ s, ((T.qdim s / ∑ t, T.qdim t * T.qdim t : ℝ) : ℂ) *
        f (unionGraph (spaceState G (patchBranching S P) (plaquetteLoop S P) σ
          (withCopy d (patchConfig S T P c))) (R s)) := by
  classical
  have hadm : ∀ c', plaquetteTerm S T B P (EuclideanSpace.single c 1) c' ≠ 0 →
      ∀ i, IsAdmissibleAt S T c' (visit S P i).node := fun c' h => by
    rw [plaquetteTerm_apply_single (d := d)] at h
    exact (ite_ne_right_iff.1 h).1.1
  have hterm : ∀ c', (∀ i, IsAdmissibleAt S T c' (visit S P i).node) →
      plaquetteTerm S T B P (EuclideanSpace.single c 1) c' =
        entries ((plaquetteLoop S P).plaquetteOp T (mirrorBraiding B) (patchBranching S P) ())
          (withCopy d (patchConfig S T P c')) (withCopy d (patchConfig S T P c)) := fun c' hc' => by
    rw [plaquetteTerm_apply_single (d := d), if_pos ⟨hc', hc⟩]
  refine sum_mul_spaceState_eq_sum_loops hC hX (plaquetteLoop S P) σ htail hbase hf hd hR
    (fun c' h => hterm c' (hadm c' h)) (fun c₁ c₂ h₁ h₂ h => ?_) fun m hm => ?_
  · refine patchConfig_injOn P (hadm c₁ h₁) (hadm c₂ h₂) ?_
    rw [← withCopy_patchConfig c c₁, ← withCopy_patchConfig c c₂, ← Patch.withCopy_withCopy, h,
      Patch.withCopy_withCopy]
  · obtain ⟨c', hc', rfl⟩ := exists_withCopy_patchConfig_eq hm
    exact ⟨c', by rwa [hterm c' hc'], rfl⟩

end HigherFusion.WalkerWang
