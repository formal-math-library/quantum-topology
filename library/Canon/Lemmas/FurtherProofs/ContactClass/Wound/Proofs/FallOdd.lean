/-
The count of the triangles that the falling longitude cuts off.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CutTriangleOdd
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Generators
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.CutPosition

/-!
# The count at the falling longitude

In the triple of the lower circles, the longitude that winds `n` times forth and back, and the
cores, there is one triangle from the generator on the falling longitude over a generator of the
cores to that generator near the complex structure, when no periodic domain lies outside the
triangle that is cut off.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.IsFallRigid`: no domain outside the triangles.
* `FloerAnalysis.Surgery.WindingFrame.HasOneFall`: one triangle at all generators.
* `FloerAnalysis.Surgery.WindingFrame.HasOddFall`: odd numbers at all generators.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_nhds_hasOneFall`: near the complex structure some
  family of every generic set has one triangle at all generators.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d) {n : ℕ} {σ : Fin d → Circle} {k : ℕ}

/-- **The cut position** at the crossing of the falling longitude after `k` full turns. -/
theorem isCutPosition_fall (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n) :
    F.IsCutPosition (F.wound (bumpShift n)) σ (fallLevel F.s₀ n)
      (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k) (fallHeight n (F.turnsAt (σ F.μ) k)) := by
  obtain ⟨p, hp⟩ := id hσ
  obtain ⟨h1, h2⟩ := F.turnsAt_mem_Ioo (hp F.μ) hk
  have hπ := Real.two_pi_pos
  convert F.isCutPosition_wound hσ (F.exp_turnsAt (σ F.μ) k) ⟨?_, ?_⟩ using 2
  · rw [sub_sub_cancel, mul_div_cancel_left₀ _ hπ.ne']
  · have := mul_lt_mul_of_pos_left h2 hπ
    linarith
  · have := mul_pos hπ h1
    linarith

/-- The generator on the falling longitude in the bands. -/
theorem mk_fallTuple (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n) :
    (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j)) =
      SymmetricProductSpace.mk fun j =>
        F.band j (F.cutLevel σ (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k) j,
          F.cutHeight σ (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k)
            (fallHeight n (F.turnsAt (σ F.μ) k)) j) := by
  obtain ⟨p, hp⟩ := id hσ
  have hP := F.isCutPosition_fall hσ hk
  obtain ⟨h1, h2⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
  refine congrArg _ (funext fun j => ?_)
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [fallTuple, update_self, F.wound_self_exp _ (hP.abs_height_lt.trans (by norm_num)),
      bumpShift, h2, cutLevel, cutHeight, if_pos rfl, if_pos rfl, sub_eq_add_neg]
  · rw [fallTuple, update_of_ne hj, ← hP.exp_cutLevel j, F.wound_exp _ hj, cutHeight, if_neg hj]

omit [RiemannSurface S] in
/-- The distinguished point in the bands. -/
theorem woundTheta_eq : F.woundTheta (bumpShift n) =
    SymmetricProductSpace.mk fun j => F.band j (F.cutVertex (fallLevel F.s₀ n) j, 0) := by
  rw [woundTheta]
  refine congrArg _ (funext fun j => ?_)
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [thetaAngle, if_pos rfl, F.wound_self_exp _ (by norm_num), add_bumpShift _ _ (by norm_num),
      cutVertex, if_pos rfl]
  · rw [thetaAngle, if_neg hj, F.wound_exp _ hj, cutVertex, if_neg hj, translateHeight,
      Real.sin_pi, zero_div]

variable [Nonempty S] {w : S}
  (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)

/-- *No domain outside the triangles* of the falling longitude. -/
def IsFallRigid : Prop :=
  ∀ σ k, IsCrossingTuple (range ∘ F.lower) F.core σ → k < n →
    IsRigidOutside (M := F.bumpTriple n hw) F σ (fallLevel F.s₀ n)
      (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k) (fallHeight n (F.turnsAt (σ F.μ) k)) 0 1 2

/-- *One triangle at the falling longitude*: for the family `K` there is one triangle from each
generator on the falling longitude, with the distinguished point, to the generator of the cores
below it. -/
def HasOneFall (K : (F.bumpTriple n hw).FamilyOn) : Prop :=
  ∀ (σ : Fin d → Circle) (k : ℕ) (m : Fin (F.bumpTriple n hw).k)
    (x : (F.bumpTriple n hw).Generator 0 1) (y : (F.bumpTriple n hw).Generator 1 2)
    (v : (F.bumpTriple n hw).Generator 0 2), IsCrossingTuple (range ∘ F.lower) F.core σ → k < n →
    (x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j)) →
    y.1 = F.woundTheta (bumpShift n) → (v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j)) →
    {u | ∃ ψ : (F.bumpTriple n hw).TriClass x y v,
      IsTriangleMultiplicity ((F.bumpTriple n hw).w m) ψ 0 ∧
      (∀ μ, IsTriangleIndex (range ∘ (F.bumpTriple n hw).curve 0)
        (range ∘ (F.bumpTriple n hw).curve 1) (range ∘ (F.bumpTriple n hw).curve 2) ψ μ ↔ μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin (F.bumpTriple n hw).d → ℂ) K ψ}.ncard = 1

/-- *Odd triangles at the falling longitude*: for the family `K` the triangles from each generator
on the falling longitude, with the distinguished point, to the generator of the cores below it are
odd in number. -/
def HasOddFall (K : (F.bumpTriple n hw).FamilyOn) : Prop :=
  ∀ (σ : Fin d → Circle) (k : ℕ) (m : Fin (F.bumpTriple n hw).k)
    (x : (F.bumpTriple n hw).Generator 0 1) (y : (F.bumpTriple n hw).Generator 1 2)
    (v : (F.bumpTriple n hw).Generator 0 2), IsCrossingTuple (range ∘ F.lower) F.core σ → k < n →
    (x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j)) →
    y.1 = F.woundTheta (bumpShift n) → (v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j)) →
    triangleLevelCount (range ∘ (F.bumpTriple n hw).curve 0) (range ∘ (F.bumpTriple n hw).curve 1)
      (range ∘ (F.bumpTriple n hw).curve 2) ((F.bumpTriple n hw).w m) K x.1 y.1 v.1 0 = 1

variable {F hw} in
/-- One triangle is an odd number of them. -/
theorem HasOneFall.hasOddFall {K : (F.bumpTriple n hw).FamilyOn} (h : F.HasOneFall hw K) :
    F.HasOddFall hw K := fun σ k m x y v hσ hk hx hy hv => by
  refine (congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2)) (Set.ext fun u => exists_congr fun ψ =>
    ?_)).trans ((congrArg _ (h σ k m x y v hσ hk hx hy hv)).trans Nat.cast_one)
  have : Subsingleton (Fin (F.bumpTriple n hw).k) := inferInstanceAs (Subsingleton (Fin 1))
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(h2 0).2 rfl, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2,
    (F.bumpTriple n hw).isWFreeTriangle_of_zero (fun i => by rwa [Subsingleton.elim i m]) m, h3⟩⟩

variable (hfar : ∀ j (r : ℝ × ℝ), |r.2| ≤ 1 / 2 → F.band j r ≠ w) (hrig : F.IsFallRigid hw)
include hfar hrig

/-- **One generator**: there is eventually one triangle. -/
theorem eventually_fall (Δ : MultiAnalyticData (F.bumpTriple n hw))
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n)
    {x : (F.bumpTriple n hw).Generator 0 1} {y : (F.bumpTriple n hw).Generator 1 2}
    {v : (F.bumpTriple n hw).Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
    (hy : y.1 = F.woundTheta (bumpShift n))
    (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j)) (m : Fin (F.bumpTriple n hw).k)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (F.bumpTriple n hw).d → ℂ)
      (SymmetricProductSpace (F.bumpTriple n hw).Surface (F.bumpTriple n hw).d)}
    (hJ : ∀ i j, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (hlim : ∀ j, Tendsto (fun i => J i j) atTop (𝓝 (complexStructurePath
      (SymmetricProductSpace (F.bumpTriple n hw).Surface (F.bumpTriple n hw).d))))
    {K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (F.bumpTriple n hw).d → ℂ)
      (SymmetricProductSpace (F.bumpTriple n hw).Surface (F.bumpTriple n hw).d)}
    (hK : ∀ i, IsTriangleFamily (range ∘ (F.bumpTriple n hw).curve 0)
      (range ∘ (F.bumpTriple n hw).curve 1) (range ∘ (F.bumpTriple n hw).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (J i 0) (J i 1) (J i 2) 1 (K i))
    (hKlim : Tendsto K atTop (𝓝 fun _ => complexStructure
      (SymmetricProductSpace (F.bumpTriple n hw).Surface (F.bumpTriple n hw).d))) :
    ∀ᶠ i in atTop, {u | ∃ ψ : (F.bumpTriple n hw).TriClass x y v,
      IsTriangleMultiplicity ((F.bumpTriple n hw).w m) ψ 0 ∧
      (∀ μ, IsTriangleIndex (range ∘ (F.bumpTriple n hw).curve 0)
        (range ∘ (F.bumpTriple n hw).curve 1) (range ∘ (F.bumpTriple n hw).curve 2) ψ μ ↔ μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin (F.bumpTriple n hw).d → ℂ) (K i) ψ}.ncard = 1 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hP := F.isCutPosition_fall hσ hk
  have hout : ∀ (i : Fin 1) m, (F.bumpTriple n hw).w i ∉ F.band m '' F.cutRegion σ
      (fallLevel F.s₀ n) (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k)
      (fallHeight n (F.turnsAt (σ F.μ) k)) m :=
    fun _ m ⟨r, hr, he⟩ => hfar m r (hP.abs_snd_le hr) he
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) 1
  have hx' := hx.trans (F.mk_fallTuple hσ hk)
  have hy' := hy.trans F.woundTheta_eq
  have hv' := hv.trans (congrArg _ (funext fun j => (hP.band_level_zero j).symm))
  filter_upwards [IsCutPosition.eventually_ncard_eq_one (M := F.bumpTriple n hw) (i := 0) (j := 1)
    (l := 2) hP rfl rfl hout (by decide) (by decide) (by decide) (hrig σ k hσ hk) hx' hy' hv' Δ
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hfred hindex hJ hlim hK hKlim]
    with i hi
  rw [← IsCutPosition.rigidTriangles_eq (M := F.bumpTriple n hw) (i := 0) (j := 1) (l := 2) hP rfl
    rfl hout (by decide) (by decide) (by decide) (hrig σ k hσ hk) hx' hy' hv' Δ (hK i)] at hi
  refine (congrArg Set.ncard (Set.ext fun u => exists_congr fun ψ => ?_)).trans hi
  have : Subsingleton (Fin (F.bumpTriple n hw).k) := inferInstanceAs (Subsingleton (Fin 1))
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(F.bumpTriple n hw).isWFreeTriangle_of_zero fun i => by
    rwa [Subsingleton.elim i m], h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨(h1 m 0).2 rfl, h2, h3⟩⟩

/-- **All generators**: near the complex structure every generic set has a family with one triangle
at the falling longitude. -/
theorem exists_nhds_hasOneFall (Δ : MultiAnalyticData (F.bumpTriple n hw)) :
    ∃ O ∈ 𝓝 (complexStructurePath
        (SymmetricProductSpace (F.bumpTriple n hw).Surface (F.bumpTriple n hw).d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ (F.bumpTriple n hw).curve 0)
        (range ∘ (F.bumpTriple n hw).curve 1) (range ∘ (F.bumpTriple n hw).curve 2) Δ.marked
        Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P → ∃ K, P K ∧ F.HasOneFall hw K := by
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  have hfin : {σ : Fin d → Circle | IsCrossingTuple (range ∘ F.lower) F.core σ}.Finite :=
    (Set.Finite.pi fun j => finite_iUnion fun i => (finite_crossings F.isCurveFamily_lower
      F.isCurveFamily_core F.crosses_lower_core i j).image Prod.snd).subset fun σ ⟨p, hp⟩ j _ =>
        (hp j).elim fun u hu => mem_iUnion.2 ⟨p j, (u, σ j), hu, rfl⟩
  have : Finite ((F.bumpTriple n hw).Generator 0 1) :=
    ((F.bumpTriple n hw).pair 0 1 (by decide)).finite_generator
  have : Finite ((F.bumpTriple n hw).Generator 1 2) :=
    ((F.bumpTriple n hw).pair 1 2 (by decide)).finite_generator
  have : Finite ((F.bumpTriple n hw).Generator 0 2) :=
    ((F.bumpTriple n hw).pair 0 2 (by decide)).finite_generator
  refine exists_nhds_forall_generic (hJ₀ 0 1).1 (hJ₀ 1 2).1 fun J hJ hlim K hK hKlim => ?_
  have h := hfin.eventually_all.2 fun σ hσ => (finite_Iio n).eventually_all.2 fun k hk =>
    eventually_all.2 fun m => eventually_all.2 fun x => eventually_all.2 fun y =>
      eventually_all.2 fun v => eventually_imp_distrib_left.2 fun hx =>
        eventually_imp_distrib_left.2 fun hy => eventually_imp_distrib_left.2 fun hv =>
          F.eventually_fall hw hfar hrig Δ hσ hk (x := x) (y := y) (v := v) hx hy hv m hJ hlim hK
            hKlim
  filter_upwards [h] with i hi σ k m x y v hσ hk hx hy hv
  exact hi σ hσ k hk m x y v hx hy hv

end FloerAnalysis.Surgery.WindingFrame

end
