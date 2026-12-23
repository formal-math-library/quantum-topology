/-
The signed count of the strips of a family is the count of its solutions with their signs.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedContinuation
import Canon.Lemmas.FloerTheory.OrientationTransport.StripSign
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationMap

/-!
# The signs of the strips of a family

A regular family of paths over the strip has a sign at each solution, computed from a system of
orientations for tamed paths.  Transport of the orientations along the cuts of the family gives the
same sign, so the signed count of strips is the count of the solutions with these signs.

## Main definitions

* `FurtherProofs.ContactClass.memberCount õ m K S`: the count of the solutions with their signs.

## Main results

* `FurtherProofs.ContactClass.hasStripSign_memberSign`: the signs agree.
* `FurtherProofs.ContactClass.signedStripCount_eq_finsum`: the signed count is a sum of signs.
* `FurtherProofs.ContactClass.signedStripCount_eq_memberCount`: the counts agree.
-/

open scoped Manifold ContDiff ENNReal
open Set FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.Degeneration
  FloerAnalysis.Orientation HeegaardFloer
open FloerAnalysis.AnalyticBridge (pointed data)
open FarFloer.ContactIndependence (HasStripSign emptyBorder cutPath stripSign signedStripCount)

noncomputable section

namespace FurtherProofs.ContactClass

/-- A count over the classes with a property is the count over the pairs of a class and a point. -/
theorem finsum_ite_finsum_mem_eq {C U : Type*} {P : C → Prop} [DecidablePred P] {M : C → Set U}
    (w : C → U → ℤ) [Finite (Σ φ : {φ // P φ}, M φ.1)] :
    (∑ᶠ φ, if P φ then ∑ᶠ u ∈ M φ, w φ u else 0) =
      ∑ᶠ t : Σ φ : {φ // P φ}, M φ.1, w t.1.1 t.2.1 := by
  let S : Set (C × U) := {p | P p.1 ∧ p.2 ∈ M p.1}
  let e : (Σ φ : {φ // P φ}, M φ.1) ≃ S :=
    { toFun := fun t => ⟨(t.1.1, t.2.1), t.1.2, t.2.2⟩
      invFun := fun p => ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite S := .of_equiv _ e
  have h := finsum_comp_equiv e (f := fun p : S => w p.1.1 p.1.2)
  refine Eq.trans ?_ h.symm
  rw [finsum_set_coe_eq_finsum_mem (f := fun p : C × U => w p.1 p.2), finsum_mem_def,
    finsum_curry _ ((toFinite S).subset support_indicator_subset)]
  refine finsum_congr fun φ => ?_
  split_ifs with hφ
  · rw [finsum_mem_def]
    refine finsum_congr fun u => ?_
    by_cases hu : u ∈ M φ
    · rw [indicator_of_mem hu, indicator_of_mem (show (φ, u) ∈ S from ⟨hφ, hu⟩)]
    · rw [indicator_of_notMem hu, indicator_of_notMem fun h => hu h.2]
  · exact (finsum_eq_zero_of_forall_eq_zero fun u => indicator_of_notMem (fun h => hφ h.1) _).symm

section Pointed

variable {D : PointedDiagram}

/-- The number of the solutions of index zero of a family of paths between two generators in `S`,
counted with their signs, for each multiplicity at a basepoint. -/
def memberCount (õ : TamedOrientations D) (m : Fin D.k)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : Set D.Generator) (x y : S) (n : ℤ) : ℤ :=
  DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
    (fun a b (t : Point (familyPoints K) a b) =>
      FarFloer.Signs.memberSign (a := a) (b := b) õ K t.1.1 t.2.1) (D.w m) x.1 y.1 n

variable {A : AnalyticData D}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : FramedTori (d := D.d) (TR.lowerTorus D) (TR.upperTorus D)} {T : ℝ}

/-- A regular solution over a class of index zero has an invertible linearisation. -/
theorem exists_isMemberRep_point (hF : F.ExtendsLocally)
    (hS : IsStraightJoining (TR.lowerTorus D) (TR.upperTorus D) K T)
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
    {a b : D.Generator} (t : Point (familyPoints K) a b)
    (hm : IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 t.2.1) :
    ∃ r, FarFloer.Signs.IsMemberRep K t.1.1 t.2.1 0 r ∧
      (noBorder D.d).IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections D.d)
        (stripTargets D.d) (stripForms D.d) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hm
  obtain ⟨hsm, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A h hK t.2.2
  have hf := isDecayingSection_rep hc hsm hends hξ
  have hbij := bijective_fderiv_equation_of_isRegularMember h hK hp hp' t.2.2 hm
    (fun _ _ _ _ _ _ hc _ hξ hs =>
      (finrank_ker_of_surjective h hK hp hp' t.2.2 hc hξ hs t.1.2).imp id Nat.cast_eq_zero.1) hc hξ
  have hr := FarFloer.Signs.isMemberRep_chartMember (τ := 0) hS hc t.2.2 hf (by
    rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  have e : (fun t => K (t + 0)) = K := by simp
  rw [e] at hr
  refine ⟨_, hr, isFraming_noBorder hp hp' hF hS.toIsTamedJoining hr.isOver ?_⟩
  rwa [← hS.fderiv_eq hp hp' hc t.2.2.2.choose hf fun q hq => hξ.2 q hq]

end Pointed

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
  {J J' : D.StructurePath} {K : ℝ → D.StructurePath} {T : ℝ} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (hJ : (data D hd).IsPath J) (hjoin : IsPathJoining K J J' (|T| + 1))
  (hK : ∀ t, (data D hd).IsPath (K t))
  (hstrip : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ
    J J' T fun s t => K t s) {or : D.Orientations}
include hJ hjoin hK hstrip

/-- **The sign of a strip** of index zero that is regular.  Over its class the system of
orientations for tamed paths may differ by a sign. -/
theorem hasStripSign_memberSign {õ : TamedOrientations (pointed D hd)} {x y : D.Generator}
    (t : Point (familyPoints (D := pointed D hd) K) x y)
    (hm : IsRegularMember 3 K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 t.2.1)
    {ε : ℤ} (hε : ∀ r b, r.IsOver t.1.1 →
      b.IsFraming (r.operator J) (stripSections _) (stripTargets _) (stripForms _) →
        CoherentOrientation.sign or t.1.1 J r b = ε * õ.sign t.1.1 J r b) :
    HasStripSign or J (fun s t => K t s) T t.1.1 t.2.1
      (ε * FarFloer.Signs.memberSign (a := x) (b := y) õ K t.1.1 t.2.1) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨F, hF⟩ := exists_framedTori (pointed D hd).isCurveFamily_lower
    (pointed D hd).isCurveFamily_upper (pointed D hd).crosses (pointed D hd).contMDiff_lower
    (pointed D hd).contMDiff_upper
  have hS := FarFloer.Signs.Degeneration.isStraightJoining_of_family (data D hd) hjoin hK
  have hI := isTamedPath_complexPath (pointed D hd)
  obtain ⟨r, hr, hb⟩ := exists_isMemberRep_point hF hS hjoin hK hp ENNReal.ofNat_ne_top t hm
  have e : (fun t => K (t + 0)) = K := by simp
  have hJt := FarFloer.Signs.isTamedPath_of_isPath (A := data D hd) hJ
  obtain ⟨f, hf⟩ := hJt.exists_framing hF hr.isOver
  obtain ⟨σ, hσ⟩ := FloerTheory.OrientationTransport.exists_transportSign_cutPath hstrip hr.isOver f
    (noBorder _)
  have h0 : emptyBorder (D.genus + 1 - 1) = noBorder _ := eq_noBorder rfl rfl
  have key := FarFloer.ContactIndependence.familySign_eq_mul_of_cutPath (o := õ) hI hF
    hS.toIsTamedJoining hjoin.eq_bot hJt (fun c hc => isTamedPath_scaledPath (data D hd) hJ hc)
    hr.isOver hf hb hσ
  rw [FarFloer.Signs.memberSign_eq hI hF hS.toIsTamedJoining hr (by rwa [e]), e, key,
    mul_left_comm, ← hε r f hr.isOver hf]
  refine ⟨hJ, t.2.2, r, f, σ, hr.isOver, fun q hq => ?_, by simpa using hr.linearization, ?_, hf,
    h0.symm ▸ hσ, rfl⟩
  · rw [hr.map_eq q hq, add_zero, Transverse.diskExtension_stripPoint]
  · rw [h0]
    exact hb

omit hJ hjoin hK [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The signed count of strips** is the sum of their signs. -/
theorem signedStripCount_eq_finsum {x y : D.Generator}
    {ε : Point (familyPoints (D := pointed D hd) K) x y → ℤ}
    (hε : ∀ t, HasStripSign or J (fun s t => K t s) T t.1.1 t.2.1 (ε t)) (n : ℤ)
    [Finite (DiscLevels.Counted (fun a b (t : Point (familyPoints (D := pointed D hd) K) a b) =>
      t.1.1) D.basepoint x y n)] :
    signedStripCount D.basepoint or J (fun s t => K t s) T x y n =
      ∑ᶠ t : DiscLevels.Counted (fun a b (t : Point (familyPoints (D := pointed D hd) K) a b) =>
        t.1.1) D.basepoint x y n, ε t.1 := by
  classical
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have hiff : ∀ φ : Cls D.lower D.upper x y,
      ((∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ μ ↔ μ = 0) ∧
        ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ k ↔ k = n) ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n := fun φ =>
    ⟨fun h => ⟨(h.1 0).2 rfl, (h.2 n).2 rfl⟩, fun h =>
      ⟨fun μ => ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique h'
        h.1, fun e => e ▸ h.1⟩,
        fun k => ⟨fun h' => (existsUnique_mult φ hz).unique h' h.2, fun e => e ▸ h.2⟩⟩⟩
  let e : (Σ φ : {φ : Cls D.lower D.upper x y //
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ μ ↔ μ = 0) ∧
        ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ k ↔ k = n},
        ↥(familyPoints (D := pointed D hd) K x y φ.1)) ≃
      DiscLevels.Counted (fun a b (t : Point (familyPoints (D := pointed D hd) K) a b) => t.1.1)
        D.basepoint x y n :=
    { toFun := fun t => ⟨⟨⟨t.1.1, ((hiff _).1 t.1.2).1⟩, t.2⟩, ((hiff _).1 t.1.2).2⟩
      invFun := fun t => ⟨⟨t.1.1.1, (hiff _).2 ⟨t.1.1.2, t.2⟩⟩, t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := Finite.of_equiv _ e.symm
  refine (finsum_ite_finsum_mem_eq (M := familyPoints (D := pointed D hd) K x y)
    fun φ u => stripSign or J (fun s t => K t s) T φ u).trans ?_
  refine Eq.trans ?_ (finsum_comp_equiv e)
  refine finsum_congr fun t => ?_
  exact (congrArg (fun S : Set ℤ => ∑ᶠ ε ∈ S, ε) (eq_singleton_iff_unique_mem.2 ⟨hε (e t).1,
    fun δ hδ => FarFloer.ContactIndependence.hasStripSign_unique hstrip hδ (hε (e t).1)⟩)).trans
      finsum_mem_singleton

/-- **The signed count of strips** is the count of the solutions with their signs. -/
theorem signedStripCount_eq_memberCount {õ : TamedOrientations (pointed D hd)}
    (hõ : ∀ ⦃x y : D.Generator⦄ (φ : Cls D.lower D.upper x y) J r b, (data D hd).IsPath J →
      r.IsOver φ → b.IsFraming (r.operator J) (stripSections _) (stripTargets _) (stripForms _) →
        õ.sign φ J r b = CoherentOrientation.sign or φ J r b)
    (hm : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      ∀ u ∈ familyPoints (D := pointed D hd) K x y φ,
        IsRegularMember 3 K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    {G : Set D.Generator} (x y : G) (n : ℤ)
    [Finite (DiscLevels.Counted (fun a b (t : Point (familyPoints (D := pointed D hd) K) a b) =>
      t.1.1) D.basepoint x.1 y.1 n)] :
    signedStripCount D.basepoint or J (fun s t => K t s) T x.1 y.1 n =
      memberCount õ (0 : Fin 1) K G x y n :=
  signedStripCount_eq_finsum hd hstrip (fun t => one_mul (FarFloer.Signs.memberSign (a := x.1)
    (b := y.1) õ K t.1.1 t.2.1) ▸ hasStripSign_memberSign hd hJ hjoin hK hstrip t
      (hm _ _ _ _ t.2.2) fun _ _ hr hb => (hõ _ _ _ _ hJ hr hb).symm.trans (one_mul _).symm) n

end FurtherProofs.ContactClass

end
