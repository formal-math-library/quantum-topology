/-
The matrices of the discs with a condition in the suspension of a larger manifold.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Dots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.PairEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalMatrices

/-!
# Dots of the total space

Discs whose centre lies in a fibre of a complex function are isolated by the two real equations of
this condition.  If they lie in a manifold that an extension carries, then they are the discs with
this condition there, with the same signs.  So the matrix of those discs of the suspension of a
larger manifold that lie in the suspension of the manifold itself, over one corner, is the dot on
the Floer complex of the manifold.

## Main results

* `SeidelSmith.MeanCondition.IsGermAt.cutSign_eq`: the sign of an isolated disc, by any condition
  near it.
* `SeidelSmith.cutCount_comp_eq_dotCount`: the numbers of discs with a condition in an extension.
* `SeidelSmith.IsComparison.cornerMap_cutCount`: their matrix over a corner is the dot.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Function
open EmbeddedKahler (IsCutOutWithIndex)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

section Sign

variable {d k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- The sign of an isolated disc is that of the derivative of each mean that the conditions are near
the disc. -/
theorem MeanCondition.IsGermAt.cutSign_eq [T2Space X] {a a' : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (a : X) a'} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G u) :
    cutSign o J φ G u = fieldSign o J φ u (h.slope (stripForm u)) := by
  have key : ∀ ε, HasCutSign o J φ G u ε ↔ HasFieldSign o J φ u (h.slope (stripForm u)) ε :=
    fun ε => ⟨fun hε => hε.hasFieldSign hp hp' hα hβ hT hJ hF hu (hT.isRegularOfIndex hJ
      hJ.complex.1 a.2 a'.2 hu hp hp' hε.choose_spec.2.isCutOutWithIndex) hh, fun hε => ⟨h, hh, hε⟩⟩
  classical
  exact if_congr (key 1) rfl (if_congr (key (-1)) rfl rfl)

end Sign

namespace PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {h h' : PointCondition d X} {c c' : ℂ} (hs : h.source = h'.source)
  (hf : ∀ x ∈ h'.source, h.toFun x - c = h'.toFun x - c')

include hf

/-- Functions that differ by a constant have one derivative. -/
theorem form_eq_of_sub_eq {x : X} (hx : x ∈ h'.source) : h.form x = h'.form x := by
  have h1 : h.toFun =ᶠ[𝓝 x] fun y => h'.toFun y + (c - c') := by
    filter_upwards [h'.isOpen_source.mem_nhds hx] with y hy
    linear_combination hf y hy
  have h2 := ((h'.contMDiffOn.contMDiffAt (h'.isOpen_source.mem_nhds hx)).mdifferentiableAt
    (by simp)).hasMFDerivAt.add (hasMFDerivAt_const (I := 𝓘(ℝ, Fin d → ℂ)) (c - c') x)
  exact h1.mfderiv_eq.trans (h2.mfderiv.trans (add_zero _))

include hs

/-- Functions that differ by a constant have the same fibres. -/
theorem fibre_eq_of_sub_eq : h.fibre c = h'.fibre c' :=
  Set.ext fun x => (and_congr_left' (by rw [hs])).trans
    (and_congr_right fun hx => by rw [← sub_eq_zero, hf x hx, sub_eq_zero])

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **Conditions whose functions differ by a constant** have the same numbers of discs. -/
theorem dotCount_eq_of_sub_eq (o : CoherentOrientation 𝒥 Tα Tβ) (x y : ↥(Tα ∩ Tβ)) :
    h.dotCount o J c x y = h'.dotCount o J c' x y := by
  have hm (φ : WhitneyClass Tα Tβ (x : X) y) : h.members J c φ = h'.members J c' φ := by
    simp only [members, fibre_eq_of_sub_eq hs hf]
  refine finsum_congr fun φ => (congrArg (fun S => ∑ᶠ u ∈ S, h.dotSign o J φ u) (hm φ)).trans
    (finsum_mem_congr rfl fun u hu => ?_)
  have hb (r : StripRep d X) (hr : ∀ p ∈ HeegaardFloer.strip, r.map p = stripForm u p) :
      h.border r centre = h'.border r centre := by
    simp only [border, form_eq_of_sub_eq hf (x := r.map centre)
      ((hr _ centre_mem_strip).symm ▸ hu.2.1)]
    rfl
  have key : ∀ ε, h.HasDotSign o J φ u ε ↔ h'.HasDotSign o J φ u ε := fun ε =>
    and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ =>
      and_congr_right fun hr => by rw [hb r hr]
  classical
  exact if_congr (key 1) rfl (if_congr (key (-1)) rfl rfl)

end PointCondition

section Extension

variable {d : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {j : C(Z, X)}
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Aα Aβ : Set Z} {Tα Tβ : Set X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {h : IsCrossedSection (trivialSplitting d) 0 j (fun _ => 0) K J Aα Aβ Tα Tβ}
  {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) Aα Aβ}
  {x y : ↥(Aα ∩ Aβ)} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
  (hj : IsChartExtension (Fin d → ℂ) j) (ho : h.IsRestriction o o') (hJ𝒥 : J ∈ 𝒥)
  {P : PointCondition d X} {G : C(closedBall (0 : ℂ) 1, X) → Fin 2 → ℝ}
include hp hp' hα hβ hT hJ hF hj ho hJ𝒥

/-- **Discs with a condition** have the sign that they have in the extension, where the two
equations of the condition isolate them. -/
theorem cutSign_comp_eq_dotSign [T2Space X] {φ : WhitneyClass Aα Aβ (x : Z) y}
    {w : C(closedBall (0 : ℂ) 1, Z)} (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) K Aα Aβ (x : Z) y φ) {k : ℕ}
    (hcut : IsCutOutWithIndex K φ w k)
    (hP : j (stripForm w PointCondition.centre) ∈ P.source)
    (hs : Surjective (P.form (j (stripForm w PointCondition.centre))))
    (hG : ∀ᶠ u in 𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (h.point x : X) (h.point y)
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ)] (j.comp w),
        G u = PointCondition.parts (P.toFun (stripForm u PointCondition.centre))) :
    cutSign (x := h.point x) (y := h.point y) o J (crossedClass h.mapsTo_fst h.mapsTo_snd φ) G
      (j.comp w) = (P.comap h.contMDiff).dotSign o' K φ w := by
  have hc : stripForm (j.comp w) PointCondition.centre = j (stripForm w PointCondition.centre) :=
    MaslovTransport.diskExtension_comp _ w _
  have hu : j.comp w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (h.point x : X) (h.point y)
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) := h.comp_mem_moduliSpace hJ.1 hw
  have hg : P.mean.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (h.point x : X) (h.point y)
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ)) G (j.comp w) :=
    ⟨PointCondition.isDefinedAt_mean.2 (hc ▸ ⟨hP, hs⟩), hG.mono fun u hu =>
      hu.trans PointCondition.value_mean.symm⟩
  have hsl : P.mean.slope (stripForm (j.comp w)) = (P.comap h.contMDiff).mean.slope (stripForm w) :=
    funext fun v => by
      rw [PointCondition.slope_mean (hc ▸ hP), PointCondition.slope_mean hP,
        P.form_comap h.contMDiff hP, hj.mfderiv_eq, hc]
      rfl
  rw [hg.cutSign_eq hp hp' hα hβ hT hJ hF hu, hsl, ← PointCondition.fieldSign_mean hK hP]
  classical
  have key := fun ε => (hasFieldSign_comp_iff hj ho hJ𝒥 hJ.1 hw hcut
    (Λ := (P.comap h.contMDiff).mean.slope (stripForm w)) (ε := ε)).symm
  exact if_congr (key 1) rfl (if_congr (key (-1)) rfl rfl)

/-- **The numbers of discs with a condition** are those of the extension, where the two equations of
the condition isolate them, if these discs lie in the manifold. -/
theorem cutCount_comp_eq_dotCount [T2Space X] (hα' : j '' Aα = Tα) (hβ' : j '' Aβ = Tβ)
    (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) (hreg : IsRegularFor K Aα Aβ) {c : ℂ}
    (hfin : ((P.comap h.contMDiff).rigidMembers K Aα Aβ c x y).Finite)
    (hs : ∀ w, IsDiscBetween Aα Aβ K x y w →
      j (stripForm w PointCondition.centre) ∈ P.fibre c →
        Surjective (P.form (j (stripForm w PointCondition.centre))))
    {S : Set C(closedBall (0 : ℂ) 1, X)}
    (hS : ∀ u, IsDiscBetween Tα Tβ J (j x) (j y) u → (u ∈ S ↔ (∀ z, u z ∈ range j) ∧
      stripForm u PointCondition.centre ∈ P.fibre c))
    (hG : ∀ φ, ∀ u ∈ S, ∀ᶠ v in 𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (h.point x : X) (h.point y)
      φ] u, G v = PointCondition.parts (P.toFun (stripForm v PointCondition.centre))) :
    cutCount o J G S (h.point x) (h.point y) = (P.comap h.contMDiff).dotCount o' K c x y := by
  have hi := hj.isOpenEmbedding.injective
  have hc (w : C(closedBall (0 : ℂ) 1, Z)) : stripForm (j.comp w) PointCondition.centre =
      j (stripForm w PointCondition.centre) := MaslovTransport.diskExtension_comp _ w _
  let f := (P.comap h.contMDiff).signAt (x := x) (y := y) o' K c
  let g := fun t : WhitneyClass Tα Tβ (h.point x : X) (h.point y) × C(closedBall (0 : ℂ) 1, X) =>
    (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (h.point x : X) (h.point y) t.1).indicator
      (cutSign o J t.1 G) t.2
  let E : WhitneyClass Aα Aβ (x : Z) y × C(closedBall (0 : ℂ) 1, Z) →
      WhitneyClass Tα Tβ (h.point x : X) (h.point y) × C(closedBall (0 : ℂ) 1, X) := fun t =>
    (crossedClass h.mapsTo_fst h.mapsTo_snd t.1, j.comp t.2)
  have key : ∀ t, t.2 ∈ (P.comap h.contMDiff).members K c t.1 → f t = g (E t) := by
    rintro ⟨φ, w⟩ ht
    have hu := h.comp_mem_moduliSpace hJ.1 ht.1
    have hd := ((mem_moduliSpace_iff hK x.2 y.2).1 ht.1).1
    have huS : j.comp w ∈ S := (hS _ ((mem_moduliSpace_iff hJ.1 (h.point x).2
      (h.point y).2).1 hu).1).2 ⟨fun z => mem_range_self _, (hc w).symm ▸ ht.2⟩
    obtain ⟨k, hk⟩ := hreg x x.2 y y.2 φ w ht.1
    refine (indicator_of_mem ht _).trans (Eq.trans ?_
      (indicator_of_mem (show j.comp w ∈ S ∩ _ from ⟨huS, hu⟩) _).symm)
    exact (cutSign_comp_eq_dotSign hp hp' hα hβ hT hJ hF hj ho hJ𝒥 hK ht.1 hk ht.2.1
      (hs w hd ht.2) (hG _ _ huS)).symm
  have hm : ∀ t ∈ support f, t.2 ∈ (P.comap h.contMDiff).members K c t.1 :=
    fun t ht => mem_of_indicator_ne_zero ht
  have hinj : InjOn E (support f) := by
    rintro ⟨φ, w⟩ ht ⟨φ', w'⟩ ht' h12
    obtain rfl : w = w' := ContinuousMap.ext fun z =>
      hi (DFunLike.congr_fun (congrArg Prod.snd h12) z)
    exact Prod.ext ((hm _ ht).1.2.2.1.symm.trans (hm _ ht').1.2.2.1) rfl
  have hmaps : MapsTo E (support f) (support g) := fun t ht => by
    rw [mem_support, ← key t (hm t ht)]
    exact ht
  have hsurj : SurjOn E (support f) (support g) := by
    rintro ⟨ψ, u⟩ ht
    obtain ⟨huS, hu⟩ : u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (h.point x : X) (h.point y) ψ :=
      mem_of_indicator_ne_zero ht
    obtain ⟨hd, hψ⟩ := (mem_moduliSpace_iff hJ.1 (h.point x).2 (h.point y).2).1 hu
    obtain ⟨hr, hPu⟩ := (hS u hd).1 huS
    obtain ⟨w, hw, rfl⟩ := exists_isDiscBetween_of_range hj h.intertwinesPaths hα' hβ' hd hr
    have hE : E (Quot.mk _ ⟨w, hw.isWhitneyDisk⟩, w) = (ψ, j.comp w) := Prod.ext hψ rfl
    have hw' : w ∈ (P.comap h.contMDiff).members K c (Quot.mk _ ⟨w, hw.isWhitneyDisk⟩) :=
      ⟨(mem_moduliSpace_iff hK x.2 y.2).2 ⟨hw, rfl⟩, (congrArg (· ∈ P.fibre c) (hc w)).mp hPu⟩
    refine ⟨_, ?_, hE⟩
    rw [mem_support, key _ hw', hE]
    exact ht
  have hf : (support f).Finite := PointCondition.finite_support_signAt hfin
  have hg : (support g).Finite := (hf.image E).subset hsurj
  have h1 : cutCount o J G S (h.point x) (h.point y) = ∑ᶠ t, g t := by
    rw [finsum_curry g hg]
    exact finsum_congr fun φ => finsum_mem_def _ _
  rw [h1, PointCondition.dotCount_eq_finsum hf, ← finsum_mem_support, ← finsum_mem_support f]
  exact (finsum_mem_eq_of_bijOn E ⟨hmaps, hinj, hsurj⟩ fun t ht => key t (hm t ht)).symm

end Extension

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [TopologicalSpace X]
  [T2Space X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {j : M → X} {L V : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  (hA : IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A))
  (hj : IsChartExtension (Fin d → ℂ) j) (hA𝒥 : A ∈ 𝒥)
  {F : FramedTori (d := d + (1 + 1)) (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed (restingSet (j '' L)))
  (hβ : IsClosed (movingSet (fun _ => id) (j '' V))) (hT : IsStraightPair (d := d + (1 + 1))
    (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)))
  (hJ : IsTamedPath (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A)
  (hF : F.ExtendsLocally)
  {o : CoherentOrientation 𝒥 (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V))}
  {o' : CoherentOrientation {restrictPath (Prod.map j id) A} (restingSet L)
    (movingSet (fun _ => id) V)} {i : C(M × PlanePair, X × PlanePair)} (hij : ⇑i = Prod.map j id)
  {h : IsCrossedSection (trivialSplitting _) 0 i (fun _ => 0) (restrictPath (Prod.map j id) A) A
    (restingSet L) (movingSet (fun _ => id) V) (restingSet (j '' L))
    (movingSet (fun _ => id) (j '' V))} (ho : h.IsRestriction o o')

include hA hj hA𝒥 hp hp' hα hβ hT hJ hF hij ho in
/-- **Discs with a condition over a corner** of the suspension of a larger manifold have the signed
numbers of the discs with this condition in the manifold, if they lie over it. -/
theorem IsComparison.cutCount_cornerPoint {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {o₁ : CoherentOrientation {J'} L V} {b : Bool × Bool}
    (h₁ : IsCornerSystem o' (restrictPath (Prod.map j id) A) b o₁)
    {H : PointCondition d M} {c : ℂ} (hc : IsClosed (H.fibre c))
    (hr : (H.comap (contMDiff_fst.comp contMDiff_ofJoined)).IsRegularValue p (restingSet L)
      (movingSet (fun _ => id) V) (restrictPath (Prod.map j id) A) c)
    {P : PointCondition (d + (1 + 1)) (X × PlanePair)} {c' : ℂ}
    (hP : ∀ m, (j m, corners b) ∈ P.source ↔ m ∈ H.source)
    (hPH : ∀ m ∈ H.source, P.toFun (j m, corners b) - c' = H.toFun m - c)
    {G : C(closedBall (0 : ℂ) 1, X × PlanePair) → Fin 2 → ℝ}
    {S : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hS : ∀ x y u, IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A
      (j x, corners b) (j y, corners b) u → (u ∈ S ↔ (∀ z, (u z).1 ∈ range j) ∧
        stripForm u PointCondition.centre ∈ P.fibre c')) (x y : ↥(L ∩ V))
    (hG : ∀ φ, ∀ u ∈ S, ∀ᶠ v in 𝓝[moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet (j '' L))
      (movingSet (fun _ => id) (j '' V)) (j x, corners b) (j y, corners b) φ] u,
        G v = PointCondition.parts (P.toFun (stripForm v PointCondition.centre))) :
    cutCount o A G S (cornerPoint j L V b x) (cornerPoint j L V b y) = H.dotCount o₁ J' c x y := by
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  obtain ⟨W, _, _, _, ι, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  obtain ⟨O, hAs, hO⟩ := hA.exists_isSuspension
  have hemb := hconf.isClosedEmbedding.isEmbedding
  have : T2Space (M × PlanePair) := hemb.t2Space
  have hm := cornerPoint_mem (L := L) (V := V) b
  have hpt (x : ↥(L ∩ V)) : cornerPoint j L V b x = h.point ⟨_, hm x⟩ :=
    Subtype.ext (congrFun hij (x.1, corners b)).symm
  have hi (m : M) : i (m, corners b) = (j m, corners b) := congrFun hij _
  have hfib : ((P.comap h.contMDiff).onFibre (corners b)).source = H.source :=
    Set.ext fun m => (hi m ▸ hP m : i (m, corners b) ∈ P.source ↔ _)
  have hfun : ∀ m ∈ H.source, ((P.comap h.contMDiff).onFibre (corners b)).toFun m - c' =
      H.toFun m - c := fun m hm => (congrArg (P.toFun · - c') (hi m)).trans (hPH m hm)
  have hmem (m : M) (h' : (m, corners b) ∈ (P.comap h.contMDiff).fibre c') : m ∈ H.fibre c :=
    PointCondition.fibre_eq_of_sub_eq hfib hfun ▸ h'
  -- a disc from the corner to itself lies over it
  have hw (w) (hw : IsDiscBetween (restingSet L) (movingSet (fun _ => id) V)
      (restrictPath (Prod.map j id) A) (x.1, corners b) (y.1, corners b) w) :
      ∃ m, stripForm w PointCondition.centre = (m, corners b) := by
    obtain ⟨w, v₀, v₁, rfl, h₀, h₁⟩ := hAs.exists_prodMk hw
    obtain rfl := disc_corner_self h₀
    obtain rfl := disc_corner_self h₁
    exact ⟨_, Prod.ext rfl ((MaslovTransport.diskExtension_comp ⟨Prod.snd, continuous_snd⟩ _
      _).symm.trans (MaslovTransport.diskExtension_comp (ContinuousMap.const _ (corners b)) w _))⟩
  have hfin : ((P.comap h.contMDiff).rigidMembers (restrictPath (Prod.map j id) A) (restingSet L)
      (movingSet (fun _ => id) V) c' (x.1, corners b) (y.1, corners b)).Finite := by
    refine (hconf.finite_rigidMembers hA.hasIndices hp hp'
      (show IsClosed ((H.comap (contMDiff_fst.comp contMDiff_ofJoined)).fibre c) from
        hc.preimage continuous_fst) hr (hm x) (hm y)).subset ?_
    rintro w ⟨φ, hφ, hcut⟩
    obtain ⟨m, hm'⟩ := hw w ((mem_moduliSpace_iff hA.isTamedPath.1 (hm x) (hm y)).1 hφ.1).1
    have h2 := hφ.2
    rw [hm'] at h2
    exact ⟨φ, ⟨hφ.1, hm' ▸ hmem m h2⟩, hcut⟩
  rw [hpt, hpt, ← PointCondition.dotCount_eq_of_sub_eq hfib hfun, ← h₁.dotCount_eq _ _ x y (hm x)
    (hm y) hfin]
  refine cutCount_comp_eq_dotCount hp hp' hα hβ hT hJ hF (hij ▸ hj') ho hA𝒥 (hij ▸ image_restingSet)
    (hij ▸ image_movingSet) hA.isTamedPath.1 (fun x hx y hy φ u hu =>
      (hA.hasIndices x hx y hy φ u hu).1) hfin (fun w hw' hc' => ?_) ?_ ?_
  · obtain ⟨m, hm'⟩ := hw w hw'
    rw [hm'] at hc' ⊢
    have hmH := hmem m hc'
    obtain ⟨Φ, Ψ, V', W', ρ, R, hd, ξ, hξ⟩ := hconf.straight.exists_sectionChart hconf.tamedPath p
      (hm x) (hm y) hw'.isWhitneyDisk hw'.isHolomorphicDisk
    have h1 := (PointCondition.isDefinedAt_mean.1 ((hr _ _ w hw' (hm' ▸ hmH)).isDefinedAt_mean hd hξ
      (hm' ▸ hmH.1))).2
    rw [hm', H.form_comap _ hmH.1] at h1
    have h2 : Surjective (((P.comap h.contMDiff).onFibre (corners b)).form m) := by
      rw [PointCondition.form_eq_of_sub_eq hfun hmH.1]
      exact Surjective.of_comp h1
    have h3 := (P.comap h.contMDiff).form_comap (j := fibreInclusion (corners b)) (z := m)
      (contMDiff_toJoined.comp (contMDiff_id.prodMk contMDiff_const)) hc'.1
    have h4 := P.form_comap (z := (m, corners b)) h.contMDiff hc'.1
    have h5 : Surjective ((P.comap h.contMDiff).form (m, corners b)) :=
      Surjective.of_comp (h3.symm ▸ h2 : _)
    exact Surjective.of_comp (h4.symm ▸ h5 : _)
  · rw [hi, hi]
    refine fun u hu => (hS x y u hu).trans (and_congr_left' (forall_congr' fun z => ?_))
    rw [hij]
    exact ⟨fun ⟨m, hm⟩ => ⟨(m, (u z).2), Prod.ext hm rfl⟩,
      fun ⟨q, hq⟩ => ⟨q.1, congrArg Prod.fst hq⟩⟩
  · have key : ∀ a a' (_ : (j x, corners b) = a) (_ : (j y, corners b) = a')
        (φ : WhitneyClass (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) a a'), ∀ u ∈ S,
          ∀ᶠ v in 𝓝[moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet (j '' L))
            (movingSet (fun _ => id) (j '' V)) a a' φ] u,
              G v = PointCondition.parts (P.toFun (stripForm v PointCondition.centre)) := by
      rintro _ _ rfl rfl
      exact hG
    exact key _ _ (hi x).symm (hi y).symm

include hA hj hA𝒥 hp hp' hα hβ hT hJ hF hij ho in
/-- The matrix of the discs with a condition over a corner is the dot of the manifold. -/
theorem IsComparison.cornerMap_cutCount [Finite ↥(L ∩ V)] (R : Type*) [CommRing R]
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {o₁ : CoherentOrientation {J'} L V} {b : Bool × Bool}
    (h₁ : IsCornerSystem o' (restrictPath (Prod.map j id) A) b o₁)
    {H : PointCondition d M} {c : ℂ} (hc : IsClosed (H.fibre c))
    (hr : (H.comap (contMDiff_fst.comp contMDiff_ofJoined)).IsRegularValue p (restingSet L)
      (movingSet (fun _ => id) V) (restrictPath (Prod.map j id) A) c)
    {P : PointCondition (d + (1 + 1)) (X × PlanePair)} {c' : ℂ}
    (hP : ∀ m, (j m, corners b) ∈ P.source ↔ m ∈ H.source)
    (hPH : ∀ m ∈ H.source, P.toFun (j m, corners b) - c' = H.toFun m - c)
    {G : C(closedBall (0 : ℂ) 1, X × PlanePair) → Fin 2 → ℝ}
    {S : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hS : ∀ x y u, IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A
      (j x, corners b) (j y, corners b) u → (u ∈ S ↔ (∀ z, (u z).1 ∈ range j) ∧
        stripForm u PointCondition.centre ∈ P.fibre c'))
    (hG : ∀ x y φ, ∀ u ∈ S, ∀ᶠ v in 𝓝[moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A
      (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) (j x, corners b) (j y, corners b) φ]
        u, G v = PointCondition.parts (P.toFun (stripForm v PointCondition.centre))) :
    cornerMap j L V R b b (cutCount o A G S) = H.dot R o₁ J' c :=
  congrArg countMap (funext₂ fun x y => congrArg Int.cast (hA.cutCount_cornerPoint hj hA𝒥 hp hp' hα
    hβ hT hJ hF hij ho h₁ hc hr hP hPH hS x y (hG x y)))

end SeidelSmith
