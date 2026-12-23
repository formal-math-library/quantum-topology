/-
The product of the wound triple in the class of the least generator is not zero.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Proofs.HatInvariance
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.RelatedFamilies
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.BumpAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.DiscEntries
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FarData
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LensClass
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LevelGenerators
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Order
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.CoreDifferential
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.FallRigid
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.SelectedCycle
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.TriangleEntries

/-!
# The product of the wound triple

Let a winding frame have an angle, with a least generator of the lower circles and the cores.  The
longitude that winds forth and back has over each of these generators two generators in the class of
the least one.  With the basepoint before the first turn of the returning longitude the differential
of this class is exact, and after this turn it is not.  So some cycle of the class does not vanish
at the least generator, and neither does the class of its product with the distinguished point.

## Main results

* `FurtherProofs.ContactClass.isNonzeroProduct_bump`: the product for given structures.
* `FurtherProofs.ContactClass.hasNonzeroProduct_bump`: the product is not zero.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FurtherProofs.FloerNaturality
open scoped Manifold Real ENNReal TensorProduct Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {n : ℕ} {i₀ : Fin d} {A : C(S, Circle)} {c : Fin d → Circle}
  {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
  {hw' : F.bumpPoint n 0 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}

/-- With one basepoint the entries of the triangle map are the counts of multiplicity zero. -/
theorem triangleMap_apply_eq {k : ℕ} [Subsingleton (Fin k)] (a b c : Fin d → Set S) (w : Fin k → S)
    (m : Fin k) (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Finite ↥(torus a ∩ torus c)] (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c)) :
    triangleMap a b c w K (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      triangleLevelCount a b c (w m) K x y v 0 := by
  rw [triangleMap_single_tmul_single_apply, triangleLevelCount]
  refine congrArg (fun s : Set _ => (s.ncard : ZMod 2)) (Set.ext fun u => exists_congr fun ψ => ?_)
  rw [and_left_comm]
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h => h m, fun h i => ?_⟩
  rw [Subsingleton.elim i m]
  exact h

/-- Data with another basepoint marked are data for that basepoint. -/
def moveData {w w' : S}
    {hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
    (hw' : w' ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)
    (Δ : MultiAnalyticData (F.bumpTriple n hw)) (h : w' ∈ Δ.marked) :
    MultiAnalyticData (F.bumpTriple n hw') :=
  ⟨Δ.marked, Δ.nearDiagonal, Δ.metric, Δ.exists_isNearlySymmetric, Δ.meetsEveryRegion, fun _ => h,
    Δ.disjoint_closure⟩

/-- **The product for given structures.**  Let the differential of the first pair be exact on the
class with the one basepoint and not with the other.  Then some cycle of the class has a product
with the distinguished point that is not a boundary. -/
theorem isNonzeroProduct_bump [Fact (1 ≤ (3 : ℝ≥0∞))] (hn : 3 ≤ n) (hd : d < n)
    (hfar : F.HasFarData) (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1})
    (h : IsFrameAngle F i₀ A) (hc : IsLeastTuple F A c)
    (Δ : MultiAnalyticData (F.bumpTriple n hw)) (hmark : F.bumpPoint n 0 ∈ Δ.marked)
    {P Q R : (F.bumpTriple n hw).PathOn} {K : (F.bumpTriple n hw).FamilyOn}
    (hP : Δ.IsRegularPath 3 0 1 (by decide) P) (hQ : Δ.IsRegularPath 3 1 2 (by decide) Q)
    (hR : Δ.IsRegularPath 3 0 2 (by decide) R) (hK : IsFamilyOver Δ 0 1 2 P Q R K)
    (hodd : F.HasOddFall hw K)
    (hδ : ∀ x, ((F.bumpTriple n hw).pair 0 1 (by decide)).hatDifferential P
      (((F.bumpTriple n hw).pair 0 1 (by decide)).hatDifferential P x) = 0)
    (hδ' : ∀ x, ((F.bumpTriple n hw').pair 0 1 (by decide)).hatDifferential P
      (((F.bumpTriple n hw').pair 0 1 (by decide)).hatDifferential P x) = 0)
    {G : Set ((F.bumpTriple n hw).Generator 0 1)}
    (hG : IsClassClosed ((F.bumpTriple n hw).pair 0 1 (by decide)) G)
    {x₀ : (F.bumpTriple n hw).Generator 0 1}
    (hx₀ : x₀.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j))
    (hx₀G : x₀ ∈ G)
    (hGx₀ : ∀ x ∈ G, Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.wound (bumpShift n))) x₀.1 x.1))
    (hθQ : ((F.bumpTriple n hw).pair 1 2 (by decide)).hatDifferential Q
      (Finsupp.single ⟨_, F.woundTheta_mem (bumpShift n)⟩ 1) = 0)
    {v₀ : (F.bumpTriple n hw).Generator 0 2}
    (hv₀ : v₀.1 = SymmetricProductSpace.mk fun j => F.core j (c j))
    (hv₀R : ((F.bumpTriple n hw).pair 0 2 (by decide)).hatDifferential R (Finsupp.single v₀ 1) = 0)
    (hv₀R' : Finsupp.single v₀ 1 ∉
      LinearMap.range (((F.bumpTriple n hw).pair 0 2 (by decide)).hatDifferential R))
    (hex : ∀ x : (F.bumpTriple n hw).Generator 0 1 →₀ ZMod 2, (∀ z ∉ G, x z = 0) →
      ((F.bumpTriple n hw').pair 0 1 (by decide)).hatDifferential P x = 0 →
        ∃ y : (F.bumpTriple n hw).Generator 0 1 →₀ ZMod 2, (∀ z ∉ G, y z = 0) ∧
          ((F.bumpTriple n hw').pair 0 1 (by decide)).hatDifferential P y = x)
    (hne : ∃ x : (F.bumpTriple n hw).Generator 0 1 →₀ ZMod 2, (∀ z ∉ G, x z = 0) ∧
      ((F.bumpTriple n hw).pair 0 1 (by decide)).hatDifferential P x = 0 ∧
        ∀ y : (F.bumpTriple n hw).Generator 0 1 →₀ ZMod 2, (∀ z ∉ G, y z = 0) →
          ((F.bumpTriple n hw).pair 0 1 (by decide)).hatDifferential P y ≠ x) :
    IsNonzeroProduct (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) P Q R K G := by
  obtain ⟨Q₀, K₀, circ, lo, hi, ch, q, hfar, hQ₀, hK₀⟩ := hfar
  have hHK : Disjoint F.halfBands K₀ := disjoint_left.2 fun x hx hxK => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hK₀ j p (abs_le.2 hp.2) hxK
  let M := F.bumpTriple n hw
  let θ : M.Generator 1 2 := ⟨_, F.woundTheta_mem (bumpShift n)⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hbump := isShift_bumpShift n
  have hMadm : M.IsAdmissible := F.isAdmissible_bump one_pos (by omega) hadm
  obtain ⟨T, -, hfam⟩ := hK.2
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  obtain ⟨L, hL⟩ := exists_bandLifts hW
  have : Finite (M.Generator 0 1) := (M.pair 0 1 h01).finite_generator
  have : Finite (M.Generator 0 2) := (M.pair 0 2 h02).finite_generator
  -- the generators over those of the cores
  let e : M.Generator 0 2 → Fin d → Circle := fun y => torusParam F.core y.1
  have hmk : ∀ y, (SymmetricProductSpace.mk fun j => F.core j (e y j)) = y.1 := fun y =>
    mk_torusParam y.2.2
  have he : ∀ y, IsCrossingTuple (range ∘ F.lower) F.core (e y) := fun y =>
    mk_mem_torus_iff.1 ((hmk y).symm ▸ y.2.1)
  have hinj : Injective e := fun y y' h => Subtype.ext ((hmk y).symm.trans (h ▸ hmk y'))
  have heσ : ∀ σ (v : M.Generator 0 2), v.1 = (SymmetricProductSpace.mk fun j => F.core j (σ j)) →
      e v = σ := fun σ v hv => by
    show torusParam F.core v.1 = σ
    rw [hv]
    exact torusParam_mk F.isCurveFamily_core _
  have hev : e v₀ = c := heσ c v₀ hv₀
  let k : M.Generator 0 2 → ℕ := fun y => levelTurns F Hb c (e y)
  have hk : ∀ y, k y + 1 < n := fun y =>
    (Nat.succ_le_of_lt (h.levelTurns_lt hL hc (he y)).1).trans_lt hd
  have hk0 : ∀ y, k y = 0 ↔ y = v₀ := fun y => by
    rw [← hinj.eq_iff, hev]
    exact h.levelTurns_eq_zero_iff hL hc (he y)
  let f : M.Generator 0 2 → M.Generator 0 1 := fun y =>
    ⟨_, mk_turns_mem (he y) (Nat.lt_of_succ_lt (hk y)) (Or.inl rfl)⟩
  let r : M.Generator 0 2 → M.Generator 0 1 := fun y =>
    ⟨_, mk_turns_mem (he y) (Nat.lt_of_succ_lt (hk y)) (Or.inr rfl)⟩
  have hfv : f v₀ = x₀ := Subtype.ext (by
    show (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j
      (F.fallTuple n (e v₀) (k v₀) j)) = x₀.1
    rw [(hk0 v₀).2 rfl, hev]
    exact hx₀.symm)
  have hmkinj := (isClosedEmbedding_mk_curves (F.isCurveFamily_wound hbump)).injective
  have hfinj : Injective f := fun y y' hy => hinj (F.fallTuple_inj (he y) (he y')
    (Nat.lt_of_succ_lt (hk y)) (Nat.lt_of_succ_lt (hk y')) (hmkinj (congrArg Subtype.val hy))).1
  have hrinj : Injective r := fun y y' hy => hinj (F.returnTuple_inj (he y) (he y')
    (Nat.lt_of_succ_lt (hk y)) (Nat.lt_of_succ_lt (hk y')) (hmkinj (congrArg Subtype.val hy))).1
  have hfr : ∀ y y', f y ≠ r y' := fun y y' hy => F.fallTuple_ne_returnTuple (he y) (he y')
    (Nat.lt_of_succ_lt (hk y)) (Nat.lt_of_succ_lt (hk y')) (hmkinj (congrArg Subtype.val hy))
  -- the generators of the class
  have hcls : ∀ y (x : M.Generator 0 1), Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.wound (bumpShift n))) (f y).1 x.1) →
        (∃ y', f y' = x) ∨ ∃ y', r y' = x := fun y x ⟨φ⟩ => by
    obtain ⟨σ', hσ', τ', hτ', hx⟩ :=
      h.exists_levelTurns_of_whitneyClass hL hc (he y) hd.le (Or.inl rfl) x.2 φ
    let y' : M.Generator 0 2 := ⟨_, mk_mem_torus_iff.2 hσ', mk_mem_torus _ _⟩
    have hy' : e y' = σ' := heσ σ' y' rfl
    refine hτ'.imp (fun h' => ⟨y', Subtype.ext ?_⟩) fun h' => ⟨y', Subtype.ext ?_⟩
    · rw [← hx, h', ← hy']
    · rw [← hx, h', ← hy']
  let Δ' := moveData hw' Δ hmark
  have hpass : ∀ y ε, F.IsGap ε → IsPassed n ε (F.fallTuple n (e y) (k y) F.μ) (k y + 1) n :=
    fun y ε hε => hε.isPassed_fallTuple (he y) (Nat.lt_of_succ_lt (hk y))
  let θΦ : (M.Generator 0 1 →₀ ZMod 2) →ₗ[ZMod 2] (M.Generator 0 2 →₀ ZMod 2) :=
    triangleMap (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) M.w K ∘ₗ
      (TensorProduct.mk (ZMod 2) _ _).flip (Finsupp.single θ 1)
  have hdiag : ∀ y, θΦ (Finsupp.single (f y) 1) y = 1 := fun y => by
    have h1 := hodd (e y) (k y) ⟨0, one_pos⟩ (f y) θ y (he y) (Nat.lt_of_succ_lt (hk y)) rfl rfl
      (hmk y).symm
    exact (triangleMap_apply_eq (k := 1) _ _ _ M.w 0 K (f y) θ y).trans h1
  have key := exists_cycle_notMem_range (K := ZMod 2) (f := f) (r := r) (G := G) (c := v₀)
    (δ := (M.pair 0 1 h01).hatDifferential P)
    (δ' := ((F.bumpTriple n hw').pair 0 1 h01).hatDifferential P) (Φ := θΦ)
    (D := (M.pair 0 2 h02).hatDifferential R) hfinj hrinj hfr
    (fun x hx => hcls v₀ x (hfv ▸ hGx₀ x hx))
    (fun y => hG _ _ (F.nonempty_whitneyClass_fall_return (he y) (Nat.lt_of_succ_lt (hk y))))
    (hfv ▸ hx₀G)
    ?_ hδ hδ' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv₀R hv₀R' hex hne
  · obtain ⟨x, hx, hx0, hxR⟩ := key
    exact ⟨x, Finsupp.single θ 1, fun z hz => by_contra fun hz' =>
      Finsupp.mem_support_iff.1 hz (hx z hz'), hx0, hθQ, hxR⟩
  · exact fun y x hx => hcls y x
      (exists_nonneg_isDomain_of_hatDifferential Δ h01 hP.path hx).nonempty
  · exact fun x x' hx => hG x x'
      (exists_nonneg_isDomain_of_hatDifferential Δ h01 hP.path hx).nonempty
  · exact fun x x' hx => hG x x'
      (exists_nonneg_isDomain_of_hatDifferential Δ' h01 hP.path hx).nonempty
  · intro y y'
    by_contra hy
    obtain ⟨g, hg, h0⟩ := exists_isEdgeDomain_of_hatDifferential Δ hP.path rfl rfl hy
    exact (hg.bumpPoint_ne_zero hn (he y) (hk y) (hpass y')).2 h0
  · intro y y'
    by_contra hy
    obtain ⟨g, hg, h0⟩ := exists_isEdgeDomain_of_hatDifferential Δ' hP.path rfl rfl hy
    exact (hg.bumpPoint_ne_zero hn (he y) (hk y) (hpass y')).1 h0
  · exact fun y y' => hatDifferential_apply_congr Δ hP.path rfl rfl fun g hg =>
      hg.bumpPoint_eq_zero_iff_fall hn (he y) (he y') (hk y) (hk y')
  · exact fun y y' hy hy' => hatDifferential_apply_congr Δ hP.path rfl rfl fun g hg =>
      hg.bumpPoint_eq_zero_iff_return hn (he y) (he y') (hk y) (hk y')
        (Nat.pos_of_ne_zero (mt (hk0 y).1 hy)) (Nat.pos_of_ne_zero (mt (hk0 y').1 hy'))
  · intro y hy
    by_contra hy'
    obtain ⟨g, hg, h0⟩ := exists_isEdgeDomain_of_hatDifferential Δ' hP.path rfl rfl hy'
    rw [(hk0 v₀).2 rfl] at hg
    exact hy ((hk0 y).1 (hg.eq_zero_of_bumpPoint_zero hn (he v₀) (he y) (hk y) h0))
  · intro y hy
    by_contra hy'
    obtain ⟨g, hg, h0⟩ := exists_isEdgeDomain_of_hatDifferential Δ' hP.path rfl rfl hy'
    rw [(hk0 v₀).2 rfl] at hg
    exact hy ((hk0 y).1 (hg.eq_zero_of_fall hn (he v₀) (he y) (hk y) h0))
  · intro x
    show _ = (M.pair 0 2 h02).hatDifferential R (triangleMap (range ∘ M.curve 0) (range ∘ M.curve 1)
      (range ∘ M.curve 2) M.w K (x ⊗ₜ Finsupp.single θ 1))
    rw [hatDifferential_product hMadm hP hQ hR hK, hθQ, TensorProduct.tmul_zero, map_zero, add_zero]
    rfl
  · exact fun y => triangleMap_returnTuple hn le_rfl Δ hfam (he y) (hk y) rfl rfl
  · refine HS.bijective_of_acyclic (Equiv.refl _) (θΦ ∘ₗ Finsupp.lmapDomain _ _ f) (fun y => ?_)
      fun y => not_transGen_self_of_fall hfar hHK hQ₀ hn hadm hinj he (fun x z hx => ⟨hx.1, ?_⟩) y
    · rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact hdiag y
    · have hx' := hx.2
      rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hx'
      obtain ⟨-, g, hg, -, hpos, h0⟩ := exists_isTriangleDomain_of_triangleMap Δ h02 hfam hx'
      refine ⟨k x, g, hk x, ?_, hpos, h0 ⟨0, one_pos⟩⟩
      rw [hmk]
      exact hg
  · refine Finsupp.ext fun y => ?_
    rcases eq_or_ne y v₀ with rfl | hy
    · rw [Finsupp.single_eq_same]
      exact hdiag y
    · rw [Finsupp.single_eq_of_ne hy]
      by_contra hy'
      obtain ⟨ψ, g, hg, hψ, hpos, h0⟩ := exists_isTriangleDomain_of_triangleMap Δ h02 hfam hy'
      have h1 : -baseTurns F.s₀ F.μ Hb (e v₀) ≤ -baseTurns F.s₀ F.μ Hb (e y) :=
        neg_baseTurns_le_coreGrading hn (hk v₀) hW (he v₀) rfl y.2 hg hψ hpos (h0 ⟨0, one_pos⟩)
      refine hy ((hk0 y).1 (Int.toNat_eq_zero.2 ?_))
      rw [hev] at h1
      linarith

/-- **The product of the wound triple** is not zero in the class of the least generator. -/
theorem hasNonzeroProduct_bump [Fact (1 ≤ (3 : ℝ≥0∞))] (hn : 3 ≤ n) (hd : d < n)
    (hfar : F.HasFarData) (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1})
    (h : IsFrameAngle F i₀ A) (hc : IsLeastTuple F A c)
    (Δ : MultiAnalyticData (F.bumpTriple n hw)) (hmark : F.bumpPoint n 0 ∈ Δ.marked)
    {G : Set ((F.bumpTriple n hw).Generator 0 1)}
    (hG : IsClassClosed ((F.bumpTriple n hw).pair 0 1 (by decide)) G)
    {x₀ : (F.bumpTriple n hw).Generator 0 1}
    (hx₀ : x₀.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j))
    (hx₀G : x₀ ∈ G)
    (hGx₀ : ∀ x ∈ G, Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.wound (bumpShift n))) x₀.1 x.1))
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)))
    {v₀ : (F.bumpTriple n hw).Generator 0 2}
    (hv₀ : v₀.1 = SymmetricProductSpace.mk fun j => F.core j (c j))
    (hv : (Δ.pairData 0 2 (by decide)).HoldsForGenericPath fun R => R ∈ O →
      ((F.bumpTriple n hw).pair 0 2 (by decide)).hatDifferential R (Finsupp.single v₀ 1) = 0 ∧
      Finsupp.single v₀ 1 ∉
        LinearMap.range (((F.bumpTriple n hw).pair 0 2 (by decide)).hatDifferential R))
    (hex : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath fun P => P ∈ O →
      ∀ x : (F.bumpTriple n hw).Generator 0 1 →₀ ZMod 2, (∀ z ∉ G, x z = 0) →
      ((F.bumpTriple n hw').pair 0 1 (by decide)).hatDifferential P x = 0 →
        ∃ y : (F.bumpTriple n hw).Generator 0 1 →₀ ZMod 2, (∀ z ∉ G, y z = 0) ∧
          ((F.bumpTriple n hw').pair 0 1 (by decide)).hatDifferential P y = x)
    (hne : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath fun P => P ∈ O →
      ∃ x : (F.bumpTriple n hw).Generator 0 1 →₀ ZMod 2, (∀ z ∉ G, x z = 0) ∧
      ((F.bumpTriple n hw).pair 0 1 (by decide)).hatDifferential P x = 0 ∧
        ∀ y : (F.bumpTriple n hw).Generator 0 1 →₀ ZMod 2, (∀ z ∉ G, y z = 0) →
          ((F.bumpTriple n hw).pair 0 1 (by decide)).hatDifferential P y ≠ x) :
    HasNonzeroProduct (F.bumpTriple n hw) 0 1 2 G := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hM : (F.bumpTriple n hw).IsAdmissible := F.isAdmissible_bump one_pos (by omega) hadm
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 0) (by omega)
  obtain ⟨ht', -⟩ := bumpPoint_height (n := n) (j := 1) (by omega)
  have hadm' : ((F.bumpTriple n hw').pair 0 1 h01).IsAdmissible := by
    have := F.isAdmissibleDiagram_bump_zero (n := n) (by omega) (isAdmissibleDiagram_radius
      ⟨lt_of_le_of_lt (by norm_num) ht'.1, ht'.2.trans_le (by norm_num)⟩
          ⟨lt_of_le_of_lt (by norm_num) ht.1, ht.2.trans_le (by norm_num)⟩
          hadm)
    rwa [← range_const (ι := Fin 1) (c := F.bumpPoint n 0)] at this
  have hwb : |returnHeight n ((1 : ℕ) + 1 / 2)| < 1 :=
    abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) ht'.1, ht'.2.trans_le (by norm_num)⟩
  obtain ⟨O', hO', hfam⟩ := F.exists_nhds_hasOddFall_bump one_pos (by omega) hadm Δ
  obtain ⟨P, hPO, hP, hP'⟩ := (Δ.pairData 0 1 h01).exists_generic_near_complexStructure
    ((Δ.pairData 0 1 h01).holdsForGenericPath_forall (ι := Fin 5) (P := ![
      Δ.IsRegularPath 3 0 1 h01, fun P => ((F.bumpTriple n hw).pair 0 1 h01).hatDifferential P ∘ₗ
        ((F.bumpTriple n hw).pair 0 1 h01).hatDifferential P = 0,
      fun P => ((F.bumpTriple n hw').pair 0 1 h01).hatDifferential P ∘ₗ
        ((F.bumpTriple n hw').pair 0 1 h01).hatDifferential P = 0, _, _]) fun a => by
      fin_cases a
      exacts [Δ.holdsForGenericPath_isRegularPath hp hp' h01,
        MinusMoves.holdsForGenericPath_hatSquare _ (hM.pair h01) _,
        MinusMoves.holdsForGenericPath_hatSquare _ hadm' ((moveData hw' Δ hmark).pairData 0 1 h01),
        hex, hne]) (Filter.inter_mem hO hO')
  obtain ⟨Q, hQO, hQ, hQ'⟩ := (Δ.pairData 1 2 h12).exists_generic_near_complexStructure
    ((Δ.pairData 1 2 h12).holdsForGenericPath_forall (ι := Fin 2)
      (P := ![Δ.IsRegularPath 3 1 2 h12, _]) fun a => by
      fin_cases a
      exacts [Δ.holdsForGenericPath_isRegularPath hp hp' h12,
        F.holdsForGenericPath_wound_core ⟨(F.s₀, _), hwb, rfl⟩ _]) hO'
  obtain ⟨R, hRO, hR, hR'⟩ := (Δ.pairData 0 2 h02).exists_generic_near_complexStructure
    ((Δ.pairData 0 2 h02).holdsForGenericPath_forall (ι := Fin 2)
      (P := ![Δ.IsRegularPath 3 0 2 h02, _]) fun a => by
      fin_cases a
      exacts [Δ.holdsForGenericPath_isRegularPath hp hp' h02, hv]) (Filter.inter_mem hO hO')
  obtain ⟨K, hK, hodd⟩ := hfam P hPO.2 Q hQO R hRO.2 hP hQ hR
    (IsFamilyOver Δ 0 1 2 P Q R) fun T hT => by
      obtain ⟨hex, G, hG, hGd, hGP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles h01 h12
        h02 hP hQ hR hp hp' (fun T _ => Δ.hasTriangleCoefficients h01 h12 _ _ _ T)
        (fun T _ => Δ.hasTriangleFredholm h01 h12 h02 hP hQ hR hp hp' T) T hT
      exact ⟨hex, G, hG, hGd, fun L hL => ⟨hGP L hL, T, hT, L.2⟩⟩
  have hv' := hR' 1 hRO.1
  exact ⟨h01, h12, h02, Δ, P, Q, R, K, hP' 0, hQ' 0, hR' 0, hK, isNonzeroProduct_bump hn hd hfar
    hadm h hc Δ hmark (hP' 0) (hQ' 0) (hR' 0) hK hodd (LinearMap.congr_fun (hP' 1))
    (LinearMap.congr_fun (hP' 2)) hG hx₀ hx₀G hGx₀ (LinearMap.congr_fun (hQ' 1) _) hv₀ hv'.1 hv'.2
    (hP' 3 hPO.1) (hP' 4 hPO.1)⟩

end FurtherProofs.ContactClass

end
