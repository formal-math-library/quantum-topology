/-
The pairs of a system of tetrahedra and of its subdivision at the centre of a tetrahedron.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Star
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Colours
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Tracked
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.UnitPillow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedUnstar

/-!
# The pairs of a subdivision

Four tetrahedra around the centre of a tetrahedron are a pillow and a ball of the pattern `{1, 4}`.
With strands on both, the subdivision has the pairs of the system: the weight of the new vertex
makes up for the factor of the pillow.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsCentreExchange`: a subdivision as an exchange of tetrahedra.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsCentreExchange.exists_isStar`: it is a subdivision.
* `FurtherTheorems.GeneralisedOrbifolds.strandPairs_star`: both systems have the same pairs.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Systems

variable {W : Type} [TopologicalSpace W] {B : Set W} {T T' : TetraSystem W B}
  {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card} {outside : Fin T.card → Fin T'.card}

variable (T T' old new outside) in
/-- **The subdivision of a tetrahedron at its centre as an exchange**: `old 4` gives way to four
tetrahedra around its centre. -/
structure IsCentreExchange : Prop where
  /-- The tetrahedra. -/
  replacement : IsReplacement centredCoord (T.cell (old 4)) T T' {4} old new outside
  /-- The signs of the new ones. -/
  positive_new : ∀ i : Fin 4, T'.positive (new i.castSucc) =
    xor (T.positive (old 4)) (decide (Even (i : ℕ)))
  positive_outside : ∀ t, t ≠ old 4 → T'.positive (outside t) = T.positive t

/-- **The exchange is the subdivision.** -/
theorem IsCentreExchange.exists_isStar (h : IsCentreExchange T T' old new outside) :
    ∃ (star : Fin 4 ↪ Fin T'.card) (other : {t : Fin T.card // t ≠ old 4} ↪ Fin T'.card),
      IsStar T T' (old 4) star other ∧ (∀ i, star i = new i.castSucc) ∧
        ∀ t, other t = outside t := by
  have himg : old '' ↑({4} : Finset (Fin 5)) = {old 4} := by simp
  have hnot : ∀ i : Fin 4, i.castSucc ∉ ({4} : Finset (Fin 5)) := by decide
  have hcast : ∀ q : Fin 5, q ≠ 4 → ∃ i : Fin 4, i.castSucc = q := by decide
  have hmem : ∀ t : {t : Fin T.card // t ≠ old 4}, t.1 ∈ (old '' ↑({4} : Finset (Fin 5)))ᶜ :=
    fun t => by rw [himg]; exact t.2
  refine ⟨⟨fun i => new i.castSucc, fun i j e => Fin.castSucc_injective _
      (h.replacement.injOn_new (Finset.mem_coe.2 (Finset.mem_compl.2 (hnot i)))
        (Finset.mem_coe.2 (Finset.mem_compl.2 (hnot j))) e)⟩,
    ⟨fun t => outside t, fun t t' e => Subtype.ext
      (h.replacement.bijOn_outside.injOn (hmem t) (hmem t') e)⟩,
    ⟨fun t => ?_, fun i t e => h.replacement.outside_ne_new (hmem t) (hnot i) e.symm,
      fun i y => h.replacement.cell_new _ (hnot i) y, h.positive_new,
      fun t => h.replacement.cell_outside _ (hmem t), fun t => h.positive_outside _ t.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  by_cases ht : t ∈ new '' ↑({4} : Finset (Fin 5))ᶜ
  · obtain ⟨q, hq, rfl⟩ := ht
    obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
    exact Or.inl ⟨i, rfl⟩
  · obtain ⟨s, hs, rfl⟩ := h.replacement.bijOn_outside.surjOn ht
    exact Or.inr ⟨⟨s, fun e => hs (by rw [himg, e]; rfl)⟩, rfl⟩

end Systems

section Strands

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
  {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card} {outside : Fin T.card → Fin T'.card}

include hθ hr hθ' hr' in
/-- **The maps of a subdivision with strands**: for some weightings the maps with strands differ by
the weight of the new vertex. -/
theorem exists_strandMaps_star (hpillow : HasStrandPillow D (T.positive (old 4)))
    (hor : T.IsOriented V.orientation) (hor' : T'.IsOriented V.orientation)
    (h : IsCentreExchange T T' old new outside)
    {d : T.DualData D.CrossingObject} {d' : T'.DualData D.CrossingObject}
    (hout : ∀ t, t ≠ old 4 → (∀ j, d'.obj (outside t, j) = d.obj (t, j)) ∧
      Arrow.mk (d'.coupon (outside t)) = Arrow.mk (d.coupon t))
    {Q : PatternBall (!T.positive (old 4)) {1, 4}} {X : Fin 5 → Fin 4 → D.CrossingObject}
    {g : Fin 5 → Arrow D.CrossingObject} (hQ : IsStrandValue hθ.1.2 hθ'.1.2 {1, 4} Q X g)
    (hnew : ∀ i : Fin 4, i ≠ 1 → (∀ j, d'.obj (new i.castSucc, j) = X i.castSucc j) ∧
      Arrow.mk (d'.coupon (new i.castSucc)) = g i.castSucc)
    (h₁ : ∀ j, d'.obj (new 1, j) = ![X 1 0, X 1 1, X 1 2, d.obj (old 4, 1)] j)
    (h₄ : ∀ j, j ≠ 1 → X 4 j = d.obj (old 4, j))
    (hval : IsPillowValue (orbifoldTwist D) (T.positive (old 4)) (fun j => d.obj (old 4, j)) (X 4 1)
      (X 1 0) (X 1 1) (X 1 2) (g 4) (g 1) (Arrow.mk (d'.coupon (new 1)))
      (Arrow.mk (d.coupon (old 4))) (1 : k)) :
    (HasSmoothEnds d' ↔ HasSmoothEnds d) ∧ (HasSmoothEnds d →
      ∃ p, IsStrandPair Z Z' n d p ∧ IsStrandPair Z Z' n d' p) := by
  classical
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hrep := h.replacement
  have himg : old '' ↑({4} : Finset (Fin 5)) = {(old 4)} := by simp
  have hcast : ∀ q : Fin 5, q ≠ 4 → ∃ i : Fin 4, i.castSucc = q := by decide
  obtain ⟨w, hw⟩ := exists_isCentreWeighting T
  obtain ⟨m₁, m₂, gs, ls, us, gs₀, hsum, hgs, hls, hus, hgs₀, hvalC⟩ :=
    hpillow (fun j => d.obj ((old 4), j)) (X 4 1) (X 1 0) (X 1 1) (X 1 2) (g 4) (g 1)
      (Arrow.mk (d'.coupon (new 1))) (Arrow.mk (d.coupon (old 4))) hval (w (old 4))
  obtain ⟨m, b, hm, hbal, hb, hbval⟩ := hQ.strands fun l => if l = 1 then m₁ else w (old 4)
  have hm1 : m 1 = m₁ := (hm 1 (by simp)).trans (if_pos rfl)
  have hm4 : m 4 = w (old 4) := (hm 4 (by simp)).trans (if_neg (by decide))
  obtain ⟨w', hwn, hwo⟩ := exists_newFunction hrep (Function.update m 1 m₂) w
  replace hwo : ∀ t, t ≠ (old 4) → w' (outside t) = w t := fun t ht => hwo t (by rwa [himg])
  have hw' : IsCentreWeighting T' w' := isCentreWeighting_exchange hrep (isPlainSide_tetra old)
    (isPlainSide_centred (old 4) (fun q hq => hrep.cell_new q (by simpa using hq)) fun t ht => by
      obtain ⟨s, hs, rfl⟩ := hrep.bijOn_outside.surjOn ht
      exact ⟨s, fun e => hs (by rw [himg, e]; rfl), hrep.cell_outside s hs⟩)
    (by simp) (fun z hz => notMem_boundary_of_open (old 4) hz)
    (isBalanced_star hbal fun x y hxy => by rw [hm1]; exact hsum x y hxy) hw
    (fun p hp => by
      rw [Finset.mem_singleton.1 hp, Function.update_of_ne (by decide), hm4]) hwn
    fun t ht => hwo t fun e => ht (by rw [himg, e]; rfl)
  -- the labels of the tetrahedra
  have hX14 : X 1 3 = X 4 1 := hQ.matching 1 4 (by decide)
  have hX1 : X 1 = ![X 1 0, X 1 1, X 1 2, X 4 1] := funext fun j => by
    fin_cases j <;> first | rfl | exact hX14
  have hX4 : X 4 = ![d.obj (old 4, 0), X 4 1, d.obj (old 4, 2), d.obj (old 4, 3)] :=
    funext fun j => by fin_cases j <;> first | rfl | exact h₄ _ (by decide)
  have hs₁ : ∀ σ : Bool, cellPositive (!σ) {1, 4} 1 = !σ := by decide
  have hs₄ : ∀ σ : Bool, cellPositive (!σ) {1, 4} 4 = σ := by decide
  have hsi : ∀ (σ : Bool) (i : Fin 4), i ≠ 1 →
      xor σ (decide (Even (i : ℕ))) = cellPositive (!σ) {1, 4} i.castSucc := by decide
  have hi₁ : ∀ i : Fin 4, i ≠ 1 → i.castSucc ≠ 1 := by decide
  have hp₁ : T'.positive (new 1) = T.positive (old 4) :=
    (h.positive_new 1).trans (by cases T.positive (old 4) <;> rfl)
  have hb₄ : b 4 = gs := by
    have h' := hb 4
    rw [hs₄, hm4, hX4] at h'
    exact h'.eq hgs
  have hb₁ : b 1 = ls := by
    have h' := hb 1
    rw [hs₁, hm1, hX1] at h'
    exact h'.eq hls
  have hg₀ : Arrow.mk ((strandData d w).coupon (old 4)) = gs₀ :=
    (isStrandArrow_strandData d w (old 4)).eq hgs₀
  have hu : Arrow.mk ((strandData d' w').coupon (new 1)) = us := by
    have h' := isStrandArrow_strandData d' w' (new 1)
    rw [hwn 1 (by decide), Function.update_self, hp₁,
      show (fun j => d'.obj (new 1, j)) = _ from funext h₁] at h'
    exact h'.eq hus
  obtain ⟨star, other, hstar, hs, ho⟩ := h.exists_isStar
  obtain ⟨hends, hA⟩ := hstar.isMultiple Z' hθ' hr' hor hor' (r := 1)
    (fun t j => by rw [ho]; exact (hout t t.2).1 j) (fun t => by rw [ho]; exact (hout t t.2).2)
    ⟨X, g, X 4 1, X 1 0, X 1 1, X 1 2, hQ.value, fun i hi => by rw [hs]; exact hnew i hi,
      by rw [hs]; exact h₁, congrFun hX4, congrFun hX1, by rw [hs]; exact hval⟩
  obtain ⟨-, hC⟩ := hstar.isMultiple (S := strandSurface D S) (S' := strandSurface D S')
    (V := V) Z hθ hr hor hor' (r := (((D.phi ^ 2)⁻¹ : kˣ) : k)) (d := strandData d w)
    (d' := strandData d' w')
    (fun t j => by rw [ho]; exact congrArg (strandLine D).obj ((hout t t.2).1 j))
    (fun t => by
      have h' := isStrandArrow_strandData d' w' (outside t)
      rw [hwo t t.2, h.positive_outside t t.2, (hout t t.2).2,
        show (fun j => d'.obj (outside t, j)) = _ from funext (hout t t.2).1] at h'
      rw [ho]
      exact h'.eq (isStrandArrow_strandData d w t))
    ⟨fun l j => (strandLine D).obj (X l j), b, (strandLine D).obj (X 4 1),
      (strandLine D).obj (X 1 0), (strandLine D).obj (X 1 1), (strandLine D).obj (X 1 2), hbval,
      fun i hi => by
        rw [hs]
        refine ⟨fun j => congrArg (strandLine D).obj ((hnew i hi).1 j), ?_⟩
        have h' := isStrandArrow_strandData d' w' (new i.castSucc)
        rw [hwn _ (by simpa using Fin.castSucc_ne_last i), Function.update_of_ne (hi₁ i hi),
          h.positive_new i, hsi _ i hi, (hnew i hi).2,
          show (fun j => d'.obj (new i.castSucc, j)) = _ from funext (hnew i hi).1] at h'
        exact h'.eq (hb _),
      fun j => by
        rw [hs]
        exact (congrArg (strandLine D).obj (h₁ j)).trans (by fin_cases j <;> rfl),
      fun j => (congrArg (strandLine D).obj (congrFun hX4 j)).trans (by fin_cases j <;> rfl),
      fun j => (congrArg (strandLine D).obj (congrFun hX1 j)).trans (by fin_cases j <;> rfl),
      by rw [hs, hb₄, hb₁, hg₀]; exact hu ▸ hvalC⟩
  refine ⟨hends, fun hd => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hA hd n
  rw [one_smul] at ha'
  obtain ⟨b₀, hb₀, hb₀'⟩ := hC (hasSmoothEnds_strandData hd w) n
  refine ⟨(systemFactor D T • b₀, a), ⟨w, hw, hd, ha, b₀, hb₀, rfl⟩,
    ⟨w', hw', hends.2 hd, ha', _, hb₀', ?_⟩⟩
  dsimp only
  rw [smul_smul, systemFactor, systemFactor, vertexPoints_star hrep,
    Finset.sum_insert (centre_notMem_vertexPoints _), pointWeight,
    if_neg (notMem_boundary_of_open _ toCentre_vertex_mem_openTetra), ← Units.val_mul, pow_add,
    mul_right_comm, mul_inv_cancel, one_mul]

omit [IsAlgClosed k] in
/-- The coupons of a pattern with one value have the colours of their faces. -/
theorem IsStrandValue.hasEnds {hθ : TensorCat.IsRibbon θ}
    {hθ' : TensorCat.IsRibbon (orbifoldTwist D)} {E P : Finset (Fin 5)} {σ : Bool}
    {Q : PatternBall σ P} {X : Fin 5 → Fin 4 → D.CrossingObject}
    {g : Fin 5 → Arrow D.CrossingObject} (h : IsStrandValue hθ hθ' E Q X g) (l : Fin 5) :
    HasEnds (cellPositive σ P l) (X l) (g l) := by
  obtain ⟨m, b, -, -, hb, -⟩ := h.strands 0
  obtain ⟨f, hf, -⟩ := hb l
  rw [hf]
  exact ⟨rfl, rfl⟩

variable (hball : HasStrandBall D hθ.1.2 hθ'.1.2 (!T.positive (old 4)) {1, 4})
  (hpillow : HasStrandPillow D (T.positive (old 4))) (hor : T.IsOriented V.orientation)
  (hor' : T'.IsOriented V.orientation) (h : IsCentreExchange T T' old new outside)

include hθ hr hθ' hr' hball hpillow hor hor' h

/-- **The colours of a subdivision** belong to colours of the system with the same pair. -/
theorem exists_isStrandPair_unstar (hglue' : T'.IsGlued) {d' : T'.DualData D.CrossingObject} {p}
    (hp : IsStrandPair Z Z' n d' p) :
    ∃ d, AgreesOutside {4} old outside d d' ∧
      (∀ i : Fin 4, d'.obj (new i.castSucc, 3) = d.obj (old 4, i)) ∧ IsStrandPair Z Z' n d p := by
  classical
  obtain ⟨Q, hQ⟩ := hball
  have hrep := h.replacement
  have himg : old '' ↑({4} : Finset (Fin 5)) = {old 4} := by simp
  have hcast : ∀ q : Fin 5, q ≠ 4 → ∃ i : Fin 4, i.castSucc = q := by decide
  have hsi : ∀ (σ : Bool) (i : Fin 4), i ≠ 1 →
      xor σ (decide (Even (i : ℕ))) = cellPositive (!σ) {1, 4} i.castSucc := by decide
  have hp₁ : T'.positive (new 1) = T.positive (old 4) :=
    (h.positive_new 1).trans (by cases T.positive (old 4) <;> rfl)
  have hi₁ : ∀ i : Fin 4, i ≠ 1 → i.castSucc ≠ 1 := by decide
  have hs₁ : ∀ σ : Bool, cellPositive (!σ) {1, 4} 1 = !σ := by decide
  have hs₄ : ∀ σ : Bool, cellPositive (!σ) {1, 4} 4 = σ := by decide
  obtain ⟨-, -, hd', -⟩ := id hp
  have hmate : ∀ q ≠ 4, ∀ q' ≠ 4, q ≠ q' →
      d'.obj (new q, place q q') = d'.obj (new q', place q' q) := fun q hq q' hq' hne =>
    d'.obj_mate _ _ (hrep.exchange.mate_new q (by simpa using hq) q' (by simpa using hq') hne)
  obtain ⟨X, g, hX, hQX⟩ := hQ {1, 4}ᶜ (Or.inr rfl) (fun q j => d'.obj (new q, j))
    (fun q => Arrow.mk (d'.coupon (new q)))
    ⟨fun q hq q' hq' => hmate q (by rintro rfl; simp at hq) q' (by rintro rfl; simp at hq'),
      fun q hq => by
        obtain ⟨i, rfl⟩ := hcast q (by rintro rfl; simp at hq)
        rw [← hsi _ i (by rintro rfl; simp at hq), ← h.positive_new i]
        exact ⟨rfl, rfl⟩⟩
  have hXi : ∀ q : Fin 5, q ≠ 1 → q ≠ 4 → X q = (fun j => d'.obj (new q, j)) ∧
      g q = Arrow.mk (d'.coupon (new q)) := fun q h₁ h₄ => hX q (by simp [h₁, h₄])
  let Y : Fin 4 → D.CrossingObject := fun j => d'.obj (new j.castSucc, 3)
  have h₄ : ∀ j, j ≠ 1 → X 4 j = Y j := fun j hj => by
    have h' := hQX.matching 4 j.castSucc (Fin.castSucc_ne_last j).symm
    rw [(hXi j.castSucc (hi₁ j hj) (Fin.castSucc_ne_last j)).1] at h'
    fin_cases j <;> exact h'
  have h₁ : ∀ j, d'.obj (new 1, j) = ![X 1 0, X 1 1, X 1 2, Y 1] j := fun j => by
    have key : ∀ q : Fin 5, q ≠ 1 → q ≠ 4 → d'.obj (new 1, place 1 q) = X 1 (place 1 q) :=
      fun q hq hq' => by
        rw [hmate 1 (by decide) q hq' hq.symm, hQX.matching 1 q hq.symm, (hXi q hq hq').1]
    fin_cases j
    exacts [key 0 (by decide) (by decide), key 2 (by decide) (by decide),
      key 3 (by decide) (by decide), rfl]
  have hX14 : X 1 3 = X 4 1 := hQX.matching 1 4 (by decide)
  have e₁ := hQX.hasEnds 1
  have e₄ := hQX.hasEnds 4
  rw [hs₁, show X 1 = ![X 1 0, X 1 1, X 1 2, X 4 1] from funext fun j => by
    fin_cases j <;> first | rfl | exact hX14] at e₁
  rw [hs₄, show X 4 = ![Y 0, X 4 1, Y 2, Y 3] from funext fun j => by
    fin_cases j <;> first | rfl | exact h₄ _ (by decide)] at e₄
  have eu : HasEnds (T.positive (old 4)) ![X 1 0, X 1 1, X 1 2, Y 1]
      (Arrow.mk (d'.coupon (new 1))) := by
    rw [← funext h₁, ← hp₁]
    exact ⟨rfl, rfl⟩
  obtain ⟨g₀, hg₀, hval⟩ := exists_isPillowValue (orbifoldTwist D) k e₄ e₁ eu
  obtain ⟨back, hback, hb⟩ := exists_isReplacement_symm hrep (by simp)
    (isPlainSide_tetra old).point_eq
  have himg' : ∀ t, t ≠ old 4 → outside t ∉ new '' ↑({4} : Finset (Fin 5))ᶜ := fun t ht =>
    hrep.bijOn_outside.mapsTo (by rwa [himg])
  obtain ⟨d, hnew, hout⟩ := exists_newData hback d'
    (X := Function.update (fun q j => d'.obj (new q, j)) 4 Y) (fun q q' hne => by
      by_cases hq : q = 4
      · subst hq
        obtain ⟨i, rfl⟩ := hcast q' hne.symm
        rw [Function.update_self, Function.update_of_ne hne.symm]
        fin_cases i <;> rfl
      by_cases hq' : q' = 4
      · subst hq'
        obtain ⟨i, rfl⟩ := hcast q hne
        rw [Function.update_self, Function.update_of_ne hne]
        fin_cases i <;> rfl
      rw [Function.update_of_ne hq, Function.update_of_ne hq']
      exact hmate q hq q' hq' hne)
    (fun q hq j => by rw [Function.update_of_ne (by simpa using hq)]) (g := fun _ => g₀)
    (fun q hq => by
      obtain rfl : q = 4 := by simpa using hq
      rw [Function.update_self]
      exact hg₀) fun t ht => by
      obtain ⟨s, hs, rfl⟩ := hrep.bijOn_outside.surjOn ht
      rw [hb s hs, h.positive_outside s fun e => hs (by rw [himg, e]; rfl)]
  have hd₄ := hnew 4 (by simp)
  rw [Function.update_self] at hd₄
  have hdY : (fun j => d.obj (old 4, j)) = Y := funext hd₄.1
  obtain ⟨hends, hmaps⟩ := exists_strandMaps_star (n := n) hθ hr hθ' hr' Z Z' hpillow hor hor' h
    (d := d) (d' := d') (fun t ht => by
      have h' := hout (outside t) (himg' t ht)
      rw [hb t (by rwa [himg])] at h'
      exact ⟨fun j => (h'.1 j).symm, h'.2.symm⟩) hQX
    (fun i hi => by
      obtain ⟨h₁, h₂⟩ := hXi i.castSucc (hi₁ i hi) (Fin.castSucc_ne_last i)
      exact ⟨fun j => by rw [h₁], h₂.symm⟩) (fun j => by rw [h₁, hd₄.1])
    (fun j hj => by rw [h₄ j hj, hd₄.1]) (by rw [hdY, hd₄.2]; exact hval)
  obtain ⟨p', hp', hp''⟩ := hmaps (hends.1 hd')
  rw [hp.eq hθ hr hglue' hp'']
  refine ⟨d, fun t ht => ?_, fun i => (hd₄.1 i).symm, hp'⟩
  have h' := hout (outside t) (hrep.bijOn_outside.mapsTo ht)
  rw [hb t ht] at h'
  exact ⟨fun j => (h'.1 j).symm, h'.2.symm⟩

/-- **The colours of a system** belong to colours of a subdivision with the same pair. -/
theorem exists_isStrandPair_star (hglue : T.IsGlued) {d : T.DualData D.CrossingObject} {p}
    (hp : IsStrandPair Z Z' n d p) :
    ∃ d', AgreesOutside {4} old outside d d' ∧
      (∀ i : Fin 4, d'.obj (new i.castSucc, 3) = d.obj (old 4, i)) ∧ IsStrandPair Z Z' n d' p := by
  classical
  obtain ⟨Q, hQ⟩ := hball
  have hrep := h.replacement
  have himg : old '' ↑({4} : Finset (Fin 5)) = {old 4} := by simp
  have hcast : ∀ q : Fin 5, q ≠ 4 → ∃ i : Fin 4, i.castSucc = q := by decide
  have hsi : ∀ (σ : Bool) (i : Fin 4), i ≠ 1 →
      xor σ (decide (Even (i : ℕ))) = cellPositive (!σ) {1, 4} i.castSucc := by decide
  have hp₁ : T'.positive (new 1) = T.positive (old 4) :=
    (h.positive_new 1).trans (by cases T.positive (old 4) <;> rfl)
  have hi₁ : ∀ i : Fin 4, i ≠ 1 → i.castSucc ≠ 1 := by decide
  have hs₁ : ∀ σ : Bool, cellPositive (!σ) {1, 4} 1 = !σ := by decide
  have hs₄ : ∀ σ : Bool, cellPositive (!σ) {1, 4} 4 = σ := by decide
  obtain ⟨-, -, hd, -⟩ := id hp
  obtain ⟨a, b, c, l, u, hl, hu, hval⟩ := exists_unitPillow k hθ'.1.2
    (σ := T.positive (old 4)) (X := fun j => d.obj (old 4, j)) (g := Arrow.mk (d.coupon (old 4)))
    ⟨rfl, rfl⟩
  obtain ⟨X, g, hX, hQX⟩ := hQ {1, 4} (Or.inl rfl)
    (fun q => if q = 1 then ![a, b, c, d.obj (old 4, 1)] else fun j => d.obj (old 4, j))
    (fun q => if q = 1 then l else Arrow.mk (d.coupon (old 4)))
    ⟨fun q hq q' hq' hne => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq'
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
      exacts [absurd rfl hne, rfl, rfl, absurd rfl hne], fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · rw [hs₁]
        exact hl
      · rw [hs₄]
        exact ⟨rfl, rfl⟩⟩
  obtain ⟨hX1, hg1⟩ := hX 1 (by decide)
  obtain ⟨hX4, hg4⟩ := hX 4 (by decide)
  replace hX1 : X 1 = ![a, b, c, d.obj (old 4, 1)] := hX1
  replace hg1 : g 1 = l := hg1
  replace hX4 : X 4 = fun j => d.obj (old 4, j) := hX4
  replace hg4 : g 4 = Arrow.mk (d.coupon (old 4)) := hg4
  obtain ⟨d', hnew, hout⟩ := exists_newData hrep d hQX.matching
    (fun q hq j => by rw [Finset.mem_singleton.1 hq, hX4]) (g := Function.update g 1 u)
    (fun q hq => by
      obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
      by_cases hi : i = 1
      · subst hi
        show HasEnds (T'.positive (new 1)) (X 1) (Function.update g 1 u 1)
        rw [Function.update_self, hp₁, hX1]
        exact hu
      · rw [Function.update_of_ne (hi₁ i hi), h.positive_new i, hsi _ i hi]
        exact hQX.hasEnds _)
    fun t ht => h.positive_outside t fun e => ht (by rw [himg, e]; rfl)
  obtain ⟨-, hmaps⟩ := exists_strandMaps_star (n := n) hθ hr hθ' hr' Z Z' hpillow hor hor' h
    (d := d) (d' := d') (fun t ht => hout t (by rwa [himg])) hQX (fun i hi => by
      obtain ⟨h₁, h₂⟩ := hnew i.castSucc (by simpa using Fin.castSucc_ne_last i)
      exact ⟨h₁, by rw [h₂, Function.update_of_ne (hi₁ i hi)]⟩)
    (fun j => by
      rw [(hnew 1 (by decide)).1, hX1]
      fin_cases j <;> rfl)
    (fun j _ => by rw [hX4])
    (by
      rw [(hnew 1 (by decide)).2, Function.update_self, hX1, hX4, hg1, hg4]
      exact hval)
  obtain ⟨p', hp', hp''⟩ := hmaps hd
  rw [hp.eq hθ hr hglue hp']
  refine ⟨d', fun t ht => hout t ht, fun i => ?_, hp''⟩
  have h' := hQX.matching i.castSucc 4 (Fin.castSucc_ne_last i)
  rw [hX4] at h'
  rw [(hnew i.castSucc (by simpa using Fin.castSucc_ne_last i)).1]
  fin_cases i <;> exact h'

/-- **The subdivision of a tetrahedron keeps the pairs.** -/
theorem strandPairs_star (hglue : T.IsGlued) (hglue' : T'.IsGlued) :
    strandPairs Z Z' n T' = strandPairs Z Z' n T :=
  Subset.antisymm
    (fun _ ⟨_, hp⟩ =>
      let ⟨d, _, _, h'⟩ := exists_isStrandPair_unstar hθ hr hθ' hr' Z Z' hball hpillow hor hor' h
        hglue' hp
      ⟨d, h'⟩)
    fun _ ⟨_, hp⟩ =>
      let ⟨d, _, _, h'⟩ := exists_isStrandPair_star hθ hr hθ' hr' Z Z' hball hpillow hor hor' h
        hglue hp
      ⟨d, h'⟩

end Strands

end FurtherTheorems.GeneralisedOrbifolds

end
