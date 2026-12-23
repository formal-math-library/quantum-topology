/-
Weighted rings round the strands of all banded points split the strands.
-/
import Canon.Lemmas.FurtherNotions.PointAction.CoordinateSums
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.Fusion
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingValue
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SplitLinks

/-!
# Weighted rings round the strands of all points

The cylinder over a surface with banded points is glued behind a 3-manifold with a tangle.  It holds
the straight strands, rings round the strands of every point and further closed bands.  When the
numbers of the rings are weighted by a polynomial, the strands of all points are cut in the middle
and their ends are joined by planar matchings.

## Main results

* `FurtherNotions.PointAction.sum_testValue_rings_eq`
-/

noncomputable section

open BordismB Function Set Module
open Canon (PlanarMatching)
open Canon.BHMVPlanar (sectorInv sectorMap sectorMap_sectorInv stripRow)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.Encircling (rootPoly)
open Canon.TL (gramMatrix)
open GilmerMasbaum
open WRT (BandedPoints IsSwept PointFilling cableRow)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

/-- The pictures of cups and of caps of two matchings make a flat tangle of the strands. -/
theorem exists_splitPicture {c : ℕ} {m m' : PlanarMatching 0 c} {T T' : Set (ℝ × ℝ)}
    {n k n' k' : ℕ} {b : Fin n → ℝ × ℝ → ℝ × ℝ} {a : Fin k → ℝ × ℝ → ℝ × ℝ}
    {b' : Fin n' → ℝ × ℝ → ℝ × ℝ} {a' : Fin k' → ℝ × ℝ → ℝ × ℝ}
    (hT : IsPlanarTangle (fun r => strandPlace c r 0) Fin.elim0 (-2) 1 T m.reflect 0)
    (hTx : ∀ z ∈ T, |z.1 - 3| < 3 / 2)
    (hp : IsFlatPicture c 0 (T ∪ strandLines c (Icc (-24) (-2))) b a)
    (hb : ∀ z ∈ Skein.bandSet b ∪ Skein.arcSet a, z.2 < 5 / 4)
    (hT' : IsPlanarTangle Fin.elim0 (fun r => strandPlace c r 0) 6 9 T' m' 0)
    (hTx' : ∀ z ∈ T', |z.1 - 3| < 3 / 2)
    (hp' : IsFlatPicture 0 c (T' ∪ strandLines c (Icc 9 24)) b' a')
    (hb' : ∀ z ∈ Skein.bandSet b' ∪ Skein.arcSet a', 23 / 4 < z.2) :
    ∃ (W : Set (ℝ × ℝ)) (N M : ℕ) (b'' : Fin N → ℝ × ℝ → ℝ × ℝ) (a'' : Fin M → ℝ × ℝ → ℝ × ℝ),
      (∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) ∧
      IsPlanarTangle (stripRow (cableRow (3 / 2) c)) (stripRow (cableRow (3 / 2) c)) (-1) 1 W
        (m.reflect.comp m') 0 ∧
      IsFlatPicture c c (stickSet c W) b'' a'' ∧ Skein.bandSet b'' ∪ Skein.arcSet a'' =
        Skein.bandSet b ∪ Skein.arcSet a ∪ (Skein.bandSet b' ∪ Skein.arcSet a') := by
  have hinj : Injective sectorInv := fun p q h => by
    rw [← sectorMap_sectorInv p, h, sectorMap_sectorInv]
  have hcont : Continuous sectorInv := by
    unfold sectorInv
    fun_prop
  have hrow : ∀ r, sectorInv (strandPlace c r 0, -2) = (stripRow (cableRow (3 / 2) c) r, -1) ∧
      sectorInv (strandPlace c r 0, 9) = (stripRow (cableRow (3 / 2) c) r, 1) := fun r => by
    have h : (strandPlace c r 0 - 3) / 2 = stripRow (cableRow (3 / 2) c) r := by
      simp only [strandPlace, stripRow, cableRow, Skein.cableStrand]
      ring
    exact ⟨Prod.ext h (by norm_num [sectorInv]), Prod.ext h (by norm_num [sectorInv])⟩
  have hlev : ∀ p : ℝ × ℝ, (sectorInv p).2 = 2 / 11 * p.2 - 7 / 11 := fun p => by
    simp only [sectorInv]
    ring
  have h1 : IsPlanarTangle (stripRow (cableRow (3 / 2) c)) Fin.elim0 (-1) 0 (sectorInv '' T)
      m.reflect 0 := hT.image hcont hinj (fun r => (hrow r).1) (fun r => r.elim0) fun p hp => by
    rw [hlev]
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, fun _ => by linarith,
      fun _ => by linarith [hp.2]⟩
  have h2 : IsPlanarTangle Fin.elim0 (stripRow (cableRow (3 / 2) c)) 0 1 (sectorInv '' T')
      m' 0 := hT'.image hcont hinj (fun r => r.elim0) (fun r => (hrow r).2) fun p hp => by
    rw [hlev]
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, fun _ => by linarith [hp.1],
      fun _ => by linarith⟩
  have h3 := h1.stack (by norm_num) (by norm_num) (fun r => r.elim0) h2
  rw [PlanarMatching.loopCount_eq_zero fun j => j.elim0, add_zero] at h3
  obtain ⟨N, M, b'', a'', hp'', hset⟩ := hp.exists_union hp' (disjoint_left.2 fun z hz hz' => by
    linarith [hb z hz, hb' z hz'])
  refine ⟨_, N, M, b'', a'', ?_, h3, ?_, hset⟩
  · have hx : ∀ p : ℝ × ℝ, |p.1 - 3| < 3 / 2 → |(sectorInv p).1| < 1 := fun p hp => by
      rw [sectorInv, abs_div, abs_two]
      linarith
    rintro w (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨hx p (hTx p hp), by linarith [hlev p, (hT.level_mem hp).1], by
        linarith [hlev p, (hT.level_mem hp).2]⟩
    · exact ⟨hx p (hTx' p hp), by linarith [hlev p, (hT'.level_mem hp).1], by
        linarith [hlev p, (hT'.level_mem hp).2]⟩
  · have e : sectorMap '' (sectorInv '' T ∪ sectorInv '' T') = T ∪ T' := by
      rw [← image_union, image_image]
      simp [sectorMap_sectorInv]
    rw [stickSet, e]
    convert hp'' using 1
    ac_rfl

section Rings

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
  (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v))
  {E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
  (hEs : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
  (hEo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (E i))
  (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
  (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
  {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y)
  (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y) (hgb : ∀ y, |g y| < 11)
  {q : Polynomial ℂ} (hq : ∀ i, rootPoly A (P.colour i) ∣ q)
  (hdet : ∀ i, IsUnit (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (P.colour i)).det)
  {τ : ℕ → Finset ℝ} {η : ℝ} (hη : 0 < η)
  (hτ : ∀ j ≤ q.natDegree, (τ j).card = j ∧ (∀ t ∈ τ j, |t| < 3 / 4) ∧
    ∀ t ∈ τ j, ∀ t' ∈ τ j, t ≠ t' → 2 * η < |t - t'|)
  {Z : Set (cylinder S.surface).carrier}
  {Q : Set (TangentBundle (𝓡∂ (2 + 1)) (cylinder S.surface).carrier)}
  (hZ : IsFramedBands (𝓡∂ (2 + 1)) Z Q)
  (hZE : ∀ w ∈ Z, ∀ i, (cylinderDiffeomorph S.surface w).2 ∉ range (E i))
  {C C' : ∀ l, PlanarMatching 0 (P.colour l) → Set (ℝ × ℝ)}
  (hC : ∀ l m m', ∃ (W : Set (ℝ × ℝ)) (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ)
    (a : Fin M → ℝ × ℝ → ℝ × ℝ), (∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) ∧
      IsPlanarTangle (stripRow (cableRow (3 / 2) (P.colour l)))
        (stripRow (cableRow (3 / 2) (P.colour l))) (-1) 1 W (m.reflect.comp m') 0 ∧
      IsFlatPicture (P.colour l) (P.colour l) (stickSet (P.colour l) W) b a ∧
        Skein.bandSet b ∪ Skein.arcSet a = C l m ∪ C' l m')
include hp hA hθ hθτ hEs hEi hEo hEd hE hg hg' hgl hgb hq hdet hη hτ hZ hZE hC

/-- **Weighted rings round the strands of all points.** -/
theorem sum_testValue_rings_eq {F : PointFilling P} {X : ExtendedBordismB F.1.1 S}
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      X j₁ j₂)
    {R : (Fin P.count → ℕ) → Set X.toBordismB.carrier}
    (hR : ∀ k, P.IsTangle X.toBordismB.outCollar (R k))
    (hRk : ∀ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1), R k = j₁ '' F.2.2.1 ∪
      j₂ '' ((Z ∪ ⋃ l, ⋃ t ∈ τ (k l), ringAt (E l) g η t) ∪ P.strands))
    {G : (∀ l, PlanarMatching 0 (P.colour l)) → (∀ l, PlanarMatching 0 (P.colour l)) →
      Set X.toBordismB.carrier}
    (hG : ∀ m m', P.IsTangle X.toBordismB.outCollar (G m m'))
    (hGm : ∀ m m', G m m' = j₁ '' F.2.2.1 ∪
      j₂ '' (Z ∪ ⋃ l, pictureChart P θ l '' (C l (m l) ∪ C' l (m' l))))
    (t : PointFilling.Test P) :
    ∑ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1), (∏ i, q.coeff (k i)) *
        PointFilling.testValue p A t ⟨F.1, X, R k, hR k⟩ =
      ∑ m, ∑ m', (∏ i, q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) *
        (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (P.colour i))⁻¹ (m i) (m' i)) *
          PointFilling.testValue p A t ⟨F.1, X, G m m', hG m m'⟩ := by
  classical
  have hE3 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
    simp [finrank_prod]
  set δ : ℂ := -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
  -- the pictures
  have hpic : ∀ l (o : Option (PlanarMatching 0 (P.colour l) × PlanarMatching 0 (P.colour l))),
      ∃ (W : Set (ℝ × ℝ)) (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
        (∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) ∧
        IsFlatPicture (P.colour l) (P.colour l) (stickSet (P.colour l) W) b a ∧
        (o = none → stickSet (P.colour l) W = strandLines (P.colour l) (Icc (-24) 24) ∧
          Skein.bandSet b ∪ Skein.arcSet a = strandBands (P.colour l) (Icc (-24) 24)) ∧
        ∀ v, o = some v → IsPlanarTangle (stripRow (cableRow (3 / 2) (P.colour l)))
          (stripRow (cableRow (3 / 2) (P.colour l))) (-1) 1 W (v.1.reflect.comp v.2) 0 ∧
          Skein.bandSet b ∪ Skein.arcSet a = C l v.1 ∪ C' l v.2 := by
    rintro l (_ | ⟨m, m'⟩)
    · obtain ⟨W, N, M, b, a, -, h1, h2, h3⟩ := exists_stick (P.colour l) (PlanarMatching.id _)
      exact ⟨W, N, M, b, a, h1, h2.1, fun _ => ⟨h3 rfl, h2.2.1 rfl⟩, fun v h => by simp at h⟩
    · obtain ⟨W, N, M, b, a, h1, h2, h3, h4⟩ := hC l m m'
      refine ⟨W, N, M, b, a, h1, h3, fun h => by simp at h, fun v h => ?_⟩
      obtain rfl := Option.some.inj h
      exact ⟨h2, h4⟩
  choose W N M b a hW hflat hnone hsome using hpic
  -- the rings
  let T : ℕ → Finset ℝ := fun j => if j ≤ q.natDegree then τ j else ∅
  have hTτ : ∀ {j}, j ≤ q.natDegree → T j = τ j := fun h => if_pos h
  have hT0 : T 0 = ∅ := (hTτ (Nat.zero_le _)).trans (Finset.card_eq_zero.1 (hτ 0 (Nat.zero_le _)).1)
  have hTη : ∀ j, ∀ t ∈ T j, ∀ t' ∈ T j, t ≠ t' → 2 * η < |t - t'| := fun j => by
    by_cases h : j ≤ q.natDegree
    · rw [hTτ h]
      exact (hτ j h).2.2
    · simp [T, h]
  obtain ⟨Y, g₁, g₂, hY⟩ := ExtendedBordismB.exists_extendedGluing X t.2.1
  have := F.1.2
  have := t.1.2
  obtain ⟨ev, hev⟩ := WRT.exists_skeinFunctional hp hA Y
  obtain ⟨ψ, L, hψ, hsw, hplan, hsupp, hoff⟩ := exists_splitLinks hθ hθτ hEs hEi hEo hEd hE hg hg'
    hgl hgb
    (ι := fun l => Option (PlanarMatching 0 (P.colour l) × PlanarMatching 0 (P.colour l)) × ℕ)
    (W := fun l s => W l s.1) (τ := fun l s => T s.2) (fun l s => hflat l s.1)
    (fun l s => hW l s.1) hη (fun l s => hTη s.2) hZ hZE F t X hj hY
  -- one point after the other
  let coef : ∀ l, Option (PlanarMatching 0 (P.colour l) × PlanarMatching 0 (P.colour l)) × ℕ → ℂ :=
    fun l s => s.1.elim (q.coeff s.2) fun v => q.eval δ * (gramMatrix δ (P.colour l))⁻¹ v.1 v.2
  let f : (∀ l, Option (PlanarMatching 0 (P.colour l) × PlanarMatching 0 (P.colour l)) × ℕ) → ℂ :=
    fun σ => ev (Canon.SkeinModule.mk (I := Canon.collarModel 2)
      Y.toBordismB.toOther.orientation ℂ A (L σ))
  have hrel : ∀ i σ, ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j • f (update σ i (none, j)) =
      ∑ m, ∑ m', (q.eval δ * (gramMatrix δ (P.colour i))⁻¹ m m') •
        f (update σ i (some (m, m'), 0)) := fun i σ => by
    have h₀ : Canon.Skein.BoxAlgebra.IsPlanarOver (ψ i) (L (update σ i (none, 0)))
        (Canon.Skein.Encircling.rowLines (ringRow (P.colour i))) := by
      have h := hplan i (update σ i (none, 0)) (by rw [update_self, hT0])
      rwa [update_self, (hnone i none rfl).1, preimage_strandLines hgb] at h
    have h := congrArg ev (sum_rings_eq hE3 (hdet i) (hq i) (ringRow_spec (P.colour i)).1
      (ringRow_spec (P.colour i)).2 (hψ i) h₀ (τ := T)
      (X := fun j => L (update σ i (none, j))) (fun j hj => ?_)
      (L := fun m m' => L (update σ i (some (m, m'), 0))) (fun m m' => ?_))
    · simpa only [map_sum, map_smul] using h
    · rw [hTτ hj]
      refine ⟨(hτ j hj).1, (hτ j hj).2.1, ?_⟩
      have h := (h₀.holdsInBox (hψ i).1.injective).add (D := ∅)
        (P := ⋃ t ∈ τ j, Canon.Skein.Encircling.meridianAt t) (by simp) (fun q hq => ?_)
        (X := L (update σ i (none, j))) ?_
      · rwa [union_empty, ← Canon.Skein.Encircling.loopedRow_eq] at h
      · obtain ⟨t, ht, hq⟩ := mem_iUnion₂.1 hq
        exact Canon.Skein.Encircling.mem_modelBox_of_mem_meridianAt
          (((hτ j hj).2.1 t ht).trans (by norm_num)) hq
      · rw [union_empty, hsupp i (update σ i (none, 0)) (update σ i (none, j))
          (fun l hl => by rw [update_of_ne hl, update_of_ne hl]) (by rw [update_self, update_self])
          (by rw [update_self, hT0]), update_self, hTτ hj]
    · refine ⟨_, isPlanarTangle_ringRow (hsome i _ (m, m') rfl).1, ?_, ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        have := (hW i _ u hu).1
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        linarith [abs_nonneg u.1]
      · rw [← preimage_stickSet (strictMono_of_deriv_pos hg') hgl hgb (hW i _)]
        have h := hplan i (update σ i (some (m, m'), 0)) (by rw [update_self, hT0])
        rwa [update_self] at h
      · exact hoff i _ _ (fun l hl => by rw [update_of_ne hl, update_of_ne hl])
          (by rw [update_self, hT0]) (by rw [update_self, hT0])
  have key := sum_piFinset_smul_eq
    (s := fun l => (Finset.range (q.natDegree + 1)).image fun j => (none, j))
    (t := fun l => Finset.univ.image fun v => (some v, 0)) (a := coef) (f := f) fun i σ => by
      rw [Finset.sum_image fun j _ j' _ h => (Prod.mk.inj h).2,
        Finset.sum_image fun v _ v' _ h => Option.some.inj (Prod.mk.inj h).1]
      exact (hrel i σ).trans (Fintype.sum_prod_type' _).symm
  rw [Fintype.piFinset_image, Fintype.piFinset_image, Fintype.piFinset_univ, Finset.sum_image,
    Finset.sum_image] at key
  rotate_left
  · exact fun v _ v' _ h => funext fun l => Option.some.inj (Prod.mk.inj (congrFun h l)).1
  · exact fun k _ k' _ h => funext fun l => (Prod.mk.inj (congrFun h l)).2
  -- the values of the test
  have hstraight : (⋃ l, pictureChart P θ l '' (Skein.bandSet (b l none) ∪
      Skein.arcSet (a l none))) = P.strands := by
    rw [← iUnion_straightPictures P (θ := fun _ => θ) (fun _ => hθ)]
    exact iUnion_congr fun l => congrArg _ (hnone l none rfl).2
  have hrings : ∀ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1),
      PointFilling.testValue p A t ⟨F.1, X, R k, hR k⟩ = f fun l => (none, k l) := fun k hk => by
    refine testValue_eq_of_isSwept (G := ⟨F.1, X, R k, hR k⟩) hp hA hY hev ?_
    have hk' : ∀ l, T (k l) = τ (k l) := fun l =>
      hTτ (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk l)))
    have h := hsw fun l => (none, k l)
    simp only [hk', hstraight] at h
    rwa [← hRk k hk] at h
  have hsplit : ∀ m m', PointFilling.testValue p A t ⟨F.1, X, G m m', hG m m'⟩ =
      f fun l => (some (m l, m' l), 0) := fun m m' => by
    refine testValue_eq_of_isSwept (G := ⟨F.1, X, G m m', hG m m'⟩) hp hA hY hev ?_
    have h := hsw fun l => (some (m l, m' l), 0)
    have hs : ∀ l, Skein.bandSet (b l (some (m l, m' l))) ∪ Skein.arcSet (a l (some (m l, m' l))) =
        C l (m l) ∪ C' l (m' l) := fun l => (hsome l _ _ rfl).2
    simp only [hT0, hs, Finset.notMem_empty, iUnion_false, iUnion_empty, union_empty] at h
    rwa [← hGm m m'] at h
  refine (Finset.sum_congr rfl fun k hk => by rw [hrings k hk]; rfl).trans (key.trans ?_)
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun v => ?_
  rw [hsplit]
  rfl

end Rings

end FurtherNotions.PointAction

end
