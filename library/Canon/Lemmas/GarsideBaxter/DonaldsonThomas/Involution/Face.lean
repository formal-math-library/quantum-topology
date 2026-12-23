import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.TriangleMonomials
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Run
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.SideChange
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Surface

/-!
# The coordinates of the dual triangle along the run of the involution

For the normal form of a generic triangle the layer minors are values along the run, at the end
the minors of the dual frames at the reflected vertices.  Other frames of the same flags change
the coordinates only on the sides, by factors that ride along the run.  So the run carries the
coordinates of a triangle of flags to those of the dual triangle inside it, and multiplies the
part of the triangle in an edge function by `sideChange`.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.xMutationRun_eq_mul`: fixed factors ride along a run.
* `GarsideBaxter.DonaldsonThomas.Involution.triangleMinor_dualFrame`: the values at the end.
* `GarsideBaxter.DonaldsonThomas.Involution.face_involutionRun`: the involution of one triangle.
-/

open Cluster Finset Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas.Involution

/-- Factors that are one at the mutated vertices ride along a run. -/
theorem xMutationRun_eq_mul {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {ε : Matrix I I ℤ} {ks : List I} {r x y : I → K} (hr : ∀ k ∈ ks, r k = 1)
    (hx : ∀ a, x a = r a * y a) :
    (IsRegularRun ε ks x → IsRegularRun ε ks y) ∧
      ∀ a, xMutationRun ε ks x a = r a * xMutationRun ε ks y a := by
  have hA : IsAmalgam (id : I → I) {u | u ∈ ks} 0 ε ε :=
    ⟨fun _ _ _ h => h, fun _ _ _ => ⟨rfl, rfl⟩, fun a b => by
      simp [amalgamate, Finset.filter_eq']⟩
  have hc : ∀ (l : List I) (W : Matrix I I ℤ), IsCoherentRun id W l := fun l => by
    induction l with
    | nil => exact fun _ => trivial
    | cons k l ih =>
      refine fun W => ⟨fun i j h => ?_, ih _⟩
      obtain rfl : i = j := h
      exact ⟨mul_self_nonneg _, mul_self_nonneg _⟩
  have hx' : ∀ a, x a = r a * ∏ i with id i = a, y i := fun a => by
    simp [Finset.filter_eq', hx a]
  refine ⟨fun h => hA.isRegularRun hr (fun k hk => hk) (hc ks ε) hx' (by rwa [List.map_id]),
    fun a => ?_⟩
  have h := hA.xMutationRun_eq hr (fun k hk => hk) (hc ks ε) hx' a
  simpa [Finset.filter_eq'] using h

variable {K : Type*} [Field K] {m : ℕ} {M : GL (Fin m) K}

/-- At the start of the run the values are the minors of the frames. -/
theorem layerValue_start (M : GL (Fin m) K) :
    layerValue M.val (height m 1 0) = triangleMinor fun i => (normalFrames M i).val := by
  funext v
  have := v.valid
  rw [coe_normalFrames, triangleMinor, layerValue]
  split_ifs with h h'
  · rfl
  · refine absurd ?_ h'
    simp only [height]
    split_ifs <;> omega
  · rfl

/-- **The minors of the dual frames are the values at the end**, at the reflected vertices. -/
theorem triangleMinor_dualFrame (hM : M.val.IsLowerTriangular) (hdet : M.val.det = 1)
    (r : TriangleVertex m) :
    triangleMinor (fun i => (dualFrame (normalFrames M i)).val) r =
      layerValue M.val (height m (m - 1) 0) (reflectVertex r) := by
  have := r.valid
  obtain ⟨hz, hx, hy, hin⟩ := reflectVertex_weights r
  have hd := layerMinor_dual_normalFrames M hM hdet (show r.x + r.z + r.y = m by omega)
  have hW : ∀ a b c, a + b + c = m → b < m →
      frameMinor (unitFrames M.val) a b c =
        frameMinor ![1, (revFrame : GL (Fin m) K).val, M.val] a b c :=
    fun a b c h hb => frameMinor_unitFrames_of_lt M.val h hb
  show frameMinor (fun i => (dualFrame (normalFrames M i)).val) r.x r.z r.y = _
  by_cases hz0 : r.z = 0
  · obtain ⟨ex, ey, ez⟩ := hz hz0
    rw [layerValue, if_neg (show ¬(_ ∧ _ ∧ (reflectVertex r).z ≠ 0) from fun h => h.2.2 ez)]
    show _ = frameMinor (unitFrames M.val) (reflectVertex r).x (reflectVertex r).z
      (reflectVertex r).y
    rw [ex, ey, ez, hW _ _ _ (by omega) (by omega)]
    rw [if_pos hz0, hz0, layerMinor_zero M.val (show r.y + 0 + r.x = m by omega)] at hd
    rw [hz0]
    exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hd).symm
  rw [if_neg hz0, one_mul] at hd
  rw [← hd]
  by_cases hx0 : r.x = 0
  · obtain ⟨ex, ey, ez⟩ := hx hx0
    rw [layerValue, if_neg (show ¬((reflectVertex r).x ≠ 0 ∧ _) from fun h => h.1 ex)]
    show _ = frameMinor (unitFrames M.val) (reflectVertex r).x (reflectVertex r).z
      (reflectVertex r).y
    have h1 := frameMinor_unitFrames_first M.val
    rw [hW m 0 0 (by omega) (by omega)] at h1
    have e := layerMinor_right hM (show r.z + 0 ≤ m by omega)
    rw [show m - r.z - 0 = r.y by omega, Nat.sub_zero, h1, one_mul,
      show m - r.z = r.y by omega] at e
    rw [ex, ey, ez, hW _ _ _ (by omega) (by omega), hx0, e]
  by_cases hy0 : r.y = 0
  · obtain ⟨ex, ey, ez⟩ := hy hy0
    rw [layerValue, if_neg (show ¬(_ ∧ (reflectVertex r).y ≠ 0 ∧ _) from fun h => h.2.1 ey)]
    show _ = frameMinor (unitFrames M.val) (reflectVertex r).x (reflectVertex r).z
      (reflectVertex r).y
    have h1 := frameMinor_unitFrames_third hdet
    rw [hW 0 0 m (by omega) (by omega)] at h1
    have e := layerMinor_left hM (show r.z + 0 ≤ m by omega)
    rw [show m - r.z - 0 = r.x by omega, Nat.sub_zero, h1, mul_one,
      show m - r.z = r.x by omega] at e
    rw [ex, ey, ez, hW _ _ _ (by omega) (by omega), hy0, e]
  obtain ⟨ex, ey, ez⟩ := hin ⟨hx0, hy0, hz0⟩
  rw [layerValue_inner M.val _ (by omega) (by omega) (by omega), rowLayer, ex, ez,
    show height m (m - 1) 0 r.z = r.z by simp only [height]; split_ifs <;> omega, if_neg hz0,
    show m - r.y - r.z = r.x by omega]

/-- The minor of three frames at the weights `a` and `m - a` of the ends of a side. -/
private def sideMinor (g : Fin 3 → Matrix (Fin m) (Fin m) K) (k : Fin 3) (a : ℕ) : K :=
  frameMinor g (sideWeight m k a 0) (sideWeight m k a 1) (sideWeight m k a 2)

/-- A minor on a side of the turned triple, up to sign. -/
private theorem frameMinor_turn (g : Fin 3 → Matrix (Fin m) (Fin m) K) (k : Fin 3) {a b : ℕ}
    (h : a + b = m) :
    frameMinor (fun i => g (k + i)) a b 0 =
      (if k = 2 then (-1) ^ (a * b) else 1) * sideMinor g k a := by
  obtain rfl : b = m - a := by omega
  fin_cases k
  · simp [sideMinor, sideWeight]
  · simp [sideMinor, sideWeight, frameMinor]
  · have := rowsDet_append_comm [] (prefixCols (g 2) a) (prefixCols (g 0) (m - a)) []
      (by simp; omega)
    simpa [sideMinor, sideWeight, frameMinor] using this

/-- The factor of a side of the turned triple, up to sign. -/
private theorem sideFactor_turn {g : Fin 3 → GL (Fin m) K}
    (hg : IsGenericFrames fun i => (g i).val) (k : Fin 3) {a b : ℕ}
    (h : a + b = m ∧ a < m ∧ b < m) :
    monomialPoint (innerArrows m) (triangleMinor fun i => (g i).val) (sideVertex h k) =
      (if k = 2 then (-1) ^ (m + 1) else 1) *
        sideFactor (g k).val (g (k + 1)).val (g (k + 2)).val a := by
  obtain ⟨h1, -, h3⟩ := faceWeight_sideVertex h k
  fin_cases k
  · rw [monomialPoint_triangleMinor_zero hg h3]
    simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, if_false, one_mul, Fin.reduceAdd] at h1 ⊢
    rw [h1]
  · rw [monomialPoint_triangleMinor_one hg h3]
    simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, if_false, one_mul, Fin.reduceAdd] at h1 ⊢
    rw [h1]
  · rw [monomialPoint_triangleMinor_two hg h3]
    simp only [Fin.reduceFinMk, Fin.isValue, if_true, Fin.reduceAdd] at h1 ⊢
    rw [h1]

/-- The exponents of the half arrows along a side pick the minors next to a vertex. -/
private theorem prod_sideArrow {g : Fin 3 → Matrix (Fin m) (Fin m) K} {D : TriangleVertex m → K}
    (hD : ∀ r, D r ≠ 0) {k : Fin 3} (hside : ∀ {a b : ℕ} (h : a + b = m ∧ a < m ∧ b < m),
      D (sideVertex h k) = sideMinor g k b)
    (h0 : sideMinor g k 0 = 1) (hm : sideMinor g k m = 1) {a b : ℕ}
    (h : b + a = m ∧ b < m ∧ a < m) :
    ∏ r, D r ^ (∑ j, sideArrow j (sideVertex h k) r) =
      sideMinor g k (a + 1) / sideMinor g k (a - 1) := by
  obtain ⟨p1, -, p3⟩ := faceWeight_sideVertex h k
  have e : ∀ c d, c + d = m →
      ∏ r, D r ^ (if faceWeight r (k + 2) = 0 ∧ faceWeight r k = c then (1 : ℤ) else 0) =
        sideMinor g k d := by
    intro c d hcd
    by_cases hv : c < m ∧ d < m
    · rw [prod_eq_single (sideVertex ⟨hcd, hv⟩ k)]
      · obtain ⟨q1, -, q3⟩ := faceWeight_sideVertex ⟨hcd, hv⟩ k
        rw [if_pos ⟨q3, q1⟩, zpow_one, hside]
      · intro r _ hr
        rw [if_neg, zpow_zero]
        rintro ⟨r3, r1⟩
        obtain ⟨q1, -, q3⟩ := faceWeight_sideVertex ⟨hcd, hv⟩ k
        exact hr (eq_of_mem_side r3 q3 (r1.trans q1.symm))
      · simp
    · rw [prod_eq_one]
      · obtain rfl | rfl : d = m ∨ d = 0 := by omega
        exacts [hm.symm, h0.symm]
      · intro r _
        rw [if_neg, zpow_zero]
        rintro ⟨r3, r1⟩
        have := faceWeight_lt r k
        have := faceWeight_lt r (k + 1)
        have := sum_faceWeight r k
        omega
  have hrow : ∀ r, ∑ j, sideArrow j (sideVertex h k) r =
      (if faceWeight r (k + 2) = 0 ∧ faceWeight r k = b - 1 then (1 : ℤ) else 0) -
        if faceWeight r (k + 2) = 0 ∧ faceWeight r k = b + 1 then 1 else 0 := fun r => by
    simp only [sideArrow]
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun e => hj
      (add_right_cancel (eq_of_faceWeight_eq_zero e.1 p3))) (by simp)]
    simp only [p1, p3, true_and]
    split_ifs <;> omega
  simp only [hrow, zpow_sub₀ (hD _), prod_div_distrib]
  rw [e (b - 1) (a + 1) (by omega), e (b + 1) (a - 1) (by omega)]

/-- The involution of a normal form. -/
private theorem face_normalFrames (hm : 2 ≤ m) (hM : M.val.IsLowerTriangular)
    (hdet : M.val.det = 1) (hg : IsGenericFrames fun i => (normalFrames M i).val)
    (hreg : IsRegularRun (innerArrows m) (involutionRun hm)
      (monomialPoint (innerArrows m) (triangleMinor fun i => (normalFrames M i).val))) :
    IsGenericFrames (fun i => (dualFrame (normalFrames M i)).val) ∧
      (∀ p : TriangleVertex m, (∀ j, faceWeight p j ≠ 0) →
        xMutationRun (innerArrows m) (involutionRun hm)
            (monomialPoint (innerArrows m) (triangleMinor fun i => (normalFrames M i).val))
            (reflectVertex p) =
          vertexCoordinate (fun i => (dualFrame (normalFrames M i) : Flag K m)) (faceWeight p)) ∧
      ∀ (k : Fin 3) (a b : ℕ) (h : a + b = m ∧ a < m ∧ b < m),
        xMutationRun (innerArrows m) (involutionRun hm)
            (monomialPoint (innerArrows m) (triangleMinor fun i => (normalFrames M i).val))
            (sideVertex h k) =
          monomialPoint (innerArrows m) (triangleMinor fun i => (normalFrames M i).val)
              (sideVertex h k) * sideChange (fun i => normalFrames M (k + i)) a := by
  rw [← layerValue_start M] at hreg ⊢
  obtain ⟨hne, hrun⟩ := xMutationRun_involutionRun hm (layerValue M.val)
    (fun {ℓ ℓ' v} h => by
      unfold layerValue
      split_ifs with hv <;> first | rfl | skip
      all_goals simp_all [forall_faceWeight_ne_zero])
    (fun hlow hup hle hrow v hv => layerValue_exchange hM hdet hlow hup hle hrow hv)
    (fun v => by rw [layerValue_start]; exact triangleMinor_ne_zero hg v) hreg
  set D := triangleMinor fun i => (dualFrame (normalFrames M i)).val with hD
  have hB : ∀ r, layerValue M.val (height m (m - 1) 0) (reflectVertex r) = D r := fun r =>
    (triangleMinor_dualFrame hM hdet r).symm
  have hD0 : ∀ r, D r ≠ 0 := fun r => hB r ▸ hne _
  have hdual : IsGenericFrames fun i => (dualFrame (normalFrames M i)).val :=
    (isGenericFrames_iff_triangleMinor _).2 hD0
  have hend : ∀ p, xMutationRun (innerArrows m) (involutionRun hm)
      (monomialPoint (innerArrows m) (layerValue M.val (height m 1 0))) (reflectVertex p) =
      monomialPoint (innerArrows m) D p * ∏ r, D r ^ ∑ j, sideArrow j p r := fun p => by
    rw [hrun p, monomialPoint, ← prod_mul_distrib]
    exact prod_congr rfl fun r _ => by rw [hB, zpow_add₀ (hD0 r)]
  refine ⟨hdual, fun p hp => ?_, fun k a b h => ?_⟩
  · rw [hend, monomialPoint_triangleMinor_inner hdual hp,
      prod_eq_one (fun r _ => by rw [(sum_sideArrow_of_inner hp r).1, zpow_zero]), mul_one]
    exact (vertexCoordinate_eq_frameVertexRatio (fun i => dualFrame (normalFrames M i)) _
      (sum_faceWeight p 0) hp).symm
  have h' : b + a = m ∧ b < m ∧ a < m := by omega
  have hW : layerValue M.val (height m 1 0) = triangleMinor fun i => (normalFrames M i).val :=
    layerValue_start M
  have hside : ∀ {c d : ℕ} (hcd : c + d = m ∧ c < m ∧ d < m),
      D (sideVertex hcd k) = sideMinor (fun i => (normalFrames M i).val) k d := fun {c d} hcd => by
    have hdc : d + c = m ∧ d < m ∧ c < m := by omega
    rw [← hB, reflectVertex_sideVertex hcd hdc, layerValue, if_neg, coe_normalFrames, sideMinor]
    · fin_cases k <;> congr 1 <;> simp [sideVertex, sideWeight, faceWeight] <;> omega
    · fin_cases k <;> simp [sideVertex]
  have hcorner : ∀ c, c = 0 ∨ c = m → sideMinor (fun i => (normalFrames M i).val) k c = 1 := by
    intro c hc
    rw [sideMinor, coe_normalFrames]
    rcases hc with rfl | rfl <;> fin_cases k <;>
      simp [sideWeight, frameMinor_unitFrames_first, frameMinor_unitFrames_second,
        frameMinor_unitFrames_third hdet]
  rw [← reflectVertex_sideVertex h' h k, hend,
    prod_sideArrow hD0 hside (hcorner 0 (.inl rfl)) (hcorner m (.inr rfl)),
    reflectVertex_sideVertex h' h k, hD, hW, sideFactor_turn hdual, sideFactor_turn hg,
    sideChange, frameMinor_turn (fun i => (normalFrames M i).val) k (by omega),
    frameMinor_turn (fun i => (normalFrames M i).val) k (by omega), add_zero,
    show m - a = b by omega]
  have hs : (if k = 2 then (-1 : K) ^ ((a + 1) * (m - (a + 1))) else 1) =
      if k = 2 then (-1) ^ ((a - 1) * (m - (a - 1))) else 1 := by
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
    refine if_congr Iff.rfl (neg_one_pow_congr ?_) rfl
    rw [show m - (x + 1 + 1) = y by omega, show m - (x + 1 - 1) = y + 2 by omega,
      Nat.add_sub_cancel]
    simp [Nat.even_add, Nat.even_mul]
  have hne' : (if k = 2 then (-1 : K) ^ ((a - 1) * (m - (a - 1))) else 1) ≠ 0 := by
    split_ifs <;> simp
  have hgk : IsGenericFrames fun i => (normalFrames M (k + i)).val :=
    (isGenericFrames_iff fun i => normalFrames M (k + i)).2
      (((isGenericFrames_iff _).1 hg).rotate k)
  have hsf : sideFactor (normalFrames M k).val (normalFrames M (k + 1)).val
      (normalFrames M (k + 2)).val a ≠ 0 := by
    simpa using sideFactor_ne_zero hgk (show 0 < a by omega) h.2.1
  rw [hs, mul_div_mul_left _ _ hne']
  field_simp

/-- **The involution of one triangle.**  Along the run the monomials of the minors of a generic
triangle become the vertex functions of the dual flags inside it, and on a side they are
multiplied by the factor of the triangle there. -/
theorem face_involutionRun (hm : 2 ≤ m) (g : Fin 3 → GL (Fin m) K)
    (hg : IsGenericTriple fun i => (g i : Flag K m))
    (hreg : IsRegularRun (innerArrows m) (involutionRun hm)
      (monomialPoint (innerArrows m) (triangleMinor fun i => (g i).val))) :
    IsGenericTriple (fun i => (dualFrame (g i) : Flag K m)) ∧
      (∀ (w : TripleIndex m) (p : TriangleVertex m), faceWeight p = w.1 →
        xMutationRun (innerArrows m) (involutionRun hm)
            (monomialPoint (innerArrows m) (triangleMinor fun i => (g i).val)) (reflectVertex p) =
          vertexCoordinate (fun i => (dualFrame (g i) : Flag K m)) w.1) ∧
      ∀ (k : Fin 3) (a b : ℕ) (h : a + b = m ∧ a < m ∧ b < m),
        xMutationRun (innerArrows m) (involutionRun hm)
            (monomialPoint (innerArrows m) (triangleMinor fun i => (g i).val)) (sideVertex h k) =
          monomialPoint (innerArrows m) (triangleMinor fun i => (g i).val) (sideVertex h k) *
            sideChange (fun i => g (k + i)) a := by
  have hgf := (isGenericFrames_iff g).2 hg
  obtain ⟨A, M, u, hM, hdet, hu, rfl⟩ := exists_eq_normalFrames g hgf
  have hflag : ∀ i, ((A * normalFrames M i * u i : GL (Fin m) K) : Flag K m) =
      ProjGenLinGroup.mk A • (normalFrames M i : Flag K m) := fun i =>
    QuotientGroup.mk_mul_of_mem _ (hu i)
  have hdflag : ∀ i, (dualFrame (A * normalFrames M i * u i) : Flag K m) =
      ProjGenLinGroup.mk (contragredientGL A) • (dualFrame (normalFrames M i) : Flag K m) :=
    fun i => by
      obtain ⟨b, hb, e, -⟩ := exists_dualFrame_mul A (normalFrames M i) (hu i)
      rw [e, QuotientGroup.mk_mul_of_mem _ hb]
      rfl
  have hg0 : IsGenericFrames fun i => (normalFrames M i).val := by
    rw [isGenericFrames_iff]
    have := isGenericTriple_smul hg (ProjGenLinGroup.mk A)⁻¹
    simpa only [hflag, inv_smul_smul] using this
  have hne : ∀ {g : Fin 3 → GL (Fin m) K}, IsGenericFrames (fun i => (g i).val) → ∀ p,
      monomialPoint (innerArrows m) (triangleMinor fun i => (g i).val) p ≠ 0 := fun h p =>
    prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (triangleMinor_ne_zero h j)
  set y := monomialPoint (innerArrows m)
    (triangleMinor fun i => (A * normalFrames M i * u i).val) with hy
  set y' := monomialPoint (innerArrows m) (triangleMinor fun i => (normalFrames M i).val) with hy'
  have hr : ∀ p : TriangleVertex m, (∀ j, faceWeight p j ≠ 0) → y p / y' p = 1 := fun p hp => by
    rw [div_eq_one_iff_eq (hne hg0 p), hy, monomialPoint_triangleMinor_inner hgf hp,
      monomialPoint_triangleMinor_inner hg0 hp,
      ← vertexCoordinate_eq_frameVertexRatio _ _ (sum_faceWeight p 0) hp,
      ← vertexCoordinate_eq_frameVertexRatio _ _ (sum_faceWeight p 0) hp]
    simp only [hflag, vertexCoordinate_smul]
  obtain ⟨hreg', hscale⟩ := xMutationRun_eq_mul (ε := innerArrows m) (ks := involutionRun hm)
    (r := fun p => y p / y' p) (x := y) (y := y')
    (fun k hk => hr k (faceWeight_ne_zero_of_mem hm k hk))
    (fun p => (div_mul_cancel₀ _ (hne hg0 p)).symm)
  obtain ⟨hgen, hinner, hside⟩ := face_normalFrames hm hM hdet hg0 (hreg' hreg)
  refine ⟨?_, fun w p hp => ?_, fun k a b h => ?_⟩
  · simp only [hdflag]
    exact isGenericTriple_smul ((isGenericFrames_iff _).1 hgen) _
  · have hp' : ∀ j, faceWeight p j ≠ 0 := fun j => by
      rw [hp]
      exact (mem_filter.1 w.2).2 j
    have hσ : ∀ j, faceWeight (reflectVertex p) j ≠ 0 := by
      obtain ⟨hx, hy, hz⟩ := forall_faceWeight_ne_zero.1 hp'
      obtain ⟨ex, ey, ez⟩ := (reflectVertex_weights p).2.2.2 ⟨hx, hy, hz⟩
      exact forall_faceWeight_ne_zero.2 ⟨ex ▸ hy, ey ▸ hx, ez ▸ hz⟩
    rw [hscale, hr _ hσ, one_mul, hinner p hp', ← hp]
    simp only [hdflag, vertexCoordinate_smul]
  · rw [hscale, hside, ← mul_assoc, div_mul_cancel₀ _ (hne hg0 _)]
    congr 1
    exact (sideChange_mul A (fun i => normalFrames M (k + i)) _ (fun i => hu (k + i))
      (by omega) h.2.1).symm

end GarsideBaxter.DonaldsonThomas.Involution
