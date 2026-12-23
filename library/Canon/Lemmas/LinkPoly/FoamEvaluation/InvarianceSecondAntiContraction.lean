/-
The contraction of the square of an antiparallel bigon to the bigon pulled straight.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelAlgebra

/-!
# Contracting the square of an antiparallel bigon

Near the bigon the complex over one choice at the other crossings is a square `a → y ⊕ z → c`.
Maps back along its sides and natural maps to and from a family of one local state that together
split `y ⊕ z` contract the square to that family.  For a straightening of the bigon that family
is the one of the straightened diagram, whose crossings are the outer ones.

* `GlFoam.StateFamily.BigonContraction`: the maps and their laws.
* `GlFoam.StateFamily.BigonContraction.equivalent`: the contraction.
* `GlFoam.DrawnDiagram.BigonStraightening.split`: the bigon as the local crossings.
* `GlFoam.DrawnDiagram.BigonStraightening.stateShift_eq`: the powers of `q`.
-/

namespace GlFoam

namespace StateFamily

variable {k R : Type} [CommRing k] [CommRing R] {O Λ Λ' : Type} {M : O → Λ → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  {M' : O → Λ' → Type} [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)]
  [∀ o l, Module k (M' o l)] [DecidableEq Λ] [DecidableEq Λ']

/-- Natural maps that split the middle `y`, `z` of a square from `a` to `c` into the image of `a`,
the local state `x` of another family and a complement that maps onto `c`. -/
structure BigonContraction (F : StateFamily k R M) (F' : StateFamily k R M') (a y z c : Λ)
    (x : Λ') where
  /-- Back from the first middle state. -/
  sY : ∀ o, M o y →ₗ[R] M o a
  /-- Back from the second middle state. -/
  sZ : ∀ o, M o z →ₗ[R] M o a
  /-- Back from the end to the first middle state. -/
  tY : ∀ o, M o c →ₗ[R] M o y
  /-- Back from the end to the second middle state. -/
  tZ : ∀ o, M o c →ₗ[R] M o z
  /-- The first component of the inclusion. -/
  iY : ∀ o, M' o x →ₗ[R] M o y
  /-- The second component of the inclusion. -/
  iZ : ∀ o, M' o x →ₗ[R] M o z
  /-- The first component of the projection. -/
  pY : ∀ o, M o y →ₗ[R] M' o x
  /-- The second component of the projection. -/
  pZ : ∀ o, M o z →ₗ[R] M' o x
  /-- `sY` is natural. -/
  natural_sY : IsNaturalMap F F (-1) fun o =>
    (LinearMap.single R _ a).comp ((sY o).comp (LinearMap.proj y))
  /-- `sZ` is natural. -/
  natural_sZ : IsNaturalMap F F (-1) fun o =>
    (LinearMap.single R _ a).comp ((sZ o).comp (LinearMap.proj z))
  /-- `tY` is natural. -/
  natural_tY : IsNaturalMap F F (-1) fun o =>
    (LinearMap.single R _ y).comp ((tY o).comp (LinearMap.proj c))
  /-- `tZ` is natural. -/
  natural_tZ : IsNaturalMap F F (-1) fun o =>
    (LinearMap.single R _ z).comp ((tZ o).comp (LinearMap.proj c))
  /-- `iY` is natural. -/
  natural_iY : IsNaturalMap F' F 0 fun o =>
    (LinearMap.single R _ y).comp ((iY o).comp (LinearMap.proj x))
  /-- `iZ` is natural. -/
  natural_iZ : IsNaturalMap F' F 0 fun o =>
    (LinearMap.single R _ z).comp ((iZ o).comp (LinearMap.proj x))
  /-- `pY` is natural. -/
  natural_pY : IsNaturalMap F F' 0 fun o =>
    (LinearMap.single R _ x).comp ((pY o).comp (LinearMap.proj y))
  /-- `pZ` is natural. -/
  natural_pZ : IsNaturalMap F F' 0 fun o =>
    (LinearMap.single R _ x).comp ((pZ o).comp (LinearMap.proj z))
  /-- The way back undoes the steps from `a`. -/
  left : ∀ o v, sY o (F.component o a y v) + sZ o (F.component o a z v) = v
  /-- The steps into `c` undo the way back. -/
  right : ∀ o v, F.component o y c (tY o v) + F.component o z c (tZ o v) = v
  /-- The projection undoes the inclusion. -/
  project : ∀ o v, pY o (iY o v) + pZ o (iZ o v) = v
  /-- The inclusion lands in cycles. -/
  step_incl : ∀ o v, F.component o y c (iY o v) + F.component o z c (iZ o v) = 0
  /-- The way back kills the inclusion. -/
  back_incl : ∀ o v, sY o (iY o v) + sZ o (iZ o v) = 0
  /-- The projection kills the way back from `c`. -/
  project_back : ∀ o v, pY o (tY o v) + pZ o (tZ o v) = 0
  /-- The two ways back compose to zero. -/
  back_back : ∀ o v, sY o (tY o v) + sZ o (tZ o v) = 0
  /-- The three parts make up `y`. -/
  split_yy : ∀ o v, F.component o a y (sY o v) + iY o (pY o v) + tY o (F.component o y c v) = v
  /-- They have no part from `z` to `y`. -/
  split_zy : ∀ o v, F.component o a y (sZ o v) + iY o (pZ o v) + tY o (F.component o z c v) = 0
  /-- They have no part from `y` to `z`. -/
  split_yz : ∀ o v, F.component o a z (sY o v) + iZ o (pY o v) + tZ o (F.component o y c v) = 0
  /-- The three parts make up `z`. -/
  split_zz : ∀ o v, F.component o a z (sZ o v) + iZ o (pZ o v) + tZ o (F.component o z c v) = v

/-- **The contraction.**  The four local states are `a`, `y`, `z`, `c`, in the degrees `n - 1`,
`n`, `n`, `n + 1`, and the other family has one local state and no local differential. -/
theorem BigonContraction.equivalent [Fintype Λ] [Fintype Λ'] {F : StateFamily k R M}
    {F' : StateFamily k R M'} {a y z c : Λ} {x : Λ'} (K : BigonContraction F F' a y z c x)
    (hF : F.IsNaturalComplex) (hall : ∀ l, l = a ∨ l = y ∨ l = z ∨ l = c) (hyz : y ≠ z)
    (hall' : ∀ l, l = x) (ha : F.deg a = F.deg y - 1) (hz : F.deg z = F.deg y)
    (hc : F.deg c = F.deg y + 1) (hd : ∀ o v, F'.diff o v = 0) : Equivalent F F' := by
  classical
  have hne : a ≠ y ∧ a ≠ z ∧ a ≠ c ∧ y ≠ c ∧ z ≠ c := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hh <;> subst hh <;> omega
  obtain ⟨hay, haz, hac, hyc, hzc⟩ := hne
  let u : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l := fun o =>
    (LinearMap.single R _ a).comp ((K.sY o).comp (LinearMap.proj y)) +
      (LinearMap.single R _ a).comp ((K.sZ o).comp (LinearMap.proj z)) +
      (LinearMap.single R _ y).comp ((K.tY o).comp (LinearMap.proj c)) +
      (LinearMap.single R _ z).comp ((K.tZ o).comp (LinearMap.proj c))
  let i : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l := fun o =>
    (LinearMap.single R _ y).comp ((K.iY o).comp (LinearMap.proj x)) +
      (LinearMap.single R _ z).comp ((K.iZ o).comp (LinearMap.proj x))
  let r : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l := fun o =>
    (LinearMap.single R _ x).comp ((K.pY o).comp (LinearMap.proj y)) +
      (LinearMap.single R _ x).comp ((K.pZ o).comp (LinearMap.proj z))
  -- the values of the maps
  have ua : ∀ o v, u o v a = K.sY o (v y) + K.sZ o (v z) := fun o v => by
    simp [u, hay, haz]
  have uy : ∀ o v, u o v y = K.tY o (v c) := fun o v => by simp [u, hay.symm, hyz]
  have uz : ∀ o v, u o v z = K.tZ o (v c) := fun o v => by simp [u, haz.symm, hyz.symm]
  have uc : ∀ o v, u o v c = 0 := fun o v => by simp [u, hac.symm, hyc.symm, hzc.symm]
  have ia : ∀ o v, i o v a = 0 := fun o v => by simp [i, hay, haz]
  have iy : ∀ o v, i o v y = K.iY o (v x) := fun o v => by simp [i, hyz]
  have iz : ∀ o v, i o v z = K.iZ o (v x) := fun o v => by simp [i, hyz.symm]
  have ic : ∀ o v, i o v c = 0 := fun o v => by simp [i, hyc.symm, hzc.symm]
  have rx : ∀ o v, r o v x = K.pY o (v y) + K.pZ o (v z) := fun o v => by simp [r]
  -- the values of the differential
  have zero : ∀ o l l' (v : M o l), F.deg l' ≠ F.deg l + 1 → F.component o l l' v = 0 :=
    fun o l l' v h => component_eq_zero hF h v
  have da : ∀ o v, F.diff o v a = 0 := fun o v => by
    rw [diff_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases hall l with rfl | rfl | rfl | rfl <;> exact zero o _ _ _ (by omega)
  have dm : ∀ o v m, F.deg m = F.deg y → F.diff o v m = F.component o a m (v a) :=
    fun o v m hm => by
      rw [diff_apply, Finset.sum_eq_single a (fun l _ hl => ?_) (by simp)]
      rcases hall l with rfl | rfl | rfl | rfl
      · exact absurd rfl hl
      all_goals exact zero o _ _ _ (by omega)
  have dc : ∀ o v, F.diff o v c =
      F.component o y c (v y) + F.component o z c (v z) := fun o v => by
    rw [diff_apply, Finset.sum_eq_add y z hyz (fun l _ hl => ?_) (by simp) (by simp)]
    rcases hall l with rfl | rfl | rfl | rfl
    · exact zero o _ _ _ (by omega)
    · exact absurd rfl hl.1
    · exact absurd rfl hl.2
    · exact zero o _ _ _ (by omega)
  have ext_at : ∀ o (v w : ∀ l, M o l), v a = w a → v y = w y → v z = w z → v c = w c → v = w :=
    fun o v w p q t e => funext fun l => by
      rcases hall l with rfl | rfl | rfl | rfl <;> assumption
  refine (equivalent_of_contraction hF u i r
    (((K.natural_sY.add K.natural_sZ).add K.natural_tY).add K.natural_tZ)
    (K.natural_iY.add K.natural_iZ) (K.natural_pY.add K.natural_pZ) (fun o v => ?_) (fun o v => ?_)
    (fun o v => ?_) (fun o v => ?_) (fun o v => ?_) (fun o p hp v => ?_) fun o v => ?_).1
  · refine ext_at o _ _ ?_ ?_ ?_ ?_ <;> simp [ua, uy, uz, uc, K.back_back]
  · refine ext_at o _ _ ?_ ?_ ?_ ?_
    · rw [ua, dm o _ y rfl, dm o _ z hz, K.left]
    · rw [uy, dc, uy, uz, K.right]
    · rw [uz, dc, uy, uz, K.right]
    · rw [uc, uc]
  · refine ext_at o _ _ ?_ ?_ ?_ ?_ <;> simp [ua, uy, uz, uc, iy, iz, ic, K.back_incl]
  · funext l
    obtain rfl := hall' l
    simp [rx, uy, uz, K.project_back]
  · funext l
    obtain rfl := hall' l
    rw [rx, iy, iz, K.project]
  · -- the projection factors through the other family
    have pap : ∀ w, p w = w - F.diff o (u o w) - u o (F.diff o w) := fun w => by rw [hp]; rfl
    have key : ∀ w, p w = i o (r o w) := fun w => by
      rw [pap]
      refine ext_at o _ _ ?_ ?_ ?_ ?_ <;> simp only [Pi.sub_apply]
      · rw [ua, da, dm o _ y rfl, dm o _ z hz, K.left, ia]
        abel
      · rw [uy, dm o _ y rfl, dc, ua, iy, rx]
        have h₁ := K.split_yy o (w y)
        have h₂ := K.split_zy o (w z)
        simp only [map_add]
        linear_combination (norm := abel) (-1 : ℤ) • h₁ + (-1 : ℤ) • h₂
      · rw [uz, dm o _ z hz, dc, ua, iz, rx]
        have h₁ := K.split_yz o (w y)
        have h₂ := K.split_zz o (w z)
        simp only [map_add]
        linear_combination (norm := abel) (-1 : ℤ) • h₁ + (-1 : ℤ) • h₂
      · rw [uc, dc, uy, uz, K.right, ic]
        abel
    have hri : ∀ w, r o (i o w) = w := fun w => funext fun l => by
      obtain rfl := hall' l
      rw [rx, iy, iz, K.project]
    rw [key, key v, hri, hri]
  · have hdi : F.diff o (i o v) = 0 := by
      refine ext_at o _ _ ?_ ?_ ?_ ?_ <;> simp only [Pi.zero_apply]
      · exact da o _
      · rw [dm o _ y rfl, ia, map_zero]
      · rw [dm o _ z hz, ia, map_zero]
      · rw [dc, iy, iz, K.step_incl]
    simp [hd, hdi]

end StateFamily

namespace DrawnDiagram

namespace BigonStraightening

variable {E D : DrawnDiagram} {A B : Fin D.numCrossings} {l : Bool}
  (S : BigonStraightening E D A B l)

/-- The crossings of the straightened diagram are the outer ones, those of the bigon local. -/
noncomputable def split : Fin E.numCrossings ⊕ Fin 2 ≃ Fin D.numCrossings :=
  Equiv.ofBijective (Sum.elim (fun d => (S.crossing d).1) ![A, B]) (by
    have hout : ∀ d, (S.crossing d).1 ≠ A ∧ (S.crossing d).1 ≠ B := fun d =>
      not_or.1 (S.crossing d).2
    refine ⟨?_, fun c => ?_⟩
    · rintro (d | i) (d' | i') h
      · exact congrArg Sum.inl (S.crossing.injective (Subtype.ext h))
      · fin_cases i'
        exacts [absurd h (hout d).1, absurd h (hout d).2]
      · fin_cases i
        exacts [absurd h.symm (hout d').1, absurd h.symm (hout d').2]
      · fin_cases i <;> fin_cases i' <;> first
          | rfl
          | exact absurd h S.bigon.ne
          | exact absurd h.symm S.bigon.ne
    · by_cases hc : c = A ∨ c = B
      · rcases hc with rfl | rfl
        exacts [⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩]
      · exact ⟨.inl (S.crossing.symm ⟨c, hc⟩), by simp⟩)

/-- The powers of `q` differ by the choices at the bigon. -/
theorem stateShift_eq (hD : ∀ e, D.colour e = 1) (N : ℕ) {r : E.State} {R : D.State} {a b : ℕ}
    (h : S.Agrees r R a b) : D.stateShift N R = E.stateShift N r + ((b : ℤ) - a) := by
  classical
  have hA : D.crossingSign A = -1 := if_neg S.bigon.negative
  have hB : D.crossingSign B = 1 := if_pos S.bigon.positive
  have hbase : ∀ c, D.baseShift N c = (N : ℤ) - 1 := fun c => by
    simp [baseShift, leftColour, rightColour, hD]
  have hbase' : ∀ d, E.baseShift N d = (N : ℤ) - 1 := fun d => by
    simp [baseShift, leftColour, rightColour, S.colour_eq hD]
  rw [stateShift, ← S.split.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_two, stateShift]
  show (∑ d, D.crossingSign (S.crossing d).1 *
      (D.baseShift N (S.crossing d).1 + (R (S.crossing d).1 : ℕ))) +
    (D.crossingSign A * (D.baseShift N A + (R A : ℕ)) +
      D.crossingSign B * (D.baseShift N B + (R B : ℕ))) = _
  congr 1
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [h.1, hbase, hbase']
    simp [crossingSign, S.positive_iff]
  · rw [hA, hB, h.2.1, h.2.2, hbase, hbase]
    ring

end BigonStraightening

end DrawnDiagram

end GlFoam
