/-
The chain maps of an antiparallel second move, with their components.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CurlChainMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiFamily

/-!
# The chain maps at an antiparallel bigon

The squares at an antiparallel bigon split their middle into the image of the first corner, the
family of the straightened bigon and a complement that maps onto the last corner.  So the inclusion
and the projection are chain maps inverse up to the homotopy made of the retraction and the
section, and their components can be read as foams.

* `FoamCat.StateFamily.exists_middleMaps`: the maps at a square that splits.
* `FoamCat.exists_isHomotopyInverse_antiBigon`: the chain maps at an antiparallel
  bigon.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.StateFamily

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StateFamily

variable {k R : Type} [CommRing k] [CommRing R] {O Λ Λ' : Type} {M : O → Λ → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  {M' : O → Λ' → Type} [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)]
  [∀ o l, Module k (M' o l)] [DecidableEq Λ] [DecidableEq Λ'] [Fintype Λ]
  {F : GlFoam.StateFamily k R M} {F' : GlFoam.StateFamily k R M'}

/-- **The maps at a square that splits.**  Where squares `a → y ⊕ z → c` split their middle, the
inclusion and the projection of the part over the one state `x` are chain maps, one inverse to the
other up to the homotopy made of the retraction and the section. -/
theorem exists_middleMaps (hF : F.IsNaturalComplex) (hF' : ∀ o v, F'.diff o v = 0) {a y z c : Λ}
    {x : Λ'} (hall : ∀ l, l = a ∨ l = y ∨ l = z ∨ l = c) (hall' : ∀ l, l = x) (hyz : y ≠ z)
    (ha : F.deg a = F.deg y - 1) (hz : F.deg z = F.deg y) (hc : F.deg c = F.deg y + 1)
    (S : ∀ o, BigonSquare R (M o a) (M o y) (M o z) (M o c) (M' o x))
    (h₁ : ∀ o, (S o).first₁ = F.component o a y) (h₂ : ∀ o, (S o).first₂ = F.component o a z)
    (h₃ : ∀ o, (S o).last₁ = F.component o y c) (h₄ : ∀ o, (S o).last₂ = F.component o z c)
    (hu : IsNaturalMap F F (-1) fun o =>
      (LinearMap.single R _ a).comp ((S o).retr₁.comp (LinearMap.proj y)) +
        (LinearMap.single R _ a).comp ((S o).retr₂.comp (LinearMap.proj z)) +
        (LinearMap.single R _ y).comp ((S o).sect₁.comp (LinearMap.proj c)) +
        (LinearMap.single R _ z).comp ((S o).sect₂.comp (LinearMap.proj c)))
    (hi : IsNaturalMap F' F 0 fun o =>
      (LinearMap.single R _ y).comp ((S o).incl₁.comp (LinearMap.proj x)) +
        (LinearMap.single R _ z).comp ((S o).incl₂.comp (LinearMap.proj x)))
    (hr : IsNaturalMap F F' 0 fun o =>
      (LinearMap.single R _ x).comp ((S o).proj₁.comp (LinearMap.proj y)) +
        (LinearMap.single R _ x).comp ((S o).proj₂.comp (LinearMap.proj z))) :
    ∃ (f : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l) (g : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l)
      (u : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l),
      IsNaturalMap F' F 0 f ∧ IsNaturalMap F F' 0 g ∧ IsNaturalMap F F (-1) u ∧
      (∀ o v, f o (F'.diff o v) = F.diff o (f o v)) ∧
      (∀ o v, g o (F.diff o v) = F'.diff o (g o v)) ∧ (∀ o v, g o (f o v) = v) ∧
      (∀ o v, f o (g o v) = v + F.diff o (u o v) + u o (F.diff o v)) ∧
      (∀ o v, f o v a = 0 ∧ f o v y = (S o).incl₁ (v x) ∧ f o v z = (S o).incl₂ (v x) ∧
        f o v c = 0) ∧
      ∀ o, (∀ w, g o (Pi.single a w) x = 0) ∧ (∀ w, g o (Pi.single y w) x = (S o).proj₁ w) ∧
        (∀ w, g o (Pi.single z w) x = (S o).proj₂ w) ∧ ∀ w, g o (Pi.single c w) x = 0 := by
  obtain ⟨hay, haz, hac, hyc, hzc⟩ : a ≠ y ∧ a ≠ z ∧ a ≠ c ∧ y ≠ c ∧ z ≠ c := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hh <;> subst hh <;> omega
  have zero : ∀ o l l' (v : M o l), F.deg l' ≠ F.deg l + 1 → F.component o l l' v = 0 :=
    fun o l l' v h => GlFoam.StateFamily.component_eq_zero hF h v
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
  set i : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l := fun o =>
    (LinearMap.single R _ y).comp ((S o).incl₁.comp (LinearMap.proj x)) +
      (LinearMap.single R _ z).comp ((S o).incl₂.comp (LinearMap.proj x))
  set r : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l := fun o =>
    (LinearMap.single R _ x).comp ((S o).proj₁.comp (LinearMap.proj y)) +
      (LinearMap.single R _ x).comp ((S o).proj₂.comp (LinearMap.proj z))
  set u : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l := fun o =>
    (LinearMap.single R _ a).comp ((S o).retr₁.comp (LinearMap.proj y)) +
      (LinearMap.single R _ a).comp ((S o).retr₂.comp (LinearMap.proj z)) +
      (LinearMap.single R _ y).comp ((S o).sect₁.comp (LinearMap.proj c)) +
      (LinearMap.single R _ z).comp ((S o).sect₂.comp (LinearMap.proj c))
  have ua : ∀ o v, u o v a = (S o).retr₁ (v y) + (S o).retr₂ (v z) := fun o v => by
    simp [u, hay, haz]
  have uy : ∀ o v, u o v y = (S o).sect₁ (v c) := fun o v => by simp [u, hay.symm, hyz]
  have uz : ∀ o v, u o v z = (S o).sect₂ (v c) := fun o v => by simp [u, haz.symm, hyz.symm]
  have uc : ∀ o v, u o v c = 0 := fun o v => by simp [u, hac.symm, hyc.symm, hzc.symm]
  have iv : ∀ o v, i o v a = 0 ∧ i o v y = (S o).incl₁ (v x) ∧ i o v z = (S o).incl₂ (v x) ∧
      i o v c = 0 := fun o v => by
    simp [i, hay, haz, hyz, hyz.symm, hyc.symm, hzc.symm]
  have rx : ∀ o v, r o v x = (S o).proj₁ (v y) + (S o).proj₂ (v z) := fun o v => by simp [r]
  refine ⟨i, r, fun o => -u o, hi, hr, hu.neg, fun o v => ?_, fun o v => ?_, fun o v => ?_,
    fun o v => ?_, iv, fun o => ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩⟩
  · rw [hF', map_zero]
    refine funext fun l => ?_
    rcases hall l with rfl | rfl | rfl | rfl <;> symm
    · exact da o _
    · rw [dm o _ _ rfl, (iv o v).1, map_zero]
      rfl
    · rw [dm o _ _ hz, (iv o v).1, map_zero]
      rfl
    · rw [dc, (iv o v).2.1, (iv o v).2.2.1, ← h₃, ← h₄, (S o).diff_incl]
      rfl
  · rw [hF']
    refine funext fun l => ?_
    obtain rfl := hall' l
    rw [rx, dm o _ _ rfl, dm o _ _ hz, ← h₁, ← h₂, (S o).proj_diff]
    rfl
  · refine funext fun l => ?_
    obtain rfl := hall' l
    rw [rx, (iv o v).2.1, (iv o v).2.2.1, (S o).proj_incl]
  · refine funext fun l => ?_
    simp only [LinearMap.neg_apply, map_neg, Pi.add_apply, Pi.neg_apply]
    rcases hall l with rfl | rfl | rfl | rfl
    · rw [(iv o _).1, da, ua, dm o v y rfl, dm o v z hz, ← h₁, ← h₂, (S o).retr_diff]
      abel
    · rw [(iv o _).2.1, rx, dm o (u o v) _ rfl, ua, uy, dc, ← h₁, ← h₃, ← h₄]
      linear_combination (norm := module) (S o).fst_total (v _) (v z)
    · rw [(iv o _).2.2.1, rx, dm o (u o v) _ hz, ua, uz, dc, ← h₂, ← h₃, ← h₄]
      linear_combination (norm := module) (S o).snd_total (v y) (v _)
    · rw [(iv o _).2.2.2, dc, uy, uz, uc, ← h₃, ← h₄, (S o).diff_sect]
      abel
  all_goals simp [rx, hyz, hyz.symm, hyc, hzc, hay.symm, haz.symm]

end StateFamily

section Bigon

open GlFoam.DrawnDiagram.BigonStraightening

variable {E D : DrawnDiagram} {A B : Fin D.numCrossings} {l : Bool}
  (S : GlFoam.DrawnDiagram.BigonStraightening E D A B l) (hD : ∀ x, D.colour x = 1) {N : ℕ}

-- the families of local complexes are large terms to unify
set_option maxHeartbeats 4000000 in
/-- **The chain maps at an antiparallel bigon, with their components.**  Natural squares with the
steps of the differential give maps that are the inclusion and the projection of the straightened
bigon, inverse up to homotopy. -/
theorem exists_isHomotopyInverse_antiBigon (K : S.LocalSquares hD N)
    (h₁ : ∀ o, (K.corners o).first₁ = (localFamily hD S.split N ℤ).component o ![0, 1] ![0, 0])
    (h₂ : ∀ o, (K.corners o).first₂ = (localFamily hD S.split N ℤ).component o ![0, 1] ![1, 1])
    (h₃ : ∀ o, (K.corners o).last₁ = (localFamily hD S.split N ℤ).component o ![0, 0] ![1, 0])
    (h₄ : ∀ o, (K.corners o).last₂ = (localFamily hD S.split N ℤ).component o ![1, 1] ![1, 0])
    (hcross : ∀ d, ((S.crossing d).1 : ℕ) = d) (hA : (A : ℕ) = E.numCrossings)
    (hB : (B : ℕ) = E.numCrossings + 1) :
    ∃ (F : GradedChainMap N E D 0) (G : GradedChainMap N D E 0), F.IsHomotopyInverse G ∧
      (∀ o o' m, ¬ (o' = o ∧ (m = ![0, 0] ∨ m = ![1, 1])) →
        F.component (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0))
            (splitState hD S.split (o', m)) = 0 ∧
          G.component (splitState hD S.split (o', m))
            (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0)) = 0) ∧
      ∀ o, F.component (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0))
            (splitState hD S.split (o, ![0, 0])) = (K.corners o).incl₁ ∧
        F.component (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0))
            (splitState hD S.split (o, ![1, 1])) = (K.corners o).incl₂ ∧
        G.component (splitState hD S.split (o, ![0, 0]))
            (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0)) =
          (K.corners o).proj₁ ∧
        G.component (splitState hD S.split (o, ![1, 1]))
            (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0)) =
          (K.corners o).proj₂ := by
  classical
  have hE := S.colour_eq hD
  have hsign : ∀ c, D.IsPositive (S.split (.inl c)) ↔
      E.IsPositive (Equiv.sumEmpty _ (Fin 0) (.inl c)) := fun d => S.positive_iff d
  have key : ∀ m : Fin 2 → Fin 2, m = ![0, 1] ∨ m = ![0, 0] ∨ m = ![1, 1] ∨ m = ![1, 0] := by
    decide
  have hd : ∀ o v, (localFamily hE (Equiv.sumEmpty _ (Fin 0)) N ℤ).diff o v = 0 := fun o v =>
    funext fun m => by
      rw [diff_apply]
      exact Finset.sum_eq_zero fun m' _ => GlFoam.StateFamily.component_eq_zero
        (isNaturalComplex_localFamily hE _ (E.isComplex N ℤ))
        (by rw [Subsingleton.elim m' m]; omega) _
  obtain ⟨f, g, u, hf, hg, hu, cf, cg, hgf, hfg, fval, gval⟩ :=
    FoamCat.StateFamily.exists_middleMaps
      (F := localFamily hD S.split N ℤ) (F' := localFamily hE (Equiv.sumEmpty _ (Fin 0)) N ℤ)
      (isNaturalComplex_localFamily hD S.split (D.isComplex N ℤ)) hd key
      (fun m => Subsingleton.elim m Fin.elim0) (by decide)
      (by rw [localFamily_deg_split, localFamily_deg_split]; simp)
      (by rw [localFamily_deg_split, localFamily_deg_split]; simp)
      (by rw [localFamily_deg_split, localFamily_deg_split]; simp)
      K.corners h₁ h₂ h₃ h₄
      ((((isNaturalMap_local (by decide) K.shift_retr.1).add
        (isNaturalMap_local (by decide) K.shift_retr.2)).add
          (isNaturalMap_local (by decide) K.shift_sect.1)).add
            (isNaturalMap_local (by decide) K.shift_sect.2))
      ((isNaturalMap_into (by decide) K.shift_incl.1).add
        (isNaturalMap_into (by decide) K.shift_incl.2))
      ((isNaturalMap_out (by decide) K.shift_proj.1).add
        (isNaturalMap_out (by decide) K.shift_proj.2))
  obtain ⟨F, G, hFG, hFc, hGc⟩ := exists_isHomotopyInverse_component hE _ hD S.split hsign hf cf hg
    cg (u := fun _ => 0) GlFoam.StateFamily.IsNaturalMap.zero (fun o v => by simp [hgf]) hu hfg
  refine ⟨F, G, hFG, ?_⟩
  have sE : ∀ x, splitSign hE (Equiv.sumEmpty (Fin E.numCrossings) (Fin 0)) x = 1 := fun x =>
    splitSign_eq_one hE _ (fun y => by
      rcases y with b | i
      · rfl
      · exact i.elim0) x
  have sD : ∀ x, splitSign hD S.split x = 1 := fun x =>
    splitSign_eq_one hD S.split (fun y => by
      rcases y with b | i
      · exact hcross b
      · fin_cases i
        exacts [hA, hB]) x
  have Fv : ∀ o m v, F.component (splitState hE (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0))
      (splitState hD S.split (o, m)) v = f o (Pi.single Fin.elim0 v) m := fun o m v => by
    rw [hFc, chainComponent_apply, sE, sD, mul_one, one_smul]
  have Gv : ∀ o m v, G.component (splitState hD S.split (o, m))
      (splitState hE (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0)) v =
        g o (Pi.single m v) Fin.elim0 := fun o m v => by
    rw [hGc, chainComponent_apply, sE, sD, mul_one, one_smul]
  refine ⟨fun o o' m hm => ?_, fun o => ⟨?_, ?_, ?_, ?_⟩⟩
  · by_cases ho : o' = o
    · subst ho
      simp only [true_and, not_or] at hm
      rcases key m with rfl | rfl | rfl | rfl
      · exact ⟨LinearMap.ext fun v => (Fv o' _ v).trans (fval o' _).1,
          LinearMap.ext fun v => (Gv o' _ v).trans ((gval o').1 v)⟩
      · exact absurd rfl hm.1
      · exact absurd rfl hm.2
      · exact ⟨LinearMap.ext fun v => (Fv o' _ v).trans (fval o' _).2.2.2,
          LinearMap.ext fun v => (Gv o' _ v).trans ((gval o').2.2.2 v)⟩
    · exact ⟨by rw [hFc, chainComponent_eq_zero hE _ hD S.split ho],
        by rw [hGc, chainComponent_eq_zero hD S.split hE _ (Ne.symm ho)]⟩
  · refine LinearMap.ext fun v => ((Fv o _ v).trans (fval o _).2.1).trans ?_
    rw [Pi.single_eq_same]
  · refine LinearMap.ext fun v => ((Fv o _ v).trans (fval o _).2.2.1).trans ?_
    rw [Pi.single_eq_same]
  · exact LinearMap.ext fun v => (Gv o _ v).trans ((gval o).2.1 v)
  · exact LinearMap.ext fun v => (Gv o _ v).trans ((gval o).2.2.1 v)

end Bigon

end FoamCat
