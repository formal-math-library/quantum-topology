/-
The chain maps of a parallel second move, with their components.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CurlChainMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelFamily

/-!
# The chain maps at a parallel bigon

The local complexes at a parallel bigon are squares `a → b ⊕ c → e`, of which `b` smooths both
crossings.  Natural maps `h : c → a` and `s : e → c` that contract the square give maps to and
from `b`: into the square by `1 - s d` and out of it by `1 - d h`, with explicit homotopy.  So the
chain maps of the second move have named components, and can be read as foams.

* `FoamCat.StateFamily.exists_squareMaps`: the maps at a square.
* `FoamCat.exists_isHomotopyInverse_bigon`: the chain maps at a parallel bigon.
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

/-- **The maps at a square.**  If `h` and `s` contract the square `a → b ⊕ c → e` and `i`, `r` are
inverse maps between a family without differential and the corner `b`, then `i - u d i` and
`r - r d u'` are chain maps inverse up to the homotopy `-(u' + u)`, where `u'` and `u` are `h` and
`s` read on the square. -/
theorem exists_squareMaps (hF : F.IsNaturalComplex) (hF' : ∀ o v, F'.diff o v = 0) {a b c e : Λ}
    (hall : ∀ l, l = a ∨ l = b ∨ l = c ∨ l = e) (hca : c ≠ a) (hbc : b ≠ c)
    (ha : F.deg a = F.deg b - 1) (hc : F.deg c = F.deg b) (he : F.deg e = F.deg b + 1)
    (h : ∀ o, M o c →ₗ[R] M o a) (s : ∀ o, M o e →ₗ[R] M o c)
    (hu : IsNaturalMap F F (-1) fun o =>
      (LinearMap.single R _ a).comp ((h o).comp (LinearMap.proj c)))
    (hv : IsNaturalMap F F (-1) fun o =>
      (LinearMap.single R _ c).comp ((s o).comp (LinearMap.proj e)))
    (hleft : ∀ o x, h o (F.component o a c x) = x)
    (hright : ∀ o x, F.component o c e (s o x) = x) (hs : ∀ o x, h o (s o x) = 0)
    (hinj : ∀ o x, h o x = 0 → F.component o c e x = 0 → x = 0)
    {i : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l} {r : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l}
    (hi : IsNaturalMap F' F 0 i) (hr : IsNaturalMap F F' 0 r)
    (hib : ∀ o v l, l ≠ b → i o v l = 0) (hrb : ∀ o v, r o v = r o (Pi.single b (v b)))
    (hri : ∀ o v, r o (i o v) = v) (hir : ∀ o v, i o (r o v) = Pi.single b (v b)) :
    ∃ (f : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l) (g : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l)
      (u : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l),
      IsNaturalMap F' F 0 f ∧ IsNaturalMap F F' 0 g ∧ IsNaturalMap F F (-1) u ∧
      (∀ o v, f o (F'.diff o v) = F.diff o (f o v)) ∧
      (∀ o v, g o (F.diff o v) = F'.diff o (g o v)) ∧ (∀ o v, g o (f o v) = v) ∧
      (∀ o v, f o (g o v) = v + F.diff o (u o v) + u o (F.diff o v)) ∧
      (∀ o v, f o v b = i o v b ∧ f o v c = -s o (F.component o b e (i o v b)) ∧
        ∀ l, l ≠ b → l ≠ c → f o v l = 0) ∧
      ∀ o, (∀ x, g o (Pi.single b x) = r o (Pi.single b x)) ∧
        (∀ x, g o (Pi.single c x) = -r o (Pi.single b (F.component o a b (h o x)))) ∧
        ∀ l, l ≠ b → l ≠ c → ∀ x, g o (Pi.single l x) = 0 := by
  obtain ⟨hab, hae, hbe, hce⟩ : a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hh <;> subst hh <;> omega
  -- vectors on the square
  have ext_at : ∀ o (v w : ∀ l, M o l), v a = w a → v b = w b → v c = w c → v e = w e → v = w :=
    fun o v w p q t z => funext fun l => by
      rcases hall l with rfl | rfl | rfl | rfl <;> assumption
  have dval : ∀ o v, F.diff o v a = 0 ∧ F.diff o v b = F.component o a b (v a) ∧
      F.diff o v c = F.component o a c (v a) ∧
      F.diff o v e = F.component o b e (v b) + F.component o c e (v c) := by
    intro o v
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [diff_apply]
    · refine Finset.sum_eq_zero fun l _ => ?_
      rcases hall l with rfl | rfl | rfl | rfl <;>
        exact GlFoam.StateFamily.component_eq_zero hF (by omega) _
    · refine Finset.sum_eq_single a (fun l _ hl => ?_) (by simp)
      rcases hall l with rfl | rfl | rfl | rfl
      · exact absurd rfl hl
      all_goals exact GlFoam.StateFamily.component_eq_zero hF (by omega) _
    · refine Finset.sum_eq_single a (fun l _ hl => ?_) (by simp)
      rcases hall l with rfl | rfl | rfl | rfl
      · exact absurd rfl hl
      all_goals exact GlFoam.StateFamily.component_eq_zero hF (by omega) _
    · refine Finset.sum_eq_add b c hbc (fun l _ hl => ?_) (by simp) (by simp)
      rcases hall l with rfl | rfl | rfl | rfl
      · exact GlFoam.StateFamily.component_eq_zero hF (by omega) _
      · exact absurd rfl hl.1
      · exact absurd rfl hl.2
      · exact GlFoam.StateFamily.component_eq_zero hF (by omega) _
  have square : ∀ o x, F.component o b e (F.component o a b x) =
      -F.component o c e (F.component o a c x) := fun o x => by
    have key := congrFun (hF.2 o (Pi.single a x)) e
    rw [(dval o _).2.2.2, (dval o _).2.1, (dval o _).2.2.1, Pi.single_eq_same, Pi.zero_apply]
      at key
    exact eq_neg_of_add_eq_zero_left key
  set ua : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l := fun o =>
    (LinearMap.single R _ a).comp ((h o).comp (LinearMap.proj c))
  set uc : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l := fun o =>
    (LinearMap.single R _ c).comp ((s o).comp (LinearMap.proj e))
  set f : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l := fun o =>
    i o - (uc o).comp ((F.diff o).comp (i o))
  set g : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l := fun o =>
    r o - (r o).comp ((F.diff o).comp (ua o))
  have fval : ∀ o v, f o v = i o v - Pi.single c (s o (F.component o b e (i o v b))) :=
    fun o v => by
      show i o v - Pi.single c (s o (F.diff o (i o v) e)) = _
      rw [(dval o _).2.2.2, hib o v c hbc.symm, map_zero, add_zero]
  have gval : ∀ o v, g o v = r o v - r o (Pi.single b (F.component o a b (h o (v c)))) :=
    fun o v => by
      show r o v - r o (F.diff o (Pi.single a (h o (v c)))) = _
      rw [hrb o (F.diff o _), (dval o _).2.1, Pi.single_eq_same]
  have rc : ∀ o x, r o (Pi.single c x) = 0 := fun o x => by
    rw [hrb, Pi.single_eq_of_ne hbc, Pi.single_zero, map_zero]
  refine ⟨f, g, fun o => -(ua o + uc o),
    hi.sub ((hi.comp hF.1 (zero_add 1)).comp hv (add_neg_cancel 1)),
    hr.sub ((hu.comp hF.1 (neg_add_cancel 1)).comp hr (add_zero 0)),
    (hu.add hv).neg, fun o v => ?_, fun o v => ?_, fun o v => ?_, fun o v => ?_,
    fun o v => ⟨?_, ?_, fun l hlb hlc => ?_⟩, fun o => ⟨fun x => ?_, fun x => ?_,
      fun l hlb hlc x => ?_⟩⟩
  · rw [hF', map_zero, fval, map_sub]
    refine (ext_at o _ _ ?_ ?_ ?_ ?_).symm <;>
      simp [(dval o _).1, (dval o _).2.1, (dval o _).2.2.1, (dval o _).2.2.2, hib o v a hab,
        hib o v c hbc.symm, hca.symm, hbc, hright]
  · rw [hF', gval, (dval o _).2.2.1, hleft, hrb o (F.diff o v), (dval o _).2.1, sub_self]
  · rw [gval o (f o v), fval, map_sub, hri, rc, sub_zero]
    simp [hib o v c hbc.symm, hs]
  · set y := v b - F.component o a b (h o (v c)) with hy
    have hig : i o (g o v) = Pi.single b y := by
      rw [gval, map_sub, hir, hir, Pi.single_eq_same, ← Pi.single_sub]
    have huv : ∀ w, (-(ua o + uc o)) w = -(Pi.single a (h o (w c)) + Pi.single c (s o (w e))) :=
      fun w => rfl
    -- the projection to the corner has no part at `c`
    have hz : v c - F.component o a c (h o (v c)) - s o (F.component o c e (v c)) +
        s o (F.component o c e (F.component o a c (h o (v c)))) = 0 := by
      refine hinj o _ ?_ ?_
      · rw [map_add, map_sub, map_sub, hleft, hs, hs]
        simp
      · rw [map_add, map_sub, map_sub, hright, hright]
        abel
    beta_reduce
    rw [fval, hig, Pi.single_eq_same, huv, huv]
    refine ext_at o _ _ ?_ ?_ ?_ ?_
    · simp [(dval o _).1, (dval o _).2.2.1, hab, hca.symm, hleft]
    · simp [(dval o _).2.1, hab.symm, hbc, hca.symm, hy, sub_eq_add_neg]
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, zero_sub,
        Pi.single_eq_of_ne hbc.symm, Pi.single_eq_of_ne hca, (dval o _).2.2.1,
        Pi.single_eq_of_ne hca.symm, (dval o _).2.2.2, map_add, map_neg, map_sub, hy, square,
        zero_add, map_zero]
      rw [eq_comm, ← sub_eq_zero]
      refine Eq.trans ?_ hz
      abel
    · simp [(dval o _).2.2.2, hbe.symm, hce.symm, hae.symm, hab.symm, hbc, hca.symm, hright]
  · rw [fval, Pi.sub_apply, Pi.single_eq_of_ne hbc, sub_zero]
  · rw [fval, Pi.sub_apply, hib o v c hbc.symm, Pi.single_eq_same, zero_sub]
  · rw [fval, Pi.sub_apply, hib o v l hlb, Pi.single_eq_of_ne hlc, sub_zero]
  · rw [gval, Pi.single_eq_of_ne hbc.symm, map_zero, map_zero, Pi.single_zero, map_zero, sub_zero]
  · rw [gval, rc, Pi.single_eq_same, zero_sub]
  · rw [gval, hrb, Pi.single_eq_of_ne (Ne.symm hlb), Pi.single_eq_of_ne (Ne.symm hlc)]
    simp

end StateFamily

section Bigon

variable {p : ℕ} {E : DrawnDiagram} (hE : ∀ x, E.colour x = 1)
  (eE : Fin p ⊕ Fin 2 ≃ Fin E.numCrossings) {N : ℕ}

/-- Local choices that differ at one crossing give states that differ only there. -/
theorem splitState_local (o : Fin p → Fin 2) {i : Fin 2} {l l' : Fin 2 → Fin 2}
    (hne : ∀ j, j ≠ i → l' j = l j) (h0 : l i = 0) (h1 : l' i = 1) :
    (∀ d, d ≠ eE (.inr i) → splitState hE eE (o, l') d = splitState hE eE (o, l) d) ∧
      (splitState hE eE (o, l') (eE (.inr i)) : ℕ) =
        splitState hE eE (o, l) (eE (.inr i)) + 1 := by
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := eE.surjective d
    refine Fin.ext ?_
    rw [val_splitState, val_splitState]
    rcases x with b | j
    · rfl
    · exact congrArg Fin.val (hne j fun q => hd (q ▸ rfl))
  · rw [val_splitState, val_splitState]
    simp [h0, h1]

/-- The local differential between choices that differ at one crossing is a membrane. -/
theorem component_local (o : Fin p → Fin 2) {i : Fin 2} {l l' : Fin 2 → Fin 2}
    (hne : ∀ j, j ≠ i → l' j = l j) (h0 : l i = 0) (h1 : l' i = 1) :
    (¬ E.IsPositive (eE (.inr i)) → ∀ x, (localFamily hE eE N ℤ).component o l l' x =
      outerSign i l • riseMap N (splitState_local hE eE o hne h0 h1).1
        (splitState_local hE eE o hne h0 h1).2 x) ∧
    (E.IsPositive (eE (.inr i)) → ∀ x, (localFamily hE eE N ℤ).component o l' l x =
      outerSign i l' • fallMap N (splitState_local hE eE o hne h0 h1).1
        (splitState_local hE eE o hne h0 h1).2 x) := by
  classical
  obtain ⟨off, up⟩ := splitState_local hE eE o hne h0 h1
  constructor <;> intro hi x
  · have hst : E.IsStepAt (eE (.inr i)) (splitState hE eE (o, l)) (splitState hE eE (o, l')) :=
      ⟨off, by rw [if_neg hi]; exact up⟩
    refine (localFamily_diff_apply hE eE N ℤ hst x).trans ?_
    rw [stepFoam, dif_neg hi]
    rfl
  · have hst : E.IsStepAt (eE (.inr i)) (splitState hE eE (o, l')) (splitState hE eE (o, l)) :=
      ⟨fun d hd => (off d hd).symm, by rw [if_pos hi]; exact up⟩
    refine (localFamily_diff_apply hE eE N ℤ hst x).trans ?_
    rw [stepFoam, dif_pos hi]
    rfl

variable {A B : Fin E.numCrossings} (h : E.IsParallelBigon A B)
  (hA : eE (.inr 0) = A) (hB : eE (.inr 1) = B) {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (eD : Fin p ⊕ Fin 0 ≃ Fin D.numCrossings) {ip iq : Fin 2} (hpq : ip ≠ iq)
  (hp : E.IsPositive (eE (.inr ip))) (hq : ¬ E.IsPositive (eE (.inr iq)))
  (hsign : ∀ c, E.IsPositive (eE (.inl c)) ↔ D.IsPositive (eD (.inl c)))
  (φ : ∀ o, StateSpace N ℤ (D.resolution (splitState hD eD (o, Fin.elim0))) ≃ₗ[SymPoly N ℤ]
    StateSpace N ℤ (E.resolution (splitState hE eE (o, fun _ => 0))))
  (hpart : ∀ o j x,
    x ∈ StateSpace.part N ℤ _ (j - D.stateShift N (splitState hD eD (o, Fin.elim0))) ↔
      φ o x ∈ StateSpace.part N ℤ _ (j - E.stateShift N (splitState hE eE (o, fun _ => 0))))
  (hcomm : ∀ o o' c
    (u : D.IsStepAt (eD (.inl c)) (splitState hD eD (o, Fin.elim0))
      (splitState hD eD (o', Fin.elim0)))
    (u' : E.IsStepAt (eE (.inl c)) (splitState hE eE (o, fun _ => 0))
      (splitState hE eE (o', fun _ => 0))) x,
    StateSpace.foamMap N ℤ (E.stepFoam u') (φ o x) =
      φ o' (StateSpace.foamMap N ℤ (D.stepFoam u) x))
  (heD : ∀ x, (eD x : ℕ) = finSumFinEquiv x) (heE : ∀ x, (eE x : ℕ) = finSumFinEquiv x)

include h hA hB hpq hp hq hsign hpart hcomm heD heE

-- the families of local complexes are large terms to unify
set_option maxHeartbeats 4000000 in
/-- **The chain maps at a parallel bigon, with their components.**  Between the two crossings
smoothed they are the identification; into both thick there is the correction by the step to the
positive corner and the map up, out of it the map down and the step from the negative one. -/
theorem exists_isHomotopyInverse_bigon :
    ∃ (F : GradedChainMap N D E 0) (G : GradedChainMap N E D 0), F.IsHomotopyInverse G ∧
      (∀ o o' l, ¬ (o' = o ∧ (l = (fun _ => 0) ∨ l = fun _ => 1)) →
        F.component (splitState hD eD (o, Fin.elim0)) (splitState hE eE (o', l)) = 0 ∧
        G.component (splitState hE eE (o', l)) (splitState hD eD (o, Fin.elim0)) = 0) ∧
      (∀ o, F.component (splitState hD eD (o, Fin.elim0)) (splitState hE eE (o, fun _ => 0)) =
        (φ o).toLinearMap) ∧
      (∀ o, G.component (splitState hE eE (o, fun _ => 0)) (splitState hD eD (o, Fin.elim0)) =
        (φ o).symm.toLinearMap) ∧
      (∀ o (hne : ∀ j, j ≠ iq → Function.update (fun _ : Fin 2 => (1 : Fin 2)) ip 0 j = 0)
        (h1 : Function.update (fun _ : Fin 2 => (1 : Fin 2)) ip 0 iq = 1) x,
        F.component (splitState hD eD (o, Fin.elim0)) (splitState hE eE (o, fun _ => 1)) x =
          -(outerSign ip (fun _ : Fin 2 => (1 : Fin 2)) *
              outerSign iq (fun _ : Fin 2 => (0 : Fin 2))) •
            h.cornerUp N hE eE hA hB ip o
              (riseMap N (splitState_local hE eE o hne rfl h1).1
                (splitState_local hE eE o hne rfl h1).2 (φ o x))) ∧
      ∀ o (hne : ∀ j, j ≠ ip → Function.update (fun _ : Fin 2 => (1 : Fin 2)) iq 0 j = 0)
        (h1 : Function.update (fun _ : Fin 2 => (1 : Fin 2)) iq 0 ip = 1) x,
        G.component (splitState hE eE (o, fun _ => 1)) (splitState hD eD (o, Fin.elim0)) x =
          -(outerSign iq (Function.update (fun _ : Fin 2 => (1 : Fin 2)) iq 0) *
              outerSign ip (Function.update (fun _ : Fin 2 => (1 : Fin 2)) iq 0)) •
            (φ o).symm (fallMap N (splitState_local hE eE o hne rfl h1).1
              (splitState_local hE eE o hne rfl h1).2 (h.cornerDown N hE eE hA hB iq o x)) := by
  classical
  set σ : ℤ := outerSign iq (Function.update (fun _ : Fin 2 => (1 : Fin 2)) iq 0) with hσdef
  set τ : ℤ := outerSign ip (fun _ : Fin 2 => (1 : Fin 2)) with hτdef
  have hσ : σ * σ = 1 := outerSign_mul_self _ _
  have hτ : τ * τ = 1 := outerSign_mul_self _ _
  have key : ∀ ip iq : Fin 2, ip ≠ iq → ∀ l : Fin 2 → Fin 2,
      l = Function.update (fun _ => 1) iq 0 ∨ l = (fun _ => 0) ∨ l = (fun _ => 1) ∨
        l = Function.update (fun _ => 1) ip 0 := by decide
  have hdeg := IsParallelBigon.localFamily_deg (N := N) hE eE hpq hp hq
  have degD : (localFamily hD eD N ℤ).deg Fin.elim0 = 0 := by
    simp [localFamily, GlFoam.StateFamily.ofMatrix]
  have degb : (localFamily hE eE N ℤ).deg (fun _ => 0) = 0 := by rw [hdeg]; simp
  have sc : ∀ {z : ℤ} {w : ∀ o, (∀ l, StateSpace N ℤ (E.resolution (splitState hE eE (o, l))))
      →ₗ[SymPoly N ℤ] ∀ l, StateSpace N ℤ (E.resolution (splitState hE eE (o, l)))},
      IsNaturalMap (localFamily hE eE N ℤ) (localFamily hE eE N ℤ) (-1) w →
        IsNaturalMap (localFamily hE eE N ℤ) (localFamily hE eE N ℤ) (-1) fun o => z • w o :=
    fun {z w} hw => ⟨fun o => (hw.1 o).zsmul z, fun o o' v => by simp [hw.2 o o']⟩
  obtain ⟨nd, nu⟩ := h.isNaturalMap_corner (N := N) hE eE hA hB hpq hp hq
  have hF' : ∀ o v, (localFamily hD eD N ℤ).diff o v = 0 := fun o v =>
    funext fun l => by
      rw [diff_apply]
      exact Finset.sum_eq_zero fun l' _ => GlFoam.StateFamily.component_eq_zero
        (isNaturalComplex_localFamily hD eD (D.isComplex N ℤ))
        (by rw [Subsingleton.elim l' l]; omega) _
  have hi := isNaturalMap_localFamily hD eD hE eE hsign Fin.elim0 (fun _ => (0 : Fin 2))
    (n := 0) (fun o => (φ o).toLinearMap) (by rw [degD, degb]; rfl)
    (fun o j x => (hpart o j x).1) hcomm
  have hr := isNaturalMap_localFamily hE eE hD eD (fun c => (hsign c).symm)
    (fun _ => (0 : Fin 2)) Fin.elim0 (n := 0) (fun o => (φ o).symm.toLinearMap)
    (by rw [degD, degb]; rfl)
    (fun o j x hx => (hpart o j _).2 (by rwa [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]))
    fun o o' c u u' x => by
      simp only [LinearEquiv.coe_coe]
      rw [LinearEquiv.eq_symm_apply, ← hcomm o o' c u' u, LinearEquiv.apply_symm_apply]
  obtain ⟨f, g, u, hf, hg, hu', cf, cg, hgf, hfg, fval, gval⟩ :=
    FoamCat.StateFamily.exists_squareMaps
      (isNaturalComplex_localFamily hE eE (E.isComplex N ℤ)) hF' (key ip iq hpq)
      (fun hh => by simpa using congrFun hh iq) (fun hh => by simpa using congrFun hh iq)
      (by rw [hdeg, hdeg, Function.update_self, Function.update_of_ne hpq]; norm_num)
      (by rw [hdeg, hdeg]; norm_num)
      (by rw [hdeg, hdeg, Function.update_self, Function.update_of_ne hpq.symm]; norm_num)
      (fun o => σ • h.cornerDown N hE eE hA hB iq o) (fun o => τ • h.cornerUp N hE eE hA hB ip o)
      (by
        convert sc (z := σ) nd using 1
        exact funext fun o => LinearMap.ext fun v => by
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul])
      (by
        convert sc (z := τ) nu using 1
        exact funext fun o => LinearMap.ext fun v => by
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul])
      (fun o x => by
        rw [(IsParallelBigon.component_corner hE eE o).1 hq x, LinearMap.smul_apply, map_zsmul,
          IsParallelBigon.cornerDown_riseMap, smul_smul, hσ, one_smul])
      (fun o x => by
        rw [(IsParallelBigon.component_corner hE eE o).2 hp, LinearMap.smul_apply, map_zsmul,
          IsParallelBigon.fallMap_cornerUp, smul_smul, hτ, one_smul])
      (fun o x => by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul,
          IsParallelBigon.cornerDown_cornerUp, smul_zero, smul_zero])
      (fun o x h₁ h₂ => by
        rw [(IsParallelBigon.component_corner hE eE o).2 hp, ← hτdef] at h₂
        have k₁ := congrArg (σ • ·) h₁
        have k₂ := congrArg (τ • ·) h₂
        simp only [LinearMap.smul_apply, smul_smul, hσ, hτ, one_smul, smul_zero] at k₁ k₂
        exact h.eq_zero_of_corner hE eE hA hB ip iq o k₂ k₁)
      hi hr
      (fun o v l hl => Pi.single_eq_of_ne hl _)
      (fun o v => by
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same])
      (fun o v => by
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
          Pi.single_eq_same, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        exact funext fun l => by rw [Subsingleton.elim l Fin.elim0, Pi.single_eq_same])
      (fun o v => by
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
          Pi.single_eq_same, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])
  obtain ⟨F, G, hFG, hFc, hGc⟩ := exists_isHomotopyInverse_component hD eD hE eE hsign hf cf hg cg
    (u := fun _ => 0) GlFoam.StateFamily.IsNaturalMap.zero (fun o v => by simp [hgf]) hu' hfg
  refine ⟨F, G, hFG, ?_⟩
  have sD := fun x => splitSign_eq_one hD eD heD x
  have sE := fun x => splitSign_eq_one hE eE heE x
  have Fv : ∀ o l x,
      F.component (splitState hD eD (o, Fin.elim0)) (splitState hE eE (o, l)) x =
        f o (Pi.single Fin.elim0 x) l := fun o l x => by
    rw [hFc, chainComponent_apply, sD, sE, mul_one, one_smul]
  have Gv : ∀ o l x,
      G.component (splitState hE eE (o, l)) (splitState hD eD (o, Fin.elim0)) x =
        g o (Pi.single l x) Fin.elim0 := fun o l x => by
    rw [hGc, chainComponent_apply, sD, sE, mul_one, one_smul]
  refine ⟨fun o o' l hl => ?_, fun o => ?_, fun o => ?_, fun o hne h1 x => ?_,
    fun o hne h1 x => ?_⟩
  · by_cases ho : o' = o
    · subst ho
      simp only [true_and, not_or] at hl
      exact ⟨LinearMap.ext fun x => (Fv o' l x).trans ((fval o' _).2.2 l hl.1 hl.2),
        LinearMap.ext fun x => (Gv o' l x).trans (congrFun ((gval o').2.2 l hl.1 hl.2 x) _)⟩
    · exact ⟨by rw [hFc, chainComponent_eq_zero hD eD hE eE ho],
        by rw [hGc, chainComponent_eq_zero hE eE hD eD (Ne.symm ho)]⟩
  · refine LinearMap.ext fun x => ((Fv o _ x).trans (fval o _).1).trans ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
      Pi.single_eq_same, LinearEquiv.coe_coe]
  · refine LinearMap.ext fun x => ((Gv o _ x).trans (congrFun ((gval o).1 x) _)).trans ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
      Pi.single_eq_same, LinearEquiv.coe_coe]
  · refine ((Fv o _ x).trans (fval o _).2.1).trans ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
      Pi.single_eq_same, LinearEquiv.coe_coe, LinearMap.smul_apply]
    rw [(component_local hE eE o hne rfl h1).1 hq, map_zsmul, smul_smul, neg_smul]
  · refine ((Gv o _ x).trans (congrFun ((gval o).2.1 x) _)).trans ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
      Pi.single_eq_same, LinearEquiv.coe_coe, LinearMap.smul_apply, Pi.neg_apply]
    rw [map_zsmul, (component_local hE eE o hne rfl h1).2 hp, smul_smul, map_zsmul, neg_smul]

end Bigon

end FoamCat
