/-
The algebra of the parallel second move: a square of local states contracts to one corner.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Cancellation

/-!
# The algebra of the parallel second move

Near two crossings of opposite signs the complex over one choice at the others is a square
`a → b ⊕ c → e`.  When the step `a → c` has a natural retraction `h` and the step `c → e` a natural
section `s`, with `h s = 0`, and `h` together with the step `c → e` tells the vectors at `c` apart,
the square contracts to its corner `b`, with nothing but the steps at the other crossings left.

* `GlFoam.StateFamily.only`: the family of one local state.
* `GlFoam.StateFamily.component`: the components of the local differentials.
* `GlFoam.StateFamily.equivalent_only`: the contraction.
-/

namespace GlFoam

namespace StateFamily

variable {k R : Type} [CommRing k] [CommRing R] {O Λ : Type} {M : O → Λ → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [DecidableEq Λ]

/-- The family of the single local state `b`, with no local differential. -/
def only (F : StateFamily k R M) (b : Λ) : StateFamily k R fun o (_ : Unit) => M o b where
  deg _ := F.deg b
  part o _ := F.part o b
  step o o' := LinearMap.pi fun _ =>
    (LinearMap.proj b).comp ((F.step o o').comp ((LinearMap.single R _ b).comp (LinearMap.proj ())))
  diff _ := 0

/-- The component of the differential over an outer state from one local state to another. -/
def component (F : StateFamily k R M) (o : O) (l l' : Λ) : M o l →ₗ[R] M o l' :=
  (LinearMap.proj l').comp ((F.diff o).comp (LinearMap.single R _ l))

variable {F : StateFamily k R M}

/-- A component that does not raise the degree by one vanishes. -/
theorem component_eq_zero (hF : F.IsNaturalComplex) {o : O} {l l' : Λ}
    (h : F.deg l' ≠ F.deg l + 1) (x : M o l) : F.component o l l' x = 0 :=
  (hF.1.1 o l l' x).1 h

/-- The differential is the sum of its components. -/
theorem diff_apply [Fintype Λ] (o : O) (v : ∀ l, M o l) (l' : Λ) :
    F.diff o v l' = ∑ l, F.component o l l' (v l) := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
  rfl

/-- **The contraction of a square.**  The four local states are `a`, `b`, `c`, `e`, in the degrees
`n - 1`, `n`, `n`, `n + 1`. -/
theorem equivalent_only [Fintype Λ] (hF : F.IsNaturalComplex) {a b c e : Λ}
    (hall : ∀ l, l = a ∨ l = b ∨ l = c ∨ l = e) (hca : c ≠ a) (hbc : b ≠ c)
    (ha : F.deg a = F.deg b - 1) (hc : F.deg c = F.deg b) (he : F.deg e = F.deg b + 1)
    (hstep : ∀ o o' (v : ∀ l, M o l), F.step o o' v b = F.step o o' (Pi.single b (v b)) b)
    (hstep' : ∀ o o' x l, l ≠ b → F.step o o' (Pi.single b x) l = 0)
    (h : ∀ o, M o c →ₗ[R] M o a) (s : ∀ o, M o e →ₗ[R] M o c)
    (hu : IsNaturalMap F F (-1) fun o =>
      ((LinearMap.single R _ a).comp (h o)).comp (LinearMap.proj c) +
        ((LinearMap.single R _ c).comp (s o)).comp (LinearMap.proj e))
    (hleft : ∀ o x, h o (F.component o a c x) = x)
    (hright : ∀ o x, F.component o c e (s o x) = x) (hs : ∀ o x, h o (s o x) = 0)
    (hinj : ∀ o x, h o x = 0 → F.component o c e x = 0 → x = 0) :
    Equivalent F (F.only b) ∧ (F.only b).IsNaturalComplex := by
  classical
  have hne : a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hh <;> subst hh <;> omega
  obtain ⟨hab, hae, hbe, hce⟩ := hne
  set u : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l := fun o =>
    ((LinearMap.single R _ a).comp (h o)).comp (LinearMap.proj c) +
      ((LinearMap.single R _ c).comp (s o)).comp (LinearMap.proj e) with hudef
  let i : ∀ o, (∀ _ : Unit, M o b) →ₗ[R] ∀ l, M o l := fun o =>
    (LinearMap.single R _ b).comp (LinearMap.proj ())
  let r : ∀ o, (∀ l, M o l) →ₗ[R] ∀ _ : Unit, M o b := fun o =>
    LinearMap.pi fun _ => LinearMap.proj b
  -- the values of the homotopy
  have uap : ∀ o v, u o v = Pi.single a (h o (v c)) + Pi.single c (s o (v e)) := fun o v => rfl
  have ua : ∀ o v, u o v a = h o (v c) := fun o v => by simp [uap, hca.symm]
  have ub : ∀ o v, u o v b = 0 := fun o v => by simp [uap, hab.symm, hbc]
  have uc : ∀ o v, u o v c = s o (v e) := fun o v => by simp [uap, hca]
  have ue : ∀ o v, u o v e = 0 := fun o v => by simp [uap, hae.symm, hce.symm]
  -- the values of the differential
  have dc : ∀ o v, F.diff o v c = F.component o a c (v a) := fun o v => by
    rw [diff_apply, Finset.sum_eq_single a (fun l _ hl => ?_) (by simp)]
    rcases hall l with rfl | rfl | rfl | rfl
    · exact absurd rfl hl
    all_goals exact component_eq_zero hF (by omega) _
  have de : ∀ o v, v b = 0 → F.diff o v e = F.component o c e (v c) := fun o v hv => by
    rw [diff_apply, Finset.sum_eq_single c (fun l _ hl => ?_) (by simp)]
    rcases hall l with rfl | rfl | rfl | rfl
    · exact component_eq_zero hF (by omega) _
    · rw [hv, map_zero]
    · exact absurd rfl hl
    · exact component_eq_zero hF (by omega) _
  have db : ∀ o v, v a = 0 → F.diff o v b = 0 := fun o v hv => by
    rw [diff_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases hall l with rfl | rfl | rfl | rfl
    · rw [hv, map_zero]
    all_goals exact component_eq_zero hF (by omega) _
  have ext_at : ∀ o (v w : ∀ l, M o l), v a = w a → v b = w b → v c = w c → v e = w e → v = w :=
    fun o v w p q t z => funext fun l => by
      rcases hall l with rfl | rfl | rfl | rfl <;> assumption
  have hi : IsNaturalMap (F.only b) F 0 i := by
    refine ⟨fun o x l v => ⟨fun hd => ?_, fun j hj => ?_⟩, fun o o' v => ?_⟩
    · have hl : l ≠ b := fun hh => hd (by subst hh; exact (add_zero _).symm)
      simp [i, hl]
    · by_cases hl : l = b
      · subst hl
        simpa [i, only] using hj
      · simp [i, hl]
    · funext l
      by_cases hl : l = b
      · subst hl
        simp [i, only]
      · simp [i, only, hl, hstep' o o' _ l hl]
  have hr : IsNaturalMap F (F.only b) 0 r := by
    refine ⟨fun o l x v => ⟨fun hd => ?_, fun j hj => ?_⟩, fun o o' v => ?_⟩
    · have hl : l ≠ b := fun hh => hd (by subst hh; exact (add_zero _).symm)
      simp [r, Ne.symm hl]
    · by_cases hl : l = b
      · subst hl
        simpa [r, only] using hj
      · simp [r, Ne.symm hl]
    · funext x
      simp [r, only, hstep o o' v]
  refine equivalent_of_contraction hF u i r hu hi hr (fun o v => ?_) (fun o v => ?_)
    (fun o v => ?_) (fun o v => ?_) (fun o v => ?_) (fun o p hp v => ?_) fun o v => ?_
  · refine ext_at o _ _ ?_ ?_ ?_ ?_
    · rw [ua, uc, hs]; rfl
    · rw [ub]; rfl
    · rw [uc, ue, map_zero]; rfl
    · rw [ue]; rfl
  · refine ext_at o _ _ ?_ ?_ ?_ ?_
    · rw [ua, ua, dc, ua, hleft]
    · rw [ub, ub]
    · rw [uc, uc, de o _ (ub o v), uc, hright]
    · rw [ue, ue]
  · simp [uap, i, hbc.symm, hbe.symm]
  · funext x
    exact ub o v
  · funext x
    simp [r, i]
  · -- a vector in the image of the projection is known from its corner `b`
    have hpap : ∀ w, p w = w - F.diff o (u o w) - u o (F.diff o w) := fun w => by rw [hp]; rfl
    have pa : ∀ w, p w a = 0 := fun w => by
      rw [hpap, Pi.sub_apply, Pi.sub_apply, ua, dc, hleft, diff_apply,
        Finset.sum_eq_zero fun l _ => ?_]
      · simp
      · rcases hall l with rfl | rfl | rfl | rfl <;> exact component_eq_zero hF (by omega) _
    have pe : ∀ w, p w e = 0 := fun w => by
      rw [hpap, Pi.sub_apply, Pi.sub_apply, ue, de o _ (ub o w), uc, hright]
      simp
    have ph : h o (p v c) = 0 := by
      have : p v c = v c - F.component o a c (h o (v c)) - s o (F.diff o v e) := by
        rw [hpap, Pi.sub_apply, Pi.sub_apply, dc, ua, uc]
      rw [this, map_sub, map_sub, hleft, hs]
      simp
    set q := p v with hq
    have dq : F.component o c e (q c) = -F.component o b e (q b) := by
      have h1 : F.diff o q = p (F.diff o v) := by
        simp [hq, hpap, map_sub, hF.2]
      have h2 : F.diff o q e = 0 := by rw [h1]; exact pe _
      rw [diff_apply, Finset.sum_eq_add c b hbc.symm (fun l _ hl => ?_) (by simp) (by simp)] at h2
      · exact eq_neg_of_add_eq_zero_left h2
      · rcases hall l with rfl | rfl | rfl | rfl
        · exact component_eq_zero hF (by omega) _
        · exact absurd rfl hl.2
        · exact absurd rfl hl.1
        · exact component_eq_zero hF (by omega) _
    have irb : i o (r o q) = Pi.single b (q b) := rfl
    refine ext_at o _ _ ?_ ?_ ?_ ?_
    · exact (pa _).trans (pa v).symm
    · rw [irb, hpap, Pi.sub_apply, Pi.sub_apply, ub,
        db o _ (by rw [ua]; simp [hbc.symm]), Pi.single_eq_same]
      simp
    · have hc' : p (i o (r o q)) c = -s o (F.component o b e (q b)) := by
        rw [irb, hpap, Pi.sub_apply, Pi.sub_apply, dc, ua, uc, diff_apply,
          Finset.sum_eq_single b (fun l _ hl => by simp [hl]) (by simp)]
        simp [hbc.symm]
      refine sub_eq_zero.1 (hinj o _ ?_ ?_) <;> rw [hc', map_sub, map_neg]
      · rw [hs, ph]
        simp
      · rw [hright, dq]
        simp
    · exact (pe _).trans (pe v).symm
  · funext x
    have hz : F.diff o (i o v) b = 0 := db o _ (by simp [i, hab])
    have hz' : F.diff o (u o (F.diff o (i o v))) b = 0 := db o _ (by
      rw [ua, dc]
      simp [i, hab])
    simp [r, only, hz, hz']

end StateFamily

end GlFoam
