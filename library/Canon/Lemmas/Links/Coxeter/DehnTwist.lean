import Canon.GroupTheory.Coxeter.Basic
import Canon.Published.Coxeter.DehnTwist

/-!
# The braid relations for the twists of Crisp and Paris

The twist automorphisms of the free groupoid on the graph of a Coxeter matrix `M` over a totally
ordered set satisfy the braid relations of `M` if the entries of `M` off the diagonal are `2` or
`3`. Both sides of each relation are compared on the generators `α_u` and `β_{r,u}`.

## Main statements

* `Published.Coxeter.CrispParis.braidRelationsHold_twist`: the twists satisfy the braid relations.
-/

open CategoryTheory Quiver

universe u

namespace Published.Coxeter.CrispParis

variable {S : Type u} [LinearOrder S] {M : CoxeterMatrix S}

/-- Two endofunctors of the free groupoid that fix the vertices are equal if they agree on the
generators. -/
theorem functor_ext {F G : Quiver.FreeGroupoid (Graph M) ⥤ Quiver.FreeGroupoid (Graph M)}
    {e e' : ∀ {r s : S}, (vertex M r ⟶ vertex M s) → (vertex M r ⟶ vertex M s)}
    (hF : FreeGroupoid.of (Graph M) ⋙q F.toPrefunctor =
      ⟨vertex M, fun f => e ((FreeGroupoid.of (Graph M)).map f)⟩)
    (hG : FreeGroupoid.of (Graph M) ⋙q G.toPrefunctor =
      ⟨vertex M, fun f => e' ((FreeGroupoid.of (Graph M)).map f)⟩)
    (hα : ∀ s : S, e (alpha M s) = e' (alpha M s))
    (hβ : ∀ {r s : S} (h : IsJoined M r s), e (beta h) = e' (beta h)) : F = G := by
  refine (FreeGroupoid.lift_unique _ F hF).trans (FreeGroupoid.lift_unique _ G (hG.trans ?_)).symm
  refine Prefunctor.ext (fun _ => rfl) fun r s f => ?_
  match r, s, f with
  | _, _, .loop s => exact (hα s).symm
  | _, _, .arrow r s h => exact (hβ h).symm

theorem isJoined {s t : S} (h : M s t = 3) (hst : s < t) : IsJoined M s t := ⟨h, hst⟩

theorem before_one {s t : S} (h : M s t = 3) (hst : s < t) :
    before M t 1 s = beta (isJoined h hst) ≫ alpha M t ≫ inv (beta (isJoined h hst)) := by
  simp [before, isJoined h hst]

theorem after_neg_one {s t : S} (h : M t s = 3) (hts : t < s) :
    after M t (-1) s = inv (beta (isJoined h hts)) ≫ inv (alpha M t) ≫ beta (isJoined h hts) := by
  have : (End.of (alpha M t) ^ (-1 : ℤ)).asHom = inv (alpha M t) :=
    (zpow_neg_one (End.of (alpha M t))).trans (Groupoid.inv_eq_inv (alpha M t))
  simp only [after, isJoined h hts, dite_true, this]

theorem before_of_not {s t : S} (h : ¬ (M s t = 3 ∧ s < t)) (m : ℤ) : before M t m s = 𝟙 _ :=
  dif_neg h

theorem after_of_not {s t : S} (h : ¬ (M t s = 3 ∧ t < s)) (m : ℤ) : after M t m s = 𝟙 _ :=
  dif_neg h

attribute [local simp] act_comp act_inv act_id act_alpha act_beta twistAlpha twistBeta before_one
  after_neg_one after_of_not before_of_not le_of_lt

theorem braid_alpha {s t : S} (h : M s t = 3) (hst : s < t) (u : S) :
    act M s 1 (act M t 1 (act M s 1 (alpha M u))) =
      act M t 1 (act M s 1 (act M t 1 (alpha M u))) := by
  have hts := hst.not_gt
  rcases lt_trichotomy u s with hu | rfl | hu
  · have hut : u < t := hu.trans hst
    by_cases a : M u s = 3 <;> by_cases b : M u t = 3 <;> simp [*]
  · simp [*]
  · have hus := hu.not_gt
    rcases lt_trichotomy u t with hut | rfl | hut
    · have htu := hut.not_gt
      by_cases a : M s u = 3 <;> by_cases b : M u t = 3 <;> simp [*]
    · simp [*]
    · by_cases a : M s u = 3 <;> by_cases b : M t u = 3 <;> simp [*]

theorem braid_beta {s t : S} (h : M s t = 3) (hst : s < t) {r u : S} (k : IsJoined M r u) :
    act M s 1 (act M t 1 (act M s 1 (beta k))) = act M t 1 (act M s 1 (act M t 1 (beta k))) := by
  have hts := hst.not_gt
  by_cases hrs : r < s
  · have hrt : r < t := hrs.trans hst
    by_cases hut : t < u
    · have hus : s < u := hst.trans hut
      by_cases a : M r s = 3 <;> by_cases b : M r t = 3 <;> by_cases c : M s u = 3 <;>
        by_cases d : M t u = 3 <;> simp [*]
    · by_cases hus : s < u
      · by_cases a : M r s = 3 <;> by_cases c : M s u = 3 <;> simp [*]
      · simp [*]
  · by_cases hut : t < u
    · by_cases hrt : r < t
      · by_cases b : M r t = 3 <;> by_cases d : M t u = 3 <;> simp [*]
      · simp [*]
    · simp [*]

theorem comm_alpha {s t : S} (h : ¬ M s t = 3) (hst : s < t) (u : S) :
    act M s 1 (act M t 1 (alpha M u)) = act M t 1 (act M s 1 (alpha M u)) := by
  have hts := hst.not_gt
  rcases lt_trichotomy u s with hu | rfl | hu
  · have hut : u < t := hu.trans hst
    by_cases a : M u s = 3 <;> by_cases b : M u t = 3 <;> simp [*]
  · simp [*]
  · have hus := hu.not_gt
    rcases lt_trichotomy u t with hut | rfl | hut
    · have htu := hut.not_gt
      by_cases a : M s u = 3 <;> by_cases b : M u t = 3 <;> simp [*]
    · simp [*]
    · by_cases a : M s u = 3 <;> by_cases b : M t u = 3 <;> simp [*]

theorem comm_beta {s t : S} (h : ¬ M s t = 3) (hst : s < t) {r u : S} (k : IsJoined M r u) :
    act M s 1 (act M t 1 (beta k)) = act M t 1 (act M s 1 (beta k)) := by
  have hts := hst.not_gt
  by_cases hrs : r < s
  · have hrt : r < t := hrs.trans hst
    by_cases hut : t < u
    · have hus : s < u := hst.trans hut
      by_cases a : M r s = 3 <;> by_cases b : M r t = 3 <;> by_cases c : M s u = 3 <;>
        by_cases d : M t u = 3 <;> simp [*]
    · by_cases hus : s < u
      · by_cases a : M r s = 3 <;> by_cases c : M s u = 3 <;> simp [*]
      · simp [*]
  · by_cases hut : t < u
    · by_cases hrt : r < t
      · by_cases b : M r t = 3 <;> by_cases d : M t u = 3 <;> simp [*]
      · simp [*]
    · simp [*]

/-- If the entry at `s < t` is `3`, then the twists at `s` and `t` satisfy the braid relation. -/
theorem twist_braid {s t : S} (h : M s t = 3) (hst : s < t) :
    twist M s 1 * twist M t 1 * twist M s 1 = twist M t 1 * twist M s 1 * twist M t 1 :=
  Iso.ext <| functor_ext (e := fun f => act M s 1 (act M t 1 (act M s 1 f)))
    (e' := fun f => act M t 1 (act M s 1 (act M t 1 f))) rfl rfl (braid_alpha h hst) (braid_beta h hst)

/-- If the entry at `s < t` is not `3`, then the twists at `s` and `t` commute. -/
theorem twist_comm {s t : S} (h : ¬ M s t = 3) (hst : s < t) :
    twist M s 1 * twist M t 1 = twist M t 1 * twist M s 1 :=
  Iso.ext <| functor_ext (e := fun f => act M s 1 (act M t 1 f))
    (e' := fun f => act M t 1 (act M s 1 f)) rfl rfl (comm_alpha h hst) (comm_beta h hst)

/-- If the entries of the Coxeter matrix off the diagonal are `2` or `3`, then the twists satisfy
the braid relations. -/
theorem braidRelationsHold_twist (hM : ∀ s t, s ≠ t → M s t = 2 ∨ M s t = 3) :
    M.BraidRelationsHold fun s => twist M s 1 := by
  intro s t
  rcases eq_or_ne s t with rfl | hne
  · rfl
  rcases hM s t hne with h | h
  · have h' : M t s = 2 := (M.symmetric s t).symm.trans h
    have hc : twist M s 1 * twist M t 1 = twist M t 1 * twist M s 1 := by
      rcases hne.lt_or_gt with hst | hst
      · exact twist_comm (by simp [h]) hst
      · exact (twist_comm (by simp [h']) hst).symm
    simp [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord, h, h', hc]
  · have h' : M t s = 3 := (M.symmetric s t).symm.trans h
    have hb : twist M s 1 * twist M t 1 * twist M s 1 =
        twist M t 1 * twist M s 1 * twist M t 1 := by
      rcases hne.lt_or_gt with hst | hst
      · exact twist_braid h hst
      · exact (twist_braid h' hst).symm
    simp [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord, h, h', ← mul_assoc, hb]

end Published.Coxeter.CrispParis
