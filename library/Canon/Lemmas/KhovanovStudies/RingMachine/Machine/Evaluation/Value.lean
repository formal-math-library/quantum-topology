/-
The lasagna machine over a commutative ring: value (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Value
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Independence

/-!
# Over a commutative ring: value

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Value`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `BallProduct.pathMap_one`: a path that misses the family carries the class of the empty link to
  itself.
* `CappedSystem.slab_one`: a path below the surface carries the class of the empty link to itself.
* `CappedSystem.fold_congr_classes`: a composite depends only on the classes at the points of its
  list.
* `CappedSystem.fold_update_add`: a composite is additive in each class.
-/

open Set Filter
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- A path that misses the family carries the class of the empty link to itself. -/
theorem BallProduct.pathMap_one {k : Type} [CommRing k] {A : SpaceTheory k} (B : BallProduct A)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {γ : ℝ → Q}
    (hγ : W.IsTransversal γ) (he : ∀ t x, (γ t, x) ∉ W.carrier) {L M : SpaceLink} (hL : L.1 = 0)
    (hM : M.1 = 0) (h₀ : W.IsLevelLink (γ 0) L) (h₁ : W.IsLevelLink (γ 1) M) :
    A.pathMap hγ h₀ h₁ 0 (B.one L hL) = B.one M hM := by
  obtain rfl := SpaceLink.eq_of_empty hL hM
  have hC : W.IsPathCobordism γ (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2) := by
    have hempty : ∀ z : R3 × ℝ, z.1 ∉ L.2.carrier := fun z hz => by
      obtain ⟨i, -⟩ := mem_iUnion.1 hz
      exact (hL ▸ i : Fin 0).elim0
    exact ⟨Set.ext fun z => ⟨fun hz => absurd hz (hempty z), fun hz => absurd hz (he _ _)⟩,
      fun V φ hφ r hr => absurd (hφ.mapsTo hr) (hempty _)⟩
  rw [A.pathMap_eq _ h₀ h₁ hC, A.map_cylinder']
  rfl

namespace CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [hdec : DecidableEq ι]
  (X : CappedSystem P ι) {p : P} {τ : ℝ}

variable [FiniteDimensional ℝ P] {k : Type} [CommRing k] {A : SpaceTheory k} (B : BallProduct A)
  {d : ι → ℤ}

omit [FiniteDimensional ℝ P] in
/-- A path below the surface carries the class of the empty link to itself. -/
theorem slab_one [Fintype ι] {J : Finset ι} {t t' : ℝ} (h : t' ≤ t)
    (he : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (X.family J).carrier) (hJ' : X.IsLevel J (p, t'))
    (hJ : X.IsLevel J (p, t)) :
    CappedSystem.slab X A h hJ' hJ 0 (B.one _ (X.link_fst_eq_zero hJ' (he t' h))) =
      B.one _ (X.link_fst_eq_zero hJ (he t le_rfl)) := by
  refine B.pathMap_one _ (fun u x => ?_) _ _ _ _
  rw [slabPath_eq]
  refine he _ ?_ x
  simp only [slabHeight]
  nlinarith [(restProfile_mem_Icc u).2]

variable {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)

/-- A composite depends only on the classes at the points of its list. -/
theorem fold_congr_classes : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J t l τ) {v v' : ∀ i, A.space (X.sectLink (ha i)) (d i)}
    (_ : ∀ i ∈ l, v i = v' i) {n m : ℤ} (e : n + (l.map d).sum = m),
    CappedSystem.fold X B ha v J t l τ hs e = CappedSystem.fold X B ha v' J t l τ hs e
  | _, _, [], _, _, _, _, _, _, _, _ => rfl
  | _, _, i :: l, _, hs, v, v', h, n, m, e => by
    simp only [fold]
    rw [fold_congr_classes hs.2.2.2.2.2 (fun j hj => h j (List.mem_cons_of_mem i hj)),
      h i List.mem_cons_self]

/-- A composite is additive in each class. -/
theorem fold_update_add : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J t l τ) (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) {j : ι}
    (x y : A.space (X.sectLink (ha j)) (d j)) (_ : j ∈ l) {n m : ℤ} (e : n + (l.map d).sum = m),
    CappedSystem.fold X B ha (Function.update v j (x + y)) J t l τ hs e =
      CappedSystem.fold X B ha (Function.update v j x) J t l τ hs e +
        CappedSystem.fold X B ha (Function.update v j y) J t l τ hs e
  | _, _, [], _, _, _, _, _, _, h, _, _, _ => absurd h List.not_mem_nil
  | _, _, i :: l, _, hs, v, j, x, y, h, n, m, e => by
    simp only [fold]
    by_cases hij : j = i
    · subst hij
      have hc : ∀ z, ∀ q ∈ l, Function.update v j z q = v q := fun z q hq =>
        Function.update_of_ne (fun h' : q = j => (List.nodup_cons.1 hs.nodup).1 (h' ▸ hq)) z v
      rw [CappedSystem.fold_congr_classes X B ha hs.2.2.2.2.2 (hc (x + y)),
        CappedSystem.fold_congr_classes X B ha hs.2.2.2.2.2 (hc x), CappedSystem.fold_congr_classes
            X B ha hs.2.2.2.2.2 (hc y)]
      simp [LinearMap.comp_add, LinearMap.add_comp]
    · rw [fold_update_add hs.2.2.2.2.2 v x y ((List.mem_cons.1 h).resolve_left hij)]
      simp [Function.update_of_ne (Ne.symm hij), LinearMap.add_comp]

/-- A composite is homogeneous in each class. -/
theorem fold_update_smul : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J t l τ) (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) {j : ι}
    (c : k) (x : A.space (X.sectLink (ha j)) (d j)) (_ : j ∈ l) {n m : ℤ}
    (e : n + (l.map d).sum = m),
    CappedSystem.fold X B ha (Function.update v j (c • x)) J t l τ hs e =
      c • CappedSystem.fold X B ha (Function.update v j x) J t l τ hs e
  | _, _, [], _, _, _, _, _, _, h, _, _, _ => absurd h List.not_mem_nil
  | _, _, i :: l, _, hs, v, j, c, x, h, n, m, e => by
    simp only [fold]
    by_cases hij : j = i
    · subst hij
      have hc : ∀ z, ∀ q ∈ l, Function.update v j z q = v q := fun z q hq =>
        Function.update_of_ne (fun h' : q = j => (List.nodup_cons.1 hs.nodup).1 (h' ▸ hq)) z v
      rw [CappedSystem.fold_congr_classes X B ha hs.2.2.2.2.2 (hc (c • x)),
        CappedSystem.fold_congr_classes X B ha hs.2.2.2.2.2 (hc x)]
      simp [LinearMap.comp_smul, LinearMap.smul_comp]
    · rw [fold_update_smul hs.2.2.2.2.2 v c x ((List.mem_cons.1 h).resolve_left hij)]
      simp [Function.update_of_ne (Ne.symm hij), LinearMap.smul_comp]

variable [Fintype ι] {r : ι → ℕ} {m : ℤ}

/-- The signed composite of a run on the class of the empty link, for classes given at the heights
`a`. -/
def runValue {a' : ι → ℝ} (ha' : ∀ i, (p, a' i) ∈ (X.sect i).dom) {t : ℝ} {l : List ι}
    (h : X.IsRun p τ a' t l) (r : ι → ℕ) (e : ∑ i, d i = m) :
    MultilinearMap k (fun i => A.space (X.sectLink (ha i)) (d i))
      (A.space (X.link h.1.finish) m) where
  toFun v := (negOnePow k (koszulExp d r l)) •
    CappedSystem.fold X B ha' (fun i => CappedSystem.sectMove X A (ha i) (ha' i) (d i) (v i))
        Finset.univ t l τ
        h.1
      (sum_run d h.1.nodup h.1.toFinset_eq.2 e) (B.one _ h.link_fst_eq_zero)
  map_update_add' v i x y := by
    rename_i inst
    obtain rfl : inst = hdec := Subsingleton.elim _ _
    simp only [Function.apply_update (fun i => CappedSystem.sectMove X A (ha i) (ha' i) (d i)),
        map_add,
      CappedSystem.fold_update_add X B ha' h.1 _ _ _ ((h.1.mem_iff i).2 (Finset.mem_univ i)),
      LinearMap.add_apply, smul_add]
  map_update_smul' v i c x := by
    rename_i inst
    obtain rfl : inst = hdec := Subsingleton.elim _ _
    simp only [Function.apply_update (fun i => CappedSystem.sectMove X A (ha i) (ha' i) (d i)),
        map_smul,
      CappedSystem.fold_update_smul X B ha' h.1 _ _ _ ((h.1.mem_iff i).2 (Finset.mem_univ i)),
      LinearMap.smul_apply, smul_comm c]

/-- **All runs have one value.** -/
theorem runValue_eq {a₁ a₂ : ι → ℝ} (ha₁ : ∀ i, (p, a₁ i) ∈ (X.sect i).dom)
    (ha₂ : ∀ i, (p, a₂ i) ∈ (X.sect i).dom) {t₁ t₂ : ℝ} {l₁ l₂ : List ι}
    (h₁ : X.IsRun p τ a₁ t₁ l₁) (h₂ : X.IsRun p τ a₂ t₂ l₂) (hr : Function.Injective r)
    (e : ∑ i, d i = m) : CappedSystem.runValue X B ha ha₁ h₁ r e = CappedSystem.runValue X B ha ha₂
        h₂ r e := by
  ext v
  set v₁ := fun i => CappedSystem.sectMove X A (ha i) (ha₁ i) (d i) (v i)
  set v₂ := fun i => CappedSystem.sectMove X A (ha i) (ha₂ i) (d i) (v i)
  have e₁ := sum_run d h₁.1.nodup h₁.1.toFinset_eq.2 e
  have e₂ := sum_run d h₂.1.nodup h₂.1.toFinset_eq.2 e
  set t := min t₁ t₂
  have h0 : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (X.family Finset.univ).carrier := fun s hs =>
    h₁.2 s (hs.trans (min_le_left _ _))
  have hlev : X.IsLevel Finset.univ (p, t) := by
    rcases min_choice t₁ t₂ with h | h <;> rw [show t = _ from h]
    exacts [h₁.1.start, h₂.1.start]
  have f₁ := h₁.1.of_le (min_le_left t₁ t₂) hlev
  have f₂ := h₂.1.of_le (min_le_right t₁ t₂) hlev
  have key := LinearMap.congr_fun (CappedSystem.fold_independent X B ha₁ v₁ ha₂ v₂ hr Finset.univ
      f₁ f₂
    (fun i _ => (CappedSystem.sectMove_apply X A (ha i) (ha₁ i) (ha₂ i) (d i) (v i)).symm) e₁ e₂)
    (B.one _ (X.link_fst_eq_zero hlev (h0 t le_rfl)))
  rw [CappedSystem.fold_slab X B ha₁ v₁ (min_le_left t₁ t₂) hlev h₁.1 f₁ e₁,
    CappedSystem.fold_slab X B ha₂ v₂ (min_le_right t₁ t₂) hlev h₂.1 f₂ e₂] at key
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, CappedSystem.slab_one X B _ h₁.2,
    CappedSystem.slab_one X B _ h₂.2] at key
  exact key

/-- The value of the system below a height, for classes at heights of the caps. -/
def value (hτ : X.IsLevel ∅ (p, τ)) (r : ι → ℕ) (e : ∑ i, d i = m) :
    MultilinearMap k (fun i => A.space (X.sectLink (ha i)) (d i)) (A.space (X.link hτ) m) :=
  let h := (X.exists_run hτ).choose_spec.choose_spec.choose_spec
  CappedSystem.runValue X B ha h.1 h.2 r e

/-- **Every run computes the value.** -/
theorem value_eq (hτ : X.IsLevel ∅ (p, τ)) (hr : Function.Injective r) (e : ∑ i, d i = m)
    {a' : ι → ℝ} (ha' : ∀ i, (p, a' i) ∈ (X.sect i).dom) {t : ℝ} {l : List ι}
    (h : X.IsRun p τ a' t l) : CappedSystem.value X B ha hτ r e = CappedSystem.runValue X B ha ha'
        h r e :=
  let h₀ := (X.exists_run hτ).choose_spec.choose_spec.choose_spec
  CappedSystem.runValue_eq X B ha h₀.1 ha' h₀.2 h hr e

/-- The value does not change when the classes move along their caps. -/
theorem value_sectMove (hτ : X.IsLevel ∅ (p, τ)) (hr : Function.Injective r) (e : ∑ i, d i = m)
    {a' : ι → ℝ} (ha' : ∀ i, (p, a' i) ∈ (X.sect i).dom)
    (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) :
    CappedSystem.value X B ha' hτ r e (fun i => CappedSystem.sectMove X A (ha i) (ha' i) (d i)
        (v i)) =
      CappedSystem.value X B ha hτ r e v := by
  obtain ⟨a'', t, l, ha'', h⟩ := X.exists_run hτ
  rw [CappedSystem.value_eq X B ha' hτ hr e ha'' h, CappedSystem.value_eq X B ha hτ hr e ha'' h]
  simp only [runValue, MultilinearMap.coe_mk, (CappedSystem.sectMove_apply X)]

end CappedSystem

end KhovanovStudies.RingMachine

end
