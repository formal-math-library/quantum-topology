/-
The components between states of the maps of a family of local complexes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationMatrix

/-!
# Components of maps of families

A differential with components `T` between the states of a diagram is, up to signs `σ`, the total
complex of a family of local complexes over the outer states.  A map `w` of such families then has
components between the states: from `E (o, l)` to `E' (o', l')` they are zero unless `o' = o`, and
otherwise `σ σ'` times those of `w o`.  Unlike `GlFoam.StateFamily.Equivalent.exists_components`,
which only asserts that some components exist, the components here are named, so that chain maps
given by foams keep their formulas.

* `FoamCat.StateFamily.component`: these components.
* `FoamCat.StateFamily.component_apply`, `FoamCat.StateFamily.component_eq_zero`: their values.
* `FoamCat.StateFamily.component_comm`: they commute with `T` and `T'` if `w` is natural and
  commutes with the local differentials.
* `FoamCat.StateFamily.component_homotopy`: a homotopy of families gives one of components.
-/

open GlFoam GlFoam.StateFamily

namespace FoamCat.StateFamily

variable {k R : Type} [CommRing k] [CommRing R] {O Λ Λ' : Type} [Fintype O] [DecidableEq O]
  [Fintype Λ] [DecidableEq Λ] [Fintype Λ'] [DecidableEq Λ']
  {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ r, AddCommGroup (X r)]
  [∀ r, Module R (X r)] [∀ r, Module k (X r)] {E : O × Λ ≃ ι}
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] {X' : ι' → Type} [∀ r, AddCommGroup (X' r)]
  [∀ r, Module R (X' r)] [∀ r, Module k (X' r)] {E' : O × Λ' ≃ ι'}
  {σ : O × Λ → ℤ} (hσ : ∀ x, σ x * σ x = 1) {σ' : O × Λ' → ℤ} (hσ' : ∀ x, σ' x * σ' x = 1)

/-- The component from the state `r` to the state `r'` of a map of families. -/
def component (w : ∀ o, (∀ l, X (E (o, l))) →ₗ[R] ∀ l, X' (E' (o, l))) (r : ι) (r' : ι') :
    X r →ₗ[R] X' r' :=
  (LinearMap.proj r').comp
    (((signedEquiv (R := R) (X := X') E' σ' hσ').symm.toLinearMap.comp
      ((diagMap (M := fun o l => X (E (o, l))) (M' := fun o l => X' (E' (o, l))) w).comp
        (signedEquiv (R := R) (X := X) E σ hσ).toLinearMap)).comp (LinearMap.single R X r))

variable {w : ∀ o, (∀ l, X (E (o, l))) →ₗ[R] ∀ l, X' (E' (o, l))}

omit [Fintype O] [DecidableEq O] [Fintype Λ] [DecidableEq Λ] [Fintype Λ'] [Fintype ι] [Fintype ι']
  [DecidableEq ι'] [DecidableEq Λ'] [∀ r, Module k (X r)] [∀ r, Module k (X' r)] in
/-- All components at one state together are the image of that state under the conjugated map. -/
theorem component_eq (r : ι) (a : X r) :
    (fun r' => component hσ hσ' w r r' a) =
      (signedEquiv (R := R) (X := X') E' σ' hσ').symm
        (diagMap (M := fun o l => X (E (o, l))) (M' := fun o l => X' (E' (o, l))) w
          (signedEquiv (R := R) (X := X) E σ hσ (Pi.single r a))) :=
  rfl

omit [Fintype O] [Fintype Λ] [Fintype Λ'] [Fintype ι] [Fintype ι'] [DecidableEq ι'] [DecidableEq Λ']
  [∀ r, Module k (X r)] [∀ r, Module k (X' r)] in
/-- A component, read on outer and local states. -/
theorem component_eq_diagMap (x : O × Λ) (y : O × Λ') (a : X (E (x.1, x.2))) :
    component hσ hσ' w (E (x.1, x.2)) (E' (y.1, y.2)) a =
      σ' y • diagMap (M := fun o l => X (E (o, l))) (M' := fun o l => X' (E' (o, l))) w
        (Pi.single (M := fun x : O × Λ => X (E (x.1, x.2))) x (σ x • a)) y := by
  set b := diagMap (M := fun o l => X (E (o, l))) (M' := fun o l => X' (E' (o, l))) w
    (Pi.single (M := fun x : O × Λ => X (E (x.1, x.2))) x (σ x • a)) with hb
  have e : σ' y • (signedEquiv (R := R) (X := X') E' σ' hσ').symm b (E' (y.1, y.2)) = b y :=
    congrFun ((signedEquiv (R := R) (X := X') E' σ' hσ').apply_symm_apply b) y
  show (fun r' => component hσ hσ' w (E (x.1, x.2)) r' a) (E' (y.1, y.2)) = _
  rw [component_eq, signedEquiv_single, ← hb, ← e, smul_smul, hσ', one_smul]

omit [Fintype O] [Fintype Λ] [Fintype Λ'] [Fintype ι] [Fintype ι'] [DecidableEq ι'] [DecidableEq Λ']
  [∀ r, Module k (X r)] [∀ r, Module k (X' r)] in
/-- **The components over one outer state** are those of `w`, with the signs. -/
theorem component_apply (o : O) (l : Λ) (l' : Λ') (a : X (E (o, l))) :
    component hσ hσ' w (E (o, l)) (E' (o, l')) a =
      (σ (o, l) * σ' (o, l')) • w o (Pi.single (M := fun l => X (E (o, l))) l a) l' := by
  refine (component_eq_diagMap hσ hσ' (o, l) (o, l') a).trans ?_
  show σ' (o, l') • w o (fun m => Pi.single (M := fun x : O × Λ => X (E (x.1, x.2))) (o, l)
    (σ (o, l) • a) (o, m)) l' = _
  have e : (fun m => Pi.single (M := fun x : O × Λ => X (E (x.1, x.2))) (o, l)
      (σ (o, l) • a) (o, m)) =
      σ (o, l) • Pi.single (M := fun l => X (E (o, l))) l a := funext fun m => by
    by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  rw [e, map_zsmul, Pi.smul_apply, smul_smul, mul_comm]

omit [Fintype O] [Fintype Λ] [Fintype Λ'] [Fintype ι] [Fintype ι'] [DecidableEq ι'] [DecidableEq Λ']
  [∀ r, Module k (X r)] [∀ r, Module k (X' r)] in
/-- **Components between different outer states vanish.** -/
theorem component_eq_zero {o o' : O} (h : o' ≠ o) (l : Λ) (l' : Λ') :
    component hσ hσ' w (E (o, l)) (E' (o', l')) = 0 := by
  refine LinearMap.ext fun a => (component_eq_diagMap hσ hσ' (o, l) (o', l') a).trans ?_
  show σ' (o', l') • w o' (fun m => Pi.single (M := fun x : O × Λ => X (E (x.1, x.2))) (o, l)
    (σ (o, l) • a) (o', m)) l' = 0
  rw [show (fun m => Pi.single (M := fun x : O × Λ => X (E (x.1, x.2))) (o, l)
      (σ (o, l) • a) (o', m)) = 0 from funext fun m => by simp [h], map_zero]
  exact smul_zero _

variable {F : GlFoam.StateFamily k R fun o l => X (E (o, l))}
  {F' : GlFoam.StateFamily k R fun o l => X' (E' (o, l))}

omit [Fintype O] [Fintype Λ] [Fintype Λ'] [DecidableEq Λ'] [Fintype ι] [Fintype ι'] [DecidableEq ι'] in
/-- The components of a natural map of degree `n` raise the degree by `n`. -/
theorem component_support {n : ℤ} (hw : IsNaturalMap F F' n w) (degO : O → ℤ) {d : ι → ℤ}
    {d' : ι' → ℤ} (hd : ∀ x : O × Λ, d (E x) = degO x.1 + F.deg x.2)
    (hd' : ∀ x : O × Λ', d' (E' x) = degO x.1 + F'.deg x.2) (r : ι) (r' : ι')
    (hne : component hσ hσ' w r r' ≠ 0) : d' r' = d r + n := by
  obtain ⟨x, rfl⟩ := E.surjective r
  obtain ⟨y, rfl⟩ := E'.surjective r'
  by_contra hdeg
  refine hne (LinearMap.ext fun a => (component_eq_diagMap hσ hσ' x y a).trans ?_)
  rw [hd, hd'] at hdeg
  exact (congrArg (σ' y • ·) ((hw.isHomogeneousMap_diagMap degO x y _).1 hdeg)).trans
    (smul_zero _)

omit [Fintype O] [Fintype Λ] [Fintype Λ'] [DecidableEq Λ'] [Fintype ι] [Fintype ι'] [DecidableEq ι'] in
/-- The components of a natural map keep the parts. -/
theorem component_mem {n : ℤ} (hw : IsNaturalMap F F' n w) {P : ∀ r, ℤ → Submodule k (X r)}
    {P' : ∀ r, ℤ → Submodule k (X' r)} (hP : ∀ o l, F.part o l = P (E (o, l)))
    (hP' : ∀ o l, F'.part o l = P' (E' (o, l))) (r : ι) (r' : ι') (j : ℤ) (a : X r)
    (ha : a ∈ P r j) : component hσ hσ' w r r' a ∈ P' r' j := by
  obtain ⟨⟨o, l⟩, rfl⟩ := E.surjective r
  obtain ⟨⟨o', l'⟩, rfl⟩ := E'.surjective r'
  rw [← hP] at ha
  rw [← hP', component_eq_diagMap hσ hσ' (o, l) (o', l') a]
  exact zsmul_mem ((hw.isHomogeneousMap_diagMap (fun _ => 0) (o, l) (o', l') _).2 j
    (zsmul_mem ha _)) _

variable (s : O → ℤ) {T : ∀ r r', X r →ₗ[R] X r'} {T' : ∀ r r', X' r →ₗ[R] X' r'}

omit [Fintype Λ] [Fintype Λ'] [DecidableEq Λ'] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [DecidableEq O] in
/-- A natural map that commutes with the local differentials commutes with the total ones. -/
theorem diagMap_totalDiff {n : ℤ} (hw : IsNaturalMap F F' n w)
    (cw : ∀ o a, w o (F.diff o a) = F'.diff o (w o a)) (a : ∀ x : O × Λ, X (E (x.1, x.2))) :
    diagMap (M := fun o l => X (E (o, l))) (M' := fun o l => X' (E' (o, l))) w
        (F.totalDiff s a) =
      F'.totalDiff s
        (diagMap (M := fun o l => X (E (o, l))) (M' := fun o l => X' (E' (o, l))) w a) := by
  funext x
  have e : (fun l => F.totalDiff s a (x.1, l)) = s x.1 • F.diff x.1 (fun l => a (x.1, l)) +
      ∑ o, F.step o x.1 (fun l => a (o, l)) := funext fun l => by
    simp [totalDiff, Finset.sum_apply]
  show w x.1 (fun l => F.totalDiff s a (x.1, l)) x.2 = _
  rw [e, map_add, map_zsmul, map_sum, cw]
  simp only [hw.2, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  rfl

variable (hT : ∀ a z, F.totalDiff s (signedEquiv (R := R) (X := X) E σ hσ a) z =
    σ z • ∑ r, T r (E (z.1, z.2)) (a r))
  (hT' : ∀ a z, F'.totalDiff s (signedEquiv (R := R) (X := X') E' σ' hσ' a) z =
    σ' z • ∑ r, T' r (E' (z.1, z.2)) (a r))

omit [DecidableEq O] [DecidableEq Λ] [Fintype Λ] [DecidableEq ι] in
include hT in
/-- The signed reading carries the components `T` to the total differential. -/
theorem signedEquiv_sum (a : ∀ r, X r) :
    signedEquiv (R := R) (X := X) E σ hσ (fun r' => ∑ r, T r r' (a r)) =
      F.totalDiff s (signedEquiv (R := R) (X := X) E σ hσ a) :=
  funext fun z => by rw [hT]; rfl

omit [DecidableEq O] [Fintype Λ] [DecidableEq ι'] [Fintype Λ'] [DecidableEq Λ'] in
include hT hT' in
/-- **The components commute with the differentials.** -/
theorem component_comm (hw : IsNaturalMap F F' 0 w)
    (cw : ∀ o a, w o (F.diff o a) = F'.diff o (w o a)) (r : ι) (r'' : ι') (a : X r) :
    ∑ r', T' r' r'' (component hσ hσ' w r r' a) =
      ∑ r', component hσ hσ' w r' r'' (T r r' a) := by
  let S := signedEquiv (R := R) (X := X) E σ hσ
  let S' := signedEquiv (R := R) (X := X') E' σ' hσ'
  let W := diagMap (M := fun o l => X (E (o, l))) (M' := fun o l => X' (E' (o, l))) w
  let f := S'.symm.toLinearMap.comp (W.comp S.toLinearMap)
  show (fun q => ∑ r', T' r' q (f (Pi.single r a) r')) r'' = ∑ r', f (Pi.single r' (T r r' a)) r''
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  refine congrFun (f := fun q => ∑ r', T' r' q (f (Pi.single r a) r'))
    (g := f fun r' => T r r' a) (S'.injective ?_) r''
  rw [signedEquiv_sum hσ' s hT']
  show F'.totalDiff s (S' (S'.symm (W (S (Pi.single r a))))) = S' (S'.symm (W (S fun r' => T r r' a)))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← diagMap_totalDiff s hw cw,
    ← signedEquiv_sum hσ s hT]
  congr 2
  funext r'
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_univ r) h), Pi.single_eq_same]

omit [DecidableEq O] [Fintype Λ] [Fintype Λ'] [DecidableEq Λ'] [∀ r, Module k (X' r)] in
include hT in
/-- **A homotopy of families gives one of components.**  If `g f = 1 + δ u + u δ` over each outer
state, the components of `g` after those of `f` are the identity plus the components of `s • u`
before and after `T`. -/
theorem component_homotopy (hs : ∀ o, s o * s o = 1)
    (hstep : ∀ o o', s o' = -s o ∨ F.step o o' = 0)
    {f : ∀ o, (∀ l, X (E (o, l))) →ₗ[R] ∀ l, X' (E' (o, l))}
    {g : ∀ o, (∀ l, X' (E' (o, l))) →ₗ[R] ∀ l, X (E (o, l))}
    {u : ∀ o, (∀ l, X (E (o, l))) →ₗ[R] ∀ l, X (E (o, l))}
    (hu : IsNaturalMap F F (-1) u)
    (hgf : ∀ o a, g o (f o a) = a + F.diff o (u o a) + u o (F.diff o a)) (r r'' : ι) (a : X r) :
    ∑ r', component hσ' hσ g r' r'' (component hσ hσ' f r r' a) =
      Pi.single (M := X) r a r'' +
        ∑ r', T r' r'' (component hσ hσ (fun o => s o • u o) r r' a) +
        ∑ r', component hσ hσ (fun o => s o • u o) r' r'' (T r r' a) := by
  let S := signedEquiv (R := R) (X := X) E σ hσ
  let S' := signedEquiv (R := R) (X := X') E' σ' hσ'
  let U := diagMap (M := fun o l => X (E (o, l))) (M' := fun o l => X (E (o, l)))
    fun o => s o • u o
  let uu := S.symm.toLinearMap.comp (U.comp S.toLinearMap)
  let ff := S'.symm.toLinearMap.comp ((diagMap (M := fun o l => X (E (o, l)))
    (M' := fun o l => X' (E' (o, l))) f).comp S.toLinearMap)
  let gg := S.symm.toLinearMap.comp ((diagMap (M := fun o l => X' (E' (o, l)))
    (M' := fun o l => X (E (o, l))) g).comp S'.toLinearMap)
  show ∑ r', gg (Pi.single r' (ff (Pi.single r a) r')) r'' =
    Pi.single (M := X) r a r'' + (fun q => ∑ r', T r' q (uu (Pi.single r a) r')) r'' +
      ∑ r', uu (Pi.single r' (T r r' a)) r''
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single,
    ← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  refine congrFun (f := gg (ff (Pi.single r a)))
    (g := Pi.single r a + (fun q => ∑ r', T r' q (uu (Pi.single r a) r')) +
      uu fun r' => T r r' a) (S.injective ?_) r''
  rw [map_add, map_add, signedEquiv_sum hσ s hT]
  simp only [uu, ff, gg, S, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  have hTa : (fun r' => T r r' a) = fun r' => ∑ q, T q r' (Pi.single (M := X) r a q) :=
    funext fun r' => by
      rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ r) h), Pi.single_eq_same]
  rw [hTa, signedEquiv_sum hσ s hT]
  set b := signedEquiv (R := R) (X := X) E σ hσ (Pi.single r a)
  funext x
  show g x.1 (f x.1 fun l => b (x.1, l)) x.2 = _
  rw [hgf]
  have e : (fun l => F.totalDiff s b (x.1, l)) = s x.1 • F.diff x.1 (fun l => b (x.1, l)) +
      ∑ o, F.step o x.1 (fun l => b (o, l)) := funext fun l => by
    simp [totalDiff, Finset.sum_apply]
  have hz : ∀ o, s o • F.step o x.1 (u o fun l => b (o, l)) +
      s x.1 • u x.1 (F.step o x.1 fun l => b (o, l)) = 0 := fun o => by
    rcases hstep o x.1 with h | h
    · rw [hu.2, h, neg_smul, add_neg_cancel]
    · simp [h]
  show _ = b x +
    (s x.1 • F.diff x.1 (s x.1 • u x.1 fun l => b (x.1, l)) x.2 +
      ∑ o, F.step o x.1 (s o • u o fun l => b (o, l)) x.2) +
    (s x.1 • u x.1) (fun l => F.totalDiff s b (x.1, l)) x.2
  simp only [e, map_zsmul, LinearMap.smul_apply, map_add, map_sum, Pi.smul_apply,
    smul_smul, hs, one_smul, Pi.add_apply, Finset.sum_apply]
  have hsum : (∑ o, s o • F.step o x.1 (u o fun l => b (o, l)) x.2) +
      ∑ o, s x.1 • u x.1 (F.step o x.1 fun l => b (o, l)) x.2 = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun o _ => congrFun (hz o) x.2
  rw [← add_zero (b (x.1, x.2) + _ + _), ← hsum]
  abel

end FoamCat.StateFamily
