/-
A braid-like third move between families over the states at the other crossings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.Cancellation

/-!
# The third move on families

Two families over the choices at the other crossings, whose local parts are the cubes of a
braid-like third move, are equivalent when the cubes match by maps that keep the degrees and
commute with the steps at the other crossings.

* `GlFoam.BraidCorner`: the eight corners of the cube.
* `GlFoam.BraidCorner.IsNaturalPart`: a natural map between two corners.
* `GlFoam.BraidCube.equivalent`: the equivalence of the families.
-/

namespace GlFoam

/-- The corners of the cube of three crossings `a`, `b`, `c`, named by the crossings resolved by
a thick edge. -/
inductive BraidCorner
  | abc | ab | ac | bc | a | b | c | none
  deriving DecidableEq

namespace BraidCorner

instance : Fintype BraidCorner :=
  ⟨{abc, ab, ac, bc, a, b, c, none}, fun x => by cases x <;> decide⟩

/-- The homological degree of a corner, the corner without thick edges having degree zero. -/
def height : BraidCorner → ℤ
  | abc => -3
  | ab | ac | bc => -2
  | a | b | c => -1
  | none => 0

variable {k R : Type} [CommRing k] [CommRing R] {O : Type}
  {M M' : O → BraidCorner → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)]

/-- The map with one component. -/
def entry {o : O} (l l' : BraidCorner) (φ : M o l →ₗ[R] M' o l') :
    (∀ l, M o l) →ₗ[R] ∀ l, M' o l :=
  (LinearMap.single R (M' o) l').comp (φ.comp (LinearMap.proj l))

/-- The map with one component at a corner. -/
theorem entry_apply {o : O} (l l' : BraidCorner) (φ : M o l →ₗ[R] M' o l') (a : ∀ l, M o l)
    (t : BraidCorner) : entry l l' φ a t = Pi.single l' (φ (a l)) t :=
  rfl

/-- The eight components of an element, as an element of the whole cube. -/
def toWhole (o : O) : (∀ l, M o l) ≃ₗ[R]
    BraidCube.Whole (M o abc) (M o ab) (M o ac) (M o bc) (M o a) (M o b) (M o c) (M o none) where
  toFun x := (x abc, (x ab, x ac, x bc), (x a, x b, x c), x none)
  invFun y l := match l with
    | abc => y.1
    | ab => y.2.1.1
    | ac => y.2.1.2.1
    | bc => y.2.1.2.2
    | a => y.2.2.1.1
    | b => y.2.2.1.2.1
    | c => y.2.2.1.2.2
    | none => y.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun l => by cases l <;> rfl
  right_inv _ := rfl

/-- The maps between two corners keep the parts and commute with the steps at the other
crossings. -/
def IsNaturalPart (F : StateFamily k R M) (F' : StateFamily k R M')
    (step : ∀ o o' l, M o l →ₗ[R] M o' l) (step' : ∀ o o' l, M' o l →ₗ[R] M' o' l)
    {l l' : BraidCorner} (φ : ∀ o, M o l →ₗ[R] M' o l') : Prop :=
  (∀ o j x, x ∈ F.part o l j → φ o x ∈ F'.part o l' j) ∧
    ∀ o o' x, φ o' (step o o' l x) = step' o o' l' (φ o x)

variable {F : StateFamily k R M} {F' : StateFamily k R M'}
  {step : ∀ o o' l, M o l →ₗ[R] M o' l} {step' : ∀ o o' l, M' o l →ₗ[R] M' o' l}

omit [∀ o l, Module k (M o l)] [∀ o l, Module k (M' o l)] in
/-- Steps with a component at each corner alone commute with the entries of natural maps. -/
theorem entry_step {l l' : BraidCorner} (φ : ∀ o, M o l →ₗ[R] M' o l') {o o' : O}
    (h : ∀ x, φ o' (step o o' l x) = step' o o' l' (φ o x)) (x : ∀ l, M o l) :
    entry l l' (φ o') (fun t => step o o' t (x t)) =
      fun t => step' o o' t (entry l l' (φ o) x t) := by
  funext t
  simp only [entry_apply]
  by_cases ht : t = l'
  · subst ht
    simp [h]
  · simp [ht]

/-- A natural map between two corners is a natural map of families. -/
theorem IsNaturalPart.isNaturalMap (hstep : ∀ o o' x l, F.step o o' x l = step o o' l (x l))
    (hstep' : ∀ o o' x l, F'.step o o' x l = step' o o' l (x l)) {l l' : BraidCorner}
    {φ : ∀ o, M o l →ₗ[R] M' o l'} (h : IsNaturalPart F F' step step' φ) {n : ℤ}
    (hn : F'.deg l' = F.deg l + n) :
    StateFamily.IsNaturalMap F F' n fun o => entry l l' (φ o) := by
  refine ⟨fun o s t x => ?_, fun o o' x => ?_⟩
  · rw [entry_apply]
    refine ⟨fun hne => ?_, fun j hj => ?_⟩ <;> by_cases ht : t = l'
    · subst ht
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (fun hs => hne (by rw [← hs]; exact hn)), map_zero]
    · rw [Pi.single_eq_of_ne ht]
    · subst ht
      rw [Pi.single_eq_same]
      by_cases hs : l = s
      · subst hs
        rw [Pi.single_eq_same]
        exact h.1 o j x hj
      · rw [Pi.single_eq_of_ne hs, map_zero]
        exact Submodule.zero_mem _
    · rw [Pi.single_eq_of_ne ht]
      exact Submodule.zero_mem _
  · rw [show F.step o o' x = fun t => step o o' t (x t) from funext (hstep o o' x),
      entry_step φ (h.2 o o') x]
    exact funext fun t => (hstep' o o' _ t).symm

/-- The composite of natural maps between corners is natural. -/
theorem IsNaturalPart.comp {M'' : O → BraidCorner → Type} [∀ o l, AddCommGroup (M'' o l)]
    [∀ o l, Module R (M'' o l)] [∀ o l, Module k (M'' o l)] {F'' : StateFamily k R M''}
    {step'' : ∀ o o' l, M'' o l →ₗ[R] M'' o' l} {l l' l'' : BraidCorner}
    {φ : ∀ o, M o l →ₗ[R] M' o l'} {ψ : ∀ o, M' o l' →ₗ[R] M'' o l''}
    (hψ : IsNaturalPart F' F'' step' step'' ψ) (hφ : IsNaturalPart F F' step step' φ) :
    IsNaturalPart F F'' step step'' fun o => (ψ o).comp (φ o) :=
  ⟨fun o j x hx => hψ.1 o j _ (hφ.1 o j x hx), fun o o' x => by simp [hφ.2, hψ.2]⟩

/-- The inverse of a natural isomorphism between corners is natural when it keeps the parts. -/
theorem IsNaturalPart.symm {l l' : BraidCorner} {e : ∀ o, M o l ≃ₗ[R] M' o l'}
    (h : IsNaturalPart F F' step step' fun o => (e o).toLinearMap)
    (hpart : ∀ o j y, y ∈ F'.part o l' j → (e o).symm y ∈ F.part o l j) :
    IsNaturalPart F' F step' step fun o => (e o).symm.toLinearMap :=
  ⟨hpart, fun o o' y => by
    apply (e o').injective
    have h2 := h.2 o o' ((e o).symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h2 ⊢
    exact h2.symm⟩

end BraidCorner

namespace BraidCube

open BraidCorner

variable {k R : Type} [CommRing k] [CommRing R] {O : Type}
  {M M' : O → BraidCorner → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)]

/-- The cube over an outer state. -/
abbrev Over (R : Type) [CommRing R] {O : Type} (M : O → BraidCorner → Type)
    [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] (o : O) : Type _ :=
  BraidCube R (M o .abc) (M o .ab) (M o .ac) (M o .bc) (M o .a) (M o .b) (M o .c) (M o .none)

/-- The natural maps that a cube brings to an equivalence. -/
structure IsNatural (F : StateFamily k R M) (step : ∀ o o' l, M o l →ₗ[R] M o' l)
    (K : ∀ o, Over R M o) : Prop where
  /-- The steps have components at each corner alone. -/
  step_apply : ∀ o o' x l, F.step o o' x l = step o o' l (x l)
  /-- The degree of a corner. -/
  deg_eq : ∀ l, F.deg l = BraidCorner.height l
  /-- The differential is the signed cube. -/
  diff_eq : ∀ o x, toWhole (R := R) o (F.diff o x) = (K o).total (toWhole (R := R) o x)
  /-- The steps used by the maps are natural. -/
  steps : IsNaturalPart F F step step (fun o => (K o).abcA) ∧
    IsNaturalPart F F step step (fun o => (K o).abcC) ∧
    IsNaturalPart F F step step (fun o => (K o).abB) ∧
    IsNaturalPart F F step step fun o => (K o).acA
  /-- The splitting is natural. -/
  split : IsNaturalPart F F step step (fun o => (K o).G) ∧
    IsNaturalPart F F step step fun o => (K o).H

/-- The matching maps are natural. -/
structure Match.IsNatural (F : StateFamily k R M) (F' : StateFamily k R M')
    (step : ∀ o o' l, M o l →ₗ[R] M o' l) (step' : ∀ o o' l, M' o l →ₗ[R] M' o' l)
    {K : ∀ o, Over R M o} {L : ∀ o, Over R M' o} (m : ∀ o, Match (K o) (L o)) : Prop where
  /-- The maps at the top. -/
  top : IsNaturalPart F F' step step' (fun o => (m o).top) ∧
    IsNaturalPart F' F step' step fun o => (m o).topInv
  /-- The maps of the upper pairs. -/
  pairs : IsNaturalPart F F' step step' (fun o => (m o).ab.toLinearMap) ∧
    IsNaturalPart F F' step step' fun o => (m o).bc.toLinearMap
  /-- The maps of the lower corners. -/
  singles : IsNaturalPart F F' step step' (fun o => (m o).b.toLinearMap) ∧
    IsNaturalPart F F' step step' (fun o => (m o).c.toLinearMap) ∧
    IsNaturalPart F F' step step' fun o => (m o).none.toLinearMap
  /-- The inverses keep the parts. -/
  symm_part : (∀ o j y, y ∈ F'.part o .bc j → (m o).ab.symm y ∈ F.part o .ab j) ∧
    (∀ o j y, y ∈ F'.part o .ab j → (m o).bc.symm y ∈ F.part o .bc j) ∧
    (∀ o j y, y ∈ F'.part o .c j → (m o).b.symm y ∈ F.part o .b j) ∧
    (∀ o j y, y ∈ F'.part o .b j → (m o).c.symm y ∈ F.part o .c j) ∧
    ∀ o j y, y ∈ F'.part o .none j → (m o).none.symm y ∈ F.part o .none j

/-- **The third move.**  Families whose cubes match by natural maps are equivalent. -/
theorem equivalent {F : StateFamily k R M} {F' : StateFamily k R M'}
    {step : ∀ o o' l, M o l →ₗ[R] M o' l} {step' : ∀ o o' l, M' o l →ₗ[R] M' o' l}
    {K : ∀ o, Over R M o} {L : ∀ o, Over R M' o} (hK : IsNatural F step K)
    (hL : IsNatural F' step' L) {m : ∀ o, Match (K o) (L o)}
    (hm : Match.IsNatural F F' step step' m) : StateFamily.Equivalent F F' := by
  let f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l := fun o =>
    entry .abc .abc (m o).top + entry .bc .ab (m o).bc.toLinearMap +
      entry .ac .ab ((m o).bc.toLinearMap.comp ((K o).abcA.comp (K o).H)) -
      entry .bc .ac ((L o).G.comp ((L o).abB.comp (m o).bc.toLinearMap)) -
      entry .ac .ac ((L o).G.comp ((L o).abB.comp
        ((m o).bc.toLinearMap.comp ((K o).abcA.comp (K o).H)))) +
      entry .ab .bc (m o).ab.toLinearMap +
      entry .ac .bc ((m o).ab.toLinearMap.comp ((K o).abcC.comp (K o).H)) +
      entry .c .b (m o).c.toLinearMap +
      entry .a .b ((m o).c.toLinearMap.comp ((K o).acA.comp (K o).G)) +
      entry .b .c (m o).b.toLinearMap + entry .none .none (m o).none.toLinearMap
  let g : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l := fun o =>
    entry .abc .abc (m o).topInv + entry .bc .ab (m o).ab.symm.toLinearMap +
      entry .ac .ab ((m o).ab.symm.toLinearMap.comp ((L o).abcA.comp (L o).H)) -
      entry .bc .ac ((K o).G.comp ((K o).abB.comp (m o).ab.symm.toLinearMap)) -
      entry .ac .ac ((K o).G.comp ((K o).abB.comp
        ((m o).ab.symm.toLinearMap.comp ((L o).abcA.comp (L o).H)))) +
      entry .ab .bc (m o).bc.symm.toLinearMap +
      entry .ac .bc ((m o).bc.symm.toLinearMap.comp ((L o).abcC.comp (L o).H)) +
      entry .c .b (m o).b.symm.toLinearMap +
      entry .a .b ((m o).b.symm.toLinearMap.comp ((L o).acA.comp (L o).G)) +
      entry .b .c (m o).c.symm.toLinearMap + entry .none .none (m o).none.symm.toLinearMap
  let u : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l := fun o =>
    entry .ac .abc (K o).H + entry .a .ac (K o).G
  let v : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M' o l := fun o =>
    entry .ac .abc (L o).H + entry .a .ac (L o).G
  have hu : ∀ o x, toWhole (R := R) o (u o x) = -(K o).homotopy (toWhole (R := R) o x) :=
    fun o x => by simp [u, toWhole, homotopy, entry_apply]
  have hv : ∀ o x, toWhole (R := R) o (v o x) = -(L o).homotopy (toWhole (R := R) o x) :=
    fun o x => by simp [v, toWhole, homotopy, entry_apply]
  have htopL : ∀ o x, (L o).topPart ((m o).top ((K o).topPart x)) = (m o).top x :=
    fun o => (m o).top_spec.1
  have hf : ∀ o x, toWhole (R := R) o (f o x) =
      (L o).expand ((m o).small ((K o).contract (toWhole (R := R) o x))) := fun o x => by
    simp [f, toWhole, expand, contract, Match.small, entry_apply, htopL, add_comm, add_assoc,
      sub_eq_add_neg]
  have htopK : ∀ o x, (K o).topPart ((m o).topInv ((L o).topPart x)) = (m o).topInv x :=
    fun o => (m o).top_spec.2.1
  have hg : ∀ o x, toWhole (R := R) o (g o x) =
      (K o).expand ((m o).smallInv ((L o).contract (toWhole (R := R) o x))) := fun o x => by
    simp [g, toWhole, expand, contract, Match.smallInv, entry_apply, htopK, add_comm, add_assoc,
      sub_eq_add_neg]
  obtain ⟨⟨kA, kC, kB, kac⟩, kG, kH⟩ := hK.steps, hK.split
  obtain ⟨⟨lA, lC, lB, lac⟩, lG, lH⟩ := hL.steps, hL.split
  obtain ⟨⟨mt, mt'⟩, ⟨mab, mbc⟩, ⟨mb, mc, mn⟩, ⟨pab, pbc, pb, pc, pn⟩⟩ :=
    And.intro hm.top (And.intro hm.pairs (And.intro hm.singles hm.symm_part))
  have e01 : ∀ {l l'}, BraidCorner.height l' = BraidCorner.height l →
      F'.deg l' = F.deg l + 0 := fun h => by rw [hK.deg_eq, hL.deg_eq, h, add_zero]
  have e10 : ∀ {l l'}, BraidCorner.height l' = BraidCorner.height l →
      F.deg l' = F'.deg l + 0 := fun h => by rw [hK.deg_eq, hL.deg_eq, h, add_zero]
  have cf := fun {l l'} {φ : ∀ o, M o l →ₗ[R] M' o l'}
    (h : IsNaturalPart F F' step step' φ) (hl : BraidCorner.height l' = BraidCorner.height l) =>
    h.isNaturalMap hK.step_apply hL.step_apply (e01 hl)
  have cg := fun {l l'} {φ : ∀ o, M' o l →ₗ[R] M o l'}
    (h : IsNaturalPart F' F step' step φ) (hl : BraidCorner.height l' = BraidCorner.height l) =>
    h.isNaturalMap hL.step_apply hK.step_apply (e10 hl)
  have iab := mab.symm pab
  have ibc := mbc.symm pbc
  have hab := ((mab.comp (kC.comp kH)))
  refine ⟨f, g, u, v, ⟨?_, ?_, ?_, ?_⟩, ⟨fun o x => ?_, fun o x => ?_⟩,
    fun o x => ?_, fun o x => ?_⟩
  · exact ((((((((((cf mt rfl).add (cf mbc rfl)).add (cf (mbc.comp (kA.comp kH)) rfl)).sub
      (cf (lG.comp (lB.comp mbc)) rfl)).sub
      (cf (lG.comp (lB.comp (mbc.comp (kA.comp kH)))) rfl)).add (cf mab rfl)).add
      (cf hab rfl)).add (cf mc rfl)).add (cf (mc.comp (kac.comp kG)) rfl)).add (cf mb rfl)).add
      (cf mn rfl)
  · exact ((((((((((cg mt' rfl).add (cg iab rfl)).add (cg (iab.comp (lA.comp lH)) rfl)).sub
      (cg (kG.comp (kB.comp iab)) rfl)).sub
      (cg (kG.comp (kB.comp (iab.comp (lA.comp lH)))) rfl)).add (cg ibc rfl)).add
      (cg (ibc.comp (lC.comp lH)) rfl)).add (cg (mb.symm pb) rfl)).add
      (cg ((mb.symm pb).comp (lac.comp lG)) rfl)).add (cg (mc.symm pc) rfl)).add
      (cg (mn.symm pn) rfl)
  · exact (kH.isNaturalMap hK.step_apply hK.step_apply (n := -1)
        (by rw [hK.deg_eq, hK.deg_eq]; rfl)).add
      (kG.isNaturalMap hK.step_apply hK.step_apply (n := -1) (by rw [hK.deg_eq, hK.deg_eq]; rfl))
  · exact (lH.isNaturalMap hL.step_apply hL.step_apply (n := -1)
        (by rw [hL.deg_eq, hL.deg_eq]; rfl)).add
      (lG.isNaturalMap hL.step_apply hL.step_apply (n := -1) (by rw [hL.deg_eq, hL.deg_eq]; rfl))
  all_goals
    obtain ⟨F₀, G₀, hF₀, hG₀, c₁, c₂, h₁, h₂⟩ := (m o).exists_maps
    subst hF₀ hG₀
    apply (toWhole (R := R) o).injective
    simp only [LinearMap.comp_apply] at c₁ c₂ h₁ h₂
  · rw [hf, hK.diff_eq, hL.diff_eq, hf, c₁]
  · rw [hg, hK.diff_eq, hL.diff_eq, hg, c₂]
  · rw [map_add, map_add, hg, hf, h₁, hK.diff_eq, hu, hu, hK.diff_eq, map_neg]
    abel
  · rw [map_add, map_add, hf, hg, h₂, hL.diff_eq, hv, hv, hL.diff_eq, map_neg]
    abel

end BraidCube

end GlFoam
