/-
The maps of a braid-like third move between families of cubes, with their components named.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdCube

/-!
# The maps of a matching of cubes, component by component

Matched natural cubes give equivalent families.  Here each map of the equivalence is given by its
components between two corners, composites of the maps of the cubes and of the matching, so that
what is known of these maps is known of the components.  Families of the same kind carried to one
another by natural isomorphisms carry such pairs of maps along.

* `FloerLinks.ThirdMove.crossEntry`: the components.
* `FloerLinks.ThirdMove.IsEquivalencePair`: maps inverse up to natural homotopies.
* `FloerLinks.ThirdMove.isEquivalencePair_cross`: the matching gives such a pair.
* `FloerLinks.ThirdMove.IsEquivalencePair.conj`: transport along isomorphisms of families.
-/

open GlFoam GlFoam.BraidCorner

namespace FloerLinks.ThirdMove

section Entries

variable {R : Type} [CommRing R] {S S' : BraidCorner → Type}
  [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)]
  [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]

/-- The map with the given components. -/
def crossMap (e : ∀ x y, S x →ₗ[R] S' y) : (∀ x, S x) →ₗ[R] ∀ y, S' y :=
  LinearMap.pi fun y => ∑ x, (e x y).comp (LinearMap.proj x)

/-- The map at a place. -/
theorem crossMap_apply (e : ∀ x y, S x →ₗ[R] S' y) (v : ∀ x, S x) (y : BraidCorner) :
    crossMap e v y = ∑ x, e x y (v x) := by
  simp [crossMap]

/-- The map at one corner. -/
theorem crossMap_single (e : ∀ x y, S x →ₗ[R] S' y) (x : BraidCorner) (v : S x) (y : BraidCorner) :
    crossMap e (Pi.single x v) y = e x y v := by
  rw [crossMap_apply, Finset.sum_eq_single x (fun t _ ht => by simp [ht]) (by simp),
    Pi.single_eq_same]

/-- The components of the map across two cubes made of maps at the top, of the upper pairs and of
the lower corners. -/
def crossEntry
    (K : BraidCube R (S .abc) (S .ab) (S .ac) (S .bc) (S .a) (S .b) (S .c) (S .none))
    (L : BraidCube R (S' .abc) (S' .ab) (S' .ac) (S' .bc) (S' .a) (S' .b) (S' .c) (S' .none))
    (top : S .abc →ₗ[R] S' .abc) (ab' : S .ab →ₗ[R] S' .bc) (bc' : S .bc →ₗ[R] S' .ab)
    (b' : S .b →ₗ[R] S' .c) (c' : S .c →ₗ[R] S' .b) (none' : S .none →ₗ[R] S' .none) :
    ∀ x y, S x →ₗ[R] S' y
  | .abc, .abc => top
  | .bc, .ab => bc'
  | .ac, .ab => bc' ∘ₗ K.abcA ∘ₗ K.H
  | .bc, .ac => -(L.G ∘ₗ L.abB ∘ₗ bc')
  | .ac, .ac => -(L.G ∘ₗ L.abB ∘ₗ bc' ∘ₗ K.abcA ∘ₗ K.H)
  | .ab, .bc => ab'
  | .ac, .bc => ab' ∘ₗ K.abcC ∘ₗ K.H
  | .c, .b => c'
  | .a, .b => c' ∘ₗ K.acA ∘ₗ K.G
  | .b, .c => b'
  | .none, .none => none'
  | _, _ => 0

/-- The components of the homotopy that removes the middle corner. -/
def splitEntry
    (K : BraidCube R (S .abc) (S .ab) (S .ac) (S .bc) (S .a) (S .b) (S .c) (S .none)) :
    ∀ x y, S x →ₗ[R] S y
  | .ac, .abc => K.H
  | .a, .ac => K.G
  | _, _ => 0

variable {K : BraidCube R (S .abc) (S .ab) (S .ac) (S .bc) (S .a) (S .b) (S .c) (S .none)}
  {L : BraidCube R (S' .abc) (S' .ab) (S' .ac) (S' .bc) (S' .a) (S' .b) (S' .c) (S' .none)}

/-- The components across of a matching. -/
def matchEntry (m : BraidCube.Match K L) : ∀ x y, S x →ₗ[R] S' y :=
  crossEntry K L m.top m.ab.toLinearMap m.bc.toLinearMap m.b.toLinearMap m.c.toLinearMap
    m.none.toLinearMap

/-- The components back of a matching. -/
def matchEntryBack (m : BraidCube.Match K L) : ∀ x y, S' x →ₗ[R] S y :=
  crossEntry L K m.topInv m.bc.symm.toLinearMap m.ab.symm.toLinearMap m.c.symm.toLinearMap
    m.b.symm.toLinearMap m.none.symm.toLinearMap

end Entries

section Families

variable {k R : Type} [CommRing k] [CommRing R] {O Λ Λ' : Type}
  {M : O → Λ → Type} [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)]
  [∀ o l, Module k (M o l)]
  {M' : O → Λ' → Type} [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)]
  [∀ o l, Module k (M' o l)] [DecidableEq Λ] [DecidableEq Λ']

/-- Natural maps of degree zero that commute with the differentials and are inverse to each other
up to natural homotopies. -/
def IsEquivalencePair (F : StateFamily k R M) (F' : StateFamily k R M')
    (f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l) (g : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l) : Prop :=
  StateFamily.IsNaturalMap F F' 0 f ∧ StateFamily.IsNaturalMap F' F 0 g ∧
    (∀ o a, f o (F.diff o a) = F'.diff o (f o a)) ∧
    (∀ o a, g o (F'.diff o a) = F.diff o (g o a)) ∧
    (∃ u, StateFamily.IsNaturalMap F F (-1) u ∧
      ∀ o a, g o (f o a) = a + F.diff o (u o a) + u o (F.diff o a)) ∧
    ∃ v, StateFamily.IsNaturalMap F' F' (-1) v ∧
      ∀ o a, f o (g o a) = a + F'.diff o (v o a) + v o (F'.diff o a)

omit [DecidableEq Λ] [DecidableEq Λ'] in
/-- An isomorphism that commutes with differentials does so backwards. -/
theorem symm_diff {F : StateFamily k R M} {F' : StateFamily k R M'}
    {Φ : ∀ o, (∀ l, M o l) ≃ₗ[R] ∀ l, M' o l}
    (h : ∀ o a, Φ o (F.diff o a) = F'.diff o (Φ o a)) (o : O) (a : ∀ l, M' o l) :
    (Φ o).symm (F'.diff o a) = F.diff o ((Φ o).symm a) := by
  rw [LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply]

variable {Γ Γ' : Type} {P : O → Γ → Type} [∀ o l, AddCommGroup (P o l)]
  [∀ o l, Module R (P o l)] [∀ o l, Module k (P o l)]
  {P' : O → Γ' → Type} [∀ o l, AddCommGroup (P' o l)] [∀ o l, Module R (P' o l)]
  [∀ o l, Module k (P' o l)] [DecidableEq Γ] [DecidableEq Γ']
  [Fintype Λ] [Fintype Λ']
  {F : StateFamily k R M} {F' : StateFamily k R M'}
  {H : StateFamily k R P} {H' : StateFamily k R P'}

/-- **Pairs are carried along isomorphisms of families.** -/
theorem IsEquivalencePair.conj {f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l}
    {g : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M o l} (hfg : IsEquivalencePair F F' f g)
    {Φ : ∀ o, (∀ l, M o l) ≃ₗ[R] ∀ l, P o l} {Ψ : ∀ o, (∀ l, M' o l) ≃ₗ[R] ∀ l, P' o l}
    (hΦ : StateFamily.IsNaturalMap F H 0 (fun o => (Φ o).toLinearMap) ∧
      StateFamily.IsNaturalMap H F 0 (fun o => (Φ o).symm.toLinearMap) ∧
      ∀ o a, Φ o (F.diff o a) = H.diff o (Φ o a))
    (hΨ : StateFamily.IsNaturalMap F' H' 0 (fun o => (Ψ o).toLinearMap) ∧
      StateFamily.IsNaturalMap H' F' 0 (fun o => (Ψ o).symm.toLinearMap) ∧
      ∀ o a, Ψ o (F'.diff o a) = H'.diff o (Ψ o a)) :
    IsEquivalencePair H H' (fun o => (Ψ o).toLinearMap ∘ₗ f o ∘ₗ (Φ o).symm.toLinearMap)
      fun o => (Φ o).toLinearMap ∘ₗ g o ∘ₗ (Ψ o).symm.toLinearMap := by
  obtain ⟨hf, hg, cf, cg, ⟨u, hu, hgf⟩, v, hv, hfg⟩ := hfg
  obtain ⟨nΦ, nΦ', cΦ⟩ := hΦ
  obtain ⟨nΨ, nΨ', cΨ⟩ := hΨ
  refine ⟨(nΦ'.comp hf (add_zero 0)).comp nΨ (add_zero 0),
    (nΨ'.comp hg (add_zero 0)).comp nΦ (add_zero 0), fun o a => ?_, fun o a => ?_,
    ⟨fun o => (Φ o).toLinearMap ∘ₗ u o ∘ₗ (Φ o).symm.toLinearMap,
      (nΦ'.comp hu (zero_add _)).comp nΦ (add_zero _), fun o a => ?_⟩,
    fun o => (Ψ o).toLinearMap ∘ₗ v o ∘ₗ (Ψ o).symm.toLinearMap,
    (nΨ'.comp hv (zero_add _)).comp nΨ (add_zero _), fun o a => ?_⟩ <;>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  · rw [symm_diff cΦ, cf, cΨ]
  · rw [symm_diff cΨ, cg, cΦ]
  · rw [hgf, map_add, map_add, LinearEquiv.apply_symm_apply, cΦ, symm_diff cΦ]
  · rw [hfg, map_add, map_add, LinearEquiv.apply_symm_apply, cΨ, symm_diff cΨ]

end Families

section Cross

variable {k R : Type} [CommRing k] [CommRing R] {O : Type}
  {M M' : O → BraidCorner → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)]
  {F : StateFamily k R M} {F' : StateFamily k R M'}
  {step : ∀ o o' l, M o l →ₗ[R] M o' l} {step' : ∀ o o' l, M' o l →ₗ[R] M' o' l}

/-- The negative of a natural part is natural. -/
theorem isNaturalPart_neg {x y : BraidCorner} {φ : ∀ o, M o x →ₗ[R] M' o y}
    (h : IsNaturalPart F F' step step' φ) : IsNaturalPart F F' step step' fun o => -φ o :=
  ⟨fun o j v hv => neg_mem (h.1 o j v hv), fun o o' v => by simp [h.2]⟩

/-- **Natural components give a natural map.** -/
theorem isNaturalMap_crossMap (hstep : ∀ o o' x l, F.step o o' x l = step o o' l (x l))
    (hstep' : ∀ o o' x l, F'.step o o' x l = step' o o' l (x l)) {n : ℤ}
    {e : ∀ o x y, M o x →ₗ[R] M' o y}
    (h : ∀ x y, (∀ o, e o x y = 0) ∨
      F'.deg y = F.deg x + n ∧ IsNaturalPart F F' step step' fun o => e o x y) :
    StateFamily.IsNaturalMap F F' n fun o => crossMap (e o) := by
  refine ⟨fun o x y v => ?_, fun o o' v => funext fun y => ?_⟩
  · rw [crossMap_single]
    rcases h x y with h | ⟨hd, hn⟩
    · exact ⟨fun _ => by rw [h]; rfl, fun j _ => by rw [h]; exact zero_mem _⟩
    · exact ⟨fun hne => absurd hd hne, fun j hj => hn.1 o j v hj⟩
  · rw [hstep', crossMap_apply, crossMap_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hstep]
    rcases h x y with h | ⟨-, hn⟩
    · simp [h]
    · exact hn.2 o o' _

variable {K : ∀ o, BraidCube.Over R M o} {L : ∀ o, BraidCube.Over R M' o}

/-- The homotopy of a natural cube is natural. -/
theorem isNaturalMap_splitEntry (hK : BraidCube.IsNatural F step K) :
    StateFamily.IsNaturalMap F F (-1) fun o => crossMap (splitEntry (K o)) := by
  refine isNaturalMap_crossMap hK.step_apply hK.step_apply fun x y => ?_
  cases x <;> cases y <;>
    first
    | exact .inl fun _ => rfl
    | exact .inr ⟨by rw [hK.deg_eq, hK.deg_eq]; rfl, by
        first
        | exact hK.split.1
        | exact hK.split.2⟩

/-- **A matching of natural cubes** gives maps inverse up to natural homotopies with the named
components. -/
theorem isEquivalencePair_cross (hK : BraidCube.IsNatural F step K)
    (hL : BraidCube.IsNatural F' step' L) {m : ∀ o, BraidCube.Match (K o) (L o)}
    (hm : BraidCube.Match.IsNatural F F' step step' m) :
    IsEquivalencePair F F' (fun o => crossMap (matchEntry (m o)))
      fun o => crossMap (matchEntryBack (m o)) := by
  obtain ⟨⟨kA, kC, kB, kac⟩, kG, kH⟩ := hK.steps, hK.split
  obtain ⟨⟨lA, lC, lB, lac⟩, lG, lH⟩ := hL.steps, hL.split
  obtain ⟨⟨mt, mt'⟩, ⟨mab, mbc⟩, ⟨mb, mc, mn⟩, pab, pbc, pb, pc, pn⟩ :=
    And.intro hm.top (And.intro hm.pairs (And.intro hm.singles hm.symm_part))
  have iab := mab.symm pab
  have ibc := mbc.symm pbc
  have hu : ∀ o x, toWhole (R := R) o (crossMap (splitEntry (K o)) x) =
      -(K o).homotopy (toWhole (R := R) o x) := fun o x => by
    simp [toWhole, BraidCube.homotopy, crossMap_apply, DrawnDiagram.sum_corner, splitEntry]
  have hv : ∀ o x, toWhole (R := R) o (crossMap (splitEntry (L o)) x) =
      -(L o).homotopy (toWhole (R := R) o x) := fun o x => by
    simp [toWhole, BraidCube.homotopy, crossMap_apply, DrawnDiagram.sum_corner, splitEntry]
  have htopL : ∀ o x, (L o).topPart ((m o).top ((K o).topPart x)) = (m o).top x :=
    fun o => (m o).top_spec.1
  have hf : ∀ o x, toWhole (R := R) o (crossMap (matchEntry (m o)) x) =
      (L o).expand ((m o).small ((K o).contract (toWhole (R := R) o x))) := fun o x => by
    simp [toWhole, BraidCube.expand, BraidCube.contract, BraidCube.Match.small, crossMap_apply,
      DrawnDiagram.sum_corner, matchEntry, crossEntry, htopL, add_comm]
  have htopK : ∀ o x, (K o).topPart ((m o).topInv ((L o).topPart x)) = (m o).topInv x :=
    fun o => (m o).top_spec.2.1
  have hg : ∀ o x, toWhole (R := R) o (crossMap (matchEntryBack (m o)) x) =
      (K o).expand ((m o).smallInv ((L o).contract (toWhole (R := R) o x))) := fun o x => by
    simp [toWhole, BraidCube.expand, BraidCube.contract, BraidCube.Match.smallInv, crossMap_apply,
      DrawnDiagram.sum_corner, matchEntryBack, crossEntry, htopK, add_comm]
  refine ⟨?_, ?_, fun o x => ?_, fun o x => ?_,
    ⟨fun o => crossMap (splitEntry (K o)), isNaturalMap_splitEntry hK, fun o x => ?_⟩,
    fun o => crossMap (splitEntry (L o)), isNaturalMap_splitEntry hL, fun o x => ?_⟩
  rotate_left 2
  all_goals
    first
    | obtain ⟨F₀, G₀, hF₀, hG₀, c₁, c₂, h₁, h₂⟩ := (m o).exists_maps
      subst hF₀ hG₀
      apply (toWhole (R := R) o).injective
      simp only [LinearMap.comp_apply] at c₁ c₂ h₁ h₂
    | skip
  · rw [hf, hK.diff_eq, hL.diff_eq, hf, c₁]
  · rw [hg, hK.diff_eq, hL.diff_eq, hg, c₂]
  · rw [map_add, map_add, hg, hf, h₁, hK.diff_eq, hu, hu, hK.diff_eq, map_neg]
    abel
  · rw [map_add, map_add, hf, hg, h₂, hL.diff_eq, hv, hv, hL.diff_eq, map_neg]
    abel
  · refine isNaturalMap_crossMap hK.step_apply hL.step_apply fun x y => ?_
    cases x <;> cases y <;>
      first
      | exact .inl fun _ => rfl
      | exact .inr ⟨by rw [hK.deg_eq, hL.deg_eq]; rfl, by
          first
          | exact mt
          | exact mbc
          | exact mbc.comp (kA.comp kH)
          | exact isNaturalPart_neg (lG.comp (lB.comp mbc))
          | exact isNaturalPart_neg (lG.comp (lB.comp (mbc.comp (kA.comp kH))))
          | exact mab
          | exact mab.comp (kC.comp kH)
          | exact mc
          | exact mc.comp (kac.comp kG)
          | exact mb
          | exact mn⟩
  · refine isNaturalMap_crossMap hL.step_apply hK.step_apply fun x y => ?_
    cases x <;> cases y <;>
      first
      | exact .inl fun _ => rfl
      | exact .inr ⟨by rw [hK.deg_eq, hL.deg_eq]; rfl, by
          first
          | exact mt'
          | exact iab
          | exact iab.comp (lA.comp lH)
          | exact isNaturalPart_neg (kG.comp (kB.comp iab))
          | exact isNaturalPart_neg (kG.comp (kB.comp (iab.comp (lA.comp lH))))
          | exact ibc
          | exact ibc.comp (lC.comp lH)
          | exact mb.symm pb
          | exact (mb.symm pb).comp (lac.comp lG)
          | exact mc.symm pc
          | exact mn.symm pn⟩

end Cross

end FloerLinks.ThirdMove
