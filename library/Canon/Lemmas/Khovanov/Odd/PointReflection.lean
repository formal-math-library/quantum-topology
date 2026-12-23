/-
Reflections of the vectors of every state as maps of odd cubes of circles.
-/
import Canon.Lemmas.ExteriorAlgebra.MapCongr
import Canon.Lemmas.Khovanov.Odd.CircleCube
import Mathlib.Tactic.LinearCombination

/-!
# Reflections of a cube of circles

Two cubes of circles on the same points are isomorphic as soon as involutions of the pieces
carry the signed edges of one to those of the other.  Such involutions come from linear maps of
the vectors, one at each state, that fix the differences of points of one circle and are
involutions on the circles.  If they agree on the circles along every edge and negate, at the
marked crossings, the difference of two split circles, they change the signs of the merges at
these crossings and nothing else.

* `KhovanovOdd.nonempty_homologyEquiv_of_involutions`: involutions of the pieces.
* `KhovanovOdd.mul_map_eq_of_congr`: linear maps that agree on circles agree on the point space.
* `KhovanovOdd.IsReflection`, `KhovanovOdd.IsReflection.nonempty_homologyEquiv`: the reflections.
-/

namespace KhovanovOdd

open ExteriorAlgebra Function KhovanovB KhovanovB.CubeCommutes

variable {R X A : Type*} [CommRing R] [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- A linear map that fixes the differences on the circles keeps the point space. -/
theorem map_mem_pointSpace {f : X → A} {L : (X → R) →ₗ[R] (X → R)}
    (hL : ∀ x y, f x = f y → L (pointDiff R x y) = pointDiff R x y)
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ pointSpace R f) : map L ω ∈ pointSpace R f :=
  mem_pointSpace.2 fun x y h => by
    rw [← hL x y h, ← map_apply_ι, ← map_mul, mem_pointSpace.1 hω x y h, map_zero]

omit [Fintype X] [DecidableEq X] in
/-- The map of a linear map keeps the exterior degree. -/
theorem map_mem_exteriorPower (L : (X → R) →ₗ[R] (X → R)) {d : ℕ}
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ ⋀[R]^d (X → R)) : map L ω ∈ ⋀[R]^d (X → R) := by
  have h2 := Submodule.mem_map_of_mem (f := (map L).toLinearMap) hω
  rw [exteriorPower, Submodule.map_pow] at h2
  refine pow_le_pow_left' (M := Submodule R (ExteriorAlgebra R (X → R))) ?_ d h2
  rw [ι_range_map_map]
  exact Submodule.map_le_iff_le_comap.2 fun v _ => LinearMap.mem_range_self _ v

omit [Fintype X] [DecidableEq X] in
/-- The map of a linear map fixes a product of vectors that it fixes. -/
theorem map_wedgeList_of_forall {M : (X → R) →ₗ[R] (X → R)} :
    ∀ {l : List (X → R)}, (∀ v ∈ l, M v = v) → map M (wedgeList (R := R) l) = wedgeList l
  | [], _ => by rw [wedgeList_nil, map_one]
  | v :: l, h => by
    rw [wedgeList_cons, map_mul, map_apply_ι, h v List.mem_cons_self,
      map_wedgeList_of_forall fun w hw => h w (List.mem_cons_of_mem v hw)]

/-- A linear map that fixes the differences on the circles keeps the quantum pieces. -/
theorem map_mem_pointPiece [Fintype A] {f : X → A} {L : (X → R) →ₗ[R] (X → R)}
    (hL : ∀ x y, f x = f y → L (pointDiff R x y) = pointDiff R x y) {h j : ℤ}
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ pointPiece R f h j) :
    map L ω ∈ pointPiece R f h j := by
  refine Submodule.mem_inf.2 ⟨map_mem_pointSpace hL (Submodule.mem_inf.1 hω).1, ?_⟩
  have hle : (⨆ d ∈ {d : ℕ | 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + h = j},
      ⋀[R]^d (X → R)) ≤
      (⨆ d ∈ {d : ℕ | 2 * (Fintype.card X : ℤ) - 2 * d - Fintype.card A + h = j},
        ⋀[R]^d (X → R)).comap (map L).toLinearMap :=
    iSup₂_le fun d hd x hx => Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hd
      (map_mem_exteriorPower L hx))
  exact hle (Submodule.mem_inf.1 hω).2

/-- A vector with no component on any circle kills the point space. -/
theorem ι_mul_eq_zero_of_circleIndicator [Fintype A] [DecidableEq A] {f : X → A}
    (hf : Surjective f) {v : X → R} (h : ∀ a, circleIndicator R f a v = 0)
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ pointSpace R f) : ι R v * ω = 0 := by
  obtain ⟨r, hr⟩ := hf.hasRightInverse
  have hs := (collapses_extraDiffs (R := R) hr).spans v
  rw [show pushPoints R f v = 0 from funext h, map_zero, sub_zero] at hs
  refine ι_mul_eq_zero_of_mem_span (S := {w | w ∈ (extraDiffs R r f).map Prod.fst})
    (fun w hw => ?_) hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
  exact hω _ ⟨x, r (f x), (hr _).symm, rfl⟩

/-- **Linear maps that agree on the circles agree on the point space**, behind an element `z`
that commutes or anticommutes with all vectors. -/
theorem mul_map_eq_of_congr [Fintype A] [DecidableEq A] {f : X → A} (hf : Surjective f)
    {L L' : (X → R) →ₗ[R] (X → R)}
    (hL : ∀ x y, f x = f y → L (pointDiff R x y) = pointDiff R x y)
    (hL' : ∀ x y, f x = f y → L' (pointDiff R x y) = pointDiff R x y)
    {z : ExteriorAlgebra R (X → R)} {c : R} (hz : ∀ w, z * ι R w = c • (ι R w * z))
    (h : ∀ v, ∀ η ∈ pointSpace R f, z * (ι R (L v - L' v) * η) = 0)
    {ω : ExteriorAlgebra R (X → R)} (hω : ω ∈ pointSpace R f) : z * map L ω = z * map L' ω := by
  obtain ⟨r, hr⟩ := hf.hasRightInverse
  set l := (extraDiffs R r f).map Prod.fst with hl
  have hW : wedgeList (R := R) l ∈ pointSpace R f := by
    rw [← map_pointCollapse_top hr]
    exact ⟨1, trivial, by rw [pointCollapse, collapse_apply, map_one, one_mul]⟩
  have hfix : ∀ M : (X → R) →ₗ[R] (X → R),
      (∀ x y, f x = f y → M (pointDiff R x y) = pointDiff R x y) →
      map M (wedgeList (R := R) l) = wedgeList l := fun M hM => map_wedgeList_of_forall fun v hv => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    exact hM x (r (f x)) (hr _).symm
  rw [← map_pointCollapse_top hr] at hω
  obtain ⟨ξ, -, rfl⟩ := hω
  rw [pointCollapse, collapse_eq_wedgeList_mul, map_mul, map_mul, hfix L hL, hfix L' hL',
    ← hl, ← mul_assoc, ← mul_assoc]
  set η := map (pushPoints R r) ((⇑CliffordAlgebra.involute)^[l.length] ξ)
  refine mul_map_eq_mul_map (c := (-1) ^ l.length * c) (fun w => ?_) (fun v => ?_) η
  · rw [mul_assoc, wedgeList_mul_ι, mul_smul_comm, ← mul_assoc, hz, smul_mul_assoc, smul_smul,
      mul_assoc]
  · rw [mul_assoc, wedgeList_mul_ι, mul_smul_comm, h v _ hW, smul_zero]

section Cube

variable {ι' : Type*} [DecidableEq ι'] [Fintype ι'] {Circ : (ι' → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] {circ : ∀ s, X → Circ s} {p q : ι' → X}
  {ε ε' : (ι' → Bool) → ι' → ℤˣ}

/-- **Involutions of the pieces that carry signed edges to signed edges** give the same
homology. -/
theorem nonempty_homologyEquiv_of_involutions {p' q' : ι' → X} (hP : IsPointCube circ p q)
    (hP' : IsPointCube circ p' q') (hs : ∀ s, Surjective (circ s)) (hε : IsOddSign R circ p q ε)
    (hε' : IsOddSign R circ p' q' ε') (j : ℤ)
    (g : (ι' → Bool) → ExteriorAlgebra R (X → R) →ₗ[R] ExteriorAlgebra R (X → R))
    (hg : ∀ w, ∀ x ∈ pointPiece R (circ w) (ModCube.weight w) j,
      g w x ∈ pointPiece R (circ w) (ModCube.weight w) j ∧ g w (g w x) = x)
    (hcomm : ∀ w c, w c = false → ∀ x ∈ pointSpace R (circ w),
      g (update w c true) (((ε w c : ℤˣ) : ℤ) • pointEdge R circ p q w c x) =
        ((ε' w c : ℤˣ) : ℤ) • pointEdge R circ p' q' w c (g w x)) (d : ℤ) :
    Nonempty ((circleCube hP hs hε j).Homology d ≃ₗ[R] (circleCube hP' hs hε' j).Homology d) := by
  have := ModCube.nonempty_homologyEquiv_of_face (C := circleCube hP hs hε j)
    (C' := circleCube hP' hs hε' j) (N := (circleCube hP hs hε j).obj) (K := fun _ => ⊥)
    (fun _ => le_rfl) (ModCube.isStable_obj _) (fun _ => bot_le) (ModCube.RelAcyclic.refl _)
    (ModCube.RelAcyclic.refl _) id injective_id id injective_id (fun _ _ => rfl)
    (fun _ _ _ => rfl) 0 (fun w => (add_zero _).symm) (fun v hv => absurd ⟨v, rfl⟩ hv)
    (fun w c _ hc => absurd ⟨c, rfl⟩ hc) g (fun w x hx => (hg w x hx).1)
    (fun w y hy => ⟨g w y, (hg w y hy).1, (hg w y hy).2⟩)
    (fun w x hx => by
      refine ⟨fun h => ?_, fun h => by rw [(Submodule.mem_bot R).1 h, map_zero]⟩
      have e := (hg w x hx).2
      rw [h, map_zero] at e
      rw [← e]
      exact zero_mem _)
    (fun w c hc x hx => by
      show g (update w c true) ((((ε w c : ℤˣ) : ℤ) • pointEdge R circ p q w c) x) =
        (((ε' w c : ℤˣ) : ℤ) • pointEdge R circ p' q' w c) (g w x)
      rw [LinearMap.smul_apply, LinearMap.smul_apply]
      exact hcomm w c hc x (Submodule.mem_inf.1 hx).1)
    d
  rwa [add_zero] at this

variable (R) in
/-- A reflection at the crossings marked by `σ`: linear maps of the vectors at every state that
fix the differences on the circles, are involutions on the circles, agree on the coarser circles
along every edge, and act on the difference of two split circles by `-1` at the marked crossings
and by `1` at the others. -/
structure IsReflection (circ : ∀ s, X → Circ s) (p q : ι' → X) (σ : ι' → Bool)
    (L : (ι' → Bool) → (X → R) →ₗ[R] (X → R)) : Prop where
  fix : ∀ s x y, circ s x = circ s y → L s (pointDiff R x y) = pointDiff R x y
  invol : ∀ s v a, circleIndicator R (circ s) a (L s (L s v)) = circleIndicator R (circ s) a v
  merge : ∀ s c, s c = false → circ s (p c) ≠ circ s (q c) → ∀ v a,
    circleIndicator R (circ (update s c true)) a (L (update s c true) v) =
      circleIndicator R (circ (update s c true)) a (L s v)
  split : ∀ s c, s c = false → circ s (p c) = circ s (q c) → ∀ v a,
    circleIndicator R (circ s) a (L (update s c true) v) = circleIndicator R (circ s) a (L s v)
  diff : ∀ s c, s c = false → circ s (p c) = circ s (q c) → ∀ a,
    circleIndicator R (circ (update s c true)) a
        (L (update s c true) (pointDiff R (p c) (q c))) =
      ((if σ c then -1 else 1 : ℤ) : R) *
        circleIndicator R (circ (update s c true)) a (pointDiff R (p c) (q c))

/-- **Reflections change the signs of the merges at the marked crossings.** -/
theorem IsReflection.nonempty_homologyEquiv {σ : ι' → Bool}
    {L : (ι' → Bool) → (X → R) →ₗ[R] (X → R)} (hL : IsReflection R circ p q σ L)
    (hP : IsPointCube circ p q) (hs : ∀ s, Surjective (circ s)) (hε : IsOddSign R circ p q ε)
    (hε' : IsOddSign R circ p q ε')
    (hsign : ∀ s c, s c = false → ε' s c =
      ε s c * if σ c = true ∧ circ s (p c) ≠ circ s (q c) then -1 else 1) (d j : ℤ) :
    Nonempty ((circleCube hP hs hε j).Homology d ≃ₗ[R] (circleCube hP hs hε' j).Homology d) := by
  let η : (ι' → Bool) → ℤ := fun w => (-1) ^ (Finset.univ.filter fun c => σ c ∧ w c).card
  have hη : ∀ w, η w * η w = 1 := fun w => by simp [η, ← pow_add]
  have hη' : ∀ w c, w c = false → η (update w c true) = (if σ c then -1 else 1) * η w := by
    intro w c hc
    simp only [η]
    by_cases hσ : σ c = true
    · have e : (Finset.univ.filter fun x => σ x ∧ update w c true x) =
          insert c (Finset.univ.filter fun x => σ x ∧ w x) := by
        ext x
        by_cases hx : x = c
        · subst hx
          simp [hσ]
        · simp [hx]
      rw [e, Finset.card_insert_of_notMem (by simp [hc]), if_pos hσ, pow_succ']
    · have e : (Finset.univ.filter fun x => σ x ∧ update w c true x) =
          (Finset.univ.filter fun x => σ x ∧ w x) := by
        ext x
        by_cases hx : x = c
        · subst hx
          simp [hσ]
        · simp [hx]
      rw [e, if_neg hσ, one_mul]
  refine nonempty_homologyEquiv_of_involutions hP hP hs hε hε' j
    (fun w => η w • (map (L w)).toLinearMap) (fun w x hx => ⟨?_, ?_⟩) (fun w c hc x hx => ?_) d
  · exact zsmul_mem (map_mem_pointPiece (hL.fix w) hx) _
  · simp only [LinearMap.smul_apply, map_zsmul, smul_smul, hη, one_smul, AlgHom.toLinearMap_apply]
    have h := mul_map_eq_of_congr (L := L w ∘ₗ L w) (L' := LinearMap.id) (z := 1) (c := 1) (hs w)
      (fun a b h => by rw [LinearMap.comp_apply, hL.fix w a b h, hL.fix w a b h])
      (fun _ _ _ => rfl) (fun v => by rw [one_mul, mul_one, one_smul])
      (fun v ω hω => by
        rw [one_mul]
        exact ι_mul_eq_zero_of_circleIndicator (hs w)
          (fun a => by rw [map_sub, LinearMap.comp_apply, hL.invol, LinearMap.id_apply, sub_self])
          hω)
      (Submodule.mem_inf.1 hx).1
    rwa [one_mul, one_mul, ExteriorAlgebra.map_id, AlgHom.id_apply, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_apply] at h
  · set t := update w c true with ht
    set z := ι R (pointDiff R (p c) (q c)) with hz
    simp only [LinearMap.smul_apply, map_zsmul, smul_smul, AlgHom.toLinearMap_apply]
    have hzc : ∀ v, z * ι R v = (-1 : R) • (ι R v * z) := fun v => ι_mul_ι_eq_neg _ v
    by_cases he : circ w (p c) = circ w (q c)
    · -- a split
      have r := (hP w c hc).split he
      rw [pointEdge_of_eq he, pointEdge_of_eq he, hsign w c hc, if_neg fun h => h.2 he, mul_one,
        hη' w c hc]
      obtain ⟨ω₁, hω₁, rfl⟩ := (Refines.pointSpace_eq_map r).le hx
      simp only [LinearMap.mulLeft_apply, map_mul, ← hz]
      have hd : map (L w) z = z := by rw [hz, map_apply_ι, hL.fix w _ _ he]
      have h1 : z * map (L t) ω₁ = z * map (L w) ω₁ := mul_map_eq_of_congr (hs t) (hL.fix t)
        (fun a b h => hL.fix w a b (r.of_fine_eq h)) hzc (fun v ω hω => by
          rw [hz, ι_mul_ι_mul_swap,
            ι_mul_eq_zero_of_circleIndicator (hs w)
              (fun a => by rw [map_sub, hL.split w c hc he v a, sub_self])
              (Refines.ι_mul_mem r hω), neg_zero]) hω₁
      have hv : map (L t) z * map (L t) ω₁ = (if σ c then -1 else 1 : ℤ) • (z * map (L t) ω₁) := by
        have h0 := ι_mul_eq_zero_of_circleIndicator (v := L t (pointDiff R (p c) (q c)) -
            (if σ c then -1 else 1 : ℤ) • pointDiff R (p c) (q c)) (hs t) (fun a => by
          rw [map_sub, map_zsmul, zsmul_eq_mul, hL.diff w c hc he a, sub_self])
          (map_mem_pointSpace (hL.fix t) hω₁)
        rw [map_sub, map_zsmul, sub_mul, smul_mul_assoc, sub_eq_zero] at h0
        rwa [hz, map_apply_ι]
      rw [hd, hv, h1, smul_smul]
      congr 1
      split_ifs <;> ring
    · -- a merge
      have r := (hP w c hc).merge he
      rw [pointEdge_of_ne he, pointEdge_of_ne he, hsign w c hc, hη' w c hc]
      simp only [map_mul, ← hz]
      have hd : map (L t) z = z := by rw [hz, map_apply_ι, hL.fix t _ _ r.2.1]
      have h1 : z * map (L t) x = z * map (L w) x := mul_map_eq_of_congr (hs w)
        (fun a b h => hL.fix t a b (r.of_fine_eq h)) (hL.fix w) hzc (fun v ω hω => by
          rw [hz, ι_mul_ι_mul_swap,
            ι_mul_eq_zero_of_circleIndicator (hs t)
              (fun a => by rw [map_sub, hL.merge w c hc he v a, sub_self])
              (Refines.ι_mul_mem r hω), neg_zero]) hx
      rw [hd, h1]
      congr 1
      simp only [ne_eq, he, not_false_eq_true, and_true, Units.val_mul]
      split_ifs <;> simp 

end Cube

end KhovanovOdd
