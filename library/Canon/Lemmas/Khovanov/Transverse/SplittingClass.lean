/-
The map of homology induced by a splitting of two complexes.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Homology.PartialContraction
import Canon.Lemmas.Khovanov.Incidence
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Projection

/-!
# The map of homology induced by Lee's identification

Lee's proof of the invariance under the third move splits each of the two complexes into a first
part and two acyclic parts and identifies the first parts.  This file turns such data into an
isomorphism of the homology in each height and degree that sends the class of a cycle of the
first part to the class of its image.

## Main results

* `KhovanovB.exists_bracketProjection`: the part of a chain of one height and degree.
* `KhovanovB.exists_bracketHomologyEquiv_of_splitting`: the isomorphism of homology.
* `KhovanovB.exists_mem_first_of_splitting`: representatives in the first part.
-/

namespace KhovanovB

open Diagram

universe u

variable {R : Type u} [CommRing R]

section Generic

variable {C C' : Type*} [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']

/-- The projection onto a first part along an acyclic complement, both stable under the
differential and homogeneous: it is a chain map that keeps the pieces and moves a cycle of a
piece by the differential of an element of the piece before. -/
theorem exists_projection_of_splitting {d πZ πW : C →ₗ[R] C} {Z W A B : Submodule R C}
    (hAB : IsCompl A B) (hA : ∀ v ∈ A, d v ∈ A) (hB : ∀ v ∈ B, d v ∈ B)
    (hB' : ∀ v ∈ B, d v = 0 → ∃ w ∈ B, d w = v)
    (hπ : ∀ v, πZ (d v) = d (πW v)) (hZ : ∀ v, πZ v ∈ Z) (hW : ∀ v, πW v ∈ W)
    (hZ' : ∀ v ∈ Z, πZ v = v) (hW' : ∀ v ∈ W, πW v = v)
    (hZA : ∀ v ∈ A, πZ v ∈ A) (hWA : ∀ v ∈ A, πW v ∈ A)
    (hZB : ∀ v ∈ B, πZ v ∈ B) (hWB : ∀ v ∈ B, πW v ∈ B) :
    ∃ p : C →ₗ[R] C, (∀ v, p v ∈ A) ∧ (∀ v ∈ A, p v = v) ∧ (∀ v, p (d v) = d (p v)) ∧
      (∀ v ∈ Z, p v ∈ Z) ∧ (∀ v ∈ W, p v ∈ W) ∧
      ∀ v ∈ Z, d v = 0 → p v - v ∈ W.map d := by
  have hsub : ∀ v, v - A.projection B hAB v ∈ B := fun v =>
    (Submodule.projection_apply_eq_zero_iff hAB).1 (by
      rw [map_sub, Submodule.projection_apply_of_mem_left hAB
        (Submodule.projection_apply_mem hAB v), sub_self])
  have huniq : ∀ v a, a ∈ A → v - a ∈ B → A.projection B hAB v = a := fun v a ha hb => by
    have h := (Submodule.projection_apply_eq_zero_iff hAB).2 hb
    rwa [map_sub, Submodule.projection_apply_of_mem_left hAB ha, sub_eq_zero] at h
  have hmem : ∀ (π : C →ₗ[R] C) (M : Submodule R C), (∀ v, π v ∈ M) → (∀ v ∈ M, π v = v) →
      (∀ v ∈ A, π v ∈ A) → (∀ v ∈ B, π v ∈ B) → ∀ v ∈ M, A.projection B hAB v ∈ M := by
    intro π M hM hM' hMA hMB v hv
    have h := huniq v (π (A.projection B hAB v)) (hMA _ (Submodule.projection_apply_mem hAB v))
      (by
        have := hMB _ (hsub v)
        rwa [map_sub, hM' v hv] at this)
    rw [h]
    exact hM _
  refine ⟨A.projection B hAB, Submodule.projection_apply_mem hAB,
    fun v hv => Submodule.projection_apply_of_mem_left hAB hv,
    fun v => huniq _ _ (hA _ (Submodule.projection_apply_mem hAB v))
      (by rw [← map_sub]; exact hB _ (hsub v)),
    hmem πZ Z hZ hZ' hZA hZB, hmem πW W hW hW' hWA hWB, fun v hv hdv => ?_⟩
  have hd : d (v - A.projection B hAB v) = 0 := by
    have h0 : A.projection B hAB (d v) = 0 := by rw [hdv, map_zero]
    rw [huniq (d v) (d (A.projection B hAB v)) (hA _ (Submodule.projection_apply_mem hAB v))
      (by rw [← map_sub]; exact hB _ (hsub v))] at h0
    rw [map_sub, hdv, h0, sub_zero]
  obtain ⟨w, hw, hwe⟩ := hB' _ (hsub v) hd
  refine ⟨-πW w, Submodule.neg_mem _ (hW w), ?_⟩
  rw [map_neg, ← hπ, hwe, map_sub, hZ' v hv,
    hZ' _ (hmem πZ Z hZ hZ' hZA hZB v hv), neg_sub]

/-- Two complexes with homogeneous splittings and an isomorphism of their first parts that keeps
the pieces have isomorphic subquotients, by a map that sends the class of a cycle of the first
part to the class of its image. -/
theorem exists_subquotientEquiv_of_splitting {d πZ πW : C →ₗ[R] C} {d' πZ' πW' : C' →ₗ[R] C'}
    {Z W A B : Submodule R C} {Z' W' A' B' : Submodule R C'}
    (hAB : IsCompl A B) (hA : ∀ v ∈ A, d v ∈ A) (hB : ∀ v ∈ B, d v ∈ B)
    (hac : ∀ v ∈ B, d v = 0 → ∃ w ∈ B, d w = v)
    (hπ : ∀ v, πZ (d v) = d (πW v)) (hZ : ∀ v, πZ v ∈ Z) (hW : ∀ v, πW v ∈ W)
    (hZf : ∀ v ∈ Z, πZ v = v) (hWf : ∀ v ∈ W, πW v = v)
    (hZA : ∀ v ∈ A, πZ v ∈ A) (hWA : ∀ v ∈ A, πW v ∈ A)
    (hZB : ∀ v ∈ B, πZ v ∈ B) (hWB : ∀ v ∈ B, πW v ∈ B)
    (hAB' : IsCompl A' B') (hA' : ∀ v ∈ A', d' v ∈ A') (hB' : ∀ v ∈ B', d' v ∈ B')
    (hac' : ∀ v ∈ B', d' v = 0 → ∃ w ∈ B', d' w = v)
    (hπ' : ∀ v, πZ' (d' v) = d' (πW' v)) (hZ' : ∀ v, πZ' v ∈ Z') (hW' : ∀ v, πW' v ∈ W')
    (hZf' : ∀ v ∈ Z', πZ' v = v) (hWf' : ∀ v ∈ W', πW' v = v)
    (hZA' : ∀ v ∈ A', πZ' v ∈ A') (hWA' : ∀ v ∈ A', πW' v ∈ A')
    (hZB' : ∀ v ∈ B', πZ' v ∈ B') (hWB' : ∀ v ∈ B', πW' v ∈ B')
    (ρ : C →ₗ[R] C') (hρmap : A.map ρ = A') (hρinj : ∀ v ∈ A, ρ v = 0 → v = 0)
    (hρd : ∀ v ∈ A, ρ (d v) = d' (ρ v))
    (hρZ : ∀ v ∈ A, πZ' (ρ v) = ρ (πZ v)) (hρW : ∀ v ∈ A, πW' (ρ v) = ρ (πW v)) :
    ∃ e : (↥(LinearMap.ker d ⊓ Z) ⧸ (W.map d).comap (LinearMap.ker d ⊓ Z).subtype) ≃ₗ[R]
        (↥(LinearMap.ker d' ⊓ Z') ⧸ (W'.map d').comap (LinearMap.ker d' ⊓ Z').subtype),
      ∀ (z : ↥(LinearMap.ker d ⊓ Z)) (hz : ρ z.1 ∈ LinearMap.ker d' ⊓ Z'),
        z.1 ∈ A → e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨ρ z.1, hz⟩ := by
  obtain ⟨p, hpA, hp, hpd, hpZ, hpW, hph⟩ := exists_projection_of_splitting hAB hA hB hac hπ
    hZ hW hZf hWf hZA hWA hZB hWB
  obtain ⟨q, hqA, hq, hqd, hqZ, hqW, hqh⟩ := exists_projection_of_splitting hAB' hA' hB' hac' hπ'
    hZ' hW' hZf' hWf' hZA' hWA' hZB' hWB'
  have hbij : Function.Bijective (ρ.restrict (p := A) (q := A')
      fun v hv => hρmap ▸ Submodule.mem_map_of_mem hv) := by
    refine ⟨fun v v' h => Subtype.ext (sub_eq_zero.1 (hρinj _ (A.sub_mem v.2 v'.2) ?_)),
      fun y => ?_⟩
    · rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    · obtain ⟨v, hv, hvy⟩ := hρmap.ge y.2
      exact ⟨⟨v, hv⟩, Subtype.ext hvy⟩
  set E := LinearEquiv.ofBijective _ hbij with hE
  set g : C' →ₗ[R] C := A.subtype ∘ₗ E.symm.toLinearMap ∘ₗ
    q.codRestrict A' hqA with hg
  have hgA : ∀ y, g y ∈ A := fun y => (E.symm _).2
  have hρg : ∀ y, ρ (g y) = q y := fun y =>
    congrArg Subtype.val (E.apply_symm_apply (q.codRestrict A' hqA y))
  have hg' : ∀ y a, a ∈ A → ρ a = q y → g y = a := fun y a ha h =>
    sub_eq_zero.1 (hρinj _ (A.sub_mem (hgA y) ha) (by rw [map_sub, hρg, h, sub_self]))
  have hfd : ∀ v, (ρ ∘ₗ p) (d v) = d' ((ρ ∘ₗ p) v) := fun v => by
    simp only [LinearMap.comp_apply, hpd, hρd _ (hpA v)]
  have hgd : ∀ y, g (d' y) = d (g y) := fun y =>
    hg' _ _ (hA _ (hgA y)) (by rw [hρd _ (hgA y), hρg, hqd])
  have hfM : ∀ (π : C →ₗ[R] C) (π' : C' →ₗ[R] C') (M : Submodule R C) (M' : Submodule R C'),
      (∀ v, π' v ∈ M') → (∀ v ∈ M, π v = v) → (∀ v ∈ A, π' (ρ v) = ρ (π v)) →
      (∀ v ∈ M, p v ∈ M) → ∀ v ∈ M, (ρ ∘ₗ p) v ∈ M' := fun π π' M M' h1 h2 h3 h4 v hv => by
    rw [LinearMap.comp_apply, ← h2 _ (h4 v hv), ← h3 _ (hpA v)]
    exact h1 _
  have hgM : ∀ (π : C →ₗ[R] C) (π' : C' →ₗ[R] C') (M : Submodule R C) (M' : Submodule R C'),
      (∀ v, π v ∈ M) → (∀ v ∈ M', π' v = v) → (∀ v ∈ A, π' (ρ v) = ρ (π v)) →
      (∀ v ∈ A, π v ∈ A) → (∀ v ∈ M', q v ∈ M') → ∀ y ∈ M', g y ∈ M :=
    fun π π' M M' h1 h2 h3 h4 h5 y hy => by
      rw [hg' y (π (g y)) (h4 _ (hgA y)) (by rw [← h3 _ (hgA y), hρg, h2 _ (h5 y hy)])]
      exact h1 _
  refine ⟨PartialContraction.subquotientEquiv d d' Z W Z' W' (ρ ∘ₗ p) g hfd hgd
    (hfM πZ πZ' Z Z' hZ' hZf hρZ hpZ) (hfM πW πW' W W' hW' hWf hρW hpW)
    (hgM πZ πZ' Z Z' hZ hZf' hρZ hZA hqZ) (hgM πW πW' W W' hW hWf' hρW hWA hqW)
    (fun v hv hdv => ?_) (fun y hy hdy => ?_), fun z hz hzA => ?_⟩
  · show g (ρ (p v)) - v ∈ W.map d
    rw [hg' (ρ (p v)) (p v) (hpA v)
      (hq _ (hρmap ▸ Submodule.mem_map_of_mem (hpA v))).symm]
    exact hph v hv hdv
  · show ρ (p (g y)) - y ∈ W'.map d'
    rw [hp _ (hgA y), hρg]
    exact hqh y hy hdy
  · exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg ρ (hp _ hzA)))

end Generic

section Bracket

variable {D D' : PD}

/-- The part of height `i` and degree `j` of a chain, as a projection that commutes with the
differential up to the shift of the height and keeps every homogeneous submodule. -/
theorem exists_bracketProjection (R : Type u) [CommRing R] (D : PD) :
    ∃ π : ℤ → ℤ → ((EnhancedState D → R) →ₗ[R] (EnhancedState D → R)),
      (∀ i j v, π i j v ∈ bracketPiece R D i j) ∧
      (∀ i j, ∀ v ∈ bracketPiece R D i j, π i j v = v) ∧
      (∀ i j i' j', (i', j') ≠ (i, j) → ∀ v ∈ bracketPiece R D i' j', π i j v = 0) ∧
      ∀ i j v, π i j (differential R D v) = differential R D (π (i - 1) j v) := by
  refine ⟨fun i j => LinearMap.pi fun x => if x.height = i ∧ x.qDegree = j then
    LinearMap.proj x else 0, fun i j v x hx => ?_, fun i j v hv => ?_,
    fun i j i' j' hne v hv => ?_, fun i j v => ?_⟩
  · by_contra h
    simp [h] at hx
  · funext x
    by_cases h : x.height = i ∧ x.qDegree = j
    · simp [h]
    · simp only [LinearMap.pi_apply, if_neg h, LinearMap.zero_apply]
      exact (Eq.symm (by_contra fun h0 => h (hv x h0)))
  · funext x
    by_cases h : x.height = i ∧ x.qDegree = j
    · simp only [LinearMap.pi_apply, if_pos h, LinearMap.proj_apply, Pi.zero_apply]
      by_contra h0
      obtain ⟨h1, h2⟩ := hv x h0
      exact hne (Prod.ext (h1.symm.trans h.1) (h2.symm.trans h.2))
    · simp [h]
  · funext y
    simp only [LinearMap.pi_apply, differential_apply]
    by_cases h : y.height = i ∧ y.qDegree = j
    · rw [if_pos h, LinearMap.proj_apply, differential_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : incidence D x y = 0
      · simp [h0]
      · obtain ⟨h1, h2⟩ := incidence_ne_zero D.isPlanar h0
        rw [if_pos ⟨by omega, h2 ▸ h.2⟩, LinearMap.proj_apply]
    · rw [if_neg h, LinearMap.zero_apply]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      by_cases h0 : incidence D x y = 0
      · simp [h0]
      · obtain ⟨h1, h2⟩ := incidence_ne_zero D.isPlanar h0
        rw [if_neg fun hx => h ⟨by omega, h2.trans hx.2⟩, LinearMap.zero_apply, zero_mul]

/-- A homogeneous submodule is kept by the projection to a height and degree. -/
theorem projection_mem_of_eq_iSup {π : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R)}
    {i j : ℤ} (h1 : ∀ v ∈ bracketPiece R D i j, π v = v)
    (h2 : ∀ i' j', (i', j') ≠ (i, j) → ∀ v ∈ bracketPiece R D i' j', π v = 0)
    {M : Submodule R (EnhancedState D → R)}
    (hM : M = ⨆ p : ℤ × ℤ, M ⊓ bracketPiece R D p.1 p.2) :
    ∀ v ∈ M, π v ∈ M := by
  intro v hv
  rw [hM] at hv
  refine Submodule.iSup_induction _ (motive := fun v => π v ∈ M) hv (fun p v hv => ?_) ?_ ?_
  · by_cases hp : (p.1, p.2) = (i, j)
    · obtain ⟨h3, h4⟩ := Prod.mk.inj hp
      rw [h1 v (h3 ▸ h4 ▸ hv.2)]
      exact hv.1
    · rw [h2 _ _ hp v hv.2]
      exact M.zero_mem
  · simp
  · intro a b ha hb
    rw [map_add]
    exact M.add_mem ha hb

/-- The two acyclic parts of a splitting into three parts form an acyclic complement of the
first. -/
theorem isCompl_sup_of_isInternal {d : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R)}
    {X : Fin 3 → Submodule R (EnhancedState D → R)} (hint : DirectSum.IsInternal X)
    (hd : ∀ k, X k ≤ (X k).comap d) (hac : ∀ k, k ≠ 0 → ∀ v ∈ X k, d v = 0 → ∃ w ∈ X k, d w = v) :
    IsCompl (X 0) (X 1 ⊔ X 2) ∧ (∀ v ∈ X 1 ⊔ X 2, d v ∈ X 1 ⊔ X 2) ∧
      ∀ v ∈ X 1 ⊔ X 2, d v = 0 → ∃ w ∈ X 1 ⊔ X 2, d w = v := by
  obtain ⟨hind, htop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top X).1 hint
  have hd12 : Disjoint (X 1) (X 2) := hind.pairwiseDisjoint (by decide)
  refine ⟨⟨(hind 0).mono_right (sup_le (le_iSup₂_of_le 1 (by decide) le_rfl)
      (le_iSup₂_of_le 2 (by decide) le_rfl)), codisjoint_iff.2 (eq_top_iff.2 ?_)⟩,
    fun v hv => ?_, fun v hv hdv => ?_⟩
  · rw [← htop]
    refine iSup_le fun k => ?_
    fin_cases k
    · exact le_sup_left
    · exact le_sup_left.trans le_sup_right
    · exact le_sup_right.trans le_sup_right
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hd 1 ha) (hd 2 hb)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add] at hdv
    have ha0 : d a = 0 := (Submodule.disjoint_def.1 hd12) _ (hd 1 ha) (by
      rw [eq_neg_of_add_eq_zero_left hdv]
      exact (X 2).neg_mem (hd 2 hb))
    rw [ha0, zero_add] at hdv
    obtain ⟨a', ha', rfl⟩ := hac 1 (by decide) a ha ha0
    obtain ⟨b', hb', rfl⟩ := hac 2 (by decide) b hb hdv
    exact ⟨a' + b', Submodule.add_mem_sup ha' hb', map_add d a' b'⟩

/-- **The map of homology of a third move.**  Two complexes of brackets, each split into a first
part and two acyclic parts, all homogeneous, whose first parts are identified by a chain map that
keeps height and degree, have isomorphic homology in each height and degree, by a map that sends
the class of a cycle of the first part to the class of its image. -/
theorem exists_bracketHomologyEquiv_of_splitting
    {X : Fin 3 → Submodule R (EnhancedState D → R)}
    {Y : Fin 3 → Submodule R (EnhancedState D' → R)}
    (hX : ∀ k, X k ≤ (X k).comap (differential R D) ∧
      X k = ⨆ p : ℤ × ℤ, X k ⊓ bracketPiece R D p.1 p.2)
    (hY : ∀ k, Y k ≤ (Y k).comap (differential R D') ∧
      Y k = ⨆ p : ℤ × ℤ, Y k ⊓ bracketPiece R D' p.1 p.2)
    (hXi : DirectSum.IsInternal X) (hYi : DirectSum.IsInternal Y)
    (hXa : ∀ k, k ≠ 0 → ∀ v ∈ X k, differential R D v = 0 → ∃ w ∈ X k, differential R D w = v)
    (hYa : ∀ k, k ≠ 0 → ∀ v ∈ Y k, differential R D' v = 0 → ∃ w ∈ Y k, differential R D' w = v)
    (ρ : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)) (hmap : (X 0).map ρ = Y 0)
    (hinj : ∀ v ∈ X 0, ρ v = 0 → v = 0)
    (hdeg : ∀ i j : ℤ, ∀ v ∈ X 0 ⊓ bracketPiece R D i j, ρ v ∈ bracketPiece R D' i j)
    (hcomm : ∀ v ∈ X 0, ρ (differential R D v) = differential R D' (ρ v)) (i j : ℤ) :
    ∃ e : bracketHomology R D i j ≃ₗ[R] bracketHomology R D' i j,
      ∀ (z : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D i j))
        (hz : ρ z.1 ∈ LinearMap.ker (differential R D') ⊓ bracketPiece R D' i j),
        z.1 ∈ X 0 → e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨ρ z.1, hz⟩ := by
  obtain ⟨π, p1, p2, p3, p4⟩ := exists_bracketProjection R D
  obtain ⟨π', q1, q2, q3, q4⟩ := exists_bracketProjection R D'
  obtain ⟨hAB, hB, hac⟩ := isCompl_sup_of_isInternal hXi (fun k => (hX k).1) hXa
  obtain ⟨hAB', hB', hac'⟩ := isCompl_sup_of_isInternal hYi (fun k => (hY k).1) hYa
  have hπ : ∀ i j k, ∀ v ∈ X k, π i j v ∈ X k := fun i j k =>
    projection_mem_of_eq_iSup (p2 i j) (p3 i j) (hX k).2
  have hπ' : ∀ i j k, ∀ v ∈ Y k, π' i j v ∈ Y k := fun i j k =>
    projection_mem_of_eq_iSup (q2 i j) (q3 i j) (hY k).2
  have hsup : ∀ i j, ∀ v ∈ X 1 ⊔ X 2, π i j v ∈ X 1 ⊔ X 2 := fun i j v hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hπ i j 1 a ha) (hπ i j 2 b hb)
  have hsup' : ∀ i j, ∀ v ∈ Y 1 ⊔ Y 2, π' i j v ∈ Y 1 ⊔ Y 2 := fun i j v hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hπ' i j 1 a ha) (hπ' i j 2 b hb)
  have hρπ : ∀ i j, ∀ v ∈ X 0, π' i j (ρ v) = ρ (π i j v) := by
    intro i j v hv
    rw [(hX 0).2] at hv
    refine Submodule.iSup_induction _ (motive := fun v => π' i j (ρ v) = ρ (π i j v)) hv
      (fun p v hv => ?_) (by simp) fun a b ha hb => by simp [map_add, ha, hb]
    by_cases hp : (p.1, p.2) = (i, j)
    · obtain ⟨h3, h4⟩ := Prod.mk.inj hp
      subst h3 h4
      rw [p2 _ _ v hv.2, q2 _ _ _ (hdeg _ _ v hv)]
    · rw [p3 i j _ _ hp v hv.2, q3 i j _ _ hp _ (hdeg _ _ v hv), map_zero]
  exact exists_subquotientEquiv_of_splitting hAB (hX 0).1 hB hac (p4 i j) (p1 i j)
    (p1 (i - 1) j) (p2 i j) (p2 (i - 1) j) (hπ i j 0) (hπ (i - 1) j 0) (hsup i j) (hsup (i - 1) j)
    hAB' (hY 0).1 hB' hac' (q4 i j) (q1 i j) (q1 (i - 1) j) (q2 i j) (q2 (i - 1) j) (hπ' i j 0)
    (hπ' (i - 1) j 0) (hsup' i j) (hsup' (i - 1) j) ρ hmap hinj hcomm (hρπ i j) (hρπ (i - 1) j)

/-- A class of the bracket's homology has a representative in the first part of a splitting. -/
theorem exists_mem_first_of_splitting {X : Fin 3 → Submodule R (EnhancedState D → R)}
    (hX : ∀ k, X k ≤ (X k).comap (differential R D) ∧
      X k = ⨆ p : ℤ × ℤ, X k ⊓ bracketPiece R D p.1 p.2)
    (hXi : DirectSum.IsInternal X)
    (hXa : ∀ k, k ≠ 0 → ∀ v ∈ X k, differential R D v = 0 → ∃ w ∈ X k, differential R D w = v)
    {i j : ℤ} (z : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D i j)) :
    ∃ z₀ : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D i j), z₀.1 ∈ X 0 ∧
      (Submodule.Quotient.mk z₀ : bracketHomology R D i j) = Submodule.Quotient.mk z := by
  obtain ⟨π, p1, p2, p3, p4⟩ := exists_bracketProjection R D
  obtain ⟨hAB, hB, hac⟩ := isCompl_sup_of_isInternal hXi (fun k => (hX k).1) hXa
  have hπ : ∀ i j k, ∀ v ∈ X k, π i j v ∈ X k := fun i j k =>
    projection_mem_of_eq_iSup (p2 i j) (p3 i j) (hX k).2
  have hsup : ∀ i j, ∀ v ∈ X 1 ⊔ X 2, π i j v ∈ X 1 ⊔ X 2 := fun i j v hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hπ i j 1 a ha) (hπ i j 2 b hb)
  obtain ⟨p, hpA, -, hpd, hpZ, -, hph⟩ := exists_projection_of_splitting hAB (hX 0).1 hB hac
    (p4 i j) (p1 i j) (p1 (i - 1) j) (p2 i j) (p2 (i - 1) j) (hπ i j 0) (hπ (i - 1) j 0)
    (hsup i j) (hsup (i - 1) j)
  have hd : differential R D z.1 = 0 := LinearMap.mem_ker.1 z.2.1
  refine ⟨⟨p z.1, LinearMap.mem_ker.2 ?_, hpZ _ z.2.2⟩, hpA _,
    (Submodule.Quotient.eq _).2 (hph _ z.2.2 hd)⟩
  rw [← hpd, hd, map_zero]

end Bracket

end KhovanovB
