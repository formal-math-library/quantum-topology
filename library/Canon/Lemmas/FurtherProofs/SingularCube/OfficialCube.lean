/-
Cubes of groups that are isomorphic to a complex, and the signs of their first page.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Anticommute
import Canon.Lemmas.FurtherProofs.SingularCube.EdgeSigns
import Canon.Lemmas.FurtherProofs.SingularCube.SignsOfPairs

/-!
# Cubes of groups isomorphic to a complex

Let the groups at the vertices of a cube be isomorphic to those of a complex, so that the maps
correspond up to the signs of the cube.  Then the cube is a complex with the same homology, and its
edges have the same maps in homology up to the signs of the edges.  These signs make the squares
commute, so in a cube of resolutions they can be moved into the isomorphisms at the vertices.

## Main results

* `FurtherProofs.SingularCube.isComplexOn_of_equiv`: the complex.
* `FurtherProofs.SingularCube.nonempty_homology_equiv_of_equiv`: its homology.
* `FurtherProofs.SingularCube.exists_equiv_forall_edge`: the edges in homology.
* `FurtherProofs.SingularCube.exists_forall_eq_edgeMap_of_anticommute`: the signs of the edges.
-/

open Diagram KhovanovB SingularInstanton Function Finset GaugeAnalysis CubePages

noncomputable section

namespace FurtherProofs.SingularCube

section Homology

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {D₁ : A →+ A} {D₀ : B →+ B}

/-- An isomorphism of complexes is an isomorphism in homology. -/
theorem exists_equiv_eq_inducedHom (c : A ≃+ B) (hc : IsChainHom D₁ D₀ c.toAddMonoidHom) :
    ∃ e : homologyOfBoundary D₁ ≃+ homologyOfBoundary D₀,
      ∀ x, e x = inducedHom D₁ D₀ c.toAddMonoidHom x := by
  have hc' : IsChainHom D₀ D₁ c.symm.toAddMonoidHom := fun b => c.injective <|
    (hc (c.symm b)).symm.trans <| (congrArg D₀ (c.apply_symm_apply b)).trans
      (c.apply_symm_apply _).symm
  refine ⟨{ inducedHom D₁ D₀ c.toAddMonoidHom with
    invFun := inducedHom D₀ D₁ c.symm.toAddMonoidHom
    left_inv := fun x => ?_
    right_inv := fun y => ?_ }, fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := classOf_surjective D₁ x
    exact (congrArg _ (inducedHom_classOf hc a)).trans <| (inducedHom_classOf hc' _).trans <|
      congrArg (classOf D₁) (Subtype.ext (c.symm_apply_apply a.1))
  · obtain ⟨b, rfl⟩ := classOf_surjective D₀ y
    exact (congrArg _ (inducedHom_classOf hc' b)).trans <| (inducedHom_classOf hc _).trans <|
      congrArg (classOf D₀) (Subtype.ext (c.apply_symm_apply b.1))

/-- Composites of maps of complexes. -/
theorem inducedHom_comp {C : Type} [AddCommGroup C] {D : C →+ C} {f : A →+ B} {g : B →+ C}
    (hf : IsChainHom D₁ D₀ f) (hg : IsChainHom D₀ D g) (x : homologyOfBoundary D₁) :
    inducedHom D₁ D (g.comp f) x = inducedHom D₀ D g (inducedHom D₁ D₀ f x) := by
  have h : IsChainHom D₁ D (g.comp f) := fun c => (hg (f c)).trans (congrArg g (hf c))
  obtain ⟨a, rfl⟩ := classOf_surjective D₁ x
  rw [inducedHom_classOf h, inducedHom_classOf hf, inducedHom_classOf hg]
  rfl

end Homology

section Equiv

variable {V : Type*} {M' M : V → Type*} [∀ v, AddCommGroup (M' v)] [∀ v, AddCommGroup (M v)]
  {g : ∀ v w, M' v →+ M' w} {f : ∀ v w, M v →+ M w} {S : Finset V} (c : ∀ v, M' v ≃+ M v)
  (h : ∀ v w x, c w (g v w x) = f v w (c v x))
include h

/-- Groups and maps that are isomorphic to a complex are a complex. -/
theorem isComplexOn_of_equiv (hc : IsComplexOn f S) : IsComplexOn g S :=
  fun v hv w hw x => (c w).injective <| by
    rw [map_sum, map_zero, ← hc v hv w hw (c v x)]
    exact sum_congr rfl fun u _ => by rw [h, h]

/-- Isomorphic groups and maps have the same homology. -/
theorem nonempty_homology_equiv_of_equiv : Nonempty (Homology g S ≃+ Homology f S) := by
  let E := AddEquiv.piCongrRight c
  have ht (x : ∀ v, M' v) (w : V) : total f S (E x) w = c w (total g S x w) := by
    rw [total, total, map_sum]
    exact sum_congr rfl fun v _ => (h v w _).symm
  have h1 (x : ∀ v, M' v) : x ∈ cycles g S ↔ E x ∈ cycles f S :=
    and_congr (forall₂_congr fun v _ => (c v).map_eq_zero_iff.symm)
      (forall₂_congr fun w _ => by rw [ht, (c w).map_eq_zero_iff])
  have h2 (x : ∀ v, M' v) : x ∈ boundaries g S ↔ E x ∈ boundaries f S :=
    and_congr (forall₂_congr fun v _ => (c v).map_eq_zero_iff.symm) <| Iff.symm <|
      E.surjective.exists.trans <| exists_congr fun z => forall₂_congr fun w _ => by
        rw [ht]
        exact (c w).injective.eq_iff
  let r : cycles g S ≃+ cycles f S :=
    { E.toEquiv.subtypeEquiv h1 with map_add' := fun x y => Subtype.ext (map_add E x.1 y.1) }
  refine ⟨QuotientAddGroup.congr _ _ r (AddSubgroup.ext fun y => ?_)⟩
  obtain ⟨x, rfl⟩ := r.surjective y
  exact (AddSubgroup.mem_map_iff_mem r.injective).trans (h2 x.1)

end Equiv

section Official

variable {N : ℕ} {M' M : (Fin N → Fin 2) → Type} [∀ v, AddCommGroup (M' v)]
  [∀ v, AddCommGroup (M v)] {D' : ∀ v, M' v →+ M' v} {D : ∀ v, M v →+ M v}
  {m : ∀ v u : Fin N → Fin 2, u < v → M' v →+ M' u} {f : ∀ v w, M v →+ M w}
  {ε : (Fin N → Fin 2) → (Fin N → Fin 2) → ℤ} (c : ∀ v, M' v ≃+ M v)

/-- The sign of an edge is that of the cube and the orientation of the times. -/
theorem mul_eq_pairSign (hε : IsMetricOrientation ε) {u : Fin N → Fin 2} {i : Fin N}
    (hi : u i = 0) :
    (-1 : ℤ) ^ cubeExponent (update u i 1) u * ε (update u i 1) u =
      pairSign (update u i 1) u := by
  rw [hε.1 u i hi, ← isMetricOrientation_sum.1 u i hi, pairSign, mul_comm, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

variable (hε : IsMetricOrientation ε)
  (hm : ∀ v u x, c u (signedMap D' (fun v u h => ε v u • m v u h) v u x) = f v u (c v x))
  (hD : ∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D v) (hf : ∀ v w, ¬w ≤ v → f v w = 0)
  (hc : IsComplexOn f univ)
include hε hm hD hf hc

/-- **The maps in homology of isomorphic cubes**, up to the signs of the edges. -/
theorem exists_equiv_forall_edge :
    ∃ e : ∀ v, homologyOfBoundary (D' v) ≃+ homologyOfBoundary (D v),
      ∀ (u : Fin N → Fin 2) (i : Fin N) (hi : u i = 0) x,
        e u (inducedHom _ _ (m (update u i 1) u (lt_update hi)) x) =
          (pairSign (update u i 1) u : ℤ) • homMap D f (update u i 1) u (e _ x) := by
  have h0 (v) : IsChainHom (D' v) (D v) (c v).toAddMonoidHom := fun x => by
    have h1 := hm v v x
    rw [signedMap_self, hD, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, map_zsmul] at h1
    rcases neg_one_pow_eq_or ℤ (∑ k, (v k : ℕ)) with h2 | h2 <;>
      simpa [h2] using h1.symm
  have h1 {u : Fin N → Fin 2} {i : Fin N} (hi : u i = 0) (x) :
      c u (m (update u i 1) u (lt_update hi) x) =
        (pairSign (update u i 1) u : ℤ) • f (update u i 1) u (c _ x) := by
    rw [← hm, signedMap_of_lt (lt_update hi), smul_smul, mul_eq_pairSign hε hi,
      AddMonoidHom.smul_apply, map_zsmul, smul_smul, Int.units_coe_mul_self, one_smul]
  have h2 {u : Fin N → Fin 2} {i : Fin N} (hi : u i = 0) :
      IsChainHom (D' (update u i 1)) (D' u) (m (update u i 1) u (lt_update hi)) := fun x =>
    (c u).injective <| by
      have h3 := isChainHom_edge hD hf hc hi (c _ x)
      have h4 := h0 u (m (update u i 1) u (lt_update hi) x)
      have h5 := h0 (update u i 1) x
      simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at h4 h5
      rw [← h4, h1 hi, map_zsmul, h3, h5, h1 hi]
  choose e he using fun v => exists_equiv_eq_inducedHom (c v) (h0 v)
  refine ⟨e, fun u i hi x => ?_⟩
  have h3 := isChainHom_edge hD hf hc hi
  rw [he, he, ← inducedHom_comp (h2 hi) (h0 u), ← inducedHom_comp (h0 _) h3,
    ← inducedHom_smul (f := (f (update u i 1) u).comp (c _).toAddMonoidHom)
      fun x => (h3 _).trans (congrArg _ (h0 _ x))]
  exact congrArg (fun g => inducedHom _ _ g x) (AddMonoidHom.ext fun x => h1 hi x)

end Official

section Page

variable {P : PD} {M : (Fin P.numCrossings → Fin 2) → Type} [∀ v, AddCommGroup (M v)]

/-- **The signs of the edges can be moved into the isomorphisms at the vertices**, if the squares
anticommute and the maps get the signs of the cube. -/
theorem exists_forall_eq_edgeMap_of_anticommute
    (F : ∀ v u : Fin P.numCrossings → Fin 2, M v →+ M u)
    (hF : ∀ (w u : Fin P.numCrossings → Fin 2) (i j : Fin P.numCrossings), i ≠ j → u i = 0 →
      u j = 0 → w = update (update u i 1) j 1 → ∀ x : M w,
        F (update u i 1) u (F w (update u i 1) x) + F (update u j 1) u (F w (update u j 1) x) = 0)
    (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v)
    (hφ : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 →
      ∃ ε : ℤˣ, ∀ g, F (update u i 1) u (φ _ g) = (ε : ℤ) • φ u (edgeMap _ u i g)) :
    ∃ φ' : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ M v,
      (∀ v, ∃ ε : ℤˣ, ∀ g, φ' v g = (ε : ℤ) • φ v g) ∧ ∀ u i, u i = 0 → ∀ g,
        (pairSign (update u i 1) u : ℤ) • F (update u i 1) u (φ' _ g) = φ' u (edgeMap _ u i g) :=
  exists_forall_eq_edgeMap_of_squares (fun v u => (pairSign v u : ℤ) • F v u)
    (fun w u i j hij hi hj hw x => by
      have h := congrArg Units.val (pairSign_square hij hi hj hw)
      simp only [AddMonoidHom.smul_apply, map_zsmul, smul_smul]
      rw [← Units.val_mul, ← Units.val_mul, mul_comm, mul_comm (pairSign w (update u j 1)),
        h, Units.val_neg, neg_smul, eq_neg_of_add_eq_zero_left (hF w u i j hij hi hj hw x),
        smul_neg, neg_neg]) φ fun u i hi => by
      obtain ⟨ε, hε⟩ := hφ u i hi
      exact ⟨pairSign (update u i 1) u * ε, fun g => by
        rw [AddMonoidHom.smul_apply, hε, smul_smul, Units.val_mul]⟩

end Page

end FurtherProofs.SingularCube
