import Canon.Lemmas.LambdaLattice.Basic

/-!
# Compatible families of isomorphisms between the algebras of two λ-lattices

A family of `*`-isomorphisms `A i j ≃ B i j` between the algebras of two λ-lattices that is
compatible with the inclusions and matches the Jones projections glues to one star-algebra
isomorphism of the unions, because every element of the union lies in some `A 0 n`. The glued
isomorphism carries the first lattice to the second, so that it also preserves the traces and
the conditional expectations: the trace need not be asked of the family.

* `LambdaLattice.Family L L'`: such families.
* `LambdaLattice.Family.toStarAlgEquiv`: the glued isomorphism of the unions.
* `LambdaLattice.Family.tr_map`: each map of a family preserves the trace.
* `LambdaLattice.Family.ofStarAlgEquiv`: the family of restrictions of an isomorphism of the
  unions.
* `LambdaLattice.Family.refl`, `symm`, `trans`: families form a groupoid.
-/

namespace LambdaLattice

variable {𝔄 𝔅 ℭ : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ] [StarModule ℂ ℭ]

/-- Two elements of the union of a λ-lattice lie in a common algebra `A 0 n`. -/
theorem exists_mem_alg_zero_pair (L : LambdaLattice 𝔄) (x y : 𝔄) :
    ∃ n, x ∈ L.alg 0 n ∧ y ∈ L.alg 0 n := by
  obtain ⟨m, hm⟩ := L.exists_mem_alg x
  obtain ⟨n, hn⟩ := L.exists_mem_alg y
  exact ⟨max m n, L.alg_mono 0 m 0 _ le_rfl (le_max_left m n) hm,
    L.alg_mono 0 n 0 _ le_rfl (le_max_right m n) hn⟩

/-- A family of `*`-isomorphisms of the algebras `A i j` of the λ-lattice `L` onto the algebras
with the same indices of `L'`, compatible with the inclusions, that carries each Jones
projection of `L` to the Jones projection with the same index of `L'`. -/
structure Family (L : LambdaLattice 𝔄) (L' : LambdaLattice 𝔅) where
  /-- The isomorphism of `A i j` onto `B i j`. -/
  map : ∀ i j, L.alg i j ≃⋆ₐ[ℂ] L'.alg i j
  /-- For `k ≤ i` and `j ≤ l` the map of `A k l` restricts on `A i j` to the map of `A i j`. -/
  map_of_le : ∀ i j k l (hki : k ≤ i) (hjl : j ≤ l) (x : L.alg i j),
    (map k l ⟨x, L.alg_mono i j k l hki hjl x.2⟩ : 𝔅) = map i j x
  /-- Jones projections go to Jones projections. -/
  map_e : ∀ n i j (h : L.e n ∈ L.alg i j), 1 ≤ n → (map i j ⟨L.e n, h⟩ : 𝔅) = L'.e n

namespace Family

variable {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {L'' : LambdaLattice ℭ}

/-- Two families with the same maps are equal. -/
theorem ext_map {F G : Family L L'} (h : ∀ i j, F.map i j = G.map i j) : F = G := by
  cases F
  cases G
  congr
  funext i j
  exact h i j

/-- The map of the unions attached to a family: `x` goes to its image under `map 0 n`, for an
`n` with `x ∈ A 0 n`. -/
noncomputable def glue (F : Family L L') (x : 𝔄) : 𝔅 :=
  F.map 0 (Classical.choose (L.exists_mem_alg x))
    ⟨x, Classical.choose_spec (L.exists_mem_alg x)⟩

/-- The glued map is given on `A i j` by `map i j`. -/
theorem glue_eq (F : Family L L') {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) :
    F.glue x = F.map i j ⟨x, hx⟩ := by
  have hxm : x ∈ L.alg 0 (Classical.choose (L.exists_mem_alg x)) :=
    Classical.choose_spec (L.exists_mem_alg x)
  have h₁ := F.map_of_le 0 _ 0 (max (Classical.choose (L.exists_mem_alg x)) j) le_rfl
    (le_max_left _ j) ⟨x, hxm⟩
  have h₂ := F.map_of_le i j 0 (max (Classical.choose (L.exists_mem_alg x)) j) (Nat.zero_le i)
    (le_max_right _ j) ⟨x, hx⟩
  exact h₁.symm.trans h₂

/-- The glued map carries `A i j` into `B i j`. -/
theorem glue_mem (F : Family L L') {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) :
    F.glue x ∈ L'.alg i j := by
  rw [F.glue_eq hx]
  exact (F.map i j ⟨x, hx⟩).2

/-- The glued map is multiplicative. -/
theorem glue_mul (F : Family L L') (x y : 𝔄) : F.glue (x * y) = F.glue x * F.glue y := by
  obtain ⟨n, hx, hy⟩ := L.exists_mem_alg_zero_pair x y
  rw [F.glue_eq (mul_mem hx hy), F.glue_eq hx, F.glue_eq hy]
  exact congrArg Subtype.val (map_mul (F.map 0 n) ⟨x, hx⟩ ⟨y, hy⟩)

/-- The glued map is additive. -/
theorem glue_add (F : Family L L') (x y : 𝔄) : F.glue (x + y) = F.glue x + F.glue y := by
  obtain ⟨n, hx, hy⟩ := L.exists_mem_alg_zero_pair x y
  rw [F.glue_eq (add_mem hx hy), F.glue_eq hx, F.glue_eq hy]
  exact congrArg Subtype.val (map_add (F.map 0 n) ⟨x, hx⟩ ⟨y, hy⟩)

/-- The glued map commutes with the star. -/
theorem glue_star (F : Family L L') (x : 𝔄) : F.glue (star x) = star (F.glue x) := by
  obtain ⟨n, hx⟩ := L.exists_mem_alg x
  rw [F.glue_eq (star_mem hx), F.glue_eq hx]
  exact congrArg Subtype.val (map_star (F.map 0 n) ⟨x, hx⟩)

/-- The glued map is linear. -/
theorem glue_smul (F : Family L L') (c : ℂ) (x : 𝔄) : F.glue (c • x) = c • F.glue x := by
  obtain ⟨n, hx⟩ := L.exists_mem_alg x
  rw [F.glue_eq ((L.alg 0 n).smul_mem hx c), F.glue_eq hx]
  exact congrArg Subtype.val (map_smul (F.map 0 n) c ⟨x, hx⟩)

/-- The glued map carries the Jones projections to the Jones projections. -/
theorem glue_e (F : Family L L') (n : ℕ) : F.glue (L.e n) = L'.e n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [L.e_zero, L'.e_zero, F.glue_eq (zero_mem (L.alg 0 0))]
    exact congrArg Subtype.val (map_zero (F.map 0 0))
  · rw [F.glue_eq (L.e_mem n hn)]
    exact F.map_e n _ _ (L.e_mem n hn) hn

/-- The family of the inverse maps. -/
def symm (F : Family L L') : Family L' L where
  map i j := (F.map i j).symm
  map_of_le i j k l hki hjl y := by
    have h := F.map_of_le i j k l hki hjl ((F.map i j).symm y)
    rw [StarAlgEquiv.apply_symm_apply] at h
    have h' : F.map k l ⟨((F.map i j).symm y : 𝔄),
        L.alg_mono i j k l hki hjl ((F.map i j).symm y).2⟩ =
        ⟨y, L'.alg_mono i j k l hki hjl y.2⟩ := Subtype.ext h
    rw [← h', StarAlgEquiv.symm_apply_apply]
  map_e n i j h hn := by
    have hN : L.e n ∈ L.alg 0 (max j (n + 1)) :=
      L.alg_mono (n - 1) (n + 1) 0 _ (Nat.zero_le _) (le_max_right _ _) (L.e_mem n hn)
    have h₁ := F.map_e n 0 (max j (n + 1)) hN hn
    have h₂ := F.map_of_le i j 0 (max j (n + 1)) (Nat.zero_le i) (le_max_left _ _)
      ((F.map i j).symm ⟨L'.e n, h⟩)
    rw [StarAlgEquiv.apply_symm_apply] at h₂
    have h₃ : F.map 0 (max j (n + 1)) ⟨(((F.map i j).symm ⟨L'.e n, h⟩ : L.alg i j) : 𝔄),
        L.alg_mono i j 0 _ (Nat.zero_le i) (le_max_left _ _)
          ((F.map i j).symm ⟨L'.e n, h⟩).2⟩ =
        F.map 0 (max j (n + 1)) ⟨L.e n, hN⟩ := Subtype.ext (h₂.trans h₁.symm)
    exact congrArg Subtype.val ((F.map 0 (max j (n + 1))).injective h₃)

/-- The map glued from the family of inverse maps undoes the map glued from the family: `F.symm.glue
(F.glue x) = x`. -/
theorem symm_glue_glue (F : Family L L') (x : 𝔄) : F.symm.glue (F.glue x) = x := by
  obtain ⟨n, hx⟩ := L.exists_mem_alg x
  rw [F.symm.glue_eq (F.glue_mem hx)]
  have h : (⟨F.glue x, F.glue_mem hx⟩ : L'.alg 0 n) = F.map 0 n ⟨x, hx⟩ :=
    Subtype.ext (F.glue_eq hx)
  rw [h]
  exact congrArg Subtype.val ((F.map 0 n).symm_apply_apply ⟨x, hx⟩)

/-- The map glued from a family undoes the map glued from the family of inverse maps: `F.glue
(F.symm.glue y) = y`. -/
theorem glue_symm_glue (F : Family L L') (y : 𝔅) : F.glue (F.symm.glue y) = y := by
  obtain ⟨n, hy⟩ := L'.exists_mem_alg y
  have h₁ : F.symm.glue y = ((F.map 0 n).symm ⟨y, hy⟩ : L.alg 0 n) := F.symm.glue_eq hy
  rw [h₁, F.glue_eq ((F.map 0 n).symm ⟨y, hy⟩).2]
  exact congrArg Subtype.val ((F.map 0 n).apply_symm_apply ⟨y, hy⟩)

/-- The star-algebra isomorphism of the unions glued from a family. -/
noncomputable def toStarAlgEquiv (F : Family L L') : 𝔄 ≃⋆ₐ[ℂ] 𝔅 where
  toFun := F.glue
  invFun := F.symm.glue
  left_inv := F.symm_glue_glue
  right_inv := F.glue_symm_glue
  map_mul' := F.glue_mul
  map_add' := F.glue_add
  map_star' := F.glue_star
  map_smul' := F.glue_smul

/-- The glued isomorphism is given on `A i j` by `map i j`. -/
theorem toStarAlgEquiv_apply_of_mem (F : Family L L') {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) :
    F.toStarAlgEquiv x = F.map i j ⟨x, hx⟩ :=
  F.glue_eq hx

/-- The glued isomorphism carries `A i j` onto `B i j`. -/
theorem mem_alg_iff (F : Family L L') (i j : ℕ) (x : 𝔄) :
    x ∈ L.alg i j ↔ F.toStarAlgEquiv x ∈ L'.alg i j :=
  ⟨fun hx => F.glue_mem hx, fun hx => by
    have h := F.symm.glue_mem hx
    rwa [show F.symm.glue (F.toStarAlgEquiv x) = x from F.symm_glue_glue x] at h⟩

/-- The glued isomorphism carries the Jones projections to the Jones projections. -/
theorem toStarAlgEquiv_e (F : Family L L') (n : ℕ) : F.toStarAlgEquiv (L.e n) = L'.e n :=
  F.glue_e n

/-- The glued isomorphism preserves the trace: the algebras and the Jones projections of a
λ-lattice determine its trace. -/
theorem tr_toStarAlgEquiv (F : Family L L') (x : 𝔄) : L'.tr (F.toStarAlgEquiv x) = L.tr x := by
  have h := map_eq_of_forall_mem_iff F.toStarAlgEquiv F.mem_alg_iff F.toStarAlgEquiv_e
  have h' : L'.tr (F.toStarAlgEquiv x) = (L.map F.toStarAlgEquiv).tr (F.toStarAlgEquiv x) :=
    congrArg (fun M : LambdaLattice 𝔅 => M.tr (F.toStarAlgEquiv x)) h.symm
  rw [h']
  show L.tr (F.toStarAlgEquiv.symm (F.toStarAlgEquiv x)) = L.tr x
  rw [StarAlgEquiv.symm_apply_apply]

/-- Each map of a family preserves the trace. -/
theorem tr_map (F : Family L L') (i j : ℕ) (x : L.alg i j) : L'.tr (F.map i j x) = L.tr x := by
  rw [← F.toStarAlgEquiv_apply_of_mem x.2]
  exact F.tr_toStarAlgEquiv x

/-- λ-lattices with a family are isomorphic. -/
theorem isomorphic (F : Family L L') : L.Isomorphic L' :=
  ⟨F.toStarAlgEquiv, F.mem_alg_iff, F.toStarAlgEquiv_e, F.tr_toStarAlgEquiv⟩

/-- The glued isomorphism carries the conditional expectations of the first lattice to those of
the second. -/
theorem toStarAlgEquiv_cond (F : Family L L') (i j : ℕ) (x : 𝔄) :
    L'.cond i j (F.toStarAlgEquiv x) = F.toStarAlgEquiv (L.cond i j x) :=
  cond_apply_of_isomorphism F.toStarAlgEquiv F.mem_alg_iff F.tr_toStarAlgEquiv i j x

/-- A star-algebra isomorphism of the unions that matches the algebras and the Jones projections
restricts to a family. -/
def ofStarAlgEquiv (ψ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (h₁ : ∀ i j x, x ∈ L.alg i j ↔ ψ x ∈ L'.alg i j)
    (h₂ : ∀ j, ψ (L.e j) = L'.e j) : Family L L' where
  map i j :=
    { toFun := fun x => ⟨ψ x, (h₁ i j x).1 x.2⟩
      invFun := fun y => ⟨ψ.symm y, (h₁ i j _).2 (by rw [ψ.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (ψ.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (ψ.apply_symm_apply y)
      map_mul' := fun x y => Subtype.ext (map_mul ψ (x : 𝔄) y)
      map_add' := fun x y => Subtype.ext (map_add ψ (x : 𝔄) y)
      map_star' := fun x => Subtype.ext (map_star ψ (x : 𝔄))
      map_smul' := fun c x => Subtype.ext (map_smul ψ c (x : 𝔄)) }
  map_of_le i j k l hki hjl x := rfl
  map_e n i j h hn := h₂ n

/-- Two λ-lattices have a family exactly when they are isomorphic. -/
theorem nonempty_iff_isomorphic : Nonempty (Family L L') ↔ L.Isomorphic L' :=
  ⟨fun ⟨F⟩ => F.isomorphic, fun ⟨ψ, h₁, h₂, _⟩ => ⟨ofStarAlgEquiv ψ h₁ h₂⟩⟩

/-- The family of identity maps. -/
def refl (L : LambdaLattice 𝔄) : Family L L where
  map _ _ := StarAlgEquiv.refl ℂ _
  map_of_le _ _ _ _ _ _ _ := rfl
  map_e _ _ _ _ _ := rfl

/-- The composite of two families. -/
def trans (F : Family L L') (G : Family L' L'') : Family L L'' where
  map i j := (F.map i j).trans (G.map i j)
  map_of_le i j k l hki hjl x := by
    have h₁ := F.map_of_le i j k l hki hjl x
    have h₂ := G.map_of_le i j k l hki hjl (F.map i j x)
    have h₃ : F.map k l ⟨x, L.alg_mono i j k l hki hjl x.2⟩ =
        ⟨F.map i j x, L'.alg_mono i j k l hki hjl (F.map i j x).2⟩ := Subtype.ext h₁
    show (G.map k l (F.map k l ⟨x, L.alg_mono i j k l hki hjl x.2⟩) : ℭ) = _
    rw [h₃]
    exact h₂
  map_e n i j h hn := by
    have h₁ := F.map_e n i j h hn
    have hB : L'.e n ∈ L'.alg i j := h₁ ▸ (F.map i j ⟨L.e n, h⟩).2
    have h₃ : F.map i j ⟨L.e n, h⟩ = ⟨L'.e n, hB⟩ := Subtype.ext h₁
    show (G.map i j (F.map i j ⟨L.e n, h⟩) : ℭ) = _
    rw [h₃]
    exact G.map_e n i j hB hn

/-- A family is determined by its maps on the algebras `A 0 n`. -/
theorem ext_of_map_zero {F G : Family L L'} (h : ∀ n x, F.map 0 n x = G.map 0 n x) : F = G := by
  refine ext_map fun i j => StarAlgEquiv.ext fun x => Subtype.ext ?_
  have h₁ := F.map_of_le i j 0 j (Nat.zero_le i) le_rfl x
  have h₂ := G.map_of_le i j 0 j (Nat.zero_le i) le_rfl x
  rw [← h₁, ← h₂]
  exact congrArg Subtype.val (h j _)

end Family

end LambdaLattice
