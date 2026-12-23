/-
Sets with face maps and semi-simplicial sets.
-/
import Canon.AlgebraicTopology.SemiSimplicialObject.Basic
import Canon.Lemmas.CategoryTheory.Triangulated.FreeCosimplicialResolution
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SkeletalDeformation

/-!
# Sets with face maps

`Canon.IsFaceSystem d` says that the maps `d p · i`, from the index set of the `(p + 1)`-simplices
to that of the `p`-simplices, satisfy the identities of the faces of simplices.  We show that sets
with such face maps are the same as semi-simplicial sets.

## Main definitions

* `Published2.Links.FaceSystem.toSemiSimplicialObject`: the semi-simplicial set of the face maps.
* `Published2.Links.FaceSystem.equivSemiSimplicialObject`: every semi-simplicial set arises from
  exactly one system of face maps.

## Main results

* `Published2.Links.FaceSystem.isFaceSystem_iff`
-/

universe u

open CategoryTheory Opposite Simplicial SemiSimplexCategory

namespace Published2.Links.FaceSystem

/-! ### Injections of ordinals -/

/-- The vertices of an injection followed by a coface. -/
theorem homEquiv_comp_semiFace {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (i : Fin (m + 2)) (k : Fin (n + 1)) :
    homEquiv (θ ≫ semiFace i) k = i.succAbove (homEquiv θ k) := by
  simp only [semiFace, homEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Two composites of cofaces are equal if they have the same vertices. -/
theorem semiFace_comp_semiFace_eq {n : ℕ} {i j : Fin (n + 3)} {k l : Fin (n + 2)}
    (h : i.succAbove ∘ k.succAbove = j.succAbove ∘ l.succAbove) :
    semiFace k ≫ semiFace i = semiFace l ≫ semiFace j :=
  hom_ext (DFunLike.ext _ _ fun v => by
    rw [homEquiv_comp_semiFace, homEquiv_comp_semiFace]
    exact congrFun h v)

/-- An injection that misses `i` factors through the coface `i`. -/
theorem exists_comp_semiFace {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m + 1⦌ₛ) (i : Fin (m + 2))
    (hi : ∀ k, homEquiv θ k ≠ i) : ∃ θ' : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ, θ' ≫ semiFace i = θ := by
  obtain ⟨φ, hφ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (simplexHom θ) i hi
  have : Mono (φ ≫ SimplexCategory.δ i) := hφ ▸ inferInstance
  have : Mono φ := mono_of_mono φ (SimplexCategory.δ i)
  refine ⟨@homOfMono ⦋n⦌ₛ ⦋m⦌ₛ φ ‹_›, toSimplexCategory.map_injective ?_⟩
  rw [Functor.map_comp, @toSimplexCategory_map_homOfMono ⦋n⦌ₛ ⦋m⦌ₛ φ ‹_›]
  exact ((congrArg (φ ≫ ·) (simplexHom_semiFace i)).trans hφ.symm)

/-- An injection of an ordinal into itself is the identity. -/
theorem eq_id {n : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : θ = 𝟙 _ :=
  toSimplexCategory.map_injective (SimplexCategory.eq_id_of_mono (simplexHom θ))

/-- An injection of ordinals does not decrease the length. -/
theorem le_of_hom {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : n ≤ m :=
  SimplexCategory.len_le_of_mono (simplexHom θ)

/-- An injection into a longer ordinal factors through a coface. -/
theorem exists_eq_comp_semiFace {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m + 1⦌ₛ) (h : n ≠ m + 1) :
    ∃ (i : Fin (m + 2)) (θ' : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ), θ' ≫ semiFace i = θ := by
  by_contra! hc
  have hs : Function.Surjective (homEquiv θ) := fun i => by
    by_contra! hi
    obtain ⟨θ', hθ'⟩ := exists_comp_semiFace θ i hi
    exact hc i θ' hθ'
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at this
  exact h (le_antisymm (le_of_hom θ) (Nat.le_of_succ_le_succ this))

/-! ### The faces of an element -/

variable {A : ℕ → Type u} (d : ∀ p, A (p + 1) → Fin (p + 2) → A p)

/-- The elements `x n θ`, one for each injection `θ` from the ordinal `[n]` to `[m]`, are the
iterated faces of the element `a`. -/
structure IsFamily {m : ℕ} (a : A m) (x : ∀ n, (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → A n) : Prop where
  /-- The identity belongs to the element itself. -/
  id_eq : x m (𝟙 _) = a
  /-- The face maps compose with the cofaces. -/
  face_eq : ∀ n (θ : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ) i, x n (semiFace i ≫ θ) = d n (x (n + 1) θ) i

variable {d}

/-- The iterated faces of a face. -/
theorem IsFamily.comp {m k : ℕ} {a : A m} {x : ∀ n, (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → A n} (h : IsFamily d a x)
    (φ : ⦋k⦌ₛ ⟶ ⦋m⦌ₛ) : IsFamily d (x k φ) fun n θ => x n (θ ≫ φ) where
  id_eq := by rw [Category.id_comp]
  face_eq n θ i := by rw [Category.assoc, h.face_eq]

/-- A coface belongs to the face. -/
theorem IsFamily.semiFace_eq {m : ℕ} {a : A (m + 1)} {x : ∀ n, (⦋n⦌ₛ ⟶ ⦋m + 1⦌ₛ) → A n}
    (h : IsFamily d a x) (i : Fin (m + 2)) : x m (semiFace i) = d m a i := by
  rw [← h.id_eq, ← h.face_eq, Category.comp_id]

/-- An element has at most one family of iterated faces. -/
theorem IsFamily.unique {m : ℕ} {a : A m} {x y : ∀ n, (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → A n} (hx : IsFamily d a x)
    (hy : IsFamily d a y) (n : ℕ) (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : x n θ = y n θ := by
  induction m generalizing n with
  | zero =>
    obtain rfl := Nat.le_zero.1 (le_of_hom θ)
    rw [eq_id θ, hx.id_eq, hy.id_eq]
  | succ m ih =>
    by_cases h : n = m + 1
    · subst h
      rw [eq_id θ, hx.id_eq, hy.id_eq]
    · obtain ⟨i, θ', rfl⟩ := exists_eq_comp_semiFace θ h
      have hx' := hx.comp (semiFace i)
      have hy' := hy.comp (semiFace i)
      rw [hx.semiFace_eq] at hx'
      rw [hy.semiFace_eq] at hy'
      exact ih hx' hy' n θ'

/-- Families of iterated faces of two faces of an element agree where the faces meet. -/
theorem eq_of_comp_semiFace_eq (hd : Canon.IsFaceSystem d) {m : ℕ} {a : A (m + 1)}
    {F : A m → ∀ n, (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → A n} (hF : ∀ b, IsFamily d b (F b)) {n : ℕ}
    {i j : Fin (m + 2)} {θ θ' : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ} (h : θ ≫ semiFace i = θ' ≫ semiFace j) :
    F (d m a i) n θ = F (d m a j) n θ' := by
  rcases eq_or_ne i j with rfl | hij
  · rw [(cancel_mono (semiFace i)).1 h]
  have hv : ∀ v, i.succAbove (homEquiv θ v) = j.succAbove (homEquiv θ' v) := fun v => by
    rw [← homEquiv_comp_semiFace, h, homEquiv_comp_semiFace]
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
  have hθk : ∀ v, homEquiv θ v ≠ k := fun v e =>
    Fin.succAbove_ne j (homEquiv θ' v) ((hv v).symm.trans (e ▸ hk))
  have hθl : ∀ v, homEquiv θ' v ≠ l := fun v e =>
    Fin.succAbove_ne i (homEquiv θ v) ((hv v).trans (e ▸ hl))
  cases m with
  | zero => exact absurd (Subsingleton.elim (α := Fin 1) _ _) (hθk 0)
  | succ m =>
    obtain ⟨φ, rfl⟩ := exists_comp_semiFace θ k hθk
    obtain ⟨ψ, rfl⟩ := exists_comp_semiFace θ' l hθl
    have hc := Canon.succAbove_comp_eq hk hl
    obtain rfl : φ = ψ := by
      rw [Category.assoc, Category.assoc, ← semiFace_comp_semiFace_eq hc] at h
      exact (cancel_mono _).1 h
    have h₁ := (hF (d (m + 1) a i)).comp (semiFace k)
    have h₂ := (hF (d (m + 1) a j)).comp (semiFace l)
    rw [(hF _).semiFace_eq] at h₁ h₂
    rw [← hd m a i j k l hc] at h₂
    exact h₁.unique h₂ n φ

/-- If the face maps satisfy the identities of faces, then every element has a family of iterated
faces. -/
theorem exists_isFamily (hd : Canon.IsFaceSystem d) {m : ℕ} (a : A m) : ∃ x, IsFamily d a x := by
  induction m with
  | zero =>
    refine ⟨fun n θ => (Nat.le_zero.1 (le_of_hom θ)).symm ▸ a, rfl, fun n θ i => ?_⟩
    exact absurd (le_of_hom θ) (Nat.not_succ_le_zero n)
  | succ m ih =>
    choose F hF using ih
    choose i θ' hθ' using fun (n : ℕ) (θ : ⦋n⦌ₛ ⟶ ⦋m + 1⦌ₛ) (h : n ≠ m + 1) =>
      exists_eq_comp_semiFace θ h
    have key : ∀ n (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) j, (if h : n = m + 1 then h ▸ a else
        F (d m a (i n (θ ≫ semiFace j) h)) n (θ' n (θ ≫ semiFace j) h)) = F (d m a j) n θ := by
      intro n θ j
      have h : n ≠ m + 1 := (Nat.lt_succ_of_le (le_of_hom θ)).ne
      rw [dif_neg h]
      exact eq_of_comp_semiFace_eq hd hF (hθ' n _ h)
    refine ⟨fun n θ => if h : n = m + 1 then h ▸ a else F (d m a (i n θ h)) n (θ' n θ h),
      dif_pos rfl, fun n θ k => ?_⟩
    by_cases h : n + 1 = m + 1
    · obtain rfl := Nat.succ_injective h
      have := key n (𝟙 _) k
      rw [Category.id_comp, (hF _).id_eq] at this
      rw [eq_id θ, Category.comp_id]
      exact this.trans (by rw [dif_pos rfl])
    · obtain ⟨j, φ, rfl⟩ := exists_eq_comp_semiFace θ h
      have h₁ := key n (semiFace k ≫ φ) j
      have h₂ := key (n + 1) φ j
      rw [Category.assoc] at h₁
      exact h₁.trans (((hF _).face_eq n φ k).trans (congrArg (d n · k) h₂.symm))

/-! ### Semi-simplicial sets -/

/-- The semi-simplicial set of a system of face maps. -/
noncomputable def toSemiSimplicialObject (hd : Canon.IsFaceSystem d) :
    SemiSimplicialObject (Type u) where
  obj n := A n.unop.len
  map θ := ↾fun a => (exists_isFamily hd a).choose _ θ.unop
  map_id n := by
    ext a
    exact (exists_isFamily hd a).choose_spec.id_eq
  map_comp θ φ := by
    ext a
    exact ((exists_isFamily hd a).choose_spec.comp θ.unop).unique
      (exists_isFamily hd _).choose_spec _ φ.unop

/-- The faces of the semi-simplicial set are given by the face maps. -/
theorem toSemiSimplicialObject_map_semiFace (hd : Canon.IsFaceSystem d) {n : ℕ} (i : Fin (n + 2))
    (a : A (n + 1)) : (toSemiSimplicialObject hd).map (semiFace i).op a = d n a i :=
  (exists_isFamily hd a).choose_spec.semiFace_eq i

/-- The faces of a semi-simplicial set satisfy the identities of faces. -/
theorem isFaceSystem_map_semiFace (X : SemiSimplicialObject (Type u)) :
    Canon.IsFaceSystem (A := fun n => X.obj (op ⦋n⦌ₛ)) fun _ x i => X.map (semiFace i).op x := by
  intro n x i j k l h
  dsimp only
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    semiFace_comp_semiFace_eq h]

/-- The iterated faces of a simplex of a semi-simplicial set. -/
theorem isFamily_map (X : SemiSimplicialObject (Type u)) {m : ℕ} (a : X.obj (op ⦋m⦌ₛ)) :
    IsFamily (A := fun n => X.obj (op ⦋n⦌ₛ)) (fun _ x i => X.map (semiFace i).op x) a
      fun _ θ => X.map θ.op a where
  id_eq := by rw [op_id, Functor.map_id_apply]
  face_eq n θ i := by rw [op_comp, Functor.map_comp_apply]

/-- **Sets with face maps that satisfy the identities of faces are the same as semi-simplicial
sets.** -/
noncomputable def equivSemiSimplicialObject :
    (Σ A : ℕ → Type u, {d : ∀ p, A (p + 1) → Fin (p + 2) → A p // Canon.IsFaceSystem d}) ≃
      SemiSimplicialObject (Type u) where
  toFun A := toSemiSimplicialObject A.2.2
  invFun X := ⟨fun n => X.obj (op ⦋n⦌ₛ), _, isFaceSystem_map_semiFace X⟩
  left_inv A := Sigma.ext rfl <| heq_of_eq <| Subtype.ext <| funext fun _ => funext fun a =>
    funext fun i => toSemiSimplicialObject_map_semiFace A.2.2 i a
  right_inv X := CategoryTheory.Functor.ext (fun _ => rfl) fun m n θ => by
    ext a
    exact (exists_isFamily (isFaceSystem_map_semiFace X) a).choose_spec.unique
      (isFamily_map X a) _ θ.unop

/-- Face maps satisfy the identities of the faces of simplices exactly when they are the face maps
of a semi-simplicial set. -/
theorem isFaceSystem_iff : Canon.IsFaceSystem d ↔
    ∃ (X : SemiSimplicialObject (Type u)) (e : ∀ n, X.obj (op ⦋n⦌ₛ) ≃ A n),
      ∀ n x i, e n (X.map (semiFace i).op x) = d n (e (n + 1) x) i := by
  refine ⟨fun hd => ⟨toSemiSimplicialObject hd, fun _ => Equiv.refl _, fun n a i =>
    toSemiSimplicialObject_map_semiFace hd i a⟩, ?_⟩
  rintro ⟨X, e, he⟩ n a i j k l h
  obtain ⟨x, rfl⟩ := (e (n + 1 + 1)).surjective a
  rw [← he, ← he, ← he, ← he]
  exact congrArg (e n) (isFaceSystem_map_semiFace X n x i j k l h)

end Published2.Links.FaceSystem
