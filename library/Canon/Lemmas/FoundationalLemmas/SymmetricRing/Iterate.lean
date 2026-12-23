import Canon.Lemmas.FoundationalLemmas.SymmetricRing.Perm

/-!
# The iterated structure maps of a symmetric spectrum

The maps `σ^m : Zₙ × Δ[1]^m → Zₙ₊ₘ` kill the basepoint and the tuples with a coordinate on the
boundary, are natural in the simplicial degree, and can be unwound from the first coordinate.  So
they descend to the action `Zₙ ∧ S^m → Zₙ₊ₘ` of the simplicial spheres.

## Main definitions

* `FoundationalLemmas.SymmetricRing.sphereAction`: `Z_p ∧ S^q → Z_{p+q}`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.SymmetricSpectrum SSet.OpenCube

namespace FoundationalLemmas.SymmetricRing

variable (Z : SSet.SymmetricSpectrum.{u})

/-- The basepoint of `Zₙ` in simplicial degree `k`. -/
abbrev basePt (n : ℕ) (k : SimplexCategoryᵒᵖ) : (Z.X n).obj k :=
  (Z.base n).app k PUnit.unit

/-- A map of simplicial sets commutes with transport along an equality of levels. -/
theorem eqToHom_app_σ {a b : ℕ} (h : a = b) (k : SimplexCategoryᵒᵖ) (z : (Z.X a).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) :
    (Z.σ b).app k ⟨(eqToHom (congrArg Z.X h)).app k z, t⟩ =
      (eqToHom (congrArg Z.X (congrArg (· + 1) h))).app k ((Z.σ a).app k ⟨z, t⟩) := by
  subst h
  rfl

/-- The structure map of a basepoint is the basepoint. -/
theorem σ_basePt (n : ℕ) (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj k) :
    (Z.σ n).app k ⟨basePt Z n k, t⟩ = basePt Z (n + 1) k :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Z.σ_base n) k) ⟨PUnit.unit, t⟩

/-- The structure map at a boundary coordinate is the basepoint. -/
theorem σ_of_not_interior (n : ℕ) (k : SimplexCategoryᵒᵖ) (z : (Z.X n).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) (ht : ¬ CubeInterior k t) :
    (Z.σ n).app k ⟨z, t⟩ = basePt Z (n + 1) k :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Z.σ_boundary n) k) ⟨z, ⟨t, not_not.1 ht⟩⟩

/-- The iterated structure map of a basepoint is the basepoint. -/
theorem iter_basePt (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ∀ (m : ℕ) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
      iterStructureMap Z.σ n k m (basePt Z n k) v = basePt Z (n + m) k := by
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    exact fun v => (congrArg (fun x => (Z.σ (n + m)).app k ⟨x, v (Fin.last m)⟩)
      (ih (Fin.init v))).trans (σ_basePt Z (n + m) k _)

/-- The iterated structure map at a tuple with a coordinate on the boundary is the basepoint. -/
theorem iter_of_not_interior (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    ∀ (m : ℕ) (z : (Z.X n).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
      (¬ ∀ i, CubeInterior k (v i)) →
        iterStructureMap Z.σ n k m z v = basePt Z (n + m) k := by
  intro m
  induction m with
  | zero => exact fun _ _ h => absurd (fun i => i.elim0) h
  | succ m ih =>
    intro z v h
    by_cases hl : CubeInterior k (v (Fin.last m))
    · have hi : ¬ ∀ i, CubeInterior k (Fin.init v i) := fun hall =>
        h (Fin.lastCases hl hall)
      exact (congrArg (fun x => (Z.σ (n + m)).app k ⟨x, v (Fin.last m)⟩)
        (ih z _ hi)).trans (σ_basePt Z (n + m) k _)
    · exact σ_of_not_interior Z (n + m) k _ _ hl

/-- The iterated structure map is natural in the simplicial degree. -/
theorem iter_naturality (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    ∀ (m : ℕ) (z : (Z.X n).obj k) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
      (Z.X (n + m)).map θ (iterStructureMap Z.σ n k m z v) =
        iterStructureMap Z.σ n k' m ((Z.X n).map θ z) fun i => (Δ[1] : SSet.{u}).map θ (v i) := by
  intro m
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    intro z v
    refine (NatTrans.naturality_apply (Z.σ (n + m)) θ
      ⟨iterStructureMap Z.σ n k m z (Fin.init v), v (Fin.last m)⟩).symm.trans ?_
    exact congrArg (fun x => (Z.σ (n + m)).app k' ⟨x, (Δ[1] : SSet.{u}).map θ (v (Fin.last m))⟩)
      (ih z (Fin.init v))

/-- `σ^{m+1}` at `(v, t)` is `σ` after `σ^m`. -/
theorem iter_snoc (n m : ℕ) (k : SimplexCategoryᵒᵖ) (z : (Z.X n).obj k)
    (v : Fin m → (Δ[1] : SSet.{u}).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    iterStructureMap Z.σ n k (m + 1) z (Fin.snoc (α := fun _ => _) v t) =
      (Z.σ (n + m)).app k ⟨iterStructureMap Z.σ n k m z v, t⟩ := by
  rw [iterStructureMap, Fin.init_snoc, Fin.snoc_last]

/-- `σ^{m+1}` at `(t, v)` is `σ^m` after `σ`, in the level `n + 1 + m = n + (m + 1)`. -/
theorem iter_cons (n : ℕ) (k : SimplexCategoryᵒᵖ) (z : (Z.X n).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) :
    ∀ (m : ℕ) (v : Fin m → (Δ[1] : SSet.{u}).obj k),
      iterStructureMap Z.σ n k (m + 1) z (Fin.cons t v) =
        (eqToHom (congrArg Z.X (show n + 1 + m = n + (m + 1) by omega))).app k
          (iterStructureMap Z.σ (n + 1) k m ((Z.σ n).app k ⟨z, t⟩) v) := by
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro v
    obtain ⟨v', s, rfl⟩ : ∃ v' s, v = Fin.snoc (α := fun _ => _) v' s :=
      ⟨Fin.init v, v (Fin.last m), (Fin.snoc_init_self v).symm⟩
    rw [Fin.cons_snoc_eq_snoc_cons, iter_snoc, ih v', iter_snoc]
    exact eqToHom_app_σ Z (by omega) k _ s

/-- The action `Z_p ∧ S^q → Z_{p+q}` of the simplicial sphere: `(z, v) ↦ σ^q(z, v)`, the
basepoint of `S^q` going to the basepoint. -/
def sphereAction (p q : ℕ) : Z.X p ⊗ sphereLevel.{u} q ⟶ Z.X (p + q) where
  app k := TypeCat.ofHom fun zo =>
    match zo.2 with
    | none => basePt Z (p + q) k
    | some v => iterStructureMap Z.σ p k q zo.1 v.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨z, o⟩ => by
    cases o with
    | none => exact (NatTrans.naturality_apply (Z.base (p + q)) θ PUnit.unit)
    | some v =>
      have e : (sphereLevel.{u} q).map θ (some v) =
          normalize (fun i => (Δ[1] : SSet.{u}).map θ (v.1 i)) := rfl
      refine Eq.trans ?_ (iter_naturality Z p θ q z v.1).symm
      by_cases h : ∀ i, CubeInterior k' ((Δ[1] : SSet.{u}).map θ (v.1 i))
      · rw [normalize, dif_pos h] at e
        exact congrArg (fun o : Option (OpenCube.{u} q k') => match o with
          | none => basePt Z (p + q) k'
          | some w => iterStructureMap Z.σ p k' q ((Z.X p).map θ z) w.1) e
      · rw [normalize, dif_neg h] at e
        exact (congrArg (fun o : Option (OpenCube.{u} q k') => match o with
          | none => basePt Z (p + q) k'
          | some w => iterStructureMap Z.σ p k' q ((Z.X p).map θ z) w.1) e).trans
            (iter_of_not_interior Z p k' q _ _ h).symm

/-- The sphere action at a non-base simplex is the iterated structure map. -/
theorem sphereAction_some (p q : ℕ) (k : SimplexCategoryᵒᵖ) (z : (Z.X p).obj k)
    (v : OpenCube.{u} q k) :
    (sphereAction Z p q).app k ⟨z, some v⟩ = iterStructureMap Z.σ p k q z v.1 :=
  rfl

/-- The sphere action at the basepoint of the sphere is the basepoint. -/
theorem sphereAction_none (p q : ℕ) (k : SimplexCategoryᵒᵖ) (z : (Z.X p).obj k) :
    (sphereAction Z p q).app k ⟨z, none⟩ = basePt Z (p + q) k :=
  rfl

end FoundationalLemmas.SymmetricRing
