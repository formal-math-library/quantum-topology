import Canon.Lemmas.Export.Skein.StableTangleAlgebra
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.StableDiagram

/-!
# Stable tangles

Officially the stable tangles are the union of the Temperley–Lieb algebras.  The stable tangles of
the proofs are made of all planar matchings, also of those with different numbers of points on the
two edges.  The official algebra is the subalgebra of the tangles with equal numbers of points, with
the same product and the same shift by a strand on the left.

## Main results

* `stableHom`, `stableHom_injective`, `mem_range_stableHom_iff`: the official algebra as a
  subalgebra.
* `stableMul_stableHom`, `stableShift_stableHom`: the products and the shifts agree.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open Canon Canon.TL TemperleyLiebB CategoryTheory

universe u

variable {R : Type u} [CommRing R] {δ : R} {n m : ℕ}

variable (R δ) in
/-- The official stable tangles as stable tangles of the proofs: a diagram goes to its class. -/
def stableHom : Export.StableTangle R δ →ₐ[R] Canon.TL.StableTangle δ :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R fun x : Σ n : ℕ, Diagram n n => stableDiagram δ x.2, by
      intro x y h
      cases h with
      | comp a b =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        exact stableDiagram_mul a b
      | strand a =>
        simp only [FreeAlgebra.lift_ι_apply, stableDiagram_tensor, stableDiagram_id, map_one,
          mul_one]
      | empty =>
        simp only [FreeAlgebra.lift_ι_apply, map_one]
        exact stableDiagram_id 0⟩

/-- The official stable tangle of a diagram goes to the one of the proofs. -/
@[simp] theorem stableHom_ofDiagram (a : Diagram n n) :
    stableHom R δ (Export.StableTangle.ofDiagram R δ a) = stableDiagram δ a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The product of the proofs is the official product, for stable tangles with equal numbers of
points. -/
theorem stableMul_stableHom (x y : Export.StableTangle R δ) :
    stableMul δ (stableHom R δ x) (stableHom R δ y) = stableHom R δ (x * y) :=
  (map_mul (stableHom R δ) x y).symm

/-- A strand on the left of a diagram, in the two versions. -/
theorem stableShift_stableDiagram (a : Diagram n n) :
    stableShift δ (stableDiagram δ a) = stableDiagram δ ((Diagram.id 1).tensor a) := by
  obtain ⟨D, rfl⟩ := (matchingEquiv n n).surjective a
  rw [← matchingEquiv_id, ← matchingEquiv_tensor, stableDiagram, stableDiagram,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← tensorHom_id_diagram, stableShift,
    stableLift_stableOf, LinearMap.comp_apply, padLeft_apply]

/-- The shift of the proofs is the official shift, for stable tangles with equal numbers of
points. -/
theorem stableShift_stableHom (x : Export.StableTangle R δ) :
    stableShift δ (stableHom R δ x) = stableHom R δ (Export.StableTangle.shift R δ x) := by
  have h : (stableStrands δ).shift.comp (stableHom R δ) =
      (stableHom R δ).comp (Export.StableTangle.shift R δ) := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    have hx : Export.StableTangle.shift R δ (Export.StableTangle.ofDiagram R δ x.2) =
        Export.StableTangle.ofDiagram R δ ((Diagram.id 1).tensor x.2) :=
      (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
    refine Eq.trans (b := stableShift δ (stableHom R δ (Export.StableTangle.ofDiagram R δ x.2)))
      rfl ?_
    rw [stableHom_ofDiagram, stableShift_stableDiagram, ← stableHom_ofDiagram, ← hx]
    rfl
  exact DFunLike.congr_fun h x

/-! ### The official algebra is a subalgebra -/

variable (R δ) in
/-- The map of a Temperley–Lieb algebra to the official stable tangles. -/
def ofAlgebra (n : ℕ) : TL R δ n →ₐ[R] Export.StableTangle R δ :=
  AlgHom.ofLinearMap (Export.StableTangle.of R δ n) (Export.stableTangle_of_one n)
    Export.stableTangle_of_mul

/-- An element of a Temperley–Lieb algebra has the same official stable tangle as some element of
every larger one. -/
theorem exists_ofAlgebra_eq_of_le {N : ℕ} (h : n ≤ N) (y : TL R δ n) :
    ∃ z, ofAlgebra R δ N z = ofAlgebra R δ n y := by
  induction N, h using Nat.le_induction with
  | base => exact ⟨y, rfl⟩
  | succ N _ ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, (Export.stableTangle_of_addStrand z).trans hz⟩

/-- Every official stable tangle comes from a Temperley–Lieb algebra. -/
theorem exists_ofAlgebra_eq (x : Export.StableTangle R δ) : ∃ n y, ofAlgebra R δ n y = x := by
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective R (Export.StableTangle.Rel R δ) x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    exact ⟨0, algebraMap R _ r, ((ofAlgebra R δ 0).commutes r).trans (AlgHom.commutes _ r).symm⟩
  | grade1 a => exact ⟨a.1, TL.basis R δ a.1 a.2, Export.stableTangle_of_basis a.2⟩
  | mul a b ha hb =>
    obtain ⟨p, y, hy⟩ := ha
    obtain ⟨q, z, hz⟩ := hb
    obtain ⟨y', hy'⟩ := exists_ofAlgebra_eq_of_le (le_max_left p q) y
    obtain ⟨z', hz'⟩ := exists_ofAlgebra_eq_of_le (le_max_right p q) z
    exact ⟨_, y' * z', by rw [map_mul, hy', hz', hy, hz, map_mul]; rfl⟩
  | add a b ha hb =>
    obtain ⟨p, y, hy⟩ := ha
    obtain ⟨q, z, hz⟩ := hb
    obtain ⟨y', hy'⟩ := exists_ofAlgebra_eq_of_le (le_max_left p q) y
    obtain ⟨z', hz'⟩ := exists_ofAlgebra_eq_of_le (le_max_right p q) z
    exact ⟨_, y' + z', by rw [map_add, hy', hz', hy, hz, map_add]; rfl⟩

variable (R δ) in
/-- The official stable tangle of a planar matching, zero unless it has equal numbers of points on
the two edges. -/
def officialTangle (n m : ℕ) (D : PlanarMatching n m) : Export.StableTangle R δ :=
  if h : n = m then Export.StableTangle.ofDiagram R δ (matchingEquiv m m (D.cast h rfl)) else 0

/-- The official stable tangle of a planar matching with equal numbers of points. -/
theorem officialTangle_self (D : PlanarMatching n n) :
    officialTangle R δ n n D = Export.StableTangle.ofDiagram R δ (matchingEquiv n n D) :=
  dif_pos rfl

/-- A strand on the right does not change the official stable tangle of a planar matching. -/
theorem officialTangle_tensor_id (D : PlanarMatching n m) :
    officialTangle R δ (n + 1) (m + 1) (D.tensor (PlanarMatching.id 1)) =
      officialTangle R δ n m D := by
  by_cases h : n = m
  · subst h
    rw [officialTangle_self, officialTangle_self, matchingEquiv_tensor, matchingEquiv_id,
      Export.StableTangle.ofDiagram_tensor_id]
  · rw [officialTangle, dif_neg (by omega), officialTangle, dif_neg h]

variable (R δ) in
/-- The official stable tangle of a morphism. -/
def officialHom (n m : ℕ) : (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] Export.StableTangle R δ :=
  (Canon.TL.basis δ n m).constr R (officialTangle R δ n m)

/-- A strand on the right does not change the official stable tangle of a morphism. -/
theorem officialHom_tensor_id (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    officialHom R δ (n + 1) (m + 1) (tensorHom δ f (𝟙 (TLCat.of δ 1))) = officialHom R δ n m f := by
  have h : officialHom R δ (n + 1) (m + 1) ∘ₗ padRight 1 rfl rfl = officialHom R δ n m := by
    refine (Canon.TL.basis δ n m).ext fun D => ?_
    rw [LinearMap.comp_apply, Canon.TL.basis_apply, ← tensorHom_one_eq_padRight,
      tensorHom_diagram_id, ← Canon.TL.basis_apply, ← Canon.TL.basis_apply, officialHom,
      officialHom, Module.Basis.constr_basis, Module.Basis.constr_basis, officialTangle_tensor_id]
  rw [tensorHom_one_eq_padRight]
  exact LinearMap.congr_fun h f

variable (R δ) in
/-- The official part of a stable tangle of the proofs. -/
def officialPart : Canon.TL.StableTangle δ →ₗ[R] Export.StableTangle R δ :=
  stableLift (officialHom R δ) fun _ _ => officialHom_tensor_id

/-- The official part of the stable tangle of a diagram with equal numbers of points. -/
theorem officialPart_stableDiagram (a : Diagram n n) :
    officialPart R δ (stableDiagram δ a) = Export.StableTangle.ofDiagram R δ a := by
  rw [officialPart, stableDiagram, stableLift_stableOf, ← Canon.TL.basis_apply, officialHom,
    Module.Basis.constr_basis, officialTangle_self, Equiv.apply_symm_apply]

/-- The official stable tangles are embedded in those of the proofs. -/
theorem officialPart_stableHom (x : Export.StableTangle R δ) :
    officialPart R δ (stableHom R δ x) = x := by
  obtain ⟨n, y, rfl⟩ := exists_ofAlgebra_eq x
  have h : officialPart R δ ∘ₗ (stableHom R δ).toLinearMap ∘ₗ (ofAlgebra R δ n).toLinearMap =
      (ofAlgebra R δ n).toLinearMap := by
    refine (TemperleyLiebB.TL.basis R δ n).ext fun a => ?_
    have ha : ofAlgebra R δ n (TemperleyLiebB.TL.basis R δ n a) =
        Export.StableTangle.ofDiagram R δ a := Export.stableTangle_of_basis a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, ha, stableHom_ofDiagram, officialPart_stableDiagram]
  exact LinearMap.congr_fun h y

/-- The official algebra is a subalgebra of that of the proofs. -/
theorem stableHom_injective : Function.Injective (stableHom R δ) :=
  Function.LeftInverse.injective officialPart_stableHom

/-- The official algebra consists of the stable tangles of the morphisms between equal numbers of
points. -/
theorem mem_range_stableHom_iff (x : Canon.TL.StableTangle δ) :
    x ∈ (stableHom R δ).range ↔ ∃ (n : ℕ) (f : TLCat.of δ n ⟶ TLCat.of δ n), stableOf f = x := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, y, rfl⟩ := exists_ofAlgebra_eq x
    let F : TL R δ n →ₗ[R] (TLCat.of δ n ⟶ TLCat.of δ n) :=
      (TemperleyLiebB.TL.basis R δ n).constr R fun a => diagram δ ((matchingEquiv n n).symm a)
    have h : stableOf ∘ₗ F = (stableHom R δ).toLinearMap ∘ₗ (ofAlgebra R δ n).toLinearMap := by
      refine (TemperleyLiebB.TL.basis R δ n).ext fun a => ?_
      have ha : ofAlgebra R δ n (TemperleyLiebB.TL.basis R δ n a) =
          Export.StableTangle.ofDiagram R δ a := Export.stableTangle_of_basis a
      rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, ha, stableHom_ofDiagram, Module.Basis.constr_basis]
      rfl
    exact ⟨n, F y, LinearMap.congr_fun h y⟩
  · rintro ⟨n, f, rfl⟩
    induction f using hom_induction with
    | h0 => rw [map_zero]; exact zero_mem _
    | hadd f g hf hg => rw [map_add]; exact add_mem hf hg
    | hsingle D a =>
      rw [map_smul]
      refine Subalgebra.smul_mem _ ((AlgHom.mem_range _).2
        ⟨Export.StableTangle.ofDiagram R δ (matchingEquiv n n D), ?_⟩) a
      rw [stableHom_ofDiagram, stableDiagram, Equiv.symm_apply_apply]

end Published2.Links.TemperleyLieb
