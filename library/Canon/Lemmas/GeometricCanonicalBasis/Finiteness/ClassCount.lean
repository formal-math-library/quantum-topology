/-
Numbers of cohomology classes of complexes of functors on algebras.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Excision
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Neighbourhood
import Canon.Lemmas.StatementNotions.EtaleCohomology.LocalToGlobal

/-!
# Numbers of cohomology classes

We bound the number of cohomology classes of a complex of functors at an object. The bound `1` means
that the complex is exact. For a complex of flasque functors on algebras there is a bound at an
algebra `A` if there are bounds at the localisations of two elements without common zeros and at
their common localisation.

## Main definitions

* `HasClassesLE`: there are at most `m` cohomology classes.

## Main results

* `HasClassesLE.cone`: bounds for mapping cones.
* `HasClassesLE.of_isCoprime`: bounds by Mayer–Vietoris.
* `HasClassesLE.pi`: bounds for finite products.
-/

universe u v w v₁ u₁ v₂ u₂

open CategoryTheory StatementNotions.EtaleCohomology FunctorComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

section Complex

variable {C : Type u₁} [Category.{v₁} C] (G : FunctorComplex.{w} C)

/-- The complex of functors `G` has at most `m` cohomology classes in degree `n + 1` at `E`. -/
def HasClassesLE (n : ℤ) (m : ℕ) (E : C) : Prop :=
  ∃ b : Fin m → G.obj (n + 1) E, ∀ x, G.d (n + 1) E x = 0 → ∃ i y, G.d n E y = x - b i

variable {G} {n : ℤ} {E : C}

/-- A complex has at most `m` cohomology classes if every cocycle is cohomologous to a member of a
family of `m` cochains. -/
theorem hasClassesLE_of_family {m : ℕ} {ι : Type*} [Fintype ι] (hm : Fintype.card ι = m)
    (b : ι → G.obj (n + 1) E) (h : ∀ x, G.d (n + 1) E x = 0 → ∃ i y, G.d n E y = x - b i) :
    HasClassesLE G n m E := by
  let e := Fintype.equivFinOfCardEq hm
  refine ⟨b ∘ e.symm, fun x hx ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := h x hx
  exact ⟨e i, y, by rw [hy, Function.comp_apply, e.symm_apply_apply]⟩

/-- A complex has finitely many cohomology classes if every cocycle is cohomologous to a member of a
finite family of cochains. -/
theorem exists_hasClassesLE_of_finite {ι : Type*} [Finite ι] (b : ι → G.obj (n + 1) E)
    (h : ∀ x, G.d (n + 1) E x = 0 → ∃ i y, G.d n E y = x - b i) : ∃ m, HasClassesLE G n m E :=
  have := Fintype.ofFinite ι
  ⟨_, hasClassesLE_of_family rfl b h⟩

/-- A complex is exact if it has at most one cohomology class. -/
theorem hasClassesLE_one_iff : HasClassesLE G n 1 E ↔ G.IsExactAt n E := by
  refine ⟨fun ⟨b, h⟩ x hx ↦ ?_, fun h ↦ ⟨0, fun x hx ↦ ?_⟩⟩
  · obtain ⟨i, y, hy⟩ := h x hx
    obtain ⟨j, z, hz⟩ := h 0 (map_zero _)
    exact ⟨y - z, by rw [map_sub, hy, hz, Subsingleton.elim i j, zero_sub, sub_neg_eq_add,
      sub_add_cancel]⟩
  · obtain ⟨y, hy⟩ := h x hx
    exact ⟨0, y, by rw [hy, Pi.zero_apply, sub_zero]⟩

/-- The bound on the number of classes passes to isomorphic objects. -/
theorem HasClassesLE.of_iso {m : ℕ} {E' : C} (h : HasClassesLE G n m E) (e : E ≅ E') :
    HasClassesLE G n m E' := by
  obtain ⟨b, h⟩ := h
  refine ⟨fun i ↦ G.map _ e.hom (b i), fun x hx ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := h (G.map _ e.inv x) (by rw [G.d_map, hx, map_zero])
  refine ⟨i, G.map _ e.hom y, ?_⟩
  rw [G.d_map, hy, map_sub, ← G.map_comp, e.inv_hom_id, G.map_id]

/-- Bounds for the mapping cones of `G(S E) → G(T E)`. -/
theorem HasClassesLE.cone {D : Type u₂} [Category.{v₂} D] {S T : D ⥤ C} (α : S ⟶ T) {m m' : ℕ}
    {E : D} (h : HasClassesLE G (n + 1) m (S.obj E)) (h' : HasClassesLE G n m' (T.obj E)) :
    HasClassesLE (G.cone α) n (m * m') E := by
  obtain ⟨b, h⟩ := h
  obtain ⟨c, h'⟩ := h'
  let P i y := G.map _ (α.app E) (b i) = G.d _ _ y
  let f i := Classical.epsilon (P i)
  let t (i : Fin m × Fin m') : G.obj (n + 1 + 1) (S.obj E) × G.obj (n + 1) (T.obj E) :=
    (b i.1, f i.1 + c i.2)
  have key (x : G.obj (n + 1 + 1) (S.obj E) × G.obj (n + 1) (T.obj E))
      (hx : G.coneD (n + 1) α E x = 0) : ∃ i y, G.coneD n α E y = x - t i := by
    have hx₂ : G.map _ (α.app E) x.1 = G.d _ _ x.2 := sub_eq_zero.1 (congrArg Prod.snd hx)
    obtain ⟨i, y, hy⟩ := h x.1 (congrArg Prod.fst hx)
    have hb : G.map _ (α.app E) (b i) = G.d _ _ (x.2 - G.map _ (α.app E) y) := by
      rw [map_sub, G.d_map, hy, map_sub, hx₂, sub_sub_cancel]
    have hf : P i (f i) := Classical.epsilon_spec (p := P i) ⟨_, hb⟩
    obtain ⟨j, z, hz⟩ := h' (x.2 - G.map _ (α.app E) y - f i) (by
      rw [map_sub, ← hb, ← hf, sub_self])
    refine ⟨(i, j), (y, -z), Prod.ext hy ?_⟩
    change G.map _ (α.app E) y - G.d _ _ (-z) = x.2 - (f i + c j)
    rw [map_neg, hz]
    abel
  exact hasClassesLE_of_family (by simp) t key

end Complex

section MayerVietoris

variable {k : Type u} [CommRing k] {G : FunctorComplex.{v} (CommAlgCat.{u} k)}
  (hG : ∀ n, IsFlasque (G.X n)) {A : Type u} [CommRing A] [Algebra k A]

include hG in
/-- Mayer–Vietoris for the number of cohomology classes of a complex of flasque functors. -/
theorem HasClassesLE.of_isCoprime {a b : A} (hab : IsCoprime a b) {n : ℤ} {m m₁ m₂ : ℕ}
    (hB : HasClassesLE G (n + 1) m (.of k (Localization.Away b)))
    (hC : HasClassesLE G (n + 1) m₁ (.of k (Localization.Away a)))
    (hD : HasClassesLE G n m₂
      (.of k (Localization.Away (algebraMap A (Localization.Away b) a)))) :
    HasClassesLE G (n + 1) (m * m₁ * m₂) (.of k A) := by
  let B := Localization.Away b
  let C := Localization.Away a
  let D := Localization.Away (algebraMap A B a)
  have : Algebra.Etale A B := .of_isLocalizationAway b
  obtain ⟨⟨σ⟩, hσ⟩ := exists_dvd_sub_away hab (B := A) (fun x ↦ ⟨x, by simp⟩)
    (Ideal.Quotient.mkₐ A (Ideal.span {a})) B
  have ha : IsUnit (algebraMap A D a) := by
    rw [IsScalarTower.algebraMap_apply A B D]
    exact IsLocalization.Away.algebraMap_isUnit _
  let α : C →ₐ[A] D := IsLocalization.liftAlgHom (M := .powers a) (f := Algebra.ofId A D) (by
    rintro ⟨_, i, rfl⟩
    simpa [Algebra.ofId_apply] using ha.pow i)
  let J (n : ℤ) : FlasqueComplex.{u, v} k :=
    ⟨fun _ ↦ G.X n, fun _ ↦ 0, fun _ ↦ Limits.zero_comp, fun _ ↦ hG n⟩
  let p := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  let q := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C)
  let r := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B D)
  let t := CommAlgCat.ofHom (α.restrictScalars k)
  have hpq (n : ℤ) (x : G.obj n (.of k A)) : G.map n r (G.map n p x) = G.map n t (G.map n q x) := by
    rw [← G.map_comp, ← G.map_comp]
    refine congrArg (G.map n · x) (CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_))
    exact (IsScalarTower.algebraMap_apply A B D x).symm.trans (α.commutes x).symm
  have hsurj (u : G.obj n (.of k D)) : ∃ c b, G.map n t c - G.map n r b = u :=
    (J n).exists_map_sub_map_eq_of_away 0 hσ σ α u
  have hglue {b c} (h : G.map (n + 1) r b = G.map (n + 1) t c) :
      ∃ x, G.map (n + 1) p x = b ∧ G.map (n + 1) q x = c :=
    (J (n + 1)).exists_map_eq_of_away 0 hσ σ α h
  have hinj {x y} (h : G.map (n + 1 + 1) p x = G.map _ p y)
      (h' : G.map (n + 1 + 1) q x = G.map _ q y) : x = y :=
    (J (n + 1 + 1)).eq_of_map_eq_of_away 0 σ h h'
  obtain ⟨b, hB⟩ := hB
  obtain ⟨c, hC⟩ := hC
  obtain ⟨u, hD⟩ := hD
  -- classes with given restrictions, and classes that come from the intersection
  let P (i : Fin m × Fin m₁) (x : G.obj (n + 1 + 1) (.of k A)) : Prop :=
    G.d _ _ x = 0 ∧ (∃ y, G.d _ _ y = G.map _ p x - b i.1) ∧ ∃ y, G.d _ _ y = G.map _ q x - c i.2
  let Q (i : Fin m₂) (x : G.obj (n + 1 + 1) (.of k A)) : Prop :=
    ∃ y z, G.d _ _ y = G.map _ p x ∧ G.d _ _ z = G.map _ q x ∧ G.map _ t z - G.map _ r y = u i
  refine hasClassesLE_of_family (ι := (Fin m × Fin m₁) × Fin m₂) (by simp)
    (fun i ↦ Classical.epsilon (P i.1) + Classical.epsilon (Q i.2)) fun x hx ↦ ?_
  obtain ⟨i, y, hy⟩ := hB (G.map _ p x) (by rw [G.d_map, hx, map_zero])
  obtain ⟨j, z, hz⟩ := hC (G.map _ q x) (by rw [G.d_map, hx, map_zero])
  obtain ⟨hx₁, ⟨y₁, hy₁⟩, z₁, hz₁⟩ : P (i, j) (Classical.epsilon (P (i, j))) :=
    Classical.epsilon_spec ⟨x, hx, ⟨y, hy⟩, z, hz⟩
  set x₁ := Classical.epsilon (P (i, j))
  replace hy : G.d _ _ (y - y₁) = G.map _ p (x - x₁) := by
    rw [map_sub, hy, hy₁, sub_sub_sub_cancel_right, map_sub]
  replace hz : G.d _ _ (z - z₁) = G.map _ q (x - x₁) := by
    rw [map_sub, hz, hz₁, sub_sub_sub_cancel_right, map_sub]
  obtain ⟨l, w, hw⟩ := hD (G.map _ t (z - z₁) - G.map _ r (y - y₁)) (by
    rw [map_sub, G.d_map, G.d_map, hy, hz, hpq, sub_self])
  obtain ⟨z', y', rfl⟩ := hsurj w
  have hu : G.map _ t (z - z₁ - G.d _ _ z') - G.map _ r (y - y₁ - G.d _ _ y') = u l := by
    rw [map_sub, G.d_map, G.d_map] at hw
    rw [map_sub _ (z - z₁), map_sub _ (y - y₁), sub_sub_sub_comm, hw, sub_sub_cancel]
  replace hy : G.d _ _ (y - y₁ - G.d _ _ y') = G.map _ p (x - x₁) := by
    rw [map_sub, G.d_d, sub_zero, hy]
  replace hz : G.d _ _ (z - z₁ - G.d _ _ z') = G.map _ q (x - x₁) := by
    rw [map_sub, G.d_d, sub_zero, hz]
  obtain ⟨y₂, z₂, hy₂, hz₂, hu₂⟩ : Q l (Classical.epsilon (Q l)) :=
    Classical.epsilon_spec ⟨x - x₁, _, _, hy, hz, hu⟩
  obtain ⟨a', hay, haz⟩ := hglue (b := y - y₁ - G.d _ _ y' - y₂) (c := z - z₁ - G.d _ _ z' - z₂) (by
    rw [map_sub _ _ y₂, map_sub _ _ z₂, eq_comm, ← sub_eq_zero, sub_sub_sub_comm, hu, hu₂,
      sub_self])
  refine ⟨((i, j), l), a', hinj ?_ ?_⟩
  · rw [← G.d_map, hay, map_sub, hy, hy₂, ← map_sub, sub_sub]
  · rw [← G.d_map, haz, map_sub, hz, hz₂, ← map_sub, sub_sub]

omit [CommRing A] [Algebra k A] in
include hG in
/-- The number of cohomology classes at a finite product. -/
theorem HasClassesLE.pi {ι : Type u} [Fintype ι] {A : ι → Type u} [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] {n : ℤ} {m : ι → ℕ} (h : ∀ i, HasClassesLE G n (m i) (.of k (A i))) :
    HasClassesLE G n (∏ i, m i) (.of k (∀ i, A i)) := by
  classical
  choose b hb using h
  have hpi (n : ℤ) : Function.Bijective fun (y : G.obj n (.of k (∀ i, A i))) i ↦
      G.map n (CommAlgCat.ofHom (Pi.evalAlgHom k A i)) y := bijective_pi_of_isFlasque (hG n) A
  choose c hc using fun f : ∀ i, Fin (m i) ↦ (hpi (n + 1)).2 fun i ↦ b i (f i)
  refine hasClassesLE_of_family (by simp) c fun x hx ↦ ?_
  choose f y hy using fun i ↦ hb i (G.map _ (CommAlgCat.ofHom (Pi.evalAlgHom k A i)) x) (by
    rw [G.d_map, hx, map_zero])
  obtain ⟨z, hz⟩ := (hpi n).2 y
  refine ⟨f, z, (hpi (n + 1)).1 (funext fun i ↦ ?_)⟩
  have hz : G.map n (CommAlgCat.ofHom (Pi.evalAlgHom k A i)) z = y i := congrFun hz i
  have hc : G.map (n + 1) (CommAlgCat.ofHom (Pi.evalAlgHom k A i)) (c f) = b i (f i) :=
    congrFun (hc f) i
  change G.map _ _ _ = G.map _ _ _
  rw [← G.d_map, hz, hy, map_sub, hc]

end MayerVietoris

end ComparisonTheorems.GeometricCanonicalBasis
