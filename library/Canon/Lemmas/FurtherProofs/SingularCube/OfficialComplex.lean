/-
The complex of all changes of the links of a cube of resolutions, with the official maps.
-/
import Canon.InstantonFloer.CubeComplex
import Canon.Lemmas.FurtherProofs.SingularCube.FaceHomology
import Canon.Lemmas.FurtherProofs.SingularCube.OfMaps
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialCube
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialTimes
import Canon.Lemmas.FurtherProofs.SingularCube.RealizationComplex
import Canon.Lemmas.FurtherProofs.SingularDetection.Unknot

/-!
# The complex of all changes of the links of a cube of resolutions

The instanton chain groups of the links of a cube of resolutions are those of the links of a cube,
and the official maps between them are the numbers of solutions for families which are given in
advance.  Then there is a complex of all changes which has these groups and maps at the resolutions.
So the first page of the official cube complex is the Khovanov complex, and its homology is that of
the highest link.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization.IsComplexOf`: the complex.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isComplexOf`: it exists.
* `FurtherProofs.SingularCube.SaddleCube.Realization.IsComplexOf.exists_firstDifferential_eq`,
  `FurtherProofs.SingularCube.SaddleCube.Realization.IsComplexOf.exists_isCubeComplexOf`: its
  page and its homology.
-/

open Diagram Function GaugeAnalysis GaugeAnalysis.CubePages KhovanovB Manifold Metric Set SingularInstanton
open scoped ContDiff Manifold Quaternion Topology
open FurtherProofs.InstantonKnot (Slab lastSign productSign frameSign)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

variable {P : PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings}

/-- The maps `f` are a complex of all changes which has the official groups, differentials and maps
`m` at the resolutions. -/
structure SaddleCube.Realization.IsComplexOf (R : Z.Realization 5) (X : ResolutionCubeData P o)
    (f : ∀ v w, (R.vertex v).Chain →+ (R.vertex w).Chain)
    (c : ∀ v : P.Crossing → Fin 2,
      FloerChain (X.aux v) (X.field v) ≃+ (R.vertex (raise _ v)).Chain)
    (m : ∀ v u : P.Crossing → Fin 2, u < v →
      FloerChain (X.aux v) (X.field v) →+ FloerChain (X.aux u) (X.field u)) : Prop where
  apply_self (v) : f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • (R.vertex v).boundary
  eq_zero (v w) : ¬w ≤ v → f v w = 0
  isComplexOn (k : P.Crossing) : IsComplexOn f (corner _ k ∪ corner _ (k + 1))
  isExactOn (k : P.Crossing) : ∀ v ∈ corner _ k, IsExactOn f (line k v)
  isEdge (u : P.Crossing → Fin 2) (i : P.Crossing) : u i = 0 →
    R.IsEdge (embed (raise _ (update u i 1))) (embed (raise _ u))
      (inducedHom _ _ (f (raise _ (update u i 1)) (raise _ u)))
  map_differential (v x) : c v (floerDifferential (X.aux v) (X.field v) x) =
    (R.vertex (raise _ v)).boundary (c v x)
  map_apply (v u h x) : c u (m v u h x) = pairSign v u • f (raise _ v) (raise _ u) (c v x)
  edge_eq (u : P.Crossing → Fin 2) (i : P.Crossing) (hi : u i = 0) :
    m (update u i 1) u (lt_update hi) =
      cobordismChainMap (X.cobordism (update u i 1) u (le_update_one u i))
        (X.complex (update u i 1) u (le_update_one u i))
        (X.hasNoClosedComponent (update u i 1) u (le_update_one u i))
        (X.isRegular (update u i 1) u (le_update_one u i))
        ⟨X.base (update u i 1), X.base_isFraming (update u i 1)⟩
        ⟨X.base u, X.base_isFraming u⟩

namespace SaddleCube.Realization

variable {R : Z.Realization 5} {X : ResolutionCubeData P o}
  {f : ∀ v w, (R.vertex v).Chain →+ (R.vertex w).Chain}
  {c : ∀ v : P.Crossing → Fin 2, FloerChain (X.aux v) (X.field v) ≃+ (R.vertex (raise _ v)).Chain}
  {m : ∀ v u : P.Crossing → Fin 2, u < v →
    FloerChain (X.aux v) (X.field v) →+ FloerChain (X.aux u) (X.field u)}

namespace IsComplexOf

variable (h : R.IsComplexOf X f c m)
include h

/-- The official differentials and maps, with their signs, are those of the complex. -/
private theorem apply_signedMap (v u x) :
    c u (signedMap (fun v => floerDifferential (X.aux v) (X.field v)) (fun v u h =>
      ((-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Finset.Iio i, (u l : ℕ)) : ℤ) • m v u h) v u x) =
        f (raise _ v) (raise _ u) (c v x) := by
  by_cases h1 : u < v
  · have h2 : ((-1 : ℤ) ^ cubeExponent v u * (-1) ^ (∑ i ∈ differing v u,
        ∑ l ∈ Finset.Iio i, (u l : ℕ))) = pairSign v u := by
      rw [pairSign, mul_comm, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one]
    rw [signedMap_of_lt h1, smul_smul, h2]
    refine (map_zsmul (c u) _ (m v u h1 x)).trans ?_
    rw [h.map_apply, Units.smul_def, smul_smul, Int.units_coe_mul_self, one_smul]
  · by_cases h2 : v = u
    · subst h2
      rw [signedMap_self, h.apply_self]
      exact (map_zsmul (c v) _ (floerDifferential (X.aux v) (X.field v) x)).trans
        (congrArg _ (h.map_differential v x))
    · have h3 : ¬u ≤ v := fun h' => h1 (h'.lt_of_ne' h2)
      rw [signedMap_eq_zero h3, h.eq_zero _ _ fun h' => h3 h']
      exact map_zero _

/-- The maps between the resolutions are a complex. -/
private theorem isComplexOn_univ :
    IsComplexOn (fun v w => f (raise P.numCrossings v) (raise P.numCrossings w)) Finset.univ := by
  rcases isEmpty_or_nonempty P.Crossing with h0 | ⟨⟨k⟩⟩
  · have : Unique (P.Crossing → Fin 2) := Pi.uniqueOfIsEmpty _
    intro v _ w _ x
    obtain rfl := Subsingleton.elim v w
    obtain ⟨x, rfl⟩ := (c v).surjective x
    rw [Fintype.sum_subsingleton _ v, ← h.apply_signedMap, ← h.apply_signedMap, signedMap_self]
    simp [floerDifferential_floerDifferential]
  · have hk : P.numCrossings - 1 < P.numCrossings := by have := k.2; omega
    refine isComplexOn_raise h.eq_zero ?_ (h.isComplexOn ⟨_, hk⟩)
    rw [Nat.sub_add_cancel (by omega)]
    exact Finset.subset_union_right

/-- **The first page** is the Khovanov complex. -/
theorem exists_firstDifferential_eq
    (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ (R.vertex (raise _ v)).homology)
    (hφ : ∀ (u : P.Crossing → Fin 2) i, u i = 0 → ∀ F,
      R.IsEdge (embed (raise _ (update u i 1))) (embed (raise _ u)) F →
        ∃ ε : ℤˣ, ∀ g, F (φ _ g) = ε • φ u (edgeMap _ u i g)) :
    ∃ e : (DirectSum (P.Crossing → Fin 2) fun v =>
          unreducedHomology (X.ball v) (X.aux v) (X.field v)) ≃+ (EnhancedState P.mirror → ℤ),
      ∀ x, e (X.firstDifferential x) = differential ℤ P.mirror (e x) := by
  let D (v) := (R.vertex (raise P.numCrossings v)).boundary
  let g (v w) := f (raise P.numCrossings v) (raise P.numCrossings w)
  have hD (v) : g v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D v := h.apply_self _
  have hg (v w) (h' : ¬w ≤ v) : g v w = 0 := h.eq_zero _ _ fun h'' => h' h''
  obtain ⟨φ, -, hφ⟩ := exists_forall_eq_edgeMap_of_anticommute _ (fun _ _ _ _ hij hi hj hw x =>
    homMap_add_homMap hD hg h.isComplexOn_univ hij hi hj rfl rfl hw x) φ
      fun u i hi => hφ u i hi _ (h.isEdge u i hi)
  obtain ⟨e, hedge⟩ := exists_equiv_forall_edge c isMetricOrientation_sum h.apply_signedMap hD hg
    h.isComplexOn_univ
  exact exists_cubeDifferential_eq _ (fun v => (φ v).trans (e v).symm) fun u i hi g =>
    (e u).injective <| by
      have h' := hedge u i hi ((e _).symm (φ _ g))
      rw [h.edge_eq u i hi, (e _).apply_symm_apply] at h'
      exact h'.trans ((hφ u i hi g).trans ((e u).apply_symm_apply _).symm)

/-- **The cube complex of the official maps** has the homology of the highest link. -/
theorem exists_isCubeComplexOf :
    ∃ (C : Type) (_ : AddCommGroup C) (d : C →ₗ[ℤ] C) (_ : d ∘ₗ d = 0) (F : ℤ → Submodule ℤ C),
      IsCubeComplexOf (fun v => floerDifferential (X.aux v) (X.field v)) (fun v u h =>
        ((-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Finset.Iio i, (u l : ℕ)) : ℤ) • m v u h) d F ∧
        Nonempty ((↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
          (R.vertex fun _ => 2).homology) := by
  obtain ⟨e₁⟩ := nonempty_homology_corner_equiv h.eq_zero h.isComplexOn h.isExactOn
  obtain ⟨e₂⟩ := nonempty_homology_singleton_equiv (f := f) (h.apply_self fun _ => 2)
  obtain ⟨e₃⟩ := nonempty_homology_comp_equiv (f := f) (raise P.numCrossings) Finset.univ
  obtain ⟨e₄⟩ := nonempty_homology_equiv_of_equiv (S := Finset.univ)
    (f := fun v w => f (raise P.numCrossings v) (raise P.numCrossings w)) c h.apply_signedMap
  obtain ⟨C, _, d, hd, F, hF, ⟨E⟩⟩ := SingularCube.exists_isCubeComplexOf
    (isComplexOn_of_equiv c h.apply_signedMap h.isComplexOn_univ)
  rw [corner_zero, corner_self] at e₁
  exact ⟨C, _, d, hd, F, hF, ⟨E.trans (e₄.trans (e₃.symm.trans (e₁.symm.trans e₂)))⟩⟩

end IsComplexOf

section Existence

variable {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
    (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) 4} {F : QuaternionBundle T}
  {r a b : ℝ}

/-- **The complex of all changes with the official maps** exists, if these are the numbers of
solutions for a system of families, up to the official orientation of the times and signs `κ`.  The
signs of the necks determine these signs. -/
theorem exists_isComplexOf (h : Nonempty (R.vertex 0).Generator)
    {U : Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hT : (R.frame.remodel c₀).IsPositive T (.refl _)) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : (R.bundle.remodel c₀).IsCovered F.toMetricBundle (.refl _) U)
    {K : ∀ v : P.Crossing → Fin 6, Wall F (R.slice (pictures v)).datum r}
    (hUK : ∀ v, ∀ x ∈ (K v).core, U x = .refl ℝ ℍ[ℝ])
    (hK : ∀ v (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (K v).place p = 4 * (r + 4) * (p.1 - R.graph v p.2))
    (hK' : ∀ v (p : ℝ × (R.slice (pictures v)).Space), (K v).map p =
      (R.graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
    {H : P.Crossing × Fin 4 → FloerSlice} {J : ∀ z, Wall F (H z).datum r} {Y : CubeParts K J}
    {V : ∀ z, Family (Y.inside z).bundle Unit} {L : Slab r} {B : Set (P.Crossing → Fin 6)}
    {G : ∀ ⦃v u⦄ (h : u < v), Family (Y.passage h).bundle (Times (changes v u))}
    (hG : Y.IsSystem L b B G) (hB : ∀ v : P.Crossing → Fin 2, embed (raise _ v) ∈ B) (hb : 0 ≤ b)
    (ha : b + 14 * ((P.numCrossings : ℝ) + 1) ≤ a) (hL : a + 7 ≤ L.lower) (hr : L.upper + 2 ≤ r)
    (hV : ∀ z, (Y.inside z).IsComplete (V z) 7)
    (hV' : ∀ z, (V z).HasDimensionsAlong (Y.inside z).ends ⊤ 1)
    (hS : ∀ ⦃z z' v w w' u⦄ (h : IsTriple z z' v w w' u), ∃ (P : Family (Y.passage h.lt).bundle ℝ)
      (hP : WallPart.IsSweep (Y.pairNeck h.happenBetween_first) (Y.pairNeck h.happenBetween_last) L
        (V z) (V z') P a), IsHomologyIso (R.slice (pictures v)).boundary
          (R.slice (pictures u)).boundary (ofMatrix fun x y =>
            (Y.passage h.lt).signs.number hP.isAlmostComplete.isIn.toIsOver univ
              (limits (fun _ => x) fun _ => y)))
    {κ : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → ℤˣ}
    (hκ : ∀ ⦃v w u : P.Crossing → Fin 2⦄ (h : embed (raise _ u) < embed (raise _ w))
      (h' : embed (raise _ w) < embed (raise _ v)), ∃ χ : ℤˣ, (Y.neck h h').IsSign L (fun _ => χ) ∧
        (κ v w * κ w u * κ v u : ℤ) = -(productSign Unit ℝ * lastSign Unit) * χ)
    (hc : ∀ v x, c v (floerDifferential (X.aux v) (X.field v) x) =
      (R.vertex (raise _ v)).boundary (c v x))
    (hm : ∀ ⦃v u⦄ (h : u < v) (d : ℕ), d + 1 = (differing v u).card → ∀ x, c u (m v u h x) =
      (κ v u * (TranslationFamily.quotientSign d * (-1) ^ (d * (d - 1) / 2)) *
        frameSign (timesBasis h) : ℤ) • ofMatrix ((Y.passage (embed_raise_lt.2 h)).number
          (hG.isComplete (embed_raise_lt.2 h) (hB v))) (c v x))
    (hedge : ∀ (u : P.Crossing → Fin 2) (i : P.Crossing) (hi : u i = 0),
      m (update u i 1) u (lt_update hi) =
        cobordismChainMap (X.cobordism (update u i 1) u (le_update_one u i))
          (X.complex (update u i 1) u (le_update_one u i))
          (X.hasNoClosedComponent (update u i 1) u (le_update_one u i))
          (X.isRegular (update u i 1) u (le_update_one u i))
          ⟨X.base (update u i 1), X.base_isFraming (update u i 1)⟩
          ⟨X.base u, X.base_isFraming u⟩) : ∃ f c, R.IsComplexOf X f c m := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_signs P.numCrossings
  obtain ⟨f, η, h1, h2, h3, h4, h5, h6⟩ := R.exists_complex_of_isSystem h hT hU hF hUK hK hK' hG hb
    ha hL hr hV hV' hS (σ := fun v u => κ v u * σ v u) fun v w u h h' _ => by
      obtain ⟨χ, hχ, h1⟩ := hκ h h'
      refine ⟨χ, hχ, ?_⟩
      have h2 := hσ' h h'
      have h3 := InstantonKnot.lastSign_mul_self Unit
      rw [Units.val_mul, Units.val_mul, Units.val_mul]
      linear_combination (κ v w * κ w u * κ v u : ℤ) * h2 -
        lastSign Unit * (-1) ^ (∑ k, (u k : ℕ)) * (isCut_changes h h').sign * h1 +
        (-1) ^ (∑ k, (u k : ℕ)) * productSign Unit ℝ * χ * (isCut_changes h h').sign * h3
  let e (v) : FloerChain (X.aux v) (X.field v) ≃+ (R.vertex (raise _ v)).Chain :=
    (c v).trans (DistribMulAction.toAddEquiv _ (η v))
  have he (v x) : e v x = η v • c v x := rfl
  refine ⟨f, e, h1, h2, h3, h4, h5, fun v x => ?_, fun v u h x => ?_, hedge⟩
  · rw [he, he, hc, Units.smul_def, Units.smul_def, map_zsmul]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (differing_nonempty h).card_pos
    have h7 := congrArg Units.val (Int.units_mul_self (η v))
    have h8 := congrArg Units.val (Int.units_mul_self (pairSign v u))
    rw [Units.val_mul, Units.val_one] at h7 h8
    rw [he, he, hm h d hd.symm, h6 (embed_raise_lt.2 h) (hB v), AddMonoidHom.smul_apply,
      Units.smul_def, Units.smul_def, Units.smul_def, map_zsmul, smul_smul, smul_smul, smul_smul,
      Units.val_mul, hσ h d hd.symm]
    congr 1
    linear_combination -(η u * (κ v u * (TranslationFamily.quotientSign d *
      (-1) ^ (d * (d - 1) / 2)) * frameSign (timesBasis h)) : ℤ) *
        (pairSign v u * pairSign v u * h7 + h8)

end Existence

end SaddleCube.Realization

end FurtherProofs.SingularCube
