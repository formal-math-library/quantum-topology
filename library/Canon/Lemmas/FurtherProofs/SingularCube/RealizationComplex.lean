/-
The complex of all changes of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeMaps
import Canon.Lemmas.FurtherProofs.SingularCube.RealizationSurface

/-!
# The complex of all changes of a cube

The graphs of the links of a cube are walls of a bundle over the surface of all changes.  If there
is another wall round each two successive changes, then the surface is cut into parts.  If moreover
three successive changes in one ball have a sweep which is an isomorphism on homology, then there is
a complex of the cube which is exact along its lines.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.nonempty_passage`,
  `FurtherProofs.SingularCube.SaddleCube.Realization.exists_cubeParts`: the parts.
* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_complex_of_isSystem`,
  `FurtherProofs.SingularCube.SaddleCube.Realization.exists_complex_of_isSweep`: the complex.
-/

open Metric Set Manifold Function
open scoped ContDiff Manifold Quaternion Topology
open FurtherProofs.InstantonKnot (Slab)
open SingularInstanton (inducedHom)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

variable {N : ℕ} {X : SaddleCube N}

/-- Changes of the model keep the local groups. -/
private theorem isLocallyDouble_remodel
    {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
    (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) :=
  ConeManifold.isLocallyDouble (D := D)

namespace SaddleCube.Realization

variable {m : ℕ} (R : X.Realization (m + 1))
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube (m + 1))))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube (m + 1))))]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
    (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube (m + 1)))) 4}
  {F : QuaternionBundle T} {r c : ℝ}
  {K : ∀ v : Fin N → Fin (m + 2), Wall F (R.slice (pictures v)).datum r}
  {H : Fin N × Fin m → FloerSlice} {J : ∀ z, Wall F (H z).datum r}

/-- The part between two links is compact. -/
private theorem isCompact_between (v u : Fin N → Fin (m + 2)) :
    IsCompact {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      R.graph v p.2 ≤ p.1 ∧ p.1 ≤ R.graph u p.2} := by
  have hg (v) : Continuous (R.graph v) := (R.graph v).contMDiff.continuous
  obtain ⟨a, ha⟩ := (isCompact_range (hg v)).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range (hg u)).bddAbove
  refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (s := Icc a b ×ˢ univ) ?_
    fun p hp => ⟨⟨(ha ⟨p.2, rfl⟩).trans hp.1, hp.2.trans (hb ⟨p.2, rfl⟩)⟩, trivial⟩
  exact (isClosed_le ((hg v).comp continuous_snd) continuous_fst).inter
    (isClosed_le continuous_fst ((hg u).comp continuous_snd))

/-- **The part between two links** along whose graphs there are walls. -/
theorem nonempty_passage (hr : 0 < r) {v u : Fin N → Fin (m + 2)} (h : u < v)
    {K : Wall F (R.slice (pictures v)).datum r} {K' : Wall F (R.slice (pictures u)).datum r}
    (hK : ∀ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      K.place p = 4 * (r + 4) * (p.1 - R.graph v p.2))
    (hK' : ∀ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      K'.place p = 4 * (r + 4) * (p.1 - R.graph u p.2))
    (hKK' : K.AreApart K' 1 1) : Nonempty (Passage K K') := by
  have hr' : 0 < 4 * (r + 4) := by linarith
  let q : ℝ := (r + 3) / (4 * (r + 4))
  have hq : 4 * (r + 4) * q = r + 3 := mul_div_cancel₀ _ hr'.ne'
  have hq0 : 0 < q := div_pos (by linarith) hr'
  have hq1 : q < 1 := (div_lt_one hr').2 (by linarith)
  have h1 {v} {K : Wall F (R.slice (pictures v)).datum r}
      (hK : ∀ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        K.place p = 4 * (r + 4) * (p.1 - R.graph v p.2))
      (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      (-(r + 3) < K.place p ↔ R.graph v p.2 + -q < p.1) ∧
        (K.place p < r + 3 ↔ p.1 < R.graph v p.2 + q) := by
    rw [hK, ← hq, ← mul_neg, mul_lt_mul_iff_right₀ hr', mul_lt_mul_iff_right₀ hr',
      sub_lt_iff_lt_add']
    refine ⟨?_, .rfl⟩
    constructor <;> intro h <;> linarith
  have h2 (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      0 ≤ K.place p ∧ K'.place p ≤ 0 ↔ R.graph v p.2 ≤ p.1 ∧ p.1 ≤ R.graph u p.2 := by
    rw [hK, hK', mul_nonneg_iff_of_pos_left hr', sub_nonneg, ← neg_nonneg, ← mul_neg,
      mul_nonneg_iff_of_pos_left hr', neg_sub, sub_nonneg]
  refine Passage.nonempty hr.le hKK' ?_ fun V hV ⟨x, hxV, hx⟩ => ?_
  · exact Eq.subst (motive := IsCompact (X := ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (Set.ext fun p => (h2 p).symm) (R.isCompact_between v u)
  · obtain ⟨p, hpV, h5, h6, h7⟩ := R.exists_mem_of_isClopenOnStratumAt h (a := -q) (b := q) (ε := q)
      (by rwa [abs_neg, abs_of_pos hq0]) (by rw [abs_of_pos hq0]; exact hq1.le) (by linarith)
      (V := V) (fun p hp hp' => by
        obtain ⟨e, he⟩ := R.bundle.isIdentification_remodel c₀ p trivial
        exact (hV p ((h1 hK p).1.2 hp) ((h1 hK' p).2.2 hp')).preimage he.toIsLift)
      hxV ((h1 hK x).1.1 hx.1) ((h1 hK' x).2.1 hx.2)
    exact ⟨p, hpV, (h1 hK p).1.2 h5, (h1 hK' p).2.2 h7, .inl ((h1 hK p).2.2 h6)⟩

/-- **The walls of a cube cut the surface** of all changes into parts. -/
theorem exists_cubeParts (hr : 0 < r)
    (hK : ∀ v (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (K v).place p = 4 * (r + 4) * (p.1 - R.graph v p.2))
    (hKK : ∀ ⦃v u⦄, u < v → (K v).AreApart (K u) 1 1)
    (hJ : ∀ z, ∀ v ∈ tower (m + 1) z.1, (z.2 : ℕ) + 2 ≤ v z.1 → (J z).AreApart (K v) 1 (-1))
    (hJ' : ∀ z, ∀ v ∈ tower (m + 1) z.1, (v z.1 : ℕ) ≤ z.2 → (J z).AreApart (K v) 1 1)
    (I : ∀ z, WallPart (fun _ : Unit => J z) fun _ => 1) : ∃ Y : CubeParts K J, Y.inside = I := by
  obtain ⟨Y, -, hY⟩ := CubeParts.exists_passage_eq hr hKK hJ hJ' I fun v u h =>
    (R.nonempty_passage hr h (hK v) (hK u) (hKK h)).some
  exact ⟨Y, hY⟩

/-- **The complex of all changes with given families** exists if three successive changes in one
ball have a sweep which is an isomorphism on homology.  Between the links of a system the maps are
the numbers of solutions.  The signs of the necks determine the signs `σ` of these maps, up to signs
`η` of the links. -/
theorem exists_complex_of_isSystem (R : X.Realization 5)
    [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
    [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
    (h : Nonempty (R.vertex 0).Generator)
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4} {F : QuaternionBundle T}
    {U : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hT : (R.frame.remodel c₀).IsPositive T (.refl _)) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : (R.bundle.remodel c₀).IsCovered F.toMetricBundle (.refl _) U)
    {K : ∀ v : Fin N → Fin 6, Wall F (R.slice (pictures v)).datum r}
    (hUK : ∀ v, ∀ x ∈ (K v).core, U x = .refl ℝ ℍ[ℝ])
    (hK : ∀ v (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (K v).place p = 4 * (r + 4) * (p.1 - R.graph v p.2))
    (hK' : ∀ v (p : ℝ × (R.slice (pictures v)).Space), (K v).map p =
      (R.graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
    {H : Fin N × Fin 4 → FloerSlice} {J : ∀ z, Wall F (H z).datum r} {Y : CubeParts K J}
    {V : ∀ z, Family (Y.inside z).bundle Unit} {L : Slab r} {b : ℝ} {B : Set (Fin N → Fin 6)}
    {G : ∀ ⦃v u⦄ (h : u < v), Family (Y.passage h).bundle (Times (changes v u))}
    (hG : Y.IsSystem L b B G) (hb : 0 ≤ b) (hc : b + 14 * ((N : ℝ) + 1) ≤ c)
    (hL : c + 7 ≤ L.lower) (hr : L.upper + 2 ≤ r) (hV : ∀ z, (Y.inside z).IsComplete (V z) 7)
    (hV' : ∀ z, (V z).HasDimensionsAlong (Y.inside z).ends ⊤ 1)
    (hS : ∀ ⦃z z' v w w' u⦄ (h : IsTriple z z' v w w' u), ∃ (P : Family (Y.passage h.lt).bundle ℝ)
      (hP : WallPart.IsSweep (Y.pairNeck h.happenBetween_first) (Y.pairNeck h.happenBetween_last) L
        (V z) (V z') P c), IsHomologyIso (R.slice (pictures v)).boundary
          (R.slice (pictures u)).boundary (ofMatrix fun x y =>
            (Y.passage h.lt).signs.number hP.isAlmostComplete.isIn.toIsOver univ
              (limits (fun _ => x) fun _ => y))) {σ : (Fin N → Fin 2) → (Fin N → Fin 2) → ℤˣ}
    (hσ : ∀ ⦃v w u : Fin N → Fin 2⦄ (h : embed (raise N u) < embed (raise N w))
      (h' : embed (raise N w) < embed (raise N v)), embed (raise N v) ∈ B → ∃ χ : ℤˣ,
        (Y.neck h h').IsSign L (fun _ => χ) ∧ (σ v w * σ w u * σ v u : ℤ) =
          (-1) ^ (∑ k, (u k : ℕ)) * InstantonKnot.productSign Unit ℝ * χ *
            (isCut_changes h h').sign) :
    ∃ (f : ∀ v w, (R.vertex v).Chain →+ (R.vertex w).Chain) (η : (Fin N → Fin 2) → ℤˣ),
      (∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • (R.vertex v).boundary) ∧
      (∀ v w, ¬w ≤ v → f v w = 0) ∧
      (∀ k : Fin N, IsComplexOn f (corner N k ∪ corner N (k + 1))) ∧
      (∀ k : Fin N, ∀ v ∈ corner N k, IsExactOn f (line k v)) ∧
      (∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 →
        R.IsEdge (embed (raise N (update u i 1))) (embed (raise N u))
          (inducedHom _ _ (f (raise N (update u i 1)) (raise N u)))) ∧
      ∀ ⦃v u : Fin N → Fin 2⦄ (h : embed (raise N u) < embed (raise N v))
        (hv : embed (raise N v) ∈ B), f (raise N v) (raise N u) =
          (η v * η u * σ v u : ℤ) • ofMatrix ((Y.passage h).number (hG.isComplete h hv)) := by
  have h0 : Nonempty (R.slice (pictures 0)).Generator := h
  obtain ⟨f, η, h1, h2, h3, h4, h5, h6⟩ := hG.exists_complex (S := fun v => R.slice (pictures v))
    (isLocallyDouble_remodel _) hb hc hL hr hV hV' hS hσ
  refine ⟨f, η, h1, h2, h3, h4, fun u i hi => R.isEdge_of_walls ?_ hT hU hF ?_ hUK hK hK'
    fun hδ hδ' => h5 u i hi hδ hδ', h6⟩
  · have h6 : u < update u i 1 := lt_update_self_iff.2 (by rw [hi]; exact one_pos)
    exact ⟨fun k => h6.1 k, fun h => h6.2 fun k => h k⟩
  · linarith [L.nonneg, L.lt, N.cast_nonneg (α := ℝ)]

/-- **The complex of all changes** exists if three successive changes in one ball have a sweep which
is an isomorphism on homology. -/
theorem exists_complex_of_isSweep (R : X.Realization 5)
    [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
    [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
    (h : Nonempty (R.vertex 0).Generator)
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4} {F : QuaternionBundle T}
    {U : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hT : (R.frame.remodel c₀).IsPositive T (.refl _)) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : (R.bundle.remodel c₀).IsCovered F.toMetricBundle (.refl _) U)
    {K : ∀ v : Fin N → Fin 6, Wall F (R.slice (pictures v)).datum r}
    (hUK : ∀ v, ∀ x ∈ (K v).core, U x = .refl ℝ ℍ[ℝ])
    (hK : ∀ v (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (K v).place p = 4 * (r + 4) * (p.1 - R.graph v p.2))
    (hK' : ∀ v (p : ℝ × (R.slice (pictures v)).Space), (K v).map p =
      (R.graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
    {H : Fin N × Fin 4 → FloerSlice} {J : ∀ z, Wall F (H z).datum r} {Y : CubeParts K J}
    {V : ∀ z, Family (Y.inside z).bundle Unit} {L : Slab r} (hc : 14 * ((N : ℝ) + 1) ≤ c)
    (hL : c + 7 ≤ L.lower) (hr : L.upper + 2 ≤ r) (hV : ∀ z, (Y.inside z).IsComplete (V z) 7)
    (hV' : ∀ z, (V z).HasDimensionsAlong (Y.inside z).ends ⊤ 1)
    (hS : ∀ ⦃z z' v w w' u⦄ (h : IsTriple z z' v w w' u), ∃ (P : Family (Y.passage h.lt).bundle ℝ)
      (hP : WallPart.IsSweep (Y.pairNeck h.happenBetween_first) (Y.pairNeck h.happenBetween_last) L
        (V z) (V z') P c), IsHomologyIso (R.slice (pictures v)).boundary
          (R.slice (pictures u)).boundary (ofMatrix fun x y =>
            (Y.passage h.lt).signs.number hP.isAlmostComplete.isIn.toIsOver univ
              (limits (fun _ => x) fun _ => y))) :
    ∃ f : ∀ v w, (R.vertex v).Chain →+ (R.vertex w).Chain,
      (∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • (R.vertex v).boundary) ∧
      (∀ v w, ¬w ≤ v → f v w = 0) ∧
      (∀ k : Fin N, IsComplexOn f (corner N k ∪ corner N (k + 1))) ∧
      (∀ k : Fin N, ∀ v ∈ corner N k, IsExactOn f (line k v)) ∧
      ∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 →
        R.IsEdge (embed (raise N (update u i 1))) (embed (raise N u))
          (inducedHom _ _ (f (raise N (update u i 1)) (raise N u))) := by
  obtain ⟨f, -, h1, h2, h3, h4, h5, -⟩ := R.exists_complex_of_isSystem h hT hU hF hUK hK hK'
    (Y.isSystem_empty L) le_rfl ((zero_add _).trans_le hc) hL hr hV hV' hS (σ := fun _ _ => 1)
    fun _ _ _ _ _ h => h.elim
  exact ⟨f, h1, h2, h3, h4, h5⟩

end SaddleCube.Realization

end FurtherProofs.SingularCube
