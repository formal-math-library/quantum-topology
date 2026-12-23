/-
A neck with two generators gives the maps of a tube for many links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.LinkGrading
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.Coefficients
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.Natural
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.Surface

/-!
# Maps of tubes

A neck round a band separates its strands from the rest of a link.  If it has two generators, then
the tube along the band acts on the groups of all links which are the same near the neck.

## Main definition

* `FurtherProofs.Orbifold.Ground.LinkSlice.IsClassMap`: the map of a generator of the neck.

## Main result

* `FurtherProofs.Orbifold.Ground.exists_isTubeAction`: a neck gives the maps of a tube.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ L M P : Set Y} {β : ℂ × ℝ → Y}

/-- The band of a link is one of all links which are the same near it. -/
theorem IsBand.congr (h : IsBand U M β)
    (hβ : β '' (closure bandRegion ×ˢ Icc (-1 / 2) (1 / 2)) ⊆ P) (hL : ∀ y ∈ P, y ∈ L ↔ y ∈ M) :
    IsBand U L β where
  toIsChartOff := h.toIsChartOff
  mem_iff {p} hp hp' := (hL _ (hβ ⟨p, ⟨subset_closure hp, by
    rw [neg_div]
    exact (abs_lt.1 hp').imp le_of_lt le_of_lt⟩, rfl⟩)).trans (h.mem_iff hp hp')

end FurtherProofs.SingularCube

namespace FurtherProofs.Orbifold

open GaugeAnalysis.CubePages SingularInstanton

/-- Multiples of a matrix. -/
theorem FloerSlice.homologyMap_zsmul {N K : FloerSlice} {A : Matrix N.Generator K.Generator ℤ}
    (hA : N.differential * A = A * K.differential) (k : ℤ) (x : N.homology) :
    homologyMap (k • A) x = k • homologyMap A x := by
  obtain ⟨z, rfl⟩ := classOf_surjective _ x
  have h1 : N.differential * (k • A) = k • A * K.differential := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hA]
  show inducedHom _ _ _ _ = k • inducedHom _ _ _ _
  rw [inducedHom_classOf (isChainHom_ofMatrix hA), inducedHom_classOf (isChainHom_ofMatrix h1),
    ← map_zsmul]
  refine congrArg _ (Subtype.ext (DFunLike.coe_injective ?_))
  show ⇑(SingularCube.ofMatrix (k • A) z.1) = ⇑(k • SingularCube.ofMatrix A z.1)
  rw [coe_ofMatrix, Finsupp.coe_smul, coe_ofMatrix, Matrix.vecMul_smul]

end FurtherProofs.Orbifold

namespace FurtherProofs.Orbifold.Ground.LinkSlice

open SingularCube SkeinTriangle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y}
  {O W : Set Y} {K₀ N N' : G.LinkSlice FloerSlice} {J : FloerSlice}
  {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × K₀.slice.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × K₀.slice.Space → ℝ} {β δ a b : ℝ}
  {hW : IsOpen W} {hGW : G.core ⊆ W} {hR : G.region ⊆ W}

/-- The map of a surface in another orbifold of the link. -/
private theorem IsMap.exists_apply_eq_smul [ConnectedSpace Y] (hO : IsOpen O)
    (hGO : closure G.region ⊆ O) {K : (K₀.ground hW hGW).LinkSlice FloerSlice} {D : Set (ℝ × Y)}
    (hD : IsSurface O G.link.zeros D a b N.link.zeros N.link.zeros)
    (hK : K.link.zeros = N.link.zeros) {e : N.slice.homology ≃+ K.slice.homology}
    (he : N.IsMap (LinkSlice.toGround hR K) (univ ×ˢ N.link.zeros) 0 1
      (e : N.slice.homology →+ K.slice.homology)) {m} (hm : N.IsMap N D a b m)
    {A : K.slice.homology →+ K.slice.homology}
    (hA : ∀ {m' : K.slice.homology →+ K.slice.homology},
      (LinkSlice.toGround hR K).IsMap (LinkSlice.toGround hR K) D a b m' →
        ∃ s : ℤˣ, ∀ z, m' z = s • A z) :
    ∃ s : ℤˣ, ∀ z, e (m z) = s • A (e z) := by
  have hD' : IsSurface O G.link.zeros D a b K.link.zeros K.link.zeros := hK ▸ hD
  obtain ⟨m', hm'⟩ : ∃ m' : K.slice.homology →+ K.slice.homology,
      (LinkSlice.toGround hR K).IsMap (LinkSlice.toGround hR K) D a b m' :=
    exists_isMap (K := LinkSlice.toGround hR K) (K' := LinkSlice.toGround hR K) hO hGO hD'
  obtain ⟨s, hs⟩ := hA hm'
  obtain ⟨r, hr⟩ := IsMap.comp_prod hO hGO hD hK hK he he hm hm'
  have h1 (z : N.slice.homology) : m' (e z) = r • e (m z) := hr z
  refine ⟨r * s, fun z => ?_⟩
  rw [mul_smul, ← hs, h1, smul_smul, Int.units_mul_self, one_smul]

variable (K₀ N c n f β hW hGW hR) in
/-- The map `θ` is `k` times that of the class `t` on the neck.  Its sign is that for which the map
of the class `t'` is the identity. -/
def IsClassMap (t t' : J.Generator) (k : ℤ) (θ : N.slice.homology →+ N.slice.homology) : Prop :=
  ∃ (K : (K₀.ground hW hGW).LinkSlice FloerSlice)
    (b : Entries (Sum.elim (fun _ : Unit => K.slice) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => K.slice) noSlice))
    (e : N.slice.homology ≃+ K.slice.homology) (s : ℤˣ), K.link.zeros = N.link.zeros ∧
    (K₀.self hW hGW).IsOuterCount K c n f β b ∧
    N.IsMap (LinkSlice.toGround hR K) (univ ×ˢ N.link.zeros) 0 1
      (e : N.slice.homology →+ K.slice.homology) ∧
    (∀ z, FloerSlice.homologyMap (outsideMatrix b t') z = s • z) ∧
    ∀ z, e (θ z) = s • k • FloerSlice.homologyMap (outsideMatrix b t) (e z)

variable {t t' : J.Generator} {k : ℤ} {θ : N.slice.homology →+ N.slice.homology}
  {θ' : N'.slice.homology →+ N'.slice.homology}

/-- The map of a surface, up to its sign. -/
private theorem exists_isClassMap [ConnectedSpace Y] (h : IsInnerNeck K₀.slice J c n f β δ)
    {A : Set K₀.slice.Space} (hA : IsCompact A) (hAW : A ⊆ K₀.point ⁻¹' W)
    (hf : ∀ t, ∀ z ∉ A, 1 ≤ f (t, z)) (hO : IsOpen O) (hGO : closure G.region ⊆ O)
    {K : (K₀.ground hW hGW).LinkSlice FloerSlice} (hK : K.link.zeros = N.link.zeros)
    {D : Set (ℝ × Y)} (hD : IsSurface O G.link.zeros D a b N.link.zeros N.link.zeros)
    (ht' : ∀ {e}, (K₀.self hW hGW).IsOuterCount K c n f β e →
      ∃ s : ℤˣ, ∀ z, FloerSlice.homologyMap (outsideMatrix e t') z = s • z)
    (ht : ∀ {e}, (K₀.self hW hGW).IsOuterCount K c n f β e →
      ∀ {m : K.slice.homology →+ K.slice.homology},
        (LinkSlice.toGround hR K).IsMap (LinkSlice.toGround hR K) D a b m →
          ∃ s : ℤˣ, ∀ z, m z = s • (k • FloerSlice.homologyMap (outsideMatrix e t)) z) :
    ∃ θ, K₀.IsClassMap N c n f β hW hGW hR t t' k θ ∧
      ∀ {m}, N.IsMap N D a b m → ∃ s : ℤˣ, ∀ z, θ z = s • m z := by
  obtain ⟨b, hb⟩ := exists_isOuterCount (K₀ := K₀.self hW hGW) h hA hAW hf K
  obtain ⟨e, he⟩ : ∃ e : N.slice.homology ≃+ K.slice.homology,
      N.IsMap (LinkSlice.toGround hR K) (univ ×ˢ N.link.zeros) 0 1
        (e : N.slice.homology →+ K.slice.homology) :=
    exists_addEquiv (K := N) (K' := LinkSlice.toGround hR K) hK
  obtain ⟨s, hs⟩ := ht' hb
  refine ⟨e.symm.toAddMonoidHom.comp
    (((s : ℤ) • k • FloerSlice.homologyMap (outsideMatrix b t)).comp e.toAddMonoidHom),
      ⟨K, b, e, s, hK, hb, he, hs, fun z => e.apply_symm_apply _⟩, fun {m} hm => ?_⟩
  obtain ⟨r, hr⟩ := he.exists_apply_eq_smul hO hGO hD hK hm (ht hb)
  refine ⟨s * r, fun z => e.injective ((e.apply_symm_apply _).trans ?_)⟩
  refine Eq.trans ?_ (map_zsmul e ((s * r : ℤˣ) : ℤ) (m z)).symm
  rw [hr]
  have h1 : (((s * r : ℤˣ) : ℤ) * (r : ℤ)) = s := by
    rw [← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  exact ((smul_smul ((s * r : ℤˣ) : ℤ) (r : ℤ) _).trans (congrArg (· • _) h1)).symm

/-- Multiples of the identity. -/
theorem IsClassMap.eq_smul (h : K₀.IsClassMap N c n f β hW hGW hR t t k θ) (z : N.slice.homology) :
    θ z = k • z := by
  obtain ⟨K, b, e, s, -, -, -, hs, hθ⟩ := h
  refine e.injective ((hθ z).trans ?_)
  rw [hs, smul_comm s, smul_smul s, Int.units_mul_self, one_smul]
  exact (map_zsmul e _ _).symm

/-- **Maps of surfaces commute** with those of the classes on the neck. -/
theorem IsClassMap.apply_comm [ConnectedSpace Y] (hN : K₀.IsClassMap N c n f β hW hGW hR t t' k θ)
    (hN' : K₀.IsClassMap N' c n f β hW hGW hR t t' k θ') (h : IsInnerNeck K₀.slice J c n f β δ)
    (hJ : J.IsEven) {A : Set K₀.slice.Space} (hA : IsCompact A) (hAW : A ⊆ K₀.point ⁻¹' W)
    (hf : ∀ t, ∀ z ∉ A, 1 ≤ f (t, z)) (hO : IsOpen O) (hGO : closure G.region ⊆ O)
    {D : Set (ℝ × Y)} (hD : IsSurface O G.link.zeros D a b N.link.zeros N'.link.zeros) {Q : Set Y}
    (hQ : IsOpen Q) (hWQ : closure W ⊆ Q)
    (hD' : IsSurface Q K₀.link.zeros D a b N.link.zeros N'.link.zeros)
    {m : N.slice.homology →+ N'.slice.homology} (hm : N.IsMap N' D a b m) (z : N.slice.homology) :
    m (θ z) = θ' (m z) := by
  obtain ⟨K, b₁, e, s, hK, hb, he, hs, hθ⟩ := hN
  obtain ⟨K', b₂, e', s', hK', hb', he', hs', hθ'⟩ := hN'
  rw [← hK, ← hK'] at hD'
  obtain ⟨m', hm'⟩ := exists_isMap (K := K) (K' := K') hQ hWQ hD'
  obtain ⟨q, hq⟩ := IsMap.exists_apply_outside (K₀ := K₀.self hW hGW) h hJ hA hAW hf hb hb' hm'
  obtain ⟨r, hr⟩ := IsMap.comp_prod hO hGO hD hK hK' he he' hm (hm'.toGround hR)
  have h1 (z : N.slice.homology) : e' (m z) = r • m' (e z) := by
    have h1 : m' (e z) = r • e' (m z) := hr z
    rw [h1, smul_smul, Int.units_mul_self, one_smul]
  set F := FloerSlice.homologyMap (outsideMatrix b₂ t)
  -- the signs of the two links and of the surface fit together
  have h2 : (s : ℤ) • F (m' (e z)) = (q * s' : ℤ) • F (m' (e z)) := by
    have h2 := hq t' (e z)
    rw [hs, hs', Units.smul_def, map_zsmul, smul_smul] at h2
    exact (map_zsmul F _ _).symm.trans ((congrArg F h2).trans (map_zsmul F _ _))
  refine e'.injective ?_
  rw [hθ', h1, h1, hθ]
  simp only [Units.smul_def, map_zsmul, hq, smul_smul]
  have h3 : (q : ℤ) * q = 1 := congrArg Units.val (Int.units_mul_self q)
  rw [show (r * (s * k * q) : ℤ) = r * k * q * s by ring, mul_smul, h2, smul_smul,
    show (r * k * q * (q * s') : ℤ) = s' * (k * r) * (q * q) by ring, h3, mul_one]

/-- **The degree** of the map is the difference of the degrees of the classes. -/
theorem IsClassMap.apply_mem_part (h : K₀.IsClassMap N c n f β hW hGW hR t t' k θ) (hJ : J.IsEven)
    {d : N.slice.Generator → ZMod 4} (hd : N.slice.datum.IsIndexDegree d)
    {d' : J.Generator → ZMod 4} (hd' : J.datum.IsIndexDegree d') {l l' : ZMod 4}
    (hl : d' t = d' t' + l) (hθ : ∀ i, ∀ z ∈ N.slice.part d i, θ z ∈ N.slice.part d (i + l'))
    {i : ZMod 4} {z : N.slice.homology} (hz : z ∈ N.slice.part d i) :
    θ z ∈ N.slice.part d (i + l) := by
  obtain ⟨K, b, e, s, -, hb, ⟨X, -, he⟩, hs, hθ'⟩ := h
  by_cases h0 : θ z = 0
  · exact h0 ▸ zero_mem _
  obtain ⟨d₁, hd₁⟩ := K.slice.datum.exists_isIndexDegree K.slice.isRegular
    K.slice.isLocallyDouble.hasIndexStep dvd_rfl
  obtain ⟨k₁, hk₁⟩ := he.exists_apply_mem_part hd hd₁
  obtain ⟨k₂, hk₂⟩ := hb.exists_degree hJ hd₁ hd'
  -- nonzero elements have one degree
  have h1 {i j : ZMod 4} {w : K.slice.homology} (hw : w ≠ 0) (hi : w ∈ K.slice.part d₁ i)
      (hj : w ∈ K.slice.part d₁ j) : i = j := by
    by_contra hij
    exact hw (AddSubgroup.disjoint_def.1 (FloerSlice.disjoint_part hd₁ hij) hi hj)
  have h2 : e z ∈ K.slice.part d₁ (i + k₁) := hk₁ i z hz
  have h3 : d' t' + k₂ = 0 := by
    have h3 := zsmul_mem (hk₂ t' _ _ h2) (s : ℤ)
    rw [hs, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul] at h3
    have hz : e z ≠ 0 := e.map_ne_zero_iff.2 fun hz => h0 (hz ▸ map_zero θ)
    exact left_eq_add.1 (h1 hz h2 h3)
  have h4 : l' = l := by
    have h5 : e (θ z) ∈ K.slice.part d₁ (i + l' + k₁) := hk₁ _ _ (hθ i z hz)
    have h6 : e (θ z) ∈ K.slice.part d₁ (i + k₁ + (d' t + k₂)) := by
      rw [hθ']
      exact zsmul_mem (zsmul_mem (hk₂ t _ _ h2) k) (s : ℤ)
    have h7 := h1 (e.map_ne_zero_iff.2 h0) h5 h6
    rw [hl] at h7
    linear_combination h7 + h3
  exact h4 ▸ hθ i z hz

end FurtherProofs.Orbifold.Ground.LinkSlice

namespace FurtherProofs.Orbifold.Ground

open SingularCube SkeinTriangle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {G : Ground Y}
  {O U L₀ M P W : Set Y} {σ : Set Y → G.LinkSlice FloerSlice}
  {δ : ∀ L, (σ L).slice.Generator → ZMod 4} {β : ℂ × ℝ → Y} {K₀ : G.LinkSlice FloerSlice}
  {J : FloerSlice} {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × K₀.slice.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × K₀.slice.Space → ℝ} {η ε : ℝ}
  {A : Set K₀.slice.Space}

private theorem units_smul_smul {B : Type*} [AddCommGroup B] (s ν : ℤˣ) (x : B) :
    (s * ν) • s • (ν : ℤ) • x = x := by
  rw [← Units.smul_def ν x, smul_smul, smul_smul, mul_assoc (s * ν), Int.units_mul_self, one_smul]

/-- **A neck round a band gives the maps of a tube** for all links which are `M` on the set `P`, if
it has two generators, whose degrees differ by two. -/
theorem exists_isTubeAction (hO : IsOpen O) (hGO : closure G.region ⊆ O) (hOU : O ⊆ U)
    (hL₀ : ∀ y ∈ O, y ∈ L₀ ↔ y ∈ G.link.zeros)
    (hσ : ∀ L, SingularCube.IsLink U L₀ L → (σ L).link.zeros = L)
    (hδ : ∀ L, (σ L).slice.datum.IsIndexDegree (δ L)) (hM : SingularCube.IsLink U L₀ M)
    (hN : ∀ k : ℤ, (∀ x : (σ M).slice.homology, ∃ y, k • y = x) → IsUnit k) (hP : IsOpen P)
    (hβP : β '' (closure bandRegion ×ˢ Icc (-1 / 2) (1 / 2)) ⊆ P) (hβ : IsBand U M β)
    (hK₀ : K₀.link.zeros = M) (hW : IsOpen W) (hGW : G.core ⊆ W) (hR : G.region ⊆ W)
    (hWP : closure W ⊆ O ∪ P)
    (hK : ∀ L, SingularCube.IsLink U L₀ L → (∀ y ∈ P, y ∈ L ↔ y ∈ M) →
      ∃ K : (K₀.ground hW hGW).LinkSlice FloerSlice, K.link.zeros = L)
    (h : IsInnerNeck K₀.slice J c n f η ε) (hη : η ≤ 3) (hJ : J.IsEven) (hA : IsCompact A)
    (hAW : A ⊆ K₀.point ⁻¹' W) (hf : ∀ t, ∀ z ∉ A, 1 ≤ f (t, z))
    (hfβ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ y, -(1 / 2) < f (t, y) →
      ((t, K₀.point y) ∈ tubeSurface β M ↔ K₀.point y ∈ M)) {θ₀ θ₁ : J.Generator}
    (hθ : ∀ θ, θ = θ₀ ∨ θ = θ₁)
    (hd : ∀ d : J.Generator → ZMod 4, J.datum.IsIndexDegree d → d θ₁ = d θ₀ + 2) :
    ∃ θ, (linkGroups hO hGO hOU hL₀ σ hσ).IsTubeAction (fun L => (σ L).slice.part (δ L)) β P M
      θ := by
  classical
  have hS {D : Set (ℝ × Y)} {a b : ℝ} {L L' : Set Y} (h : IsSurface U L₀ D a b L L') :
      IsSurface O G.link.zeros D a b L L' :=
    { h with mem_iff := fun {p} hp hpO => (h.mem_iff hp (hOU hpO)).trans (hL₀ _ hpO) }
  have hLM {L : Set Y} (hL : SingularCube.IsLink U L₀ L) (hLP : ∀ y ∈ P, y ∈ L ↔ y ∈ M) (y)
      (hy : y ∈ O ∪ P) : y ∈ L ↔ y ∈ M := hy.elim
    (fun hy => (hL.mem_iff (hOU hy)).trans (hM.mem_iff (hOU hy)).symm) (hLP y)
  -- the coefficients of the tube and of the identity
  obtain ⟨dJ, hdJ⟩ := J.datum.exists_isIndexDegree J.isRegular J.isLocallyDouble.hasIndexStep
    dvd_rfl
  have hη' : (-3 : ℝ) ≤ -η := by linarith
  have h3 : (-3 : ℝ) < 3 := by norm_num
  obtain ⟨m₀, hm₀⟩ := LinkSlice.exists_isMap (K := K₀) (K' := K₀) hO hGO (by
    rw [hK₀]
    exact hS (hβ.isSurface_tubeSurface hM))
  obtain ⟨x, hx, hx'⟩ := LinkSlice.exists_common_coefficients (hW := hW) (hGW := hGW) hR h hJ hA
    hAW hf hη' hη hm₀ (by rwa [hK₀])
  obtain ⟨u, hu, hu'⟩ := LinkSlice.exists_common_coefficients (hW := hW) (hGW := hGW) hR h hJ hA
    hAW hf hη' hη (K₀.isMap_id h3) fun _ _ _ _ => and_iff_right trivial
  have h1 (v : J.Generator → ℤ)
      (hv : ∀ d : J.Generator → ZMod 4, J.datum.IsIndexDegree d → ∃ k, ∀ θ, v θ ≠ 0 → d θ = k) :
      ∃ t, ∀ {N : FloerSlice} (A : J.Generator → Matrix N.Generator N.Generator ℤ),
        ∑ θ, v θ • A θ = v t • A t := by
    obtain ⟨k, hk⟩ := hv dJ hdJ
    have h2 := hd dJ hdJ
    have h3 : ∃ t, ∀ θ ≠ t, v θ = 0 := by
      by_cases h3 : v θ₀ = 0
      · exact ⟨θ₁, fun θ h => (hθ θ).resolve_right h ▸ h3⟩
      · refine ⟨θ₀, fun θ h => by_contra fun h4 => ?_⟩
        obtain rfl := (hθ θ).resolve_left h
        rw [hk _ h4, hk _ h3] at h2
        exact (by decide : ∀ k : ZMod 4, k ≠ k + 2) _ h2
    obtain ⟨t, ht⟩ := h3
    exact ⟨t, fun A => Finset.sum_eq_single t (fun θ _ h => by rw [ht θ h, zero_smul])
      fun h => (h (Finset.mem_univ t)).elim⟩
  obtain ⟨t, ht⟩ := h1 x hx
  obtain ⟨t', ht'⟩ := h1 u hu
  have tubeSurface_iff {L : Set Y} (hL : SingularCube.IsLink U L₀ L)
      (hLP : ∀ y ∈ P, y ∈ L ↔ y ∈ M) (y) (hy : y ∉ W) (s) (hs : s ∈ Icc (-3 : ℝ) 3) :
      (s, y) ∈ tubeSurface β L ↔ y ∈ L := by
    by_cases hyβ : y ∈ β '' (bandRegion ×ˢ {0})
    · have hyP : y ∈ P := hβP (image_mono (prod_mono subset_closure fun r hr => by
        rw [mem_singleton_iff.1 hr]
        norm_num) hyβ)
      have h4 := hfβ s hs (K₀.point.symm y) (by
        refine lt_of_lt_of_le (by norm_num) (hf s _ fun h => hy ?_)
        have h5 := hAW h
        rwa [mem_preimage, K₀.point.apply_symm_apply] at h5)
      rw [K₀.point.apply_symm_apply] at h4
      exact (or_congr_left (and_congr_left' (hLP y hyP))).trans (h4.trans (hLP y hyP).symm)
    · exact ⟨fun h => h.elim And.left fun ⟨z, hz, hzy, _⟩ => (hyβ ⟨(z, 0), ⟨hz, rfl⟩, hzy⟩).elim,
        fun h => .inl ⟨h, hyβ⟩⟩
  -- the links which are `M` on `P`
  have h2 {L : Set Y} (hL : SingularCube.IsLink U L₀ L) (hLP : ∀ y ∈ P, y ∈ L ↔ y ∈ M) :
      ∃ K : (K₀.ground hW hGW).LinkSlice FloerSlice, K.link.zeros = L ∧
        (∀ {e}, (K₀.self hW hGW).IsOuterCount K c n f η e → ∃ s : ℤˣ, ∀ z,
          z = s • u t' • FloerSlice.homologyMap (outsideMatrix e t') z) ∧
        ∀ {e}, (K₀.self hW hGW).IsOuterCount K c n f η e →
          ∀ {m : K.slice.homology →+ K.slice.homology}, (LinkSlice.toGround hR K).IsMap
            (LinkSlice.toGround hR K) (tubeSurface β L) (-3) 3 m →
              ∃ s : ℤˣ, ∀ z, m z = s • (x t • FloerSlice.homologyMap (outsideMatrix e t)) z := by
    obtain ⟨K, hKL⟩ := hK L hL hLP
    have hWM (y) (hy : y ∈ W) : y ∈ L ↔ y ∈ M := hLM hL hLP y (hWP (subset_closure hy))
    have hbd {e} (he : (K₀.self hW hGW).IsOuterCount K c n f η e) (θ) :
        K.slice.differential * outsideMatrix e θ = outsideMatrix e θ * K.slice.differential := by
      obtain ⟨R, r, r', -, hb⟩ := he
      exact differential_mul_outsideMatrix hJ hb θ
    refine ⟨K, hKL, fun {e} he => ?_, fun {e} he {m} hm => ?_⟩
    · obtain ⟨s, hs⟩ := hu' he ((LinkSlice.toGround hR K).isMap_id h3) (fun s _ y hy =>
        and_congr_right' ((Set.ext_iff.1 hKL y).trans
          ((hWM y hy).trans (Set.ext_iff.1 hK₀ y).symm))) fun _ _ _ _ => and_iff_right trivial
      refine ⟨s, fun z => (hs z).trans ?_⟩
      rw [ht', FloerSlice.homologyMap_zsmul (hbd he _)]
    · obtain ⟨s, hs⟩ := hx' he hm (fun s _ y hy => or_congr_left (and_congr_left' (hWM y hy)))
        fun s hs y hy => (tubeSurface_iff hL hLP y hy s hs).trans (Set.ext_iff.1 hKL y).symm
      refine ⟨s, fun z => (hs z).trans ?_⟩
      rw [ht, FloerSlice.homologyMap_zsmul (hbd he _)]
      rfl
  -- the identity has the coefficient one or minus one
  obtain ⟨ν, hν⟩ : IsUnit (u t') := hN _ fun x => by
    obtain ⟨K, hKM, hid, -⟩ := h2 hM fun _ _ => .rfl
    obtain ⟨b, hb⟩ := LinkSlice.exists_isOuterCount (K₀ := K₀.self hW hGW) h hA hAW hf K
    obtain ⟨e, -⟩ : ∃ e : (σ M).slice.homology ≃+ K.slice.homology, (σ M).IsMap
        (LinkSlice.toGround hR K) (univ ×ˢ (σ M).link.zeros) 0 1
          (e : (σ M).slice.homology →+ K.slice.homology) :=
      LinkSlice.exists_addEquiv (K := σ M) (K' := LinkSlice.toGround hR K)
        (hKM.trans (hσ M hM).symm)
    obtain ⟨s, hs⟩ := hid hb
    refine ⟨e.symm (s • FloerSlice.homologyMap (outsideMatrix b t') (e x)), e.injective ?_⟩
    rw [map_zsmul, e.apply_symm_apply, smul_comm]
    exact (hs _).symm
  -- the maps of the tube, with the signs for which the identity is one class on the neck
  have h5 (L : Set Y) : ∃ θ : (σ L).slice.homology →+ (σ L).slice.homology,
      SingularCube.IsLink U L₀ L → (∀ y ∈ P, y ∈ L ↔ y ∈ M) →
        K₀.IsClassMap (σ L) c n f η hW hGW hR t t' (x t) θ ∧
        ∀ {m}, (σ L).IsMap (σ L) (tubeSurface β L) (-3) 3 m → ∃ s : ℤˣ, ∀ z, θ z = s • m z := by
    by_cases h5 : SingularCube.IsLink U L₀ L ∧ ∀ y ∈ P, y ∈ L ↔ y ∈ M
    · obtain ⟨K, hKL, hid, htube⟩ := h2 h5.1 h5.2
      obtain ⟨θ, hθ⟩ := LinkSlice.exists_isClassMap (hW := hW) (hGW := hGW) (hR := hR) h hA hAW hf
        hO hGO (hKL.trans (hσ L h5.1).symm) (D := tubeSurface β L) (t := t) (t' := t') (k := x t)
        (by
          rw [hσ L h5.1]
          exact hS ((hβ.congr hβP h5.2).isSurface_tubeSurface h5.1)) (fun {e} he => by
            obtain ⟨s, hs⟩ := hid he
            refine ⟨s * ν, fun z => Eq.symm ((congrArg ((s * ν) • ·) (hs z)).trans ?_)⟩
            rw [← hν]
            exact units_smul_smul s ν _) htube
      exact ⟨θ, fun _ _ => hθ⟩
    · exact ⟨0, fun h1 h2 => (h5 ⟨h1, h2⟩).elim⟩
  choose θ hθ' using h5
  refine ⟨θ, ⟨fun {L} hL hLP => ?_, fun {D a b L L' m} hm hD z => ?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := (linkGroups hO hGO hOU hL₀ σ hσ).exists_isMap
      ((hβ.congr hβP hLP).isSurface_tubeSurface hL)
    exact ⟨m, hm, (hθ' L hL hLP).2 hm.2⟩
  · have hL : SingularCube.IsLink U L₀ L := ⟨hm.1.isSubmanifoldAt_left, hm.1.mem_left_iff⟩
    have hL' : SingularCube.IsLink U L₀ L' := ⟨hm.1.isSubmanifoldAt_right, hm.1.mem_right_iff⟩
    have hLP (y) (hy : y ∈ P) : y ∈ L ↔ y ∈ M := by
      rw [← hD a (left_mem_Icc.2 hm.1.lt.le) y hy, hm.1.eventually_left.self_of_nhds]
    have hLP' (y) (hy : y ∈ P) : y ∈ L' ↔ y ∈ M := by
      rw [← hD b (right_mem_Icc.2 hm.1.lt.le) y hy, hm.1.eventually_right.self_of_nhds]
    refine (hθ' L hL hLP).1.apply_comm (hθ' L' hL' hLP').1 h hJ hA hAW hf hO hGO (D := D) (a := a)
      (b := b) ?_ (hO.union hP) hWP ?_ hm.2 z
    · rw [hσ L hL, hσ L' hL']
      exact hS hm.1
    · rw [hσ L hL, hσ L' hL', hK₀]
      exact { hm.1 with
        mem_iff := fun {p} hp hpO => hpO.elim (fun h => (hm.1.mem_iff hp (hOU h)).trans
          (hM.mem_iff (hOU h)).symm) (hD p.1 hp p.2) }
  · by_cases htt : t = t'
    · subst htt
      exact .inr ⟨x t, fun L hL hLP => (hθ' L hL hLP).1.eq_smul⟩
    refine .inl fun L hL hLP i z hz => ?_
    obtain ⟨m, hm⟩ := (linkGroups hO hGO hOU hL₀ σ hσ).exists_isMap
      ((hβ.congr hβP hLP).isSurface_tubeSurface hL)
    obtain ⟨l, hl⟩ := (isGrading_linkGroups hO hGO hOU hL₀ hσ hδ).exists_apply_mem hm
    obtain ⟨s, hs⟩ := (hθ' L hL hLP).2 hm.2
    refine (hθ' L hL hLP).1.apply_mem_part hJ (hδ L) hdJ (l := 2) (l' := l) ?_
      (fun i z hz => hs z ▸ zsmul_mem (hl i z hz) (s : ℤ)) hz
    have h6 := hd dJ hdJ
    obtain rfl | rfl := hθ t <;> obtain rfl | rfl := hθ t'
    · exact (htt rfl).elim
    · rw [h6, add_assoc]
      exact (add_zero _).symm
    · exact h6
    · exact (htt rfl).elim

end FurtherProofs.Orbifold.Ground
