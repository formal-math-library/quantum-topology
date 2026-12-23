import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Manifold.CircleValuedRealisation
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.RationalSurgeryHomology

/-!
# Circle maps on the complement of a pushed knot

A component left out of an integral surgery on a link becomes a knot in the result.  A
homomorphism of the group of the link which kills the slopes of the other components is one of
the group of this knot, and a homomorphism to the integers is the degree of a map to the circle.
For a link of the 3-sphere: if integers on the meridians, one on the component left out, are
killed by the rows of the other components of the relation matrix, then the complement of the
knot has a map to the circle of degree one on the meridian and of the remaining entry on the
parallel.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MeridianDescent.exists_circleMap_degree`: homomorphisms are
  degrees.
* `FurtherProofs.DInvariant.FloerTheory.MeridianDescent.exists_monoidHom_pushedKnot`: the
  homomorphisms of the knot.
* `FurtherProofs.DInvariant.FloerTheory.MeridianDescent.exists_circleMap_pushedKnot`: the map to the
  circle. -/

open scoped Manifold ContDiff Topology Real

open Set Metric FundamentalGroup FurtherProofs.DInvariant.FundamentalGroup Manifold3
  FurtherProofs.DInvariant.Manifold3 unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MeridianDescent

open FurtherProofs.DInvariant

section Degree

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {W : TopologicalSpace.Opens M}

/-- On a connected open set of a smooth 3-manifold every homomorphism of the fundamental group
to the integers is the degree of a map to the circle. -/
theorem exists_circleMap_degree [PathConnectedSpace W] [SecondCountableTopology W] (x₀ : W)
    (ψ : FundamentalGroup W x₀ →* Multiplicative ℤ) :
    ∃ u : C(W, Circle), ∀ (g : FundamentalGroup W x₀) (c : C(Circle, W)),
      RepresentsLoop g c → Circle.degree (u.comp c) = Multiplicative.toAdd (ψ g) := by
  have : LocallyPathConnectedSpace W :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) W
  have : LocallyCompactSpace W :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) W
  let e := Hurewicz.hurewiczAddEquiv (AlgebraicTopology.coeffEquiv.{0} ℤ) x₀
  obtain ⟨F, -, hFc, hF1, hF⟩ := Manifold.exists_contMDiff_isWindingHom (𝓡 3)
    ((Abelianization.lift ψ).toAdditiveLeft.comp e.symm.toAddMonoidHom)
  let u : C(W, Circle) := ⟨fun z => ⟨F z, mem_sphere_zero_iff_norm.2 (hF1 z)⟩, hFc.subtype_mk _⟩
  refine ⟨u, fun g c hgc => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q : Path x₀ x₀, fromPath (Path.Homotopic.Quotient.mk q) = g := by
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
    exact ⟨q, by rw [hq]⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (u x₀)
  obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (u.comp q.toContinuousMap) a
    (by simp [ha])
  let h := stdSimplexHomeomorphUnitInterval
  let s₁ : C(stdSimplex ℝ (Fin 2), W) := q.toContinuousMap.comp (h : C(_, _))
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => L (h s) / (2 * π), by fun_prop⟩
  have hh0 : h (stdSimplex.vertex 0) = 0 := by rw [← Hurewicz.homeo_symm_zero, h.apply_symm_apply]
  have hh1 : h (stdSimplex.vertex 1) = 1 := by rw [← Hurewicz.homeo_symm_one, h.apply_symm_apply]
  have hs₁ : s₁ (stdSimplex.vertex 0) = s₁ (stdSimplex.vertex 1) := by simp [s₁, hh0, hh1]
  have hcast : ∀ {x : W} (p : Path x x), x = x₀ → (∀ t, p t = q t) →
      Hurewicz.loopClass (AlgebraicTopology.coeffEquiv.{0} ℤ) x
        (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk p))) =
      e (Additive.ofMul (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk q)))) := by
    rintro x p rfl hp
    rw [Hurewicz.hurewiczAddEquiv_apply, Path.ext (funext hp)]
  have hw := hF s₁ θ hs₁ fun s => by
    have : Circle.exp (L (h s)) = u (q (h s)) := congrFun hL (h s)
    refine (congrArg Subtype.val this).symm.trans ?_
    rw [Circle.coe_exp]
    simp only [θ, ContinuousMap.coe_mk]
    congr 1
    push_cast
    field_simp
  rw [AlgebraicTopology.cycleClass_ofSimplex_one ℤ s₁ hs₁.symm,
    hcast (AlgebraicTopology.simplexLoop s₁ hs₁.symm) (by simp [s₁, hh0])
      (fun t => congrArg q (h.apply_symm_apply t))] at hw
  have h1 := (Circle.representsLoop_iff _ _).1 (hgc.map u)
  have h3 := (Circle.fundamentalGroupEquiv_apply_eq_iff (q.map u.continuous) L
    (fun t => congrFun hL t) (Multiplicative.toAdd (ψ (fromPath (Path.Homotopic.Quotient.mk q))))).2
    (by
      simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
        AddEquiv.symm_apply_apply] at hw
      simp only [θ, ContinuousMap.coe_mk, hh0, hh1] at hw
      change ((Multiplicative.toAdd (ψ _) : ℤ) : ℝ) = _ at hw
      rw [hw]
      field_simp
      ring)
  exact Multiplicative.ofAdd.injective (h1.symm.trans h3)

end Degree

section Factor

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M] {oM : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) Y (n + 1)} {T : Knot.Tube L} {p q : Fin n → ℤ} {g : Y → M}
  {K : Knot.Link (𝓡 3) M 1} {U : Knot.Tube K}

/-- **The group of a knot left out of a surgery.**  A homomorphism of the group of the link which
kills the slopes of the other components factors through the group of the knot. -/
theorem exists_monoidHom_pushedKnot
    (hg : IsSurgeryMap oY (T.sublink Fin.castSuccEmb) p q oM g)
    (hU : U.PreservesOrientation oM) (hUg : ∀ i x, U i x = g (T (Fin.last n) x))
    (y₀ : L.complement) {G : Type*} [Group G] (φ : FundamentalGroup L.complement y₀ →* G)
    (hφ : ∀ (j : Fin n) (γ : C(Circle, L.complement)),
      (∀ t : I, γ (Circle.exp (2 * π * t)) = T.torusLoop j.castSucc (p j) (q j) t) →
        KillsLoop φ γ) :
    ∃ (f₀ : C(L.complement, K.complement)),
      (∀ y, (f₀ y : M) = g y) ∧
        ∃ ψ : FundamentalGroup K.complement (f₀ y₀) →* G,
          ψ.comp (FundamentalGroup.map f₀ y₀) = φ := by
  obtain ⟨-, -, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, hcore⟩ := hg
  have hsub : ∀ y : L.complement, (y : Y) ∈ (L.sublink Fin.castSuccEmb).complement := fun y => by
    rw [Knot.Link.mem_complement]
    exact fun i t => (L.mem_complement y.1).1 y.2 _ t
  let e : L.complement → M := fun y => g y
  have hee : Topology.IsEmbedding e :=
    he.isEmbedding.comp (f := fun y : L.complement => (⟨y, hsub y⟩ :
      (L.sublink Fin.castSuccEmb).complement)) (Topology.IsEmbedding.inclusion fun y hy =>
        hsub ⟨y, hy⟩)
  -- the knot as one more new solid torus, of coefficient one over zero
  let h' : Fin (n + 1) → ℝ × ℂ → M := Fin.snoc h (U 0)
  let p' : Fin (n + 1) → ℤ := Fin.snoc p 1
  let q' : Fin (n + 1) → ℤ := Fin.snoc q 0
  let r' : Fin (n + 1) → ℤ := Fin.snoc r 0
  let s' : Fin (n + 1) → ℤ := Fin.snoc s 1
  have hhs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h' i) := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa [h'] using U.contMDiff_self 0
    | cast i => simpa [h'] using hhs i
  have hbh' : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h' i) x) := by
    intro i x
    induction i using Fin.lastCases with
    | last =>
      rw [show h' (Fin.last n) = U 0 from Fin.snoc_last ..]
      exact SurgeryData.bijective_mfderiv_of_preservesAt (hU 0 x)
    | cast i =>
      rw [show h' i.castSucc = h i from Fin.snoc_castSucc ..]
      exact SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have hdet' : ∀ i, s' i * p' i - q' i * r' i = 1 := by
    intro i
    induction i using Fin.lastCases <;> simp [p', q', r', s', hdet]
  have hglue' : ∀ (i : Fin (n + 1)) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q' i : ℝ) * θ + (s' i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p' i : ℝ) * θ + (r' i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
    intro i y t u θ hy
    induction i using Fin.lastCases with
    | last => simpa [e, h', hUg, p', q', r', s'] using congrArg g hy
    | cast i =>
      simp only [p', q', r', s', Fin.snoc_castSucc] at hy
      simpa [e, h'] using hglue i ⟨y, hsub y⟩ t u θ hy
  obtain ⟨K₁, T₁, hT₁⟩ := SurgeryData.exists_tube hee hhs' hbh' hdet' hglue'
  have hK₁ : ∀ i t, K₁ i t = h' i (t, 0) := fun i t => by rw [← T₁.core, hT₁]
  have hcov' : (range e ∪ ⋃ i, range (h' i)) = univ := by
    refine eq_univ_of_forall fun m => ?_
    rcases (hcov ▸ mem_univ m : m ∈ _ ∪ _) with ⟨y, rfl⟩ | hm
    · by_cases hy : (y : Y) ∈ L.complement
      · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
      · rw [Knot.Link.mem_complement] at hy
        push Not at hy
        obtain ⟨i, t, hit⟩ := hy
        induction i using Fin.lastCases with
        | last =>
          refine Or.inr (mem_iUnion.2 ⟨Fin.last n, (t, 0), ?_⟩)
          simp [h', hUg, T.core, hit]
        | cast i => exact absurd hit ((L.sublink _).mem_complement y.1 |>.1 y.2 i t)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
      exact Or.inr (mem_iUnion.2 ⟨i.castSucc, z, by simp [h']⟩)
  have hr := SurgeryData.range_eq_complement hee.isInducing (fun i => (hhs' i).continuous) hcov'
    hglue' hK₁
  have hKlast : ∀ t, K₁ (Fin.last n) t = K 0 t := fun t => by
    rw [hK₁, ← U.core]
    simp [h']
  have hsets : (K₁.complementOf {Fin.last n} : Set M) = (K.complement : Set M) := by
    ext m
    simp only [SetLike.mem_coe, Knot.Link.mem_complementOf, Knot.Link.mem_complement,
      Finset.mem_singleton, forall_eq, hKlast]
    exact ⟨fun hm i t => by rw [Subsingleton.elim i 0]; exact hm t, fun hm => hm 0⟩
  let Φ : L.complement ≃ₜ K₁.complementOf Finset.univ :=
    hee.toHomeomorph.trans (Homeomorph.setCongr (by rw [K₁.complementOf_univ]; exact hr))
  let Ψ : K₁.complementOf {Fin.last n} ≃ₜ K.complement := Homeomorph.setCongr hsets
  obtain ⟨φ₁, hφ₁⟩ := exists_monoidHom_comp_map_homeomorph Φ φ
  have hmer : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), i ∉ ({Fin.last n} : Finset _) →
      KillsLoop φ₁ (T₁.meridianOf Finset.univ i) := by
    intro i _ hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.castSucc = i :=
      Fin.exists_castSucc_eq.2 (by simpa using hi)
    obtain ⟨γ, hγ⟩ := exists_circleMap (T.torusLoop j.castSucc (p j) (q j))
    have h1 : KillsLoop (φ₁.comp (FundamentalGroup.map
        (Φ : C(L.complement, K₁.complementOf Finset.univ)) y₀)) γ := by
      rw [hφ₁]
      exact hφ j γ hγ
    have h2 : (Φ : C(L.complement, K₁.complementOf Finset.univ)).comp γ =
        T₁.meridianOf Finset.univ j.castSucc := by
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      rw [Knot.Tube.coe_meridianOf, hT₁]
      show e (γ (Circle.exp (2 * π * t))) = _
      rw [hglue' j.castSucc _ 0 0 (2 * π * t) (by
        simp only [p', q', r', s', Fin.snoc_castSucc]
        rw [hγ, T.coe_torusLoop]
        congr 2
        · ring
        · push_cast
          ring_nf), Circle.coe_exp]
      congr 2
      push_cast
      ring_nf
    rw [← h2]
    exact KillsLoop.of_comp_map_homeomorph Φ h1
  obtain ⟨ψ₁, hψ₁⟩ := T₁.exists_monoidHom_comp_map_inclusionOf
    (Finset.subset_univ {Fin.last n}) φ₁ hmer
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_map_homeomorph Ψ ψ₁
  refine ⟨((Ψ : C(↥(K₁.complementOf {Fin.last n}), ↥K.complement)).comp
    (K₁.inclusionOf (Finset.subset_univ {Fin.last n}))).comp
      (Φ : C(↥L.complement, ↥(K₁.complementOf Finset.univ))), fun y => rfl, ψ, ?_⟩
  rw [← hφ₁, ← hψ₁, ← hψ]
  ext c
  induction c using Quotient.inductionOn with
  | _ l => rfl

end Factor

section Sphere

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
  {T : Knot.Tube L} {f : Fin n → ℤ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {U : Knot.Tube K}

/-- **The map to the circle of a pushed knot.**  With integers `x` on the meridians of the
surgered components and one on the knot, killed by the rows of those components, the map has on
the loops of the boundary torus that run `q` times along and `p` times about the knot the degree
`p + c q`, for `c` the remaining entry. -/
theorem exists_circleMap_pushedKnot
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink Fin.castSuccEmb) f (fun _ => 1)
      oM g)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hU : U.PreservesOrientation oM)
    (hUg : ∀ i x, U i x = g (T (Fin.last n) x)) (x : Fin n → ℤ) {c : ℤ}
    (hx : (surgeryRelationMatrix T (Fin.snoc f 0) fun _ => 1).mulVec (Fin.snoc x 1) =
      Pi.single (Fin.last n) c) :
    ∃ u : C(K.complement, Circle),
      ∀ (γ : C(Circle, K.complement)) (A B : ℝ → ℝ) (p q : ℤ), Continuous A → Continuous B →
        (∀ s, A (s + 2 * π) = A s + q * (2 * π)) → (∀ s, B (s + 2 * π) = B s + p * (2 * π)) →
        (∀ s, (γ (Circle.exp s) : M) = U 0 (A s, (Circle.exp (B s) : ℂ))) →
        Circle.degree (u.comp γ) = p + c * q := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace M := hg.isOrientedDehnSurgery.pathConnectedSpace
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube U)
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let y₀ : L.complement := T.basePoint (Fin.last n)
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨φ, hφm, hφl⟩ := T.exists_monoidHom_linkingMatrix hT P (Fin.snoc x 1 : Fin (n + 1) → ℤ)
  let l : Fin (n + 1) → ℤ → ℤ → FundamentalGroup L.complement y₀ := fun i a b =>
    fundamentalGroupMulEquivOfPath (P i)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i a b)))
  have hl : ∀ i a b, φ (l i a b) = Multiplicative.ofAdd (a * (Fin.snoc x 1 : Fin (n + 1) → ℤ) i +
      b * ((surgeryRelationMatrix T (fun _ => 0) fun _ => 1).mulVec (Fin.snoc x 1)) i) := by
    intro i a b
    show φ (fundamentalGroupMulEquivOfPath (P i) _) = _
    rw [T.fromPath_torusLoop i a b, map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow,
      hφm, hφl, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    simp [Matrix.mulVec, dotProduct, surgeryRelationMatrix_apply]
  have hrow : ∀ i, ((surgeryRelationMatrix T (Fin.snoc f 0) fun _ => 1).mulVec (Fin.snoc x 1)) i =
      (Fin.snoc f 0 : Fin (n + 1) → ℤ) i * (Fin.snoc x 1 : Fin (n + 1) → ℤ) i +
        ((surgeryRelationMatrix T (fun _ => 0) fun _ => 1).mulVec (Fin.snoc x 1)) i := fun i => by
    simp [Matrix.mulVec, dotProduct, surgeryRelationMatrix_apply, add_mul, Finset.sum_add_distrib]
  obtain ⟨f₀, hf₀, ψ, hψ⟩ := exists_monoidHom_pushedKnot hg hU hUg y₀ φ fun j γ hγ => by
    refine KillsLoop.of_representsLoop (g₀ := l j.castSucc (f j) 1)
      ((representsLoop_mulEquivOfPath_iff (P _)).2 (representsLoop_fromPath _ γ hγ)) ?_
    have h := congrFun hx j.castSucc
    rw [hrow, Fin.snoc_castSucc, Fin.snoc_castSucc,
      Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne] at h
    rw [hl, Fin.snoc_castSucc, one_mul, h]
    rfl
  obtain ⟨u, hu⟩ := exists_circleMap_degree (f₀ y₀) ψ
  refine ⟨u, fun γ A B p q hA hB hAp hBp hγ => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_circleMap (T.torusLoop (Fin.last n) p q)
  have hrep : RepresentsLoop (FundamentalGroup.map f₀ y₀ (l (Fin.last n) p q)) (f₀.comp κ) :=
    ((representsLoop_mulEquivOfPath_iff (P _)).2 (representsLoop_fromPath _ κ hκ)).map f₀
  have hmem : ∀ (a : ℝ) (w : Circle), U 0 (a, (w : ℂ)) ∈ K.complement := fun a w =>
    U.mem_complement 0 a w.coe_ne_zero
  have hper : ∀ (k : ℤ) (a : ℝ) (w : ℂ), U 0 (a + k * (2 * π), w) = U 0 (a, w) := fun k a w =>
    (show Function.Periodic (fun a => U 0 (a, w)) (2 * π) from fun a =>
      U.periodic 0 a w).int_mul k a
  have hhom : γ.Homotopic (f₀.comp κ) := by
    let F : C(I × I, K.complement) := ⟨fun z => ⟨U 0
        ((1 - (z.1 : ℝ)) * A (2 * π * z.2) + z.1 * (q * (2 * π * z.2)),
          (Circle.exp ((1 - (z.1 : ℝ)) * B (2 * π * z.2) + z.1 * (p * (2 * π * z.2))) : ℂ)),
        hmem _ _⟩, ((U.continuous 0).comp (by fun_prop)).subtype_mk _⟩
    refine homotopic_of_square F (fun z => Subtype.ext ?_) (fun t => Subtype.ext ?_)
      (fun t => Subtype.ext ?_)
    · have h1 := hAp 0
      have h2 := hBp 0
      rw [zero_add] at h1 h2
      show U 0 ((1 - (z : ℝ)) * A (2 * π * ((0 : I) : ℝ)) + _, _) =
        U 0 ((1 - (z : ℝ)) * A (2 * π * ((1 : I) : ℝ)) + _, _)
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, h1, h2, add_zero]
      rw [show (1 - (z : ℝ)) * (A 0 + q * (2 * π)) + z * (q * (2 * π)) =
          (1 - (z : ℝ)) * A 0 + q * (2 * π) by ring, hper,
        show (1 - (z : ℝ)) * (B 0 + p * (2 * π)) + z * (p * (2 * π)) =
          (1 - (z : ℝ)) * B 0 + p * (2 * π) by ring, Circle.exp_add, Circle.exp_int_mul_two_pi,
        mul_one]
    · rw [hγ]
      simp [F]
    · show (f₀ (κ (Circle.exp (2 * π * t))) : M) = _
      rw [hf₀, hκ, T.coe_torusLoop, ← hUg 0]
      simp [F, Circle.coe_exp]
  have h := hu _ γ (hrep.of_homotopic hhom.symm)
  rw [h, show ψ (FundamentalGroup.map f₀ y₀ (l (Fin.last n) p q)) = φ (l (Fin.last n) p q) from
    DFunLike.congr_fun hψ _, hl, toAdd_ofAdd, Fin.snoc_last, mul_one]
  have h0 := congrFun hx (Fin.last n)
  rw [hrow, Fin.snoc_last, zero_mul, zero_add, Pi.single_eq_same] at h0
  rw [h0]
  ring

end Sphere

end FurtherProofs.DInvariant.FloerTheory.MeridianDescent
